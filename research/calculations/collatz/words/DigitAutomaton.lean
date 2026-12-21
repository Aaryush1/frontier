import FiniteKernel

/-!
# Finite automata and base-k kernels

A deterministic finite automaton with output (DFAO) reads the canonical
digits of the input. The empty word represents zero. Positive inputs have
no leading zeroes. Both reading directions yield the same class, and a
Boolean sequence belongs to this class exactly when its kernel is finite.
-/

namespace CollatzAlphabet

def HasDFAO (input : ℕ → List ℕ) (y : ℕ → Bool) : Prop :=
  ∃ (Q : Type) (_ : Finite Q) (start : Q) (step : Q → ℕ → Q) (out : Q → Bool),
    ∀ n, y n = out ((input n).foldl step start)

/-- The automaton reads most significant digit first. -/
def IsAutomatic (k : ℕ) : (ℕ → Bool) → Prop :=
  HasDFAO (fun n ↦ (Nat.digits k n).reverse)

/-- The automaton reads least significant digit first. -/
def IsAutomaticLSB (k : ℕ) : (ℕ → Bool) → Prop := HasDFAO (Nat.digits k)

variable {k : ℕ} {y : ℕ → Bool}

private theorem fold_reverse {Q : Type} (step : Q → ℕ → Q) (l : List ℕ) (q : Q) :
    (l.reverse.foldl (fun (f : Q → Q) d z ↦ f (step z d)) id) q =
      l.foldl step q := by
  induction l generalizing q with
  | nil => rfl
  | cons d l ih =>
    rw [List.reverse_cons,List.foldl_append,List.foldl_cons,List.foldl_nil,List.foldl_cons]
    exact ih _

theorem HasDFAO.reverse {input : ℕ → List ℕ} (h : HasDFAO input y) :
    HasDFAO (fun n ↦ (input n).reverse) y := by
  obtain ⟨Q,hQ,q,step,out,h⟩ := h
  refine ⟨Q → Q,inferInstance,id,fun f d z ↦ f (step z d),fun f ↦ out (f q),?_⟩
  intro n
  exact (h n).trans (congrArg out (fold_reverse step (input n) q).symm)

theorem automatic_iff_lsb : IsAutomatic k y ↔ IsAutomaticLSB k y := by
  constructor
  · intro h
    have := HasDFAO.reverse (input:=fun n ↦ (Nat.digits k n).reverse) h
    simpa only [List.reverse_reverse,IsAutomaticLSB] using this
  · exact fun h ↦ HasDFAO.reverse (input:=Nat.digits k) h

/-- For positive n the low e digits act by a fixed change of initial state.
At n = 0 the canonical input can be shorter, so that case is kept separately. -/
private lemma read_suffix {Q : Type} (hk : 1 < k) (step : Q → ℕ → Q) (e r : ℕ)
    (hr : r < k^e) (q : Q) : ∃ q' : Q, ∀ n ≠ 0,
      (Nat.digits k (k^e*n+r)).foldl step q = (Nat.digits k n).foldl step q' := by
  induction e generalizing q r with
  | zero =>
    have hr0 : r = 0 := by simpa using hr
    exact ⟨q,fun n _ ↦ by simp [hr0]⟩
  | succ e ih =>
    have hk' : 0 < k := by omega
    have hdiv : r/k < k^e := (Nat.div_lt_iff_lt_mul hk').mpr (by rwa [pow_succ] at hr)
    obtain ⟨q',h⟩ := ih (r/k) hdiv (step q (r%k))
    refine ⟨q',?_⟩
    intro n hn
    have hne : k^e.succ*n+r ≠ 0 := by positivity
    rw [Nat.digits_eq_cons_digits_div hk hne,pow_succ',mul_assoc,Nat.mul_add_mod,
      Nat.mul_add_div hk',List.foldl_cons,h n hn]

theorem IsAutomaticLSB.finite_kernel (h : IsAutomaticLSB k y) (hk : 1 < k) :
    (kKernel k y).Finite := by
  obtain ⟨Q,hQ,q,step,out,h⟩ := h
  let desc (s : Bool × Q) (n : ℕ) :=
    if n = 0 then s.1 else out ((Nat.digits k n).foldl step s.2)
  apply (Set.finite_range desc).subset
  rintro _ ⟨e,r,hr,rfl⟩
  obtain ⟨q',hq⟩ := read_suffix hk step e r hr q
  refine ⟨(y r,q'),?_⟩
  funext n
  by_cases hn : n = 0
  · simp [desc,hn]
  · simp only [desc,if_neg hn,h (k^e*n+r),hq n hn]

theorem IsAutomatic.finite_kernel (h : IsAutomatic k y) (hk : 1 < k) :
    (kKernel k y).Finite := (automatic_iff_lsb.mp h).finite_kernel hk

private lemma next_mem {f : ℕ → Bool} (hf : f ∈ kKernel k y) {d : ℕ} (hd : d < k) :
    (fun n ↦ f (k*n+d)) ∈ kKernel k y := by
  obtain ⟨e,r,hr,rfl⟩ := hf
  refine ⟨e+1,k^e*d+r,?_,?_⟩
  · calc
      _ < k^e*d + k^e := Nat.add_lt_add_left hr _
      _ = k^e*(d+1) := by rw [mul_add,mul_one]
      _ ≤ k^e*k := Nat.mul_le_mul_left _ hd
      _ = k^(e+1) := (pow_succ k e).symm
  · funext n
    change y (k^e * (k*n+d) + r) = _
    rw [pow_succ,mul_add,←mul_assoc,add_assoc]

private def nextState (f : kKernel k y) (d : ℕ) : kKernel k y :=
  if hd : d < k then ⟨fun n ↦ f.val (k*n+d),next_mem f.property hd⟩ else f

private lemma read_kernel (hk : 1 < k) (n : ℕ) (f : kKernel k y) :
    ((Nat.digits k n).foldl nextState f).val 0 = f.val n := by
  induction n using Nat.strong_induction_on generalizing f with
  | h n ih =>
    by_cases hn : n = 0
    · simp [hn]
    rw [Nat.digits_eq_cons_digits_div hk hn,List.foldl_cons,
      ih (n/k) (Nat.div_lt_self (Nat.pos_of_ne_zero hn) hk)]
    simp only [nextState,dif_pos (Nat.mod_lt n (by omega : 0 < k)),Nat.div_add_mod]

theorem automatic_iff_finite_kernel (hk : 1 < k) :
    IsAutomatic k y ↔ (kKernel k y).Finite := by
  refine ⟨fun h ↦ h.finite_kernel hk,fun h ↦ automatic_iff_lsb.mpr ?_⟩
  have hy : y ∈ kKernel k y := ⟨0,0,by simp,by simp⟩
  refine ⟨kKernel k y,h.to_subtype,⟨y,hy⟩,nextState,fun f ↦ f.val 0,?_⟩
  intro n
  exact (read_kernel hk n ⟨y,hy⟩).symm

end CollatzAlphabet
