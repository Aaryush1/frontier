import Pieces
import CycleSize
/-!
# Parity templates for an actual trajectory

The length of a template is allowed to vary from one segment to the next.
The last copy inside a segment may be incomplete. The definition is in
terms of iterates only and requires no arithmetic certificates.
-/
namespace CollatzPieces
open CollatzVisits

/-- The parity word on the first t inputs is an initial segment of the
infinite repetition of its first p letters. -/
def Repeats (x t p : ℕ) : Prop :=
  ∀ i < t, Even (T^[i] x) ↔ Even (T^[i%p] x)

/-- A description by n consecutive nonempty segments, each with its own
period of at most P. The condition concerns parities, not values. -/
inductive Tiling (P : ℕ) : (n x t : ℕ) → Prop
  | nil {x} : Tiling P 0 x 0
  | cons {p x u n v} (hu : 0 < u) (hp : 0 < p) (hP : p ≤ P)
      (rep : Repeats x u p) (tail : Tiling P n (T^[u] x) v) :
      Tiling P (n+1) x (u+v)

/-- No point on the future orbit has a period between 1 and P. -/
def NoShort (P x : ℕ) : Prop :=
  ∀ i p : ℕ, 0 < p → p ≤ P → T^[p] (T^[i] x) ≠ T^[i] x

variable {P p x t n : ℕ}

lemma NoShort.shift (h : NoShort P x) (t : ℕ) : NoShort P (T^[t] x) := by
  intro i r hr hrP
  rw [← Function.iterate_add_apply T i t]
  exact h _ r hr hrP

lemma noShort_of_injective (h : Function.Injective (fun i => T^[i] x)) : NoShort P x := by
  intro i r hr _ he
  rw [← Function.iterate_add_apply] at he
  have ei : r+i = i := h he
  omega

lemma noShort_of_return (h : Return x t) (hP : P < t)
    (leastPeriod : ∀ j, 0 < j → j < t → T^[j] x ≠ x) : NoShort P x := by
  have every (i : ℕ) : T^[t*i] x = x := by
    induction i with
    | zero => simp
    | succ i ih => rw [Nat.mul_succ, Function.iterate_add_apply,h.back,ih]
  intro i r hr hrP he
  apply leastPeriod r hr (hrP.trans_lt hP)
  have hi : i ≤ t*i := Nat.le_mul_of_pos_left _ h.length
  have h1 := congrArg (T^[t*i-i]) he
  rw [← Function.iterate_add_apply, ← Function.iterate_add_apply,
    ← Function.iterate_add_apply, Nat.sub_add_cancel hi,
    show t*i-i+r+i = r+t*i by omega, Function.iterate_add_apply, every] at h1
  exact h1

/-- The same parity word gives a common affine formula. -/
lemma affine (x t : ℕ) :
    ∃ k c : ℕ, k ≤ t ∧ c ≤ 3^t ∧
      ∀ y : ℕ, (∀ i < t, Even (T^[i] y) ↔ Even (T^[i] x)) →
        2^t*T^[t] y = 3^k*y + c := by
  induction t generalizing x with
  | zero => exact ⟨0,0,by simp⟩
  | succ t ih =>
    obtain ⟨k,c,hk,hc,h⟩ := ih (T x)
    have tail (y : ℕ) (he : ∀ i < t+1, Even (T^[i] y) ↔ Even (T^[i] x)) :
        2^(t+1)*T^[t+1] y = 3^k*(2*T y) + 2*c := by
      have ht := h (T y) (fun i hi => he (i+1) (by omega))
      rw [Function.iterate_succ_apply,pow_succ',Nat.mul_assoc,ht]
      ring
    by_cases hx : Even x
    · refine ⟨k, 2*c,by omega,by rw [pow_succ]; omega,?_⟩
      intro y he
      rw [tail _ he,peel_even (show Even y from (he 0 (by omega)).mpr hx)]
    · have hlt : 3^k ≤ 3^t := Nat.pow_le_pow_right (by decide) hk
      refine ⟨k+1,3^k+2*c,by omega,by rw [pow_succ]; omega,?_⟩
      intro y he
      have hy : ¬Even y := fun hy => hx ((he 0 (by omega)).mp hy)
      rw [tail _ he,peel_odd hy,pow_succ]
      ring

private lemma coeff_gap {k : ℕ} (hp : 0 < p) (hk : k ≤ p) (hpP : p ≤ P) :
    (3:ℤ)^k - 2^p ≠ 0 ∧ ((3:ℤ)^k - 2^p).natAbs ≤ 2^(2*P) := by
  have h3 : 3^k ≤ (2:ℕ)^(2*P) := by
    rw [pow_mul]
    exact (Nat.pow_le_pow_left (by decide : 3 ≤ 2^2) k).trans
      (Nat.pow_le_pow_right (by decide) (hk.trans hpP))
  have h2 : 2^p ≤ (2:ℕ)^(2*P) := Nat.pow_le_pow_right (by decide) (by omega)
  have hone : Odd ((3:ℤ)^k) := (show Odd (3:ℤ) by decide).pow
  have htwo : Even ((2:ℤ)^p) := even_two.pow_of_ne_zero hp.ne'
  constructor
  · intro he
    exact (Int.not_even_iff_odd.mpr hone) (by rw [sub_eq_zero.mp he]; exact htwo)
  · have b3 : (3:ℤ)^k ≤ (↑(2^(2*P):ℕ):ℤ) := by exact_mod_cast h3
    have b2 : (2:ℤ)^p ≤ (↑(2^(2*P):ℕ):ℤ) := by exact_mod_cast h2
    have n3 : (0:ℤ) ≤ 3^k := by positivity
    have n2 : (0:ℤ) ≤ 2^p := by positivity
    omega

/-- Repeating a word q times pays the complexity of just one copy. -/
lemma Repeats.piece {q : ℕ} (rep : Repeats x t p) (hp : 0 < p) (hP : p ≤ P)
    (hq : p*q ≤ t) (hne : T^[p] x ≠ x) :
    Nonempty (Piece (2*P) x (T^[p*q] x) (p*q)) := by
  obtain ⟨k,c,hk,hc,hh⟩ := affine x p
  let d : ℤ := 3^k - 2^p
  obtain ⟨hd,hdb⟩ := coeff_gap hp hk hP
  have hc' : c ≤ 2^(2*P) := by
    rw [pow_mul]
    exact hc.trans ((Nat.pow_le_pow_left (by decide : 3 ≤ 2^2) p).trans
      (Nat.pow_le_pow_right (by decide) hP))
  have fix (y : ℕ) (h : ∀ i < p, Even (T^[i] y) ↔ Even (T^[i] x)) :
      (2:ℤ)^p * (d*T^[p] y + c) = 3^k * (d*y+c) := by
    have e : (2:ℤ)^p * T^[p] y = 3^k * y + c := by exact_mod_cast hh y h
    unfold d
    linear_combination ((3:ℤ)^k-2^p) * e
  have hn : d*x + c ≠ 0 := by
    intro hz
    have e : (2:ℤ)^p * T^[p] x = 3^k * x + c := by
      exact_mod_cast hh x (fun _ _ => Iff.rfl)
    apply hne
    apply Int.ofNat_inj.mp
    apply mul_left_cancel₀ (show (2:ℤ)^p ≠ 0 by positivity)
    unfold d at hz
    linear_combination e + hz
  have eq : (2:ℤ)^(p*q) * (d*T^[p*q] x+c) = 3^(k*q)*(d*x+c) := by
    induction q with
    | zero => simp
    | succ q ih =>
      have hpq : p*q+p ≤ t := by rwa [Nat.mul_succ] at hq
      have he := fix (T^[p*q] x) (by
        intro i hi
        have h := rep (p*q+i) (by omega)
        rw [Nat.mul_add_mod,Nat.mod_eq_of_lt hi, Nat.add_comm, Function.iterate_add_apply] at h
        exact h)
      specialize ih (by omega)
      rw [Nat.mul_succ p,Nat.mul_succ k,pow_add,pow_add,
        Nat.add_comm (p*q) p, Function.iterate_add_apply]
      linear_combination (2:ℤ)^(p*q)*he + (3:ℤ)^k*ih
  have hd' : 0 < d.natAbs := Int.natAbs_pos.mpr hd
  by_cases hs : 0 ≤ d
  · refine ⟨⟨rfl,k*q,Nat.mul_le_mul_right _ hk,d.natAbs,hd',hdb,c,?_,?_,?_⟩⟩
    · exact hc'
    · rwa [show (d.natAbs:ℤ) = d by omega]
    · rwa [show (d.natAbs:ℤ) = d by omega]
  · refine ⟨⟨rfl,k*q,Nat.mul_le_mul_right _ hk,d.natAbs,hd',hdb,-(c:ℤ),?_,?_,?_⟩⟩
    · rwa [Int.natAbs_neg,Int.natAbs_natCast]
    · rw [show (d.natAbs:ℤ) = -d by omega,neg_mul,← neg_add,neg_ne_zero]
      exact hn
    · rw [show (d.natAbs:ℤ) = -d by omega]
      linear_combination -eq


/-- Only repetitions which actually occur in the observed window are
excluded here. There is no restriction on later convergence. -/
def NoLocal (P x t : ℕ) := ∀ i p : ℕ, 0 < p → p ≤ P → i+p ≤ t →
  T^[p] (T^[i] x) ≠ T^[i] x

lemma NoLocal.shift {u v : ℕ} (h : NoLocal P x t) (ht : u+v ≤ t) :
    NoLocal P (T^[u] x) v := by
  intro i p hp hP hi
  rw [← Function.iterate_add_apply T i u]
  exact h (i+u) p hp hP (by omega)

lemma NoShort.within (h : NoShort P x) (t : ℕ) : NoLocal P x t :=
  fun i p hp hP _ => h i p hp hP

lemma noLocal_of_simple {P : ℕ} (h : Set.InjOn (fun i => T^[i] x) (Set.Iic t)) :
    NoLocal P x t := by
  intro i p hp _ hi he
  rw [← Function.iterate_add_apply] at he
  have e := h (x₁:=p+i) (x₂:=i)
    (show p+i ≤ t by omega) (show i ≤ t by omega) he
  omega

private lemma fragment (h : NoLocal P x t) (ht : t ≤ P) :
    Nonempty (Piece (2*P) x (T^[t] x) t) := by
  rcases Nat.eq_zero_or_pos t with rfl|hpos
  · exact ⟨⟨rfl,0,le_rfl,1,by decide,Nat.one_le_two_pow,1,Nat.one_le_two_pow,
        by simp; omega,by simp⟩⟩
  have rep : Repeats x t t := by
    intro i hi
    rw [Nat.mod_eq_of_lt hi]
  simpa using rep.piece (q:=1) hpos ht (by simp) (h 0 t hpos ht (by omega))

/-- Split off the last incomplete repetition of each segment. -/
lemma Tiling.local_chain (q : Tiling P n x t) (h : NoLocal P x t) :
    Chain (2*P) 0 (2*n) x (T^[t] x) t := by
  induction q with
  | nil => rw [mul_zero]; exact .nil (Nat.zero_le _)
  | @cons p x u n v hu hp hP rep tail ih =>
    specialize ih (h.shift (u:=u) le_rfl)
    let a := p*(u/p)
    let b := u%p
    have hab : a+b = u := by
      rw [Nat.add_comm]
      exact Nat.mod_add_div _ _
    obtain ⟨p1⟩ : Nonempty (Piece (2*P) x (T^[a] x) a) := by
      by_cases hpu : p ≤ u
      · exact rep.piece hp hP (Nat.mul_div_le u p) (h 0 p hp hP (by omega))
      · exact fragment (fun i j hj hp' hi => h i j hj hp' (by omega)) (by omega)
    obtain ⟨p2⟩ := fragment (h.shift (u:=a) (v:=b) (by omega))
      ((Nat.mod_lt u hp).le.trans hP)
    have he : T^[b] (T^[a] x) = T^[u] x := by
      rw [← Function.iterate_add_apply, Nat.add_comm, hab]
    have h2 : Chain (2*P) 0 2 x (T^[u] x) u := by
      have hh : Chain (2*P) 0 2 x (T^[b] (T^[a] x)) (a + (b+0)) :=
        .cons (Nat.zero_le _) p1 (.cons (Nat.zero_le _) p2 (.nil (Nat.zero_le _)))
      rw [he,Nat.add_zero,hab] at hh
      exact hh
    rw [show 2*(n+1) = 2 + 2*n by omega, show T^[u+v] x = T^[v] (T^[u] x) by
      rw [Nat.add_comm, Function.iterate_add_apply]]
    exact h2.append ih

lemma Tiling.chain (q : Tiling P n x t) (h : NoShort P x) :
    Chain (2*P) 0 (2*n) x (T^[t] x) t :=
  q.local_chain fun i p hp hP _ => h i p hp hP

end CollatzPieces
