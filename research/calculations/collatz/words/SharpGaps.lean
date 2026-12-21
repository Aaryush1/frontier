import ArithmeticGaps

/-!
# Matching finite examples with distinct parity tiles

Arbitrarily many blocks with odd markers and increasing strings of
even steps occur on both clocks, with no repeated state during either
prefix. The bit length needed is at most quadratic in the block count.
-/

namespace AffineGap
open CollatzPieces CollatzVisits CollatzConjecture

/-- Every length-w parity word occurs once in any 2^w consecutive
shortcut inputs. -/
lemma word_interval (w b : ℕ) :
    Function.Bijective (fun j : Fin (2^w) ↦ word w (b+j.val)) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_,by simp⟩
  have one (i j : Fin (2^w)) (he : word w (b+i.val) = word w (b+j.val)) :
      j.val ≤ i.val := by
    obtain ⟨k,c,_,_,hf⟩ := affine (b+i.val) w
    have ha := hf (b+i.val) (fun _ _ ↦ Iff.rfl)
    have hb := hf (b+j.val) (by
      intro n hn
      have hw := congrFun he.symm ⟨n,hn⟩
      simpa [word] using hw)
    have hd : 2^w ∣ j.val-i.val := by
      refine (Nat.Coprime.pow w k (by decide : Nat.Coprime 2 3)).dvd_of_dvd_mul_left ?_
      refine ⟨T^[w] (b+j.val) - T^[w] (b+i.val),?_⟩
      rw [Nat.mul_sub,Nat.mul_sub,ha,hb,Nat.add_sub_add_right,Nat.mul_add,Nat.mul_add,
        Nat.add_sub_add_left]
    by_contra! hlt
    have := Nat.le_of_dvd (Nat.sub_pos_of_lt hlt) hd
    omega
  intro i j he
  exact Fin.ext (Nat.le_antisymm (one j i he.symm) (one i j he))

private lemma Law.cycle_size {f : ℕ → ℕ} (hf : Law f) {x n : ℕ}
    (hn : 0 < n) (he : f^[n] x = x) : x ≤ 3^n := by
  obtain ⟨a,b,c,hab,_,_,hc,hb,hh⟩ := hf x n
  have hba : b ≤ a := hb (by rw [he])
  have ha : 0 < a := by omega
  have hs := hh x (fun _ _ ↦ Iff.rfl)
  rw [he] at hs
  have hd : ((3:ℤ)^b - 2^a) * x = -(c:ℤ) := by
    have ht : (2:ℤ)^a * x = 3^b * x + c := by exact_mod_cast hs
    linear_combination -ht
  have ht := congrArg Int.natAbs hd
  rw [Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_neg,Int.natAbs_natCast] at ht
  exact (Nat.le_mul_of_pos_left _ (Int.natAbs_pos.mpr (distinct_powers _ _ ha))).trans
    (ht.le.trans hc)

/-- A uniform elementary lower bound on the first self-intersection. -/
lemma Law.inj_initial {f : ℕ → ℕ} (hf : Law f) {x w : ℕ} (hx : 3^w < x) :
    Set.InjOn (fun i : ℕ ↦ f^[i] x) (Set.Iic w) := by
  have one (i j : ℕ) (hj : j ≤ w) (he : f^[i] x = f^[j] x) : j ≤ i := by
    by_contra! hi
    have hz := hf.cycle_size (Nat.sub_pos_of_lt hi)
      (x:=f^[i] x) (by rw [←Function.iterate_add_apply,Nat.sub_add_cancel hi.le,he])
    obtain ⟨a,b,c,_,ha,_,_,_,hh⟩ := hf x i
    have hs := hh x (fun _ _ ↦ Iff.rfl)
    apply hx.not_ge
    calc
      _ ≤ 3^b*x := Nat.le_mul_of_pos_left _ (by positivity)
      _ ≤ 3^b*x+c := Nat.le_add_right _ _
      _ = 2^a*f^[i] x := hs.symm
      _ ≤ 3^i*3^(j-i) := Nat.mul_le_mul ((Nat.pow_le_pow_left (by decide : 2 ≤ 3) a).trans
        (Nat.pow_le_pow_right (by decide) ha)) hz
      _ ≤ _ := by rw [←pow_add,Nat.add_sub_of_le hi.le]; exact Nat.pow_le_pow_right (by decide) hj
  intro i hi j hj he
  exact Nat.le_antisymm (one j i hi he.symm) (one i j hj he)

/-- Start times on the shortcut clock for rows consisting of one odd
step followed by i even steps. -/
def mark (i : ℕ) := tri (i+1)

/-- On the ordinary clock there is one extra halving in each row. -/
def rawMark (i : ℕ) := mark i+i

lemma mark_next (i : ℕ) : mark (i+1) = mark i+1+i := by
  unfold mark
  rw [tri_succ (i+1)]
  omega

lemma rawMark_next (i : ℕ) : rawMark (i+1) = rawMark i+2+i := by
  unfold rawMark
  rw [mark_next]
  omega

lemma mark_mono : StrictMono mark := strictMono_nat_of_lt_succ (fun i ↦ by
  rw [mark_next];omega)

def OddRows (x L : ℕ) : Prop :=
  ∀ i ≤ L, ¬Even (T^[mark i] x) ∧ ∀ j < i, Even (T^[mark i+1+j] x)

private lemma odd_rows (L b : ℕ) :
    ∃ x : ℕ, b ≤ x ∧ x < b+2^(mark (L+1)) ∧ OddRows x L := by
  classical
  let w := mark (L+1)
  let y (i : Fin w) := decide (¬∃ j, mark j = i.val)
  obtain ⟨j,hj⟩ := (word_interval w b).surjective y
  refine ⟨b+j.val,by omega,by unfold w at *;omega,?_⟩
  have he (n : ℕ) (hn : n < w) : Even (T^[n] (b+j.val)) ↔ ¬∃ i, mark i = n := by
    have h := congrFun hj ⟨n,hn⟩
    exact decide_eq_decide.mp h
  intro i hi
  have hi' : mark (i+1) ≤ w := mark_mono.monotone (by omega)
  rw [mark_next] at hi'
  refine ⟨fun hh ↦ (he _ (by omega)).mp hh ⟨i,rfl⟩,?_⟩
  intro k hk
  apply (he _ (by omega)).mpr
  rintro ⟨m,hm⟩
  rcases le_or_gt m i with h|h
  · have := mark_mono.monotone h; omega
  have h' := mark_mono.monotone (Nat.succ_le_of_lt h)
  rw [mark_next] at h'
  omega

namespace OddRows

variable {x L : ℕ} (h : OddRows x L)

include h

lemma shortcut : Prefix (Trace T x) 1 1 mark L := by
  refine ⟨fun _ ↦ false,fun _ ↦ true,by decide,by decide,?_,?_,?_⟩
  · intro i _
    rw [mark_next,one_mul]
  · intro i hi k hk
    simp [Nat.eq_zero_of_le_zero (by omega : k ≤ 0),Trace,(h i hi).1]
  intro i hi j hj k hk
  simp [Nat.eq_zero_of_le_zero (by omega : k ≤ 0),Trace,(h i hi).2 j hj]

private lemma row (i : ℕ) (hi : i ≤ L) (j : ℕ) (hj : j ≤ i) :
    collatzStep^[2+j] (T^[mark i] x) = T^[mark i+1+j] x := by
  induction j with
  | zero =>
    rw [add_zero,add_zero,Function.iterate_succ_apply']
    change collatzStep (collatzStep (T^[mark i] x)) = _
    have ho := (h i hi).1
    have he : Even (collatzStep (T^[mark i] x)) := by
      rw [collatzStep,if_neg ho,Nat.even_iff]
      rw [Nat.even_iff] at ho
      omega
    rw [collatzStep,if_pos he,collatzStep,if_neg ho,Function.iterate_succ_apply',T,if_neg ho]
  | succ j ih =>
    rw [←add_assoc,Function.iterate_succ_apply',ih (by omega),←add_assoc,
      Function.iterate_succ_apply' T,collatzStep,T,if_pos ((h i hi).2 j hj)]
    simp only [if_pos ((h i hi).2 j hj)]

private lemma start (i : ℕ) (hi : i ≤ L) :
    collatzStep^[rawMark i] x = T^[mark i] x := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [rawMark_next,mark_next,add_assoc (rawMark i),add_comm (rawMark i),
      Function.iterate_add_apply,ih (by omega)]
    exact h.row i (by omega) i le_rfl

lemma ordinary : Prefix (Trace collatzStep x) 2 1 rawMark L := by
  refine ⟨fun k ↦ decide (k=1),fun _ ↦ true,by decide,by decide,?_,?_,?_⟩
  · intro i _
    rw [rawMark_next,one_mul]
  · intro i hi k hk
    have ho := (h i hi).1
    interval_cases k
    · simp [Trace,h.start i hi,ho]
    have he : Even (collatzStep (T^[mark i] x)) := by
      rw [collatzStep,if_neg ho,Nat.even_iff]
      rw [Nat.even_iff] at ho
      omega
    simp [Trace,Function.iterate_succ_apply',h.start i hi,he]
  intro i hi j hj k hk
  rw [Nat.eq_zero_of_le_zero (by omega : k ≤ 0),add_zero,one_mul,Trace,
    add_assoc (rawMark i),add_comm (rawMark i),Function.iterate_add_apply,h.start i hi,
    h.row i hi j hj.le]
  exact decide_eq_true ((h i hi).2 j hj)

end OddRows

/-- Lower bound for the same family, without a no-collision assumption. -/
theorem odd_rows_bound {x r B : ℕ} (hr : 0 < r) (hx : x ≤ 2^B)
    (h : OddRows x (10*r+1)) : r*r ≤ 4*(B+7)+208*r := by
  have hp : ¬Function.IsPeriodicPt T (Nat.gcd 1 1) (T^[mark 0] x) := by
    intro he
    have h₁ : T x = x := he
    have h₂ : ¬Even x := (h 0 (by omega)).1
    have h₃ := peel_odd h₂
    omega
  have hu := (shortcut_law.finite_schedule h.shortcut (B:=B) hx hr le_rfl).resolve_left hp
  nlinarith

lemma rawMark_length (L : ℕ) : 2*rawMark (L+1)+2 = (L+2)*(L+3) := by
  unfold rawMark mark
  have h := twice_tri (L+1)
  nlinarith

theorem sharp_examples (L : ℕ) :
    ∃ x : ℕ, 0 < x ∧ x < 2^((L+2)*(L+3)) ∧ OddRows x L ∧
      Prefix (Trace T x) 1 1 mark L ∧ Prefix (Trace collatzStep x) 2 1 rawMark L ∧
      Set.InjOn (fun i ↦ T^[i] x) (Set.Iic (mark (L+1))) ∧
      Set.InjOn (fun i ↦ collatzStep^[i] x) (Set.Iic (rawMark (L+1))) := by
  let w := rawMark (L+1)
  obtain ⟨x,hl,hu,h⟩ := odd_rows L (3^w+1)
  have hm : mark (L+1) ≤ w := Nat.le_add_right _ _
  have ht : 3^(mark (L+1)) ≤ (3:ℕ)^w := Nat.pow_le_pow_right (by decide) hm
  refine ⟨x,Nat.lt_of_lt_of_le (Nat.succ_pos _) hl,?_,h,h.shortcut,h.ordinary,shortcut_law.inj_initial (by omega),
    ordinary_law.inj_initial hl⟩
  have h₁ : (3:ℕ)^w ≤ 2^(2*w) := by rw [pow_mul]; exact Nat.pow_le_pow_left (by decide) _
  have h₂ : (2:ℕ)^(mark (L+1)) ≤ 2^(2*w) := Nat.pow_le_pow_right (by decide) (by omega)
  have h₃ : 0 < (2:ℕ)^(2*w) := by positivity
  rw [←rawMark_length]
  change x < 2^(2*w+2)
  rw [pow_add]
  omega

end AffineGap
