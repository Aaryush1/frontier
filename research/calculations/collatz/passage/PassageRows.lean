import PassageLabel
/-!
# Approximate dilation laws outside short exceptional sets

The same constant works for all labels, barriers, tests and both clocks.
The proof only counts failed synchronous mergers at bounded gaps.
-/
open Finset Real
namespace CollatzVisits.Passage
noncomputable section
open scoped Classical

def Scale {α : Type*} (p : ℕ) (S : α → α) (d : ℕ) (R : α → α) : Prop :=
  (d = 2 ∧ R = S) ∨ (d = p ∧ R = id)

def bad {α : Type*} (l : ℕ → α) (d r X Y : ℕ) :=
  (Ico X Y).filter (fun i => l (d*i) ≠ l (d*i+r))

def rows {α : Type*} (l : ℕ → α) (R : α → α) (d r X Y : ℕ) :=
  (Ico X Y).filter (fun i => l (d*i+r) ≠ R (l i))

variable {α : Type*} {F : ℕ → ℕ} {p M n d r X Y : ℕ} {S R : α → α} {l : ℕ → α}

lemma barrier (hx : 2^n*(M+1) ≤ X) : M < X ∧ 2^n ≤ X := by
  constructor
  · exact le_trans (le_mul_of_one_le_left (Nat.zero_le _) (one_le_pow₀ (by decide))) hx
  exact le_trans (le_mul_of_one_le_right (Nat.zero_le _) (by omega)) hx

lemma Scale.bound (hd : Scale p S d R) (hf : clock F p) : 1 ≤ d ∧ d ≤ 6 := by
  have := hf.bound
  rcases hd with ⟨rfl,_⟩|⟨rfl,_⟩ <;> omega

lemma bad_le (hl : Label F M S l) (hf : clock F p) (hd : 1 ≤ d ∧ d ≤ 6)
    (hx : 2^n*(M+1) ≤ X) (hy : Y ≤ 6*X) :
    (bad l d r X Y).card ≤ Twins.failures F n 0 1 r (36*X) := by
  apply card_le_card_of_injOn (fun i => d*i)
  · intro i hi
    obtain ⟨hi,he⟩ := mem_filter.mp hi
    obtain ⟨hlow,hup⟩ := mem_Ico.mp hi
    apply mem_filter.mpr
    refine ⟨mem_range.mpr ?_,?_⟩
    · have := Nat.mul_le_mul_right i hd.2
      dsimp
      omega
    simp only [zero_add,one_mul]
    have := le_mul_of_one_le_left (Nat.zero_le i) hd.1
    exact fun eq => he (hl.merge hf (by omega) (by omega) eq)
  exact fun _ _ _ _ he => Nat.eq_of_mul_eq_mul_left hd.1 he

lemma rows_subset (hl : Label F M S l) (hf : clock F p) (hd : Scale p S d R)
    (hx : M < X) : rows l R d r X Y ⊆
    (bad l d r X Y ∪ bad l p (pivot p) X Y) ∪ bad l 2 1 X Y := by
  intro i hi
  obtain ⟨hi,he⟩ := mem_filter.mp hi
  have hxi := hx.trans_le (mem_Ico.mp hi).1
  by_contra h
  simp only [mem_union,bad,mem_filter,hi,true_and,not_or,ne_eq,not_not] at h
  apply he
  rw [←h.1.1]
  rcases hd with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact hl.double hf hxi
  rw [h.1.2]
  exact hl.odd hf hxi h.2

lemma bad_bound (α : Type*) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ {F : ℕ → ℕ} {p M n d r X Y : ℕ} {S : α → α} {l : ℕ → α},
    Label F M S l → clock F p → 1 ≤ d ∧ d ≤ 6 → r < 6 → 2^n*(M+1) ≤ X → Y ≤ 6*X →
      √((n:ℝ)+1) * (bad l d r X Y).card ≤ C * X := by
  obtain ⟨C,hC,hb⟩ := Twins.synchronous_upper
  refine ⟨72*C,by linarith,fun {F} {p M n d r X Y} {S} {l} hl hf hd hr hx hy => ?_⟩
  have hx' : 2^(n/2) ≤ 36*X := by
    have hu := (barrier hx).2
    have := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.div_le_self n 2)
    omega
  have h := hb F hf.kind n 0 1 r (36*X) 3 (by decide) hx' (by omega)
  have hs : √((3:ℝ)+1) = 2 := by norm_num
  push_cast at h
  rw [hs] at h
  exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (bad_le hl hf hd hx hy))
    (sqrt_nonneg _)).trans (by linarith)

lemma rows_bound (α : Type*) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ {F : ℕ → ℕ} {p M n d r X Y : ℕ} {S R : α → α} {l : ℕ → α},
    Label F M S l → clock F p → Scale p S d R → r < d → 2^n*(M+1) ≤ X → Y ≤ 6*X →
      √((n:ℝ)+1) * (rows l R d r X Y).card ≤ C * X := by
  obtain ⟨C,hC,hb⟩ := bad_bound α
  refine ⟨3*C,by linarith,fun {F} {p M n d r X Y} {S R} {l} hl hf hd hr hx hy => ?_⟩
  obtain ⟨hp,hq,hv⟩ := hf.bound
  have hc := (card_le_card (rows_subset (r:=r) (Y:=Y) hl hf hd (barrier hx).1)).trans
    ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
  have h₁ := hb hl hf (hd.bound hf) (hr.trans_le (hd.bound hf).2) hx hy
  have h₂ := hb hl hf (d:=p) ⟨by omega,hq⟩ (hv.trans_le hq) hx hy
  have h₃ := hb hl hf (d:=2) (r:=1) (by decide) (by decide) hx hy
  apply (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hc) (sqrt_nonneg ((n:ℝ)+1))).trans
  push_cast
  linarith

end
end CollatzVisits.Passage
