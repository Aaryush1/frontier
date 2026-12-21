import PassageExponents
import PassageBounds
/-!
# Comparing ordinary means on nearby dyadic shells
-/
open Finset Real
namespace CollatzVisits.Passage
noncomputable section

def avg (f : ℕ → ℝ) (X : ℕ) := H false f X (2*X)

variable {K X Y a b : ℕ} {f : ℕ → ℝ}

lemma mul_avg (f : ℕ → ℝ) (hx : 0 < X) :
    X * avg f X = ∑ i ∈ Ico X (2*X),f i := by
  rw [avg,H_count,mul_div_cancel₀ _ (by positivity : (X:ℝ) ≠ 0)]

lemma avg_le (hf : Test f) (hx : 0 < X) : |avg f X| ≤ 1 := by
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (X:ℝ))
  rw [←abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) X),←abs_mul,mul_avg f hx,
      abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) X),mul_one]
  exact (interval_le hf.abs _ _).trans (by rw [show 2*X-X=X by omega])

lemma shifted_sum (hf : Test f) (hy : Y ≤ X) :
    |(∑ i ∈ Ico X (2*X),f i) - ∑ i ∈ Ico Y (2*Y),f i| ≤ 3*((X:ℝ)-Y) := by
  have he : (∑ i ∈ Ico X (2*X),f i) - ∑ i ∈ Ico Y (2*Y),f i =
      (∑ i ∈ Ico (2*Y) (2*X),f i) - ∑ i ∈ Ico Y X,f i := by
    linarith [sum_Ico_consecutive f hy (show X ≤ 2*X by omega),
      sum_Ico_consecutive f (show Y ≤ 2*Y by omega) (show 2*Y ≤ 2*X by omega)]
  rw [he]
  apply (abs_sub _ _).trans
  have h₁ := interval_le hf.abs (2*Y) (2*X)
  have h₂ := interval_le hf.abs Y X
  rw [Nat.cast_sub (by omega : 2*Y ≤ 2*X)] at h₁
  rw [Nat.cast_sub hy] at h₂
  push_cast at h₁
  linarith

lemma avg_regular (hf : Test f) (hy : 0 < Y) (hx : Near K X Y) :
    K * |avg f X - avg f Y| ≤ 4 := by
  obtain ⟨hl,hu⟩ := hx
  have hp := hy.trans_le hl
  have he : (X:ℝ) * (avg f X - avg f Y) =
      (X * avg f X - Y * avg f Y) - ((X:ℝ)-Y)*avg f Y := by ring
  have h : (X:ℝ) * |avg f X - avg f Y| ≤ 4*((X:ℝ)-Y) := by
    rw [←abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) X),←abs_mul,he,mul_avg f hp,mul_avg f hy,
      abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) X)]
    apply (abs_sub _ _).trans
    have ha : 0 ≤ (X:ℝ)-Y := sub_nonneg.mpr (Nat.cast_le.mpr hl)
    rw [abs_mul,abs_of_nonneg ha]
    linarith [shifted_sum hf hl,mul_le_of_le_one_right ha (avg_le hf hy)]
  have h₁ : (K:ℝ)*X ≤ (K+1)*(Y:ℝ) := by exact_mod_cast hu
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (X:ℝ))
  linarith [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α:=ℝ) K),show (Y:ℝ) ≤ X by exact_mod_cast hl]

lemma avg_near (hf : Test f) (hx : 0 < X) (hp : 0 < b) (hk : Near K a b) :
    K * |avg f (a*X) - avg f (b*X)| ≤ 4 := by
  apply avg_regular hf (by positivity)
  exact ⟨Nat.mul_le_mul_right X hk.1,by rw [←mul_assoc K a,←mul_assoc (K+1) b];exact Nat.mul_le_mul_right X hk.2⟩

end
end CollatzVisits.Passage
