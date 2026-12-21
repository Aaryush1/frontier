import WindowSpread
/-!
# A lower bound from two extreme labels

The two labels at heights 0 and m need the difference of their odd
counts to return to zero. The first and third moments of the pair walk
make this quantitative for a whole window.
-/
open Finset Real
namespace CollatzVisits.Windows
noncomputable section

variable {B : Family} {m n H : ℕ} {p q : Label}

lemma gap_le_multiple (hp : p ∈ B) (hq : q ∈ B) (n i : ℕ) :
    gap n i p q ≤ multiple (population n i B) := by
  rw [gap]
  split
  · unfold multiple;split <;> norm_num
  next h =>
    have h1 : 1 < population n i B :=
      one_lt_card.mpr ⟨_,mem_image_of_mem _ hp,_,mem_image_of_mem _ hq,h⟩
    rw [multiple,if_pos h1]

lemma chance_gap (hp : p ∈ B) (hq : q ∈ B) (hj : p.1 ≤ q.1) (n : ℕ) :
    Twins.run n Twins.live (link p q) ≤ batch n (seen multiple) B := by
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < 2^n)
  rw [← sum_plain,← gap_sum hj]
  exact sum_le_sum (fun i _ => gap_le_multiple hp hq n i)

lemma lower_wide (hw : wide 0 m B) (hm : 0 < m) (n : ℕ) :
    (m:ℝ) ≤ √((m:ℝ)^2 + 3*n) * batch n (seen multiple) B := by
  obtain ⟨p,hp,h0⟩ := hw.point 0 (by omega)
  obtain ⟨q,hq,h1⟩ := hw.point m (by omega)
  have hx : Twins.height (link p q) = m := by simp [Twins.height,link,h0,h1]
  have hy : Twins.floorH (link p q) = m := by
    rw [Twins.floorH,hx,max_eq_right (by exact_mod_cast hm : (1:ℝ) ≤ m)]
  have he := (Twins.height_ge n (link p q)).trans (Twins.first_le n _)
  rw [hx,hy,mul_comm] at he
  exact he.trans (mul_le_mul_of_nonneg_left (chance_gap hp hq (by omega) n) (sqrt_nonneg _))

theorem survive (hh : 2^m ≤ H) (hm : 0 < m) (n : ℕ) :
    (m:ℝ) ≤ √((m:ℝ)^2 + 3*n) * batch (m+n) (seen multiple) (window H) := by
  have hp : 0 < √((m:ℝ)^2 + 3*n) := by positivity
  rw [mul_comm,← div_le_iff₀ hp]
  apply window.propagate hh
  intro D hd
  rw [div_le_iff₀ hp,mul_comm]
  exact lower_wide hd hm n

lemma onset (hh : 2^m ≤ H) (hn : n ≤ m) (hn' : 0 < n) :
    batch n (seen multiple) (window H) = 1 := by
  apply le_antisymm (multiple_le_one _ _)
  have hx := survive ((Nat.pow_le_pow_right (by decide : 0 < 2) hn).trans hh) hn' 0
  have hpos : 0 < (n:ℝ) := by exact_mod_cast hn'
  rw [Nat.cast_zero,mul_zero,add_zero,sqrt_sq hpos.le,add_zero] at hx
  exact (one_le_of_le_mul_left₀ hpos hx)

end
end CollatzVisits.Windows
