import LiftBound

/-!
# Realizing the light words above any starting point

Affine lifts preserve the prefix counts and the correction term exactly.
-/
open Finset Real
open scoped Classical
namespace CollatzVisits.Critical.Edge.Ballot
noncomputable section

def offset (M m y : ℕ) := M/2^m + if y < M%2^m then 1 else 0
def rep (M m y : ℕ) := 2^m * offset M m y + y

lemma rep_range {M m y : ℕ} (hy : y < 2^m) :
    rep M m y ∈ Ico M (M+2^m) := by
  have hv := Nat.mod_add_div M (2^m)
  have hh := Nat.mod_lt M (show 0 < 2^m by positivity)
  rw [mem_Ico,rep,offset,mul_add]
  split <;> simp only [mul_one,mul_zero] <;> omega

lemma rep_residue {M m y : ℕ} (hy : y < 2^m) : rep M m y % 2^m = y := by
  rw [rep,Nat.mul_add_mod,Nat.mod_eq_of_lt hy]

lemma rep_prefix (M y : ℕ) {i m : ℕ} (hi : i ≤ m) :
    odds i (rep M m y) = odds i y := by
  obtain ⟨u,hu⟩ := Nat.pow_dvd_pow 2 hi
  rw [rep,hu,mul_assoc]
  exact (lift_block _ _ _).1

lemma rep_error (M m y : ℕ) : liftError m (rep M m y) = liftError m y := by
  apply Nat.add_right_cancel (m:=3^(odds m (rep M m y))*rep M m y)
  rw [lift_error_id,rep_prefix M y (le_refl m),rep,(lift_block _ _ _).2]
  rw [mul_add (2^m),←lift_error_id m y]
  ring

lemma target_slope (m : ℕ) : 3^(target m) ≤ 9 * 2^m := by
  have hv := target_upper m
  rw [p,← mul_div_assoc,← sub_le_iff_le_add,le_div_iff₀ (log_pos (by norm_num))] at hv
  have hh : (3:ℝ)^(target m) ≤ 3^2 * 2^m := by
    rw [←log_le_log_iff (by positivity) (by positivity),log_pow,log_mul (by positivity)
      (by positivity),log_pow,log_pow]
    push_cast
    linarith
  norm_num at hh
  exact_mod_cast hh

def chosen (M m : ℕ) := (light m).image (rep M m)

lemma light_mem {y m : ℕ} (h : y ∈ light m) :
    y < 2^m ∧ stays m y ∧ odds m y = target m := by
  simpa only [exactStays,mem_filter,mem_range] using (mem_filter.mp h).1

lemma chosen_data {M m x : ℕ} (hx : x ∈ chosen M m) :
    x ∈ Ico M (M+2^m) ∧ stays m x ∧ odds m x = target m ∧
      liftError m x < 3^(target m) * diameter := by
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
  obtain ⟨ha,hb,hc⟩ := light_mem hy
  refine ⟨rep_range ha,?_,(rep_prefix M y le_rfl).trans hc,?_⟩
  · intro j hj hm
    rw [rep_prefix M y hm]
    exact hb j hj hm
  rw [rep_error,←hc]
  exact light_error hy

lemma chosen_endpoint {M m x : ℕ} (hx : x ∈ chosen M m) :
    T^[m] x < 9*(x+diameter) := by
  obtain ⟨_,_,hq,he⟩ := chosen_data hx
  apply Nat.lt_of_mul_lt_mul_left (a:=2^m)
  rw [←lift_error_id,hq]
  calc
    _ < 3^(target m) * diameter + 3^(target m) * x := Nat.add_lt_add_right he _
    _ = 3^(target m) * (x+diameter) := by ring
    _ ≤ 9 * 2^m * (x+diameter) := Nat.mul_le_mul_right _ (target_slope m)
    _ = _ := by ring

lemma chosen_card (M m : ℕ) : (chosen M m).card = (light m).card := by
  apply card_image_of_injOn
  intro x hx y hy hxy
  exact (rep_residue (M:=M) (light_mem hx).1).symm.trans
    ((congrArg (· % 2^m) hxy).trans (rep_residue (light_mem hy).1))

end
end CollatzVisits.Critical.Edge.Ballot
