import Round

/-!
# Geometric improvement with each additional pass
-/
open Finset Real
open scoped Classical
namespace CollatzVisits.Critical.Edge.Synchronous
noncomputable section

variable {M L Q r m k : ℕ} {S : Finset ℕ}

lemma rate_shift (m d : ℕ) : rate m ≤ (2:ℝ)^d * rate (d+m) := by
  have hr := R_pos
  have hw := weight_mono (by norm_num : (0:ℝ) ≤ 3/2) (Nat.le_add_left m d)
  have hb : R ≤ 2 := by linarith [entropy_improvement]
  rw [rate,rate,pow_add]
  field_simp
  rw [mul_comm ((2:ℝ)^d)]
  exact mul_le_mul hw (pow_le_pow_left₀ hr.le hb _) (by positivity) (weight_pos _ _).le

lemma safe_stage (hc : close m S) (L : ℕ) :
    rate m * (S.filter (relaxed L m)).card ≤ 1/4*budget L := by
  have h1 := Nat.cast_le (α:=ℝ) |>.mpr (relaxed_count hc L)
  have h2 := mul_le_mul (rate_shift m (48*L)) h1
    (Nat.cast_nonneg _) (mul_nonneg (by positivity) (rate_pos _).le)
  apply h2.trans
  rw [mul_assoc]
  have hh := mul_le_mul_of_nonneg_left (bridge_cost (48*L+m)) (by positivity : 0 ≤ (2:ℝ)^(48*L))
  apply hh.trans
  rw [budget,mul_left_comm (1/4:ℝ)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  unfold localAllowance
  linarith

lemma stage.next (prev : stage M r Q) (h : 48*Q ≤ 53*L) : stage M (r+1) L := by
  intro m hm S hc hp
  have hh := Nat.cast_le (α:=ℝ) |>.mpr ((card_le_card (cover_relaxed S m L)).trans
    (card_union_le _ _))
  rw [Nat.cast_add] at hh
  apply (mul_le_mul_of_nonneg_left hh (rate_pos _).le).trans
  rw [mul_add]
  linarith only [safe_stage hc L,failures_stage prev h hm hc hp]

lemma close_card (hc : close m S) : S.card ≤ 2^m := by
  rw [←card_range (2^m)]
  apply card_le_card_of_injOn (fun y ↦ y%2^m)
  · intro y _
    exact mem_range.mpr (Nat.mod_lt _ (by positivity))
  intro y hy z hz he
  exact le_antisymm (mod_order (hc _ hy _ hz) he) (mod_order (hc _ hz _ hy) he.symm)

lemma initial_bound (hc : close m S) :
    rate m * S.card ≤ (2:ℝ)^m * localAllowance := by
  have hh : (S.card:ℝ) ≤ 2^m := by exact_mod_cast close_card hc
  have ha : rate m ≤ localAllowance := by
    have ht := one_le_pow₀ (show (1:ℝ) ≤ m+1 by simp) (n:=3)
    have hv := le_mul_of_one_le_right (rate_pos m).le ht
    apply hv.trans
    apply (rate_error m).trans
    unfold localAllowance
    linarith [bridgePrice_pos]
  rw [mul_comm]
  exact mul_le_mul hh ha (rate_pos _).le (by positivity)

lemma stage.zero (hm : M ≤ 48*L) : stage M 0 L := by
  intro m h S hc _
  exact (initial_bound hc).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (h.trans hm))
      localAllowance_pos.le)

def ratio : ℝ := 48/53

lemma ratio_pos : 0 < ratio := by norm_num [ratio]

lemma ratio_halves : ratio^7 ≤ 1/2 := by norm_num [ratio]

lemma decay_step {x : ℝ} (hx : 0 ≤ x) : 48*(⌊x⌋₊+11) ≤ 53*(⌊ratio*x⌋₊+11) := by
  have hh := Nat.floor_le hx
  have ht := Nat.lt_floor_add_one (ratio*x)
  unfold ratio at ht
  suffices (48:ℝ)*(⌊x⌋₊+11) ≤ 53*(⌊ratio*x⌋₊+11) by exact_mod_cast this
  unfold ratio
  linarith

theorem stage.iterate {x : ℝ} (hx : 0 ≤ x) (init : stage M 0 (⌊x⌋₊+11)) (r : ℕ) :
    stage M r (⌊ratio^r*x⌋₊+11) := by
  induction r with
  | zero => simpa
  | succ r ih =>
    rw [pow_succ',mul_assoc]
    exact ih.next (decay_step (mul_nonneg (pow_nonneg ratio_pos.le _) hx))

lemma stage.short (h : (M:ℝ) < 48*2^k) : stage M (7*k) 11 := by
  let x := (M:ℝ)/48
  have hx : 0 ≤ x := by unfold x;positivity
  have hb : M ≤ 48*(⌊x⌋₊+11) := by
    suffices (M:ℝ) ≤ 48*(⌊x⌋₊+11) by exact_mod_cast this
    have h1 := Nat.lt_floor_add_one x
    unfold x at *
    linarith
  have hk : ratio^(7*k)*x < 1 := by
    have hr := ratio_pos
    rw [pow_mul]
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) ratio_halves k) hx)
    unfold x
    rw [one_div,inv_pow,inv_mul_lt_iff₀ (by positivity)]
    linarith
  have ha := stage.iterate hx (stage.zero hb) (7*k)
  rw [Nat.floor_eq_zero.mpr hk] at ha
  exact ha

end
end CollatzVisits.Critical.Edge.Synchronous
