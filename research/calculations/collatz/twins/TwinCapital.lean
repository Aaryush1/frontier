import TwinBond
import TwinAbsorb
/-!
# A supermartingale paying for survival at low heights

When the signed offset is small at height zero, neither displacement
nor altitude need decrease. A fixed bounded correction pays for this
region using the explicit short paths to a joint meeting.
-/
open Real
namespace CollatzVisits.Twins
noncomputable section

lemma height_le_cost (M : ℕ) (s : S) : height s ≤ cost M s := by
  have h : 0 ≤ waiting M s.1 s.2 := by
    unfold waiting
    exact mul_nonneg (mul_nonneg (by norm_num) (charge_pos _ _)) (by positivity)
  unfold height cost bank bond
  linarith [capital_ge M s.1,mul_nonneg (disc_pos s.1).le (weight_nonneg s)]

lemma cost_bound (M : ℕ) (s : S) : cost M s ≤ 2100000 * (height s + 1) + weight s := by
  have h : (hold s.1 s.2 : ℝ) ≤ 4 * ((s.1:ℝ) + 1) := by
    exact_mod_cast (hold_le s.1 s.2).trans (delay_le s.1)
  have hc := mul_le_mul_of_nonneg_right (charge_le M s.1)
    (Nat.cast_nonneg (α:=ℝ) (hold s.1 s.2))
  unfold cost height bank bond waiting
  linarith [capital_le M s.1, Nat.cast_nonneg (α:=ℝ) s.1,
    mul_le_mul_of_nonneg_right (disc_le s.1) (weight_nonneg s)]

def total (a : ℝ) (t M : ℕ) (s : S) := cost M s + a * reserve t s

def bulk (s : S) := height s + weight s + 1

variable {a : ℝ} {t M : ℕ}

lemma total_lower (ha : 0 ≤ a) (t M : ℕ) (s : S) : height s ≤ total a t M s :=
  (height_le_cost M s).trans (le_add_of_nonneg_right (mul_nonneg ha (reserve_nonneg t s)))

lemma total_upper (ha : 0 ≤ a) (t M : ℕ) (s : S) :
    total a t M s ≤ (2100000 + a*t) * bulk s := by
  unfold total bulk
  have h := mul_nonneg ha (Nat.cast_nonneg (α:=ℝ) t)
  linarith [cost_bound M s,weight_nonneg s,mul_le_mul_of_nonneg_left (reserve_le t s) ha,
    mul_nonneg h (height_nonneg s),mul_nonneg h (weight_nonneg s)]

lemma total_step (ha : 0 ≤ a) (t M : ℕ) (s : S) :
    run 1 (total a t M) s ≤ total a t M s + (run 1 (cost M) s - cost M s) := by
  unfold total
  rw [run_add 1 (cost M) (fun z => a*reserve t z),run_scale 1 (reserve t)]
  linarith [mul_le_mul_of_nonneg_left (reserve_contract t s) ha]

lemma total_reflect (ha : 0 ≤ a) (M : ℕ) {k : ℤ} (hk : k % 2 ≠ 0)
    (h : ∀ i : ℤ, i.natAbs ≤ 200000000^2 → 2300000 ≤ a*(1 - run t live (0,i))) :
    run 1 (total a t M) (0,k) ≤ total a t M (0,k) - 1 := by
  by_cases hsmall : k.natAbs ≤ 200000000^2
  · have hl : live (0,k) = 1 := live_of_ne (by simp;omega)
    unfold total
    rw [run_add 1 (cost M) (fun z => a*reserve t z),run_scale 1 (reserve t),
      reserve_step,hl]
    linarith [cost_reflect M hk,h k hsmall,weight_nonneg (0,k)]
  have hlarge : (200000000:ℝ)^2 ≤ (k.natAbs:ℝ) := by
    exact_mod_cast (le_of_lt (lt_of_not_ge hsmall))
  have hw : 200000000 ≤ weight (0,k) := by
    have he : weight (0,k)^2 = k.natAbs := by simp [weight_sq,offset]
    nlinarith [weight_nonneg (0,k)]
  linarith [total_step ha t M (0,k),cost_reflect M hk]

lemma total_decrease (ha : 0 ≤ a)
    (h : ∀ i : ℤ, i.natAbs ≤ 200000000^2 → 2300000 ≤ a*(1 - run t live (0,i)))
    (s : S) (hs : s ≠ (0,0)) :
    run 1 (total a t M) s ≤ total a t M s - charge M s.1 / 100 := by
  obtain ⟨m,k⟩ := s
  cases m with
  | succ m =>
    have h1 := total_step ha t M (m+1,k)
    have h2 := cost_above M (m+1,k) (Nat.succ_pos m)
    simp only at h2 ⊢
    linarith [charge_pos M (m+1)]
  | zero =>
    have h1 := total_step ha t M (0,k)
    simp only
    by_cases hk : k % 2 = 0
    · have h0 : k ≠ 0 := by simpa using hs
      linarith [weight_ge_one h0,cost_flat M hk,charge_le M 0]
    linarith [total_reflect ha M hk h,charge_le M 0]

structure Good (M : ℕ) (C : ℝ) (F : S → ℝ) : Prop where
  lower : ∀ s, height s ≤ F s
  upper : ∀ s, F s ≤ C * bulk s
  drops : ∀ s, run 1 F s ≤ F s
  pays : ∀ s, M * live s + (100 * (M:ℝ)^2) * run 1 F s ≤ F s + (100 * (M:ℝ)^2) * F s

lemma good_of_decrease {F : S → ℝ} {C : ℝ} (hM : 0 < M)
    (h1 : ∀ s, height s ≤ F s) (h2 : ∀ s, F s ≤ C * bulk s)
    (hd : ∀ s, s ≠ (0,0) → run 1 F s ≤ F s - charge M s.1 / 100) : Good M C F := by
  have drop (s : S) : run 1 F s ≤ F s := by
    by_cases hs : s = (0,0)
    · simp [hs]
    linarith [hd s hs,charge_pos M s.1]
  refine ⟨h1,h2,drop,fun s => ?_⟩
  have hu := (height_nonneg s).trans (h1 s)
  have h3 := mul_le_mul_of_nonneg_left (drop s) (sq_nonneg (M:ℝ))
  by_cases hs : s = (0,0)
  · have hl : live s = 0 := by simp [hs]
    rw [hl]
    linarith
  rw [live_of_ne hs,mul_one]
  by_cases hr : s.1 < M
  · have hp : 0 < (M:ℝ) := by positivity
    have h : (1:ℝ) ≤ charge M s.1 * M := (div_le_iff₀ hp).mp (charge_lower hr)
    linarith [mul_le_mul_of_nonneg_right h hp.le,
      mul_le_mul_of_nonneg_left (hd s hs) (sq_nonneg (M:ℝ))]
  have hl : (M:ℝ) ≤ height s := by unfold height; exact_mod_cast (le_of_not_gt hr)
  linarith [h1 s]

theorem capital_exists : ∃ C : ℝ, 1 ≤ C ∧ ∀ M : ℕ, 0 < M → ∃ F, Good M C F := by
  obtain ⟨t,ε,hε,h⟩ := finite_success (200000000^2)
  let a := 2300000/ε
  have ha : 0 ≤ a := by unfold a; positivity
  have hb (i : ℤ) (hi : i.natAbs ≤ 200000000^2) :
      2300000 ≤ a*(1-run t live (0,i)) := by
    have hh : a * ε = 2300000 := div_mul_cancel₀ _ hε.ne'
    linarith [h i hi,mul_le_mul_of_nonneg_left (h i hi) ha]
  refine ⟨2100000+a*t,by linarith [mul_nonneg ha (Nat.cast_nonneg (α:=ℝ) t)],
    fun M hM => ⟨total a t M, ?_⟩⟩
  exact good_of_decrease hM (total_lower ha _ _) (total_upper ha _ _) (total_decrease ha hb)

end
end CollatzVisits.Twins
