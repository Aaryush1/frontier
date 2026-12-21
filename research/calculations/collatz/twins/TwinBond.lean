import TwinCharge
import TwinOffset
/-!
# Joint drift away from the reflecting boundary

Combine three quantities. A concave function of the height pays for
active turns, a waiting-time allowance pays for pauses, and a discounted
fractional moment controls the displacement on a return to height zero.
-/
open Real
namespace CollatzVisits.Twins
noncomputable section

def bond (s : S) : ℝ := disc s.1 * weight s

def waiting (M m : ℕ) (k : ℤ) : ℝ := 8 * charge M m * hold m k

def bank (M : ℕ) (s : S) : ℝ := capital M s.1 + waiting M s.1 s.2

def cost (M : ℕ) (s : S) : ℝ := bank M s + bond s

lemma bond_bound {s z : S} (hz : s.1 ≤ z.1 + 1) :
    bond z ≤ (100/99)*disc s.1 * weight z := by
  apply mul_le_mul_of_nonneg_right _ (weight_nonneg z)
  have h : disc (z.1+1) ≤ disc s.1 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hz
  rw [disc_succ] at h
  linarith

lemma bond_drift (s : S) :
    run 1 bond s ≤ bond s + 2*disc s.1 - disc s.1 * weight s/50 := by
  have hl : s.1 ≤ (left s).1 + 1 := by unfold left; split <;> simp only <;> omega
  have hr : s.1 ≤ (right s).1 + 1 := by
    unfold right
    split
    · simp
    split <;> simp only <;> omega
  have h := mul_le_mul_of_nonneg_left (weight_mean s) (disc_pos s.1).le
  rw [run_one] at h ⊢
  have hw := mul_nonneg (disc_pos s.1).le (weight_nonneg s)
  change _ ≤ disc s.1 * weight s + 2*disc s.1 - _
  linarith [bond_bound hl,bond_bound hr,disc_pos s.1]

lemma waiting_bound (M m : ℕ) (k : ℤ) :
    waiting M m k ≤ 8 * budget M m := by
  have h : (hold m k:ℝ) ≤ (delay m:ℝ) := by exact_mod_cast hold_le m k
  unfold waiting budget
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (by linarith) (charge_pos _ _)) (by norm_num)

lemma bank_pause (M : ℕ) {m : ℕ} {k : ℤ} (hm : 0 < m) (hk : k % 2 = 0) :
    run 1 (bank M) (m,k) ≤ bank M (m,k) - 4*charge M m := by
  have h : (hold m (k / 2):ℝ) + hold m ((3*k+1-3^m)/2) + 1 ≤ 2 * hold m k := by
    exact_mod_cast holds_contract hm hk
  simp only [run_one,bank,left,right,hk,if_true,waiting]
  linarith [mul_le_mul_of_nonneg_left h (charge_pos M m)]

lemma bank_turn (M m : ℕ) {k : ℤ} (hk : k % 2 ≠ 0) :
    run 1 (bank M) (m+1,k) ≤ bank M (m+1,k) - 5*charge M (m+1) := by
  have h := capital_step M m
  rw [curve] at h
  have h0 : waiting M (m+1) k = 0 := by simp [waiting,hold_active hk]
  simp only [run_one,bank,left,right,hk,if_false,Nat.succ_ne_zero,Nat.succ_sub_one,h0]
  have hl := waiting_bound M (m+2) ((3*k+1)/2)
  have hr := waiting_bound M m ((k-3^m)/2)
  linarith [budget_pos M m,budget_pos M (m+2),charge_le_budget M (m+1)]

lemma bank_above (M : ℕ) (s : S) (hm : 0 < s.1) :
    run 1 (bank M) s ≤ bank M s - 4 * charge M s.1 := by
  obtain ⟨m,k⟩ := s
  by_cases hk : k % 2 = 0
  · exact bank_pause M hm hk
  cases m with
  | zero => exact False.elim (lt_irrefl _ hm)
  | succ m => exact (bank_turn M m hk).trans (by dsimp; linarith [charge_pos M (m+1)])

lemma cost_above (M : ℕ) (s : S) (hm : 0 < s.1) :
    run 1 (cost M) s ≤ cost M s - charge M s.1 := by
  unfold cost
  rw [run_add 1 (bank M) bond]
  linarith [bank_above M s hm,bond_drift s,disc_le_charge M s.1,charge_pos M s.1,
    mul_nonneg (disc_pos s.1).le (weight_nonneg s)]

lemma bank_reflect (M : ℕ) {k : ℤ} (hk : k % 2 ≠ 0) :
    run 1 (bank M) (0,k) ≤ 2100000 := by
  have a (i : ℤ) : waiting M 1 i ≤ 128 := by
    have h := (hold_le 1 i).trans (delay_le _)
    have h1 : (hold 1 i:ℝ) ≤ 8 := by exact_mod_cast h
    unfold waiting
    linarith [mul_le_mul_of_nonneg_right (charge_le M 1) (Nat.cast_nonneg (α:=ℝ) (hold 1 i))]
  simp only [run_one,bank,left,right,hk,if_false,if_true,zero_add,capital_one]
  linarith [a ((3*k+1)/2),a ((1-3*k)/2)]

@[simp] lemma cost_zero (M : ℕ) (k : ℤ) : cost M (0,k) = weight (0,k) := by
  simp [cost,bank,waiting,bond]

lemma cost_reflect (M : ℕ) {k : ℤ} (hk : k % 2 ≠ 0) :
    run 1 (cost M) (0,k) ≤ cost M (0,k) + 2200000 - weight (0,k)/50 := by
  have h := bond_drift (0,k)
  simp only [bond, disc_zero,one_mul] at h
  rw [cost_zero]
  unfold cost
  rw [run_add 1 (bank M) bond]
  linarith [bank_reflect M hk]

lemma cost_flat (M : ℕ) {k : ℤ} (hk : k % 2 = 0) :
    run 1 (cost M) (0,k) ≤ cost M (0,k) - weight (0,k)/50 := by
  have h : run 1 (cost M) (0,k) = run 1 weight (0,k) := by
    simp only [run_one,left,right,hk,if_true,cost_zero]
  rw [h,cost_zero]
  linarith [weight_contract hk,weight_nonneg (0,k)]

end
end CollatzVisits.Twins
