import PositiveWords

/-!
# A bound for a nonnegative walk started at any nonnegative level
-/
open Finset Real
open scoped Classical
namespace CollatzVisits.Critical.Edge.Ballot
noncomputable section

def gate : Gate := fun _ s ↦ 0 ≤ s
def price := 125*bridgePrice+1000

lemma price_pos : 0 < price := by unfold price; linarith [bridgePrice_pos]

lemma suffix_from {m j n : ℕ} (he : 4^j+n+4^j=m) (s : ℝ) :
    walk p (fence m) m terminal s ≤
      walk p (fence m) (4^j+n) (back p wing (4^j) terminal) s := by
  have hu := walk_split p (fence m) (4^j+n) (4^j) terminal
  rw [he] at hu
  rw [hu]
  apply walk_mono p_balanced
  exact fun _ hx ↦ last_segment he (hx (by positivity))

lemma walk_from {m j n : ℕ} (he : 4^j+n+4^j=m) (hn : 4^j ≤ n) (s : ℝ) :
    walk p (fence m) m terminal s ≤ secondPrice j * mass p j s := by
  have hh : 0 ≤ secondPrice j := by
    have := terminalPrice_pos
    unfold secondPrice wingPrice
    positivity
  apply (suffix_from he s).trans
  rw [walk_split]
  have hu := walk_relax (q:=p) (n:=4^j) (A:=fence m) (B:=wing) (f:=fun _ ↦ secondPrice j)
    p_balanced (fun _ _ _ _ hx ↦ hx.1) (fun _ _ ↦ hh) s
  rw [walk_const p wing] at hu
  refine le_trans ?_ hu
  apply walk_mono p_balanced
  intro x _
  apply (walk_relax (B:=always) p_balanced (fun _ _ _ _ _ ↦ trivial)
    (fun _ _ ↦ back_nonneg p_balanced wing _ terminal_nonneg _) x).trans
  exact middle_segment hn _

variable {s : ℝ}

lemma walk_small (m : ℕ) (hs : 0 ≤ s) : walk p gate m terminal s ≤ 1 := by
  induction m generalizing s with
  | zero =>
    rw [walk,terminal,if_pos (by linarith)]
    exact exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith [theta_lb]) hs)
  | succ m ih =>
    have hh (x : ℝ) : screen (gate 1) (walk p (advance gate 1) m terminal) x ≤ 1 := by
      rw [screen]
      split
      · rename_i hx
        exact ih hx
      exact zero_le_one
    rw [walk]
    apply (mix_mono (g:=fun _ ↦ 1) p_balanced (hh _) (hh _)).trans
    exact (mix_const _ _ _).le

lemma walk_edge {m j : ℕ} (hm : 3*4^j ≤ m) (hs : 0 ≤ s) :
    walk p gate m terminal s ≤ bridgePrice * (s+34) / ((2:ℝ)^j)^3 := by
  let n := m-2*4^j
  have he : 4^j+n+4^j=m := by unfold n;omega
  have hn : 4^j ≤ n := by unfold n;omega
  have hab (i : ℕ) (_ : 0 < i) (_ : i ≤ m) (x : ℝ) (hx : gate i x) : fence m i x := by
    change 0 ≤ x at hx
    exact ⟨by unfold wing;linarith [wall_pos i],by unfold wing;linarith [wall_pos (m-i)]⟩
  apply (walk_relax p_balanced hab (fun _ _ ↦ terminal_nonneg _) s).trans
  apply (walk_from he hn s).trans
  have hv := wing_survival p_balanced (show -17 ≤ s by linarith) j
  have hp : 0 ≤ secondPrice j := by
    have := terminalPrice_pos
    unfold secondPrice wingPrice
    positivity
  have hu : mass p j s ≤ wingPrice*(s+34)/2^j := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  apply (mul_le_mul_of_nonneg_left hu hp).trans
  have hd := terminalPrice_pos
  have hw : 0 < wingPrice := by unfold wingPrice; positivity
  unfold secondPrice bridgePrice
  field_simp
  norm_num

lemma walk_bound (m : ℕ) (hs : 0 ≤ s) :
    weight (3/2) m * walk p gate m terminal s ≤ price * (s+34) := by
  by_cases hm : m < 3
  · have ht : (m:ℝ) ≤ 2 := by exact_mod_cast (show m ≤ 2 by omega)
    have hh : weight (3/2) m ≤ 100 := (weight_sq m).trans (by nlinarith [Nat.cast_nonneg (α:=ℝ) m])
    have hu := mul_le_mul_of_nonneg_left (walk_small m hs) (weight_pos (3/2) m).le
    unfold price
    nlinarith [bridgePrice_pos,mul_nonneg bridgePrice_pos.le hs]
  let j := Nat.log 4 (m/3)
  have h1 : 4^j ≤ m/3 := Nat.pow_log_le_self _ (by omega)
  have h2 : m/3 < 4^(j+1) := Nat.lt_pow_succ_log_self (by decide) _
  rw [pow_succ] at h2
  have h3 : 3*4^j ≤ m := by omega
  have hu := weight_block_edge (j:=j) (m:=m) (by omega)
  apply (mul_le_mul hu (walk_edge h3 hs)
    (walk_nonneg p_balanced gate _ terminal_nonneg _) (by positivity)).trans
  rw [←mul_div_assoc, mul_right_comm, mul_div_cancel_right₀ _ (by positivity)]
  unfold price
  linarith

lemma theta_gap : theta+1/3 ≤ log 3 := by
  have hh : theta ≤ log 2 := log_le_log a_pos a_max
  have h1 := one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<3/2)
  rw [log_div (by norm_num) (by norm_num)] at h1
  norm_num at h1
  linarith

def loss (s : ℝ) := exp (-log 3*s)

lemma loss_terminal (hs : 0 ≤ s) : loss s * (s+34) ≤ 34 * terminal s := by
  rw [loss,terminal,if_pos (by linarith)]
  have ht := mul_le_mul_of_nonneg_right theta_gap hs
  have hv : s+34 ≤ 34 * exp ((log 3 - theta)*s) := by
    linarith [add_one_le_exp ((log 3-theta)*s)]
  apply (mul_le_mul_of_nonneg_left hv (exp_pos _).le).trans_eq
  rw [mul_left_comm,←exp_add]
  congr 2
  ring

end
end CollatzVisits.Critical.Edge.Ballot
