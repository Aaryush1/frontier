import WindowChain
/-!
# Linear time in the bit length for the initial reduction

Spend t initial steps on the displacement estimate. The number of
possible odd counts grows by only one at each step. This leaves a cost
linear in the bit length when the interval contains at most 2^m starts.
-/
open Finset Real
namespace CollatzVisits.Windows
noncomputable section

def window (H : ℕ) : Family := (range H).image (fun i => (0,i))

@[simp] lemma mem_window {p : Label} {H : ℕ} :
    p ∈ window H ↔ p.1 = 0 ∧ p.2 < H := by
  obtain ⟨q,j⟩ := p
  simp [window,eq_comm,and_comm]

lemma window_nonempty {H : ℕ} (hh : 0 < H) : (window H).Nonempty :=
  ⟨(0,0),mem_window.mpr ⟨rfl,hh⟩⟩

lemma valid_window (H : ℕ) : valid 0 0 (window H) := by
  intro p hp
  exact ⟨(mem_window.mp hp).1.le,by simp [residue]⟩

lemma window_area {H m : ℕ} (hh : H ≤ 2^m) : area 0 (window H) ≤ 4^m := by
  have hw (p : Label) (hp : p ∈ window H) : radius 0 p ≤ 2^m := by
    have hj : (p.2:ℝ) ≤ 2^m := by exact_mod_cast (mem_window.mp hp).2.le.trans hh
    rw [radius,sqrt_le_iff]
    simp only [residue,mul_zero,sub_zero]
    have h1 : 1 ≤ (2:ℝ)^m := one_le_pow₀ (by norm_num)
    exact ⟨by positivity,by nlinarith⟩
  have hc : ((window H).card:ℝ) ≤ 2^m := by
    exact_mod_cast (card_image_le.trans ((card_range H).le.trans hh) :
      (window H).card ≤ 2^m)
  apply (sum_le_sum (s := window H) hw).trans
  rw [sum_const,nsmul_eq_mul,show (4:ℝ)=2*2 by norm_num,mul_pow]
  exact mul_le_mul_of_nonneg_right hc (by positivity)

def tariff (t U : ℕ) (W : ℝ) : ℝ :=
  (5000000-4000000*Twins.disc t) * ((U:ℝ)+t+1) + 3*Twins.disc t*W

lemma tariff_step (t : ℕ) {U : ℕ} {r : ℝ} {B : Family} (h : valid U r B) :
    (tariff t (U+1) (area (centre r 0) (advance 0 B)) +
     tariff t (U+1) (area (centre r 1) (advance 1 B))) / 2 ≤ tariff (t+1) U (area r B) := by
  have ha := mul_le_mul_of_nonneg_left (area_decay h) (Twins.disc_pos t).le
  unfold tariff
  rw [Twins.disc_succ]
  push_cast
  linarith [Twins.disc_pos t,mul_nonneg (Twins.disc_pos t).le (Nat.cast_nonneg (α:=ℝ) U),
    mul_nonneg (Twins.disc_pos t).le (Nat.cast_nonneg (α:=ℝ) t)]

lemma advance_nonempty {B : Family} (hb : B.Nonempty) (b : ℕ) : (advance b B).Nonempty :=
  hb.image _

lemma charge_after (t n : ℕ) {U : ℕ} {r C : ℝ} {B : Family} (hC : 0 ≤ C)
    (ht : ∀ s, √((n:ℝ)+1) * Twins.run n Twins.live s ≤ C * Twins.bulk s)
    (h : valid U r B) (hb : B.Nonempty) :
    √((n:ℝ)+1) * batch (t+n) (seen excess) B ≤ C * tariff t U (area r B) := by
  induction t generalizing U r B with
  | zero =>
    rw [zero_add]
    apply (chain_price n hC ht h hb).trans
    apply mul_le_mul_of_nonneg_left _ hC
    rw [tariff,Twins.disc_zero,Nat.cast_zero]
    linarith [Nat.cast_nonneg (α:=ℝ) U]
  | succ t ih =>
    have h0 := ih (h.next 0) (advance_nonempty hb 0)
    have h1 := ih (h.next 1) (advance_nonempty hb 1)
    rw [Nat.succ_add,batch_succ]
    linarith [mul_le_mul_of_nonneg_left (tariff_step t h) hC]

lemma warm_area {H m : ℕ} (hh : H ≤ 2^m) :
    Twins.disc (200*m) * area 0 (window H) ≤ 1 := by
  apply (mul_le_mul_of_nonneg_left (window_area hh) (Twins.disc_pos _).le).trans
  rw [Twins.disc,pow_mul,← mul_pow]
  exact pow_le_one₀ (by positivity) (by norm_num)

lemma tariff_window {H m : ℕ} (hh : H ≤ 2^m) :
    tariff (200*m) 0 (area 0 (window H)) ≤ 1100000000 * ((m:ℝ)+1) := by
  have h := mul_nonneg (Twins.disc_pos (200*m)).le (Nat.cast_nonneg (α:=ℝ) m)
  unfold tariff
  rw [Nat.cast_zero,Nat.cast_mul,Nat.cast_ofNat]
  linarith [Twins.disc_pos (200*m),warm_area hh,Nat.cast_nonneg (α:=ℝ) m]

end
end CollatzVisits.Windows
