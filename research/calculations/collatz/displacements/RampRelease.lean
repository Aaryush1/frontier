import RampSmooth
import RampResidue
/-!
# A long initial pause forces a large displacement in odd counts

At zero height with offset 2^r k, k odd, the first r turns keep
height zero and randomize the remaining offset by powers of three.
After n additional turns the average second moment is at least
(n-3)/4 once r ≥ 64·2^(4(n+1)).
-/
open Finset Real
namespace CollatzVisits.Twins
noncomputable section

def delayCut (n : ℕ) : ℕ := 64*(2^(n+1))^4

lemma pause (r : ℕ) (k : ℤ) :
    left (0,2^(r+1)*k) = (0,2^r*k) ∧
    right (0,2^(r+1)*k) = (0,2^r*(k*3)) := by
  have h : (2:ℤ)^(r+1)*k = 2*(2^r*k) := by ring
  simp only [left,right,h,pow_zero,add_sub_cancel_right,Int.mul_emod_right,if_true,
    Prod.mk.injEq,true_and]
  constructor
  · omega
  rw [show (3:ℤ)*(2*(2^r*k))=2*(2^r*(k*3)) by ring]
  omega

lemma paused (G : S → ℝ) (r : ℕ) (k : ℤ) (j : ℕ) :
    run r G (0,2^r*(k*3^j)) = heat r (fun i => G (0,k*3^i)) j := by
  induction r generalizing j with
  | zero => simp
  | succ r ih =>
    rw [run_succ,(pause r _).1,(pause r _).2,mul_assoc k,← pow_succ,heat_next,ih,ih]

lemma paused_square (r n : ℕ) (k : ℤ) :
    run (r+n) sqH (0,2^r*k) = heat r (cloud n k) 0 := by
  rw [run_add_time]
  unfold cloud
  simpa only [pow_zero,mul_one] using paused (run n sqH) r k 0

lemma pause_spread {n r : ℕ} {k : ℤ} (hk : Odd k) (hr : delayCut n ≤ r) :
    ((n:ℝ)-3)/4 ≤ run (r+n) sqH (0,2^r*k) := by
  rw [paused_square]
  have hc : cyclic (2^(n+1)) (cloud n k) := cloud_period n k
  have hp (j : ℕ) : 0 ≤ cloud n k j := run_nonneg n (fun _ => sq_nonneg _) _
  have h := (cloud_mean n hk).trans (heat_lower hc (by positivity) hp hr 0)
  push_cast at h
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < 2^(n+1))
  linarith

lemma pause_first (n r : ℕ) (k : ℤ) :
    run (r+n) sqH (0,2^r*k) ≤ √(1+3*(n:ℝ)) * run (r+n) height (0,2^r*k) := by
  induction r generalizing k with
  | zero => simpa using sq_to_first n k
  | succ r ih =>
    rw [Nat.succ_add,run_succ,run_succ _ height,(pause r _).1,(pause r _).2]
    linarith [ih k,ih (k*3)]

def lengthCut (M : ℕ) : ℕ := 256*M^2+3

theorem long_pause {M r : ℕ} {k : ℤ} (hm : 0 < M) (hk : Odd k)
    (hr : delayCut (lengthCut M) ≤ r) :
    2*(M:ℝ) ≤ run (r+lengthCut M) height (0,2^r*k) := by
  let n := lengthCut M
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < √(1+3*(n:ℝ)))
  apply le_trans _ ((pause_spread hk hr).trans (pause_first n r k))
  have h1 : (1:ℝ) ≤ M := by exact_mod_cast hm
  have hu : √(1+3*(n:ℝ)) ≤ 32*M := by
    rw [sqrt_le_iff]
    unfold n lengthCut
    push_cast
    exact ⟨by positivity,by nlinarith⟩
  unfold n lengthCut at *
  push_cast at *
  nlinarith [mul_le_mul_of_nonneg_right hu (by positivity : (0:ℝ) ≤ M)]

end
end CollatzVisits.Twins
