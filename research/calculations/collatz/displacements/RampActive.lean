import RampLift
import RampRelease
import TwinDelay
/-!
# Counting active turns before a deadline

At positive height, a path of at most 8M steps can reduce the hold
to zero. At height zero, the initial delay is precisely the 2-adic
order of the gap.
-/
open Finset Real
namespace CollatzVisits.Twins
noncomputable section

variable {m M r n w : ℕ} {k : ℤ}

lemma turn_left (M n : ℕ) (s : S) :
    run n (ramp M) (left s) - ramp M (left s) ≤
      2*(run (n+1) (ramp M) s - ramp M s) := by
  have h := ramp_step M s
  rw [run_one] at h
  rw [run_succ]
  linarith [ramp_ge M n (right s)]

lemma turn_right (M n : ℕ) (s : S) :
    run n (ramp M) (right s) - ramp M (right s) ≤
      2*(run (n+1) (ramp M) s - ramp M s) := by
  have h := ramp_step M s
  rw [run_one] at h
  rw [run_succ]
  linarith [ramp_ge M n (left s)]

lemma finite_active (hm : m < 2*M) (hp : 0 < m) (hk : hold m k ≤ w) (hn : w < n) :
    1 ≤ 2^(w+1) * (run n (ramp M) (m,k) - ramp M (m,k)) := by
  induction w generalizing k n with
  | zero =>
    have h : k%2 ≠ 0 := fun he => by have := holds_contract hp he;omega
    rw [pow_one]
    have h1 := ramp_mono (show 1 ≤ n by omega) M (m,k)
    linarith [ramp_active hm h]
  | succ w ih =>
    by_cases hw : hold m k ≤ w
    · rw [pow_succ' 2 (w+1),mul_assoc]
      linarith [ih hw (by omega : w < n)]
    have he : k%2 = 0 := by
      by_contra h
      rw [hold_active h] at hw
      omega
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    have h0 := holds_contract hp he
    rw [pow_succ 2 (w+1),mul_assoc]
    have h1 : w < n := by omega
    by_cases hu : hold m (k/2) ≤ w
    · apply (ih hu h1).trans
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      simpa only [left,he,if_true] using turn_left M n (m,k)
    have hv : hold m ((3*k+1-3^m)/2) ≤ w := by omega
    apply (ih hv h1).trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    simpa only [right,he,if_true] using turn_right M n (m,k)

lemma active_positive (hm : m < 2*M) (hp : 0 < m) (hn : 8*M < n) (k : ℤ) :
    1 ≤ 2^(8*M+1) * (run n (ramp M) (m,k)-ramp M (m,k)) :=
  finite_active hm hp ((hold_le _ _).trans ((delay_le _).trans (by omega))) hn

lemma active_zero (hm : 0 < M) (hk : Odd k) (hn : r < n) :
    1/2 ≤ run n (ramp M) (0,2^r*k) := by
  induction r generalizing k n with
  | zero =>
    rw [pow_zero,one_mul]
    have h : k%2 ≠ 0 := by have := Int.odd_iff.mp hk;omega
    linarith [ramp_active (show 0 < 2*M by omega) h,
      ramp_nonneg M (0,k),ramp_mono (show 1 ≤ n by omega) M (0,k)]
  | succ r ih =>
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    rw [run_succ,(pause r _).1,(pause r _).2]
    have h1 : r < n := by omega
    linarith [ih hk h1,ih (hk.mul (by decide : Odd (3:ℤ))) h1]

end
end CollatzVisits.Twins
