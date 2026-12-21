import Endpoint

/-!
# A moving bound for the number of large gains

The first term is independent of how many thresholds are tested. It comes
from counting the simultaneous endpoints only once. The second pays for
coalescences and is summable even for a larger exponential weight.
-/
open Finset Real
open scoped Classical

namespace CollatzVisits.Critical.Edge.Synchronous
noncomputable section

def residual (h : ℕ) := 20000 * ((h:ℝ)^2 + 1)/2^h

def transient (k : ℕ) := (4*localAllowance / weight (3/2) k) / base^k

lemma transient_pos (k : ℕ) : 0 < transient k :=
  div_pos (div_pos (mul_pos (by norm_num) localAllowance_pos)
    (weight_pos _ _)) (pow_pos base_pos _)

lemma residual_pos (h : ℕ) : 0 < residual h := by unfold residual; positivity

lemma low_origins {N h k : ℕ} (hk : k ≤ 65*h)
    (hN : 2^k ≤ 2*N) (h0 : 2^h ≤ N) :
    (visited (origins N h) (2^k)).card * (2:ℝ) ≤
       (transient k + residual h)*N := by
  have hh : 0 < N := lt_of_lt_of_le (by positivity) h0
  have hv := several (m:=k) (S:=visited (origins N h) (2^k)) (X:=origins N h)
    (fun _ hy _ _ ↦ by have := (mem_visited.mp hy).1;omega)
    (fun _ hy ↦ (mem_visited.mp hy).2)
  have h1 : ((origins N h).card:ℝ) ≤ 2*N/2^h := by
    rw [le_div_iff₀ (by positivity)]
    exact_mod_cast origins_bound h0
  have h2 : (time k:ℝ) ≤ (65*(h:ℝ))^2 := by
    exact_mod_cast (Nat.div_le_self (k^2) 24).trans (Nat.pow_le_pow_left hk 2)
  have h3 : 2 * (origins N h).card * (time k:ℝ) ≤ residual h * N := by
    have hx := mul_le_mul h1 h2 (by positivity) (by positivity)
    have ht := show 0 ≤ (2*(N:ℝ))/2^h by positivity
    unfold residual
    rw [mul_assoc]
    apply (mul_le_mul_of_nonneg_left hx (by norm_num : (0:ℝ) ≤ 2)).trans
    field_simp
    nlinarith [sq_nonneg (h:ℝ)]
  have h4 : 2*localAllowance*R^k / ((k:ℝ)+8)^(3/2:ℝ) ≤ transient k * N := by
    have hy : (2:ℝ)^k ≤ 2*N := by exact_mod_cast hN
    have hr := R_pos
    have ha := localAllowance_pos
    rw [transient,base,div_pow,div_div_eq_mul_div,weight]
    field_simp
    linarith
  rw [mul_comm,add_mul]
  rw [mul_assoc 2,mul_div_assoc 2] at h4
  linarith only [h4,h3,hv]

lemma access_bound (N h : ℕ) :
    frequency (amplified h) N ≤ transient (band N) + residual h := by
  have ht := transient_pos (band N)
  have hp := residual_pos h
  by_cases h0 : N ≤ 2^h
  · rw [frequency,none_low h0,Nat.cast_zero,zero_div]
    positivity
  have hh : 0 < N := lt_of_lt_of_le (by positivity) (le_of_not_ge h0)
  rw [frequency,div_le_iff₀ (by positivity)]
  by_cases h1 : 2^(65*h) ≤ N
  · have h2 : (hits (amplified h) N:ℝ) * 2^h ≤ (12 + 256*(h:ℝ))*N :=
      by exact_mod_cast coarse_high h1
    have h3 : 12 + 256*(h:ℝ) ≤ 20000*((h:ℝ)^2+1) := by nlinarith [sq_nonneg ((h:ℝ)-1)]
    rw [add_mul]
    apply le_add_of_nonneg_of_le (by positivity)
    rw [residual,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    exact h2.trans (mul_le_mul_of_nonneg_right h3 (by positivity))
  have hN : 2^(band N) ≤ 2*N := by
    unfold band
    rw [pow_succ']
    exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ hh.ne')
  have hk : band N ≤ 65*h := by
    apply Nat.succ_le_of_lt
    by_contra! hg
    exact h1 ((Nat.pow_le_pow_right (by decide) hg).trans (Nat.pow_log_le_self _ hh.ne'))
  have hh' := Nat.cast_le (α:=ℝ) |>.mpr (coarse_count (h:=h) (band_upper N).le)
  rw [Nat.cast_mul,Nat.cast_ofNat,mul_comm] at hh'
  exact hh'.trans (low_origins hk hN (le_of_not_ge h0))

lemma support (N h : ℕ) (hn : band N ≤ h) : frequency (amplified h) N = 0 := by
  have hN := (band_upper N).le.trans (Nat.pow_le_pow_right (by decide) hn)
  rw [frequency,none_low hN,Nat.cast_zero,zero_div]

lemma residual_geometric : Summable (fun h ↦ (3/2:ℝ)^h * residual h) := by
  have hh := summable_pow_mul_geometric_of_norm_lt_one 2
    (by norm_num : ‖(3/4:ℝ)‖ < 1)
  have ht := summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 3/4) (by norm_num)
  apply ((hh.add ht).mul_left 20000).congr
  intro h
  
  rw [residual,show (3/4:ℝ) = (3/2)/2 by norm_num,div_pow]
  ring

end
end CollatzVisits.Critical.Edge.Synchronous
