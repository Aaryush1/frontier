import FirstEntry

/-!
# The limiting probability of avoiding an entire initial interval tends to zero
-/
open Finset Real CollatzConjecture
namespace CollatzVisits.Transfer
open CollatzVisits.Twins
noncomputable section


open Filter Topology
open scoped Classical

def avoids (M : ℕ) := observes (entry collatzStep M) {none}

def missing (M : ℕ) := law (entry collatzStep M) {none}

lemma avoids_high {M x : ℕ} (h : entry collatzStep M x = none) (n : ℕ) : M < T^[n] x := by
  rw [same_entry] at h
  exact entry_none.mp h n

lemma avoids_test (M : ℕ) : Test M (avoids M) := (entry_stable M).test _

lemma avoids_tends (M : ℕ) : Tendsto (average (avoids M) 1) atTop (𝓝 (missing M)) :=
  (avoids_test M).positive_tendsto

def threshold (r : ℕ) := 2^(128*r)

variable {r m x n : ℕ}

lemma avoids_deviation (hn : n ≤ 137*r) (hx : x < 2^n)
    (h : entry collatzStep (threshold r) x = none) :
    20*(r:ℝ) ≤ dev n x := by
  have ht : T^[n] x < 3^odds n x := by
    simpa using dyadic_cap (m:=x) (k:=n) (N:=1) (by simpa using hx)
  have h₁ : 80*r < odds n x := by
    by_contra! e
    have le : 3^(80*r) ≤ threshold r := by
      unfold threshold
      rw [pow_mul,pow_mul]
      exact Nat.pow_le_pow_left (by decide) _
    exact (avoids_high h n).not_ge (ht.le.trans ((Nat.pow_le_pow_right (by decide) e).trans le))
  unfold dev
  rw [le_sub_iff_add_le]
  exact_mod_cast (show 20*r+n ≤ 2*odds n x by omega)

lemma avoids_point (hn : n ≤ 137*r) (hx : x < 2^n) :
    400*(r:ℝ)^2 * avoids (threshold r) x ≤ dev n x ^ 2 := by
  by_cases h : entry collatzStep (threshold r) x = none
  · have hh := avoids_deviation hn hx h
    have hs := mul_self_le_mul_self (by positivity) hh
    simp only [avoids,observes,Set.mem_singleton_iff,h,ite_true]
    linarith
  simp only [avoids,observes,Set.mem_singleton_iff,h,ite_false,mul_zero,sq_nonneg]

lemma avoids_total (hn : n ≤ 137*r) :
    400*(r:ℝ)^2 * ∑ x ∈ range (2^n), avoids (threshold r) x ≤ 2^n * (n:ℝ) := by
  rw [←variance,mul_sum]
  exact sum_le_sum fun x hx ↦ avoids_point hn (mem_range.mp hx)

lemma avoids_octave (hr : 0 < r) (hm : m+1 ≤ 137*r) :
    J (avoids (threshold r)) m 1 ≤ 1/(r:ℝ) := by
  let f := avoids (threshold r)
  have p := avoids_test (threshold r)
  have h : (2:ℝ)^m * J f m 1 ≤ ∑ x ∈ range (2^(m+1)), f x := by
    unfold J H
    rw [mul_sum]
    apply le_trans (b:=∑ x ∈ Ico (2^m) (2^(m+1)), f x)
    · apply sum_le_sum
      intro x hx
      have h1 := (mem_Ico.mp hx).1
      have xp : 0 < x := lt_of_lt_of_le (by positivity) h1
      rw [←mul_div_assoc,div_le_iff₀ (by positivity),mul_comm]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast h1) (p.lo x)
    exact sum_le_sum_of_subset_of_nonneg (fun x hx ↦ mem_range.mpr (mem_Ico.mp hx).2)
      (fun x _ _ ↦ p.lo x)
  have h1 := (mul_le_mul_of_nonneg_left h (by positivity : (0:ℝ) ≤ 400*(r:ℝ)^2)).trans
    (avoids_total hm)
  rw [pow_succ (2:ℝ) m] at h1
  have le : (↑(m+1:ℕ) : ℝ) ≤ 137*r := by exact_mod_cast hm
  have hp : 0 < (r:ℝ) := by positivity
  rw [le_div_iff₀ hp]
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < 400*r*2^m)
  change 400*(r:ℝ)*2^m * (J f m 1 * r) ≤ _
  linarith [mul_le_mul_of_nonneg_left le (by positivity : (0:ℝ) ≤ 2^m),
    show (0:ℝ) ≤ 2^m*r by positivity]

lemma avoids_center {Q : ℕ} (hq : 2 ≤ Q) :
    |center (avoids (threshold (Q^4))) (128*Q^4) Q| ≤ 2/(Q:ℝ) := by
  have qp : 0 < Q := by omega
  have h3 : Q^3 ≤ Q^4 := Nat.pow_le_pow_right qp (by decide)
  have h4 : Q ≤ Q^4 := Nat.le_self_pow (by decide) _
  let r := Q^4
  have hr : 0 < r := by positivity
  let m := 128*r+8*r
  let f := avoids (threshold r)
  have hb (i : ℕ) (hi : i < Q^3) :
      |hmean f (m+i*1) 1 - 0| ≤ 2/(r:ℝ) := by
    have hl : m+i*1+1 ≤ 137*r := by unfold m r;omega
    apply (hmean_control _ _ (by decide)).mpr
    rw [zero_mul,sub_zero,abs_of_nonneg (J_size (f:=f)
      (fun x ↦ ⟨(avoids_test _).lo x,(avoids_test _).hi x⟩) _ _).1]
    have le := (J_ones (m+i*1) 1).1
    rw [Nat.cast_one] at le
    apply (avoids_octave hr hl).trans
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  have h := hmean_join f m (by decide : 0 < 1) (Q^3) (by positivity) hb
  rw [mul_one,sub_zero] at h
  exact h.trans (div_le_div_of_nonneg_left (by norm_num) (by positivity)
    (by exact_mod_cast h4))

theorem quantitative_missing :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ Q : ℕ, 2 ≤ Q →
      missing (threshold (Q^4)) ≤ C / Q := by
  obtain ⟨D,hd,w⟩ := harmonic_windows
  refine ⟨8*D+2,by linarith,fun Q hQ ↦ ?_⟩
  have hm : threshold (Q^4) ≤ 2^(128*Q^4+Q^4) := two_shift _ _
  have h := w.center_limit hd hQ hm (avoids_test _)
  change density (avoids (threshold (Q^4))) ≤ _
  rw [add_div]
  linarith [(abs_le.mp h).2,(abs_le.mp (avoids_center hQ)).2]

end
end CollatzVisits.Transfer

#print axioms CollatzVisits.Transfer.quantitative_missing
