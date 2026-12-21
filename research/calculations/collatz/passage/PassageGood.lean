import PassagePeak
/-!
# Uniform control of all shortcut odd counts up to a deadline
-/
open Finset Real
namespace CollatzVisits.Passage
noncomputable section
open scoped Classical

def Good (k L x : ℕ) : Prop :=
  ∀ j ≤ k, j ≤ 2 * odds j x + L ∧ 2 * odds j x ≤ j + L

def failures (N k L : ℕ) := (range N).filter (fun x => ¬Good k L x)

def loss (k L : ℕ) := exp (-(L:ℝ)^2/(2*k))

variable {k L N x : ℕ}

lemma charge_nonneg (k : ℕ) (s z b : ℝ) (x : ℕ) : 0 ≤ charge k s z b x := by
  rw [charge];split <;> norm_num

lemma charge_prefix (hn : 2^k ≤ N) (z b : ℝ) :
    ∑ x ∈ range N,charge k 0 z b x ≤ 2*N * exp (-b+k*(z^2/2)) := by
  have hn' : 0 < N := lt_of_lt_of_le (by positivity) hn
  let r := Nat.log 2 N
  have hr : k ≤ r := Nat.le_log_of_pow_le (by decide) hn
  have hl : N ≤ 2^(r+1) := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) N).le
  have hu : (2:ℝ)^(r+1) ≤ 2*N := by
    rw [pow_succ']
    exact_mod_cast Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 hn'.ne')
  have line : Twins.line id := ⟨1,0,by decide,by simp⟩
  apply (sum_le_sum_of_subset_of_nonneg (range_mono hl)
    (fun i _ _ => charge_nonneg k 0 z b i)).trans
  apply (charge_block k 0 z b (hr.trans (Nat.le_succ r)) line).trans
  rw [zero_sub]
  exact mul_le_mul_of_nonneg_right hu (by positivity)

lemma not_good (h : ¬Good k L x) {z : ℝ} (hz : 0 ≤ z) :
    1 ≤ charge k 0 z (z*L) x + charge k 0 (-z) (z*L) x := by
  unfold Good at h
  push Not at h
  obtain ⟨j,hj,h⟩ := h
  by_cases he : j ≤ 2*odds j x + L
  · have he' := h he
    have hq : (L:ℝ) ≤ walk j x := by
      rw [walk,le_sub_iff_add_le]
      exact_mod_cast (show L+j ≤ 2*odds j x by omega)
    have hp : peak k 0 z (z*L) x := ⟨j,hj,by rw [zero_add];exact mul_le_mul_of_nonneg_left hq hz⟩
    rw [charge,if_pos hp]
    exact le_add_of_nonneg_right (charge_nonneg _ _ _ _ _)
  have hq : (L:ℝ) ≤ -walk j x := by
    rw [walk,neg_sub,le_sub_iff_add_le]
    exact_mod_cast (show L+2*odds j x ≤ j by omega)
  have hp : peak k 0 (-z) (z*L) x := by
    refine ⟨j,hj,?_⟩
    linarith [mul_le_mul_of_nonneg_left hq hz]
  have e : charge k 0 (-z) (z*L) x = 1 := if_pos hp
  rw [e]
  exact le_add_of_nonneg_left (charge_nonneg _ _ _ _ _)

theorem deviation (hk : 0 < k) (hn : 2^k ≤ N) (L : ℕ) :
    ((failures N k L).card:ℝ) ≤ 4*N*loss k L := by
  let z := (L:ℝ)/k
  let b := z*L
  have hp : 0 ≤ z := by unfold z;positivity
  have he : -(z*L)+k*(z^2/2) = -(L:ℝ)^2/(2*k) := by unfold z;field_simp;ring
  rw [show ((failures N k L).card:ℝ) = ∑ _ ∈ failures N k L, (1:ℝ) by simp,
      failures,sum_filter]
  have h (x : ℕ) : (if ¬Good k L x then (1:ℝ) else 0) ≤
      charge k 0 z b x + charge k 0 (-z) b x := by
    split
    · exact not_good (by assumption) hp
    exact add_nonneg (charge_nonneg _ _ _ _ _) (charge_nonneg _ _ _ _ _)
  apply (sum_le_sum fun i _ => h i).trans
  rw [sum_add_distrib]
  apply (add_le_add (charge_prefix hn z b) (charge_prefix hn (-z) b)).trans
  unfold b loss
  rw [neg_sq,he]
  linarith

end
end CollatzVisits.Passage
