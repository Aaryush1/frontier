import PassagePair
/-!
# Averaging the persistent gap certificate over actual prefixes
-/
open Finset Real
namespace CollatzVisits.Passage
noncomputable section

variable {u v : ℕ → ℕ} {k m d N : ℕ}

lemma translate (h : Twins.line u) (a : ℕ) : Twins.line (fun i => u (a+i)) := by
  obtain ⟨c,b,hc,hu⟩ := h
  refine ⟨c,c*a+b,hc,fun i => ?_⟩
  dsimp only
  rw [hu]
  ring

lemma long_survival (hk : 0 < k) (hu : Twins.line u) (hv : Twins.line v) (d L : ℕ) :
    (2:ℝ)^k * L * retain d k ≤ ∑ i ∈ range (2^k*L),live (stopped k d (u i) (v i)) := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Nat.mul_succ (2^k:ℕ),sum_range_add,Nat.cast_succ]
    have h := survival hk (translate hu (2^k*L)) (translate hv (2^k*L)) d
    unfold probe at h
    linarith

lemma aligned_survival (hk : 0 < k) (d m L : ℕ) :
    (2:ℝ)^(m+k)*L * retain d k ≤ ∑ i ∈ range (2^(m+k)*L),signal m k d i := by
  have he := sum_by_digits (signal m k d) (2^m) 0 (2^k*L)
  simp only [mul_zero,Nat.Ico_zero_eq_range] at he
  rw [pow_add (2:ℕ) m k,Nat.mul_assoc,he]
  have hh (r : ℕ) (hr : r ∈ range (2^m)) :
      (2:ℝ)^k * L * retain d k ≤ ∑ i ∈ range (2^k*L),signal m k d (2^m*i+r) := by
    simp_rw [signal_digits (mem_range.mp hr)]
    exact long_survival hk (left_line r) (right_line m) d L
  apply le_trans _ (sum_le_sum hh)
  rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat,pow_add (2:ℝ)]
  exact le_of_eq (by ring)

lemma retain_unit (d k : ℕ) : 0 ≤ retain d k ∧ retain d k ≤ 1 := by
  unfold retain
  refine ⟨le_max_of_le_left (by positivity),max_le ?_ (by linarith [exp_pos (-(d:ℝ)^2/(2*k))])⟩
  by_cases he : 0 < (d:ℝ)^2+3*k
  · exact (div_le_one (sqrt_pos.mpr he)).mpr (le_sqrt_of_sq_le (by simp))
  have hd : (d:ℝ)^2 + 3*k = 0 := le_antisymm (by linarith) (by positivity)
  rw [hd,sqrt_zero,div_zero]
  norm_num

lemma signal_nonneg (m k d i : ℕ) : 0 ≤ signal m k d i := by
  rw [signal,live]
  split <;> norm_num

lemma signal_bound (m k d i : ℕ) : signal m k d i ≤ 1 := by
  rw [signal,live]
  split <;> norm_num

theorem prefix_survival (hk : 0 < k) (d m N : ℕ) :
    (N:ℝ)*retain d k ≤ (∑ i ∈ range N,signal m k d i) + 2^(m+k) := by
  let P := 2^(m+k)
  let L := N/P
  have hl : P*L ≤ N := Nat.mul_div_le N P
  have hu : (N:ℝ) ≤ (2:ℝ)^(m+k) * (L+1) := by
    have he : N < P*(L+1) := Nat.lt_mul_div_succ N (by positivity)
    exact_mod_cast he.le
  have h₁ := (aligned_survival hk d m L).trans (sum_le_sum_of_subset_of_nonneg
    (range_mono hl) (fun i _ _ => signal_nonneg m k d i))
  have h₂ := mul_le_mul_of_nonneg_right hu (retain_unit d k).1
  have h₃ := mul_le_of_le_one_right (pow_nonneg (by norm_num : (0:ℝ) ≤ 2) (m+k))
    (retain_unit d k).2
  linarith

end
end CollatzVisits.Passage
