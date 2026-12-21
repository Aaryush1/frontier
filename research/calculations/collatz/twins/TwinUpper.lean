import TwinTail
/-!
# Logarithmic dependence on the initial displacement

For |k| ≤ 3^m 2^J, first take 100 J turns. The displacement moment is
then bounded by an absolute constant, and the expected height has grown
by at most 10 √J. Applying the inverse square-root tail to the remaining
turns gives a bound in terms of just m and the bit length J.
-/
open Real
namespace CollatzVisits.Twins
noncomputable section

lemma mean_offset (n : ℕ) (s : S) :
    run n weight s ≤ (97/100)^n * weight s + 40 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [run_add_time]
    have h := run_mono n weight_mean s
    rw [run_add n (fun z => (97/100)*weight z) (fun _ => 1),run_const,run_scale n weight] at h
    rw [pow_succ]
    linarith

def small (J : ℕ) (s : S) : Prop := s.2.natAbs ≤ 3^s.1 * 2^J

lemma burn_weight {J : ℕ} {s : S} (hs : small J s) :
    run (100*J) weight s ≤ 41 := by
  have hb : offset s ≤ 2^J := by
    rw [offset,div_le_iff₀ (by positivity),mul_comm]
    unfold small at hs
    exact_mod_cast hs
  have h2 : 1 ≤ (2:ℝ)^J := one_le_pow₀ (by norm_num)
  have h3 : weight s ≤ 2^J := by nlinarith [weight_sq s]
  have h4 : (97/100:ℝ)^100 * 2 ≤ 1 := by norm_num
  have h5 : (97/100:ℝ)^(100*J)*weight s ≤ 1 := by
    apply (mul_le_mul_of_nonneg_left h3 (by positivity : (0:ℝ) ≤ (97/100)^(100*J))).trans
    rw [pow_mul,← mul_pow]
    exact pow_le_one₀ (by positivity) h4
  linarith [mean_offset (100*J) s]

lemma burn_bulk {J : ℕ} {s : S} (hs : small J s) :
    run (100*J) bulk s ≤ 52 * (height s + √((J:ℝ)+1)) := by
  unfold bulk
  rw [run_add _ (fun z => height z + weight z) (fun _ => 1),run_const,run_add _ height weight]
  have h := height_mean (100*J) s
  have ha : √(((100*J:ℕ):ℝ)) ≤ 10 * √((J:ℝ)+1) := by
    rw [sqrt_le_iff,mul_pow,sq_sqrt (by positivity : (0:ℝ) ≤ J+1)]
    push_cast
    exact ⟨by positivity,by linarith⟩
  have hb : 1 ≤ √((J:ℝ)+1) := by
    simpa only [sqrt_one] using sqrt_le_sqrt (by linarith [Nat.cast_nonneg (α:=ℝ) J] :
      (1:ℝ) ≤ (J:ℝ)+1)
  linarith [height_nonneg s,burn_weight hs]

lemma transfer {C : ℝ}
    (ht : ∀ (n : ℕ) (s : S), √((n:ℝ)+1) * run n live s ≤ C*bulk s)
    (t n : ℕ) (s : S) :
    √((n:ℝ)+1) * run (t+n) live s ≤ C * run t bulk s := by
  have h := run_mono t (ht n) s
  rwa [run_scale t (run n live),run_scale t bulk,← run_add_time] at h

theorem walk_upper : ∃ C : ℝ, 1 ≤ C ∧ ∀ (n J : ℕ) (s : S), small J s →
    √((n:ℝ)+1) * run n live s ≤ C * (height s + √((J:ℝ)+1)) := by
  obtain ⟨C,hc,ht⟩ := walk_tail
  refine ⟨104*C,by linarith,fun n J s hs => ?_⟩
  have hpos : 0 ≤ height s + √((J:ℝ)+1) := add_nonneg (height_nonneg s) (sqrt_nonneg _)
  by_cases h : 200*J ≤ n
  · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show 100*J ≤ n by omega)
    have hu : √(((100*J+j:ℕ):ℝ)+1) ≤ 2 * √((j:ℝ)+1) := by
      rw [sqrt_le_iff,mul_pow,sq_sqrt (by positivity : (0:ℝ) ≤ j+1)]
      push_cast
      have hj : 100*(J:ℝ) ≤ j := by exact_mod_cast (show 100*J ≤ j by omega)
      exact ⟨by positivity,by linarith⟩
    have hb := mul_le_mul_of_nonneg_left (burn_bulk hs) (by linarith : 0 ≤ C)
    have hq := mul_le_mul_of_nonneg_right hu (run_nonneg (100*J+j) live_nonneg s)
    linarith [transfer ht (100*J) j s]
  have hu : √((n:ℝ)+1) ≤ 20 * √((J:ℝ)+1) := by
    rw [sqrt_le_iff,mul_pow,sq_sqrt (by positivity : (0:ℝ) ≤ J+1)]
    have hn : (n:ℝ) ≤ 200*J := by exact_mod_cast (show n ≤ 200*J by omega)
    exact ⟨by positivity,by linarith [Nat.cast_nonneg (α:=ℝ) J]⟩
  have h0 := (alive n s).trans (live_le_one s)
  have hq := mul_le_mul_of_nonneg_left h0 (sqrt_nonneg ((n:ℝ)+1))
  linarith [mul_le_mul_of_nonneg_right hc hpos,height_nonneg s,sqrt_nonneg ((J:ℝ)+1)]

end
end CollatzVisits.Twins
