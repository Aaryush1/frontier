import WindowBounds
import WindowExponential
import WindowLower
import WindowCap
/-!
# Sharp finite-time bounds for whole-interval synchronization

The statistic `multiple` counts a failure to synchronize. The
statistic `excess` counts additional distinct endpoints. Both are
summed over all L entries of an arbitrary odd arithmetic progression.
-/
open Real CollatzConjecture
namespace CollatzVisits.Windows
noncomputable section

variable {G : ℕ → ℝ} {C : ℝ} {f : ℕ → ℕ} {n a d H L m : ℕ}

lemma upper_from (hg : statistic G) (hf : f = T ∨ f = collatzStep) (hd : Odd d)
    (hh : 0 < H) (h : √(((n/2:ℕ):ℝ)+1) * batch (n/2) (seen G) (window H) ≤ C*m)
    (a L : ℕ) :
    √((n:ℝ)+1) * sample G f n a d H L ≤ 2*C*m*((L:ℝ)+2^(n/2)) := by
  apply (mul_le_mul_of_nonneg_left (sample_upper hg hf hd hh n a L) (sqrt_nonneg _)).trans
  have hx : √((n:ℝ)+1) ≤ 2 * √(((n/2:ℕ):ℝ)+1) := by
    rw [sqrt_le_iff,mul_pow,sq_sqrt (by positivity : (0:ℝ) ≤ ((n/2:ℕ):ℝ)+1)]
    exact ⟨by positivity,by exact_mod_cast (show n+1 ≤ 2^2*(n/2+1) by omega)⟩
  have hy := mul_le_mul_of_nonneg_right hx (batch_nonneg hg hh (n/2))
  have hz : √((n:ℝ)+1) * batch (n/2) (seen G) (window H) ≤ 2*C*m := by linarith
  rw [mul_comm ((L:ℝ)+_),← mul_assoc]
  exact mul_le_mul_of_nonneg_right hz (by positivity)

theorem actual_upper : ∃ D : ℝ, 1 ≤ D ∧
    ∀ f : ℕ → ℕ, f = T ∨ f = collatzStep → ∀ n a d H L m : ℕ,
    Odd d → 0 < m → 0 < H → H ≤ 2^m →
    √((n:ℝ)+1) * sample multiple f n a d H L ≤ D*m*((L:ℝ)+2^(n/2)) ∧
    (800*m ≤ n → √((n:ℝ)+1) * sample excess f n a d H L ≤ D*m*((L:ℝ)+2^(n/2))) := by
  obtain ⟨C,hc,hC⟩ := failure_upper
  obtain ⟨D,hd',hD⟩ := population_upper
  refine ⟨2*max C D,by linarith [le_max_left C D],fun f hf n a d H L m hd hm hh hu => ?_⟩
  constructor
  · apply upper_from multiple_stat hf hd hh
    exact (hC m H (n/2) hm hh hu).trans
      (mul_le_mul_of_nonneg_right (le_max_left C D) (by positivity))
  intro hn
  apply upper_from excess_stat hf hd hh
  exact (hD m H (n/2) hm hh hu (by omega)).trans
    (mul_le_mul_of_nonneg_right (le_max_right C D) (by positivity))

theorem actual_lower (hf : f = T ∨ f = collatzStep) (hd : Odd d) (hm : 0 < m)
    (hh : 2^m ≤ H) (hn : m ≤ n+1) (a L : ℕ) :
    let J : ℝ := ((L-H-2^(n+2):ℕ):ℝ)
    let k : ℕ := n+1-m
    (m:ℝ)*J ≤ √((m:ℝ)^2+3*k) * sample multiple f n a d H L ∧
    (m:ℝ)*J ≤ √(2*(k:ℝ)+3) * sample excess f n a d H L ∧
    (0 < k → (1-exp (-(m:ℝ)^2/(2*k))) * J ≤ sample multiple f n a d H L) := by
  let J : ℝ := ((L-H-2^(n+2):ℕ):ℝ)
  let k := n+1-m
  have hj : 0 ≤ J := by unfold J;positivity
  have hp : 0 < H := lt_of_lt_of_le (by positivity) hh
  have he : n+1 = m+k := by unfold k;omega
  have h1 := sample_lower multiple_stat hf hd hp n a L
  have h2 := sample_lower excess_stat hf hd hp n a L
  rw [he] at h1 h2
  refine ⟨(mul_le_mul_of_nonneg_right (survive hh hm k) hj).trans ?_,
    (mul_le_mul_of_nonneg_right (population_lower hh k) hj).trans ?_,fun hk => ?_⟩
  · rw [mul_assoc,mul_comm _ J]
    exact mul_le_mul_of_nonneg_left h1 (sqrt_nonneg _)
  · rw [mul_assoc,mul_comm _ J]
    exact mul_le_mul_of_nonneg_left h2 (sqrt_nonneg _)
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_left (early hh hk) hj).trans h1

theorem actual_onset (hf : f = T ∨ f = collatzStep) (hd : Odd d)
    (hh : 2^(n+1) ≤ H) (a L : ℕ) :
    ((L-H-2^(n+2):ℕ):ℝ) ≤ sample multiple f n a d H L := by
  have hp := lt_of_lt_of_le (by positivity) hh
  have h := sample_lower multiple_stat hf hd hp n a L
  rwa [onset hh le_rfl (by omega),mul_one] at h

end
end CollatzVisits.Windows
