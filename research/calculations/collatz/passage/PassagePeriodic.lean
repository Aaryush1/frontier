import PassageIterate
/-!
# Finite-period tests on the label at a uniformly chosen start below N
-/
open Finset Real
namespace CollatzVisits.Passage
noncomputable section

variable {f g : ℕ → ℝ} {N n m K : ℕ}

lemma avg_sub (f g : ℕ → ℝ) (X : ℕ) :
    H false (fun i => f i - g i) X (2*X) = avg f X - avg g X := by
  simp only [avg,H_count,sum_sub_distrib,sub_div]

lemma test_sub (hf : Test f) (hg : Test g) : ∀ i, |f i - g i| ≤ 1 := by
  intro i
  obtain ⟨hl,hu⟩ := hf i
  obtain ⟨ha,hb⟩ := hg i
  exact abs_le.mpr ⟨by linarith,by linarith⟩

lemma period_scale (hm : 0 < m) (hn : 2^(52*(m*K)) ≤ n) :
    (K:ℝ)*2^(25*(m*K)) ≤ √((n:ℝ)+1) := by
  have hk : K ≤ 2^(m*K) := le_trans (le_mul_of_one_le_left (Nat.zero_le _) hm)
    (Nat.lt_two_pow_self (n:=m*K)).le
  have h : (K*2^(25*(m*K)))^2 ≤ n+1 := by
    apply le_trans (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ hk) 2)
    rw [←pow_add,←pow_mul,show (m*K+25*(m*K))*2=52*(m*K) by omega]
    omega
  exact le_sqrt_of_sq_le (by exact_mod_cast h)

lemma divide_period {C A B : ℝ} (hc : 1 ≤ C) (hk : 0 < K) (hm : 0 < m)
    (hn : 2^(52*(m*K)) ≤ n)
    (h : √((n:ℝ)+1) * |A-B| ≤ 4*(C * 2^(25*(m*K)) + √((n:ℝ)+1) * (4/K))*N) :
    K * |A-B| ≤ (4*C+16)*N := by
  have hp : 0 < (K:ℝ) := by positivity
  have hc' : 0 ≤ C := by linarith
  have he := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (period_scale hm hn) hc')
    (Nat.cast_nonneg (α:=ℝ) N)
  have h' := mul_le_mul_of_nonneg_left h hp.le
  have hq : K * (4/(K:ℝ)) = 4 := mul_div_cancel₀ _ hp.ne'
  apply le_of_mul_le_mul_left _ (by positivity : 0 < √((n:ℝ)+1))
  linarith [congrArg (fun x : ℝ => √((n:ℝ)+1) * x * N) hq]

theorem period_prefix (α : Type*) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ {F : ℕ → ℕ} {p M n N m r K : ℕ} {S : α → α} {l : ℕ → α} {g : α → ℝ},
    Label F M S l → clock F p → Test g → Period S g m → 2^(2*n)*(M+1) ≤ N →
    r < m → 0 < K → 2^(52*(m*K)) ≤ n →
    K * |(∑ i ∈ range N,g (l i)) - ∑ i ∈ range N,g (S^[r] (l i))| ≤ C*N := by
  obtain ⟨C,hC,hb⟩ := residue_dyad α
  refine ⟨4*C+16,by linarith,fun {F} {p M n N m r K} {S} {l} {g} hl hf hg hm hn hr hk hu => ?_⟩
  apply divide_period hC hk (by omega : 0 < m) hu
  rw [←sum_sub_distrib]
  have hd : 1 ≤ C * 2^(25*(m*K)) + √((n:ℝ)+1) * (4/K) :=
    (one_le_mul_of_one_le_of_one_le hC (one_le_pow₀ (by norm_num))).trans
      (le_add_of_nonneg_right (by positivity))
  apply to_prefix (test_sub (hg.pre l) (hg.pre (S^[r] ∘ l))) (by positivity)
    (sqrt_nonneg _) (sqrt_le_X le_rfl) hd _ (prefix_barrier hn)
  intro X hx
  rw [avg_sub]
  exact hb hl hf hg hm hx hr hk

end
end CollatzVisits.Passage
