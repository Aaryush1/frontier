import GermForms
import ThreePlaces

/-!
# Exponential growth rates and products at the three places

If the sum of the rates is negative, a single small positive slack works
for every coordinate and also pays for the negative power of the height.
The residual exponential decay contradicts any fixed positive constant.
-/

namespace Vocabulary.Triangle
open Filter Finset
open scoped Topology

variable {ι : Type} [Fintype ι]

lemma prod_rates (B : Fin 3 → ι → ℝ) (x : Fin 3 → ι → ℕ → ℤ) (N : ℕ → ℕ)
    (hr : ∀ v i, ∀ δ : ℝ, 0 < δ → ∀ᶠ n in U,
      localMag v (x v i n : ℚ) ≤ (2:ℝ)^((B v i+δ)*(N n : ℝ)))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in U, (∏ v, ∏ i, localMag v (row (x v) n i)) ≤
      (2:ℝ)^(((∑ v, ∑ i, B v i) + 3*Fintype.card ι*ε)*(N n : ℝ)) := by
  have ha : ∀ᶠ n in U, ∀ v i,
      localMag v (row (x v) n i) ≤ (2:ℝ)^((B v i+ε)*(N n : ℝ)) :=
    eventually_all.mpr fun v ↦ eventually_all.mpr fun i ↦ hr v i ε hε
  filter_upwards [ha] with n hn
  calc
    _ ≤ ∏ v, ∏ i, (2:ℝ)^((B v i+ε)*(N n : ℝ)) :=
      prod_le_prod (fun _ _ ↦ prod_nonneg fun _ _ ↦ local_nonneg _ _)
        (fun v _ ↦ prod_le_prod (fun _ _ ↦ local_nonneg _ _) (fun i _ ↦ hn v i))
    _ = _ := by
      simp_rw [← Real.rpow_sum_of_pos (by norm_num : (0:ℝ) < 2)]
      congr 1
      simp only [← sum_mul,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,
        Fintype.card_fin,Nat.cast_ofNat]

lemma rates_nonneg {S K : ℝ} (hK : 0 ≤ K) (R : ℕ) (N : ℕ → ℕ)
    (hN : Tendsto N U atTop)
    (h : ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in U,
      c * ((2:ℝ)^((R:ℝ)*(N n : ℝ)))^(-ε) ≤
        (2:ℝ)^((S+K*ε)*(N n : ℝ))) :
    0 ≤ S := by
  by_contra! hs
  let ε := -S / (K+R+1)
  have hd : 0 < K+(R:ℝ)+1 := by positivity
  have hp : 0 < ε := div_pos (by linarith) hd
  have he : ε*(K+R+1) = -S := div_mul_cancel₀ _ hd.ne'
  obtain ⟨c,hc,hb⟩ := h ε hp
  have hv : Tendsto (fun n ↦ ((2:ℝ)^(-ε))^(N n)) U (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity : 0 ≤ (2:ℝ)^(-ε))
      (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_neg_of_pos hp))).comp hN
  obtain ⟨n,hn,hl⟩ := (hb.and (hv.eventually (gt_mem_nhds hc))).exists
  have hd' : (S+K*ε)*(N n : ℝ) =
      -ε*(N n : ℝ) + ((R:ℝ)*(N n : ℝ))*(-ε) := by
    linarith only [congrArg (fun z : ℝ ↦ z*(N n:ℝ)) he]
  rw [← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2),hd',Real.rpow_add (by norm_num : (0:ℝ) < 2),
    Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)] at hn
  exact (not_le.mpr hl) (le_of_mul_le_mul_right hn (by positivity))

end Vocabulary.Triangle
