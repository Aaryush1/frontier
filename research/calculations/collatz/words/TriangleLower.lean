import ThreePlaces
import GermForms

/-!
# Lower bounds on products of independent forms at the three places

In dimension at least two the exceptional subspaces are avoided. In
dimension one each form is a nonzero fixed multiple of the coordinate
and we use the ordinary product formula.
-/

namespace Vocabulary.Triangle
open Filter Finset Height NumberField Module
variable {ι : Type} [Fintype ι]

omit [Fintype ι] in
lemma row_integral (x : ι → ℕ → ℤ) (n : ℕ) (i : ι) :
    IsIntegral ℤ (row x n i) := isIntegral_algebraMap (x:=x i n)

lemma height_cap [Nonempty ι] {x : ι → ℕ → ℤ} {n R N : ℕ}
    (h : row x n ≠ 0) (hb : ∀ i, (x i n).natAbs ≤ 2^(R*N)) :
    mulHeight (row x n) ≤ (2:ℝ)^((R:ℝ)*(N:ℝ)) := by
  apply (mulHeight_le_iSup_house_pow h (row_integral x n)).trans
  rw [finrank_self,pow_one,← Nat.cast_mul,Real.rpow_natCast]
  apply ciSup_le
  intro i
  have hhouse : house (row x n i) = ((x i n).natAbs:ℝ) := by simp [row]
  rw [hhouse]
  exact_mod_cast hb i

private lemma scalar_bound [Nonempty ι] [Subsingleton ι]
    (L : Fin 3 → ι → Forms ι) (hL : ∀ v, LinearIndependent ℚ (L v)) :
    ∃ c : ℝ, 0 < c ∧ ∀ z : ι → ℚ, z ≠ 0 → (∀ i, IsIntegral ℤ (z i)) →
      c ≤ ∏ v : Fin 3, ∏ i, localMag v (L v i z) := by
  let _ : Unique ι := uniqueOfSubsingleton (Classical.choice ‹Nonempty ι›)
  have repr (z : ι → ℚ) : z = z default • (1 : ι → ℚ) := by
    ext i
    rw [Pi.smul_apply,Pi.one_apply,smul_eq_mul,mul_one,Subsingleton.elim i default]
  have coeff (v : Fin 3) (z : ι → ℚ) : L v default z = z default * L v default 1 := by
    calc
      _ = L v default (z default • (1 : ι → ℚ)) := congrArg _ (repr z)
      _ = _ := by rw [map_smul,smul_eq_mul]
  have hcoeff (v : Fin 3) : L v default 1 ≠ 0 := by
    intro hz
    apply (hL v).ne_zero default
    apply LinearMap.ext
    intro z
    rw [coeff,hz,mul_zero,LinearMap.zero_apply]
  let c := ∏ v : Fin 3, localMag v (L v default 1)
  have hc : 0 < c := prod_pos fun v _ ↦ local_pos _ (hcoeff v)
  refine ⟨c,hc,fun z hz hi ↦ ?_⟩
  have h0 : z default ≠ 0 := fun h ↦ hz ((repr z).trans (by rw [h,zero_smul]))
  simp only [Fintype.prod_unique,coeff _ z,local_mul,prod_mul_distrib]
  exact le_mul_of_one_le_left hc.le (integral_lower (hi default) h0)

theorem subspace_lower [Nonempty ι] (x : ι → ℕ → ℤ)
    (hli : LinearIndependent ℚ (col x))
    (L : Fin 3 → ι → Forms ι) (hL : ∀ v, LinearIndependent ℚ (L v))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in U, c * mulHeight (row x n) ^ (-ε) ≤
      ∏ v : Fin 3, ∏ i, localMag v (L v i (row x n)) := by
  rcases subsingleton_or_nontrivial ι with h|h
  · obtain ⟨c,hc,hstep⟩ := scalar_bound L hL
    refine ⟨c,hc,?_⟩
    filter_upwards [row_ne_zero hli] with n hn
    have hh := Real.rpow_le_one_of_one_le_of_nonpos
      (one_le_mulHeight (row x n)) (neg_nonpos.mpr hε.le)
    exact (mul_le_of_le_one_right hc.le hh).trans (hstep _ hn (row_integral x n))
  obtain ⟨S,hS,hcover⟩ := exceptional_subspaces L hL hε
  refine ⟨1,by norm_num,?_⟩
  filter_upwards [row_ne_zero hli, outside_finite hli S hS] with n hn havoid
  rw [one_mul]
  by_contra! hlt
  obtain ⟨W,hW,hw⟩ := hcover _ hn (row_integral x n) hlt.le
  exact havoid W hW hw

end Vocabulary.Triangle
