import Mathlib
import DiophantineApproximation.UnitEquationSeveral

/-!
# Independence of distinct moving rational units

A relation between germs gives a relation on an ultrafilter-large set
of indices. Normalize by a nonzero term. The several-variable unit
equation theorem, in its finite-coordinate form, allows vanishing
subsums and supplies a finite set of possible coordinate-value pairs.
One of these ratios must be constant as a germ.
-/

namespace Vocabulary
open Finset Filter NumberField
open scoped Classical
noncomputable section

private lemma moving_units {ι : Type} (x : ι → ℕ → ℚ)
    (hu : ∀ i n, ∃ a b : ℤ, x i n = (2:ℚ)^a * 3^b) :
    ∃ (Γ : Subgroup ℚˣ) (u : ι → ℕ → ℚˣ), Γ.FG ∧
      (∀ i n, (u i n : ℚ) = x i n) ∧ ∀ i n, u i n ∈ Γ := by
  let two : ℚˣ := Units.mk0 2 (by norm_num)
  let three : ℚˣ := Units.mk0 3 (by norm_num)
  let Γ := Subgroup.closure ({two,three} : Set ℚˣ)
  have h2 : two ∈ Γ := Subgroup.subset_closure (by simp)
  have h3 : three ∈ Γ := Subgroup.subset_closure (by simp)
  choose a b he using hu
  refine ⟨Γ,fun i n ↦ two^(a i n) * three^(b i n),
    (Subgroup.fg_iff _).mpr ⟨_,rfl,Set.toFinite _⟩,?_,?_⟩
  · intro i n
    rw [he,Units.val_mul,Units.val_zpow_eq_zpow_val,Units.val_zpow_eq_zpow_val]
    rfl
  exact fun i n ↦ Γ.mul_mem (Γ.zpow_mem h2 _) (Γ.zpow_mem h3 _)

private lemma germ_relation {ι : Type} [Fintype ι] {U : Filter ℕ}
    {x : ι → ℕ → ℚ} {c : ι → ℚ}
    (h : ∑ i, c i • (↑(x i) : Germ U ℚ) = 0) :
    ∀ᶠ n in U, ∑ i, c i * x i n = 0 := by
  have hc : (↑(∑ i, c i • x i) : Germ U ℚ) = ↑(0 : ℕ → ℚ) := by
    change Germ.coeAddHom U (∑ i, c i • x i) = 0
    rw [map_sum]
    exact h
  have he := Germ.coe_eq.mp hc
  filter_upwards [he] with n hn
  simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] using hn

private lemma normalize_relation {ι : Type} [Fintype ι] (x c : ι → ℚ)
    (j : ι) (hc : c j ≠ 0) (hx : x j ≠ 0) (he : ∑ i, c i * x i = 0) :
    ∑ i ∈ (univ.erase j).filter (fun i ↦ c i ≠ 0), (-c i / c j) * (x i / x j) = 1 := by
  have hsum := sum_erase_add univ (fun i ↦ c i * x i) (mem_univ j)
  rw [he] at hsum
  have hm (i : ι) : (-c i / c j) * (x i / x j) = -(c i * x i) / (c j * x j) := by
    rw [div_mul_div_comm,neg_mul]
  simp_rw [hm]
  rw [sum_filter_of_ne,←sum_div,sum_neg_distrib,div_eq_iff (mul_ne_zero hc hx),one_mul]
  · linear_combination -hsum
  intro i _ hi hz
  exact hi (by simp [hz])

theorem unit_independent {ι : Type} [Fintype ι] (x : ι → ℕ → ℚ)
    (hu : ∀ i n, ∃ a b : ℤ, x i n = (2:ℚ)^a * 3^b)
    (hr : ∀ i j : ι, i ≠ j → ∀ c : ℚ,
      ¬ (∀ᶠ n in (hyperfilter ℕ : Filter ℕ), x i n = c * x j n)) :
    LinearIndependent ℚ (fun i => (↑(x i) : Filter.Germ (hyperfilter ℕ : Filter ℕ) ℚ)) := by
  obtain ⟨Γ,u,hΓ,hux,hmem⟩ := moving_units x hu
  obtain ⟨S,hS⟩ := exists_finset_le_unit hΓ
  apply Fintype.linearIndependent_iff.mpr
  intro c hc j
  by_contra hj
  let J := (univ.erase j).filter (fun i ↦ c i ≠ 0)
  let b := fun i ↦ -c i / c j
  obtain ⟨G,hG,hsol⟩ := exists_finite_forall_exists_apply_eq S b J (by
    intro I hI
    apply finite_unitSolutions
    intro i
    exact div_ne_zero (neg_ne_zero.mpr (mem_filter.mp (hI i.2)).2) hj)
  have avoid : ∀ᶠ n in (hyperfilter ℕ : Filter ℕ),
      ∀ z ∈ G, z.1 ∈ J → x z.1 n ≠ (z.2:ℚ) * x j n := by
    apply hG.eventually_all.mpr
    intro z _
    by_cases hz : z.1 ∈ J
    · have hne := (mem_erase.mp (mem_filter.mp hz).1).1
      have h := (not_eventually.mp (hr z.1 j hne z.2)).eventually
      exact h.mono (fun _ hh _ ↦ hh)
    exact Eventually.of_forall fun _ h ↦ (hz h).elim
  obtain ⟨n,hn,havoid⟩ := ((germ_relation hc).and avoid).exists
  have hx : x j n ≠ 0 := by rw [←hux]; exact (u j n).ne_zero
  let y := fun i ↦ u i n / u j n
  have hy (i : ι) : (y i:ℚ) = x i n / x j n := by
    rw [show y i = u i n / u j n from rfl,Units.val_div_eq_div_val,hux,hux]
  have h1 : ∑ i ∈ J, b i * (y i:ℚ) = 1 := by
    simp_rw [hy]
    exact normalize_relation (fun i ↦ x i n) c j hj hx hn
  obtain ⟨z,hz,hzi,hzy⟩ := hsol y (fun i ↦ hS (Γ.div_mem (hmem i n) (hmem j n))) h1
  apply havoid z hz hzi
  exact (div_eq_iff hx).mp ((hy z.1).symm.trans (congrArg (fun a : ℚˣ ↦ (a:ℚ)) hzy))

end
end Vocabulary
