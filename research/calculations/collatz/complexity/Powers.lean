import Adic23

/-!
# Quantitative extraction from the rational product estimate

The analytic input is applied one exponent at a time at the two primes
2, 3. Pass to a common integer constant for all collections of indices
in a finite window. The leading term is of maximal archimedean size.
-/
namespace CollatzPieces
open Finset

/-- Evertse's product estimate on integer tuples, specialised to
the single finite place 2 inside the three places ∞, 2 and 3. -/
def Rational23 (p : ℕ) : Prop :=
  ∀ (ι : Type) [Fintype ι] [Nonempty ι], ∃ c : ℝ, 0 < c ∧ ∀ f : ι → ℤ,
    (∀ I : Finset ι, I.Nonempty → ∑ i ∈ I, f i ≠ 0) →
    c * (⨆ i, nu 2 (f i)) * (⨆ i, ((f i).natAbs : ℝ)) ^ (-((p:ℝ)⁻¹)) ≤
      (∏ i, weight (f i)) * nu 2 (∑ i, f i)

private lemma clear_power {p : ℕ} (hp : 0 < p) {c a R b : ℝ} (hc : 0 < c) (ha : 0 ≤ a) (hR : 0 < R)
    (h : c * a * R ^ (-((p:ℝ)⁻¹)) ≤ b) :
    a^p ≤ (c^p)⁻¹ * b^p * R := by
  have e : (R ^ (-((p:ℝ)⁻¹))) ^ p = R⁻¹ := by
    rw [← Real.rpow_mul_natCast hR.le]
    have hp' : (p:ℝ) ≠ 0 := by positivity
    rw [neg_mul, inv_mul_cancel₀ hp',Real.rpow_neg_one]
  have he := pow_le_pow_left₀ (by positivity) h p
  rw [mul_pow, mul_pow, e] at he
  calc
    a^p = (c^p)⁻¹ * (c^p * a^p * R⁻¹) * R := by field_simp
    _ ≤ _ := by gcongr

private lemma Rational23.for_set {p : ℕ} (h : Rational23 p) (hp : 0 < p) (s : Finset ℕ) :
    ∃ C : ℕ, ∀ f : ℕ → ℤ, 0 ∈ s →
    (∀ i ∈ s, (f i).natAbs ≤ (f 0).natAbs) →
    (∀ u ⊆ s, u.Nonempty → ∑ i ∈ u, f i ≠ 0) →
    (nu 2 (f 0))^p ≤ (2:ℝ)^C *
      ((∏ i ∈ s, weight (f i)) * nu 2 (∑ i ∈ s, f i))^p * (f 0).natAbs := by
  by_cases hz : 0 ∈ s
  swap
  · exact ⟨0,fun _ h0 => (hz h0).elim⟩
  let z : s := ⟨0,hz⟩
  let : Nonempty s := ⟨z⟩
  obtain ⟨c,hc,he⟩ := h (↥s)
  obtain ⟨C,hC⟩ := pow_unbounded_of_one_lt ((c^p)⁻¹) (show (1:ℝ) < 2 by norm_num)
  refine ⟨C,fun f _ hi hv => ?_⟩
  have h0 : f 0 ≠ 0 := by
    simpa using hv {0} (singleton_subset_iff.mpr hz) (singleton_nonempty _)
  have hnv : ∀ I : Finset s, I.Nonempty → ∑ i ∈ I, f (i:ℕ) ≠ 0 := by
    intro I hI
    let e : s ↪ ℕ := ⟨Subtype.val,Subtype.val_injective⟩
    have hsub : I.map e ⊆ s := by
      intro i hmem
      obtain ⟨j,_,rfl⟩ := mem_map.mp hmem
      exact j.property
    simpa only [sum_map,e,Function.Embedding.coeFn_mk] using hv _ hsub hI.map
  have hsup : (⨆ i : s, ((f i).natAbs : ℝ)) = (f 0).natAbs := by
    apply le_antisymm
    · refine ciSup_le fun i => ?_
      exact_mod_cast hi _ i.property
    · exact le_ciSup (f:=fun i : s => ((f i).natAbs : ℝ)) (Set.finite_range _).bddAbove z
  have hnu : nu 2 (f 0) ≤ ⨆ i : s, nu 2 (f i) :=
    le_ciSup (f:=fun i : s => nu 2 (f i)) (Set.finite_range _).bddAbove z
  have est := he (fun i : s => f i) hnv
  rw [hsup, prod_coe_sort s (fun i => weight (f i)), sum_coe_sort s f] at est
  have hr : (0:ℝ) < (f 0).natAbs := by exact_mod_cast Int.natAbs_pos.mpr h0
  have hm := clear_power hp hc ((nu_nonneg _ _).trans hnu) hr est
  calc
    _ ≤ (⨆ i : s, nu 2 (f i))^p := pow_le_pow_left₀ (nu_nonneg _ _) hnu _
    _ ≤ _ := hm.trans (by
      gcongr
      exact pow_nonneg (mul_nonneg (prod_nonneg fun _ _ => weight_nonneg _) (nu_nonneg _ _)) _)

theorem Rational23.powerEstimate {p : ℕ} (h : Rational23 p) (hp : 0 < p) : PowerEstimate p := by
  intro M
  choose C hC using h.for_set hp
  refine ⟨(range M).powerset.sup C, fun s hs hz f hi hv => ?_⟩
  have hb : C s ≤ (range M).powerset.sup C := le_sup (f:=C) (mem_powerset.mpr hs)
  exact (hC s f hz hi hv).trans (by
    gcongr
    · exact pow_nonneg (mul_nonneg (prod_nonneg fun _ _ => weight_nonneg _) (nu_nonneg _ _)) _
    · norm_num)

end CollatzPieces
