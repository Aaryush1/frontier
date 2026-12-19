import FormalConjectures.Paper.WeakTiling


/-!
# A finite obstruction to proper tiling by 60 open intervals

We use the counterexample published by Pietro Bogani and OpenAI Codex
(GPT-6.2 Astra), including the mask and the fractional covering weights.
https://github.com/pietrobogani/solved-conjectures/tree/f96d7c6719f856284ad7bd7c1bd72df1f64bcf31/results/weak-tiling-4-2

The argument here uses local incompatibilities in every hypothetical
integer tiling. Two forced translations imply period 1800. Nine integer
weights modulo 27 then obstruct the exact covering equations.

The 60-site mask and weights are packed as base-65536 and base-256
digits, respectively. For separation d the d-th base-65536 digit of
certData encodes its derivation level in three low bits, and its proof
index above them. Level 1 stores a pair of sites separated by d. Higher
levels store a row shifted by 4096 whose coverage contradicts an earlier
forbidden distance for every choice of site.
-/


namespace Fractional
noncomputable section

open MeasureTheory Set

def shape (w : Fin 60 → ℕ) : Set ℝ :=
  ⋃ i, Set.Ioo (2 * (w i : ℝ)) (2 * (w i : ℝ) + 1)

def Exact (w : Fin 60 → ℕ) (f : ℤ → ℕ) : Prop :=
  ∀ z : ℤ, ∑ i : Fin 60, f (z - w i) = 1

def Fraction (w : Fin 60 → ℕ) (f : ℤ → ℕ) : Prop :=
  ∀ z : ℤ, ∑ i : Fin 60, f (z - 2 * (w i : ℤ)) = 240

end
end Fractional

namespace Fractional
noncomputable section
open WeakTiling MeasureTheory Set

private theorem cell_gap {w : Fin 60 → ℕ} (hs : StrictMono w) {i j : Fin 60}
    (hij : i < j) : 2 * (w i : ℝ) + 1 < 2 * (w j : ℝ) := by
  have h : (w i : ℝ) + 1 ≤ (w j : ℝ) := by exact_mod_cast Nat.succ_le_of_lt (hs hij)
  linarith

theorem is_union {w : Fin 60 → ℕ} (hs : StrictMono w) :
    IsUnionOfNIntervals 60 (shape w) := by
  refine ⟨fun i => 2 * (w i : ℝ), fun i => 2 * (w i : ℝ) + 1, ?_,
    fun _ _ h => cell_gap hs h, rfl⟩
  intro i
  exact lt_add_one _

theorem is_bounded (w : Fin 60 → ℕ) : Bornology.IsBounded (shape w) := by
  unfold shape
  exact Bornology.isBounded_iUnion.mpr fun _ => Metric.isBounded_Ioo _ _

theorem is_measurable (w : Fin 60 → ℕ) : MeasurableSet (shape w) := by
  unfold shape
  exact MeasurableSet.iUnion fun _ => measurableSet_Ioo

theorem distinct_cells {w : Fin 60 → ℕ} (hs : StrictMono w) {i j : Fin 60} (h : i ≠ j) :
    Disjoint (Ioo (2 * (w i : ℝ)) (2 * (w i : ℝ) + 1))
      (Ioo (2 * (w j : ℝ)) (2 * (w j : ℝ) + 1)) := by
  apply Set.disjoint_left.mpr
  intro x hi hj
  rcases lt_or_gt_of_ne h with h | h
  · exact (not_lt_of_ge (cell_gap hs h).le) (hj.1.trans hi.2)
  · exact (not_lt_of_ge (cell_gap hs h).le) (hi.1.trans hj.2)

/-- Away from the integer endpoints, each cell picks out one integer shift. -/
theorem translated_cell {x : ℝ} (hx : ∀ z : ℤ, x ≠ z) (j : ℤ) (k : ℕ) :
    x - j ∈ Ioo (2*(k:ℝ)) (2*(k:ℝ)+1) ↔ ⌊x⌋ - 2*(k:ℤ) = j := by
  have hne := hx (j + 2 * (k:ℤ))
  rw [mem_Ioo, sub_eq_iff_eq_add, Int.floor_eq_iff]
  push_cast at hne ⊢
  constructor
  · rintro ⟨hl, hu⟩
    constructor <;> linarith
  · rintro ⟨hl, hu⟩
    have hlt := lt_of_le_of_ne hl (Ne.symm hne)
    constructor <;> linarith

/-- Removing the mass at zero subtracts exactly one from the normalized
    row when the observation point lies in the shape. -/
theorem real_row {w : Fin 60 → ℕ} (hs : StrictMono w) {f : ℤ → ℕ}
    (h : Fraction w f) (h0 : f 0 = 240) {x : ℝ} (hx : ∀ z : ℤ, x ≠ z) :
    ∑ i : Fin 60, ((if ⌊x⌋ - 2 * (w i : ℤ) = 0 then 0 else
          (f (⌊x⌋ - 2 * (w i : ℤ)) : ℝ)) / 240) =
        (shape w)ᶜ.indicator (fun _ => (1 : ℝ)) x := by
  let z (i : Fin 60) : ℤ := ⌊x⌋ - 2 * (w i : ℤ)
  have cell (i : Fin 60) : z i = 0 ↔ x ∈ Ioo (2 * (w i : ℝ)) (2 * (w i : ℝ) + 1) := by
    simpa only [z, Int.cast_zero, sub_zero] using (translated_cell hx 0 (w i)).symm
  have total : ∑ i : Fin 60, (f (z i) : ℝ) = 240 := by
    exact_mod_cast (show ∑ i, f (z i) = 240 from h ⌊x⌋)
  change ∑ i : Fin 60, ((if z i = 0 then 0 else (f (z i) : ℝ)) / 240) = _
  rw [← Finset.sum_div]
  by_cases hm : x ∈ shape w
  · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hm
    have drop (j : Fin 60) :
        (if z j = 0 then 0 else (f (z j) : ℝ)) =
          (f (z j) : ℝ) - (if j = i then 240 else 0) := by
      by_cases hji : j = i
      · subst j
        simp [(cell i).mpr hi, h0]
      · have hn : z j ≠ 0 := fun he =>
          Set.disjoint_left.mp (distinct_cells hs hji) ((cell j).mp he) hi
        simp [hn, hji]
    simp_rw [drop]
    rw [Finset.sum_sub_distrib, total]
    simp [Set.indicator, hm]
  · have keep (j : Fin 60) : z j ≠ 0 := fun he =>
      hm (Set.mem_iUnion.mpr ⟨j, (cell j).mp he⟩)
    simp_rw [if_neg (keep _)]
    rw [total]
    norm_num [Set.indicator, hm]

end
end Fractional

namespace Fractional
noncomputable section
open WeakTiling MeasureTheory Set
open scoped ENNReal

/-- The value at zero is removed to tile only the complement. -/
private def atomWeight (f : ℤ → ℕ) (j : ℤ) : ℝ :=
  (if j = 0 then 0 else (f j : ℝ)) / 240

private def atomMeasure (f : ℤ → ℕ) : Measure ℝ :=
  Measure.sum fun j : ℤ => ENNReal.ofReal (atomWeight f j) • Measure.dirac (j : ℝ)

/-- A finite list of possible sites suffices to evaluate the atomic measure. -/
private theorem atomMeasure_apply (f : ℤ → ℕ) {s : Set ℝ} (hs : MeasurableSet s)
    (B : Finset ℤ) (hB : ∀ j : ℤ, (j : ℝ) ∈ s → j ∈ B) :
    atomMeasure f s =
      ∑ j ∈ B, ENNReal.ofReal (atomWeight f j) * s.indicator 1 (j : ℝ) := by
  rw [atomMeasure, Measure.sum_apply _ hs]
  simp only [Measure.smul_apply, smul_eq_mul, Measure.dirac_apply]
  refine tsum_eq_sum fun j hj => ?_
  rw [Set.indicator_of_notMem (mt (hB j) hj), mul_zero]

private theorem atomMeasure_local (f : ℤ → ℕ) : IsLocallyFiniteMeasure (atomMeasure f) := by
  refine ⟨fun x => ⟨Ioo (x - 1) (x + 1), Ioo_mem_nhds (by linarith) (by linarith), ?_⟩⟩
  let B := Finset.Icc ⌊x - 1⌋ ⌈x + 1⌉
  have hB (j : ℤ) (hj : (j : ℝ) ∈ Ioo (x - 1) (x + 1)) : j ∈ B := by
    refine Finset.mem_Icc.mpr ⟨?_, ?_⟩
    · exact_mod_cast (Int.floor_le (x - 1)).trans hj.1.le
    · exact_mod_cast hj.2.le.trans (Int.le_ceil (x + 1))
  rw [atomMeasure_apply f measurableSet_Ioo B hB]
  refine ENNReal.sum_lt_top.mpr fun j _ => ?_
  by_cases hj : (j : ℝ) ∈ Ioo (x - 1) (x + 1)
  · simp [hj]
  · simp [hj]

/-- At a nonintegral point the translated set contains one integer per interval. -/
private theorem atomMeasure_row {w : Fin 60 → ℕ} (hs : StrictMono w) (f : ℤ → ℕ)
    {x : ℝ} (hx : ∀ z : ℤ, x ≠ z) :
    (∫ t, (shape w).indicator (fun _ => (1 : ℝ)) (x - t) ∂atomMeasure f) =
      ∑ i : Fin 60, atomWeight f (⌊x⌋ - 2 * (w i : ℤ)) := by
  let s := (fun t : ℝ => x - t) ⁻¹' shape w
  let j (i : Fin 60) := ⌊x⌋ - 2 * (w i : ℤ)
  have hm : MeasurableSet s := (is_measurable w).preimage (by fun_prop)
  have hj (z : ℤ) : (z : ℝ) ∈ s ↔ ∃ i, j i = z := by
    simp only [s, mem_preimage, shape, mem_iUnion, translated_cell hx, j]
  have hinj : Function.Injective j := by
    intro i k he
    apply hs.injective
    dsimp [j] at he
    omega
  have hB (z : ℤ) (hz : (z : ℝ) ∈ s) : z ∈ Finset.univ.image j := by
    obtain ⟨i, hi⟩ := (hj z).mp hz
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hi⟩
  have hpre : (fun t : ℝ => (shape w).indicator (fun _ => (1 : ℝ)) (x - t)) =
      s.indicator 1 := by
    funext t
    exact (Set.indicator_comp_right (s := shape w) (g := fun _ => (1 : ℝ))
      (x := t) (fun y : ℝ => x - y)).symm
  have hmass : atomMeasure f s = ∑ i, ENNReal.ofReal (atomWeight f (j i)) := by
    rw [atomMeasure_apply f hm _ hB, Finset.sum_image hinj.injOn]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi : (j i : ℝ) ∈ s := (hj _).mpr ⟨i, rfl⟩
    rw [Set.indicator_of_mem hi, Pi.one_apply, mul_one]
  rw [hpre, integral_indicator_one hm, measureReal_def, hmass, ENNReal.toReal_sum]
  · refine Finset.sum_congr rfl fun i _ => ENNReal.toReal_ofReal ?_
    unfold atomWeight
    split <;> positivity
  · exact fun _ _ => ENNReal.ofReal_ne_top

theorem fractional_cover {w : Fin 60 → ℕ} (hs : StrictMono w) {f : ℤ → ℕ}
    (h : Fraction w f) (h0 : f 0 = 240) :
    ∃ ν : Measure ℝ, IsWeakTilingMeasure (shape w) ν := by
  refine ⟨atomMeasure f, is_bounded w, is_measurable w, atomMeasure_local f, ?_⟩
  have hnonint : ∀ᵐ x ∂(volume : Measure ℝ), ∀ z : ℤ, x ≠ (z : ℝ) := by
    refine ae_all_iff.mpr fun z => ?_
    simp [ae_iff]
  filter_upwards [hnonint] with x hx
  exact (atomMeasure_row hs f hx).trans (real_row hs h h0 hx)

end
end Fractional

namespace Fractional
noncomputable section
open WeakTiling MeasureTheory Set ENNReal

/-- Adding the unshifted tile changes the almost-everywhere covering count to one. -/
private theorem complete_cover {Ω : Set ℝ} {ν : Measure ℝ}
    (h : IsWeakTilingMeasure Ω ν) :
    ∀ᵐ x ∂(volume : Measure ℝ),
      (ν + Measure.dirac (0 : ℝ)) ((fun t : ℝ => x - t) ⁻¹' Ω) = 1 := by
  obtain ⟨hb, hm, hν, he⟩ := h
  let _ : IsLocallyFiniteMeasure ν := hν
  filter_upwards [he] with x hx
  let B := (fun t : ℝ => x - t) ⁻¹' Ω
  have hB : MeasurableSet B := hm.preimage (measurable_const.sub measurable_id)
  have hdist : Isometry (fun t : ℝ => x - t) := by
    apply Isometry.of_dist_eq
    intro a b
    rw [Real.dist_eq, Real.dist_eq, show x - a - (x - b) = -(a - b) by ring, abs_neg]
  have hfin : ν B ≠ ∞ := (hdist.antilipschitz.isBounded_preimage hb).measure_lt_top.ne
  have hi : (ν B).toReal = Ωᶜ.indicator (fun _ => (1 : ℝ)) x := by
    rw [← hx, ← measureReal_def, ← integral_indicator_one hB]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun t =>
      Set.indicator_comp_right (s := Ω) (g := fun _ => (1 : ℝ)) (fun a => x - a)
  change (ν + Measure.dirac (0 : ℝ)) B = 1
  rw [Measure.add_apply, Measure.dirac_apply, ← ENNReal.ofReal_toReal hfin, hi]
  by_cases hxΩ : x ∈ Ω <;> simp [B, hxΩ]

private def unit_atoms (T : Set ℝ) : Measure ℝ :=
  Measure.sum (fun t : T => Measure.dirac (t : ℝ)) + Measure.dirac (0 : ℝ)

/-- The mass of a measurable set is zero or at least one, even for an arbitrary index set. -/
private theorem unit_atoms_gap (T : Set ℝ) {A : Set ℝ} (ha : MeasurableSet A) :
    unit_atoms T A = 0 ∨ 1 ≤ unit_atoms T A := by
  rw [unit_atoms, Measure.add_apply]
  by_cases h0 : (0 : ℝ) ∈ A
  · right
    rw [Measure.dirac_apply_of_mem h0]
    exact le_add_of_nonneg_left (by positivity)
  rw [Measure.dirac_apply, indicator_of_notMem h0, add_zero, Measure.sum_apply _ ha]
  by_cases h : ∃ t : T, (t : ℝ) ∈ A
  · right
    obtain ⟨t, ht⟩ := h
    exact (Measure.dirac_apply_of_mem ht).symm.le.trans (ENNReal.le_tsum t)
  · left
    apply ENNReal.tsum_eq_zero.mpr
    intro t
    rw [Measure.dirac_apply, indicator_of_notMem (show (t : ℝ) ∉ A from fun ht => h ⟨t, ht⟩)]

private def window (x : ℝ) (z : ℤ) : Set ℝ :=
  Ioo (x + 2 * (z : ℝ) - 1) (x + 2 * (z : ℝ))

private theorem window_identity (x : ℝ) (z : ℤ) (k : ℕ) :
    (fun t : ℝ => x + 2 * (z : ℝ) - t) ⁻¹' Ioo (2 * (k : ℝ)) (2 * (k : ℝ) + 1) =
      window x (z - k) := by
  ext t
  simp only [window, mem_preimage, mem_Ioo, Int.cast_sub, Int.cast_natCast]
  constructor <;> intro ht <;> constructor <;> linarith [ht.1, ht.2]

/-- Pick a common offset for all countably many integral rows. -/
private theorem exact_window_rows {w : Fin 60 → ℕ} (hs : StrictMono w)
    {T : Set ℝ} (h : IsProperTiling (shape w) T) :
    ∃ x : ℝ, ∀ z : ℤ, ∑ i : Fin 60, unit_atoms T (window x (z - w i)) = 1 := by
  have he : ∀ᵐ x ∂(volume : Measure ℝ), ∀ z : ℤ,
      unit_atoms T ((fun t : ℝ => x + 2 * (z : ℝ) - t) ⁻¹' shape w) = 1 := by
    apply ae_all_iff.mpr
    intro z
    exact (measurePreserving_add_right (volume : Measure ℝ) (2 * (z : ℝ))).quasiMeasurePreserving.ae
      (complete_cover h)
  obtain ⟨x, hx⟩ := he.exists
  refine ⟨x, fun z => ?_⟩
  specialize hx z
  rw [shape, preimage_iUnion, measure_iUnion, tsum_fintype] at hx
  · simpa only [window_identity] using hx
  · intro i j hij
    exact (distinct_cells hs hij).preimage _
  · intro i
    exact measurableSet_Ioo.preimage (measurable_const.sub measurable_id)

theorem proper_extract {w : Fin 60 → ℕ} (hs : StrictMono w)
    {T : Set ℝ} (h : IsProperTiling (shape w) T) :
    ∃ f : ℤ → ℕ, Exact w f := by
  obtain ⟨x, hx⟩ := exact_window_rows hs h
  let mass (z : ℤ) := unit_atoms T (window x z)
  let f (z : ℤ) : ℕ := if mass z = 0 then 0 else 1
  have hle (z : ℤ) : mass z ≤ 1 := by
    have hsingle := Finset.single_le_sum
      (f := fun i : Fin 60 => mass (z + w 0 - w i))
      (fun _ _ => zero_le) (Finset.mem_univ 0)
    simpa only [add_sub_cancel_right] using hsingle.trans_eq (hx (z + w 0))
  have hcast (z : ℤ) : (f z : ℝ≥0∞) = mass z := by
    by_cases hz : mass z = 0
    · simp [f, hz]
    rw [show f z = 1 from if_neg hz, Nat.cast_one]
    have hgap := unit_atoms_gap T (A := window x z) measurableSet_Ioo
    exact le_antisymm (hgap.resolve_left hz) (hle z)
  refine ⟨f, fun z => ?_⟩
  apply Nat.cast_injective (R := ℝ≥0∞)
  rw [Nat.cast_sum, Nat.cast_one]
  simp_rw [hcast]
  exact hx z

end
end Fractional

namespace Fractional

def siteData : ℕ := 0x6d906c206a9067906680649062205fa05dd05c805ad05a0057d055a054d051d050004ba04b104920481046004510438042103f203f10398038503550352032a032502f802f502d002c5028a02590230022901f901ea01c901c2019901900168012d012200fd00cd00c8009d0082006d005a002800010000

def weightData : ℕ := 0xa000a0008000a00000000000a000a00080000000a0000000a000a000c000a000a0000000a00000008000a000a00000000000a0008000a000a002d000a000a0008000a00000000000a000a00080000000a0000000a000a0000000a000a0000000a00000008000a000a00000000000a0008000a000a002d000a000a0008000a00000000000a000a00080000000a0000000a000a000c000a000a0000000a00000008000a000a00000000000a0008000a000a003c000a000a0008000a00000000000a000a00080000000a0000000a000a000c000a000a0000000a00000008000a000a00000000000a0008000a000a002d000a000a0008000a00000000000a000a00080000000a0000000a000a0000000a000a0000000a00000008000a000a00000000000a0008000a000a0000000a000a0008000a00000000000a000a00080000000a0000000a000a000c000a000a0000000a00000008000a000a00000000000a0008000a000a0000000a000a0008000a00000000000a000a00080000000a0000000a000a000c000a000a0000000a00000008000a000a00000000000a0008000a000a002d000a000a0008000a00000000000a000a00080000000a0000000a000a0000000a000a0000000a00000008000a000a00000000000a0008000a000a002d000a000a0008000a00000000000a000a00080000000a0000000a000a000c000a000a0000000a00000008000a000a00000000000a0008000a000a003c000a000a0008000a00000000000a000a00080000000a0000000a000a000c000a000a0000000a00000008000a000a00000000000a0008000a000a0000000a000a0008000a00000000000a000a00080000000a0000000a000a0000000a000a0000000a00000008000a000a00000000000a0008000a000a002d000a000a0008000a00000000000a000a00080000000a0000000a000a000c000a000a0000000a00000008000a000a00000000000a0008000a000a0000000a000a0008000a00000000000a000a00080000000a0000000a000a000c000a000a0000000a00000008000a000a00000000000a0008000a000a002d000a000a0008000a00000000000a000a00080000000a0000000a000a0000000a000a0000000a00000008000a000a00000000000a0008000a000a002d000a000a0008000a00000000000a000a00080000000a0000000a000a000c000a000a0000000a00000008000a000a00000000000a0008000a000a0000000a000a0008000a00000000000a000a00080000000a0000000a000a000c000a000a0000000a00000008000a000a00000000000a0008000a000a002d000a000a0008000a00000000000a000a00080000000a0000000a000a0000000a000a0000000a00000008000a000a00000000000a0008000a000a002d000a000a0008000a00000000000a000a00080000000a0000000a000a000c000a000a0000000a00000008000a000a00000000000a0008000a000a0000000a000a0008000a00000000000a000a00080000000a0000000a000a000c000a000a0000000a00000008000a000a00000000000a0008000a000a002d000a000a0008000a00000000000a000a00080000000a0000000a000a0000000a000a0000000a00000008000a000a00000000000a0008000a000a0000000a000a0008000a00000000000a000a00080000000a0000000a000a000c000a000a0000000a00000008000a000a00000000000a0008000a000a003c000a000a0008000a00000000000a000a00080000000a0000000a000a000c000a000a0000000a00000008000a000a00000000000a0008000a000a002d000a000a0008000a00000000000a000a00080000000a0000000a000a0000000a000a0000000a00000008000a000a00000000000a0008000a000a002d000a000a0008000a00000000000a000a00080000000a0000000a000a000c000a000a0000000a00000008000a000a00000000000a0008000a000a0000000a000a0008000a00000000000a000a00080000000a0000000a000a000c000a000a0000000a00000008000a000a00000000000a0008000a000a0000000a000a0008000a00000000000a000a00080000000a0000000a000a0000000a000a0000000a00000008000a000a00000000000a0008000a000a002d000a000a0008000a00000000000a000a00080000000a0000000a000a000c000a000a0000000a00000008000a000a00000000000a0008000a000a003c000a000a0008000a00000000000a000a00080000000a0000000a000a000c000a000a0000000a00000008000a000a00000000000a0008000a000a002d000a000a0008000a00000000000a000a00080000000a0000000a000a0000000a000a0000000a00000008000a000a00000000000a0008000a000a002d000a000a0008000a00000000000a000a00080000000a0000000a000a000c000a000a0000000a00000008000a000a00000000000a0008000a000a00f0

def dualData : ℕ := 0x1a0e081a171a1a0511

def certData : ℕ := 0xd692000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d46a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d3c2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000cb0a0000000000000000000000000000cb52000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c1aa0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c01200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000bd42000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008f0300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b4d20000000000000000000000000000000000000000000000000000000000000000000000000000bbb300000000000000000000000000000000000000000000b0cc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b0cc000000000000ba7300000000000000000000000000000000000000000000b2ac00000000000000000000000000006ea16ea900000000000000000000000000000000b2020000b2ab00000000000000000000000000000000000000006cc16cc900000000000000000000b8e300000000000000000000b8b30000000000006eb10000b0cc000000000000000000006ae16ae900000000000000000000000000000000000000000000b06a00006cd100000000b0cc000000000000000000000000000000000000000000000000000000000000b0cc000000000000000000006af100006eb90000b8f30000000000006901690900000000a3ab0000b2ab0000000000000000000000006ec100000000b2936cd9672900000000000000000000ac1200000000000000000000b5e30000000000006ec900006ce1000000000000691100006af90000b5730000ba33000065416549000000000000000000000000878c6ce90000000000006ed10000000000000000000000000000000000000000ac12000000000000b473000000000000aeb400006b0900006cf1000000006361655100006919000000000000a3ab0000a3ab00000000000000000000000000006ed900000000673900006ee10000000000000000a94200000000000000000000ac120000000000000000000067416cf961890000692900006d010000b2a30000b10a00006559000000000000000000000000a76ab673674900000000000000006b190000a94200005fa16ee90000000000000000000000000000000000006191ac120000aa540000000000006751000000006379656900006d09000000000000a9920000a3ab000000000000000000000000a76a6ef10000638100000000000069390000000000005be16ef90000000000000000000000000000000000000000a88a6d115a0900000000000067610000ac120000b10a00006d19000000000000000000000000000061a1000000000000a88aa76a6b310000639100005fb90000657900000000000058216b3900000000a88a61a9a942000000000000000000006f015fc100005dd9b10a00006769000000000000a6c200000000000000000000000000000000000061b100005fc96d215649a76a6951000063a100005bf90000a3ab00000000000054616959000000006f090000a88a677100000000000000006b416f11a9420000ac12000067790000ac12000000000000ac1200005a216d29adaa0000a88a000061c100005df100006d3100006591000063a900005839000000000000a88a5a2952816599000000006b4900006f1900005fd90000ae3a000069616f2100000000ac12000000000000ac12000000000000ac1200005a31000000006d3950a9000061c900005e0100006d410000a3ab000063b9000054790000000000006f2900005661000000000000696900006b5900005c1900000000a0d265a16f3100000000abf2000000000000a88a6d49adaa0000ac1200005a410000000000006791000061d900005e0900006d51000000000000b10a000052990000a88a00006b69000056719e0a5ff163c165a900006979000058590000a94200004ce16f39a942000000000000000000006f41000000006799a88a00005a4900000000000067a10000000000005e1900006d590000000000000000000050c16d614b0900006989000056819e0a5c31000063d19e0265b90000549900000000000049216f49a88a67a9a88a000000000000000000009e020000600100005a5900000000000067b1000000000000000061e96d690000a88a00000000000050d1000061f163d965c9000056899e0a5871000063e100004cf9000052b900000000000045616b896f510000600900000000000069a10000000000005c4160110000a0d20000000067b9000000000000000000009e0a6d71438900000000000000000000620100005e31000056999e0a54b1000063f10000493900004b2100000000000041a169a9000000005c4900006019000065e100000000000058816f5900000000a592620967c90000a48a0000000000006f61a70a5a715e39a44a000050e90000621100005e4100006d79000052d1000063f90000457900004b31000060296d813fc965e969b10000588900005c5900004d199e020000000054c16f69000000006f7100009e0a67d1a4720000000000006ba100005a8100000000000050f90000621900005e5100006d89000043a16d916409000041b900004b4100005c69000056b1000065f1000054c900005899000049590000a2c25a8952e16f79000000006bb100006f81000060410000a2e2000069c100005a910000a0d2000067d90000622900005e5900006d99000043b10000a1d26da13df900004b4900000000000056c194aa4d31000052e9000054d90000459900006f8900003fe16f910000000069d100006bc100005c81000000009592660100005a9900000000000067e900009e0a6da95e6900006db100000000000000000000511100004b5900000000000056d194aa497100006419000052f9000041d900006bc900003ff16f99605164216611000069e1000058c100009e0200004d4100005aa900000000000067f900006fa10000000068016db9000043c900000000000051210000623900005309000056d994aa45b10000642900003c216dc13e19000069e9000040016bd95c9100004f3192c2662100005501000000000000498160599cda680900000000681100006be1000092c200006061000043d900000000000000000000624900005e79625156e994aa41f10000643900003c3100004b71644166290000400969f958d100004f4100004d590000532100000000000045c16fa96fb1000060710000681900006a010000000000005ca19daa5ab995920000000051390000625900005e8900006dc96dd13e310000645100003c4100004b8100004d69000040196639551100004f510000499900003a5900000000000042016fb9000000005cb1000060810000664100000000000058e100005ac90000996a626951490000627100005e9900006fc1000043f15ea1645900003c4900004b91000049a9000056f90000533100004f59000045d900003879000060896de13e416fc96a11000058f100005cc100004d8192c200000000552100005ad900006fd1000068296831627900005eb100006de9000044010000959200003c5900004b9900000000000057098b4a3a716df14f6900004219000034c100005cc9000040316fd966510000553100005901000049c10000969a5ae9534100005af100006c1100006fe1000060a100005eb900006df900004411000095920000515900004ba9000047d9000057198b4a3891000064696e013e59000034c900005909000040416fe94d9100005351000055410000460100006ff100003a8100005af900006a3100006c2100005ce10000000095926e09000044190000000000005169000062896e1147e9000057318b4a32f10000647900003c71000034d900005549000040516c2949d100004f79000053610000424100006c31000038a160a960b16481667100006a4100005921000092c200004da100004429000000000000517900006ff900005ec9686157398b4a2f310000648900003c8100004bb900005369000040596a49461100004f8900003a996e193e8100006a510000330170015cf100004db192c268690000556100000000000049e195ca5b09687190e20000519100006c3900005ed900006e2100002d590000649900003c9100004bc9000047f962b140696689425100004f99000038b9000034f164a1669100002f4170095931000049f100004dc100005381000000000000462100007011000060d10000519900006a5900005ee900006e2900004439959264a900003c9900004bd900004809000057496e313e9100004fb1000033190000350100004dc992c22b81701955710000463100004a0100003ac100008fa20000426100006c5100005d11000068810000669900005ef900006e390000444900008f9262d13ca900004bf100004819000070218b4a2d715f014fb900002f590000351100004a0900004079702953910000427100004641000038e1000060f16e413ea100006a71000059510000688900004de192c25f0900006e490000445900007031000051a968914bf90000483100006c618b4a2d81000064c100002b9900003519000046490000408970393ad16e513eb1000042810000334100005d31000029b1000066b1000055910000689900004a2100008b5a5b516e590000447100006c7100007041000062e10000483900006a818b4a2d91000064c900003cb90000352900004289000040996c7938f100004fc96e613ec100002f8100005971000029c161014df192c253b1000068a9000046610000704900003ae10000447900006a9100006c81000062e900005f21959266c18b4a2d99000064d900003cc900004c096e693ec9000040b16a99335100004fd9000027d900002bc1000055b1000029d170514a3100003af1000068b9000042a100006c89000039018f6a611164e166d100006aa1000062f900005f2900006e7100002da9000064e900003cd9000070590000484968c140b966d92f9100004fe90000260100003539000053d1000029d9706146710000391100003b016e793ee100006aa9000033618dea5d5100004e1192c266e10000630900005f3900006e810000448968c964f900003cf100006c99000048590000612100002bd100004ff9000026110000354900003b09631129e9706942b1000037390000392100002801650166e900002fa18c6a5b7900004a51000068d10000631900005f4900006e89000070710000613100003cf900006ab90000486900005d618b4a2db993125009000026190000355900003929000040c90000

end Fractional

namespace Fractional

open Finset

def site (i : ℕ) : ℕ := (siteData >>> (16*i)) % 65536
def w (i : Fin 60) : ℕ := site i.val
def weight (k : ℕ) : ℕ := (weightData >>> (8*k)) % 256
def dual (k : ℕ) : ℕ := (dualData >>> (8*(k%9))) % 256
def level (d : ℕ) : ℕ := if d < 3600 then (certData >>> (16*d)) % 8 else 0
def payload (d : ℕ) : ℕ := (certData >>> (16*d+3)) % 8192

def allB (p : ℕ → Bool) : ℕ → Bool :=
  Nat.rec (motive := fun _ => Bool) true (fun k ok => p k && ok)

def addN (p : ℕ → ℕ) : ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0 (fun k s => s + p k)

lemma checked {p : ℕ → Bool} {N i : ℕ} (h : allB p N = true) (hi : i < N) : p i = true := by
  induction N with
  | zero => omega
  | succ N ih =>
    change (p N && allB p N) = true at h
    rw [Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with h'|h'
    · exact h'.symm ▸ h.1
    exact ih h.2 h'

lemma addN_eq (p : ℕ → ℕ) (N : ℕ) : addN p N = ∑ i ∈ range N, p i := by
  induction N with
  | zero => simp [addN]
  | succ N ih =>
    rw [sum_range_succ, ← ih]
    rfl

lemma sum60 (p : ℕ → ℕ) : addN p 60 = ∑ i : Fin 60, p i.val := by
  rw [addN_eq, Fin.sum_univ_eq_sum_range]

def checkSites (i : ℕ) : Bool :=
  Nat.blt (site i) 1800 && (i == 0 || Nat.blt (site (i-1)) (site i))

lemma siteTest : allB checkSites 60 = true := by decide +kernel

lemma site_lt (i : Fin 60) : w i < 1800 := by
  have h := checked siteTest i.isLt
  simp only [checkSites,Bool.and_eq_true,Nat.blt_eq] at h
  exact h.1

lemma increasing : StrictMono w := by
  apply Fin.strictMono_iff_lt_succ.mpr
  intro i
  have h := checked siteTest i.succ.isLt
  simp only [checkSites,Bool.and_eq_true,Bool.or_eq_true,Nat.blt_eq,beq_iff_eq,
    Fin.val_succ, Nat.succ_ne_zero, false_or,Nat.add_sub_cancel] at h
  exact h.2

def row (z : ℕ) := addN (fun i => weight ((z+1800-site i)%1800)) 60 == 240

def mass (z : ℤ) : ℕ := weight ((z / 2) % 1800).toNat

lemma mass_zero : mass 0 = 240 := by decide +kernel

theorem mass_cover (hr : allB row 1800 = true) : Fraction w mass := by
  intro z
  let r := ((z/2)%1800).toNat
  have h := checked hr (by unfold r; omega : r < 1800)
  rw [row,beq_iff_eq,sum60] at h
  refine Eq.trans (sum_congr rfl fun i _ => ?_) h
  have hw := site_lt i
  change weight (((z-2*(w i:ℤ))/2)%1800).toNat = weight ((r+1800-w i)%1800)
  apply congrArg weight
  unfold r
  omega

def gap (x y : ℕ) : ℕ := (x-y)+(y-x)

def earlier (r d : ℕ) : Bool := Nat.blt 0 (level d) && Nat.blt (level d) r

def clash (d r x i : ℕ) : Bool :=
  earlier r (gap x (4096+site i)) || earlier r (gap x (4096+site i+d))

def baseTest (d q : ℕ) : Bool :=
  Nat.blt (q/60) 60 && Nat.blt 0 d && (site (q/60) - site (q%60) == d)

def testD (d : ℕ) : Bool :=
  if level d = 0 then true else if level d = 1 then baseTest d (payload d)
  else allB (clash d (level d) (payload d)) 60

def forward (i : ℕ) : Bool := (site i == 1) || Nat.blt 0 (level (gap 1801 (site i)))
def backward (i : ℕ) : Bool := (site i == 1753) || Nat.blt 0 (level (site i + 47))

lemma forward_ok : allB forward 60 = true := by decide +kernel
lemma backward_ok : allB backward 60 = true := by decide +kernel

def dualTest (r : ℕ) := addN (fun i => dual (r+site i)) 60 % 27 == 0

lemma dual_ok : allB dualTest 9 = true := by decide +kernel

end Fractional

namespace Fractional
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
set_option Elab.async false
lemma cert_ok : allB testD 3600 = true := by decide +kernel
lemma row_ok : allB row 1800 = true := by decide +kernel
lemma dual_total : addN dual 1800 = 34200 := by decide +kernel
end Fractional

namespace Fractional
open Finset

variable {f : ℤ → ℕ}

lemma row_one (h : Exact w f) (z : ℤ) : ∃ i : Fin 60, 0 < f (z - w i) := by
  by_contra! hn
  have hz : ∑ i : Fin 60, f (z - w i) = 0 :=
    sum_eq_zero fun i _ => Nat.eq_zero_of_le_zero (hn i)
  rw [h] at hz
  contradiction

lemma term_le_one (h : Exact w f) (z : ℤ) : f z ≤ 1 := by
  let i : Fin 60 := 0
  have h1 := single_le_sum (f := fun j : Fin 60 => f (z + w i - w j))
    (fun _ _ => Nat.zero_le _) (mem_univ i)
  rw [h, add_sub_cancel_right] at h1
  exact h1

lemma no_two (h : Exact w f) (z : ℤ) (i j : Fin 60) (hne : i ≠ j)
    (hi : 0 < f (z - w i)) (hj : 0 < f (z - w j)) : False := by
  have h1 := sum_le_sum_of_subset (f := fun k : Fin 60 => f (z - w k))
    (subset_univ ({i, j} : Finset (Fin 60)))
  rw [h, sum_pair hne] at h1
  omega

def Forbidden (f : ℤ → ℕ) (d : ℕ) :=
  ∀ z : ℤ, 0 < f z → 0 < f (z + d) → False

lemma forbidden_abs {d : ℕ} (hd : Forbidden f d) {u v : ℤ}
    (hu : 0 < f u) (hv : 0 < f v) (hdist : (u-v).natAbs = d) : False := by
  rcases Int.natAbs_eq_iff.mp hdist with h|h
  · apply hd v hv
    rwa [show v + (d : ℤ) = u by omega]
  apply hd u hu
  rwa [show u + (d : ℤ) = v by omega]

lemma forbidden_base (h : Exact w f) {d q : ℕ} (ht : baseTest d q = true) :
    Forbidden f d := by
  simp only [baseTest, Bool.and_eq_true, Nat.blt_eq, beq_iff_eq] at ht
  let i : Fin 60 := ⟨q/60, ht.1.1⟩
  let j : Fin 60 := ⟨q%60, Nat.mod_lt _ (by decide)⟩
  have he : w i - w j = d := ht.2
  have hp := ht.1.2
  have hne : i ≠ j := by
    intro hij
    rw [hij, Nat.sub_self] at he
    omega
  intro z hz hd
  apply no_two h (z + w i) i j hne
  · rwa [add_sub_cancel_right]
  rwa [show z + (w i : ℤ) - w j = z + d by omega]

lemma forbidden_step (h : Exact w f) {d x : ℕ} (ht : allB (clash d (level d) x) 60 = true)
    (ih : ∀ t, 0 < level t → level t < level d → Forbidden f t) : Forbidden f d := by
  intro z hz hd
  obtain ⟨i,hi⟩ := row_one h (z + x - 4096)
  have hc := checked ht i.isLt
  simp only [clash, Bool.or_eq_true, earlier, Bool.and_eq_true, Nat.blt_eq] at hc
  rcases hc with hc|hc
  · apply forbidden_abs (ih _ hc.1 hc.2) hi hz
    change _ = gap x (4096 + w i)
    unfold gap
    omega
  apply forbidden_abs (ih _ hc.1 hc.2) hi hd
  change _ = gap x (4096 + w i + d)
  unfold gap
  omega

lemma forbidden (h : Exact w f) (ht : allB testD 3600 = true)
    (d : ℕ) (hd : 0 < level d) : Forbidden f d := by
  suffices ∀ r d : ℕ, 0 < level d → level d < r → Forbidden f d from
    this _ d hd (Nat.lt_succ_self _)
  intro r
  induction r with
  | zero => intro k hk hk'; omega
  | succ r ih =>
    intro k hk hk'
    have hb : k < 3600 := by
      by_contra hkb
      simp [level,hkb] at hk
    have hrow := checked ht hb
    rw [testD, if_neg hk.ne'] at hrow
    split at hrow
    · exact forbidden_base h hrow
    apply forbidden_step h hrow
    exact fun t ht₁ ht₂ => ih t ht₁ (Nat.lt_of_lt_of_le ht₂ (Nat.le_of_lt_succ hk'))

theorem periodic (h : Exact w f) (ht : allB testD 3600 = true)
    (z : ℤ) : f (z + 1800) = f z := by
  have hfw : 0 < f z → 0 < f (z + 1800) := by
    intro hz
    obtain ⟨i,hi⟩ := row_one h (z + 1801)
    have hc := checked forward_ok i.isLt
    simp only [forward, Bool.or_eq_true, beq_iff_eq, Nat.blt_eq] at hc
    rcases hc with hc|hc
    · change w i = 1 at hc
      rwa [show z + 1801 - (w i : ℤ) = z + 1800 by omega] at hi
    exfalso
    apply forbidden_abs (forbidden h ht _ hc) hi hz
    change _ = gap 1801 (w i)
    unfold gap
    omega
  have hbw : 0 < f (z + 1800) → 0 < f z := by
    intro hz
    obtain ⟨i,hi⟩ := row_one h (z + 1753)
    have hc := checked backward_ok i.isLt
    simp only [backward, Bool.or_eq_true, beq_iff_eq, Nat.blt_eq] at hc
    rcases hc with hc|hc
    · change w i = 1753 at hc
      rwa [show z + 1753 - (w i : ℤ) = z by omega] at hi
    exfalso
    apply forbidden_abs (forbidden h ht _ hc) hi hz
    change _ = w i + 47
    omega
  have h1 := term_le_one h z
  have h2 := term_le_one h (z+1800)
  omega

end Fractional

namespace Fractional
open Finset

lemma sum_cycle (g : ℕ → ℕ) (hg : ∀ z, g (z+1800) = g z) (a : ℕ) :
    ∑ z ∈ range 1800, g (z+a) = ∑ z ∈ range 1800, g z := by
  induction a with
  | zero => simp
  | succ a ih =>
    have h1 := sum_range_succ (fun z => g (z+a)) 1800
    have h2 := sum_range_succ' (fun z => g (z+a)) 1800
    rw [h1, Nat.add_comm 1800 a, hg, Nat.zero_add, ih] at h2
    refine Eq.trans (sum_congr rfl ?_) (Nat.add_right_cancel h2.symm)
    intro z _
    rw [show z + a.succ = z + 1 + a by omega]

lemma dual_period (n : ℕ) : dual (n+1800) = dual n := by
  unfold dual
  rw [show (n+1800)%9 = n%9 by omega]

lemma dual_mult (z : ℕ) : 27 ∣ ∑ i : Fin 60, dual (z+w i) := by
  have h := checked dual_ok (Nat.mod_lt z (by decide : 0 < 9))
  rw [dualTest, beq_iff_eq, sum60] at h
  apply Nat.dvd_of_mod_eq_zero
  simpa only [dual, Nat.mod_add_mod, w] using h

lemma dual_eq {f : ℤ → ℕ} (h : Exact w f) (ht : allB testD 3600 = true) :
    ∑ z ∈ range 1800, dual z =
      ∑ z ∈ range 1800, f (z:ℤ) * ∑ i : Fin 60, dual (z+w i) := by
  calc
    _ = ∑ z ∈ range 1800, ∑ i : Fin 60, f ((z:ℤ) - w i) * dual z := by
      apply sum_congr rfl
      intro z _
      rw [← sum_mul, h, one_mul]
    _ = ∑ z ∈ range 1800, ∑ i : Fin 60, f (z:ℤ) * dual (z+w i) := by
      rw [sum_comm, sum_comm (s := range 1800)]
      apply sum_congr rfl
      intro i _
      let g := fun z : ℕ => f ((z:ℤ) - w i) * dual z
      have hg : ∀ z, g (z+1800) = g z := by
        intro z
        unfold g
        rw [dual_period, show ((z + 1800:ℕ):ℤ) - w i = (z:ℤ) - w i + 1800 by omega,
          periodic h ht]
      refine (sum_cycle g hg (w i)).symm.trans ?_
      apply sum_congr rfl
      intro z _
      unfold g
      rw [Nat.cast_add, add_sub_cancel_right]
    _ = _ := by simp only [mul_sum]

lemma no_exact (ht : allB testD 3600 = true) (hdual : addN dual 1800 = 34200)
    {f : ℤ → ℕ} (h : Exact w f) : False := by
  rw [addN_eq, dual_eq h ht] at hdual
  have hd : 27 ∣ (34200 : ℕ) := by
    rw [← hdual]
    exact dvd_sum fun z _ => dvd_mul_of_dvd_right (dual_mult z) _
  exact (by decide : ¬ 27 ∣ (34200 : ℕ)) hd

end Fractional


namespace OpenProblemsAttempt
open WeakTiling MeasureTheory Set Fractional

theorem solution : ¬ (
    ∀ (n : ℕ) (_ : 3 ≤ n) (Ω : Set ℝ)
      (_ : IsUnionOfNIntervals n Ω) (ν : Measure ℝ) (_ : IsWeakTilingMeasure Ω ν),
      ∃ T : Set ℝ, IsProperTiling Ω T) := by
  intro hall
  obtain ⟨ν,hν⟩ := fractional_cover increasing (mass_cover row_ok) mass_zero
  obtain ⟨T,hT⟩ := hall 60 (by decide) (shape w) (is_union increasing) ν hν
  obtain ⟨f,hf⟩ := proper_extract increasing hT
  exact no_exact cert_ok dual_total hf

end OpenProblemsAttempt

