import FlatPrefix

/-!
# Complete modular criterion for an arbitrary sequence of finite samples
-/
open Finset Real CollatzConjecture
namespace CollatzVisits.Transfer
open CollatzVisits.Twins
noncomputable section


open Filter Topology
open scoped Classical
variable {M X x y z j k d n R : ℕ}

variable {p q b u : ℕ → ℕ}

def prefixes (u : ℕ → ℕ) (M : ℕ) := sampleLaw M (u M)

/-- On the subsequence of moduli divisible by three, the ternary side information
must eventually be empty and the starts above M must have vanishing proportion. -/
def Compatible (p q u : ℕ → ℕ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ M ≥ N, 3 ∣ q M → p M = 0 ∧ outdoors M (u M) ≤ δ

lemma necessary_compatible (hu : ∀ M, M ≤ u M) (hq : ∀ M, 2 ≤ q M)
    (e : IndependentAsymptotic (prefixes u) p q b) : Compatible p q u := by
  intro δ hd
  let ε := min (1/8) (δ/24)
  have he : 0 < ε := lt_min (by norm_num) (by positivity)
  have e₁ : ε ≤ 1/8 := min_le_left _ _
  have e₂ : ε ≤ δ/24 := min_le_right _ _
  obtain ⟨N,hN⟩ := e ε he
  obtain ⟨L,lp,hL⟩ := missed_small ε he
  obtain ⟨A,hA⟩ := exists_nat_gt (24/δ)
  refine ⟨N+L+A,fun M hm h ↦ ?_⟩
  have mp : 0 < M := by omega
  have xp := mp.trans_le (hu M)
  have hp : 0 < q M := by have := hq M;omega
  have s := sample_first (hu M)
  have c := hL M (by omega) _ s
  have a : Balanced M (p M) (q M) (b M) (sampleLaw M (u M)) ε := hN M (by omega)
  constructor
  · by_contra! hn
    have t := a.ternary_conflict s mp hp h (Nat.pos_of_ne_zero hn)
    linarith
  have t := a.few_outdoors mp (hu M) hp h
  have l : (A:ℝ) ≤ u M := by exact_mod_cast (show A ≤ M by omega).trans (hu M)
  have w : 12/(u M:ℝ) ≤ δ/2 := by
    rw [div_le_iff₀ (by positivity)]
    rw [div_lt_iff₀ hd] at hA
    linarith [mul_le_mul_of_nonneg_right l hd.le]
  linarith

lemma compatible_enough (hu : ∀ M, M ≤ u M) (hq : ∀ M, 2 ≤ q M) (hb : ∀ M, 0 < b M)
    (t : Thin p q b) (c : Compatible p q u) :
    IndependentAsymptotic (prefixes u) p q b := by
  intro ε he
  obtain ⟨A,hA⟩ := c (ε/8) (by positivity)
  obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp t (ε/8) (by positivity)
  obtain ⟨K,hK,h⟩ := bin_independence ε he
  obtain ⟨L,hL⟩ := thin_bound t K hK
  refine ⟨A+N+L+1,fun M hm ↦ ?_⟩
  have mp : 0 < M := by omega
  have xp := mp.trans_le (hu M)
  have hp : 0 < q M := by have := hq M;omega
  by_cases dv : 3 ∣ q M
  · obtain ⟨h0,h1⟩ := hA M (by omega) dv
    have e := hN M (by omega)
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (by positivity),h0,pow_zero,one_mul] at e
    have r : (↑(b M * q M):ℝ)/u M ≤ ε/8 :=
      (div_le_div_of_nonneg_left (by positivity) (by positivity) (by exact_mod_cast hu M)).trans e.le
    rw [h0]
    intro g hg E
    refine (flat_prefix xp (hu M) hp (hb M) g hg E).trans ?_
    rw [mul_div_assoc]
    linarith
  exact h M _ _ _ hp (Nat.prime_three.coprime_iff_not_dvd.mpr dv).symm
    (hb M) (hL M (by omega)) _ (sample_first (hu M))

theorem sample_independence_iff (hu : ∀ M, M ≤ u M) (hq : ∀ M, 2 ≤ q M)
    (hb : ∀ M, 0 < b M) :
    IndependentAsymptotic (prefixes u) p q b ↔ Thin p q b ∧ Compatible p q u :=
  ⟨fun h ↦ ⟨necessary_scale (fun M ↦ sample_first (hu M)) hq h,necessary_compatible hu hq h⟩,
    fun h ↦ compatible_enough hu hq hb h.1 h.2⟩


end
end CollatzVisits.Transfer

#print axioms CollatzVisits.Transfer.sample_independence_iff
