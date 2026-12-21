import RelationBox
import Shape
import Adjoin

/-!
# Height bound for a polynomial combination of independent inputs
-/
noncomputable section
namespace Vocabulary
open Finset MvPolynomial
open scoped Classical

def allowance (H : ℝ) (v : Place) : ℝ := if v = 0 then H else 0

@[simp] lemma sum_allowance (H : ℝ) : ∑ v, allowance H v = H := by
  simp [allowance]

variable {σ ι K : Type} [Fintype σ] [Fintype ι] [LinearOrder σ]
  [Field K] [Algebra ℚ K] {g : Scale K} {φ : Poly σ →ₐ[ℚ] K}
  {w : Place → Weight σ} {u : ι → K} {F : ι → Poly σ} {H S : ℝ} {X : K}

omit [Fintype σ] [LinearOrder σ] in
lemma eval_mem (a : UnitMap g φ w) (hu : ∀ i, u i ∈ g.ring)
    (F : ι → Poly σ) : evaluate φ u F ∈ g.ring :=
  g.ring.sum_mem fun i _ => g.ring.mul_mem (a.eval_mem _) (hu i)

theorem independent_height (a : UnitMap g φ w)
    (hi : ∀ Q : ι → Poly σ, evaluate φ u Q = 0 → ∀ i, Q i = 0)
    (hu : ∀ i, u i ∈ g.ring) (hn : ∀ i, u i ≠ 0)
    (hb : ∀ v i, g.rate v (u i) ≤ allowance H v)
    (hf : ∀ i, Shape w S (F i)) (hx : X = evaluate φ u F) (hz : X ≠ 0) :
    g.rate 0 X - g.rate 1 X ≤ S + (Fintype.card ι + 1 : ℝ)*H := by
  have hX : X ∈ g.ring := hx.symm ▸ eval_mem a hu F
  let B (v : Place) (j : Option ι) := j.elim (g.rate v X) (fun _ => allowance H v)
  obtain ⟨W,hw,ht⟩ := principal_bound (B:=B) a (principal_adjoin hi hx)
    (by rintro (_|i); exact hX; exact hu i)
    (by rintro (_|i); exact hz; exact hn i)
    (by intro v; rintro (_|i); exact le_rfl; exact hb v i)
  have low (v : Place) : g.rate v X ≤ W v := by
    have hh := hw v none 0 (by simp)
    simpa only [B,Option.elim_none,map_zero,add_zero] using hh
  have hs : ∑ v, W v ≤ ∑ v, g.rate v X + (Fintype.card ι:ℝ)*H := by
    simpa only [B,Fintype.sum_option,Option.elim_none,Option.elim_some,
      sum_const,card_univ,nsmul_eq_mul,sum_add_distrib,← mul_sum,sum_allowance] using ht
  have bound : W 1 ≤ g.rate 1 X + (Fintype.card ι:ℝ)*H := by
    simp only [Fin.sum_univ_three] at hs
    linarith only [hs,low 0,low 2]
  have he (i : ι) : AtMost g 0 (S + W 1 + H) (φ (F i) * u i) := by
    have hp : AtMost g 0 (S + W 1) (φ (F i)) := by
      apply a.rate_le
      intro d hd
      have hw' : w 1 d ≤ W 1 := by
        have hm := hw 1 (some i) d (by simpa using hd)
        change (0:ℝ) + w 1 d ≤ W 1 at hm
        rwa [zero_add] at hm
      linarith only [hf i d hd,hw']
    refine ⟨g.ring.mul_mem hp.1 (hu i),?_⟩
    rcases hp.2 with h|h
    · exact .inl (by rw [h,zero_mul])
    by_cases hφ : φ (F i) = 0
    · exact .inl (by rw [hφ,zero_mul])
    right
    rw [g.mul _ _ hp.1 _ (hu i) hφ (hn i)]
    exact add_le_add h (hb 0 i)
  have h : AtMost g 0 (S + W 1 + H) X := by
    rw [hx]
    exact AtMost.sum fun i _ => he i
  linarith only [bound,h.2.resolve_left hz]

end Vocabulary
