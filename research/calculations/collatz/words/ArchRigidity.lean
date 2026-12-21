import PureRate
import Separate

/-!
# Independence of separated clocks with a common real approximation

A shortest relation on the integer states has a controlled weight range.
Dividing it by the clocks separates those terms at the prime two. In
the ordinary absolute value, their sum must keep its leading size. But
the states after rescaling are exponentially close to the same value.
-/
noncomputable section
namespace Vocabulary
open Finset MvPolynomial
open scoped Classical

variable {ι σ K : Type} [Fintype ι] [Fintype σ] [LinearOrder σ]
  [Field K] [Algebra ℚ K] {g : Scale K} {φ : Poly σ →ₐ[ℚ] K}
  {w : Place → Weight σ} {Q : ι → Poly σ} {Z : K} {x z : ι → K}
  {c : ι → ℚ} {E : Expn σ} {d : ι → Expn σ} {H : ℝ}

lemma close_exclusion (a : UnitMap g φ w)
    (hZ : Z ∈ g.ring) (hnZ : Z ≠ 0)
    (hclose : ∀ i, AtMost g 0 (g.rate 0 Z - 1/2) (Z - z i))
    (hq : ∃ i, Q i ≠ 0)
    (hs : ∀ i, (Q i).support ⊆ (∑ i, Q i).support)
    (he : evaluate φ z Q = 0) : False := by
  let S := ∑ i, Q i
  have hS : φ S ≠ 0 := by
    intro h
    obtain ⟨i,hi⟩ := hq
    have hz : S = 0 := a.inj (h.trans (map_zero _).symm)
    obtain ⟨e,hm⟩ := (show (Q i).support.Nonempty by simpa using hi)
    have ht : e ∈ S.support := hs i hm
    simp [hz] at ht
  have hl : φ S * Z = ∑ i, φ (Q i) * (Z - z i) := by
    simp only [S,map_sum,sum_mul,mul_sub,sum_sub_distrib]
    rw [evaluate] at he
    rw [he,sub_zero]
  have ht : AtMost g 0 (g.rate 0 (φ S) + (g.rate 0 Z - 1/2)) (φ S * Z) := by
    rw [hl]
    apply AtMost.sum
    intro i _
    have hp : AtMost g 0 (g.rate 0 (φ S)) (φ (Q i)) :=
      a.rate_le 0 fun _ hd => a.rate_ge _ (hs i hd)
    have hd := hclose i
    refine ⟨g.ring.mul_mem hp.1 hd.1,?_⟩
    apply or_iff_not_imp_left.mpr
    intro hn
    have hx := left_ne_zero_of_mul hn
    have hy := right_ne_zero_of_mul hn
    rw [g.mul _ _ hp.1 _ hd.1 hx hy]
    exact add_le_add (hp.2.resolve_left hx) (hd.2.resolve_left hy)
  have hr := ht.2.resolve_left (mul_ne_zero hS hnZ)
  rw [g.mul _ _ (a.eval_mem _) _ hZ hS hnZ] at hr
  linarith only [hr]

theorem clock_independence (a : UnitMap g φ w) (hH : 0 ≤ H)
    (hu : ∀ i, x i ∈ g.ring) (hn : ∀ i, x i ≠ 0)
    (hb : ∀ v i, g.rate v (x i) ≤ allowance H v)
    (hc : ∀ i, c i ≠ 0)
    (h : ∀ i, mv φ (d i) * z i = algebraMap ℚ K (c i) * mv φ E * x i)
    (hZ : Z ∈ g.ring) (hnZ : Z ≠ 0)
    (hclose : ∀ i, AtMost g 0 (g.rate 0 Z - 1/2) (Z - z i))
    (hgap : ∀ i j, i ≠ j → Fintype.card ι * H < |w 1 (d i) - w 1 (d j)|)
    (he : ∃ P : ι → Poly σ, (∃ i, P i ≠ 0) ∧ evaluate φ x P = 0) : False := by
  obtain ⟨P,W,⟨i,hp⟩,he',hw,ht⟩ := minimal_cost a hH hu hn hb he
  have hq : translate P d c i ≠ 0 :=
    mul_ne_zero hp (by simp [hc i])
  exact close_exclusion a hZ hnZ hclose ⟨i,hq⟩
    (fun _ _ hd => survive_sum a hw (fun i j hij => ht.trans_lt (hgap i j hij)) hd)
    (translate_eval φ P x z E hc h he')

end Vocabulary
