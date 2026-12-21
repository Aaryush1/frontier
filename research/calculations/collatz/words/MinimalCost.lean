import RelationBox
import Primitive
import IndependentHeight

/-!
# A relation involving a minimal set of coefficients

Apply the basis bound on just that sublist. Entries for all other
indices can be set to zero without affecting the support bound.
-/
noncomputable section
namespace Vocabulary
open Finset MvPolynomial
open scoped Classical

variable {ι K : Type} [Fintype ι] [Field K]

lemma skip_sum (i : ι) (f : ι → K) (h : f i = 0) :
    (∑ j : {j // j ≠ i}, f j.val) = ∑ j, f j := by
  let : Fintype {j // j=i} := Subtype.fintype _
  have ht : ∑ j : {j // j = i}, f j.val = 0 :=
    sum_eq_zero fun j _ => by rw [j.property,h]
  have he := Fintype.sum_subtype_add_sum_subtype (fun j => j = i) f
  exact (zero_add _).symm.trans ((congrArg (·+_) ht.symm).trans he)

variable {σ : Type} [Fintype σ] [LinearOrder σ]
  [Algebra ℚ K] {g : Scale K} {φ : Poly σ →ₐ[ℚ] K}
  {w : Place → Weight σ} {u : ι → K} {H : ℝ}

theorem minimal_cost {ι : Type} [Fintype ι] {u : ι → K} (a : UnitMap g φ w) (hH : 0 ≤ H)
    (hu : ∀ i, u i ∈ g.ring) (hn : ∀ i, u i ≠ 0)
    (hb : ∀ v i, g.rate v (u i) ≤ allowance H v)
    (he : ∃ Q : ι → Poly σ, (∃ i, Q i ≠ 0) ∧ evaluate φ u Q = 0) :
    ∃ (P : ι → Poly σ) (W : Place → ℝ), (∃ i, P i ≠ 0) ∧ evaluate φ u P = 0 ∧
      (∀ v i d, d ∈ (P i).support → w v d ≤ W v) ∧ ∑ v, W v ≤ (Fintype.card ι:ℝ)*H := by
  by_cases hm : ∀ Q : ι → Poly σ, (∃ i, Q i ≠ 0) → evaluate φ u Q = 0 → ∀ i, Q i ≠ 0
  · obtain ⟨P,hp⟩ := principal_of_minimal a.inj hm he
    obtain ⟨W,hw,ht⟩ := principal_bound (B:=fun v _ => allowance H v) a hp hu hn hb
    refine ⟨P,W,hp.1,hp.2.1,fun v i d hd => ?_,?_⟩
    · exact le_trans (le_add_of_nonneg_left (by unfold allowance; split; exact hH; exact le_rfl))
        (hw v i d hd)
    · simpa only [sum_const,card_univ,nsmul_eq_mul,← mul_sum,sum_allowance] using ht
  push Not at hm
  obtain ⟨Q,⟨j,hj⟩,hQ,i,hi⟩ := hm
  have hji : j ≠ i := by rintro rfl; contradiction
  let J := {j : ι // j ≠ i}
  have hlt : Fintype.card J < Fintype.card ι :=
    Fintype.card_subtype_lt (x:=i) fun h => h rfl
  let u' : J → K := fun j => u j.val
  have he' : evaluate φ u' (fun j => Q j.val) = 0 := by
    exact (skip_sum i (fun j => φ (Q j)*u j) (by simp [hi])).trans hQ
  obtain ⟨P,W,⟨k,hk⟩,hp,hpw,hwt⟩ := minimal_cost a hH (u:=u')
    (fun j => hu j.val) (fun j => hn j.val) (fun v j => hb v j.val)
    ⟨_,⟨⟨j,hji⟩,hj⟩,he'⟩
  let P' (l : ι) := if h : l ≠ i then P ⟨l,h⟩ else 0
  have hP' (l : J) : P' l.val = P l := by simp [P',l.property]
  refine ⟨P',W,⟨k.val,by rw [hP']; exact hk⟩,?_,?_,?_⟩
  · rw [evaluate,← skip_sum i _ (by simp [P'])]
    simp only [hP']; exact hp
  · intro v l d hd
    by_cases hl : l ≠ i
    · exact hpw v ⟨l,hl⟩ d (by simpa only [P',dif_pos hl] using hd)
    · simp only [P',dif_neg hl] at hd; simp at hd
  · exact hwt.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hlt.le) hH)
termination_by Fintype.card ι

end Vocabulary
