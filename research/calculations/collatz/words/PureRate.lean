import MinimalCost

/-!
# Rates of nonzero polynomials in independent moving units

No nonempty collection of distinct monomials can lose a positive
fraction of the height scale at any place. Apply the principal bound
to the input 1 and its polynomial multiple.
-/
noncomputable section
namespace Vocabulary
open Finset MvPolynomial
open scoped Classical

variable {σ K : Type} [Fintype σ] [LinearOrder σ]
  [Field K] [Algebra ℚ K] {g : Scale K} {φ : Poly σ →ₐ[ℚ] K}
  {w : Place → Weight σ} {P : Poly σ}

lemma UnitMap.rate_ge (a : UnitMap g φ w) (v : Place) {d : Expn σ} (hd : d ∈ P.support) :
    w v d ≤ g.rate v (φ P) := by
  let u : Unit → K := fun _ => 1
  let F : Unit → Poly σ := fun _ => P
  have hi : ∀ Q : Unit → Poly σ, evaluate φ u Q = 0 → ∀ i, Q i = 0 := by
    intro Q h i
    have h' : φ (Q i) = 0 := by simpa [evaluate,u] using h
    exact a.inj (h'.trans (map_zero _).symm)
  have he : φ P = evaluate φ u F := by simp [evaluate,u,F]
  have hp : φ P ≠ 0 := by
    intro h
    have hx : P = 0 := a.inj (h.trans (map_zero _).symm)
    simp [hx] at hd
  let B (l : Place) (i : Option Unit) := i.elim (g.rate l (φ P)) (fun _ => (0:ℝ))
  obtain ⟨W,hw,ht⟩ := principal_bound (B:=B) a (principal_adjoin hi he)
    (by rintro (_|i); exact a.eval_mem _; exact g.ring.one_mem)
    (by rintro (_|i); exact hp; exact one_ne_zero)
    (by
      intro l
      rintro (_|i)
      · exact le_rfl
      · change g.rate l 1 ≤ 0
        simpa only [map_one] using (g.const l 1).le)
  have hl (l : Place) : g.rate l (φ P) ≤ W l := by
    simpa only [B,Option.elim_none,map_zero,add_zero] using hw l none 0 (by simp)
  have hs : ∑ l, W l ≤ ∑ l, g.rate l (φ P) := by
    simpa [B,Fintype.sum_option] using ht
  have hle : W v ≤ g.rate v (φ P) := by
    by_contra! h
    exact hs.not_gt (sum_lt_sum (fun l _ => hl l) ⟨v,mem_univ _,h⟩)
  have h := hw v (some ()) d (by simpa [F] using hd)
  exact le_trans (by simpa [B] using h) hle

end Vocabulary
