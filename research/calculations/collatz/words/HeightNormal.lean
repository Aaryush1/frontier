import PowerBridge
import HeightTerms
import IndependentHeight

/-!
# Polynomial normalization for a large sum

Normalize all moving powers by one monomial and group by distinct
nonzero coefficient germs. The number of input germs is at most q.
-/

namespace Vocabulary.LargeHeight

variable {q H L : ℕ}

theorem normalized (h : LargeHeight q H L) (g : Scale BoundaryField)
    (hmem : ∀ x, Moderate h.N x → x ∈ g.ring) {T : ℝ}
    (hb : ∀ v i, integral (h.c i) ≠ 0 → g.rate v (integral (h.c i)) ≤ allowance H v)
    (ht : ∀ i, g.rate 0 (movingPower (h.a i) (h.b i)) -
      g.rate 1 (movingPower (h.a i) (h.b i)) ≤ T) :
    ∃ (s : ℕ) (φ : Poly (Fin s) →ₐ[ℚ] BoundaryField) (w : Place → Weight (Fin s))
      (e : Expn (Fin s)) (δ : Type) (_ : Fintype δ) (u : δ → BoundaryField)
      (F : δ → Poly (Fin s)), UnitMap g φ w ∧ Fintype.card δ ≤ q ∧
      (∀ j, u j ≠ 0) ∧ (∀ j, u j ∈ g.ring) ∧ (∀ v j, g.rate v (u j) ≤ allowance H v) ∧
      (∀ j, Shape w (T + (w 0 e - w 1 e)) (F j)) ∧ mv φ e * h.total = evaluate φ u F := by
  obtain ⟨s,φ,w,e,d,r,U,hr,he⟩ := power_unit_map h.a h.b h.N h.hN
    (fun i n => (h.hab i n).trans (h.ht n)) g
    (fun x y D hd => hmem _ (moderate_power h.N x y D hd))
  obtain ⟨δ,inst,u,F,hδ,hn,hu,hrate,hshape,heval⟩ :=
    group_power_terms U h.a h.b h.c h.hq (e:=e) (d:=d) hr he
      (fun i => hmem _ (h.moderate_moving i)) ht
      (fun i => hmem _ (h.moderate_coeff i)) hb
  exact ⟨s,φ,w,e,δ,inst,u,F,U,hδ,hn,hu,hrate,hshape,heval⟩

end Vocabulary.LargeHeight
