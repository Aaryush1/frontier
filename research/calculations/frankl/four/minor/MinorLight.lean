import QuarticDef

/-!
# Light pivots

A light pivot has two supports disjoint off the pivot. Hence the projected
supports have transversal number at least two. Giving 1/3 to each minimal
extension pays the required 2/3 and saturates the light cap.
-/

namespace FranklFour
open Finset UnionClosed FranklGraph FranklLinear FranklTransversal
noncomputable section
open scoped Classical
variable {n : Type*} [DecidableEq n] {A G : Finset (Finset n)}
    {P : Finset n} {h : n → n} {p : n}

lemma Light.high (hp : Light G p) : High G p 2 := by
  obtain ⟨x,hx,y,hy,_,_,hxy,_⟩ := hp
  have hp : p ∈ x ∩ y := by rw [hxy]; exact mem_singleton_self _
  intro S hs hit
  obtain ⟨u,hu⟩ := hit x hx (mem_inter.mp hp).1
  obtain ⟨v,hv⟩ := hit y hy (mem_inter.mp hp).2
  have hne : u ≠ v := by
    intro e
    have h : u ∈ x ∩ y := mem_inter.mpr ⟨(mem_inter.mp hu).1,e ▸ (mem_inter.mp hv).1⟩
    rw [hxy,mem_singleton] at h
    exact hs (h ▸ (mem_inter.mp hu).2)
  exact one_lt_card.mpr ⟨u,(mem_inter.mp hu).2,v,(mem_inter.mp hv).2,hne⟩

theorem Setup.light_price (H : Setup A G P h) (_ha : p ∈ Active A)
    (hp : p ∈ Lights G P) :
    ∃ w : Finset n → Finset n → ℚ,
      (∀ s ∈ A, Unavailable A p s → weight G P p ≤ ∑ t ∈ A.filter (Extends A s p), w s t) ∧
      (∀ t ∈ A, ∀ B ∈ Blocks A t, p ∈ senders A t B →
        (∑ s ∈ Inputs A p t, w s t) ≤ (1/3) * (Inputs A p t).card) := by
  obtain ⟨hm,hl⟩ := mem_filter.mp hp
  refine ⟨fun _ _ => 1/3,?_,?_⟩
  · intro s hs hna
    have hh : (2:ℚ) ≤ (A.filter (Extends A s p)).card := by
      exact_mod_cast many_targets H.gen H.uc (Light.high hl) hs hna
    rw [weight,if_pos hm,if_pos hl,sum_const,nsmul_eq_mul]
    linarith
  intro t _ B _ _
  rw [sum_const,nsmul_eq_mul,mul_comm]

end
end FranklFour
