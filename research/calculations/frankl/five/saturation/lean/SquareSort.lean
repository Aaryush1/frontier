import SquareRole

/-! # Ordering the remaining maximal points with short ones first -/

namespace FranklSquare
open Finset UnionClosed FranklGraph FranklTransversal FranklFour FranklFive FranklFive.M
noncomputable section
open scoped Classical
variable {n : Type*} [DecidableEq n] {A G Y : Finset (Finset n)}
  {P x y z t s U D : Finset n} {h : n → n} {p q : n}
  {f : n → ℕ} {v : Tile} {l u i : ℕ} {w : n → Finset n → Finset n → ℚ}
  {α : Finset n → n → ℚ}

variable {S O : Finset n}

lemma sort_first (O S : Finset n) : ∃ o : n → ℕ,
    Inject O o ∧ (∀ p ∈ O, o p < O.card) ∧
      ∀ p ∈ O, p ∈ S ↔ o p < (O ∩ S).card := by
  obtain ⟨a,ia,la⟩ := labelfun (O ∩ S)
  obtain ⟨b,ib,lb⟩ := labelfun (O \ S)
  let o := fun p => if p ∈ S then a p else (O ∩ S).card + b p
  have dim := card_sdiff_add_card_inter O S
  have h (p : n) (hp : p ∈ O) : o p < O.card ∧ (p ∈ S ↔ o p < (O ∩ S).card) := by
    by_cases ps : p ∈ S
    · have l := la _ (mem_inter.mpr ⟨hp,ps⟩)
      simp [o,ps,l]
      omega
    have l := lb _ (mem_sdiff.mpr ⟨hp,ps⟩)
    simp [o,ps]
    omega
  refine ⟨o,?_,fun _ hp => (h _ hp).1,fun _ hp => (h _ hp).2⟩
  intro p hp q hq e
  have eq : p ∈ S ↔ q ∈ S := by rw [(h p hp).2,(h q hq).2,e]
  by_cases ps : p ∈ S
  · exact ia (mem_inter.mpr ⟨hp,ps⟩) (mem_inter.mpr ⟨hq,eq.mp ps⟩)
      (by simpa only [o,if_pos ps,if_pos (eq.mp ps)] using e)
  have qs := mt eq.mpr ps
  exact ib (mem_sdiff.mpr ⟨hp,ps⟩) (mem_sdiff.mpr ⟨hq,qs⟩)
    (by simpa only [o,if_neg ps,if_neg qs,add_right_inj] using e)

def Ordered (s : Shape) (x S : Finset n) (f : n → ℕ) : Prop :=
  ∀ p ∈ x, ∀ q ∈ x, s.k + s.j ≤ f p → f p < f q → q ∈ S → p ∈ S

lemma sorted_exists (S : Finset n) (v : Valid x Y U D h) :
    ∃ f, Label (shape x U h) x U h f ∧ Ordered (shape x U h) x S f := by
  let G := U.image h
  let O := x \ (U ∪ G)
  have gx : G ⊆ x \ U := by
    intro q hq
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hq
    exact v.dom _ hp
  have gn (q) (hq : q ∈ G) := (mem_sdiff.mp (gx hq)).2
  have sub : U ∪ G ⊆ x := union_subset v.sub (gx.trans sdiff_subset)
  have dis : Disjoint U G := disjoint_left.mpr fun q hq gq => gn _ gq hq
  have dim : O.card + (U.card + G.card) = x.card := by
    rw [←card_union_of_disjoint dis]
    exact card_sdiff_add_card_eq_card sub
  obtain ⟨g,ig,lg⟩ := labelfun G
  obtain ⟨o,io,lo,so⟩ := sort_first O S
  obtain ⟨u,iu,lu,eu⟩ := label_low v ig lg
  let f := fun p => if p ∈ U then u p else
    if p ∈ G then U.card + g p else U.card + G.card + o p
  have spread (p) (px : p ∈ x) :
      f p < x.card ∧ (p ∈ U ↔ f p < U.card) ∧
        (p ∈ G ↔ U.card ≤ f p ∧ f p < U.card + G.card) := by
    by_cases pu : p ∈ U
    · have np : p ∉ G := fun pg => gn _ pg pu
      have hpu := lu _ pu
      simp [f,pu,np]; omega
    by_cases pg : p ∈ G
    · have hpg := lg _ pg
      simp [f,pu,pg]; omega
    have po : p ∈ O := mem_sdiff.mpr ⟨px,fun e => (mem_union.mp e).elim pu pg⟩
    have hpo := lo _ po
    simp [f,pu,pg]; omega
  refine ⟨f,?_,?_⟩
  case refine_2 =>
    have ordinary (p : n) (px : p ∈ x) (hi : U.card + G.card ≤ f p) :
        p ∈ O ∧ f p = U.card + G.card + o p := by
      have np : p ∉ U := fun e => by have := (spread p px).2.1.mp e; omega
      have ng : p ∉ G := fun e => hi.not_gt ((spread p px).2.2.mp e).2
      exact ⟨mem_sdiff.mpr ⟨px,fun e => (mem_union.mp e).elim np ng⟩,
        by simp only [f,if_neg np,if_neg ng]⟩
    intro p px q qx hi pq qs
    have hip : U.card + G.card ≤ f p := hi
    obtain ⟨po,ep⟩ := ordinary _ px hip
    obtain ⟨qo,eq⟩ := ordinary _ qx (hip.trans pq.le)
    have hq := (so _ qo).mp qs
    exact (so _ po).mpr (by omega)
  refine ⟨rfl,rfl,rfl,?_,fun _ hx => (spread _ hx).1,fun _ hx => (spread _ hx).2.1,
    fun _ hx => (spread _ hx).2.2,?_⟩
  · intro p px q qx e
    have su : p ∈ U ↔ q ∈ U := by rw [(spread _ px).2.1,(spread _ qx).2.1,e]
    have sg : p ∈ G ↔ q ∈ G := by rw [(spread _ px).2.2,(spread _ qx).2.2,e]
    by_cases pu : p ∈ U
    · exact iu pu (su.mp pu) (by simpa only [f,if_pos pu,if_pos (su.mp pu)] using e)
    have qu := mt su.mpr pu
    by_cases pg : p ∈ G
    · exact ig pg (sg.mp pg) (by simpa only [f,if_neg pu,if_neg qu,if_pos pg,if_pos (sg.mp pg),add_right_inj] using e)
    have qg := mt sg.mpr pg
    have po : p ∈ O := mem_sdiff.mpr ⟨px,fun e => (mem_union.mp e).elim pu pg⟩
    have qo : q ∈ O := mem_sdiff.mpr ⟨qx,fun e => (mem_union.mp e).elim qu qg⟩
    exact io po qo (by simpa only [f,if_neg pu,if_neg qu,if_neg pg,if_neg qg,add_right_inj] using e)
  intro p pu
  have pg : h p ∈ G := mem_image_of_mem _ pu
  simp only [f,if_pos pu,if_neg (gn _ pg),if_pos pg,Shape.guard,shape,eu _ pu]



end
end FranklSquare
#print axioms FranklSquare.sorted_exists

