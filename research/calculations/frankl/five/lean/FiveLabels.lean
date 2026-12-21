import FiveBits

/-!
# Relabeling a cell by at most five coordinates

Subordinates come first, then their distinct assigned dominators, then
the remaining maximal points. There are at most two subordinates, so
when their dominators coincide no order is needed among them.
-/

namespace FranklFive.M
open Finset
noncomputable section
open scoped Classical

variable {n : Type*} [DecidableEq n] {x U D : Finset n} {Y : Finset (Finset n)}
  {h : n → n} {f : n → ℕ} {s : Shape} {p : n} {i : ℕ}

def shape (x U : Finset n) (h : n → n) : Shape := ⟨x.card,U.card,(U.image h).card⟩

def Shape.tested (s : Shape) : Prop :=
  s = ⟨3,0,0⟩ ∨ s = ⟨4,0,0⟩ ∨ s = ⟨5,0,0⟩ ∨ s = ⟨4,1,1⟩ ∨
  s = ⟨5,1,1⟩ ∨ s = ⟨5,2,1⟩ ∨ s = ⟨5,2,2⟩

lemma tested_of_valid (v : Valid x Y U D h) : (shape x U h).tested := by
  have h1 := v.small
  have h2 := v.many
  have h3 := card_sdiff_add_card_eq_card v.sub
  have h4 : (U.image h).card ≤ U.card := card_image_le
  have h5 : (U.image h).card = 0 → U.card = 0 := by simp
  simp only [Shape.tested,shape,Shape.mk.injEq]
  omega

lemma Shape.bounds (hs : s.tested) :
    3 ≤ s.d ∧ s.d ≤ 5 ∧ s.k ≤ 2 ∧ s.j ≤ s.k ∧ (s.k = 0 ∨ 1 ≤ s.j) := by
  rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

structure Label (s : Shape) (x U : Finset n) (h : n → n) (f : n → ℕ) : Prop where
  d : x.card = s.d
  k : U.card = s.k
  j : (U.image h).card = s.j
  inj : Inject x f
  lt : ∀ p ∈ x, f p < s.d
  sub : ∀ p ∈ x, p ∈ U ↔ f p < s.k
  high : ∀ p ∈ x, p ∈ U.image h ↔ s.k ≤ f p ∧ f p < s.k + s.j
  dom : ∀ p ∈ U, f (h p) = s.guard (f p)

omit [DecidableEq n] in
lemma labelfun (x : Finset n) : ∃ f : n → ℕ, Inject x f ∧ ∀ p ∈ x, f p < x.card := by
  classical
  let e := equivFinOfCardEq (s:=x) rfl
  let f := fun p => if hp : p ∈ x then (e ⟨p,hp⟩).val else 0
  refine ⟨f,?_,?_⟩
  · intro p hp q hq eq
    have px : p ∈ x := hp
    have qx : q ∈ x := hq
    simp only [f,dif_pos px,dif_pos qx] at eq
    exact congrArg Subtype.val (e.injective (Fin.ext eq))
  intro p hp
  simpa only [f,dif_pos hp] using (e ⟨p,hp⟩).isLt

lemma label_low (v : Valid x Y U D h) {g : n → ℕ}
    (ig : Inject (U.image h) g) (lt : ∀ p ∈ U.image h, g p < (U.image h).card) :
    ∃ u : n → ℕ, Inject U u ∧ (∀ p ∈ U, u p < U.card) ∧
      (∀ p ∈ U, g (h p) = u p % (U.image h).card) := by
  have h1 := Shape.bounds (tested_of_valid v)
  have h2 : U.card ≤ 2 := h1.2.2.1
  have h3 : (U.image h).card ≤ U.card := card_image_le
  by_cases eq : (U.image h).card = U.card
  · have inj := injOn_of_card_image_eq eq
    refine ⟨g ∘ h,?_,?_,?_⟩
    · intro p hp q hq e
      exact inj hp hq (ig (mem_image_of_mem _ hp) (mem_image_of_mem _ hq) e)
    · intro p hp
      exact (lt _ (mem_image_of_mem _ hp)).trans_eq eq
    intro p hp
    exact (Nat.mod_eq_of_lt (lt _ (mem_image_of_mem _ hp))).symm
  obtain ⟨u,iu,lu⟩ := labelfun U
  refine ⟨u,iu,lu,?_⟩
  intro p hp
  have l := lt _ (mem_image_of_mem _ hp)
  have le : (U.image h).card = 1 := by omega
  rw [le,Nat.mod_one]
  omega

lemma label_exists (v : Valid x Y U D h) :
    ∃ f, Label (shape x U h) x U h f := by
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
  obtain ⟨o,io,lo⟩ := labelfun O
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
  refine ⟨f,rfl,rfl,rfl,?_,fun _ hx => (spread _ hx).1,fun _ hx => (spread _ hx).2.1,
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

lemma Label.range_eq (l : Label s x U h f) : x.image f = range s.d := by
  have sub : x.image f ⊆ range s.d := by
    intro i hi
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hi
    exact mem_range.mpr (l.lt _ hp)
  exact eq_of_subset_of_card_le sub (by rw [card_range,card_image_of_injOn l.inj,l.d])

lemma Label.onto (l : Label s x U h f) (hi : i < s.d) : ∃ p ∈ x, f p = i :=
  mem_image.mp (l.range_eq.symm ▸ mem_range.mpr hi)

lemma Label.row_lt (l : Label s x U h f) {y : Finset n} (sy : y ⊆ x) :
    code f y < bit s.d := code_lt fun _ hp => l.lt _ (sy hp)

lemma Label.compat (l : Label s x U h f) (v : Valid x Y U D h) {y : Finset n} (hy : y ∈ Y) :
    s.compat (code f y) = true := by
  rw [Shape.compat,allIdx_iff]
  intro i hi
  have hki := mem_range.mp hi
  have le : s.k ≤ s.d := by rw [←l.d,←l.k];exact card_le_card v.sub
  obtain ⟨p,px,rfl⟩ := l.onto (hki.trans_le le)
  have pu := (l.sub p px).mpr hki
  have hx := (mem_sdiff.mp (v.dom _ pu)).1
  rw [←l.dom _ pu]
  by_cases hg : (code f y).testBit (f (h p)) = true
  · have hp := v.forces _ hy _ pu ((l.inj.at_point (v.rows _ hy) hx).mp hg)
    simp [(l.inj.at_point (v.rows _ hy) px).mpr hp]
  simp [hg]

end
end FranklFive.M
