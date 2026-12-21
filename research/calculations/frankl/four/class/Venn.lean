import study.Prices

/-!
# Matching three finite sets by the sizes of their regions

The common intersection is empty. The three sizes and three pairwise
intersection sizes therefore determine all membership multiplicities.
Matching corresponding regions produces the relabeling.
-/

namespace FranklFour.Shape
open Finset FranklFour.High

variable {n : Type*} [DecidableEq n] {A B C : Finset n} {D E F : Cell}

private noncomputable def fiberIso {α β : Type*} [DecidableEq β]
    (X : Finset α) (u : α → β) (b : β) :
    {x : X // u x = b} ≃ ↥(X.filter (fun x => u x = b)) where
  toFun x := ⟨x.1,mem_filter.mpr ⟨x.1.2,x.2⟩⟩
  invFun x := ⟨⟨x,(mem_filter.mp x.2).1⟩,(mem_filter.mp x.2).2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private lemma matching {α β : Type*} [DecidableEq β] (X : Finset α) (Y : Cell)
    (u : α → β) (v : Point → β)
    (counts : ∀ b, (X.filter (fun x => u x = b)).card = (Y.filter (fun y => v y = b)).card) :
    ∃ φ : X ≃ Y, ∀ x : X, v (φ x) = u x := by
  let e (b : β) : {x : X // u x = b} ≃ {y : Y // v y = b} :=
    (fiberIso X u b).trans ((Finset.equivOfCardEq (counts b)).trans (fiberIso Y v b).symm)
  exact ⟨Equiv.ofFiberEquiv (f := fun x : X => u x) (g := fun y : Y => v y) e,
    Equiv.ofFiberEquiv_map e⟩

def data (A B C : Finset n) :=
  (A.card,B.card,C.card,(A ∩ B).card,(A ∩ C).card,(B ∩ C).card)

def bits (A B C : Finset n) (x : n) :=
  (decide (x ∈ A),decide (x ∈ B),decide (x ∈ C))

def Empty (A B C : Finset n) : Prop := ∀ x ∈ A, x ∈ B → x ∉ C

omit [DecidableEq n] in
lemma Empty.swap₁ (h : Empty A B C) : Empty B A C := fun x xb xa => h x xa xb

omit [DecidableEq n] in
lemma Empty.swap₂ (h : Empty A B C) : Empty A C B := fun x xa xc xb => h x xa xb xc

lemma card_disjoint (h : Empty A B C) :
    (A ∩ B).card + (A ∩ C).card ≤ A.card := by
  have dis : Disjoint (A ∩ B) (A ∩ C) := by
    refine disjoint_left.mpr ?_
    intro x hx hy
    obtain ⟨xa,xb⟩ := mem_inter.mp hx
    exact h x xa xb (mem_inter.mp hy).2
  rw [← card_union_of_disjoint dis]
  exact card_le_card (union_subset inter_subset_left inter_subset_left)

lemma singleton_card (h : Empty A B C) :
    (A \ (B ∪ C)).card = A.card - ((A ∩ B).card + (A ∩ C).card) := by
  have dis : Disjoint (A ∩ B) (A ∩ C) := by
    refine disjoint_left.mpr ?_
    intro x hx hy
    obtain ⟨xa,xb⟩ := mem_inter.mp hx
    exact h x xa xb (mem_inter.mp hy).2
  have eq : A \ (B ∪ C) = A \ ((A ∩ B) ∪ (A ∩ C)) := by
    ext x
    simp only [mem_sdiff,mem_union,mem_inter]
    tauto
  rw [eq,card_sdiff_of_subset (union_subset inter_subset_left inter_subset_left),
    card_union_of_disjoint dis]

def tally (A B C : Finset n) (i j k : Bool) :=
  ((A ∪ B ∪ C).filter fun x => bits A B C x = (i,j,k)).card

lemma tally_formula (h : Empty A B C) (i j k : Bool) :
    tally A B C i j k =
    match i,j,k with
    | false,false,false => 0
    | false,false,true => C.card - ((A ∩ C).card + (B ∩ C).card)
    | false,true,false => B.card - ((A ∩ B).card + (B ∩ C).card)
    | false,true,true => (B ∩ C).card
    | true,false,false => A.card - ((A ∩ B).card + (A ∩ C).card)
    | true,false,true => (A ∩ C).card
    | true,true,false => (A ∩ B).card
    | true,true,true => 0 := by
  have hc := singleton_card h.swap₂.swap₁
  have hb := singleton_card h.swap₁
  have ha := singleton_card h
  rw [inter_comm C A,inter_comm C B] at hc
  rw [inter_comm B A] at hb
  cases i <;> cases j <;> cases k <;> simp only [tally]
  all_goals
    first | rw [← ha] | rw [← hb] | rw [← hc] | rw [← card_empty (α := n)] | skip
    apply congrArg card
    ext x
    have hn := h x
    simp [bits]
    tauto

lemma relabel (h : Empty A B C) (t : Empty D E F) (eq : data A B C = data D E F) :
    ∃ f : n → Point, Set.InjOn f ↑(A ∪ B ∪ C) ∧
      A.image f = D ∧ B.image f = E ∧ C.image f = F := by
  simp only [data,Prod.mk.injEq] at eq
  obtain ⟨ea,eb,ec,eab,eac,ebc⟩ := eq
  have counts (b : Bool × Bool × Bool) :
      ((A ∪ B ∪ C).filter (fun x => bits A B C x = b)).card =
      ((D ∪ E ∪ F).filter (fun y => bits D E F y = b)).card := by
    obtain ⟨i,j,k⟩ := b
    change tally A B C i j k = tally D E F i j k
    rw [tally_formula h,tally_formula t,ea,eb,ec,eab,eac,ebc]
  let X := A ∪ B ∪ C
  let Y := D ∪ E ∪ F
  obtain ⟨φ,hφ⟩ := matching X Y (bits A B C) (bits D E F) counts
  let f := fun x : n => if hx : x ∈ X then (φ ⟨x,hx⟩).val else (0 : Point)
  have act (x : X) : f x = φ x := by simp [f,x.2]
  have corr (x : X) : ((φ x).val ∈ D ↔ x.val ∈ A) ∧ ((φ x).val ∈ E ↔ x.val ∈ B) ∧
      ((φ x).val ∈ F ↔ x.val ∈ C) := by
    simpa [bits] using hφ x
  have img (s : Finset n) (s' : Cell) (sub : s ⊆ X) (sub' : s' ⊆ Y)
      (ok : ∀ x : X, (φ x).val ∈ s' ↔ x.val ∈ s) : s.image f = s' := by
    ext y
    constructor
    · intro hy
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
      have e : f x = φ ⟨x,sub hx⟩ := act ⟨x,sub hx⟩
      rw [e]
      exact (ok _).mpr hx
    intro hy
    obtain ⟨x,hx⟩ := φ.surjective ⟨y,sub' hy⟩
    exact mem_image.mpr ⟨x,(ok _).mp (by rw [hx]; exact hy),
      (act x).trans (congrArg Subtype.val hx)⟩
  refine ⟨f,?_,img A D (subset_union_left.trans subset_union_left)
    (subset_union_left.trans subset_union_left) (fun x => (corr x).1),
    img B E (subset_union_right.trans subset_union_left)
      (subset_union_right.trans subset_union_left) (fun x => (corr x).2.1),
    img C F subset_union_right subset_union_right (fun x => (corr x).2.2)⟩
  intro x hx y hy e
  have hxy := (act ⟨x,hx⟩).symm.trans (e.trans (act ⟨y,hy⟩))
  exact congrArg Subtype.val (φ.injective (Subtype.ext hxy))

end FranklFour.Shape
#print axioms FranklFour.Shape.relabel
