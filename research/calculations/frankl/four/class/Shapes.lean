import «class».Order
import «class».Tables

/-!
# Fifteen possible local shapes up to relabeling

The two-petal case gives a disjoint pair involving a two-set.
Three petals use the ordered intersection table. Four petals consist
of the four complementary triples on a four-element set.
-/

namespace FranklFour
open Finset High

variable {n : Type*} [DecidableEq n] {S G : Finset (Finset n)} {p : n}

namespace Shape

private def Classified (S : Finset (Finset n)) :=
  ∃ f : n → Point, Set.InjOn f ↑(S.biUnion id) ∧ concrete (S.image (fun e => e.image f))

private theorem pair_shape (pet : Petals G p S) (two : S.card = 2)
    (one : ∃ e ∈ S, e.card = 2) : Classified S := by
  obtain ⟨A,ha,sa⟩ := one
  have h := card_erase_add_one ha
  obtain ⟨B,hb⟩ := card_eq_one.mp (show (S.erase A).card = 1 by omega)
  have bm : B ∈ S.erase A := by rw [hb]; simp
  obtain ⟨ba,bs⟩ := mem_erase.mp bm
  have eq : S = {A,B} := by rw [← hb,insert_erase ha]
  have hh : A ∩ B = ∅ := not_nonempty_iff_eq_empty.mp
    (misses_pair ha bs two ba.symm pet.common)
  have cc : ∃ D E : Cell, Empty D E ∅ ∧ data A B ∅ = data D E ∅ ∧ concrete {D,E} := by
    have lo := pet.size B bs
    rcases (show B.card = 2 ∨ B.card = 3 by omega) with sz|sz
    · refine ⟨{0,1},{2,3},by unfold Empty; decide,?_,by unfold concrete; left; rfl⟩
      simp only [data,sa,sz,hh,inter_empty,card_empty]
      decide
    refine ⟨{0,1},{2,3,4},by unfold Empty; decide,?_,by unfold concrete; right; left; rfl⟩
    simp only [data,sa,sz,hh,inter_empty,card_empty]
    decide
  obtain ⟨D,E,empty,de,c⟩ := cc
  obtain ⟨f,inj,ad,be,_⟩ := relabel (by simp [Empty]) empty de
  refine ⟨f,?_,?_⟩
  · simpa [eq] using inj
  simpa [eq,ad,be] using c

private theorem triple_shape (pet : Petals G p S) (ref : Refined S)
    (three : S.card = 3) : Classified S := by
  obtain ⟨A,B,C,ab,ac,bc,rfl,sa,sb,order⟩ := ordered pet three
  have ha : A ∈ ({A,B,C} : Finset (Finset n)) := by simp
  have hb : B ∈ ({A,B,C} : Finset (Finset n)) := by simp
  have hc : C ∈ ({A,B,C} : Finset (Finset n)) := by simp
  have main := empty_of_three pet
  have ib := card_disjoint main.swap₁
  have ic := card_disjoint main.swap₂.swap₁
  rw [inter_comm B A] at ib
  rw [inter_comm C A,inter_comm C B] at ic
  obtain ⟨D,E,F,empty,profile,c⟩ := representatives
    ⟨(pet.size _ ha).1,sa,sb,(pet.size _ hc).2⟩
    ⟨distinct pet ha hb ab,distinct pet ha hc ac,distinct pet hb hc bc⟩
    ⟨card_disjoint main,ib,ic⟩
    ⟨fun s => ⟨card_pos.mpr (ref three _ ha _ hb s),card_pos.mpr (ref three _ ha _ hc s)⟩,
      fun s => card_pos.mpr (ref three _ hb _ hc s)⟩ order
  have data_eq : data A B C = data D E F := profile
  obtain ⟨f,inj,ad,be,cf⟩ := relabel main empty data_eq
  refine ⟨f,?_,?_⟩
  · simpa [union_assoc] using inj
  simpa [ad,be,cf] using c

private theorem four_shape {v : Finset n} (cv : v.card = 4) :
    Classified (v.powersetCard 3) := by
  let D : Cell := {0,1,2,3}
  have cd : D.card = 4 := by decide
  have empty : Empty v ∅ ∅ := by simp [Empty]
  have de : data v ∅ ∅ = data D ∅ ∅ := by simp [data,cv,cd]
  obtain ⟨f,inj,vd,_,_⟩ := relabel empty (by simp [Empty]) de
  simp only [union_empty] at inj
  have sub : (v.powersetCard 3).biUnion id ⊆ v := by
    intro x hx
    obtain ⟨a,ha,xa⟩ := mem_biUnion.mp hx
    exact (mem_powersetCard.mp ha).1 xa
  have use : Set.InjOn f ↑((v.powersetCard 3).biUnion id) :=
    inj.mono (show (↑((v.powersetCard 3).biUnion id) : Set n) ⊆ ↑v from sub)
  have eq : (v.powersetCard 3).image (fun e => e.image f) = D.powersetCard 3 := by
    apply eq_of_subset_of_card_le
    · intro b hb
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hb
      obtain ⟨av,ca⟩ := mem_powersetCard.mp ha
      refine mem_powersetCard.mpr ⟨?_,?_⟩
      · rw [← vd]
        exact image_mono _ av
      rw [card_image_of_injOn (inj.mono (show (↑a : Set n) ⊆ ↑v from av)),ca]
    rw [card_image_of_injOn (injOn_image_of_biUnion_injOn use),card_powersetCard,
      card_powersetCard,cd,cv]
  refine ⟨f,use,?_⟩
  rw [eq]
  have table : D.powersetCard 3 =
      {{0,1,2},{0,1,3},{0,2,3},{1,2,3}} := by decide
  rw [table]
  unfold concrete
  repeat' first | right | rfl

end Shape

theorem Petals.concrete (pet : Petals G p S) (ref : Refined S) :
    ∃ f : n → Fin 9, Set.InjOn f ↑(S.biUnion id) ∧ High.concrete (S.image (fun e => e.image f)) := by
  rcases pet.shape with ⟨two,one⟩|three|⟨_,v,cv,eq⟩
  · exact Shape.pair_shape pet two one
  · exact Shape.triple_shape pet ref three
  rw [eq]
  exact Shape.four_shape cv

variable {A : Finset (Finset n)} {P : Finset n} {h : n → n}
theorem Setup.star (c : Setup A G P h) (hp : p ∈ P) (hheavy : ¬ Light G p) :
    ∃ S, Petals G p S ∧ Refined S ∧
      ∃ f : n → Fin 9, Set.InjOn f ↑(S.biUnion id) ∧ High.concrete (S.image (fun e => e.image f)) := by
  obtain ⟨S,pet,ref⟩ := c.petals hp hheavy
  exact ⟨S,pet,ref,pet.concrete ref⟩

end FranklFour
#print axioms FranklFour.Petals.concrete
#print axioms FranklFour.Setup.star
