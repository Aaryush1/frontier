import «class».Maximum
import «class».Corners

/-!
# Choosing a small representative family at a heavy pivot

Each generator through a maximal column yields a petal by omitting
that point. Take the inclusion-minimal petals, then select at most
four. A disjoint pair of triples can be the full minimal family only
at a light pivot, because those generators are already of size four.
-/

namespace FranklFour
open Finset UnionClosed FranklGraph FranklLinear FranklTransversal FranklQuartic

variable {n : Type*} [DecidableEq n] {A G S : Finset (Finset n)} {x e f P : Finset n}
  {p q : n} {h : n → n}

def petalsAt (G : Finset (Finset n)) (p : n) :=
  (G.filter (p ∈ ·)).image (·.erase p)

def cores (G : Finset (Finset n)) (p : n) :=
  (petalsAt G p).filter fun e => ∀ f ∈ petalsAt G p, f ⊆ e → f = e

lemma core_cover (hx : x ∈ G) (px : p ∈ x) :
    ∃ e ∈ cores G p, insert p e ⊆ x := by
  let T := (petalsAt G p).filter (· ⊆ x)
  have hne : T.Nonempty := ⟨x.erase p,mem_filter.mpr
    ⟨mem_image_of_mem _ (mem_filter.mpr ⟨hx,px⟩),erase_subset _ _⟩⟩
  obtain ⟨e,he,hmin⟩ := exists_min_image T card hne
  obtain ⟨he,ex⟩ := mem_filter.mp he
  refine ⟨e,mem_filter.mpr ⟨he,?_⟩,insert_subset px ex⟩
  intro f hf fe
  exact eq_of_subset_of_card_le fe (hmin f (mem_filter.mpr ⟨hf,fe.trans ex⟩))

lemma core_gen (he : e ∈ cores G p) : p ∉ e ∧ insert p e ∈ G := by
  obtain ⟨x,hx,rfl⟩ := mem_image.mp (mem_filter.mp he).1
  obtain ⟨hx,px⟩ := mem_filter.mp hx
  exact ⟨notMem_erase _ _,by rw [insert_erase px]; exact hx⟩

lemma core_anti (he : e ∈ cores G p) (hf : f ∈ cores G p) (ef : e ⊆ f) : e = f :=
  (mem_filter.mp hf).2 e (mem_filter.mp he).1 ef

lemma Setup.core_size (c : Setup A G P h) (he : e ∈ cores G p) :
    2 ≤ e.card ∧ e.card ≤ 3 := by
  obtain ⟨np,hg⟩ := core_gen he
  have hc := c.small _ hg
  have ht := (c.triple _ (c.gen.1 hg) (insert_nonempty _ _)).trans
    (card_le_card inter_subset_left)
  rw [card_insert_of_notMem np] at hc ht
  omega

lemma Setup.cores_miss (c : Setup A G P h) (hp : p ∈ P) : Misses (cores G p) := by
  intro q
  by_contra! all
  have qp := c.maximal p hp q (by
    intro x hx px
    obtain ⟨e,he,ex⟩ := core_cover hx px
    exact ex (mem_insert_of_mem (all e he)))
  obtain ⟨s,hs,ps⟩ := mem_biUnion.mp (c.psub hp)
  obtain ⟨x,hx,px,_⟩ := c.gen.2 s hs p ps
  obtain ⟨e,he,_⟩ := core_cover hx px
  exact (core_gen he).1 (qp ▸ all e he)

lemma Setup.only_pair_light (c : Setup A G P h)
    (pair : cores G p = {e,f}) (ce : e.card = 3) (cf : f.card = 3)
    (disj : ¬ (e ∩ f).Nonempty) : Light G p := by
  have he : e ∈ cores G p := by rw [pair]; simp
  have hf : f ∈ cores G p := by rw [pair]; simp
  obtain ⟨pe,xe⟩ := core_gen he
  obtain ⟨pf,xf⟩ := core_gen hf
  have ce' : (insert p e).card = 4 := by rw [card_insert_of_notMem pe,ce]
  have cf' : (insert p f).card = 4 := by rw [card_insert_of_notMem pf,cf]
  refine ⟨_,xe,_,xf,ce',cf',?_,Subset.antisymm ?_ ?_⟩
  · ext y
    simp only [mem_inter,mem_insert,mem_singleton]
    have hh : ¬ (y ∈ e ∧ y ∈ f) := fun a => disj ⟨y,mem_inter.mpr a⟩
    tauto
  · intro x hx
    obtain ⟨hx,px⟩ := mem_filter.mp hx
    obtain ⟨g,hg,gx⟩ := core_cover hx px
    rw [pair,mem_insert,mem_singleton] at hg
    rw [mem_insert,mem_singleton]
    rcases hg with rfl|rfl
    · exact Or.inl (eq_of_subset_of_card_le gx ((c.small _ hx).trans ce'.ge)).symm
    exact Or.inr (eq_of_subset_of_card_le gx ((c.small _ hx).trans cf'.ge)).symm
  exact insert_subset (mem_filter.mpr ⟨xe,mem_insert_self _ _⟩)
    (singleton_subset_iff.mpr (mem_filter.mpr ⟨xf,mem_insert_self _ _⟩))

private lemma petals_of_shape (c : Setup A G P h) (sub : S ⊆ cores G p) (miss : Misses S)
    (shape : (S.card = 2 ∧ ∃ e ∈ S, e.card = 2) ∨ S.card = 3 ∨
      (S.card = 4 ∧ ∃ v : Finset n, v.card = 4 ∧ S = v.powersetCard 3)) :
    Petals G p S :=
  ⟨fun _ he => core_gen (sub he),fun _ he => c.core_size (sub he),
   fun _ he _ hf => core_anti (sub he) (sub hf),miss,shape⟩

theorem Setup.petals (c : Setup A G P h) (hp : p ∈ P) (hheavy : ¬ Light G p) :
    ∃ S, Petals G p S ∧ Refined S := by
  let C := cores G p
  let _ : Nonempty n := ⟨p⟩
  by_cases pair : ∃ e ∈ C, ∃ f ∈ C, e.card = 2 ∧ ¬ (e ∩ f).Nonempty
  · obtain ⟨e,he,f,hf,ce,disj⟩ := pair
    have ne : e ≠ f := by
      intro eqef
      subst f
      have eq : e ∩ e = e := by ext; simp
      rw [eq] at disj
      exact disj (card_pos.mp (by omega))
    have count : ({e,f} : Finset (Finset n)).card = 2 := by simp [ne]
    have sub : ({e,f} : Finset (Finset n)) ⊆ C :=
      insert_subset he (singleton_subset_iff.mpr hf)
    exact ⟨_,petals_of_shape c sub (two_miss disj)
      (Or.inl ⟨count,e,mem_insert_self _ _,ce⟩),fun k => by omega⟩
  push Not at pair
  have ref (S : Finset (Finset n)) (sub : S ⊆ C) : Refined S :=
    fun _ e he f hf => pair e (sub he) f (sub hf)
  obtain ⟨S,sub,miss,min⟩ := minimal_misses (c.cores_miss hp)
  by_cases large : 4 ≤ S.card
  · have shape := four_corners miss min (fun _ he => (c.core_size (sub he)).2) large
    exact ⟨S,petals_of_shape c sub miss (.inr (.inr shape)),ref S sub⟩
  by_cases three : S.card = 3
  · exact ⟨S,petals_of_shape c sub miss (.inr (.inl three)),ref S sub⟩
  obtain ⟨e,he,_⟩ := miss p
  obtain ⟨q,hq⟩ := card_pos.mp (show 0 < e.card by have := (c.core_size (sub he)).1; omega)
  obtain ⟨f,hf,nq⟩ := miss q
  have ne : e ≠ f := fun h' => nq (h' ▸ hq)
  have two : S.card = 2 := by
    have hs := one_lt_card.mpr ⟨e,he,f,hf,ne⟩
    omega
  have disj := misses_pair he hf two ne miss
  have ext : ¬ C ⊆ S := by
    intro rev
    have es : ({e,f} : Finset (Finset n)) ⊆ S :=
      insert_subset he (singleton_subset_iff.mpr hf)
    have eq : C = {e,f} := (Subset.antisymm rev sub).trans
      (eq_of_subset_of_card_le es (by simp [two,ne])).symm
    have ce : e.card ≠ 2 := fun k => disj (pair e (sub he) f (sub hf) k)
    have cf : f.card ≠ 2 := fun k => disj
      (by rw [inter_comm]; exact pair f (sub hf) e (sub he) k)
    exact hheavy (c.only_pair_light eq (by have := c.core_size (sub he); omega)
      (by have := c.core_size (sub hf); omega) disj)
  obtain ⟨g,hg,ng⟩ := not_subset.mp ext
  have ic : (insert g S).card = 3 := by rw [card_insert_of_notMem ng,two]
  have im : Misses (insert g S) := by
    intro u
    obtain ⟨z,hz,nz⟩ := miss u
    exact ⟨z,mem_insert_of_mem hz,nz⟩
  have sub' := insert_subset hg sub
  exact ⟨_,petals_of_shape c sub' im (.inr (.inl ic)),ref _ sub'⟩

end FranklFour
#print axioms FranklFour.Setup.core_size
#print axioms FranklFour.Setup.only_pair_light
#print axioms FranklFour.Setup.petals
