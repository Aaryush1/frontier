import QuarticDef

/-!
# Senders in a lost block

A point supported by only one generator must itself send to every
block containing it. All the other points of a block with only one
sender are locked. With two or more senders every point is locked.
-/

namespace FranklFour
open Finset UnionClosed FranklGraph FranklTransversal
noncomputable section
open scoped Classical

variable {n : Type*} [DecidableEq n] {A G : Finset (Finset n)}
  {P t B : Finset n} {h : n → n} {u p q : n}

lemma sender_pair (hp : p ∈ senders A t B) :
    ∃ s, (⟨p,s⟩ : Entry n) ∈ FranklTransversal.Group A t B := by
  obtain ⟨⟨q,s⟩,ha,eq⟩ := mem_image.mp hp
  change q = p at eq
  subst q
  exact ⟨s,ha⟩

lemma sender_subset : senders A t B ⊆ B := by
  intro p hp
  obtain ⟨_,ha⟩ := sender_pair hp
  exact (group_data ha).2.2.2.2

lemma sender_exists (hb : B ∈ Blocks A t) : (senders A t B).Nonempty := by
  obtain ⟨a,ha⟩ := group_nonempty hb
  exact ⟨a.1,mem_image_of_mem _ ha⟩

lemma private_sender (gen : Generates A G) (uc : IsUnionClosed A) (ht : t ∈ A)
    (hb : B ∈ Blocks A t) (hu : u ∈ B) (hp : ¬FranklQuartic.Shared G u) :
    u ∈ senders A t B := by
  obtain ⟨a,ha⟩ := group_nonempty hb
  by_cases h : u = a.1
  · rw [h]
    exact mem_image_of_mem _ ha
  obtain ⟨hs,e,eq,_,_⟩ := group_data ha
  have hm : u ∈ Lost A t a.1 := by rwa [eq]
  have hu' := lost_subset hm
  obtain ⟨x,hx,px,xt⟩ := gen.2 _ ht _ e.2.2.1
  have ux := requires uc hm (gen.1 hx) xt px
  have only (v) (hv : v ∈ A) (uv : u ∈ v) : a.1 ∈ v := by
    obtain ⟨y,hy,uy,yv⟩ := gen.2 _ hv _ uv
    have one : (G.filter (u ∈ ·)).card ≤ 1 := by
      unfold FranklQuartic.Shared FranklQuartic.rank at hp
      omega
    have eq' := card_le_one.mp one x (mem_filter.mpr ⟨hx,ux⟩) y (mem_filter.mpr ⟨hy,uy⟩)
    exact yv (eq' ▸ px)
  have un : Unavailable A u a.2 := by
    refine ⟨fun m ↦ e.1.1 (only _ hs m),fun m ↦ ?_⟩
    exact Ne.symm h ((mem_insert.mp (only _ m (mem_insert_self _ _))).resolve_right e.1.1)
  have hi : a.2 ∈ Inputs A u t := by
    refine mem_filter.mpr ⟨hs,un,e.2.1,hu',?_⟩
    intro v hv sv uv vt
    exact e.2.2.2 _ hv sv (only _ hv uv) vt
  have hu'' : a.1 ∈ Lost A t u := mem_biUnion.mpr
    ⟨a.2,hi,mem_sdiff.mpr ⟨e.2.2.1,e.1.1⟩⟩
  have he : Lost A t u = B :=
    (Subset.antisymm (lost_le uc hm e.2.2.1) (lost_le uc hu'' hu')).trans eq
  have ha' : (⟨u,a.2⟩ : Entry n) ∈ FranklTransversal.Group A t B :=
    mem_filter.mpr ⟨mem_sigma.mpr ⟨mem_biUnion.mpr ⟨t,ht,hu'⟩,hi⟩,he⟩
  exact mem_image_of_mem Sigma.fst ha'

lemma lock_others (uc : IsUnionClosed A) (hp : p ∈ senders A t B) :
    B.erase p ⊆ B ∩ Locks A t := by
  obtain ⟨s,hs⟩ := sender_pair hp
  have he : Lost A t p = B := (group_data hs).2.2.1
  intro q hq
  obtain ⟨ne,hb⟩ := mem_erase.mp hq
  have h := must_lock uc (show q ∈ Lost A t p by rwa [he]) ne
  exact mem_inter.mpr ⟨hb,mem_filter.mpr ⟨h.1,h⟩⟩

lemma lock_all (uc : IsUnionClosed A) (ha : 2 ≤ (senders A t B).card) :
    B ∩ Locks A t = B := by
  apply Subset.antisymm inter_subset_left
  intro q hq
  have he : ((senders A t B).erase q).Nonempty := by
    apply card_pos.mp
    by_cases h : q ∈ senders A t B
    · rw [card_erase_of_mem h];omega
    rw [erase_eq_of_notMem h];omega
  obtain ⟨p,hp⟩ := he
  obtain ⟨ne,hs⟩ := mem_erase.mp hp
  exact lock_others uc hs (mem_erase.mpr ⟨ne.symm,hq⟩)

lemma block_dimensions (base : Setup A G P h) (ht : t ∈ A) (hb : B ∈ Blocks A t) :
    2 ≤ B.card ∧ B.card ≤ 4 ∧ (B \ P).card ≤ 1 := by
  obtain ⟨a,ha⟩ := group_nonempty hb
  obtain ⟨lo,hi⟩ := block_size base.gen base.uc ht base.small ha
  obtain ⟨_,e,eq,_,_⟩ := group_data ha
  obtain ⟨x,hx,px,xt⟩ := base.gen.2 _ ht _ e.2.2.1
  have sub : B ⊆ x := by
    rw [←eq]
    exact fun _ hq ↦ requires base.uc hq (base.gen.1 hx) xt px
  have low := base.triple x (base.gen.1 hx) ⟨a.1,px⟩
  have high := base.small _ hx
  have bound := card_inter_add_card_sdiff x P
  refine ⟨lo,hi,(card_le_card (sdiff_subset_sdiff sub (Subset.refl P))).trans ?_⟩
  omega

end
end FranklFour
