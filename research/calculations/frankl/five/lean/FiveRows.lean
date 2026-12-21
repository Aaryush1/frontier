import FiveVisibility

/-!
# Reading a generator cell as an intersection-closed family of deficits

The row s with s ∪ x = t has deficit t ∖ s. Both toggle status and the
minimal-extension predicate can be decided inside the cell.
-/

namespace FranklFive
open Finset UnionClosed FranklGraph FranklTransversal FranklFour
noncomputable section
open scoped Classical
variable {n : Type*} [DecidableEq n] {A G : Finset (Finset n)}
  {Y : Finset (Finset n)} {P x y z t s u : Finset n} {h : n → n} {p : n}

def rows (A : Finset (Finset n)) (x t : Finset n) :=
  (cell A x t).image fun s => t \ s

def interClosed (Y : Finset (Finset n)) := ∀ y ∈ Y, ∀ z ∈ Y, y ∩ z ∈ Y

def SeenIn (Y : Finset (Finset n)) (p : n) : Prop := ∃ y ∈ Y, p ∈ y

def Nontrivial (y : Finset n) := 2 ≤ y.card

def InputAt (Y : Finset (Finset n)) (p : n) (y : Finset n) : Prop :=
  p ∈ y ∧ y ≠ {p} ∧ ∀ z ∈ Y, z.Nonempty → z ⊆ y → p ∈ z

def degree (Y : Finset (Finset n)) (p : n) := (Y.filter (InputAt Y p)).card

def spread (Y : Finset (Finset n)) (p : n) : ℚ :=
  ((Y.filter (p ∈ ·)).card : ℚ) - (Y.filter (p ∉ ·)).card

def pairs (Y : Finset (Finset n)) (p : n) : ℚ :=
  (Y.filter fun y => p ∈ y ∧ y.erase p ∈ Y).card

lemma row_mem (hs : s ∈ cell A x t) : t \ s ∈ rows A x t := mem_image_of_mem _ hs

lemma row_sub (hy : y ∈ rows A x t) : y ⊆ x := by
  obtain ⟨s,hs,rfl⟩ := mem_image.mp hy
  intro i hi
  obtain ⟨it,is'⟩ := mem_sdiff.mp hi
  rw [←cell_union hs] at it
  exact (mem_union.mp it).resolve_left is'

lemma row_cell (hy : y ∈ rows A x t) : t \ y ∈ cell A x t := by
  obtain ⟨s,hs,rfl⟩ := mem_image.mp hy
  rwa [Finset.sdiff_sdiff_eq_self (cell_sub hs)]

lemma row_zero (ht : t ∈ outputs A x) : ∅ ∈ rows A x t := by
  simpa using row_mem (cell_top ht)

lemma row_closed (uc : IsUnionClosed A) (x t : Finset n) :
    interClosed (rows A x t) := by
  intro y hy z hz
  obtain ⟨s,hs,rfl⟩ := mem_image.mp hy
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hz
  have h : s ∪ u ∈ cell A x t := cell_mem.mpr
    ⟨uc _ (cell_mem.mp hs).1 _ (cell_mem.mp hu).1,by
      rw [union_assoc,cell_union hu,union_eq_right.mpr (cell_sub hs)]⟩
  simpa only [sdiff_union_distrib] using row_mem h

lemma row_iff (hs : s ∪ x = t) : t \ s ∈ rows A x t ↔ s ∈ A := by
  constructor
  · intro m
    have st : s ⊆ t := (hs ▸ (show s ⊆ s ∪ x from subset_union_left))
    have h := row_cell m
    rw [Finset.sdiff_sdiff_eq_self st] at h
    exact (cell_mem.mp h).1
  intro h
  exact row_mem (cell_mem.mpr ⟨h,hs⟩)

lemma row_erase (px : p ∈ x) (hs : s ∈ cell A x t) :
    (t \ s).erase p ∈ rows A x t ↔ insert p s ∈ A := by
  have eq : (t \ s).erase p = t \ insert p s := by
    ext i
    simp only [mem_erase,mem_sdiff,mem_insert]
    tauto
  rw [eq,row_iff (cell_insert px (cell_union hs))]

lemma row_top (px : p ∈ x) (ht : t ∈ outputs A x) :
    {p} ∈ rows A x t ↔ t.erase p ∈ A := by
  have pt : p ∈ t := (outputs_mem.mp ht).2 px
  have e : t \ t.erase p = {p} := by
    ext q
    by_cases eq : q = p <;> simp [eq,pt]
  rw [←e,row_iff (cell_erase px (cell_union (cell_top ht)))]

lemma row_seen (pt : p ∈ t) : Seen A x t p ↔ SeenIn (rows A x t) p := by
  constructor
  · rintro ⟨s,hs,ps⟩
    exact ⟨_,row_mem hs,mem_sdiff.mpr ⟨pt,ps⟩⟩
  rintro ⟨y,hy,py⟩
  obtain ⟨s,hs,rfl⟩ := mem_image.mp hy
  exact ⟨s,hs,(mem_sdiff.mp py).2⟩

lemma row_count {D E : Finset n → Prop} [DecidablePred D] [DecidablePred E]
    (he : ∀ s ∈ cell A x t, D (t \ s) ↔ E s) :
    ((rows A x t).filter D).card = ((cell A x t).filter E).card := by
  refine Eq.symm (card_bij (fun s _ => t \ s) ?_ ?_ ?_)
  · intro s hs
    obtain ⟨m,e⟩ := mem_filter.mp hs
    exact mem_filter.mpr ⟨row_mem m,(he _ m).mpr e⟩
  · intro s hs u hu eq
    rw [←Finset.sdiff_sdiff_eq_self (cell_sub (mem_filter.mp hs).1),eq,
      Finset.sdiff_sdiff_eq_self (cell_sub (mem_filter.mp hu).1)]
  intro y hy
  obtain ⟨m,e⟩ := mem_filter.mp hy
  obtain ⟨s,hs,rfl⟩ := mem_image.mp m
  exact ⟨s,mem_filter.mpr ⟨hs,(he _ hs).mp e⟩,rfl⟩

lemma row_spread (pt : p ∈ t) :
    spread (rows A x t) p = excess A x t p := by
  unfold spread excess
  congr 2
  all_goals apply row_count
  all_goals intro s _;simp [pt]

lemma row_pairs (px : p ∈ x) (ht : t ∈ outputs A x) :
    pairs (rows A x t) p = edges A x t p := by
  unfold pairs edges
  congr 1
  refine row_count ?_
  intro s hs
  simp [(outputs_mem.mp ht).2 px,row_erase px hs]

lemma between_cell (hs : s ∈ cell A x t) (au : u ∈ A) (su : s ⊆ u) (ut : u ⊆ t) :
    u ∈ cell A x t :=
  cell_mem.mpr ⟨au,Subset.antisymm (union_subset ut ((cell_union hs) ▸ subset_union_right))
    (by rw [←cell_union hs];exact union_subset_union su Subset.rfl)⟩

lemma row_input (px : p ∈ x) (hs : s ∈ cell A x t) (ht : t ∈ outputs A x) :
    InputAt (rows A x t) p (t \ s) ↔ Extends A s p t := by
  have pt := (outputs_mem.mp ht).2 px
  have st := cell_sub hs
  constructor
  · rintro ⟨py,ne,all⟩
    have ps := (mem_sdiff.mp py).2
    have low (v) (av : v ∈ A) (sv : s ⊆ v) (pv : p ∈ v) (vt : v ⊆ t) : v = t := by
      refine Subset.antisymm vt ?_
      by_contra h
      have m := all _ (row_mem (between_cell hs av sv vt)) (sdiff_nonempty.mpr h)
        (sdiff_subset_sdiff Subset.rfl sv)
      exact (mem_sdiff.mp m).2 pv
    refine ⟨⟨ps,?_⟩,st,pt,low⟩
    intro hi
    have e := low _ hi (subset_insert _ _) (mem_insert_self _ _) (insert_subset pt st)
    apply ne
    rw [←e]
    ext i
    by_cases iq : i = p <;> simp [iq,ps]
  intro he
  refine ⟨mem_sdiff.mpr ⟨pt,he.1.1⟩,?_,?_⟩
  · obtain ⟨q,hq⟩ := extension_extra (outputs_mem.mp ht).1 he
    obtain ⟨qt,qs⟩ := mem_sdiff.mp hq
    intro eq
    have m : q ∈ t \ s := mem_sdiff.mpr ⟨qt,fun z => qs (mem_insert_of_mem z)⟩
    rw [eq,mem_singleton] at m
    exact qs (mem_insert.mpr (.inl m))
  intro z hz hn sub
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hz
  by_contra np
  have pu : p ∈ u := by_contra fun e => np (mem_sdiff.mpr ⟨pt,e⟩)
  have su : s ⊆ u := by
    intro i hi
    by_contra ns
    exact (mem_sdiff.mp (sub (mem_sdiff.mpr ⟨st hi,ns⟩))).2 hi
  have e := he.2.2.2 _ (cell_mem.mp hu).1 su pu (cell_sub hu)
  rw [e,sdiff_self] at hn
  exact not_nonempty_empty hn

lemma row_degree (c : Base A G P h) (gx : x ∈ G) (px : p ∈ x)
    (ht : t ∈ outputs A x) :
    degree (rows A x t) p = (Inputs A p t).card := by
  have eq : (cell A x t).filter (Extends A · p t) = Inputs A p t := by
    ext s
    exact mem_filter.trans (by
      constructor
      · rintro ⟨hs,he⟩
        exact mem_filter.mpr ⟨(cell_mem.mp hs).1,he⟩
      exact fun hs => ⟨inputs_in_cell c.uc (c.gen.1 gx) (outputs_mem.mp ht).2 px hs,
        (mem_filter.mp hs).2⟩)
  unfold degree
  rw [←eq]
  exact row_count fun _ hs => row_input px hs ht

end
end FranklFive
#print axioms FranklFive.row_degree
