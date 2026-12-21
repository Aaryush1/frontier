import GraphQuartic

/-!
# Traces on one generator, grouped by the union with it

The trace map is injective in each cell. Insertions and erasures at
the generator coordinates commute with this map, so all local counts
involving one toggle are the corresponding counts in the cell.
-/
namespace FranklFour
open Finset UnionClosed FranklGraph FranklLinear FranklTransversal
noncomputable section
open scoped Classical
variable {n : Type*} [DecidableEq n] {A G : Finset (Finset n)}
variable {s t u v x y B C P : Finset n} {i j p q r : n} {h : n → n}

def cell (A : Finset (Finset n)) (x t : Finset n) :=
  A.filter fun s ↦ s ∪ x = t

def traces (A : Finset (Finset n)) (x t : Finset n) :=
  (cell A x t).image (· ∩ x)

def outputs (A : Finset (Finset n)) (x : Finset n) :=
  A.filter (x ⊆ ·)

lemma cell_mem : s ∈ cell A x t ↔ s ∈ A ∧ s ∪ x = t := mem_filter

lemma outputs_mem : t ∈ outputs A x ↔ t ∈ A ∧ x ⊆ t := mem_filter

lemma cell_union (hs : s ∈ cell A x t) : s ∪ x = t := (cell_mem.mp hs).2

lemma cell_sub (hs : s ∈ cell A x t) : s ⊆ t :=
  (cell_union hs) ▸ subset_union_left

lemma cell_top (ht : t ∈ outputs A x) : t ∈ cell A x t :=
  cell_mem.mpr ⟨(outputs_mem.mp ht).1,union_eq_left.mpr (outputs_mem.mp ht).2⟩

lemma trace_mem (hs : s ∈ cell A x t) : s ∩ x ∈ traces A x t :=
  mem_image_of_mem _ hs

lemma trace_sub (hs : s ∈ traces A x t) : s ⊆ x := by
  obtain ⟨u,_,rfl⟩ := mem_image.mp hs
  exact inter_subset_right

lemma trace_top (ht : t ∈ outputs A x) : x ∈ traces A x t := by
  simpa only [inter_eq_right.mpr (outputs_mem.mp ht).2] using trace_mem (cell_top ht)

lemma trace_closed (uc : IsUnionClosed A) (x t : Finset n) :
    IsUnionClosed (traces A x t) := by
  intro s hs u hu
  obtain ⟨s,hs1,rfl⟩ := mem_image.mp hs
  obtain ⟨u,hu1,rfl⟩ := mem_image.mp hu
  rw [← union_inter_distrib_right]
  apply trace_mem
  refine cell_mem.mpr ⟨uc _ (cell_mem.mp hs1).1 _ (cell_mem.mp hu1).1,?_⟩
  rw [union_assoc,cell_union hu1,union_eq_right.mpr (cell_sub hs1)]

lemma same_cell_eq (hs : s ∪ x = t) (hu : u ∪ x = t) (he : s ∩ x = u ∩ x) : s = u := by
  have eq := hs.trans hu.symm
  ext p
  have i := Finset.ext_iff.mp he p
  have j := Finset.ext_iff.mp eq p
  simp only [mem_union,mem_inter] at i j
  tauto

lemma trace_inj (A : Finset (Finset n)) (x t : Finset n) :
    Set.InjOn (· ∩ x) (↑(cell A x t)) := by
  intro s hs u hu
  exact same_cell_eq (cell_union hs) (cell_union hu)

lemma trace_iff (hs : s ∪ x = t) : s ∩ x ∈ traces A x t ↔ s ∈ A := by
  constructor
  · intro m
    obtain ⟨u,hu,e⟩ := mem_image.mp m
    exact same_cell_eq (cell_union hu) hs e ▸ (cell_mem.mp hu).1
  exact fun m ↦ trace_mem (cell_mem.mpr ⟨m,hs⟩)

lemma cell_insert (hp : p ∈ x) (hs : s ∪ x = t) : insert p s ∪ x = t := by
  rw [insert_union,insert_eq_of_mem (mem_union_right _ hp),hs]

lemma cell_erase (hp : p ∈ x) (hs : s ∪ x = t) : s.erase p ∪ x = t := by
  rw [← hs]
  ext i
  by_cases e : i = p
  · subst i
    simp [hp]
  simp [e]

lemma trace_insert (hp : p ∈ x) (hs : s ∪ x = t) :
    insert p (s ∩ x) ∈ traces A x t ↔ insert p s ∈ A := by
  have e : insert p (s ∩ x) = insert p s ∩ x := by
    ext i
    by_cases hi : i = p
    · subst i
      simp [hp]
    simp [hi]
  rw [e,trace_iff (cell_insert hp hs)]

lemma trace_erase (hp : p ∈ x) (hs : s ∪ x = t) :
    (s ∩ x).erase p ∈ traces A x t ↔ s.erase p ∈ A := by
  have e : (s ∩ x).erase p = s.erase p ∩ x := by ext i;simp
  rw [e,trace_iff (cell_erase hp hs)]

lemma top_exact (hp : p ∈ x) (ht : t ∈ outputs A x) :
    x.erase p ∈ traces A x t ↔ t.erase p ∈ A := by
  simpa only [inter_eq_right.mpr (outputs_mem.mp ht).2] using
    trace_erase (A:=A) hp (cell_union (cell_top ht))

lemma trace_count {D E : Finset n → Prop} [DecidablePred D] [DecidablePred E]
    (he : ∀ s ∈ cell A x t, D (s ∩ x) ↔ E s) :
    ((traces A x t).filter D).card = ((cell A x t).filter E).card := by
  have e : (traces A x t).filter D = ((cell A x t).filter E).image (· ∩ x) := by
    ext v
    constructor
    · intro h
      obtain ⟨m,d⟩ := mem_filter.mp h
      obtain ⟨s,hs,rfl⟩ := mem_image.mp m
      exact mem_image.mpr ⟨s,mem_filter.mpr ⟨hs,(he s hs).mp d⟩,rfl⟩
    intro h
    obtain ⟨s,hs,rfl⟩ := mem_image.mp h
    obtain ⟨m,e⟩ := mem_filter.mp hs
    exact mem_filter.mpr ⟨trace_mem m,(he _ m).mpr e⟩
  rw [e]
  exact card_image_of_injOn ((trace_inj _ _ _).mono (by exact fun _ h ↦ (mem_filter.mp h).1))

lemma trace_unavailable (hp : p ∈ x) :
    ((traces A x t).filter (Unavailable (traces A x t) p)).card =
      ((cell A x t).filter (Unavailable A p)).card := by
  refine trace_count ?_
  intro s hs
  simp [Unavailable,hp,trace_insert hp (cell_union hs)]

lemma trace_locked (hp : p ∈ x) :
    ((traces A x t).filter (Locked (traces A x t) p)).card =
      ((cell A x t).filter (Locked A p)).card := by
  refine trace_count ?_
  intro s hs
  simp [Locked,hp,trace_erase hp (cell_union hs)]

lemma trace_partition (uc : IsUnionClosed A) (ax : x ∈ A)
    (E : Finset n → Prop) [DecidablePred E] :
    ∑ t ∈ outputs A x, ((cell A x t).filter E).card = (A.filter E).card := by
  have e (t) : (cell A x t).filter E = (A.filter E).filter (fun s ↦ s ∪ x = t) := by
    ext s
    simp [cell,and_assoc,and_comm]
  simp_rw [e]
  symm
  exact card_eq_sum_card_fiberwise (f:=fun s ↦ s ∪ x)
    (fun _ hs ↦ outputs_mem.mpr ⟨uc _ (mem_filter.mp hs).1 x ax,subset_union_right⟩)

end
end FranklFour
