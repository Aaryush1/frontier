import GraphTransversal

/-!
# Generators of size at most three

The general local transversal bound applies with h = 2. A common second
point through p is excluded by applying the pair injection at a generator
containing p.
-/
namespace FranklTransversal
open Finset UnionClosed FranklGraph FranklLinear
variable {n : Type*} [DecidableEq n] {A G : Finset (Finset n)}
variable {s t u v x : Finset n} {i j p q : n}
noncomputable section
open scoped Classical
def col (A : Finset (Finset n)) (i : n) := A.filter (i ∈ ·)



lemma both_rare (r : Rare A) (i j : n) :
    (col A i ∩ col A j).card < (A \ (col A i ∪ col A j)).card := by
  have eq := card_sdiff_add_card_eq_card (show col A i ∪ col A j ⊆ A from
    union_subset (filter_subset _ _) (filter_subset _ _))
  have ie := card_union_add_card_inter (col A i) (col A j)
  have x : 2 * (col A i).card < A.card := r i
  have y : 2 * (col A j).card < A.card := r j
  omega

/-- Every nonempty member must require at least three points to
represent all its nonempty intersections with family members. -/
lemma no_two_hits (uc : IsUnionClosed A) (r : Rare A) (hx : x ∈ A)
    (ix : i ∈ x) (jx : j ∈ x)
    (hit : ∀ s ∈ A, ∀ a ∈ s, a ∈ x → i ∈ s ∨ j ∈ s) : False := by
  apply (not_le.mpr (both_rare r i j))
  have sub {s t : Finset n} (h : s ∈ A \ (col A i ∪ col A j)) (e : s ∪ x = t ∪ x) : s ⊆ t := by
    obtain ⟨ha,ns⟩ := mem_sdiff.mp h
    intro a as'
    have m : a ∈ t ∪ x := e ▸ mem_union_left x as'
    refine (mem_union.mp m).resolve_right ?_
    intro ax
    apply ns
    rcases hit _ ha _ as' ax with z|z
    · exact mem_union_left _ (mem_filter.mpr ⟨ha,z⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨ha,z⟩)
  apply card_le_card_of_injOn (· ∪ x)
  · intro s h
    have q := uc _ (mem_sdiff.mp h).1 _ hx
    exact mem_inter.mpr ⟨mem_filter.mpr ⟨q,mem_union_right _ ix⟩,
      mem_filter.mpr ⟨q,mem_union_right _ jx⟩⟩
  exact fun _ h _ k e ↦ Subset.antisymm (sub h e) (sub k e.symm)

lemma triple_high (gen : Generates A G) (uc : IsUnionClosed A) (rare : Rare A)
    (small : ∀ x ∈ G, x.card ≤ 3) (hp : p ∈ Active A) : High G p 2 := by
  obtain ⟨s,hs,ps⟩ := mem_biUnion.mp hp
  obtain ⟨x,hx,px,_⟩ := gen.2 _ hs _ ps
  have mx := gen.1 hx
  have low := min_three uc rare mx (nonempty_iff_ne_empty.mp ⟨p,px⟩)
  have size := small _ hx
  have two : (x.erase p).card = 2 := by
    have := card_erase_add_one px
    omega
  obtain ⟨i,j,_,e⟩ := card_eq_two.mp two
  have a : i ∈ x := mem_of_mem_erase (show i ∈ x.erase p by rw [e];simp)
  have b : j ∈ x := mem_of_mem_erase (show j ∈ x.erase p by rw [e];simp)
  have other (q) (qx : q ∈ x) (ne : q ≠ p) : q = i ∨ q = j := by
    have m := mem_erase.mpr ⟨ne,qx⟩
    rw [e] at m
    simpa using m
  intro H np hit
  by_contra! bad
  obtain ⟨q,hq⟩ := hit _ hx px
  obtain ⟨qx,qH⟩ := mem_inter.mp hq
  have ne : q ≠ p := fun eq ↦ np (eq ▸ qH)
  apply no_two_hits uc rare mx a b
  intro t ht r rt rx
  by_cases rp : r = p
  · subst r
    obtain ⟨y,hy,py,yt⟩ := gen.2 _ ht _ rt
    obtain ⟨w,hw⟩ := hit _ hy py
    obtain ⟨wy,wH⟩ := mem_inter.mp hw
    have eq := card_le_one.mp (show H.card ≤ 1 by omega) w wH q qH
    have qt : q ∈ t := yt (eq ▸ wy)
    rcases other q qx ne with rfl|rfl
    · exact Or.inl qt
    exact Or.inr qt
  rcases other r rx rp with rfl|rfl
  · exact Or.inl rt
  exact Or.inr rt

/-- The exact half-frequency conclusion for union-closed families
generated entirely by sets of size at most three. -/
theorem three_half [Nonempty n] (ha : A ≠ {∅}) (uc : IsUnionClosed A)
    (gen : Generates A G) (small : ∀ x ∈ G, x.card ≤ 3) :
    ∃ i : n, (1 / 2 : ℚ) * #A ≤ #{x ∈ A | i ∈ x} := by
  by_contra! bad
  have rare : Rare A := by
    intro i
    have b : 2*((A.filter (i ∈ ·)).card:ℚ) < A.card := by linarith [bad i]
    exact_mod_cast b
  obtain ⟨i,hi⟩ := transversal_half ha uc gen small
    (fun _ hp ↦ triple_high gen uc rare small hp) (by decide) (by decide)
  exact not_lt_of_ge hi (bad i)
end
end FranklTransversal
#print axioms FranklTransversal.three_half
