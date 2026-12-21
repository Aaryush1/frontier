import PairPartner

/-!
# Adding paired and individual bounds over all generators
-/
open Finset UnionClosed FranklGraph FranklLinear FranklResidual FranklWeights FranklOverlap
open scoped Classical
namespace FranklTwin
noncomputable section

variable {n : Type*} [DecidableEq n] {A G H : Finset (Finset n)}
variable {K U Y s t u v w x y z : Finset n} {a b c d i j : n}

def partner (G : Finset (Finset n)) (u : Finset n) :=
  if h : ∃ v ∈ G, closeTo u v then h.choose else u

lemma partner_cases (G : Finset (Finset n)) (u : Finset n) :
    (partner G u ∈ G ∧ closeTo u (partner G u)) ∨
    (partner G u = u ∧ ¬∃ v ∈ G, closeTo u v) := by
  unfold partner
  split
  next e => exact .inl e.choose_spec
  next e => exact .inr ⟨rfl,e⟩

lemma partner_in (hu : u ∈ G) : partner G u ∈ G := by
  rcases partner_cases G u with p | ⟨e,_⟩
  · exact p.1
  rwa [e]

lemma partner_inv (gen : Generates A G) (uc : IsUnionClosed A) (rare : Rare A)
    (rank : RankThree G) (thin : Thin G) (u : Finset n) (hu : u ∈ G) :
    partner G (partner G u) = u := by
  rcases partner_cases G u with ⟨hp,e⟩ | ⟨e,_⟩
  · rcases partner_cases G (partner G u) with ⟨hq,f⟩|⟨_,z⟩
    · exact exclusive gen uc rare rank thin hp hq hu f.1 e.2
    exact (z ⟨u,hu,e.symm⟩).elim
  rw [e,e]

theorem matching [Nonempty n] (ha : A ≠ {∅}) (uc : IsUnionClosed A)
    (gen : Generates A G) (rank : RankThree G) (thin : Thin G)
    (cover : Rare A → ∀ u ∈ G, 3 ≤ #u → (∃ W r, Plan G u W r) ∨ (∃ v ∈ G, closeTo u v)) :
    ∃ i : n, (1 / 2 : ℚ) * #A ≤ #{x ∈ A | i ∈ x} := by
  by_contra! bad
  have rare : Rare A := by
    intro i
    have h : 2*((A.filter (i ∈ ·)).card:ℚ) < A.card := by linarith [bad i]
    exact_mod_cast h
  have low : A.Nonempty := by
    obtain ⟨i⟩ := ‹Nonempty n›
    exact card_pos.mp (by have := rare i;omega)
  have nontrivial : ∃ s ∈ A, s ≠ ∅ := by
    by_contra! h
    obtain ⟨s,hs⟩ := low
    exact ha (Subset.antisymm (fun _ g ↦ mem_singleton.mpr (h _ g))
      (singleton_subset_iff.mpr ((h _ hs) ▸ hs)))
  obtain ⟨s,hs,ne⟩ := nontrivial
  obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr ne
  obtain ⟨a,ga,ai,_⟩ := gen.2 s hs i hi
  let W (u) := value A G u + value A G (partner G u)
  have pos {u} (hu : u ∈ G) (hne : u ≠ ∅) : 0 < W u := by
    rcases partner_cases G u with ⟨hp,e⟩|⟨e,h⟩
    · exact e.pos gen uc rare rank thin hu hp
    obtain ⟨_,_,p⟩ := (cover rare u hu (min_three uc rare (gen.1 hu) hne)).resolve_right h
    have := ordinary_pos rank gen uc rare hu p
    unfold W
    rw [e]
    exact add_pos this this
  have weak (u) (hu : u ∈ G) : 0 ≤ W u := by
    by_cases he : u = ∅
    · rcases partner_cases G u with ⟨hp,h⟩|⟨e,_⟩
      · exact (h.pos gen uc rare rank thin hu hp).le
      unfold W
      rw [e,he]
      simp [value,net_empty]
    exact (pos hu he).le
  have hpos := sum_pos' weak ⟨a,ga,pos ga (nonempty_iff_ne_empty.mp ⟨_,ai⟩)⟩
  have rev := partner_inv gen uc rare rank thin
  have f : ∀ u ∈ G, partner G u ∈ G := fun _ g ↦ partner_in g
  have perm : (∑ u ∈ G, value A G (partner G u)) = ∑ u ∈ G, value A G u :=
    sum_nbij' _ _ f f rev rev fun _ _ ↦ rfl
  unfold W at hpos
  rw [sum_add_distrib,perm,total_zero] at hpos
  omega

end
end FranklTwin

#print axioms FranklTwin.matching
