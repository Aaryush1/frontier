import PairMatch
import Canonical

/-!
# A test admitting arbitrary overlaps with a single exception on each side
-/
open Finset UnionClosed FranklGraph FranklLinear FranklResidual FranklWeights FranklOverlap
open scoped Classical
namespace FranklTwin
noncomputable section

variable {n : Type*} [DecidableEq n] {A G H : Finset (Finset n)}
variable {K U Y s t u v w x y z : Finset n} {a b c d i j : n}

/-- A local sufficient condition on one generator. Only one suitable neighbor is needed. -/
def localTest (G : Finset (Finset n)) (u : Finset n) : Prop :=
  (∀ v ∈ G, v ≠ u → 2 * #(u ∩ v) ≤ #u) ∨ (∃ v ∈ G, closeTo u v) ∨
  ∃ v ∈ G, v ≠ u ∧ #u < 2 * #(u ∩ v) ∧
    ((#(forced G u v) ≤ 2 * #(u \ v) ∧ 2 ≤ #(u \ v)) ∨ ∃ p ∈ u \ v, Light G p)

def Covers (G : Finset (Finset n)) :=
  ∀ u ∈ G, 3 ≤ #u → localTest G u

lemma local_cover (h : localTest G u) (rank : RankThree G) (thin : Thin G)
    (gen : Generates A G) (uc : IsUnionClosed A) (rare : Rare A)
    (hu : u ∈ G) (hc : 3 ≤ u.card) :
    (∃ W r, Plan G u W r) ∨ (∃ v ∈ G, closeTo u v) := by
  rcases h with small|twin|⟨v,hv,ne,large,other⟩
  · exact .inl ⟨_,_,unit_plan hc hu thin small⟩
  · exact .inr twin
  left
  have split := card_sdiff_add_card_inter u v
  rcases other with ⟨hk,hl⟩|⟨p,py,lp⟩
  · obtain ⟨X,arms⟩ := two_arms rank thin hu hv ne (by omega) hl
    obtain ⟨P,B,hmax⟩ := arms.trim (by omega) hk
    exact ⟨_,_,B.plan hu hv thin hl hmax⟩
  obtain ⟨X,arms⟩ := light_arms rank thin hu hv ne (by omega) lp py
  exact ⟨_,_,arms.light_plan hu hv thin (arms.two gen uc rare hu py) lp py⟩

lemma covers_of_flexible (h : Flexible G) : Covers G := by
  intro u hu hc
  by_cases small : ∀ v ∈ G, v ≠ u → 2 * #(u ∩ v) ≤ #u
  · exact .inl small
  push Not at small
  obtain ⟨v,hv,ne,g⟩ := small
  exact .inr (.inr ⟨v,hv,ne,g,h u hu hc v hv ne g⟩)

theorem half [Nonempty n] (ha : A ≠ {∅}) (uc : IsUnionClosed A)
    (gen : Generates A G) (rank : RankThree G) (thin : Thin G) (h : Covers G) :
    ∃ i : n, (1 / 2 : ℚ) * #A ≤ #{x ∈ A | i ∈ x} :=
  matching ha uc gen rank thin (fun rare u hu hc ↦
    local_cover (h u hu hc) rank thin gen uc rare hu hc)

theorem distinct [Nonempty n] (ha : A ≠ {∅}) (uc : IsUnionClosed A)
    (gen : Generates A G) (rank : RankThree G) (h : Covers (simple G)) :
    ∃ i : n, (1 / 2 : ℚ) * #A ≤ #{x ∈ A | i ∈ x} := by
  by_contra! bad
  have rare : Rare A := by
    intro i
    have q : 2*((A.filter (i ∈ ·)).card:ℚ) < A.card := by linarith [bad i]
    exact_mod_cast q
  obtain ⟨r,hr⟩ := half (image_exclude ha) (image_uc uc G) (image_generate gen)
    (image_rank rank) (image_thin rank) h
  have hf : 2 * (((A.image (reduce G)).filter (r ∈ ·)).card:ℚ) < (A.image (reduce G)).card :=
    by exact_mod_cast (image_rare gen rare r)
  linarith

end
end FranklTwin

#print axioms FranklTwin.covers_of_flexible
#print axioms FranklTwin.half
#print axioms FranklTwin.distinct
