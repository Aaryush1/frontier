import PairBalance

/-!
# Two generators differing at exactly one point on either side
-/
open Finset UnionClosed FranklGraph FranklLinear FranklResidual FranklWeights FranklOverlap
open scoped Classical
namespace FranklTwin
noncomputable section

variable {n : Type*} [DecidableEq n] {A G H : Finset (Finset n)}
variable {K U Y s t u v w x y z : Finset n} {a b c d i j : n}

structure Pair (G : Finset (Finset n)) (K : Finset n) (a b : n) : Prop where
  rank : RankThree G
  thin : Thin G
  left : insert a K ∈ G
  right : insert b K ∈ G
  la : a ∉ K
  rb : b ∉ K
  ne : a ≠ b

def others (G : Finset (Finset n)) (K : Finset n) (a b : n) :=
  rest G (insert a K) (insert b K)

def arm (G : Finset (Finset n)) (K : Finset n) (a b : n) (s : Finset n) :=
  net G (others G K a b) (insert a K) s

def coreScore (K s : Finset n) : ℤ :=
  if K ⊆ s then 2 else if (K \ s).card = 1 then 0 else -2

def combined (G : Finset (Finset n)) (K : Finset n) (a b : n) (s : Finset n) :=
  coreScore K s + arm G K a b s + arm G K b a s

lemma others_iff :
    z ∈ others G K a b ↔ z ∈ G ∧ z ≠ insert a K ∧ z ≠ insert b K := rest_iff

lemma others_swap (G : Finset (Finset n)) (K : Finset n) (a b : n) :
    others G K a b = others G K b a := swap_rest _ _ _

lemma Pair.symm (h : Pair G K a b) : Pair G K b a :=
  ⟨h.rank,h.thin,h.right,h.left,h.rb,h.la,h.ne.symm⟩

lemma Pair.diff (h : Pair G K a b) : insert a K ≠ insert b K := by
  intro e
  have g : a ∈ insert b K := e ▸ mem_insert_self a K
  exact h.la ((mem_insert.mp g).resolve_left h.ne)

lemma Pair.core_inter (h : Pair G K a b) (hz : z ∈ others G K a b) :
    (K ∩ z).card ≤ 1 := by
  obtain ⟨g,f,d⟩ := others_iff.mp hz
  exact (card_le_card (inter_subset_inter
    (subset_inter (subset_insert _ _) (subset_insert _ _)) (Subset.refl _))).trans
      (h.thin _ h.left _ h.right _ g h.diff f.symm d.symm)

lemma Pair.unique (h : Pair G K a b) (hi : i ∈ K)
    (hy : y ∈ others G K a b) (hz : z ∈ others G K a b)
    (iy : i ∈ y) (iz : i ∈ z) : y = z := by
  obtain ⟨gy,ny,ny'⟩ := others_iff.mp hy
  obtain ⟨gz,nz,nz'⟩ := others_iff.mp hz
  by_contra e
  have sub : ({y,z,insert a K,insert b K} : Finset (Finset n)) ⊆ G.filter (i ∈ ·) := by
    simp [insert_subset_iff,gy,gz,h.left,h.right,iy,iz,hi]
  have ll := (card_le_card sub).trans (h.rank i)
  simp [ny,ny',nz,nz',e,h.diff] at ll

lemma Pair.two (h : Pair G K a b) :
    #((others G K a b).filter (a ∈ ·)) ≤ 2 := by
  let T := (others G K a b).filter (a ∈ ·)
  have sub : insert (insert a K) T ⊆ G.filter (a ∈ ·) := by
    refine insert_subset (mem_filter.mpr ⟨h.left,mem_insert_self _ _⟩) ?_
    intro z hz
    obtain ⟨he,f⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨(others_iff.mp he).1,f⟩
  have q := (card_le_card sub).trans (h.rank a)
  have t : insert a K ∉ T := by simp [T,others_iff]
  rw [card_insert_of_notMem t] at q
  change #T ≤ 2
  omega

lemma Pair.rewrite (h : Pair G K a b) (s : Finset n) :
    combined G K a b s = coreScore K s + net G G (insert a K) s + net G G (insert b K) s := by
  unfold combined arm
  rw [add_assoc,add_assoc,external h.left h.right h.diff,others_swap G K b a]
  rfl

end
end FranklTwin
