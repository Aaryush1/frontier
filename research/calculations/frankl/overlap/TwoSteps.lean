import LocalCharge

/-!
# Recover an empty trace from a row with a funded partial trace
-/

open Finset UnionClosed FranklGraph FranklLinear FranklResidual FranklWeights
open scoped Classical
namespace FranklOverlap
noncomputable section

variable {n : Type*} [DecidableEq n] {A G : Finset (Finset n)}
variable {s t u v x y : Finset n} {W : Weights n} {b : ℕ}


lemma Parent.outside (h : FranklResidual.Parent s v u) :
    (s ∪ v) \ u = s \ u := by
  ext i
  simp only [mem_sdiff,mem_union]
  constructor
  · rintro ⟨h1|h1,h2⟩
    · exact ⟨h1,h2⟩
    exact ⟨by by_contra hh; exact h2 (h.sub (mem_sdiff.mpr ⟨h1,hh⟩)),h2⟩
  exact fun h ↦ ⟨.inl h.1,h.2⟩

lemma Plan.step (p : Plan G u W b) (h : Parent s v u)
    (hv : v ∈ G) (hs : mass W u (u ∩ s) < b) :
    b < mass W u (u \ (s ∪ v)) ∧
    (u ∩ (s ∪ v)).Nonempty ∧
    mass W u (u ∩ s) + mass W u (v \ s) = mass W u (u ∩ (s ∪ v)) := by
  have he : (u ∩ s) ∪ (v \ s) = u ∩ (s ∪ v) := by
    ext i
    simp only [mem_sdiff,mem_union,mem_inter]
    constructor
    · rintro (⟨g,k⟩|⟨g,k⟩)
      · exact ⟨g,.inl k⟩
      exact ⟨h.sub (mem_sdiff.mpr ⟨g,k⟩),.inr g⟩
    rintro ⟨g,k⟩
    tauto
  have e : mass W u (u ∩ s) + mass W u (v \ s) = mass W u (u ∩ (s ∪ v)) := by
    unfold mass
    rw [←sum_union,he]
    exact disjoint_left.mpr fun _ h k ↦ (mem_sdiff.mp k).2 (mem_inter.mp h).2
  have little := p.extra v hv h.ne
  have le := below W u (subset_inter h.sub (show v \ s ⊆ v from sdiff_subset))
  have total := split_mass W u (s ∪ v)
  refine ⟨by omega,?_,e⟩
  rw [←he]
  exact h.1.mono subset_union_right

lemma Plan.move (p : Plan G u W b) (gen : Generates A G) (uc : IsUnionClosed A)
    (hs : s ∈ A) (he : u ∩ s = ∅) (hd : ¬ Clean G u s) :
    ∃ t ∈ A, funded G u W b t ∧ t \ u = s := by
  have hz : mass W u (u ∩ s) = 0 := by simp [he,mass]
  have ht : s \ u = s := sdiff_eq_self_of_disjoint (by
    apply disjoint_left.mpr
    intro i hi hu
    exact notMem_empty i (he ▸ mem_inter.mpr (show i ∈ u ∧ i ∈ s from ⟨hu,hi⟩)))
  obtain ⟨v,hv,h⟩ := not_not.mp hd
  obtain ⟨h1,h2,_⟩ := p.step h hv (by rw [hz];exact p.pos)
  have h4 := (Parent.outside h).trans ht
  have hm := uc _ hs _ (gen.1 hv)
  let E := A.filter fun t ↦ t \ u = s ∧ b < mass W u (u \ t) ∧ (u ∩ t).Nonempty
  obtain ⟨t,ht,hmin⟩ := exists_min_image E (height u)
    ⟨s ∪ v,mem_filter.mpr ⟨hm,h4,h1,h2⟩⟩
  obtain ⟨ht,hout,hlarge,hpos⟩ := mem_filter.mp ht
  refine ⟨t,ht,⟨hlarge,hpos,?_⟩,hout⟩
  by_contra! bad
  obtain ⟨y,hy,k⟩ := not_not.mp bad.2
  obtain ⟨kl,kp,_⟩ := p.step k hy bad.1
  have hlt : u \ (t ∪ y) ⊂ u \ t := by
    refine ⟨by intro j hj;simp at hj ⊢;tauto,?_⟩
    obtain ⟨i,hi⟩ := k.1
    exact fun h ↦ (mem_sdiff.mp (h (k.2.1 hi))).2 (mem_union_right _ (mem_sdiff.mp hi).1)
  have hky : t ∪ y ∈ E := mem_filter.mpr ⟨uc _ ht _ (gen.1 hy),
    (Parent.outside k).trans hout,kl,kp⟩
  exact not_le_of_gt (card_lt_card hlt) (hmin _ hky)

lemma Plan.toggle (p : Plan G u W b) (gen : Generates A G) (uc : IsUnionClosed A) :
    (∑ s ∈ A, emptyFee G u s) ≤ ∑ s ∈ A, box G u W b s := by
  let T := A.filter fun s ↦ u ∩ s = ∅ ∧ ¬ Clean G u s
  let L := A.filter (funded G u W b)
  have sizes : (∑ s ∈ A, emptyFee G u s) = T.card := by simp [emptyFee,T]
  have sizes' : (∑ s ∈ A, box G u W b s) = L.card := by simp [box,L]
  rw [sizes,sizes']
  have hh : T ⊆ L.image (· \ u) := by
    intro s hs
    obtain ⟨hs,he,hc⟩ := mem_filter.mp hs
    obtain ⟨t,ht,hf,hg⟩ := p.move gen uc hs he hc
    exact mem_image.mpr ⟨_,mem_filter.mpr ⟨ht,hf⟩,hg⟩
  exact (card_le_card hh).trans card_image_le

lemma Plan.loss (p : Plan G u W b) (gen : Generates A G) (rank : RankThree G)
    (uc : IsUnionClosed A) (rare : Rare A) (hu : u ∈ G) :
    (∑ s ∈ A, credit G u s) < ∑ s ∈ A, debt G u s := by
  have hc := sum_le_sum (s:=A) (fun s hs ↦ p.charge gen rank hu s hs)
  simp only [sum_add_distrib,←mul_sum] at hc
  have ht := p.score_lt gen uc rare hu
  have hf := Nat.mul_le_mul_left b (p.toggle gen uc)
  by_contra! h
  have := Nat.mul_le_mul_left (mass W u u-b) h
  omega

end
end FranklOverlap

#print axioms FranklOverlap.Plan.loss
