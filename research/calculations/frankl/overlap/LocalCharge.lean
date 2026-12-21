import Credit
/-!
# What a partly covered generator can pay
-/
open Finset UnionClosed FranklGraph FranklLinear FranklResidual FranklWeights
open scoped Classical
namespace FranklOverlap
noncomputable section

variable {n : Type*} [DecidableEq n] {A G : Finset (Finset n)}
variable {s t u v x y : Finset n} {W : Weights n} {b : ℕ}


def funded (G : Finset (Finset n)) (u : Finset n) (W : Weights n) (b : ℕ)
    (s : Finset n) :=
  b < mass W u (u \ s) ∧ (u ∩ s).Nonempty ∧ (b ≤ mass W u (u ∩ s) ∨ Clean G u s)

def box (G : Finset (Finset n)) (u : Finset n) (W : Weights n) (b : ℕ)
    (s : Finset n) := if funded G u W b s then 1 else 0

def emptyFee (G : Finset (Finset n)) (u s : Finset n) :=
  if u ∩ s = ∅ ∧ ¬ Clean G u s then 1 else 0

lemma Plan.basic (p : Plan G u W b) (gen : Generates A G) (hs : s ∈ A) (c : Clean G u s) :
    b*box G u W b s ≤ revenue W G u s := by
  rw [box]
  split
  next h =>
    obtain ⟨big,hp,_⟩ := h
    have he : (u \ s).Nonempty := by
      by_contra hn
      rw [not_nonempty_iff_eq_empty.mp hn] at big
      simp [mass] at big
    rw [revenue,if_pos ⟨c,he⟩,mul_one]
    have hm := p.low gen hs hp
    rw [multiplier]
    split
    · exact hm
    next h =>
      have eh := split_mass W u s
      have := p.room
      by_contra! bad
      exact h (p.big_fresh c (by omega))
  simp

lemma Plan.earn (p : Plan G u W b) (gen : Generates A G) (hs : s ∈ A) (rank : RankThree G) (hu : u ∈ G)
    (c : Clean G u s) :
    (mass W u u-b)*credit G u s + b*box G u W b s ≤ revenue W G u s := by
  rcases Nat.eq_zero_or_pos (credit G u s) with he | he
  · rw [he,mul_zero,zero_add]
    exact p.basic gen hs c
  obtain ⟨hr,hh,heq,hf⟩ := p.credit_data rank hu he
  have hm := split_mass W u s
  have ht := p.room
  rw [revenue,if_pos ⟨c,hr⟩,multiplier]
  by_cases hb : b < mass W u (u \ s)
  · have hc : credit G u s = 1 := heq.resolve_right (by omega)
    rw [if_pos (hf hb),hc,box]
    split <;> omega
  rw [box,if_neg (show ¬ funded G u W b s from fun h ↦ hb h.1)]
  rcases heq with heq|⟨heq,_,ha⟩
  · rw [heq]
    split <;> omega
  rw [if_pos ha,heq]
  omega

lemma Plan.spend (p : Plan G u W b) (gen : Generates A G) (hs : s ∈ A) (c : ¬ Clean G u s) :
    deficit W G u s + b*box G u W b s ≤
      (mass W u u-b)*debt G u s + b*emptyFee G u s := by
  have hm := split_mass W u s
  have ht := p.room
  rw [deficit,if_neg c,debt,if_neg c,emptyFee,box]
  split
  next h =>
    obtain ⟨_,_,h|h⟩ := h
    · split <;> omega
    exact (c h).elim
  split
  · omega
  next he =>
    have hp : (u ∩ s).Nonempty := nonempty_iff_ne_empty.mpr (fun e ↦ he ⟨e,c⟩)
    have := p.low gen hs hp
    omega

lemma Plan.charge (p : Plan G u W b) (gen : Generates A G) (rank : RankThree G) (hu : u ∈ G) (s : Finset n) (hs : s ∈ A) :
    mass W u (u \ s) + (mass W u u-b)*credit G u s + b*box G u W b s ≤
      score W G u s + (mass W u u-b)*debt G u s + b*emptyFee G u s := by
  have h := score_bound W G u s
  by_cases c : Clean G u s
  · rw [deficit,if_pos c] at h
    have := p.earn gen hs rank hu c
    omega
  rw [credit,if_neg c]
  have := p.spend gen hs c
  omega

end
end FranklOverlap
