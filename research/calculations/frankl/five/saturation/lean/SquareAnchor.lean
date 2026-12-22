import SquareFixed

/-! # Coordinating divisors of lost points through one sender -/

namespace FranklSquare
open Finset UnionClosed FranklGraph FranklTransversal FranklFour FranklFive FranklFive.M
noncomputable section
open scoped Classical
variable {n : Type*} [DecidableEq n] {A G Y : Finset (Finset n)}
  {P x y z t s U D : Finset n} {h : n → n} {p q : n}
  {f : n → ℕ} {v : Tile} {l u i : ℕ} {w : n → Finset n → Finset n → ℚ}
  {α : Finset n → n → ℚ}

variable {j k : ℕ}

structure Joint (A G : Finset (Finset n)) (x t : Finset n) (v : Tile)
    (f : n → ℕ) (l j k : ℕ) : Prop where
  lo : 2 ≤ k
  hi : k ≤ 4
  eq : ∀ p ∈ x, v.chain l j (f p) = true → (fans A G t p).card = k

lemma Joint.bound (r : Joint A G x t v f l j k) (i : ℕ) :
    2 ≤ v.divider l j k i ∧ v.divider l j k i ≤ 5 := by
  have lo := r.lo
  have hi := r.hi
  unfold Tile.divider Tile.high Tile.low Tile.mult
  split_ifs <;> omega

lemma Joint.frac (r : Joint A G x t v f l j k) (i : ℕ) :
    ((60 / v.divider l j k i : ℕ) : ℚ) = 60 / (v.divider l j k i : ℚ) := by
  obtain ⟨lo,hi⟩ := r.bound i
  generalize v.divider l j k i = u at *
  interval_cases u <;> norm_num

variable (d : Cell A G P h w x t v f)
include d

lemma Cell.pick (a : View (codes f (rows A x t)) l l)
    (nr : roots x (rows A x t) = ∅) (ok : v.close l l j = true) :
    ∃ k, Joint A G x t v f l j k ∧ v.fixedTest l j k = true := by
  simp only [Tile.close,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true'] at ok
  by_cases e : ∃ q ∈ x, v.chain l j (f q) = true
  · obtain ⟨q,qx,e⟩ := e
    rw [Tile.chain,Bool.and_eq_true,decide_eq_true_eq] at e
    obtain ⟨p,px,rfl⟩ := d.m.lab.onto e.1
    have hi := (d.exact_hit a px qx).mp e.2
    have src := hit_source d.ht hi
    have lo := d.fan_low px nr (.inl src)
    have up : (fans A G t p).card ≤ 4 := by
      obtain ⟨_,hs⟩ := src
      exact fan_four d.base d.atop hs
    refine ⟨_,⟨lo,up,?_⟩,?_⟩
    · intro r rx he
      rw [Tile.chain,Bool.and_eq_true] at he
      exact congrArg Finset.card (fan_lost d.base (hit_lost d.ht ((d.exact_hit a px rx).mp he.2)))
    by_cases hc : (fans A G t p).card = 2
    · rw [hc]
      exact ok.1.1.2.resolve_left fun na => (by have := d.other a px nr (.inl src) na; omega)
    rcases (show (fans A G t p).card = 3 ∨ (fans A G t p).card = 4 by omega) with h3|h4
    · rw [h3];exact ok.1.2
    rw [h4];exact ok.2
  exact ⟨3,⟨by decide,by decide,fun p px he => (e ⟨p,px,he⟩).elim⟩,ok.1.2⟩

lemma Cell.link_high (a : View (codes f (rows A x t)) l l)
    (r : Joint A G x t v f l j k) (px : p ∈ x)
    (neg : v.receive l (f p) ≤ v.lock l (f p)) :
    (fans A G t p).card ≤ v.divider l j k (f p) := by
  rw [Tile.divider]
  split
  · exact (r.eq _ px ‹_›).le
  exact d.exact_high a px

lemma Cell.link_low (a : View (codes f (rows A x t)) l l)
    (nr : roots x (rows A x t) = ∅) (r : Joint A G x t v f l j k) (px : p ∈ x)
    (pos : v.lock l (f p) < v.receive l (f p)) (src : Source A t p) :
    v.divider l j k (f p) ≤ (fans A G t p).card := by
  rw [Tile.divider]
  split
  · exact (r.eq _ px ‹_›).ge
  rw [if_neg pos.not_ge]
  exact d.exact_low a px nr src

end
end FranklSquare
#print axioms FranklSquare.Cell.pick
#print axioms FranklSquare.Joint.frac

