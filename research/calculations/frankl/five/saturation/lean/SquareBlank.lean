import SquareCoarse
import SquareRootBoard

/-! # A cell consisting only of its top row -/

namespace FranklSquare
open Finset UnionClosed FranklGraph FranklTransversal FranklFour FranklFive FranklFive.M
noncomputable section
open scoped Classical
variable {n : Type*} [DecidableEq n] {A G Y : Finset (Finset n)}
  {P x y z t s U D : Finset n} {h : n → n} {p q : n}
  {f : n → ℕ} {v : Tile} {l u i : ℕ} {w : n → Finset n → Finset n → ℚ}
  {α : Finset n → n → ℚ}

variable (d : Cell A G P h w x t v f)
include d

lemma Cell.empty (ne : ¬(Rest (rows A x t)).Nonempty)
    (ha : ∀ p ∈ x, α x p = v.weight (f p)) (check : RootedChecked v) :
    (∑ p ∈ x, piece A G P w α x t p) ≤ 0 := by
  have e : Rest (rows A x t) = ∅ := not_nonempty_iff_eq_empty.mp ne
  have he : codes f (rows A x t) = ∅ := by simp [codes,e]
  have a : View (codes f (rows A x t)) 0 0 := by rw [he]; exact ⟨by simp,by simp⟩
  have h := d.score_rows a ha
  rw [he,sum_empty,add_zero] at h
  refine h.trans (sub_nonpos.mpr ?_)
  obtain ⟨plan,c⟩ := check
  rw [Tile.verify,Bool.and_eq_true,Tile.blank,decide_eq_true_eq] at c
  have bl : (v.start 0 : ℚ) ≤ v.total := by
    simp only [Tile.start,Nat.zero_and,beq_self_eq_true,if_true]
    exact_mod_cast c.1
  rw [start_sum,d.m.lab.points] at bl
  refine le_trans ?_ bl
  refine sum_le_sum fun p px => ?_
  have ns : ¬Seen A x t p := by
    rw [row_seen (d.xt px)]
    rintro ⟨y,hy,py⟩
    exact ne ⟨y,rest_mem.mpr ⟨hy,⟨p,py⟩⟩⟩
  have le := d.invisible a px ns
  simpa only [billAt,Nat.zero_and,bne_self_eq_false,Bool.false_eq_true,if_false,sub_zero] using le

end
end FranklSquare
#print axioms FranklSquare.Cell.empty

