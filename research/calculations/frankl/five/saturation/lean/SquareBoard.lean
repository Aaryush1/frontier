import SquareRun

/-! # Abstract soundness of the rootless certificates -/

namespace FranklSquare
open FranklFive.M

structure Claim (v : Tile) (H : Finset ℕ) (Q : Prop) : Prop where
  board : Board v.s H
  empty : EmptyCommon v.s H
  adm : ∀ y ∈ H, v.s.compat y = true
  test : ∀ l u, View H l u → ∀ b, v.test b l u = true → Q
  exact : ∀ l u, View H l u → ∀ a, v.close l u a = true → Q

variable {v : Tile} {H : Finset ℕ} {Q : Prop} {l u : ℕ}

lemma Claim.leaf (c : Claim v H Q) (tree : ℕ) (a : View H l u)
    (pass : v.leaf tree l u = true) : Q := by
  rw [Tile.leaf] at pass
  split at pass
  · exact c.test _ _ a _ pass
  split at pass
  · exact c.test _ _ a _ pass
  split at pass
  · rw [a.free c.board c.empty] at pass
    contradiction
  exact c.exact _ _ a _ pass

lemma Claim.by_run (c : Claim v H Q)
    (fuel tree : ℕ) (a : View H l u) (pass : v.run fuel tree l u = true) : Q := by
  induction fuel generalizing l u tree with
  | zero => simp [Tile.run] at pass
  | succ fuel ih =>
    rw [Tile.run] at pass
    split at pass
    · exact c.leaf _ a pass
    rw [Bool.and_eq_true] at pass
    by_cases h : splitY tree ∈ H
    · exact ih _ (View.grow c.board a h) pass.1
    exact ih _ (a.shrink h) pass.2

def RootlessChecked (v : Tile) : Prop :=
  ∀ {H : Finset ℕ} {Q : Prop}, Claim v H Q → Q

end FranklSquare
#print axioms FranklSquare.Claim.by_run
