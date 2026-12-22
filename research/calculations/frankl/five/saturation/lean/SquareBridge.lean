import SquareBlank
import SquareFree
import SquareChoices
import SquareRootLine
import SquareGlobal

/-! # Using a single tile for all outputs of each generator -/

namespace FranklSquare
open Finset UnionClosed FranklGraph FranklTransversal FranklFour FranklFive FranklFive.M
noncomputable section
open scoped Classical
variable {n : Type*} [DecidableEq n] {A G Y : Finset (Finset n)}
  {P x y z t s U D : Finset n} {h : n → n} {p q : n}
  {f : n → ℕ} {v : Tile} {l u i : ℕ} {w : n → Finset n → Finset n → ℚ}
  {α : Finset n → n → ℚ}

lemma Cell.all (d : Cell A G P h w x t v f) (ha : ∀ p ∈ x, α x p = v.weight (f p))
    (g : Good v) : (∑ p ∈ x, piece A G P w α x t p) ≤ 0 := by
  by_cases ny : (Rest (rows A x t)).Nonempty
  · by_cases nr : (roots x (rows A x t)).Nonempty
    · obtain ⟨_,r⟩ := d.pick_root ny nr
      exact d.root r ha g.1
    have e := not_nonempty_iff_eq_empty.mp nr
    have ep : priv G x = ∅ := Subset.antisymm (e ▸ d.valid.rare) (empty_subset _)
    have h0 : v.own = 0 := by rw [d.m.own,ep,code_zero]
    exact d.free e ha (g.2 h0)
  exact d.empty ny ha g.1

lemma impossible (c : Base A G P h) (cert : Choices) : False := by
  let _ : Inhabited Tile := ⟨⟨⟨0,0,0⟩,0,0,0⟩⟩
  choose! v f hv using (fun x (gx : x ∈ G) (ne : x.Nonempty) => c.select cert gx ne)
  obtain ⟨w,hw⟩ := c.flow
  let α := fun x p => ((v x).weight (f x p) : ℚ)
  have pos := pieces_positive c hw α (fun _ _ _ _ => Nat.cast_nonneg _)
  refine pos.not_ge (sum_nonpos fun x gx => sum_nonpos fun t ht => ?_)
  by_cases ne : x.Nonempty
  · obtain ⟨m,g⟩ := hv x gx ne
    have d : Cell A G P h w x t (v x) (f x) := ⟨c,hw,gx,ne,ht,m⟩
    exact d.all (α:=α) (fun _ _ => rfl) g
  rw [not_nonempty_iff_eq_empty.mp ne,sum_empty]

theorem by_choices [Nonempty n] (cert : Choices) (hne : A ≠ {∅}) (uc : IsUnionClosed A)
    (gen : Generates A G) (small : SizeBound G 5) (mult : Multiplicity G 5) :
    ∃ i, (1 / 2 : ℚ) * A.card ≤ (A.filter (i ∈ ·)).card :=
  five_half (fun _ _ _ _ c => impossible c cert) hne uc gen small mult

end
end FranklSquare
#print axioms FranklSquare.by_choices

