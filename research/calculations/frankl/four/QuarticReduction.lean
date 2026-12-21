import PricePull
import BlockImage
import «class».Shapes
import aggregate.PriceBook
import cells.MixedBase

/-!
# Reduction to two finite inequalities

One certificate supplies a local price table on at most nine points.
The other gives a nonpositive score for traces on a single four-set.
-/
namespace FranklFour
open Finset UnionClosed FranklGraph
noncomputable section
open scoped Classical
variable {n : Type*} [DecidableEq n] {A G : Finset (Finset n)}
    {P : Finset n} {h : n → n}

theorem Setup.heavy_prices (cfg : Setup A G P h) (cert : High.AllConcrete) :
    HeavyPrices A G P := by
  intro p hp hl
  let _ : Nonempty n := ⟨p⟩
  obtain ⟨S,pet,_,canon⟩ := cfg.star hp hl
  obtain ⟨W,tab⟩ := High.prices_of_concrete cert sdiff_subset (High.star_marked cfg pet) canon
  refine ⟨High.payAt S W p,?_,?_⟩
  · intro s hs av
    rw [weight,if_pos hp,if_neg hl]
    exact High.per_input cfg pet tab hs av
  intro t ht B hb mp
  exact le_min (High.price_limit tab A p t) (High.output_limit cfg hp ht hb mp pet tab)

open FranklFiber in
theorem reduction [Nonempty n] (cert : High.AllConcrete)
    (score : ∀ {x : Finset n} {F : Finset (Finset n)} {l u d : Finset n},
      Valid x F l u d → balance x F l u d + adjustment x F l u d ≤ 0)
    (hne : A ≠ {∅}) (uc : IsUnionClosed A) (gen : Generates A G)
    (small : ∀ x ∈ G, x.card ≤ 4) :
    ∃ i, (1 / 2 : ℚ) * A.card ≤ (A.filter (i ∈ ·)).card := by
  apply four_half _ hne uc gen small
  intro F H J j cfg
  exact cfg.no_rare (cfg.heavy_prices cert) (fun _ up ↦ mixed_from_score cfg up score)

end
end FranklFour
#print axioms FranklFour.High.cap_mono
#print axioms FranklFour.High.star_marked
#print axioms FranklFour.High.star_eligible
#print axioms FranklFour.High.subordinate_sender
#print axioms FranklFour.High.prices_of_concrete
#print axioms FranklFour.High.per_input
#print axioms FranklFour.High.output_limit
#print axioms FranklFour.Setup.heavy_prices
#print axioms FranklFour.reduction
