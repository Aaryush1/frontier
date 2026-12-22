import SquareCatalog
import SquareFreeCert
import SquareBridge
import SquareProof00
import SquareProof01
import SquareProof02
import SquareProof03
import SquareProof04
import SquareProof05
import SquareProof06
import SquareProof07
import SquareProof08
import SquareProof09
import SquareProof10

/-!
# The union-closed sets conjecture for generator size and multiplicity at most five

No restrictions on the family size or the size of the union are made.
Both bounds are imposed only on a generating subfamily.
-/

namespace FranklSquare
open Finset UnionClosed FranklGraph FranklFive

theorem checked {v : Tile} (e : Listed v) : Good v := by
  cases e with
  | tile0 => exact ⟨⟨_,RootNum.check0⟩,fun _ => Num.checked0⟩
  | tile1 => exact ⟨⟨_,RootNum.check1⟩,fun _ => Num.checked1⟩
  | tile2 => exact ⟨⟨_,RootNum.check2⟩,fun _ => Num.checked2⟩
  | tile3 => exact ⟨⟨_,RootNum.check3⟩,fun _ => Num.checked3⟩
  | tile4 => exact ⟨⟨_,RootNum.check4⟩,fun _ => Num.checked4⟩
  | tile5 => exact ⟨⟨_,RootNum.check5⟩,fun _ => Num.checked5⟩
  | tile6 => exact ⟨⟨_,RootNum.check6⟩,fun _ => Num.checked6⟩
  | tile7 => exact ⟨⟨_,RootNum.check7⟩,fun _ => Num.checked7⟩
  | tile8 => exact ⟨⟨_,RootNum.check8⟩,fun _ => Num.checked8⟩
  | tile9 => exact ⟨⟨_,RootNum.check9⟩,fun _ => Num.checked9⟩
  | tile10 => exact ⟨⟨_,RootNum.check10⟩,fun _ => Num.checked10⟩
  | tile11 => exact ⟨⟨_,RootNum.check11⟩,fun _ => Num.checked11⟩
  | tile12 => exact ⟨⟨_,RootNum.check12⟩,fun _ => Num.checked12⟩
  | tile13 => exact ⟨⟨_,RootNum.check13⟩,fun _ => Num.checked13⟩
  | tile14 => exact ⟨⟨_,RootNum.check14⟩,fun _ => Num.checked14⟩
  | tile15 => exact ⟨⟨_,RootNum.check15⟩,fun _ => Num.checked15⟩
  | tile16 => exact ⟨⟨_,RootNum.check16⟩,fun _ => Num.checked16⟩
  | tile17 => exact ⟨⟨_,RootNum.check17⟩,fun _ => Num.checked17⟩
  | tile18 => exact ⟨⟨_,RootNum.check18⟩,fun _ => Num.checked18⟩
  | tile19 => exact ⟨⟨_,RootNum.check19⟩,fun _ => Num.checked19⟩
  | tile20 => exact ⟨⟨_,RootNum.check20⟩,fun _ => Num.checked20⟩
  | tile21 => exact ⟨⟨_,RootNum.check21⟩,fun _ => Num.checked21⟩
  | tile22 => exact ⟨⟨_,RootNum.check22⟩,fun _ => Num.checked22⟩
  | tile23 => exact ⟨⟨_,RootNum.check23⟩,by intro h; contradiction⟩
  | tile24 => exact ⟨⟨_,RootNum.check24⟩,by intro h; contradiction⟩
  | tile25 => exact ⟨⟨_,RootNum.check25⟩,by intro h; contradiction⟩
  | tile26 => exact ⟨⟨_,RootNum.check26⟩,by intro h; contradiction⟩
  | tile27 => exact ⟨⟨_,RootNum.check27⟩,by intro h; contradiction⟩
  | tile28 => exact ⟨⟨_,RootNum.check28⟩,by intro h; contradiction⟩
  | tile29 => exact ⟨⟨_,RootNum.check29⟩,by intro h; contradiction⟩
  | tile30 => exact ⟨⟨_,RootNum.check30⟩,by intro h; contradiction⟩
  | tile31 => exact ⟨⟨_,RootNum.check31⟩,by intro h; contradiction⟩
  | tile32 => exact ⟨⟨_,RootNum.check32⟩,by intro h; contradiction⟩
  | tile33 => exact ⟨⟨_,RootNum.check33⟩,by intro h; contradiction⟩
  | tile34 => exact ⟨⟨_,RootNum.check34⟩,by intro h; contradiction⟩
  | tile35 => exact ⟨⟨_,RootNum.check35⟩,by intro h; contradiction⟩

theorem choices : Choices := by
  intro s b a hs hb ha hf
  obtain ⟨u,hu⟩ := covers s b a hs hb ha hf
  exact ⟨u,checked hu⟩

theorem five_five_half {n : Type*} [DecidableEq n] [Nonempty n]
    {A G : Finset (Finset n)} (hne : A ≠ {∅}) (uc : IsUnionClosed A)
    (gen : Generates A G) (small : SizeBound G 5) (mult : Multiplicity G 5) :
    ∃ i, (1 / 2 : ℚ) * A.card ≤ (A.filter (i ∈ ·)).card :=
  by_choices choices hne uc gen small mult

end FranklSquare
#print axioms FranklSquare.five_five_half
