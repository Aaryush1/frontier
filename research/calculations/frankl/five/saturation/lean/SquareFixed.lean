import SquarePrices

/-! # Exact input and support information at a fully determined leaf -/

namespace FranklSquare
open Finset UnionClosed FranklGraph FranklTransversal FranklFour FranklFive FranklFive.M
noncomputable section
open scoped Classical
variable {n : Type*} [DecidableEq n] {A G Y : Finset (Finset n)}
  {P x y z t s U D : Finset n} {h : n → n} {p q : n}
  {f : n → ℕ} {v : Tile} {l u i : ℕ} {w : n → Finset n → Finset n → ℚ}
  {α : Finset n → n → ℚ}

lemma full_rows {s : Shape} {H : Finset ℕ} (b : Board s H) (a : View H l l) (g : ℕ → ℕ) :
    (plus (bit s.d) (fun y => if l.testBit y then g y else 0) : ℚ) = ∑ y ∈ H, (g y : ℚ) := by
  have e : (range (bit s.d)).filter (fun y => l.testBit y = true) = H := by
    ext y
    rw [mem_filter]
    exact ⟨fun h => a.yes _ h.2,fun h => ⟨mem_range.mpr (b.limit _ h),a.maybe _ h⟩⟩
  rw [plus_eq,←sum_filter,e,Nat.cast_sum]

variable (d : Cell A G P h w x t v f)
include d

lemma Cell.exact_top (a : View (codes f (rows A x t)) l l) (px : p ∈ x) :
    l.testBit (bit (f p)) = true ↔ t.erase p ∈ A := by
  rw [←row_top px d.ht,←code_singleton]
  constructor
  · intro e
    exact (rest_mem.mp (d.m.lab.known_mem d.valid a (singleton_subset_iff.mpr px) e)).1
  exact fun e => a.maybe _ (code_row (rest_mem.mpr ⟨e,singleton_nonempty p⟩) _)

lemma Cell.exact_seen (a : View (codes f (rows A x t)) l l) (px : p ∈ x) :
    l &&& v.s.axis (f p) ≠ 0 ↔ Seen A x t p := by
  rw [row_seen (d.xt px)]
  refine ⟨d.m.lab.visited d.valid a px,?_⟩
  rintro ⟨y,hy,py⟩
  apply test_ne_zero (i:=code f y)
  rw [Nat.testBit_and,Bool.and_eq_true,Shape.axis_iff]
  exact ⟨a.maybe _ (code_row (rest_mem.mpr ⟨hy,⟨p,py⟩⟩) _),
    d.m.lab.row_lt (row_sub hy),code_test.mpr ⟨p,py,rfl⟩⟩

lemma Cell.exact_hit (a : View (codes f (rows A x t)) l l) (px : p ∈ x) (qx : q ∈ x) :
    v.hits l (f p) (f q) = true ↔ Hit (rows A x t) p q := by
  rw [Tile.hits,someIdx_iff]
  constructor
  · rintro ⟨j,_,hj⟩
    simp only [Bool.and_eq_true,eligible,bne_iff_ne] at hj
    obtain ⟨y,hy,rfl⟩ := d.m.lab.known d.valid a hj.1.1
    have sy := rest_sub d.valid hy
    have py := (d.m.lab.inj.at_point sy px).mp hj.1.2.1.1
    exact ⟨y,(rest_mem.mp hy).1,⟨py,mt (d.m.lab.bit_row px sy).mpr hj.1.2.1.2,
      d.m.lab.covers d.valid a hy py hj.1.2.2⟩,(d.m.lab.inj.at_point sy qx).mp hj.2⟩
  rintro ⟨y,hy,hi,qy⟩
  have sy := row_sub hy
  have hr := rest_mem.mpr (show y ∈ rows A x t ∧ y.Nonempty from ⟨hy,⟨p,hi.1⟩⟩)
  refine ⟨code f y,mem_range.mpr (d.m.lab.row_lt sy),?_⟩
  simp only [Bool.and_eq_true,eligible,bne_iff_ne,d.m.lab.inj.at_point sy px,
    d.m.lab.inj.at_point sy qx,ne_eq,d.m.lab.bit_row px sy]
  exact ⟨⟨a.maybe _ (code_row hr _),⟨hi.1,hi.2.1⟩,d.m.lab.unblocked d.valid a hr hi⟩,qy⟩

lemma Cell.exact_touch (a : View (codes f (rows A x t)) l l) (qx : q ∈ x)
    (e : v.touched l (f q) = true) : ∃ p ∈ x, Hit (rows A x t) p q := by
  rw [Tile.touched,someIdx_iff] at e
  obtain ⟨i,hi,ei⟩ := e
  obtain ⟨p,px,rfl⟩ := d.m.lab.onto (mem_range.mp hi)
  exact ⟨p,px,(d.exact_hit a px qx).mp ei⟩

lemma Cell.exact_optional (a : View (codes f (rows A x t)) l l) (qx : q ∈ x)
    (e : v.optional l (f q) = true) : Token A G t q := by
  rw [Tile.optional,Bool.and_eq_true,Bool.not_eq_true'] at e
  obtain ⟨p,_,hi⟩ := d.exact_touch a qx e.1
  exact hit_token d.base d.ht hi (fun h => Bool.eq_false_iff.mp e.2 ((d.exact_hit a qx qx).mpr h))

lemma Cell.exact_high (a : View (codes f (rows A x t)) l l) (qx : q ∈ x) :
    (fans A G t q).card ≤ v.high l (f q) := by
  rw [Tile.high]
  split
  · rename_i e
    obtain ⟨p,_,hi⟩ := d.exact_touch a qx e
    rw [fan_lost d.base (hit_lost d.ht hi)]
    obtain ⟨_,hs⟩ := hit_source d.ht hi
    exact fan_four d.base d.atop hs
  rw [d.m.mult_eq qx]
  exact d.fan_high q

lemma Cell.exact_low (a : View (codes f (rows A x t)) l l) (px : p ∈ x)
    (nr : roots x (rows A x t) = ∅) (src : Source A t p) :
    v.low l (f p) ≤ (fans A G t p).card := by
  rw [Tile.low]
  split
  · exact d.fan_low px nr src
  exact d.other a px nr src (Bool.eq_false_iff.mpr ‹_›)

end
end FranklSquare
#print axioms FranklSquare.Cell.exact_optional
#print axioms FranklSquare.Cell.exact_high

