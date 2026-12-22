import SquareRole
import SquareSample
import SquareCharge

/-!
# Data of a labeled cell and bounds from its input rows
-/

namespace FranklSquare
open Finset UnionClosed FranklGraph FranklTransversal FranklFour FranklFive FranklFive.M
noncomputable section
open scoped Classical
variable {n : Type*} [DecidableEq n] {A G Y : Finset (Finset n)}
  {P x y z t s : Finset n} {h : n → n} {p q : n}
  {f : n → ℕ} {v : Tile} {l u : ℕ} {w : n → Finset n → Finset n → ℚ}

structure Cell (A G : Finset (Finset n)) (P : Finset n) (h : n → n)
    (w : n → Finset n → Finset n → ℚ) (x t : Finset n) (v : Tile) (f : n → ℕ) : Prop where
  base : Base A G P h
  flow : Flow A G P w
  gx : x ∈ G
  ne : x.Nonempty
  ht : t ∈ outputs A x
  m : Match v G P x h f

variable (d : Cell A G P h w x t v f)
include d

lemma Cell.valid : Valid x (rows A x t) (x \ P) (priv G x) h := d.base.valid d.gx d.ne d.ht
lemma Cell.xt : x ⊆ t := (outputs_mem.mp d.ht).2
lemma Cell.atop : t ∈ A := (outputs_mem.mp d.ht).1

lemma Cell.minor (hp : p ∉ P) : charge A w t p ≤ (Inputs A p t).card * (240:ℚ) := by
  by_cases e : (Inputs A p t).Nonempty
  · obtain ⟨s,hs⟩ := e
    obtain ⟨hb,hp'⟩ := input_sender (act_of_point d.atop (mem_filter.mp hs).2.2.2.1) hs
    refine (d.flow.minor t d.atop _ hb p hp' hp).trans ?_
    have h0 : price G P p / 2 ≤ 120 := by rw [price,if_neg hp]; split <;> norm_num
    refine le_trans (mul_le_mul_of_nonneg_right h0 (by split <;> positivity)) ?_
    split
    · have hle := min_le_left (Inputs A p t).card
        (Minor.cap 4 (senders A t (Lost A t p)).card)
      have hc : (↑(min (Inputs A p t).card
        (Minor.cap 4 (senders A t (Lost A t p)).card)) : ℚ) ≤ (Inputs A p t).card := by
        exact_mod_cast hle
      linarith only [hc]
    exact le_of_eq (by ring)
  rw [charge,not_nonempty_iff_eq_empty.mp e,sum_empty,card_empty,Nat.cast_zero,zero_mul]

lemma Cell.input (px : p ∈ x) (hs : s ∈ Inputs A p t) :
    t \ s ∈ Rest (rows A x t) ∧ InputAt (rows A x t) p (t \ s) := by
  have he := inputs_in_cell d.base.uc (d.base.gen.1 d.gx) d.xt px hs
  have hi := (row_input px he d.ht).mpr (mem_filter.mp hs).2
  exact ⟨rest_mem.mpr ⟨row_mem he,⟨p,hi.1⟩⟩,hi⟩

lemma Cell.offer (px : p ∈ x) (hs : s ∈ Inputs A p t) :
    (if p ∈ P then w p s t else 240) ≤ 2 * (v.offer (code f (t \ s)) (f p) : ℚ) := by
  have hsub := rest_sub d.valid (d.input px hs).1
  simp only [Tile.offer,Tile.nominal,d.m.low px,d.m.fast px,Bool.and_eq_true]
  by_cases hp : p ∈ P
  · rw [if_pos hp,if_neg (not_not.mpr hp)]
    by_cases sp : Short G P p
    · obtain ⟨z,gz,cz,we⟩ := d.flow.short p sp
      rw [we,if_pos sp]
      by_cases sub : t ⊆ s ∪ z
      · have le : t \ s ⊆ z := by
          intro r hr
          exact (mem_union.mp (sub (mem_sdiff.mp hr).1)).resolve_left (mem_sdiff.mp hr).2
        rw [if_pos sub,if_pos ⟨sp,d.m.fits d.base d.gx gz cz hsub le⟩]
        norm_num
      rw [if_neg sub]
      split <;> norm_num
    rw [d.flow.high p hp sp,if_neg sp,if_neg (fun e => sp e.1)]
    norm_num
  rw [if_neg hp,if_pos hp]
  split <;> norm_num

def bid (v : Tile) (l y i : ℕ) : ℚ :=
  if eligible l y i then v.offer y i else 0

lemma Cell.paid (px : p ∈ x) (a : View (codes f (rows A x t)) l u) :
    charge A w t p ≤ 2 * ∑ y ∈ Rest (rows A x t), bid v l (code f y) (f p) := by
  have hi : charge A w t p ≤ ∑ s ∈ Inputs A p t, if p ∈ P then w p s t else 240 := by
    by_cases hp : p ∈ P
    · simp [hp,charge]
    simp only [if_neg hp,sum_const,nsmul_eq_mul]
    exact d.minor hp
  let g := fun y => bid v l (code f y) (f p)
  have hle : (∑ s ∈ Inputs A p t, g (t \ s)) ≤ ∑ y ∈ Rest (rows A x t), g y := by
    have inj : Set.InjOn (fun s => t \ s) ↑(Inputs A p t) := by
      intro s hs z hz e
      change t \ s = t \ z at e
      rw [←Finset.sdiff_sdiff_eq_self (mem_filter.mp hs).2.2.1,e,
        Finset.sdiff_sdiff_eq_self (mem_filter.mp hz).2.2.1]
    rw [←sum_image inj]
    refine sum_le_sum_of_subset_of_nonneg ?_ ?_
    · intro y hy
      obtain ⟨s,hs,rfl⟩ := mem_image.mp hy
      exact (d.input px hs).1
    intro y _ _
    unfold g bid
    split <;> positivity
  refine hi.trans (le_trans ?_ (mul_le_mul_of_nonneg_left hle (by norm_num : (0:ℚ) ≤ 2)))
  rw [mul_sum]
  refine sum_le_sum fun s hs => ?_
  obtain ⟨hy,e⟩ := d.input px hs
  have act : eligible l (code f (t \ s)) (f p) = true := by
    have sub := rest_sub d.valid hy
    simp only [eligible,Bool.and_eq_true,bne_iff_ne,d.m.lab.inj.at_point sub px,
      ne_eq,d.m.lab.bit_row px sub]
    exact ⟨⟨e.1,e.2.1⟩,d.m.lab.unblocked d.valid a hy e⟩
  simpa only [g,bid,if_pos act] using d.offer px hs

end
end FranklSquare
#print axioms FranklSquare.Cell.paid
