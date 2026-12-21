import FivePoint
import FiveBudget
import FiveFreeCert
import FiveJoin

/-! # The rootless cell inequality -/

namespace FranklFive.M
open Finset
noncomputable section
open scoped Classical

variable {n : Type*} [DecidableEq n] {x U D : Finset n} {Y : Finset (Finset n)}
  {h : n → n} {f : n → ℕ} {s : Shape} {l u y : ℕ}

lemma mass_eq (s : Shape) (y : ℕ) : (s.mass y : ℚ) =
    ∑ i ∈ range s.d, (if y.testBit i then (s.cost i : ℚ) else 0) := by
  simp [Shape.mass,plus_rat]

lemma border_eq (s : Shape) (l y : ℕ) : (s.border l y : ℚ) =
    ∑ i ∈ range s.d, borderAt s l y i := by
  simp [Shape.border,plus_rat,borderAt,neighbor]

lemma atom_eq (s : Shape) (u y : ℕ) : (s.atom u y : ℚ) =
    ∑ i ∈ range s.d, atCut s u y i := by
  by_cases e : u &&& down y == bit y <;> simp [Shape.atom,plus_rat,atCut,marked,e]

lemma delta_eq (s : Shape) (l u y : ℕ) :
    (∑ i ∈ range s.d, deltaAt s l u y i) = (s.gain l y : ℚ) - s.pay l u y := by
  simp only [deltaAt,sum_add_distrib,sum_sub_distrib,←mul_sum,Shape.gain,Shape.pay,
    Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,mass_eq,border_eq,atom_eq]
  simp [Shape.total,Shape.singleton,Shape.award,plus_rat,isolated,atAward,eligible]

lemma debit_eq (s : Shape) (l : ℕ) : (s.debit l : ℚ) =
    ∑ i ∈ range s.d, visible s l i := by
  simp [Shape.debit,plus_rat,visible]

lemma Label.score_rows (lab : Label s x U h f) (v : Valid x Y U ∅ h)
    (a : View (codes f Y) l u) :
    60 * (∑ p ∈ x, (soft Y U p + adj x Y U ∅ h p)) ≤
      (∑ y ∈ codes f Y, ((s.gain l y : ℚ) - s.pay l u y)) - s.total - s.debit l := by
  rw [lab.sum_rows v,Shape.total,lab.sum_points,debit_eq,lab.points]
  simp only [←delta_eq,lab.points]
  rw [sum_comm,←sum_sub_distrib,←sum_sub_distrib,mul_sum]
  exact sum_le_sum fun _ px => lab.point_le v a px

lemma Label.score_free (lab : Label s x U h f) (v : Valid x Y U ∅ h)
    (a : View (codes f Y) l u) (test : s.test l u = true) : freeScore x Y U h ≤ 0 := by
  have base := lab.score_rows v a
  have max := budget_free (lab.board v) a
  simp only [Shape.test,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at test
  unfold freeScore
  rcases test with test|⟨test,co⟩
  · have lower : (0 : ℚ) ≤ if Room x Y U then (17 : ℚ) / 2 else 0 := by
      split <;> norm_num
    have t : (plus (bit s.d) (s.act l u) : ℚ) ≤ s.total + (s.debit l : ℚ) +
        plus (bit s.d) (s.due l u) := by exact_mod_cast test
    linarith only [t,max,base,lower]
  rw [if_pos (lab.coupon_room v a co)]
  have t : (plus (bit s.d) (s.act l u) : ℚ) ≤ s.total + (s.debit l : ℚ) +
      plus (bit s.d) (s.due l u) + 510 := by exact_mod_cast test
  linarith only [t,max,base]

theorem free_inequality : FreeInequality n := by
  intro x Y U h v nr
  obtain ⟨f,lab⟩ := label_exists v
  exact FreeCert.checked (tested_of_valid v) (lab.board v) (lab.no_root v nr)
    (fun _ _ => lab.score_free v) (lab.admitted v)

end
end FranklFive.M
#print axioms FranklFive.M.free_inequality
