import RampSlope
import TwinMoments
/-!
# The expected height can grow only by a controlled additive amount

On a finite time horizon apply the supermartingale from the synchronous
pair estimate, with curvature only from the geometric charge. A common
slope on all reachable heights gives an additive bound independent of
both the horizon and the current height.
-/
open Finset Real
namespace CollatzVisits.Twins
noncomputable section

variable {a : ℝ} {t m n : ℕ} {s : S}

lemma total_tangent (ha : 0 ≤ a) (t : ℕ) (h : s.1 ≤ m) :
    slope 0 m * height s ≤ total a t 0 s ∧
    total a t 0 s ≤ slope 0 m * height s + (bend + 320840 + a*t) + weight s := by
  obtain ⟨hl,hu⟩ := common_slope h
  have hh : 0 ≤ waiting 0 s.1 s.2 := by
    unfold waiting
    exact mul_nonneg (mul_nonneg (by norm_num) (charge_pos _ _)) (by positivity)
  have hb : budget 0 s.1 ≤ 40105 :=
    (single_le_sum (f:=budget 0) (fun i _ => budget_pos 0 i)
      (self_mem_range_succ _)).trans (budget_sum 0 _)
  unfold total cost bank bond height
  constructor
  · linarith [mul_nonneg (disc_pos s.1).le (weight_nonneg s),
      mul_nonneg ha (reserve_nonneg t s)]
  linarith [waiting_bound 0 s.1 s.2,mul_le_mul_of_nonneg_left (reserve_le t s) ha,
    mul_le_mul_of_nonneg_right (disc_le s.1) (weight_nonneg s)]

lemma left_height (s : S) : (left s).1 ≤ s.1+1 := by
  simp only [left]
  split <;> simp

lemma right_height (s : S) : (right s).1 ≤ s.1+1 := by
  simp only [right]
  split_ifs <;> simp only <;> omega

lemma run_tangent (ha : 0 ≤ a) (t : ℕ)
    (hd : ∀ z, run 1 (total a t 0) z ≤ total a t 0 z) (h : s.1+n ≤ m) :
    slope 0 m * run n height s ≤ total a t 0 s := by
  induction n generalizing s with
  | zero => exact (total_tangent ha t h).1
  | succ n ih =>
    have hi := hd s
    rw [run_one] at hi
    rw [run_succ]
    linarith [ih (s:=left s) (by have := left_height s;omega),
      ih (s:=right s) (by have := right_height s;omega)]

lemma additive_bound : ∃ K : ℝ, 1 ≤ K ∧ ∀ n : ℕ, ∀ s : S,
    run n height s ≤ height s + K*live s + weight s := by
  obtain ⟨t,ε,hε,h⟩ := finite_success (200000000^2)
  let a := 2300000/ε
  have ha : 0 ≤ a := by unfold a;positivity
  have hb (i : ℤ) (hi : i.natAbs ≤ 200000000^2) :
      2300000 ≤ a*(1-run t live (0,i)) := by
    have hh : a * ε = 2300000 := div_mul_cancel₀ _ hε.ne'
    linarith [mul_le_mul_of_nonneg_left (h i hi) ha]
  have hd (z : S) : run 1 (total a t 0) z ≤ total a t 0 z := by
    by_cases hz : z = (0,0)
    · simp [hz]
    linarith [total_decrease ha hb (M:=0) z hz,charge_pos 0 z.1]
  refine ⟨bend+320840+a*t,by linarith [bend_nonneg,mul_nonneg ha (Nat.cast_nonneg (α:=ℝ) t)],
    fun n s => ?_⟩
  by_cases hs : s = (0,0)
  · rw [hs,run_absorbed,live_zero,mul_zero,add_zero]
    exact le_add_of_nonneg_right (weight_nonneg _)
  rw [live_of_ne hs,mul_one]
  have hh := (run_tangent ha t hd (le_refl (s.1+n))).trans
    (total_tangent ha t (Nat.le_add_right s.1 n)).2
  have hm := mul_nonneg (sub_nonneg.mpr (slope_ge 0 (s.1+n))) (sub_nonneg.mpr (height_ge n s))
  linarith

end
end CollatzVisits.Twins
