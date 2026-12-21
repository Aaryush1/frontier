import PointCost

/-!
# Cost of a simultaneous tilt at two points

The second point can have low unconditional frequency. What matters is
its conditional frequency in the subfamily missing the first point.
-/

open Real Finset FranklEntropy
namespace FranklPoint

variable {α β : Type*} [DecidableEq α]

def cap (d p t : ℝ) : ℝ :=
  1 + (2*d+p-0.4005)*(t-1) + (d+p-0.4005-(1-d)*0.4005)*(t-1)^2

noncomputable def factor (i : α) (t : ℝ) (x : Finset α) := if i ∈ x then t else 1

structure TiltBound (F : Finset (Finset α)) (i j : α) (d p : ℝ) : Prop where
  first : ((F.filter (i ∈ ·)).card : ℝ) ≤ d * F.card
  second : ((F.filter (j ∈ ·)).card : ℝ) ≤ (d+p-0.4005) * F.card
  separate : (1-d)*0.4005*F.card ≤ (((F.filter (i ∉ ·)).filter (j ∈ ·)).card : ℝ)

private theorem total_cap (F : Finset (Finset α)) (i j : α) (d p : ℝ)
    (hd : TiltBound F i j d p) (t : ℝ) (ht : 1 ≤ t) :
    (∑ x ∈ F, factor i t x * factor j t x) ≤ F.card * cap d p t := by
  have he (x : Finset α) : factor i t x * factor j t x =
      1 + (if i ∈ x then t-1 else 0) + (if j ∈ x then (t-1)+(t-1)^2 else 0) -
      (if i ∉ x ∧ j ∈ x then (t-1)^2 else 0) := by
    by_cases hi : i ∈ x <;> by_cases hj : j ∈ x <;> simp [factor, hi, hj] <;> ring
  have he' := hd.separate
  rw [filter_filter] at he'
  simp_rw [he]
  rw [sum_sub_distrib, sum_add_distrib, sum_add_distrib]
  simp only [← sum_filter, sum_const, nsmul_eq_mul]
  unfold cap
  linarith only [mul_le_mul_of_nonneg_right hd.first (sub_nonneg.mpr ht),
    mul_le_mul_of_nonneg_right hd.second
      (add_nonneg (sub_nonneg.mpr ht) (sq_nonneg (t-1))),
    mul_le_mul_of_nonneg_right he' (sq_nonneg (t-1))]

theorem two_cost (F : Finset (Finset α)) (hne : F.Nonempty) (i j : α)
    (d p : ℝ) (hd : TiltBound F i j d p)
    (S : Finset β) (w : β → ℝ) (hw : IsProbDist S w)
    (U : β → Finset α) (hu : ∀ s ∈ S, U s ∈ F)
    (t b : ℝ) (ht : 1 ≤ t) (hb : 0 < b) :
    rvEntropy S w U ≤ log F.card + log b + cap d p t/b - 1 -
      (1 - ∑ s ∈ S, w s * miss i (U s)) * log t -
      (1 - ∑ s ∈ S, w s * miss j (U s)) * log t := by
  let m (x : Finset α) : ℝ := factor i t x * factor j t x
  have ht' : 0 < t := by linarith
  have hp (i : α) (x : Finset α) : 0 < factor i t x := by unfold factor; split <;> positivity
  have hm (x : Finset α) : 0 < m x := mul_pos (hp i x) (hp j x)
  have hu' : ∀ s ∈ S, w s ≠ 0 → U s ∈ F := fun s hs _ => hu s hs
  have hs : S.image U ⊆ F := by
    intro x hx
    obtain ⟨s, hs, rfl⟩ := mem_image.mp hx
    exact hu s hs
  have ht0 : 0 < ∑ x ∈ F, m x := sum_pos (fun x _ => hm x) hne
  have hcard : (0:ℝ) < F.card := Nat.cast_pos.mpr (card_pos.mpr hne)
  have ht1 : (∑ x ∈ F, m x) ≤ F.card * cap d p t := total_cap F i j d p hd t ht
  have hlog := log_le_sub_one_of_pos (div_pos ht0 (mul_pos hcard hb))
  rw [log_div ht0.ne' (mul_pos hcard hb).ne', log_mul hcard.ne' hb.ne'] at hlog
  have hr : (∑ x ∈ F, m x) / (F.card*b) ≤ cap d p t/b := by
    rw [div_le_div_iff₀ (mul_pos hcard hb) hb]
    linarith [mul_le_mul_of_nonneg_right ht1 hb.le]
  have hw' := isProbDist_pushforward S F w U hw hu'
  have h := gibbs_variational F (pushforward S w U) m hw' (fun x _ => (hm x).le)
    ht0 (fun x _ _ => hm x)
  rw [← rvEntropy_eq_of_subset S F w U hs,
    sum_pushforward_mul S F w U (fun x => log (m x)) hu'] at h
  have he (r : α) : (∑ s ∈ S, w s * log (factor r t (U s))) =
      (1 - ∑ s ∈ S, w s * miss r (U s)) * log t := by
    rw [← hw.2, ← sum_sub_distrib, sum_mul]
    apply sum_congr rfl
    intro s _
    by_cases hx : r ∈ U s <;> simp [factor,miss,hx]
  have hm' (x) : log (m x) = log (factor i t x) + log (factor j t x) :=
    log_mul (hp i x).ne' (hp j x).ne'
  simp only [hm', mul_add, sum_add_distrib, he] at h
  linarith

end FranklPoint
#print axioms FranklPoint.two_cost
