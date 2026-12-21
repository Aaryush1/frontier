import FranklEntropy

/-!
# Entropy cost using a single point

Use a tilted comparison weight t on sets containing the point and weight
one elsewhere. The discrepancy between the input family and the law of
the union gives an explicit saving in nats.
-/
open Real Finset FranklEntropy

namespace FranklPoint

variable {α β : Type*} [DecidableEq α]

noncomputable def miss (i : α) (x : Finset α) : ℝ := if i ∈ x then 0 else 1

lemma miss_mass (F : Finset (Finset α)) (P : Finset α → ℝ) (hP : IsProbDist F P) (i : α) :
    ∑ x ∈ F, P x * miss i x = 1 - ∑ x ∈ F.filter (i ∈ ·), P x := by
  rw [← hP.2, sum_filter, ← sum_sub_distrib]
  apply sum_congr rfl
  intro x _
  by_cases h : i ∈ x <;> simp [miss,h]

lemma miss_union (i : α) (x y : Finset α) :
    miss i (x ∪ y) = miss i x * miss i y := by
  by_cases hx : i ∈ x <;> by_cases hy : i ∈ y <;> simp [miss,hx,hy]

lemma point_cost (F : Finset (Finset α)) (hne : F.Nonempty) (i : α)
    (d : ℝ) (hd : ((F.filter (i ∈ ·)).card : ℝ) ≤ d * F.card)
    (S : Finset β) (w : β → ℝ) (hw : IsProbDist S w)
    (U : β → Finset α) (hu : ∀ s ∈ S, U s ∈ F)
    (t b : ℝ) (ht : 1 ≤ t) (hb : 0 < b) :
    rvEntropy S w U ≤ log F.card + log b + (1+d*(t-1))/b - 1 -
      (1 - ∑ s ∈ S, w s * miss i (U s)) * log t := by
  let m (x : Finset α) : ℝ := if i ∈ x then t else 1
  have ht' : 0 < t := by linarith
  have hm (x : Finset α) : 0 < m x := by unfold m; split <;> positivity
  have hu' : ∀ s ∈ S, w s ≠ 0 → U s ∈ F := fun s hs _ => hu s hs
  have hs : S.image U ⊆ F := by
    intro x hx
    obtain ⟨s, hs, rfl⟩ := mem_image.mp hx
    exact hu s hs
  have ht0 : 0 < ∑ x ∈ F, m x := sum_pos (fun x _ => hm x) hne
  have hcard : (0:ℝ) < F.card := Nat.cast_pos.mpr (card_pos.mpr hne)
  have ht1 : (∑ x ∈ F, m x) ≤ F.card * (1 + d*(t-1)) := by
    have he (x : Finset α) : m x = 1 + if i ∈ x then t-1 else 0 := by
      by_cases h : i ∈ x <;> simp [m,h]
    simp_rw [he]
    rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
    linarith [mul_le_mul_of_nonneg_right hd (sub_nonneg.mpr ht)]
  have hlog := log_le_sub_one_of_pos (div_pos ht0 (mul_pos hcard hb))
  rw [log_div ht0.ne' (mul_pos hcard hb).ne', log_mul hcard.ne' hb.ne'] at hlog
  have hr : (∑ x ∈ F, m x) / (F.card*b) ≤ (1+d*(t-1))/b := by
    rw [div_le_div_iff₀ (mul_pos hcard hb) hb]
    linarith [mul_le_mul_of_nonneg_right ht1 hb.le]
  have hw' := isProbDist_pushforward S F w U hw hu'
  have h := gibbs_variational F (pushforward S w U) m hw' (fun x _ => (hm x).le)
    ht0 (fun x _ _ => hm x)
  rw [← rvEntropy_eq_of_subset S F w U hs,
    sum_pushforward_mul S F w U (fun x => log (m x)) hu'] at h
  have he : (∑ s ∈ S, w s * log (m (U s))) =
      (1 - ∑ s ∈ S, w s * miss i (U s)) * log t := by
    rw [← hw.2, ← sum_sub_distrib, sum_mul]
    apply sum_congr rfl
    intro s _
    by_cases hx : i ∈ U s <;> simp [m,miss,hx]
  linarith

end FranklPoint
