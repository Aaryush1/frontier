import Perturb
import Output

/-!
# A bounded test from the output density

For t > 1 truncate the scaled density |F| Q(x) log t / (t−1) at one.
The positive excess on any event is at most the excess on all rows.
A two-valued Gibbs comparison bounds that excess by the entropy deficit.
-/
open Real Finset FranklEntropy
namespace FranklPoint
variable {α : Type*} (F : Finset α) (Q : α → ℝ) (t : ℝ)

noncomputable def clipTest (x : α) : ℝ :=
  min 1 (log t * Q x * F.card/(t-1))

noncomputable def spill : ℝ := log t - (t-1)*av F (clipTest F Q t)

theorem clip_range (ht : 1 < t) (hq : IsProbDist F Q) (x : α) (hx : x ∈ F) :
    clipTest F Q t x ∈ Set.Icc (0:ℝ) 1 := by
  have h := log_pos ht
  have hx' := hq.1 x hx
  have hu := sub_pos.mpr ht
  exact ⟨le_min zero_le_one (by positivity), min_le_left _ _⟩

private lemma excess_sum (B : Finset α) :
    (∑ x ∈ B, (log t * Q x - (t-1)*clipTest F Q t x/F.card)) =
    log t * (∑ x ∈ B, Q x) - (t-1)*((∑ x ∈ B, clipTest F Q t x)/F.card) := by
  rw [sum_sub_distrib, ← sum_div, ← mul_sum, ← mul_sum]
  ring

theorem clip_event (hF : F.Nonempty) (ht : 1 < t) (hq : IsProbDist F Q)
    (B : Finset α) (hb : B ⊆ F) :
    log t * (∑ x ∈ B, Q x) - (t-1)*((∑ x ∈ B, clipTest F Q t x)/F.card) ≤
    spill F Q t := by
  have hm : (0:ℝ) < F.card := by exact_mod_cast card_pos.mpr hF
  have hu := sub_pos.mpr ht
  have h (x : α) : 0 ≤ log t * Q x - (t-1)*clipTest F Q t x/F.card := by
    apply sub_nonneg.mpr
    rw [div_le_iff₀ hm, mul_comm]
    exact (le_div_iff₀ hu).mp (min_le_right _ _)
  have hh := sum_le_sum_of_subset_of_nonneg hb (fun x _ _ => h x)
  rw [excess_sum, excess_sum, hq.2, mul_one] at hh
  exact hh

theorem clip_cost {β : Type*} [DecidableEq β] (A : Finset (Finset β))
    (P R : Finset β → ℝ) (hA : A.Nonempty) (ht : 1 < t) (ho : Output A P R) :
    spill A R t ≤ log A.card - entropy A P := by
  have hm : (0:ℝ) < A.card := by exact_mod_cast card_pos.mpr hA
  have hu := sub_pos.mpr ht
  have ht0 : 0 < t := by linarith
  let g (x : Finset β) := if 1 ≤ log t * R x * A.card/(t-1) then t else 1
  have hg (x) (_ : x ∈ A) : 0 < g x := by unfold g; split <;> positivity
  have hs (x : Finset β) :
      log t * R x - (t-1)*clipTest A R t x/A.card =
      R x * log (g x) - (g x-1)/A.card := by
    unfold clipTest g
    split
    · rename_i h
      rw [min_eq_left h]
      ring
    · rename_i h
      rw [min_eq_right (le_of_not_ge h), log_one]
      field_simp
      ring
  have hv := sum_congr (s₁ := A) rfl (fun x _ => hs x)
  rw [excess_sum, ho.prob.2, mul_one, sum_sub_distrib, ← sum_div, sum_sub_distrib,
    sum_const, nsmul_eq_mul, mul_one] at hv
  have htotal := sum_pos hg hA
  have hlog := log_le_sub_one_of_pos (div_pos htotal hm)
  rw [log_div htotal.ne' hm.ne'] at hlog
  have he : ((∑ x ∈ A, g x)-A.card)/A.card = (∑ x ∈ A, g x)/A.card-1 := by
    rw [sub_div, div_self hm.ne']
  rw [he] at hv
  unfold spill av
  linarith only [hv, ho.cost g hg, hlog]

end FranklPoint
#print axioms FranklPoint.clip_event
#print axioms FranklPoint.clip_cost
