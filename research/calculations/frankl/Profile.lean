import Cube

/-!
# A dual lower bound for the entropy profile

For any nonnegative vector of point prices the log partition function plus
the budget cost dominates the total fractional packing weight times binary
entropy. The proof does not require any optimization or duality theorem.
-/

noncomputable section
open Finset UnionClosed Real FranklPacking FranklBlocks
namespace FranklProfile
variable {α : Type*} [DecidableEq α]
variable {F S T : Finset (Finset α)}

def price (u : α → ℝ) (A : Finset α) := ∑ i ∈ A,u i

def partition (F : Finset (Finset α)) (u : α → ℝ) := ∑ A ∈ F, exp (-price u A)

private theorem subadditive (u : α → ℝ) (hu : ∀ i, 0 ≤ u i)
    (S : Finset (Finset α)) : price u (S.biUnion id) ≤ ∑ A ∈ S,price u A := by
  induction S using Finset.induction_on with
  | empty => simp [price]
  | @insert A S ha ih =>
    rw [biUnion_insert, sum_insert ha]
    have h : price u (A ∪ S.biUnion id) ≤ price u A + price u (S.biUnion id) := by
      unfold price
      rw [← sum_union_inter]
      exact le_add_of_nonneg_right (sum_nonneg (fun i _ => hu i))
    exact h.trans (add_le_add_right ih _)

private theorem private_bound (hF : IsUnionClosed F) (he : ∅ ∈ F) (ht : T ⊆ F)
    (hp : Private T) (u : α → ℝ) (hu : ∀ i, 0 ≤ u i) :
    (∑ A ∈ T,log (1 + exp (-price u A))) ≤ log (partition F u) := by
  have hi : Set.InjOn (fun R : Finset (Finset α) => R.biUnion id) T.powerset := by
    apply card_image_iff.mp
    exact (cube_card hp).trans (card_powerset T).symm
  have h := sum_le_sum_of_subset_of_nonneg (cube_subset hF he ht)
    (f:=fun A => exp (-price u A)) (fun _ _ _ => (exp_pos _).le)
  rw [cube,sum_image hi] at h
  rw [← log_prod (s:=T) (f:=fun A => 1 + exp (-price u A)) (fun _ _ => by positivity)]
  apply log_le_log (prod_pos (fun _ _ => by positivity))
  rw [prod_one_add]
  refine le_trans (sum_le_sum ?_) h
  intro R _
  rw [← exp_sum, sum_neg_distrib]
  exact exp_le_exp_of_le (neg_le_neg (subadditive u hu R))

/-- A weighted lower bound on the log partition function. -/
theorem pack_partition (hF : IsUnionClosed F) (he : ∅ ∈ F) (hs : S ⊆ F)
    (hn : ∀ A ∈ S,A.Nonempty) (w : Finset α → ℝ)
    (hw : ∀ A ∈ S,0 ≤ w A) (hp : ∀ i : α,(∑ A ∈ S.filter (i ∈ ·), w A) ≤ 1)
    (u : α → ℝ) (hu : ∀ i,0 ≤ u i) :
    (∑ A ∈ S,w A * log (1 + exp (-price u A))) ≤ log (partition F u) := by
  obtain ⟨T,hT,hpr,hw'⟩ := roundPacking S w (fun A => log (1 + exp (-price u A)))
    1 hn hw zero_le_one hp
  rw [one_mul] at hw'
  exact hw'.trans (private_bound hF he (Subset.trans hT hs) hpr u hu)

private lemma tangent (t a : ℝ) (ht : 0 < t) (ht' : t < 1) :
    binEntropy t - t * a ≤ log (1 + exp (-a)) := by
  have hn := sub_pos.mpr ht'
  have hc := strictConcaveOn_log_Ioi.concaveOn.2
    (show exp (-a) / t ∈ Set.Ioi (0:ℝ) from Set.mem_Ioi.mpr (by positivity))
    (show (1:ℝ)/(1-t) ∈ Set.Ioi (0:ℝ) from Set.mem_Ioi.mpr (by positivity))
    ht.le hn.le (by ring)
  simp only [smul_eq_mul, mul_div_cancel₀ _ ht.ne', mul_div_cancel₀ _ hn.ne',
    log_div (exp_pos _).ne' ht.ne',log_div one_ne_zero hn.ne',log_exp,log_one] at hc
  rw [add_comm (1:ℝ),binEntropy,log_inv,log_inv]
  linarith

private lemma budget (w : Finset α → ℝ)
    (hp : ∀ i : α,(∑ A ∈ S.filter (i ∈ ·), w A) ≤ 1)
    (u : α → ℝ) (hu : ∀ i,0 ≤ u i) :
    (∑ A ∈ S,w A * price u A) ≤ price u (S.biUnion id) := by
  calc
    _ = ∑ A ∈ S, ∑ i ∈ S.biUnion id, (if i ∈ A then w A else 0) * u i := by
      apply sum_congr rfl
      intro A ha
      have hf : (S.biUnion id).filter (· ∈ A) = A := by
        ext i
        exact mem_filter.trans ⟨fun h => h.2,fun h => ⟨mem_biUnion.mpr ⟨A,ha,h⟩,h⟩⟩
      unfold price
      rw [mul_sum]
      simp only [ite_mul,zero_mul,← sum_filter,hf]
    _ ≤ _ := by
      rw [sum_comm]
      apply sum_le_sum
      intro i _
      rw [← sum_mul, ← sum_filter]
      exact mul_le_of_le_one_left (hu i) (hp i)

/-- Every feasible dual price vector costs at least h(t) times the total
packing weight, for any membership budget 0 < t < 1. -/
theorem profile_bound (hF : IsUnionClosed F) (he : ∅ ∈ F) (hs : S ⊆ F)
    (hn : ∀ A ∈ S,A.Nonempty) (w : Finset α → ℝ)
    (hw : ∀ A ∈ S,0 ≤ w A) (hp : ∀ i : α,(∑ A ∈ S.filter (i ∈ ·), w A) ≤ 1)
    (u : α → ℝ) (hu : ∀ i,0 ≤ u i) (t : ℝ) (ht : 0 < t) (ht' : t < 1) :
    (∑ A ∈ S,w A) * binEntropy t ≤ log (partition F u) + t * price u (S.biUnion id) := by
  have h := sum_le_sum (s:=S) (fun A ha => mul_le_mul_of_nonneg_left
    (tangent t (price u A) ht ht') (hw A ha))
  have hh := h.trans (pack_partition hF he hs hn w hw hp u hu)
  simp only [mul_sub, sum_sub_distrib, mul_left_comm (w _) t, ← mul_sum, ← sum_mul] at hh
  linarith [mul_le_mul_of_nonneg_left (budget w hp u hu) ht.le]

end FranklProfile
#print axioms FranklProfile.pack_partition
#print axioms FranklProfile.profile_bound
