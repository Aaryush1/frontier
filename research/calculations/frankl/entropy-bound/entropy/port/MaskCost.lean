import FranklEntropy

/-!
# Entropy budget with an absorbing mask

Using the finite Gibbs variational inequality from Luke Ivers' Frankl4002
library, charge one binary flag for the outcome M and log |A| nats only for
non-mask outcomes. This holds when M itself is an allowed member of A too.
-/

open Real Finset FranklEntropy

namespace FranklMask

variable {α β : Type*} [DecidableEq α]

noncomputable def live (M x : α) : ℝ := if x = M then 0 else 1

lemma live_nonneg (M x : α) : 0 ≤ live M x := by
  unfold live
  split <;> norm_num

lemma live_mass (F : Finset α) (P : α → ℝ) (hp : IsProbDist F P) {M : α} (hm : M ∈ F) :
    (∑ x ∈ F, P x * live M x) = 1 - P M := by
  rw [← hp.2, ← sum_erase_add F P hm, add_sub_cancel_right, ← sum_erase_add _ _ hm]
  simp only [live, ↓reduceIte, mul_zero, add_zero]
  apply sum_congr rfl
  intro x hx
  simp only [(mem_erase.mp hx).1, ↓reduceIte, mul_one]

lemma maskCost (A : Finset α) (ha : A.Nonempty) (M : α)
    (S : Finset β) (w : β → ℝ) (hw : IsProbDist S w)
    (U : β → α) (hu : ∀ s ∈ S, U s ∈ insert M A)
    (Q : β → ℝ) (hq : ∀ s ∈ S, live M (U s) ≤ Q s) :
    rvEntropy S w U ≤ log 2 + (∑ s ∈ S, w s * Q s) * log A.card := by
  let m (x : α) : ℝ := if x = M then 1 else (A.card : ℝ)⁻¹
  have hp : (0 : ℝ) < A.card := Nat.cast_pos.mpr (card_pos.mpr ha)
  have hm (x : α) : 0 < m x := by
    unfold m
    split <;> positivity
  have hu' : ∀ s ∈ S, w s ≠ 0 → U s ∈ insert M A := fun s hs _ => hu s hs
  have hs : S.image U ⊆ insert M A := by
    intro x hx
    obtain ⟨s, hs, rfl⟩ := mem_image.mp hx
    exact hu s hs
  have ht : 0 < ∑ x ∈ insert M A, m x :=
    sum_pos (fun x _ => hm x) (insert_nonempty _ _)
  have ht' : (∑ x ∈ insert M A, m x) ≤ 2 := by
    rw [← sum_erase_add _ _ (mem_insert_self M A)]
    have hm' : (∑ x ∈ (insert M A).erase M, m x) ≤ 1 := by
      calc
        _ = ∑ _ ∈ (insert M A).erase M, (A.card : ℝ)⁻¹ := by
          apply sum_congr rfl
          intro x hx
          exact if_neg (mem_erase.mp hx).1
        _ ≤ ∑ _ ∈ A, (A.card : ℝ)⁻¹ := by
          apply sum_le_sum_of_subset_of_nonneg
          · intro x hx
            exact (mem_insert.mp (mem_erase.mp hx).2).resolve_left (mem_erase.mp hx).1
          · intros; positivity
        _ = 1 := by rw [sum_const, nsmul_eq_mul, mul_inv_cancel₀ hp.ne']
    have he : m M = 1 := if_pos rfl
    linarith
  have hw' := isProbDist_pushforward S (insert M A) w U hw hu'
  have h := gibbs_variational (insert M A) (pushforward S w U) m hw'
    (fun x _ => (hm x).le) ht (fun x _ _ => hm x)
  rw [← rvEntropy_eq_of_subset S (insert M A) w U hs,
    sum_pushforward_mul S (insert M A) w U (fun x => log (m x)) hu'] at h
  have hl : 0 ≤ log A.card := log_nonneg (by exact_mod_cast card_pos.mpr ha)
  have hcharge : -((∑ s ∈ S, w s * Q s) * log A.card) ≤ ∑ s ∈ S, w s * log (m (U s)) := by
    rw [sum_mul, ← sum_neg_distrib]
    apply sum_le_sum
    intro s hs'
    have he : log (m (U s)) = -(live M (U s) * log A.card) := by
      by_cases hmask : U s = M <;> simp [live, m, hmask, log_inv]
    rw [he, mul_neg, ← mul_assoc]
    exact neg_le_neg (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hq s hs') (hw.1 s hs')) hl)
  linarith [log_le_log ht ht']

lemma erase_product {M u v : Finset α} (hu : u ⊆ M) (hv : v ⊆ M) :
    live M (u ∪ v) ≤ live M u * live M v := by
  by_cases h : u = M
  · subst u
    simp [live, union_eq_left.mpr hv]
  by_cases h' : v = M
  · subst v
    simp [live, union_eq_right.mpr hu]
  simp only [live, h, h', ↓reduceIte, mul_one]
  split <;> norm_num

lemma erase_first {M u v : Finset α} (hu : u ⊆ M) (hv : v ⊆ M) :
    live M (u ∪ v) ≤ live M u := by
  refine (erase_product hu hv).trans (mul_le_of_le_one_right (live_nonneg _ _) ?_)
  unfold live
  split <;> norm_num

end FranklMask
