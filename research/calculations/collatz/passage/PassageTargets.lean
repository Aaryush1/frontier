import PassageShift
/-!
# Harmonic anti-concentration with a separate list of times at every endpoint

The test counts the remaining targets divided by the list size bound.
Its decrease under shift is precisely the selection indicator divided by
that bound. This also controls time predictions based on the endpoint.
-/
open Finset Real
namespace CollatzVisits.Passage
noncomputable section

abbrev Targets := ℕ → Finset ℕ

def chosen (W : Targets) : Entry → Prop
  | none => False
  | some (t,y) => t ∈ W y

open scoped Classical

def reward (W : Targets) : Entry → ℝ
  | none => 0
  | some (t,y) => ∑ j ∈ W y, if t ≤ j then (1:ℝ) else 0

def score (W : Targets) (K : ℕ) : Entry → ℝ := fun z => reward W z / K

def pulse (W : Targets) (z : Entry) : ℝ := if chosen W z then 1 else 0

variable {F : ℕ → ℕ} {A : Set ℕ} {W : Targets} {M p n X Y K x : ℕ}

lemma chosen_iff : chosen W (entry F A x) ↔ ∃ t, first F A x t ∧ t ∈ W (F^[t] x) := by
  constructor
  · cases he : entry F A x with
    | none => exact False.elim
    | some z =>
      obtain ⟨t,y⟩ := z
      obtain ⟨h,rfl⟩ := entry_iff.mp he
      exact fun h' => ⟨t,h,h'⟩
  rintro ⟨t,h,hw⟩
  rw [entry_eq h]
  exact hw

lemma score_test (hw : ∀ y, (W y).card ≤ K) (hk : 0 < K) : Test (score W K) := by
  rintro (_|⟨t,y⟩)
  · simp [score,reward]
  simp only [score,reward]
  refine ⟨div_nonneg (sum_nonneg fun _ _ => by split <;> norm_num) (by positivity),?_⟩
  rw [div_le_iff₀ (by positivity : (0:ℝ) < K),one_mul]
  exact (sum_le_sum (g:=fun _ => 1) (fun j _ => by split <;> norm_num)).trans
    (by simpa using hw y)

lemma pulse_eq (W : Targets) (hk : 0 < K) (z : Entry) :
    pulse W z = K * (score W K z - score W K (shift z)) := by
  rw [score,score,←sub_div,mul_div_cancel₀ _ (by positivity : (K:ℝ) ≠ 0)]
  cases z with
  | none => simp [pulse,chosen,reward,shift]
  | some z =>
    obtain ⟨t,y⟩ := z
    rw [reward,shift,reward,←sum_sub_distrib]
    have h (j : ℕ) :
        (if t ≤ j then (1:ℝ) else 0) - (if t+1 ≤ j then 1 else 0) = if j=t then 1 else 0 := by
      split_ifs <;> norm_num <;> omega
    simp_rw [h]
    by_cases hw : t ∈ W y <;> simp [pulse,chosen,hw]

lemma H_pulse (W : Targets) (hk : 0 < K) (l : ℕ → Entry) :
    H true (pulse W ∘ l) X Y =
      K * (H true (score W K ∘ l) X Y - H true (score W K ∘ shift ∘ l) X Y) := by
  rw [H,H,H,←sum_sub_distrib,mul_sum]
  apply sum_congr rfl
  intro i _
  simp only [Function.comp_apply,pulse_eq W hk,←sub_div,mul_div_assoc]

theorem harmonic_anti : ∃ C : ℝ, 1 ≤ C ∧
    ∀ {F : ℕ → ℕ} {p M n X K : ℕ} {A : Set ℕ} {W : Targets},
    clock F p → A ⊆ Set.Iic M → 2^n*(M+1) ≤ X → 0 < K → (∀ y, (W y).card ≤ K) →
    √((n:ℝ)+1) * H true (pulse W ∘ entry F A) X (p*X) ≤ C*K := by
  obtain ⟨C,hC,hb⟩ := label_shift Entry
  refine ⟨C,hC,fun {F} {p M n X K} {A} {W} hf ha hx hk hw => ?_⟩
  rw [H_pulse W hk,mul_left_comm,mul_comm C]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact (mul_le_mul_of_nonneg_left (le_abs_self _) (sqrt_nonneg _)).trans
    (hb (entry_label _ ha) hf (score_test hw hk) hx)

end
end CollatzVisits.Passage
