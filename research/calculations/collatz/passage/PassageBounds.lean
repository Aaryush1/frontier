import PassageTargets
import PassagePrefix
/-!
# Anti-concentration in natural counting measure

Choose up to K admissible times independently for every possible entrance
point. At most O(K / sqrt(log(N/(M+1)))) of the starts below N can enter
at a time on the list corresponding to their point of entry.
-/
open Finset Real
namespace CollatzVisits.Passage
noncomputable section
open scoped Classical

def selected (F : ℕ → ℕ) (A : Set ℕ) (W : Targets) (N : ℕ) :=
  (range N).filter (fun x => ∃ t, first F A x t ∧ t ∈ W (F^[t] x))

def batch (F : ℕ → ℕ) (A : Set ℕ) (t N : ℕ) :=
  (range N).filter (fun x => first F A x t)

variable {F : ℕ → ℕ} {A : Set ℕ} {W : Targets} {M p n X N K : ℕ} {f : ℕ → ℝ}

lemma selected_card (F : ℕ → ℕ) (A : Set ℕ) (W : Targets) (N : ℕ) :
    ((selected F A W N).card:ℝ) = ∑ x ∈ range N,(pulse W ∘ entry F A) x := by
  rw [show ((selected F A W N).card:ℝ) = ∑ _ ∈ selected F A W N, (1:ℝ) by simp,
      selected,sum_filter]
  apply sum_congr rfl
  intro i _
  simp only [Function.comp_apply,pulse]
  split_ifs with h h' h'
  · rfl
  · exact False.elim (h' (chosen_iff.mpr h))
  · exact False.elim (h (chosen_iff.mp h'))
  rfl

lemma selected_one (F : ℕ → ℕ) (A : Set ℕ) (t N : ℕ) :
    selected F A (fun _ => {t}) N = batch F A t N := by
  ext i
  simp [selected,batch]

lemma pulse_test (W : Targets) : Test (pulse W) := by
  intro z
  rw [pulse]
  split <;> simp

lemma Test.abs (hf : Test f) : ∀ i, |f i| ≤ 1 := by
  intro i
  rw [abs_of_nonneg (hf i).1]
  exact (hf i).2

lemma natural_le_harmonic (hf : Test f) (hp : 2 ≤ p) (hx : 0 < X) :
    |H false f X (2*X)| ≤ 2 * H true f X (p*X) := by
  rw [← H_add f (by omega : X ≤ 2*X) (Nat.mul_le_mul_right X hp)]
  have h₁ : 0 ≤ H true f (2*X) (p*X) :=
    sum_nonneg fun i _ => div_nonneg (hf i).1 (by positivity)
  have h₂ : 0 ≤ H false f X (2*X) :=
    sum_nonneg fun i _ => div_nonneg (hf i).1 (by positivity)
  rw [abs_of_nonneg h₂]
  apply le_trans _ (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right h₁) (by norm_num : (0:ℝ) ≤ 2))
  simp only [H,if_true,Bool.false_eq_true,if_false,mul_sum]
  apply sum_le_sum
  intro i hi
  obtain ⟨hi,hj⟩ := mem_Ico.mp hi
  have u : (i:ℝ) ≤ 2*X := by exact_mod_cast hj.le
  have ip : 0 < i := hx.trans_le hi
  rw [←mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith [mul_le_mul_of_nonneg_left u (hf i).1]

lemma prefix_barrier (hn : 2^(2*n)*(M+1) ≤ N) :
    √((n:ℝ)+1) * ↑(2^n*(M+1):ℕ) ≤ N := by
  apply (mul_le_mul_of_nonneg_right (sqrt_le_pow n) (by positivity : (0:ℝ) ≤ ↑(2^n*(M+1):ℕ))).trans
  rw [two_mul,pow_add,mul_assoc] at hn
  exact_mod_cast hn

theorem natural_anti : ∃ C : ℝ, 1 ≤ C ∧
    ∀ {F : ℕ → ℕ} {p M n N K : ℕ} {A : Set ℕ} {W : Targets},
    clock F p → A ⊆ Set.Iic M → 2^(2*n)*(M+1) ≤ N → 0 < K → (∀ y, (W y).card ≤ K) →
    √((n:ℝ)+1) * (selected F A W N).card ≤ C*K*N := by
  obtain ⟨C,hC,hb⟩ := harmonic_anti
  refine ⟨8*C,by linarith,fun {F} {p M n N K} {A} {W} hf ha hn hk hw => ?_⟩
  have h := (pulse_test W).pre (entry F A)
  have hd : 1 ≤ 2*(C*K) := by
    have hp : (1:ℝ) ≤ K := by exact_mod_cast hk
    linarith [one_le_mul_of_one_le_of_one_le hC hp]
  rw [selected_card]
  apply (mul_le_mul_of_nonneg_left (le_abs_self _) (sqrt_nonneg _)).trans
  rw [show 8*C*K*(N:ℝ) = 4*(2*(C*K))*N by ring]
  apply to_prefix h.abs (by positivity) (sqrt_nonneg _) (sqrt_le_X le_rfl) hd _ (prefix_barrier hn)
  intro X hx
  have hp := (Nat.zero_le M).trans_lt (barrier hx).1
  apply (mul_le_mul_of_nonneg_left (natural_le_harmonic h hf.bound.1 hp) (sqrt_nonneg _)).trans
  linarith [hb hf ha hx hk hw]

theorem first_time_anti : ∃ C : ℝ, 1 ≤ C ∧
    ∀ {F : ℕ → ℕ} {p M n N : ℕ} {A : Set ℕ}, clock F p → A ⊆ Set.Iic M →
    2^(2*n)*(M+1) ≤ N → ∀ t : ℕ, √((n:ℝ)+1) * (batch F A t N).card ≤ C*N := by
  obtain ⟨C,hC,hb⟩ := natural_anti
  refine ⟨C,hC,fun hf ha hn t => ?_⟩
  simpa [selected_one] using hb hf ha hn (K:=1) (W:=fun _ => {t}) (by decide) (by simp)

end
end CollatzVisits.Passage
