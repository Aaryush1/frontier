import PassageRows
import PassageWeights
/-!
# Dilation estimates for marked first-entry labels
-/
open Finset Real
namespace CollatzVisits.Passage
noncomputable section
open scoped Classical

def Test {α : Type*} (g : α → ℝ) : Prop := ∀ i, 0 ≤ g i ∧ g i ≤ 1

variable {α : Type*} {g : α → ℝ} {n d r M X Y : ℕ} {R : α → α} {l : ℕ → α}

lemma Test.pre {β : Type*} (hg : Test g) (f : β → α) : Test (g ∘ f) := fun i => hg (f i)

lemma H_discrepancy (w : Bool) (hg : Test g) (hx : 0 < X) :
    |H w (fun i => g (l (d*i+r))) X Y - H w (g ∘ R ∘ l) X Y| ≤
      (rows l R d r X Y).card * (1/(X:ℝ)) := by
  have h : ((rows l R d r X Y).card:ℝ) * (1/(X:ℝ)) =
      ∑ _ ∈ rows l R d r X Y, 1/(X:ℝ) := by simp
  rw [h,rows,sum_filter,H,H,←sum_sub_distrib]
  apply le_trans (abs_sum_le_sum_abs _ _)
  apply sum_le_sum
  intro i hi
  simp only [Function.comp_apply]
  by_cases he : l (d*i+r) ≠ R (l i)
  · rw [if_pos he]
    let a := if w then i else X
    have ha : X ≤ a := by unfold a; split <;> first | exact (mem_Ico.mp hi).1 | exact le_rfl
    have hp : 0 ≤ (a:ℝ) := by positivity
    rw [←sub_div,abs_div,abs_of_nonneg hp]
    have e := hg (l (d*i+r))
    have u := hg (R (l i))
    exact (div_le_div_of_nonneg_right (abs_le.mpr ⟨by linarith,by linarith⟩) hp).trans
      (one_div_le_one_div_of_le (by positivity) (Nat.cast_le.mpr ha))
  · rw [if_neg he]
    rw [not_ne_iff.mp he,sub_self,abs_zero]

lemma sqrt_le_pow (n : ℕ) : √((n:ℝ)+1) ≤ 2^n := by
  have h : (n:ℝ)+1 ≤ 2^n := by exact_mod_cast Nat.lt_two_pow_self (n:=n)
  have hs : √((n:ℝ)+1) ≤ n+1 := by
    rw [sqrt_le_iff]
    constructor
    · positivity
    nlinarith [Nat.cast_nonneg (α:=ℝ) n]
  exact hs.trans h

lemma sqrt_le_X (hx : 2^n*(M+1) ≤ X) : √((n:ℝ)+1) ≤ X :=
  (sqrt_le_pow n).trans (by exact_mod_cast (barrier hx).2)

lemma pack {a b c k C : ℝ} (hd : 0 < d) (hx : 0 < X) (hk : 0 ≤ k) (hl : k ≤ X)
    (h₁ : |a - d*b| ≤ d * (1/(X:ℝ))) (h₂ : k * |a - d*c| ≤ d * C) :
    k * |b-c| ≤ C+1 := by
  have he := mul_le_mul_of_nonneg_left (abs_sub_le (d*b) a (d*c)) hk
  rw [abs_sub_comm (d*b) a,←mul_sub,abs_mul,abs_of_nonneg (Nat.cast_nonneg d)] at he
  have hu : k * |a-d*b| ≤ d := by
    apply (mul_le_mul_of_nonneg_left h₁ hk).trans
    calc k * (d * (1/(X:ℝ))) ≤ X * (d * (1/(X:ℝ))) :=
            mul_le_mul_of_nonneg_right hl (by positivity)
         _ = (d:ℝ) := by field_simp
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (d:ℝ))
  linarith

theorem dilation (α : Type*) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ {F : ℕ → ℕ} {p M n d X Y : ℕ} {S R : α → α} {l : ℕ → α} {g : α → ℝ},
    Label F M S l → clock F p → Scale p S d R → Test g → 2^n*(M+1) ≤ X → X ≤ Y → Y ≤ 6*X →
    ∀ w : Bool, √((n:ℝ)+1) * |H w (g ∘ l) (d*X) (d*Y) - H w (g ∘ R ∘ l) X Y| ≤ C := by
  obtain ⟨C,hC,hb⟩ := rows_bound α
  refine ⟨C+1,by linarith,fun {F} {p M n d X Y} {S R} {l} {g} hl hf hd hg hx hxy hy w => ?_⟩
  have hp := (Nat.zero_le M).trans_lt (barrier hx).1
  have hp' := (hd.bound hf).1
  apply pack hp' hp (sqrt_nonneg _) (sqrt_le_X hx) (H_digits w (hg.pre l) hp' hp hxy)
  rw [show (d:ℝ) * H w (g ∘ R ∘ l) X Y = ∑ _ ∈ range d, H w (g ∘ R ∘ l) X Y by simp,
      ←sum_sub_distrib]
  apply le_trans (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (sqrt_nonneg _))
  rw [mul_sum,show (d:ℝ) * C = ∑ _ ∈ range d,C by simp]
  apply sum_le_sum
  intro r hr
  apply (mul_le_mul_of_nonneg_left (H_discrepancy w hg hp) (sqrt_nonneg _)).trans
  rw [←mul_assoc]
  exact (mul_le_mul_of_nonneg_right (hb hl hf hd (mem_range.mp hr) hx hy) (by positivity)).trans
    (by field_simp;exact le_rfl)

end
end CollatzVisits.Passage
