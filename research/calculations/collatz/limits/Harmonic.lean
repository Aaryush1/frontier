import UniformWindow

/-!
# Harmonic sums on dyadic intervals
-/
open Finset Real CollatzConjecture
namespace CollatzVisits.Transfer
open CollatzVisits.Twins
noncomputable section


def H (f : ℕ → ℝ) (a b : ℕ) := ∑ i ∈ Ico a b, f i / i

def J (f : ℕ → ℝ) (m w : ℕ) := H f (2^m) (2^(m+w))

def ones : ℕ → ℝ := fun _ ↦ 1

lemma test_ones (M : ℕ) : Test M ones := ⟨fun _ ↦ zero_le_one,fun _ ↦ le_rfl,fun _ _ ↦ rfl⟩

variable {a b c M : ℕ} {f : ℕ → ℝ}

lemma H_add (f : ℕ → ℝ) (ab : a ≤ b) (bc : b ≤ c) :
    H f a b + H f b c = H f a c :=
  sum_Ico_consecutive _ ab bc

lemma H_bounds (hf : ∀ i, 0 ≤ f i ∧ f i ≤ 1) (a b : ℕ) :
    0 ≤ H f a b ∧ H f a b ≤ H ones a b := by
  exact ⟨sum_nonneg fun i _ ↦ div_nonneg (hf i).1 (by positivity),
         sum_le_sum fun i _ ↦ div_le_div_of_nonneg_right (hf i).2 (by positivity)⟩

lemma H_single (ha : 0 < a) :
    1/2 ≤ H ones a (2*a) ∧ H ones a (2*a) ≤ 1 := by
  have hp : (0:ℝ) < a := by exact_mod_cast ha
  have eq (z : ℝ) : ∑ _ ∈ Ico a (2*a), z = a * z := by
    rw [sum_const,nsmul_eq_mul,Nat.card_Ico,show 2*a-a = a by omega]
  constructor
  · have e : 1/(2:ℝ) = ∑ _ ∈ Ico a (2*a), 1/(2*(a:ℝ)) := by rw [eq];field_simp
    rw [e]
    apply sum_le_sum
    intro i hi
    obtain ⟨hl,hr⟩ := mem_Ico.mp hi
    have ip : 0 < i := by omega
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hr.le)
  have e : (∑ _ ∈ Ico a (2*a), 1/(a:ℝ)) = 1 := by rw [eq];field_simp
  apply le_trans _ e.le
  apply sum_le_sum
  intro i hi
  exact one_div_le_one_div_of_le hp (by exact_mod_cast (mem_Ico.mp hi).1)

lemma H_short (hf : ∀ i, 0 ≤ f i ∧ f i ≤ 1) (ha : 0 < a) (hb : b ≤ 2*a) :
    0 ≤ H f a b ∧ H f a b ≤ 1 := by
  refine ⟨(H_bounds hf a b).1,?_⟩
  by_cases ab : a ≤ b
  · have h1 := (H_bounds hf b (2*a)).1
    linarith [H_add f ab hb,(H_single ha).2,(H_bounds hf a (2*a)).2]
  simp [H,Ico_eq_empty_of_le (by omega : b ≤ a)]

lemma two_shift (m w : ℕ) : 2^m ≤ 2^(m+w) :=
  Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _)

lemma J_add (f : ℕ → ℝ) (m w v : ℕ) : J f m (w+v) = J f m w + J f (m+w) v := by
  unfold J
  rw [←add_assoc,H_add f (two_shift m w) (two_shift _ v)]

lemma J_zero (f : ℕ → ℝ) (m : ℕ) : J f m 0 = 0 := by simp [J,H]

lemma J_ones (m w : ℕ) : (w:ℝ)/2 ≤ J ones m w ∧ J ones m w ≤ w := by
  induction w with
  | zero => simp [J_zero]
  | succ w ih =>
    rw [J_add,Nat.cast_succ]
    have h : 1/2 ≤ J ones (m+w) 1 ∧ J ones (m+w) 1 ≤ 1 := by
      unfold J
      rw [pow_succ']
      exact H_single (by positivity)
    constructor <;> linarith

lemma J_size (hf : ∀ i, 0 ≤ f i ∧ f i ≤ 1) (m w : ℕ) :
    0 ≤ J f m w ∧ J f m w ≤ w :=
  ⟨(H_bounds hf _ _).1,(H_bounds hf _ _).2.trans (J_ones m w).2⟩

lemma J_shift (hf : ∀ i, 0 ≤ f i ∧ f i ≤ 1) (m w d : ℕ) :
    |J f (m+d) w - J f m w| ≤ d := by
  have eq : J f m d + J f (m+d) w = J f m w + J f (m+w) d := by
    rw [←J_add,←J_add,add_comm d w]
  have h₁ := J_size hf m d
  have h₂ := J_size hf (m+w) d
  exact abs_le.mpr ⟨by linarith,by linarith⟩

lemma J_lip (hf : ∀ i, 0 ≤ f i ∧ f i ≤ 1) (m n w : ℕ) :
    |J f m w - J f n w| ≤ |(m:ℝ)-n| := by
  wlog le : n ≤ m generalizing m n
  · rw [abs_sub_comm,abs_sub_comm (m:ℝ)]
    exact this n m (by omega)
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le le
  simpa using J_shift hf n w d

end
end CollatzVisits.Transfer
