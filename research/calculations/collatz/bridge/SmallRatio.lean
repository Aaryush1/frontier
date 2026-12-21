import PrefixScale

/-!
# Ratios of binary and ternary powers just above one

A compactness argument suffices. No irrationality measure is assumed.
-/
open Finset Real CollatzConjecture
namespace CollatzVisits.Transfer
open CollatzVisits.Twins
noncomputable section


open Filter Topology

def ratio (a b : ℕ) : ℝ := 2^a / 3^b

lemma ratio_pos (a b : ℕ) : 0 < ratio a b := by unfold ratio; positivity

lemma ratio_ne_one (a b : ℕ) (hb : 0 < b) : ratio a b ≠ 1 := by
  intro e
  have h : (2:ℝ)^a = 3^b := (div_eq_one_iff_eq (by positivity)).mp e
  have he : (2:ℕ)^a = 3^b := by exact_mod_cast h
  exact (by decide : ¬3 ∣ (2:ℕ)) (Nat.prime_three.dvd_of_dvd_pow
    (show 3 ∣ 2^a by rw [he];exact dvd_pow_self _ hb.ne'))

lemma ratio_add (a b c d : ℕ) :
    ratio (a+c) (b+d) = ratio a b * ratio c d := by
  unfold ratio
  rw [pow_add,pow_add,mul_div_mul_comm]

lemma ratio_pows (a b j : ℕ) : ratio (a*j) (b*j) = ratio a b ^ j := by
  unfold ratio
  rw [pow_mul,pow_mul,div_pow]

lemma ratio_near (ε : ℝ) (he : 0 < ε) :
    ∃ a b, 0 < b ∧ ratio a b < 1+ε ∧ 1 < (1+ε)*ratio a b := by
  choose k hk using fun i : ℕ ↦ exists_nat_pow_near
    (show (1:ℝ) ≤ 3^i from one_le_pow₀ (by norm_num)) (by norm_num : (1:ℝ) < 2)
  have step : Monotone k := by
    intro i j hij
    by_contra! h
    have heq := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show k j + 1 ≤ k i from h)
    have := (hk i).1.trans (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 3) hij)
    exact not_lt_of_ge (heq.trans this) (hk j).2
  let f : ℕ → ℝ := fun i ↦ ratio (k i) i
  have hf : ∀ i, f i ∈ Set.Icc (1/2:ℝ) 1 := by
    intro i
    obtain ⟨h,g⟩ := hk i
    rw [pow_succ] at g
    exact ⟨(le_div_iff₀ (by positivity : (0:ℝ) < 3^i)).mpr (by linarith),
      (div_le_one (by positivity : (0:ℝ) < 3^i)).mpr h⟩
  obtain ⟨x,_,φ,hφ,ht⟩ := isCompact_Icc.tendsto_subseq hf
  obtain ⟨t,h⟩ := Metric.tendsto_atTop.mp ht (ε/4) (by positivity)
  let i := φ t
  let j := φ (t+1)
  have ij : i < j := hφ (Nat.lt_succ_self t)
  have h₁ : |f i - x| < ε/4 := by simpa [Real.dist_eq,i] using h t le_rfl
  have h₂ : |f j - x| < ε/4 := by simpa [Real.dist_eq,j] using h (t+1) (Nat.le_succ t)
  have di := abs_lt.mp h₁
  have dj := abs_lt.mp h₂
  have e : ratio (k j - k i) (j-i) = f j / f i := by
    apply (eq_div_iff (ratio_pos (k i) i).ne').mpr
    unfold f
    rw [←ratio_add,Nat.sub_add_cancel (step ij.le),Nat.sub_add_cancel ij.le]
  have hip := (hf i).1
  have hjp := (hf j).1
  have hip' : (0:ℝ) < f i := by linarith
  refine ⟨k j-k i,j-i,Nat.sub_pos_of_lt ij,?_⟩
  rw [e,←mul_div_assoc]
  exact ⟨(div_lt_iff₀ hip').mpr (by nlinarith),(lt_div_iff₀ hip').mpr (by nlinarith)⟩

lemma small_ratio (ε : ℝ) (he : 0 < ε) :
    ∃ a b, 1 < ratio a b ∧ ratio a b < 1+ε := by
  obtain ⟨a,b,hb,hle,hge⟩ := ratio_near ε he
  rcases lt_or_gt_of_ne (ratio_ne_one a b hb) with lt|gt
  · let y := (ratio a b)⁻¹
    have h : 1 < y := (one_lt_inv₀ (ratio_pos a b)).mpr lt
    have top : y < 1+ε := (inv_lt_iff_one_lt_mul₀ (ratio_pos a b)).mpr (by linarith)
    obtain ⟨j,h₁,h₂⟩ := exists_nat_pow_near (by norm_num : (1:ℝ) ≤ 2) h
    have e : ratio (a*j+1) (b*j) = 2 / y^j := by
      rw [show ratio (a*j+1) (b*j) = ratio (a*j) (b*j)*2 by
        unfold ratio; rw [pow_succ]; ring,ratio_pows]
      simp [y,div_eq_mul_inv,mul_comm]
    refine ⟨a*j+1,b*j,?_⟩
    rw [e]
    have yp : 0 < y^j := by exact pow_pos (by linarith) _
    have hn : y^j ≠ 2 := by
      intro heq
      have u : ratio (a*j+1) (b*j) = 1 := by rw [e,heq];norm_num
      by_cases hz : j = 0
      · simp [hz] at heq
      exact ratio_ne_one _ _ (Nat.mul_pos hb (Nat.pos_of_ne_zero hz)) u
    rw [pow_succ] at h₂
    exact ⟨(lt_div_iff₀ yp).mpr (by linarith [lt_of_le_of_ne h₁ hn]),
      (div_lt_iff₀ yp).mpr (by nlinarith)⟩
  exact ⟨a,b,gt,hle⟩

end
end CollatzVisits.Transfer
