import PassageWeights
/-!
# A dyadic summation lemma for bounded real tests
-/
open Finset Real
namespace CollatzVisits.Passage
noncomputable section

variable {f : ℕ → ℝ} {B N X : ℕ} {D r : ℝ}

lemma interval_le (hf : ∀ i, |f i| ≤ 1) (X Y : ℕ) :
    |∑ i ∈ Ico X Y,f i| ≤ ↑(Y-X:ℕ) := by
  apply (abs_sum_le_sum_abs _ _).trans
  exact (sum_le_sum (fun i _ => hf i)).trans (by simp)

lemma partial_le (hf : ∀ i, |f i| ≤ 1) : |∑ i ∈ range N,f i| ≤ (N:ℝ) := by
  simpa using interval_le hf 0 N

lemma split_half (hf : ∀ i, |f i| ≤ 1) (he : X = N/2) :
    |∑ i ∈ range N,f i| ≤ |∑ i ∈ range X,f i| + |∑ i ∈ Ico X (2*X),f i| + 1 := by
  rw [←sum_range_add_sum_Ico f (by omega : 2*X ≤ N),
      ←sum_range_add_sum_Ico f (by omega : X ≤ 2*X)]
  apply (abs_add_le _ _).trans
  refine add_le_add (abs_add_le _ _) ?_
  exact (interval_le hf _ _).trans (by exact_mod_cast (show N-2*X ≤ 1 by omega))

lemma partial_sum (hf : ∀ i, |f i| ≤ 1) (hp : 0 < B) (hr : 0 ≤ r) (hb : r ≤ B)
    (hd : 1 ≤ D) (hs : ∀ X : ℕ, B ≤ X → r * |∑ i ∈ Ico X (2*X),f i| ≤ D*X) (N : ℕ) :
    r * |∑ i ∈ range N,f i| ≤ 2*D*N + 2*r*B := by
  induction N using Nat.strong_induction_on with
  | h N ih =>
    have hd' : 0 ≤ D := by linarith
    let X := N/2
    by_cases hx : B ≤ X
    · have hX : X < N := by unfold X at *;omega
      have hu : 2*(X:ℝ) ≤ N := by exact_mod_cast (show 2*X ≤ N by unfold X;omega)
      have h₁ := le_mul_of_one_le_left (Nat.cast_nonneg (α:=ℝ) X) hd
      have h₂ : (B:ℝ) ≤ X := by exact_mod_cast hx
      apply (mul_le_mul_of_nonneg_left (split_half hf (N:=N) (X:=X) rfl) hr).trans
      linarith [ih X hX,hs X hx,mul_le_mul_of_nonneg_left hu hd']
    have hu : (N:ℝ) ≤ 2*B := by exact_mod_cast (show N ≤ 2*B by unfold X at *;omega)
    apply (mul_le_mul_of_nonneg_left ((partial_le hf).trans hu) hr).trans
    linarith [mul_nonneg hd' (Nat.cast_nonneg (α:=ℝ) N)]

lemma to_prefix (hf : ∀ i, |f i| ≤ 1) (hp : 0 < B) (hr : 0 ≤ r) (hb : r ≤ B)
    (hd : 1 ≤ D) (hs : ∀ X : ℕ, B ≤ X → r * |H false f X (2*X)| ≤ D)
    (hn : r * B ≤ N) : r * |∑ i ∈ range N,f i| ≤ 4*D*N := by
  have ha (X : ℕ) (hx : B ≤ X) : r * |∑ i ∈ Ico X (2*X),f i| ≤ D*X := by
    have hp' : 0 < X := hp.trans_le hx
    have h := hs X hx
    rwa [H_count,abs_div,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) X),←mul_div_assoc,
         div_le_iff₀ (by positivity : 0 < (X:ℝ))] at h
  linarith [partial_sum hf hp hr hb hd ha N,le_mul_of_one_le_left (Nat.cast_nonneg (α:=ℝ) N) hd]

end
end CollatzVisits.Passage
