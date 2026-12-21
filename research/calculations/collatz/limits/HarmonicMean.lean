import HarmonicWindows

/-!
# Comparison of normalized harmonic means
-/
open Finset Real CollatzConjecture
namespace CollatzVisits.Transfer
open CollatzVisits.Twins
noncomputable section


def hmean (f : ℕ → ℝ) (m w : ℕ) := J f m w / J ones m w

def center (f : ℕ → ℝ) (a Q : ℕ) := hmean f (a+8*Q^4) (Q^3)

variable {M m k w Q a : ℕ} {D ε z : ℝ} {f : ℕ → ℝ}

lemma J_pos (m : ℕ) (hw : 0 < w) : 0 < J ones m w :=
  lt_of_lt_of_le (by positivity) (J_ones m w).1

lemma hmean_eq (f : ℕ → ℝ) (m : ℕ) (hw : 0 < w) :
    hmean f m w * J ones m w = J f m w :=
  div_mul_cancel₀ _ (J_pos _ hw).ne'

lemma Test.hmean_mem (p : Test M f) (m : ℕ) (hw : 0 < w) :
    0 ≤ hmean f m w ∧ hmean f m w ≤ 1 := by
  have h := H_bounds (f:=f) (fun i ↦ ⟨p.lo i,p.hi i⟩) (2^m) (2^(m+w))
  exact ⟨div_nonneg h.1 (J_pos _ hw).le,(div_le_one (J_pos _ hw)).mpr h.2⟩

lemma hmean_control (f : ℕ → ℝ) (m : ℕ) (hw : 0 < w) :
    |hmean f m w - z| ≤ ε ↔ |J f m w - z * J ones m w| ≤ ε * J ones m w := by
  rw [←mul_le_mul_iff_of_pos_right (J_pos m hw),←abs_of_pos (J_pos m hw),←abs_mul,
    abs_of_pos (J_pos m hw),sub_mul,hmean_eq f m hw]

lemma residual_bound {x y u v e : ℝ} (hz : 0 ≤ z ∧ z ≤ 1) (he : z*v = y)
    (h₁ : |x-y| ≤ e) (h₂ : |u-v| ≤ e) :
    |x-z*u| ≤ 2*e := by
  have h : |z*(u-v)| ≤ e := by
    rw [abs_mul,abs_of_nonneg hz.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) hz.2).trans h₂
  rw [mul_sub,he,abs_sub_comm] at h
  rw [two_mul]
  exact (abs_sub_le _ _ _).trans (add_le_add h₁ h)

lemma WindowBound.compare (h : WindowBound D) (hd : 1 ≤ D) (hq : 2 ≤ Q)
    (hM : M ≤ 2^(a+Q^4)) (p : Test M f) (hk : a+8*Q^4 ≤ k) (hkm : k ≤ m)
    (hm : m ≤ k+160*Q^4) :
    |hmean f m (Q^3) - hmean f k (Q^3)| ≤ 4*D/Q := by
  have qp : 0 < Q := by omega
  have wp : 0 < Q^3 := by positivity
  have dp : 0 ≤ D := by linarith
  have h₁ := h Q M a hq hM f p m k hk hkm hm
  have h₂ := h Q M a hq hM ones (test_ones M) m k hk hkm hm
  apply (hmean_control _ _ wp).mpr
  apply (residual_bound (p.hmean_mem _ wp) (hmean_eq _ _ wp) h₁ h₂).trans
  have e : 2*(D*(Q:ℝ)^2) = 4*D/Q * (↑(Q^3:ℕ)/2) := by
    push_cast
    field_simp
    ring
  rw [e]
  exact mul_le_mul_of_nonneg_left (J_ones m _).1 (by positivity)

lemma hmean_join (f : ℕ → ℝ) (m : ℕ) (hw : 0 < w) (d : ℕ) (hd : 0 < d)
    (le : ∀ i < d, |hmean f (m+i*w) w - z| ≤ ε) :
    |hmean f m (d*w) - z| ≤ ε := by
  suffices h : ∀ n ≤ d, |J f m (n*w) - z * J ones m (n*w)| ≤ ε * J ones m (n*w) from
    (hmean_control _ _ (by positivity)).mpr (h d le_rfl)
  intro n hn
  induction n with
  | zero => simp [J_zero]
  | succ n ih =>
    have h1 := ih (by omega)
    have h2 := (hmean_control _ _ hw).mp (le n hn)
    rw [Nat.succ_mul,J_add,J_add ones,mul_add,mul_add,add_sub_add_comm]
    exact (abs_add_le _ _).trans (add_le_add h1 h2)

theorem WindowBound.double (h : WindowBound D) (hd : 1 ≤ D) (hq : 2 ≤ Q)
    (hM : M ≤ 2^(a+Q^4)) (p : Test M f) :
    |center f a (2*Q) - center f a Q| ≤ 4*D/Q := by
  have h3 : Q^3 ≤ Q^4 := Nat.pow_le_pow_right (by omega) (by decide)
  have qp : 0 < Q := by omega
  unfold center
  rw [mul_pow 2 Q 3,mul_pow 2 Q 4]
  apply hmean_join _ _ (by positivity) _ (by decide)
  intro i hi
  have h8 : i*Q^3 ≤ 8*Q^4 := Nat.mul_le_mul hi.le h3
  exact h.compare hd hq hM p le_rfl (by norm_num;omega) (by norm_num;omega)

end
end CollatzVisits.Transfer
