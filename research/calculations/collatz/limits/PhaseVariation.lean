import SmoothLaw
import TwinIntervals

/-!
# Uniform control inside a block of nearby ternary residues

Sum with harmonic weights by dividing into octaves. In each octave
the synchronous merger estimate applies on an odd-step progression.
-/
open Finset Real CollatzConjecture
namespace CollatzVisits.Transfer
open CollatzVisits.Twins
noncomputable section


variable {M Q j m a₀ : ℕ} {f : ℕ → ℝ} {K : ℝ}

def GapBound (K : ℝ) : Prop :=
  ∀ (n a d h L r : ℕ), Odd d → 2^(n/2) ≤ L → h ≤ 2^r →
    √((n:ℝ)+1) * failures T n a d h L ≤ K * √((r:ℝ)+1) * L

lemma gap_exists : ∃ K, 1 ≤ K ∧ GapBound K := by
  obtain ⟨K,hk,hg⟩ := synchronous_upper
  exact ⟨K,hk,hg T (Or.inl rfl)⟩

lemma Test.H_gap (p : Test M f) {A n d : ℕ} (hd : 0 < d) (hA : 2^n*M < A) (v h : ℕ) :
    |H (fun i ↦ f (d*i+v)) A (2*A) - H (fun i ↦ f (d*i+(v+h))) A (2*A)| ≤
    (failures T n (d*A+v) d h A : ℝ)/A := by
  have hp : 0 < A := by omega
  let a := d*A+v
  have eq : (failures T n (d*A+v) d h A : ℝ) =
      ∑ i ∈ range A, if T^[n] (a+d*i) ≠ T^[n] (a+d*i+h) then (1:ℝ) else 0 := by
    simp only [← sum_filter,failures,a,sum_const,nsmul_eq_mul,mul_one]
  unfold H
  rw [sum_Ico_eq_sum_range,sum_Ico_eq_sum_range,show 2*A-A=A by omega,←sum_sub_distrib,
    eq,sum_div]
  refine le_trans (abs_sum_le_sum_abs _ _) (sum_le_sum fun i _ ↦ ?_)
  have h1 : d*(A+i)+v = a+d*i := by unfold a;ring
  have h2 : d*(A+i)+(v+h) = a+d*i+h := by unfold a;ring
  dsimp only
  rw [h1,h2,←sub_div,abs_div,abs_of_nonneg (by positivity : (0:ℝ) ≤ ↑(A+i))]
  split
  · exact div_le_div₀ (by norm_num) (p.within _ _) (by positivity) (by simp)
  next he =>
    have high : 2^n*M < a+d*i := by
      have := Nat.le_mul_of_pos_left A hd
      unfold a; omega
    rw [p.along n _ high,p.along n _ (show 2^n*M < a+d*i+h by omega),not_not.mp he]
    simp

lemma gap_ratio (hk : 1 ≤ K) (g : GapBound K) (hq : 0 < Q)
    (hl : 4*Q^4 ≤ m) (a d h : ℕ) (hd : Odd d) (hh : h ≤ 3^(Q^2+1)) :
    (failures T (Q^4) a d h (2^m) : ℝ)/↑(2^m:ℕ) ≤ 3*K/Q := by
  have q : (1:ℝ) ≤ Q := by exact_mod_cast hq
  have P : 0 ≤ K := by linarith
  have hJ : h ≤ 2^(2*(Q^2+1)) := by
    rw [pow_mul]
    exact hh.trans (Nat.pow_le_pow_left (by decide) _)
  have hL : 2^(Q^4/2) ≤ 2^m := Nat.pow_le_pow_right (by decide) (by omega)
  have hi := g _ a _ _ _ _ hd hL hJ
  have A : (Q:ℝ)^2 ≤ √((↑(Q^4:ℕ):ℝ)+1) := by
    rw [Nat.cast_pow]
    exact le_sqrt_of_sq_le (by nlinarith)
  have B : √((↑(2*(Q^2+1):ℕ):ℝ)+1) ≤ 3*Q := by
    push_cast
    exact sqrt_le_iff.mpr ⟨by positivity,by nlinarith⟩
  have h1 := mul_le_mul_of_nonneg_right A
    (Nat.cast_nonneg (α:=ℝ) (failures T (Q^4) a d h (2^m)))
  have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left B P)
    (Nat.cast_nonneg (α:=ℝ) (2^m))
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < Q)
  linarith

lemma Test.one_octave (p : Test M f) (hk : 1 ≤ K) (g : GapBound K) (hq : 0 < Q)
    (hm : M ≤ 2^(a₀+Q^4)) (hl : a₀+4*Q^4 ≤ m) (v a : R3 j) (h₀ : v.val ≤ a.val)
    (h₁ : a.val ≤ v.val + 3^(Q^2+1)) :
    |sums f 1 j v m - sums f 1 j a m| ≤ 3*K/Q := by
  have hh : 2^(Q^4)*M < 2^m := by
    have hi := Nat.mul_le_mul_left (2^(Q^4)) hm
    rw [←pow_add] at hi
    have h : 0 < Q^4 := by positivity
    exact hi.trans_lt (Nat.pow_lt_pow_right (by decide) (by omega))
  obtain ⟨k,hk'⟩ := Nat.exists_eq_add_of_le h₀
  unfold sums J phase
  rw [pow_succ',hk']
  exact (p.H_gap (d:=3^j) (by positivity) hh v.val k).trans
    (gap_ratio hk g hq (show 4*Q^4 ≤ m by omega) _ _ _ (Odd.pow (by decide)) (by omega))

theorem Test.variation (p : Test M f) (hk : 1 ≤ K) (g : GapBound K) (hq : 0 < Q)
    (hm : M ≤ 2^(a₀+Q^4)) (hl : a₀+4*Q^4 ≤ m) (j w : ℕ) :
    LocalVariation (3^(Q^2+1)) (w*(3*K/Q)) (fun v ↦ sums f w j v m) := by
  intro v a hv ha
  dsimp only
  induction w with
  | zero => simp [sums,J_zero]
  | succ w ih =>
    have h : |sums f 1 j v (m+w) - sums f 1 j a (m+w)| ≤ 3*K/Q := by
      rcases le_total v.val a.val with h|h
      · exact p.one_octave hk g hq hm (by omega) v a h ha
      rw [abs_sub_comm]
      exact p.one_octave hk g hq hm (by omega) a v h hv
    unfold sums at *
    rw [J_add,J_add _ m w, Nat.cast_succ]
    have e := abs_le.mp ih
    have e' := abs_le.mp h
    exact abs_le.mpr ⟨by linarith,by linarith⟩

end
end CollatzVisits.Transfer
