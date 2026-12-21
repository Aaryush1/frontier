import ScaleVariance

/-!
# Two synchronized dyadic blocks with different slopes
-/
open Finset Real CollatzConjecture
namespace CollatzVisits.Transfer
open CollatzVisits.Twins
noncomputable section


def mismatch (a b n x y : ℕ) : ℝ :=
  if T^[n] x = T^[n] y ∧ a + odds n x = b + odds n y then 0 else 1

lemma mismatch_flip (a b n x y : ℕ) :
    mismatch a b n x y = mismatch b a n y x := by
  unfold mismatch; split <;> split <;> grind

def ray (a h B i : ℕ) := 3^a * (B+i) + h

lemma ray_line (a h B : ℕ) : line (ray a h B) := by
  refine ⟨3^a,3^a*B+h,Odd.pow (by decide),?_⟩
  intro i; unfold ray; ring

def WalkBound (C : ℝ) : Prop :=
  ∀ (n J : ℕ) (s : S), small J s →
    √((n:ℝ)+1) * run n live s ≤ C * (height s + √((J:ℝ)+1))

lemma compare_up {C : ℝ} (bound : WalkBound C)
    (n J B a m u v : ℕ) (hu : u < 3^a) (hv : v < 3^(m+a)) (ha : 3^a ≤ 2^J) :
    √((n:ℝ)+1) * (∑ i ∈ range (2^n), mismatch a (m+a) n (ray a u B i) (ray (m+a) v B i)) ≤
      (2:ℝ)^n * C * ((m:ℝ) + √((J:ℝ)+1)) := by
  let z : ℤ := v - (3:ℤ)^m * u
  have lo : ∀ i, linked (m,z) (ray a u B i) (ray (m+a) v B i) := by
    intro i
    simp only [linked,ray,z,pow_add]
    push_cast
    ring
  have vs : v ≤ 3^m * 2^J := by
    rw [pow_add] at hv
    exact hv.le.trans (Nat.mul_le_mul_left _ ha)
  have us : 3^m*u ≤ 3^m*2^J := Nat.mul_le_mul_left _ (hu.le.trans ha)
  have sm : small J (m,z) := by
    change z.natAbs ≤ 3^m*2^J
    have us' : (3:ℤ)^m * u ≤ ((3^m*2^J:ℕ):ℤ) := by exact_mod_cast us
    have vs' : (v:ℤ) ≤ ((3^m*2^J:ℕ):ℤ) := by exact_mod_cast vs
    have hn : 0 ≤ (3:ℤ)^m * u := by positivity
    unfold z; omega
  have eq (x y) : mismatch a (m+a) n x y = miss m n x y := by
    unfold mismatch miss
    simp only [show a + odds n x = m + a + odds n y ↔ odds n x = m + odds n y by omega]
  simp_rw [eq]
  rw [show (∑ i ∈ range (2^n), miss m n (ray a u B i) (ray (m+a) v B i)) =
      (2:ℝ)^n * run n live (m,z) from
    exact_walk _ _ _ _ (ray_line ..) (ray_line ..) lo, mul_left_comm, mul_assoc ((2:ℝ)^n)]
  exact mul_le_mul_of_nonneg_left (bound _ _ _ sm) (by positivity)

lemma compare_both {C : ℝ} (bound : WalkBound C)
    (n J B a b u v : ℕ) (hu : u < 3^a) (hv : v < 3^b) (hab : 3^(min a b) ≤ 2^J) :
    √((n:ℝ)+1) * (∑ i ∈ range (2^n), mismatch a b n (ray a u B i) (ray b v B i)) ≤
      (2:ℝ)^n * C * (|(a:ℝ)-b| + √((J:ℝ)+1)) := by
  rcases le_total a b with h|h
  · obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' h
    rw [min_eq_left h] at hab
    have e : |(a:ℝ)-↑(m+a)| = m := by
      rw [Nat.cast_add,show (a:ℝ)-(m+a) = -m by ring,abs_neg,abs_of_nonneg (by positivity)]
    rw [e]
    exact compare_up bound n J B a m _ _ hu hv hab
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' h
  rw [min_eq_right h] at hab
  have e : |(↑(m+b):ℝ)-b| = m := by simp
  simp_rw [mismatch_flip (m+b) b, e]
  exact compare_up bound n J B b m _ _ hv hu hab

end
end CollatzVisits.Transfer

