import ScaleLink

/-!
# Compare integer multiples of powers of two and three

Use the shortcut clock with a initial steps on the left. Also prescribe
the final difference b in the numbers of odd departures.
-/
open Finset Real CollatzConjecture
namespace CollatzVisits.Transfer
open CollatzVisits.Twins
noncomputable section


def cost (a b n x y : ℕ) : ℝ :=
  mismatch (odds a x) b n (T^[a] x) y

lemma cost_formula (a b n x y : ℕ) :
    cost a b n x y = if T^[a+n] x = T^[n] y ∧ odds (a+n) x = b + odds n y then 0 else 1 := by
  rw [cost,mismatch,odds_cat,show T^[a+n] x = T^[n] (T^[a] x) by
    rw [add_comm,Function.iterate_add_apply]]

lemma cost_nonneg (a b n x y : ℕ) : 0 ≤ cost a b n x y := by
  rw [cost_formula];split <;> norm_num

lemma cost_ordinary {a b n x y : ℕ} (hz : cost a b n x y = 0) :
    collatzStep^[a+b+2*n] x = collatzStep^[2*n] y := by
  rw [cost_formula] at hz
  split at hz
  next h =>
    have he := (ordinary (a+n) x).trans (h.1.trans (ordinary n y).symm)
    have h1 := odds_le n y
    obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le (show n + odds n y ≤ 2*n by omega)
    rw [show a+b+2*n=d+(a+n+odds (a+n) x) by omega,show 2*n=d+(n+odds n y) by omega,
      Function.iterate_add_apply,he,←Function.iterate_add_apply]
  norm_num at hz

def row (a b n B u v i : ℕ) : ℝ :=
  cost a b n (2^a * (B+i) + u) (3^b * (B+i) + v)

lemma row_bound {C : ℝ} (bound : WalkBound C)
    (a b n B u v : ℕ) (hu : u < 2^a) (hv : v < 3^b) :
    √((n:ℝ)+1) * (∑ i ∈ range (2^n), row a b n B u v i) ≤
      (2:ℝ)^n * C * (|(odds a u:ℝ)-b| + √((2:ℝ)*b+1)) := by
  have h1 : T^[a] u < 3^(odds a u) := by
    simpa using dyadic_cap (m:=u) (k:=a) (N:=1) (by simpa)
  have h2 : 3^(min (odds a u) b) ≤ 2^(2*b) := by
    rw [pow_mul]
    exact (Nat.pow_le_pow_right (by decide) (min_le_right _ _)).trans
      (Nat.pow_le_pow_left (by decide) _)
  have h := compare_both bound n (2*b) B (odds a u) b _ _ h1 hv h2
  push_cast at h
  have e (i) : row a b n B u v i =
      mismatch (odds a u) b n (ray (odds a u) (T^[a] u) B i) (ray b v B i) := by
    rw [row,cost,(separate a u (B+i)).1,(separate a u (B+i)).2]
    rfl
  simpa only [e] using h

lemma longer_rows {C : ℝ} (bound : WalkBound C)
    (a b n r B u v : ℕ) (hu : u < 2^a) (hv : v < 3^b) (hr : n ≤ r) :
    √((n:ℝ)+1) * (∑ i ∈ range (2^r), row a b n B u v i) ≤
      (2:ℝ)^r * C * (|(odds a u:ℝ)-b| + √((2:ℝ)*b+1)) := by
  induction r,hr using Nat.le_induction generalizing B with
  | base => exact row_bound bound a b n B u v hu hv
  | succ r hr ih =>
    have e (i) : row a b n B u v (2^r+i) = row a b n (B+2^r) u v i := by simp [row,add_assoc]
    rw [pow_succ,mul_two,sum_range_add,mul_add,pow_succ]
    simp_rw [e]
    linarith [ih B,ih (B+2^r)]

end
end CollatzVisits.Transfer
