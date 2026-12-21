import RampMean
/-!
# Periodic second moments on geometric progressions

Sample gaps k,3k,9k,... for any odd signed k. Separate the even and
odd indices, which traverse two entire residue classes modulo eight.
-/
open Finset Real
namespace CollatzVisits.Twins
noncomputable section

lemma square_residue (n m : ℕ) (k d : ℤ) :
    run n sqH (m,k+2^n*d) = run n sqH (m,k) := by
  induction n generalizing m k d with
  | zero => rfl
  | succ n ih =>
    have parity : (k+2^(n+1)*d)%2 = k%2 := by
      rw [pow_succ,show (2:ℤ)^n*2*d=2*(2^n*d) by ring]
      omega
    have step (c v : ℤ) :
        (c*(k+2^(n+1)*d)+v)/2 = (c*k+v)/2+2^n*(c*d) := by
      rw [show c*(k+2^(n+1)*d)+v = c*k+v+2*(2^n*(c*d)) by ring]
      omega
    have hl : (k+2^(n+1)*d)/2 = k/2+2^n*d := by simpa using step 1 0
    have hr : (3*(k+2^(n+1)*d)+1-3^m)/2 = (3*k+1-3^m)/2+2^n*(3*d) := by
      simpa only [← add_sub_assoc] using step 3 (1-3^m)
    have hℓ := step 3 1
    have hr' : (1-3*(k+2^(n+1)*d))/2 = (1-3*k)/2+2^n*(-3*d) := by
      simpa only [neg_mul,neg_add_eq_sub] using step (-3) 1
    have hr'' : (k+2^(n+1)*d-3^(m-1))/2 = (k-3^(m-1))/2+2^n*d := by
      simpa only [one_mul,← sub_eq_add_neg] using step 1 (-(3^(m-1)))
    simp only [run_succ,left,right,parity,hl,hr,hℓ,hr',hr'']
    split_ifs <;> simp only [ih]

def cloud (n : ℕ) (k : ℤ) (j : ℕ) := run n sqH (0,k*3^j)

lemma cloud_period (n : ℕ) (k : ℤ) (j : ℕ) :
    cloud n k (j+2^(n+1)) = cloud n k j := by
  obtain ⟨u,_,he⟩ := nine_increment n
  have h : (3:ℤ)^(2^(n+1)) = 1 + 2^(n+3)*u := by
    rw [pow_succ' 2 n,pow_mul]
    exact he
  unfold cloud
  rw [pow_add 3,h,show k*(3^j*(1+2^(n+3)*u))=k*3^j+2^n*(8*k*3^j*u) by ring,
    square_residue]

lemma cloud_mean (n : ℕ) {k : ℤ} (hk : Odd k) :
    2^(n+1) * (((n:ℝ)-3)/2) ≤ ∑ j ∈ range (2^(n+1)), cloud n k j := by
  have h0 := spread_mean n n 0 3 le_rfl _ (mix.nine hk)
  have h1 := spread_mean n n 0 3 le_rfl _ (mix.nine (hk.mul (show Odd (3:ℤ) by decide)))
  have he (j : ℕ) : k*3^(2*j+0) = k*9^j := by rw [add_zero,pow_mul];rfl
  have ho (j : ℕ) : k*3^(2*j+1) = k*3*9^j := by
    rw [pow_succ',pow_mul,mul_assoc k 3];rfl
  rw [pow_succ' (2:ℕ),pair_split]
  simp only [cloud,he,ho]
  unfold spread at h0 h1
  push_cast at *
  rw [pow_succ]
  linarith

end
end CollatzVisits.Twins
