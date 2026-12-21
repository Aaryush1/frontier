import PowerWords

/-!
# Evaluating and separating shifted monomials

The valuations at 2 and 3 recover both sums of exponents. Thus a
constant ratio between monomials implies a simultaneous integral
relation modulo constants.
-/

namespace Vocabulary.SequenceLattice
open Finset Filter

variable {σ : Type} [Fintype σ]

def rationalPower (a b : ℤ) : ℚ := (2:ℚ)^a * 3^b

lemma rationalPower_ne (a b : ℤ) : rationalPower a b ≠ 0 := by
  unfold rationalPower
  positivity

lemma rationalPower_add (a b c d : ℤ) :
    rationalPower (a+b) (c+d) = rationalPower a c * rationalPower b d := by
  unfold rationalPower
  rw [zpow_add₀ (by norm_num : (2:ℚ) ≠ 0), zpow_add₀ (by norm_num : (3:ℚ) ≠ 0)]
  ring

lemma rationalPower_pow (a b : ℤ) (k : ℕ) :
    rationalPower a b ^ k = rationalPower (k*a) (k*b) := by
  induction k with
  | zero => simp [rationalPower]
  | succ k ih =>
    rw [pow_succ,ih,Nat.cast_succ,add_mul,add_mul,one_mul,one_mul,rationalPower_add]

def exponent (A : σ → ℕ → ℤ) (e : σ →₀ ℕ) (n : ℕ) : ℤ :=
  ∑ j, (e j : ℤ) * A j n

lemma monomial_formula (A B : σ → ℕ → ℤ) (e : σ →₀ ℕ) (n : ℕ) :
    powerMonomial A B e n = rationalPower (exponent A e n) (exponent B e n) := by
  classical
  unfold powerMonomial exponent
  rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  suffices h : ∀ S : Finset σ, ∏ j ∈ S, powerVariable A B j n ^ (e j) =
      rationalPower (∑ j ∈ S, (e j : ℤ)*A j n) (∑ j ∈ S, (e j : ℤ)*B j n) from h univ
  intro S
  induction S using Finset.induction_on with
  | empty => simp [rationalPower]
  | @insert j S hj ih =>
    rw [prod_insert hj,sum_insert hj,sum_insert hj,ih,rationalPower_add]
    exact congrArg (· * _) (rationalPower_pow (A j n) (B j n) (e j))

lemma val_two (a b : ℤ) : padicValRat 2 (rationalPower a b) = a := by
  have h₂ : padicValRat 2 (2:ℚ) = 1 := by
    simpa using padicValRat.self (p:=2) (by decide)
  have h₃ : padicValRat 2 (3:ℚ) = 0 := by
    have h := padicValRat.of_nat (p:=2) (n:=3)
    rw [padicValNat.eq_zero_of_not_dvd (by decide)] at h
    simpa using h
  unfold rationalPower
  rw [padicValRat.mul (by positivity) (by positivity),padicValRat.zpow,padicValRat.zpow,h₂,h₃]
  ring

lemma val_three (a b : ℤ) : padicValRat 3 (rationalPower a b) = b := by
  have h₂ : padicValRat 3 (2:ℚ) = 0 := by
    have h := padicValRat.of_nat (p:=3) (n:=2)
    rw [padicValNat.eq_zero_of_not_dvd (by decide)] at h
    simpa using h
  have h₃ : padicValRat 3 (3:ℚ) = 1 := by
    simpa using padicValRat.self (p:=3) (by decide)
  unfold rationalPower
  rw [padicValRat.mul (by positivity) (by positivity),padicValRat.zpow,padicValRat.zpow,h₂,h₃]
  ring

def FreePair (A B : σ → ℕ → ℤ) : Prop :=
  ∀ (r : σ → ℤ) (a b : ℤ),
    (∀ᶠ n in (hyperfilter ℕ : Filter ℕ),
      (∑ j, r j * A j n) = a ∧ (∑ j, r j * B j n) = b) → ∀ j, r j = 0

theorem no_ratio {A B : σ → ℕ → ℤ} (h : FreePair A B) :
    ∀ e f : σ →₀ ℕ, e ≠ f → ∀ c : ℚ, ¬ (∀ᶠ n in (hyperfilter ℕ : Filter ℕ),
      powerMonomial A B e n = c * powerMonomial A B f n) := by
  intro e f hef c he
  let r := fun j => (e j : ℤ) - f j
  have hr : ∀ j, r j = 0 := by
    apply h r (padicValRat 2 c) (padicValRat 3 c)
    filter_upwards [he] with n hn
    rw [monomial_formula,monomial_formula] at hn
    have hc : c ≠ 0 := by
      intro he'
      rw [he',zero_mul] at hn
      exact rationalPower_ne _ _ hn
    have h₂ := congrArg (padicValRat 2) hn
    have h₃ := congrArg (padicValRat 3) hn
    rw [padicValRat.mul hc (rationalPower_ne _ _),val_two,val_two] at h₂
    rw [padicValRat.mul hc (rationalPower_ne _ _),val_three,val_three] at h₃
    simp only [r,sub_mul,sum_sub_distrib]
    exact ⟨sub_eq_iff_eq_add.mpr h₂,sub_eq_iff_eq_add.mpr h₃⟩
  apply hef
  ext j
  exact_mod_cast sub_eq_zero.mp (hr j)

end Vocabulary.SequenceLattice
