import PassageLabel
/-!
# An elementary small-ratio estimate for finite-time phases

Two powers crossing an integer ratio can approximate it from either
side when their quotient is close to 1. All estimates use natural numbers.
-/
open Finset
namespace CollatzVisits.Passage
noncomputable section

def Near (K x y : ℕ) := y ≤ x ∧ K*x ≤ (K+1)*y

variable {K x y u v : ℕ}

lemma bernoulli_nat (h : y < x) (j : ℕ) : (y+j)*y^j ≤ y*x^j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ,pow_succ,←mul_assoc y]
    apply le_trans _ (Nat.mul_le_mul_right x ih)
    calc (y+(j+1)) * (y^j*y) ≤ (y+j) * y^j * (y+1) := by
          nlinarith [Nat.zero_le (j*y^j)]
         _ ≤ _ := Nat.mul_le_mul_left _ h

lemma crossing (hu : 0 < u) (hv : u ≤ v) (hy : 0 < y) (hx : y < x) (hk : K*x ≤ (K+1)*y) :
    ∃ j : ℕ, j ≤ y*v ∧ Near K (x^(j+1)*u) (y^(j+1)*v) ∧ Near K (y^j*v) (x^j*u) := by
  have he : ∃ j : ℕ, y^j*v < x^j*u := by
    refine ⟨y*v,?_⟩
    have h := bernoulli_nat hx (y*v)
    have e := Nat.mul_le_mul_left y (le_mul_of_one_le_right (Nat.zero_le (x^(y*v))) hu)
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le y)
    have hp : 0 < y*y^(y*v) := by positivity
    linarith
  let t := Nat.find he
  have ht : y^t*v < x^t*u := Nat.find_spec he
  have ht0 : t ≠ 0 := by
    intro hz
    rw [hz,pow_zero,pow_zero,one_mul,one_mul] at ht
    omega
  obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero ht0
  have hl : x^j*u ≤ y^j*v := le_of_not_gt (Nat.find_min he (show j < t by omega))
  rw [hj,pow_succ',pow_succ',mul_assoc,mul_assoc] at ht
  have hm : j ≤ y*v := by
    have e : x^j ≤ y^j*v := le_trans (le_mul_of_one_le_right (Nat.zero_le _) hu) hl
    have h := (bernoulli_nat hx j).trans (Nat.mul_le_mul_left y e)
    have hp : 0 < y^j := by positivity
    have h' : (y+j)*y^j ≤ y*v*y^j := by linarith
    have := Nat.le_of_mul_le_mul_right h' hp
    omega
  refine ⟨j,hm,?_,?_⟩
  · unfold Near
    rw [pow_succ',pow_succ',mul_assoc,mul_assoc]
    refine ⟨ht.le,?_⟩
    rw [←mul_assoc K x,←mul_assoc (K+1) y]
    exact Nat.mul_le_mul hk hl
  refine ⟨hl,?_⟩
  apply Nat.le_of_mul_le_mul_left _ hy
  have h1 := Nat.mul_le_mul_left K ht.le
  have h2 := Nat.mul_le_mul_right (x^j*u) hk
  linarith

end
end CollatzVisits.Passage
