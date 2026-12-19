import FormalConjectures.OEIS.«108569»
/-!
# A family of odd A108569 terms

We use the witness recorded by prabhavag in Formal Conjectures PR 8394,
checking its two factorizations. The common prime 7253 gives infinitely many
terms with no factor in the range 2 through 256. See also Tetif’s earlier
disproof in issue 7643 and PR 7644.
-/
namespace OpenProblemsAttempt

open OeisA108569
open scoped Nat

set_option maxRecDepth 65536 in
lemma phi_seed : φ 1162699874939 = 1158014212096 := by
  rw [show (1162699874939:ℕ)=257*(7253*623759) by decide,
    Nat.totient_mul_of_prime_of_not_dvd (by norm_num) (by decide),
    Nat.totient_mul_of_prime_of_not_dvd (by norm_num) (by decide),
    Nat.totient_prime (by norm_num)]

set_option maxRecDepth 65536 in
lemma phi_next : φ 2320714087035 = 1158014212096 := by
  rw [show (2320714087035:ℕ) = 7253*(7253*(173*(17*(3*5)))) by decide,
    Nat.totient_mul_of_prime_of_dvd (by norm_num) (by decide),
    Nat.totient_mul_of_prime_of_not_dvd (by norm_num) (by decide),
    Nat.totient_mul_of_prime_of_not_dvd (by norm_num) (by decide),
    Nat.totient_mul_of_prime_of_not_dvd (by norm_num) (by decide),
    Nat.totient_mul_of_prime_of_not_dvd (by norm_num) (by decide),
    Nat.totient_prime (by norm_num)]

lemma seed : A 1162699874939 := by
  refine ⟨by decide,?_⟩
  rw [phi_seed]
  exact phi_next.symm

lemma scale (p n : ℕ) (hp : p.Prime) (h : A n) (hd : p ∣ n) (hv : p ∣ φ n) :
    A (p*n) ∧ p ∣ p*n ∧ p ∣ φ (p*n) := by
  have ht := Nat.totient_mul_of_prime_of_dvd hp hd
  refine ⟨⟨Nat.mul_pos hp.pos h.1,?_⟩,dvd_mul_right _ _,by rw [ht]; exact dvd_mul_right _ _⟩
  rw [ht,← mul_add,Nat.totient_mul_of_prime_of_dvd hp (dvd_add hd hv),← h.2]

def v (k : ℕ) := 7253^k*1162699874939

lemma family (k : ℕ) : A (v k) ∧ 7253 ∣ v k ∧ 7253 ∣ φ (v k) := by
  induction k with
  | zero =>
    rw [v,pow_zero,one_mul]
    exact ⟨seed,by decide,phi_seed.symm ▸ (by decide : 7253 ∣ 1158014212096)⟩
  | succ k ih =>
    have e : v (k+1)=7253*v k := by rw [v,v,pow_succ',mul_assoc]
    rw [e]
    exact scale 7253 _ (by norm_num) ih.1 ih.2.1 ih.2.2

lemma large_terms (bound : ℕ) :
    ∃ i, 0 < i ∧ bound < a i ∧ Odd (a i) ∧ (a i).Coprime (Nat.factorial 256) := by
  let n := v bound
  let i := Nat.count A n
  have he : a i = n := Nat.nth_count (p:=A) (family bound).1
  have hl : bound+1 < n := by
    unfold n
    clear he i
    induction bound with
    | zero => decide
    | succ k ih =>
      rw [v,pow_succ',mul_assoc]
      unfold v at ih
      omega
  have hi : 0 < i := by
    by_contra! h
    rw [show i=0 by omega,a_0] at he
    omega
  refine ⟨i,hi,?_⟩
  rw [he]
  refine ⟨by omega,?_,?_⟩
  · exact Odd.mul (Odd.pow (by decide : Odd (7253:ℕ))) (by decide)
  · exact Nat.Coprime.mul_left
      ((by decide +kernel : Nat.Coprime 7253 (Nat.factorial 256)).pow_left _)
      (by decide +kernel)

theorem solution : ¬ (∀ n, 0 < n → Even (a n)) := by
  intro h
  obtain ⟨i,hi,_,ho,_⟩ := large_terms 0
  exact (Nat.not_even_iff_odd.mpr ho) (h i hi)
end OpenProblemsAttempt
#print axioms OpenProblemsAttempt.large_terms
