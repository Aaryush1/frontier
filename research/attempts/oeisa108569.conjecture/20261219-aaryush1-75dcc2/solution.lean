import FormalConjectures.OEIS.«108569»

/-!
The witness 5095354107 is recorded in the updated Formal Conjectures
catalog for A108569. We verify the factorizations and extend the witness
to a family of odd terms by repeated multiplication by three.
-/

namespace OpenProblemsAttempt

open OeisA108569
open scoped Nat

set_option maxRecDepth 65536 in
lemma seed : A 5095354107 ∧ 3 ∣ 5095354107 ∧ 3 ∣ φ 5095354107 := by
  have f : φ 5095354107 = 3393612288 := by
    rw [show 5095354107 = 3 * (1033 * 1644193) by decide,
        Nat.totient_mul_of_prime_of_not_dvd (by decide) (by decide),
        Nat.totient_mul_of_prime_of_not_dvd (by decide) (by decide),
        Nat.totient_prime (by norm_num)]
  have g : φ 8488966395 = 3393612288 := by
    rw [show 8488966395 = 3 * (5 * (7 * (13 * (19 * 327317)))) by decide,
        Nat.totient_mul_of_prime_of_not_dvd (by decide) (by decide),
        Nat.totient_mul_of_prime_of_not_dvd (by decide) (by decide),
        Nat.totient_mul_of_prime_of_not_dvd (by decide) (by decide),
        Nat.totient_mul_of_prime_of_not_dvd (by decide) (by decide),
        Nat.totient_mul_of_prime_of_not_dvd (by decide) (by decide),
        Nat.totient_prime (by norm_num)]
  refine ⟨⟨by decide, ?_⟩, by decide, f.symm ▸ (by decide : 3 ∣ 3393612288)⟩
  rw [f]
  exact g.symm

lemma triple {k : ℕ} (h : A k) (u : 3 ∣ k) (v : 3 ∣ φ k) :
    A (3*k) ∧ 3 ∣ 3*k ∧ 3 ∣ φ (3*k) := by
  have f := Nat.totient_mul_of_prime_of_dvd (show Nat.Prime 3 by decide) u
  refine ⟨⟨by exact Nat.mul_pos (by decide) h.1, ?_⟩, dvd_mul_right _ _, f.symm ▸ dvd_mul_right _ _⟩
  rw [f, ← Nat.mul_add, Nat.totient_mul_of_prime_of_dvd (by decide) (dvd_add u v), ← h.2]

lemma family (j : ℕ) :
    A (3^j * 5095354107) ∧ 3 ∣ 3^j * 5095354107 ∧ 3 ∣ φ (3^j * 5095354107) := by
  induction j with
  | zero => simpa using seed
  | succ j ih =>
    rw [pow_succ', mul_assoc]
    exact triple ih.1 ih.2.1 ih.2.2

theorem odd_terms (j : ℕ) : ∃ n > 0, a n = 3^j * 5095354107 ∧ Odd (a n) := by
  let k := 3^j * 5095354107
  have hk : A k := (family j).1
  have hx : a (Nat.count A k) = k := Nat.nth_count hk
  have hg : 1 < k := by
    have h1 : 0 < 3^j := by positivity
    unfold k
    omega
  have hn : Nat.count A k ≠ 0 := by
    intro he
    rw [he, a_0] at hx
    omega
  refine ⟨_, Nat.pos_of_ne_zero hn, hx, ?_⟩
  rw [hx]
  exact ((by decide : Odd (3 : ℕ)).pow).mul (by decide : Odd (5095354107 : ℕ))

theorem solution : ¬ (∀ n, 0 < n → Even (a n)) := by
  intro h
  obtain ⟨n, hn, _, ho⟩ := odd_terms 0
  exact (Nat.not_even_iff_odd.mpr ho) (h n hn)

end OpenProblemsAttempt
