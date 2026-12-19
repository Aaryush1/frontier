import FormalConjectures.OEIS.«157237»

/-!
A disproof using the counterexample reported by TheWaler and Claude Fable 5.2 at
https://github.com/lefttosolve2/open-math-agents/pull/6569

Every relevant candidate fails Fermat's congruence to base two. The finite
certificate uses only this witness and the two exponents in each pair.
-/

namespace SunMixed

/-- Force reduction of the previous remainder before reusing it. -/
def squareTimes (n t r : ℕ) : ℕ :=
  Nat.casesOn (motive := fun _ => ℕ) r 0 (fun j => ((j+1)*(j+1)*t)%n)

def remTwo (n : ℕ) : ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 1)
    (fun _ prev e => squareTimes n (2^(e%2)) (prev (e/2)))

lemma squareTimes_eq (n t r : ℕ) : squareTimes n t r = (r*r*t)%n := by
  cases r <;> simp [squareTimes]

lemma remTwo_eq (n k e : ℕ) (h : e < 2^k) : remTwo n k e ≡ 2^e [MOD n] := by
  induction k generalizing e with
  | zero =>
    have hz : e = 0 := by simp only [pow_zero] at h; omega
    subst e
    rfl
  | succ k ih =>
    change squareTimes n (2^(e%2)) (remTwo n k (e/2)) ≡ 2^e [MOD n]
    have hq : e/2 < 2^k := (Nat.div_lt_iff_lt_mul (by decide)).2 (by rwa [pow_succ] at h)
    have hu := ih _ hq
    rw [squareTimes_eq]
    apply (Nat.mod_modEq _ _).trans
    apply ((hu.mul hu).mul_right (2^(e%2))).trans
    rw [← pow_add, ← pow_add, ← mul_two, Nat.div_add_mod']

def test (v : ℕ) : Bool := !(v%6 == 1) || !(remTwo v 50 v % v == 2 % v)

lemma test_sound (v : ℕ) (hv : v < 2^50) (ht : test v = true)
    (hp : v.Prime) (hm : v%6 = 1) : False := by
  have hf : 2^v ≡ 2 [MOD v] := by
    rw [← Int.natCast_modEq_iff,Nat.cast_pow]
    exact Int.ModEq.pow_prime_eq_self hp _
  have he : remTwo v 50 v % v = 2 % v := (remTwo_eq _ 50 _ hv).trans hf
  simp [test,hm,he] at ht

def allB (p : ℕ → Bool) : ℕ → Bool :=
  Nat.rec (motive := fun _ => Bool) true (fun k ok => p k && ok)

lemma checked {p : ℕ → Bool} {N i : ℕ} (h : allB p N = true) (hi : i < N) : p i = true := by
  induction N with
  | zero => omega
  | succ N ih =>
    change (p N && allB p N) = true at h
    rw [Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with h'|h'
    · exact h'.symm ▸ h.1
    exact ih h.2 h'

def n : ℕ := 333811606269876
def p (x y : ℕ) : ℕ := 2*n-1-(2^x+11*2^y)

set_option maxHeartbeats 1000000 in
lemma all_composite :
    allB (fun i => allB (fun j => test (p (i+1) (j+1))) 49) 49 = true := by decide +kernel

theorem zero : OeisA157237.a n = 0 := by
  unfold OeisA157237.a
  rw [if_neg (by decide)]
  apply Finset.sum_eq_zero
  intro x hx
  apply Finset.sum_eq_zero
  intro y hy
  apply if_neg
  rintro ⟨hl,hp,hm⟩
  have hn : 2*n-1 < 2^50 := by decide
  have hx' : 2^x < 2^50 := lt_of_le_of_lt (Nat.le_add_right _ _) (hl.trans hn)
  have hy' : 2^y < 2^50 :=
    lt_of_le_of_lt ((Nat.le_mul_of_pos_left _ (by decide : 0 < 11)).trans
      (Nat.le_add_left _ _)) (hl.trans hn)
  have hxx : x < 50 := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hx'
  have hyy : y < 50 := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hy'
  have hx1 := (Finset.mem_Icc.mp hx).1
  have hy1 := (Finset.mem_Icc.mp hy).1
  have hi := checked (p := fun i => allB (fun j => test (p (i+1) (j+1))) 49) (N:=49)
    all_composite (by omega : x-1 < 49)
  have ht := checked (p := fun j => test (p (x-1+1) (j+1))) (N:=49) hi (by omega : y-1 < 49)
  rw [Nat.sub_add_cancel hx1, Nat.sub_add_cancel hy1] at ht
  exact test_sound (p x y) ((Nat.sub_le _ _).trans_lt hn) ht hp hm

end SunMixed

namespace OpenProblemsAttempt
open OeisA157237

theorem solution : ¬ (∀ (n : ℕ) (_ : 0 < n),
    a n = 0 ↔ n ≤ 15 ∨ n = 18 ∨ n = 21 ∨ n = 24 ∨ n = 51 ∨ n = 84 ∨ n = 1011 ∨ n = 59586) := by
  intro h
  have hbad := (h SunMixed.n (by decide)).mp SunMixed.zero
  norm_num [SunMixed.n] at hbad

end OpenProblemsAttempt
