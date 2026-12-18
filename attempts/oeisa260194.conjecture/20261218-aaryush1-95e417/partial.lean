import FormalConjectures.OEIS.«260194»

/-! Partial results for A260194. The jump at offset i is taken at index i+2. -/
namespace JumpStudy
open OeisA260194

def jump (n : ℕ) := Nat.gcd (a (n+2)) (a n)

theorem step (n : ℕ) : a (n+3) = a (n+2) + jump n := by
  rw [a, jump]

theorem reduced (n : ℕ) :
    jump (n+2) = Nat.gcd (a (n+4)) (jump n + jump (n+1)) := by
  change Nat.gcd (a (n+4)) (a (n+2)) = _
  have h : a (n+4) = a (n+2) + (jump n + jump (n+1)) := by
    rw [step (n+1), step n, Nat.add_assoc]
  rw [h, Nat.add_comm (a (n+2)), Nat.gcd_add_self_left,
      Nat.add_comm (jump n + jump (n+1)), Nat.gcd_add_self_left, Nat.gcd_comm]

theorem divides (n : ℕ) : jump (n+2) ∣ jump n + jump (n+1) := by
  rw [reduced]; exact Nat.gcd_dvd_right _ _

theorem adjacent (n : ℕ) : Nat.Coprime (jump n) (jump (n+1)) := by
  induction n with
  | zero => decide +kernel
  | succ n ih =>
    apply Nat.Coprime.of_dvd_right (divides n)
    change Nat.gcd (jump (n+1)) (jump n + jump (n+1)) = 1
    rw [Nat.gcd_add_self_right]
    exact ih.symm

theorem two_apart (n : ℕ) : Nat.Coprime (jump n) (jump (n+2)) := by
  apply Nat.Coprime.of_dvd_right (divides n)
  change Nat.gcd (jump n) (jump n + jump (n+1)) = 1
  rw [Nat.add_comm, Nat.gcd_add_self_right]
  exact adjacent n

-- Track the original three-term recurrence and record one bit per jump.
structure State where
  x : ℕ
  y : ℕ
  z : ℕ
  mask : ℕ

noncomputable def run : ℕ → State
  | 0 => ⟨1,1,1,0⟩
  | k+1 =>
    let s := run k
    let g := Nat.gcd s.z s.x
    ⟨s.y,s.z,s.z+g,s.mask ||| (1 <<< g)⟩

theorem spec (n : ℕ) :
    (run n).x = a n ∧ (run n).y = a (n+1) ∧ (run n).z = a (n+2) ∧
    ∀ d, (run n).mask.testBit d = true ↔ ∃ i < n, jump i = d := by
  induction n with
  | zero => simp [run, a]
  | succ k ih =>
    obtain ⟨hx,hy,hz,hm⟩ := ih
    rw [run]
    refine ⟨hy,hz,?_,?_⟩
    · simp only [hx,hz,step k,jump]
    · intro d
      simp only [hx,hz,Nat.testBit_or, Bool.or_eq_true, hm, Nat.shiftLeft_eq,
        Nat.one_mul,Nat.testBit_two_pow,decide_eq_true_eq]
      change ((∃ i < k, jump i = d) ∨ jump k = d) ↔ _
      constructor
      · rintro (⟨i,hi,e⟩|e)
        · exact ⟨i,by omega,e⟩
        · exact ⟨k,by omega,e⟩
      · rintro ⟨i,hi,e⟩
        by_cases h : i = k
        · subst i; exact Or.inr e
        · exact Or.inl ⟨i,by omega,e⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask_value : (run 3062).mask = 16382 := by decide +kernel

theorem initial_segment (d : ℕ) (hd : 0 < d) (hle : d ≤ 13) :
    ∃ n ≤ 3063, a (n+1) = a n + d := by
  have hit : (run 3062).mask.testBit d = true := by
    rw [mask_value]
    interval_cases d <;> decide
  obtain ⟨i,hi,e⟩ := ((spec 3062).2.2.2 d).mp hit
  exact ⟨i+2,by omega,by rw [← e]; exact step i⟩

end JumpStudy
