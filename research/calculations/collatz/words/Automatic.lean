import DigitAutomaton
import JumpProof

/-!
# Exclusion of automatic and ultimately periodic parity sequences

All arguments use the factor-growth conclusion alone. They apply to
either choice of the Collatz clock once the corresponding jumps are proved.
-/

namespace CollatzAlphabet

variable {y : ℕ → Bool} {k : ℕ}

theorem Jumps.not_finite_kernel (h : Jumps y) (hk : 1 < k) : ¬(kKernel k y).Finite := by
  intro hf
  obtain ⟨w,hw,hl⟩ := h.superlinear (k * (2^(kKernel k y).ncard * 2^(kKernel k y).ncard)) 1
  exact hl.not_ge (finite_kernel_linear hk hf hw)

theorem Jumps.not_automatic (h : Jumps y) (hk : 1 < k) : ¬ IsAutomatic k y :=
  fun ha ↦ h.not_finite_kernel hk (ha.finite_kernel hk)

theorem Jumps.not_automatic_lsb (h : Jumps y) (hk : 1 < k) : ¬ IsAutomaticLSB k y :=
  fun ha ↦ h.not_finite_kernel hk (ha.finite_kernel hk)

/-- Only the starting positions before the end of the first period matter. -/
theorem periodic_factors {m p : ℕ} (hp : 0 < p) (h : ∀ i ≥ m, y (i+p) = y i) (w : ℕ) :
    factors y w ≤ m+p := by
  have repeat_eq (i : ℕ) (hi : m ≤ i) (n : ℕ) : y (i+p*n) = y i := by
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.mul_succ,←add_assoc,h _ (by omega),ih]
  let code (a : ℕ) : Fin (m+p) :=
    if ha : a < m then ⟨a,by omega⟩ else ⟨m+(a-m)%p,Nat.add_lt_add_left (Nat.mod_lt _ hp) _⟩
  have rep (a i : ℕ) : y (a+i) = y ((code a).val+i) := by
    unfold code
    split
    · rfl
    · have hm := Nat.mod_add_div (a-m) p
      have he := repeat_eq (m+(a-m)%p+i) (by omega) ((a-m)/p)
      rw [show m+(a-m)%p+i+p*((a-m)/p) = a+i by omega] at he
      exact he
  have hcode (a b : ℕ) (he : code a = code b) (i : ℕ) (_ : i < w) : y (a+i) = y (b+i) := by
    rw [rep a,rep b,he]
  simpa only [Nat.card_fin] using factors_of_code code hcode

theorem Jumps.not_ultimately_periodic (h : Jumps y) :
    ¬ ∃ m p : ℕ, 0 < p ∧ ∀ i ≥ m, y (i+p) = y i := by
  rintro ⟨m,p,hp,he⟩
  obtain ⟨w,hw,hl⟩ := h.superlinear 1 (m+p)
  exact hl.not_ge ((periodic_factors hp he w).trans (by simpa using hw))

end CollatzAlphabet
