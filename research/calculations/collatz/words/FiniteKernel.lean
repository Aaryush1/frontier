import Alphabet

/-!
# A linear factor bound for finite base-k kernels

At a width no larger than B, a factor intersects at most two consecutive
blocks of length B. For B a power of the base, each block is determined by
one Boolean column indexed by the sequences of the kernel.
-/

namespace CollatzAlphabet
open scoped Classical

/-- Every sequence obtained by fixing a finite suffix of base-k digits. -/
def kKernel (k : ℕ) (y : ℕ → Bool) : Set (ℕ → Bool) :=
  {z | ∃ e r : ℕ, r < k^e ∧ z = fun n ↦ y (k^e*n + r)}

variable {y : ℕ → Bool} {k w B : ℕ}

/-- A finite description of every factor suffices to bound their number. -/
theorem factors_of_code {Q : Type} [Finite Q] (code : ℕ → Q)
    (h : ∀ a b : ℕ, code a = code b → ∀ i < w, y (a+i) = y (b+i)) :
    factors y w ≤ Nat.card Q := by
  let W (a : ℕ) (i : Fin w) := y (a+i.val)
  change (Set.range W).ncard ≤ _
  rw [← Nat.card_coe_set_eq]
  choose pos hpos using fun z : Set.range W ↦ z.property
  apply Nat.card_le_card_of_injective (fun z ↦ code (pos z))
  intro z z' he
  apply Subtype.ext
  rw [←hpos,←hpos]
  exact funext fun i ↦ h _ _ he _ i.isLt

/-- Two block labels and an offset suffice even for misaligned factors. -/
theorem factors_of_blocks {Q : Type} [Finite Q] (hp : 0 < B) (hw : w ≤ B)
    (label : ℕ → Q) (h : ∀ a b : ℕ, label a = label b →
      ∀ i < B, y (B*a+i) = y (B*b+i)) :
    factors y w ≤ B * (Nat.card Q * Nat.card Q) := by
  let code (a : ℕ) : Fin B × Q × Q := (⟨a%B,Nat.mod_lt a hp⟩,label (a/B),label (a/B+1))
  have eq (a b : ℕ) (he : code a = code b) (i : ℕ) (hi : i < w) :
      y (a+i) = y (b+i) := by
    have hm : a%B = b%B := congrArg (fun c ↦ c.1.val) he
    have h₀ : label (a/B) = label (b/B) := congrArg (fun c ↦ c.2.1) he
    have h₁ : label (a/B+1) = label (b/B+1) := congrArg (fun c ↦ c.2.2) he
    have ha := Nat.div_add_mod a B
    have hb := Nat.div_add_mod b B
    by_cases hm' : a%B + i < B
    · have e := h _ _ h₀ _ hm'
      rwa [show B*(a/B)+(a%B+i) = a+i by omega,show B*(b/B)+(a%B+i) = b+i by omega] at e
    have ht := Nat.mod_lt a hp
    have e := h _ _ h₁ (a%B+i-B) (by omega)
    rw [mul_add,mul_one,mul_add,mul_one] at e
    rwa [show B*(a/B)+B+(a%B+i-B) = a+i by omega,
      show B*(b/B)+B+(a%B+i-B) = b+i by omega] at e
  simpa only [Nat.card_prod,Nat.card_fin] using factors_of_code code eq

/-- Uniform bound with an explicit coefficient depending only on the base
and the number of distinct kernel sequences. -/
theorem finite_kernel_linear (hk : 1 < k) (h : (kKernel k y).Finite) (hw : 0 < w) :
    factors y w ≤ (k * (2^(kKernel k y).ncard * 2^(kKernel k y).ncard)) * w := by
  let : Finite (kKernel k y) := h.to_subtype
  let Q := (kKernel k y) → Bool
  let label (a : ℕ) : Q := fun z ↦ z.val a
  let e := Nat.log k w + 1
  have h₁ : w < k^e := Nat.lt_pow_succ_log_self hk _
  have h₂ : k^e ≤ k*w := by
    rw [show e = Nat.log k w + 1 from rfl,pow_succ']
    exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ hw.ne')
  have hc : Nat.card Q = 2^(kKernel k y).ncard := by
    unfold Q
    rw [Nat.card_fun,Nat.card_coe_set_eq]
    simp
  have bound := factors_of_blocks (y:=y) (Nat.zero_lt_of_lt h₁) h₁.le label <| by
    intro a b he i hi
    exact congrFun he ⟨_,e,i,hi,rfl⟩
  rw [hc] at bound
  refine bound.trans ((Nat.mul_le_mul_right _ h₂).trans_eq ?_)
  ring

end CollatzAlphabet
