import Mathlib

/-!
# Extremal terms for a weight on monomials

Refine a real weight by lexicographic order, so that ties always
break additively. The largest monomial of a product cannot cancel.
-/
noncomputable section
namespace Vocabulary
open MvPolynomial Finset
open scoped Classical

abbrev Poly (σ : Type) := MvPolynomial σ ℚ
abbrev Expn (σ : Type) := σ →₀ ℕ
abbrev Weight (σ : Type) := Expn σ →+ ℝ

variable {σ : Type}

def key (w : Weight σ) (d : Expn σ) : Lex (ℝ × Lex (Expn σ)) := toLex (w d, toLex d)

lemma key_inj (w : Weight σ) : Function.Injective (key w) := by
  intro x y h
  exact congrArg (fun z => ofLex (ofLex z).2) h

lemma key_add (w : Weight σ) (a b : Expn σ) : key w (a+b) = key w a + key w b := by
  unfold key
  rw [map_add]
  rfl

variable [LinearOrder σ]

structure TopTerm (w : Weight σ) (P : Poly σ) (d : Expn σ) : Prop where
  mem : d ∈ P.support
  bound : ∀ e ∈ P.support, key w e ≤ key w d

variable {P Q : Poly σ} {d e : Expn σ} {w : Weight σ}

lemma top_exists (w : Weight σ) (hp : P ≠ 0) : ∃ d, TopTerm w P d := by
  obtain ⟨d,hd,he⟩ := exists_max_image P.support (key w) (by simpa using hp)
  exact ⟨d,hd,he⟩

lemma TopTerm.product (hp : TopTerm w P d) (hq : TopTerm w Q e) :
    d + e ∈ (P*Q).support := by
  rw [mem_support_iff,coeff_mul,sum_eq_single_of_mem (d,e) (mem_antidiagonal.mpr rfl)]
  · exact mul_ne_zero (mem_support_iff.mp hp.mem) (mem_support_iff.mp hq.mem)
  rintro ⟨a,b⟩ hab hn
  change P.coeff a * Q.coeff b = 0
  by_contra h
  have ha := hp.bound _ (mem_support_iff.mpr (left_ne_zero_of_mul h))
  have hb := hq.bound _ (mem_support_iff.mpr (right_ne_zero_of_mul h))
  have he : a+b = d+e := mem_antidiagonal.mp hab
  have he' : key w a + key w b = key w d + key w e := by rw [← key_add,← key_add,he]
  have had : a = d := key_inj w (le_antisymm ha (by
    by_contra! hi
    exact (add_lt_add_of_lt_of_le hi hb).ne he'))
  subst a
  exact hn (Prod.ext rfl (add_left_cancel he))

end Vocabulary
