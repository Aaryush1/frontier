import Scale

/-!
# Polynomial support in a half-space
-/
noncomputable section
namespace Vocabulary
open MvPolynomial Finset
open scoped Classical

variable {σ : Type}

def Shape (w : Place → Weight σ) (S : ℝ) (F : Poly σ) : Prop :=
  ∀ d ∈ F.support, w 0 d - w 1 d ≤ S

variable {w : Place → Weight σ} {S T : ℝ} {F G : Poly σ}

lemma Shape.mul (hf : Shape w S F) (hg : Shape w T G) : Shape w (S + T) (F*G) := by
  intro d hd
  obtain ⟨a,ha,b,hb,rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul F G hd)
  rw [map_add,map_add]
  linarith only [hf a ha,hg b hb]

lemma Shape.sub (hf : Shape w S F) (hg : Shape w S G) : Shape w S (F-G) := by
  intro d hd
  by_cases he : d ∈ F.support
  · exact hf d he
  exact hg d (by
    rw [mem_support_iff] at he hd ⊢
    rw [coeff_sub,not_ne_iff.mp he,zero_sub,neg_ne_zero] at hd
    exact hd)

end Vocabulary
