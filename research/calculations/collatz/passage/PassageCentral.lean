import PassageRange
/-!
# A central set of typical starts of positive proportion
-/
open Finset Real
namespace CollatzVisits.Passage
noncomputable section
open scoped Classical

def width (s : ℕ) := 16*(Nat.sqrt s+1)

def central (N s : ℕ) := (range N).filter (middle N s (width s))

variable {N M s : ℕ}

lemma width_le (hs : 1024 ≤ s) : width s ≤ s := by
  have h : 32 ≤ Nat.sqrt s := Nat.le_sqrt.mpr hs
  unfold width
  nlinarith [Nat.sqrt_le s]

lemma width_loss (hs : 0 < s) : 32*loss (24*s) (width s) ≤ 1 := by
  have h₁ : 32 ≤ exp 5 := by
    have he : 2 ≤ exp 1 := by linarith [add_one_le_exp 1]
    have hh := pow_le_pow_left₀ (by norm_num) he 5
    rw [←exp_nat_mul] at hh
    norm_num at hh
    exact hh
  have h₂ : 5 - (width s:ℝ)^2/(2*↑(24*s:ℕ)) ≤ 0 := by
    rw [sub_nonpos,le_div_iff₀ (by positivity)]
    have h : (s:ℝ) ≤ (↑(Nat.sqrt s)+1)^2 := by exact_mod_cast (Nat.lt_succ_sqrt' s).le
    unfold width
    push_cast
    linarith [Nat.cast_nonneg (α:=ℝ) s]
  rw [loss]
  apply (mul_le_mul_of_nonneg_right h₁ (exp_pos _).le).trans
  rw [←exp_add,exp_le_one_iff,neg_div,←sub_eq_add_neg]
  exact h₂

lemma small_error (h : Band N M s) : 8*(failures N (24*s) (width s)).card ≤ N := by
  have hp : 0 < s := by have := h.base;omega
  have he := deviation (by positivity : 0 < 24*s) (h.fits (by omega)) (width s)
  have hi := mul_le_mul_of_nonneg_left (width_loss hp) (Nat.cast_nonneg (α:=ℝ) N)
  exact_mod_cast (show 8*((failures N (24*s) (width s)).card:ℝ) ≤ N by linarith)

lemma central_size (h : Band N M s) : N ≤ 4*(central N s).card := by
  have hs : range N ⊆
      (range ((N+1)/2) ∪ failures N (24*s) (width s)) ∪ central N s := by
    intro i hi
    by_cases hx : N ≤ 2*i
    · by_cases hg : Good (24*s) (width s) i
      · exact mem_union.mpr (Or.inr (mem_filter.mpr ⟨hi,hx,mem_range.mp hi,hg⟩))
      exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inr (mem_filter.mpr ⟨hi,hg⟩))))
    exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inl (mem_range.mpr (by omega)))))
  have hc := (card_le_card hs).trans
    ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
  rw [card_range,card_range] at hc
  have h₀ := h.base
  have h₁ := h.fits (by omega : 2 ≤ 64*s)
  have h₂ := small_error h
  omega

lemma central_point (h : Band N M s) : ∃ x, middle N s (width s) x := by
  have hp := h.npos
  have hc := central_size h
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (central N s).card by omega)
  exact ⟨x,(mem_filter.mp hx).2⟩

end
end CollatzVisits.Passage
