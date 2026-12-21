import JointCentral

/-!
# A small set of clock pairs carrying substantial probability
-/
open Finset Real CollatzConjecture
namespace CollatzVisits.Clocks
open CollatzVisits.Twins CollatzVisits.Transfer
noncomputable section

open scoped Classical

variable {G : Type*} [AddCommGroup G] {s : ℕ}

lemma possible_close (s t : ℕ) {a b : ℕ} (ha : a ∈ possible s t) (hb : b ∈ possible s t) :
    a < b+2 := by
  have hi := (mem_filter.mp ha).2.1
  have lo := (mem_filter.mp hb).2.2
  have hl : 0 < 3^b*spanX s := by unfold spanX;positivity
  apply (Nat.pow_lt_pow_iff_right (by decide : 1 < 3)).mp
  apply lt_of_mul_lt_mul_right _ (Nat.zero_le (spanX s))
  rw [pow_add]
  linarith

lemma possible_card (s t : ℕ) : #(possible s t) ≤ 2 := by
  by_cases he : (possible s t).Nonempty
  · let b := (possible s t).min' he
    have h : possible s t ⊆ Icc b (b+1) := by
      intro a ha
      have : a < b+2 := possible_close s t ha (min'_mem _ he)
      exact mem_Icc.mpr ⟨min'_le _ _ ha,by omega⟩
    exact (card_le_card h).trans (by rw [Nat.card_Icc];omega)
  simp [not_nonempty_iff_eq_empty.mp he]

def commonTags (u v : G) (s : ℕ) : Finset G :=
  (Icc (steps s-(32*s+12)) (steps s)).biUnion fun t ↦
    (possible s t).image (tag u v t)

lemma common_count (u v : G) (hs : 1 ≤ s) : #(commonTags u v s) ≤ 90*s := by
  unfold commonTags
  apply card_biUnion_le.trans
  apply (sum_le_sum (g:=fun _ ↦ 2)
    fun t _ ↦ card_image_le.trans (possible_card s t)).trans
  rw [sum_const,smul_eq_mul,Nat.card_Icc]
  omega

def normal (s : ℕ) : Finset ℕ :=
  (range (spanX s)).filter fun x ↦ spanX s < 2*x ∧ Calm (4*s) (steps s) x

lemma normal_count (hs : 2 ≤ s) : (spanX s:ℝ) ≤ 4*(#(normal s):ℝ) := by
  let X := spanX s
  let bad := (range X).filter (fun x ↦ ¬Calm (4*s) (steps s) x)
  have h1 : 8*(#bad:ℝ) ≤ X := by
    have he : (#bad:ℝ)*(4*(s:ℝ))^2 ≤ X * (steps s:ℝ) := by
      simpa [bad,X,spanX] using early_tail (4*s) (steps s)
    have eq : (steps s:ℝ) = 2*(s:ℝ)^2 := by unfold steps;push_cast;rfl
    rw [eq] at he
    apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < (s:ℝ)^2)
    linarith
  have hb : 8 * #bad ≤ X := by exact_mod_cast h1
  have he : range X ⊆ (normal s ∪ bad) ∪ range (X/2+1) := by
    intro x hx
    by_cases h : X < 2*x
    · apply mem_union_left
      by_cases h' : Calm (4*s) (steps s) x
      · exact mem_union_left _ (mem_filter.mpr ⟨hx,h,h'⟩)
      exact mem_union_right _ (mem_filter.mpr ⟨hx,h'⟩)
    exact mem_union_right _ (mem_range.mpr (by omega))
  have c1 := (card_le_card he).trans (card_union_le _ _)
  have c2 := card_union_le (normal s) bad
  rw [card_range,card_range] at c1
  have hx : 8 ≤ X := by
    unfold X spanX steps
    have hsq : 2 ≤ s^2 := by nlinarith
    exact le_trans (by decide : 8 ≤ 2^4) (Nat.pow_le_pow_right (by decide) (by omega))
  exact_mod_cast (show X ≤ 4 * #(normal s) by omega)

end
end CollatzVisits.Clocks

#print axioms CollatzVisits.Clocks.normal_count
#print axioms CollatzVisits.Clocks.common_count
