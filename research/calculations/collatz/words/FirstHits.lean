import WindowCover

/-!
# First occurrences outside a prescribed language

An interval of a first occurrence must meet a selected position unless
its word belongs to the specified family. There is no closure assumption
on the exceptional words, only a bound on their number at each length.
-/

namespace CollatzAlphabet.Novel
open Finset
open scoped Classical

abbrev Language := (w : ℕ) → Finset (Fin w → Bool)

def FirstHits (y : ℕ → Bool) (N : ℕ) (S : Finset ℕ) (L : Language) : Prop :=
  ∀ w a : ℕ, 0 < w → a+w ≤ N →
    (∀ i < a, Rauzy.word y w i ≠ Rauzy.word y w a) →
    Rauzy.word y w a ∉ L w →
      ∃ c ∈ S, a ≤ c ∧ c < a+w

variable {y : ℕ → Bool} {N K : ℕ} {S : Finset ℕ} {L : Language}

theorem FirstHits.count (h : FirstHits y N S L) {m w : ℕ}
    (hw : 0 < w) (hm : m+w ≤ N) (r : ℕ) :
    prefixCount y w m ≤ r + #(L w) + #(S ∩ Ico r (m+w))*w := by
  let f := Rauzy.word y w
  let B := S ∩ Ico r (m+w)
  let g := fun p : ℕ × ℕ ↦ f (p.1-p.2)
  have inc : (range m).image f ⊆ ((range r).image f ∪ L w) ∪ (B ×ˢ range w).image g := by
    intro u hu
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
    have hi' := mem_range.mp hi
    have he : ∃ a, f a = f i := ⟨i,rfl⟩
    let a := Nat.find he
    have hae : f a = f i := Nat.find_spec he
    have hai : a ≤ i := Nat.find_min' he rfl
    by_cases har : a < r
    · exact mem_union_left _ (mem_union_left _ (mem_image.mpr ⟨a,mem_range.mpr har,hae⟩))
    by_cases haL : f a ∈ L w
    · exact mem_union_left _ (mem_union_right _ (hae ▸ haL))
    have first (j : ℕ) (hj : j < a) : f j ≠ f a :=
      fun hj' ↦ Nat.find_min he hj (hj'.trans hae)
    obtain ⟨c,hc,hac,hca⟩ := h w a hw (by omega) first haL
    have hc' : c ∈ B := mem_inter.mpr ⟨hc,mem_Ico.mpr ⟨by omega,by omega⟩⟩
    apply mem_union_right
    exact mem_image.mpr ⟨(c,c-a),mem_product.mpr ⟨hc',mem_range.mpr (by omega)⟩,
      by change f (c-(c-a)) = f i; rwa [show c-(c-a)=a by omega]⟩
  apply (card_le_card inc).trans
  apply (card_union_le _ _).trans
  apply Nat.add_le_add
  · exact (card_union_le _ _).trans (Nat.add_le_add (card_image_le.trans_eq (card_range _)) le_rfl)
  exact card_image_le.trans_eq (by rw [card_product,card_range])

theorem FirstHits.bounds (h : FirstHits y N S L) (hK : ∀ w, 0 < w → #(L w) ≤ K*w) :
    BoundsFactors y N K S := by
  intro n m hn hm
  have hw : 0 < 8*n := by omega
  let B := #(S ∩ Ico n (m+8*n))
  calc
    _ ≤ n + #(L (8*n)) + B*(8*n) := h.count hw hm n
    _ ≤ 8*n + K*(8*n) + B*(8*n) :=
      Nat.add_le_add (Nat.add_le_add (by omega) (hK _ hw)) le_rfl
    _ = (1+K+B)*(8*n) := by ring
    _ ≤ (K+1)*(B+1)*(8*n) := Nat.mul_le_mul_right _ (by nlinarith)

end CollatzAlphabet.Novel
