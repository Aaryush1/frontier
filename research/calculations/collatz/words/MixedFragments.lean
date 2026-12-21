import FreshIntervals

/-!
# Pieces with unrelated local languages and earlier copies

Each uncut interval may come from its own word of linear factor
complexity. A piece may alternatively copy an earlier occurrence,
including overlapping occurrences. The argument counts only genuinely
new blocks, so these two modes can be mixed without restriction.
-/

namespace CollatzAlphabet.Fragments
open Finset
open scoped Classical

/-- Number of length-w words entirely in the half-open interval [a,b). -/
def Low (y : ℕ → Bool) (K a b : ℕ) : Prop :=
  ∀ w > 0, #((Ico a (b+1-w)).image (Rauzy.word y w)) ≤ K*w

def Earlier (y : ℕ → Bool) (a b : ℕ) : Prop :=
  ∃ j < a, ∀ i < b-a, y (a+i) = y (j+i)

def Pieces (y : ℕ → Bool) (N K : ℕ) (S : Finset ℕ) : Prop :=
  ∀ a b, a ≤ b → b ≤ N → S ∩ Ioo a b = ∅ → Earlier y a b ∨ Low y K a b

def Occurs (y : ℕ → Bool) (p : ℕ) (z : ℕ → Bool) (l : ℕ) : Prop :=
  ∀ i < l, y (p+i) = z i

variable {y z : ℕ → Bool} {S : Finset ℕ} {N K w i a b p q l : ℕ}

lemma Occurs.earlier (h : Occurs y p z l) (h' : Occurs y q z l) (hq : q < p)
    (ha : p ≤ a) (hb : b ≤ p+l) : Earlier y a b := by
  refine ⟨q+(a-p),by omega,?_⟩
  intro j hj
  rw [show a+j = p+(a-p+j) by omega,Nat.add_assoc q,h _ (by omega),h' _ (by omega)]

lemma Occurs.low (h : Occurs y p z l) (hl : Low z K 0 l)
    (ha : p ≤ a) (hb : b ≤ p+l) : Low y K a b := by
  intro w hw
  apply le_trans _ (hl w hw)
  apply card_le_card
  intro v hv
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hv
  obtain ⟨hja,hjb⟩ := mem_Ico.mp hj
  refine mem_image.mpr ⟨j-p,mem_Ico.mpr ⟨Nat.zero_le _,by omega⟩,?_⟩
  funext k
  simp only [Rauzy.word]
  rw [← h (j-p+k.val) (by omega),show p+(j-p+k.val) = j+k.val by omega]

lemma standard_language (z : ℕ → Bool) (l : ℕ)
    (h : ∀ w > 0, factors z w ≤ K*w) : Low z K 0 l := by
  intro w hw
  apply le_trans _ (h w hw)
  rw [← Rauzy.occurrence_count]
  apply card_le_card
  intro v hv
  obtain ⟨j,_,rfl⟩ := mem_image.mp hv
  exact Rauzy.word_mem _ _ _

lemma Earlier.empty (h : Earlier y a b) (w : ℕ) : entries y w a b = ∅ := by
  obtain ⟨j,hj,h⟩ := h
  apply eq_empty_iff_forall_notMem.mpr
  intro i hi
  obtain ⟨ha,hb,hf⟩ := mem_entries.mp hi
  apply hf (j+(i-a)) (by omega)
  funext k
  simp only [Rauzy.word]
  rw [show i+k.val = a+(i-a+k.val) by omega,Nat.add_assoc j,h _ (by omega)]

lemma Low.few (h : Low y K a b) (hw : 0 < w) : #(entries y w a b) ≤ K*w := by
  rw [← card_image_of_injOn (entries_injective y w a b)]
  exact (card_le_card (image_mono (Rauzy.word y w) (filter_subset _ _))).trans (h w hw)

lemma Pieces.budget (h : Pieces y N K S) : Budget y N K S := by
  intro a b ha hb hh w hw
  rcases h _ _ ha hb hh with he|hl
  · rw [he.empty,card_empty]
    exact Nat.zero_le _
  exact hl.few hw

theorem Pieces.bounds (h : Pieces y N K S) : Novel.BoundsFactors y N K S := h.budget.bounds

end CollatzAlphabet.Fragments
