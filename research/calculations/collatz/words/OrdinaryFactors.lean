import OrdinaryReading

/-!
# Comparing factor counts under forced halving

For the ordinary step, every starting position is either a shortcut
input or the forced even successor of an odd shortcut input. The second
kind costs one fixed initial letter. The converse comparison uses only
ordinary factors that begin on the shortcut clock.
-/

namespace CollatzAlphabet
open Finset CollatzConjecture CollatzVisits
open CollatzPieces (tick)
noncomputable section

namespace Rauzy

private def recode {α β : Type} (f : ℕ → α) (g : ℕ → β) (a : α) :=
  g (Classical.epsilon (fun i => f i = a))

private lemma recode_at {α β : Type} {f : ℕ → α} {g : ℕ → β}
    (h : ∀ i j, f i = f j → g i = g j) (k : ℕ) :
    recode f g (f k) = g k :=
  h _ k (Classical.epsilon_spec (show ∃ i, f i = f k from ⟨k,rfl⟩))

def expand (x w : ℕ) :=
  recode (word (bits x) w) (fun i => word (ordinaryBits x) w (tick x i))

lemma expand_at (x w i : ℕ) :
    expand x w (word (bits x) w i) = word (ordinaryBits x) w (tick x i) :=
  recode_at (f:=word (bits x) w) (g:=fun k => word (ordinaryBits x) w (tick x k))
    (fun _ _ => encode_word) i

def decode (x w : ℕ) :=
  recode (fun i => word (ordinaryBits x) (2*w-1) (tick x i)) (word (bits x) w)

lemma decode_at (x w i : ℕ) :
    decode x w (word (ordinaryBits x) (2*w-1) (tick x i)) = word (bits x) w i :=
  recode_at (f:=fun k => word (ordinaryBits x) (2*w-1) (tick x k)) (g:=word (bits x) w)
    (fun _ _ => decode_word) i

def prependEven (w : ℕ) (z : Fin (w-1) → Bool) (k : Fin w) : Bool :=
  if h : k.val = 0 then true else z ⟨k.val-1,by omega⟩

lemma inserted {x w p i : ℕ} (ht : p+1 = tick x i) (he : Even (collatzStep^[p] x)) :
    word (ordinaryBits x) w p = prependEven w (word (ordinaryBits x) (w-1) (tick x i)) := by
  funext k
  by_cases hk : k.val = 0
  · simp [word,prependEven,hk,ordinaryBits,he]
  unfold prependEven
  rw [dif_neg hk]
  change ordinaryBits x (p+k.val) = ordinaryBits x (tick x i+(k.val-1))
  rw [show p+k.val = tick x i + (k.val-1) by omega]

lemma realized {y : ℕ → Bool} {w : ℕ} {f : Fin w → Bool}
    (h : f ∈ occurrences y w) : ∃ i, word y w i = f := by
  simpa [occurrences] using h

end Rauzy

open Rauzy

theorem shortcut_factor_le (x w : ℕ) :
    factors (bits x) w ≤ factors (ordinaryBits x) (2*w-1) := by
  have hs : occurrences (bits x) w ⊆
      (occurrences (ordinaryBits x) (2*w-1)).image (decode x w) := by
    intro f hf
    obtain ⟨i,rfl⟩ := realized hf
    exact mem_image.mpr ⟨_,word_mem _ _ (tick x i),decode_at _ _ _⟩
  rw [← occurrence_count,← occurrence_count]
  exact (card_le_card hs).trans card_image_le

theorem ordinary_factor_le (x w : ℕ) :
    factors (ordinaryBits x) w ≤ factors (bits x) w + factors (bits x) (w-1) := by
  let A := (occurrences (bits x) w).image (expand x w)
  let B := (occurrences (bits x) (w-1)).image (fun z => prependEven w (expand x (w-1) z))
  have hs : occurrences (ordinaryBits x) w ⊆ A ∪ B := by
    intro f hf
    obtain ⟨p,rfl⟩ := realized hf
    obtain ⟨i,⟨hp,_⟩|⟨hp,he,_⟩⟩ := ordinary_represent x p
    · rw [show p = tick x i from hp]
      exact mem_union_left _ (mem_image.mpr ⟨_,word_mem _ _ i,expand_at _ _ i⟩)
    apply mem_union_right
    refine mem_image.mpr ⟨_,word_mem _ _ i,?_⟩
    rw [expand_at]
    exact (inserted hp he).symm
  rw [← occurrence_count,← occurrence_count,← occurrence_count]
  exact (card_le_card hs).trans ((card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le))

end
end CollatzAlphabet
