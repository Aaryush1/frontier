import RotationCuts

/-!
# Levenshtein alignments yield sets of cut positions

The four constructors after the empty alignment are a free match and
the three unit-cost operations. Prefixes of different lengths are allowed.
Every uncut interval in the first word occurs in the second word.
-/

namespace CollatzAlphabet.Novel
open Finset
open scoped Classical

/-- An alignment of prefixes of lengths i,j with cost k. A replacement
can pay a redundant unit on equal symbols, which does not affect minima. -/
inductive Alignment (y z : ℕ → Bool) : ℕ → ℕ → ℕ → Prop
  | empty : Alignment y z 0 0 0
  | keep {i j k : ℕ} (p : Alignment y z i j k) (h : y i = z j) :
      Alignment y z (i+1) (j+1) k
  | replace {i j k : ℕ} (p : Alignment y z i j k) :
      Alignment y z (i+1) (j+1) (k+1)
  | delete {i j k : ℕ} (p : Alignment y z i j k) :
      Alignment y z (i+1) j (k+1)
  | insert {i j k : ℕ} (p : Alignment y z i j k) :
      Alignment y z i (j+1) (k+1)

variable {y z : ℕ → Bool} {i j k : ℕ} {S : Finset ℕ}

/-- Uncut intervals ending at i can be continued by the next match
unless the position i itself is marked. -/
private def Tracks (y z : ℕ → Bool) (i j : ℕ) (S : Finset ℕ) : Prop :=
  ∀ a w : ℕ, a+w ≤ i → (∀ c, a ≤ c → c < a+w → c ∉ S) →
    ∃ b : ℕ, b+w ≤ j ∧ (a+w=i → i ∉ S → b+w=j) ∧
      ∀ d < w, y (a+d) = z (b+d)

private lemma Tracks.keep (h : Tracks y z i j S) (he : y i = z j) :
    Tracks y z (i+1) (j+1) S := by
  intro a w hb hc
  by_cases hle : a+w ≤ i
  · obtain ⟨b,hu,_,hm⟩ := h a w hle hc
    exact ⟨b,by omega,by omega,hm⟩
  cases w with
  | zero => exact ⟨j+1,le_rfl,by simp,by simp⟩
  | succ w =>
    have ht : a+w = i := by omega
    obtain ⟨b,_,hu,hm⟩ := h a w ht.le (fun c hl hr ↦ hc _ hl (by omega))
    have hv := hu ht (hc i (by omega) (by omega))
    refine ⟨b,by omega,by omega,?_⟩
    intro d hd
    rcases (show d ≤ w by omega).eq_or_lt with rfl|hlt
    · rwa [ht,hv]
    exact hm d hlt

private lemma Tracks.consume (h : Tracks y z i j S) {l : ℕ} (hl : j ≤ l) :
    Tracks y z (i+1) l (insert i S) := by
  intro a w hb hc
  rcases w.eq_zero_or_pos with rfl|hw
  · exact ⟨l,le_rfl,by simp,by simp⟩
  have ha : a+w ≤ i := by
    by_contra! hbad
    exact hc i (by omega) hbad (mem_insert_self _ _)
  obtain ⟨b,hu,_,hm⟩ := h a w ha
    (fun c hl hr hs ↦ hc _ hl hr (mem_insert_of_mem hs))
  exact ⟨b,hu.trans hl,by omega,hm⟩

private lemma Tracks.extra (h : Tracks y z i j S) :
    Tracks y z i (j+1) (insert i S) := by
  intro a w hb hc
  obtain ⟨b,hu,_,hm⟩ := h a w hb
    (fun c hl hr hs ↦ hc _ hl hr (mem_insert_of_mem hs))
  exact ⟨b,by omega,fun _ hn ↦ (hn (mem_insert_self _ _)).elim,hm⟩

private lemma Alignment.tracks (p : Alignment y z i j k) :
    ∃ S : Finset ℕ, #S ≤ k ∧ Tracks y z i j S := by
  induction p with
  | empty =>
    refine ⟨∅,by simp,?_⟩
    intro a w hb _
    obtain rfl : w = 0 := by omega
    exact ⟨0,le_rfl,by simp,by simp⟩
  | keep _ he ih =>
    obtain ⟨S,hs,h⟩ := ih
    exact ⟨S,hs,h.keep he⟩
  | replace _ ih =>
    obtain ⟨S,hs,h⟩ := ih
    exact ⟨_,(card_insert_le _ _).trans (Nat.succ_le_succ hs),h.consume (Nat.le_succ _)⟩
  | delete _ ih =>
    obtain ⟨S,hs,h⟩ := ih
    exact ⟨_,(card_insert_le _ _).trans (Nat.succ_le_succ hs),h.consume le_rfl⟩
  | insert _ ih =>
    obtain ⟨S,hs,h⟩ := ih
    exact ⟨_,(card_insert_le _ _).trans (Nat.succ_le_succ hs),h.extra⟩

def AvoidsOnly (y : ℕ → Bool) (N : ℕ) (S : Finset ℕ) (L : Language) : Prop :=
  ∀ a w : ℕ, 0 < w → a+w ≤ N → (∀ c, a ≤ c → c < a+w → c ∉ S) →
    Rauzy.word y w a ∈ L w

theorem Alignment.cuts (p : Alignment y z i j k) :
    ∃ S : Finset ℕ, #S ≤ k ∧ AvoidsOnly y i S (finiteWords z j) := by
  obtain ⟨S,hs,h⟩ := p.tracks
  refine ⟨S,hs,?_⟩
  intro a w _ ha hc
  obtain ⟨b,hb,_,hm⟩ := h a w ha hc
  exact mem_image.mpr ⟨b,mem_range.mpr (by omega),funext fun d ↦ (hm d.val d.isLt).symm⟩

theorem AvoidsOnly.first {L : Language} (h : AvoidsOnly y i S L) : FirstHits y i S L := by
  intro w a hw ha _ hn
  by_contra he
  exact hn (h a w hw ha (fun c hl hr hc ↦ he ⟨c,hc,hl,hr⟩))

lemma delete_insert (y z : ℕ → Bool) (i j : ℕ) : Alignment y z i j (i+j) := by
  induction j with
  | zero =>
    induction i with
    | zero => exact .empty
    | succ i hi => exact .delete hi
  | succ j hj => exact .insert hj

noncomputable def levenshtein (y z : ℕ → Bool) (i j : ℕ) : ℕ :=
  Nat.find (show ∃ k, Alignment y z i j k from ⟨i+j,delete_insert y z i j⟩)

theorem levenshtein_alignment (y z : ℕ → Bool) (i j : ℕ) :
    Alignment y z i j (levenshtein y z i j) :=
  Nat.find_spec (show ∃ k, Alignment y z i j k from ⟨i+j,delete_insert y z i j⟩)

theorem Alignment.min_le (p : Alignment y z i j k) : levenshtein y z i j ≤ k :=
  Nat.find_min' (show ∃ l, Alignment y z i j l from ⟨i+j,delete_insert y z i j⟩) p

end CollatzAlphabet.Novel
