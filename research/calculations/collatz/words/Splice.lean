import BinaryFactors

/-!
# A low-complexity aperiodic continuation of any prefix

The tail is the indicator of the powers of two. A window starting at
least its own length into this tail contains at most one marked bit.
The possible crossing windows cost only one further length.
-/

namespace CollatzAlphabet
open Finset Rauzy
open scoped Classical
noncomputable section

def spikes (n : ℕ) : Bool := decide (∃ e : ℕ, n = 2^e)

private lemma spike_gap {i j : ℕ} (hi : spikes i = true) (hj : spikes j = true)
    (hlt : i < j) : i+i ≤ j := by
  obtain ⟨e,rfl⟩ := of_decide_eq_true hi
  obtain ⟨f,rfl⟩ := of_decide_eq_true hj
  have h : e < f := by
    by_contra! he
    exact hlt.not_ge (Nat.pow_le_pow_right (by decide) he)
  rw [←Nat.mul_two,←pow_succ]
  exact Nat.pow_le_pow_right (by decide) h

lemma spikes_separate (i j : ℕ) (hij : i < j) : ∃ k, spikes (i+k) ≠ spikes (j+k) := by
  have hp : j < 2^j := Nat.lt_two_pow_self
  let k := 2^j-i
  have hi : spikes (i+k) = true := decide_eq_true (show ∃ e, i+k = 2^e from ⟨j,by unfold k; omega⟩)
  refine ⟨k,?_⟩
  intro he
  have hg := spike_gap hi (he ▸ hi : spikes (j+k) = true) (by omega)
  unfold k at hg
  omega

lemma spikes_factors {w : ℕ} (hw : 0 < w) : factors spikes w ≤ 3*w := by
  let S := (range w).image (word spikes w)
  let mark (i : Fin w) (j : Fin w) : Bool := decide (j = i)
  let D := insert (fun _ : Fin w ↦ false) (univ.image mark)
  have hs : occurrences spikes w ⊆ S ∪ D := by
    intro f hf
    obtain ⟨a,rfl⟩ : ∃ a, word spikes w a = f := by simpa [occurrences] using hf
    by_cases ha : a < w
    · exact mem_union_left _ (mem_image_of_mem _ (mem_range.mpr ha))
    apply mem_union_right
    by_cases h : ∃ i : Fin w, spikes (a+i.val) = true
    · obtain ⟨i,hi⟩ := h
      apply mem_insert_of_mem
      refine mem_image.mpr ⟨i,mem_univ _,?_⟩
      funext j
      by_cases he : j = i
      · simpa [mark,word,he] using hi.symm
      have hj : spikes (a+j.val) ≠ true := by
        intro hj
        rcases lt_or_gt_of_ne (show j.val ≠ i.val from fun h ↦ he (Fin.ext h)) with hlt|hlt
        · have hg := spike_gap hj hi (by omega)
          omega
        have hg := spike_gap hi hj (by omega)
        omega
      simp [mark,word,he,hj]
    · apply mem_insert.mpr
      left
      funext j
      exact Bool.eq_false_iff.mpr (fun hj ↦ h ⟨j,hj⟩)
  have hS : #S ≤ w := card_image_le.trans_eq (card_range _)
  have hD : #D ≤ w+1 := (card_insert_le _ _).trans (Nat.succ_le_succ
    (card_image_le.trans_eq (by simp)))
  rw [← occurrence_count]
  exact (card_le_card hs).trans ((card_union_le _ _).trans (by omega))

theorem splice {y : ℕ → Bool} {N C w : ℕ} (hw : 0 < w)
    (hf : #((Finset.range N).image (Rauzy.word y w)) ≤ C*w) :
    ∃ z : ℕ → Bool, (∀ i < N, z i = y i) ∧ factors z w ≤ (C+5)*w ∧
      ∀ i j : ℕ, i < j → ∃ k, z (i+k) ≠ z (j+k) := by
  let z (i : ℕ) := if i < N then y i else spikes (i-N)
  have hz (i : ℕ) (hi : i < N) : z i = y i := if_pos hi
  have ht (i : ℕ) : z (N+i) = spikes i := by simp [z]
  refine ⟨z,hz,?_,?_⟩
  · let A := (range N).image (word y w)
    let B := (range w).image (fun i ↦ word z w (N-1-i))
    have hs : occurrences z w ⊆ (A ∪ B) ∪ occurrences spikes w := by
      intro f h
      obtain ⟨i,rfl⟩ : ∃ i, word z w i = f := by simpa [occurrences] using h
      by_cases hi : i < N
      · apply mem_union_left
        by_cases hj : i+w ≤ N
        · apply mem_union_left
          refine mem_image.mpr ⟨i,mem_range.mpr hi,?_⟩
          exact funext fun j ↦ (hz (i+j.val) (by omega)).symm
        apply mem_union_right
        refine mem_image.mpr ⟨N-1-i,mem_range.mpr (by omega),?_⟩
        rw [show N-1-(N-1-i) = i by omega]
      apply mem_union_right
      have he : word z w i = word spikes w (i-N) := by
        funext j
        exact (show z (i+j.val) = spikes (i-N+j.val) by
          rw [show i+j.val = N+(i-N+j.val) by omega,ht])
      exact he.symm ▸ word_mem _ _ _
    have h₁ : #A ≤ C*w := hf
    have h₂ : #B ≤ w := card_image_le.trans_eq (card_range _)
    have h₃ : #(occurrences spikes w) ≤ 3*w := (occurrence_count _ _).le.trans (spikes_factors hw)
    have h₄ := card_union_le A B
    rw [←occurrence_count,add_mul]
    exact (card_le_card hs).trans ((card_union_le _ _).trans (by omega))
  · intro i j hij
    obtain ⟨k,hk⟩ := spikes_separate i j hij
    refine ⟨N+k,?_⟩
    rwa [show i+(N+k) = N+(i+k) by omega,show j+(N+k) = N+(j+k) by omega,ht,ht]

end
end CollatzAlphabet
