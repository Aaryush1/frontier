import LocalParsing
import Coding
import JumpDef

/-!
# A fixed dilation forces arbitrarily many factors

Assume the uniform height bound for bounded coefficient vocabularies.
Any length with only linearly many factors then controls the size of
the states over an arbitrarily long constant multiple of that length.
The resulting parity blocks are all distinct.
-/
namespace CollatzAlphabet
open Finset CollatzVisits
open scoped Classical

lemma word_bits (x w t : ℕ) :
    Rauzy.word (bits x) w t = CollatzPieces.word w (T^[t] x) := by
  funext j
  simp only [Rauzy.word,bits,CollatzPieces.word,add_comm t j.val,Function.iterate_add_apply]

lemma distinct_tails {x : ℕ} (hi : Function.Injective (fun i : ℕ => T^[i] x)) :
    ∀ i j : ℕ, i < j → ∃ k, bits x (i+k) ≠ bits x (j+k) := by
  intro i j hij
  by_contra! he
  let w := T^[i] x + T^[j] x
  have h : Rauzy.word (bits x) w i = Rauzy.word (bits x) w j :=
    funext fun k => he k.val
  rw [word_bits,word_bits] at h
  exact hij.ne (hi (CollatzPieces.word_injective
    ((Nat.le_add_right _ _).trans_lt (Nat.lt_two_pow_self (n:=w)))
    ((Nat.le_add_left _ _).trans_lt (Nat.lt_two_pow_self (n:=w))) h))

lemma many_words {x r w : ℕ} (hi : Function.Injective (fun i : ℕ => T^[i] x))
    (h : ∀ i ≤ r, T^[i] x < 2^w) : r < factors (bits x) w := by
  let W := Rauzy.word (bits x) w
  have hinj : Set.InjOn W ↑(range (r+1)) := by
    intro i hi' j hj' eq
    unfold W at eq
    rw [word_bits,word_bits] at eq
    exact hi (CollatzPieces.word_injective (h _ (Nat.le_of_lt_succ (mem_range.mp hi')))
      (h _ (Nat.le_of_lt_succ (mem_range.mp hj'))) eq)
  have hs : (range (r+1)).image W ⊆ Rauzy.occurrences (bits x) w := by
    intro a ha
    obtain ⟨i,_,rfl⟩ := mem_image.mp ha
    exact Rauzy.word_mem _ _ _
  have hl := card_le_card hs
  rw [card_image_of_injOn hinj,card_range,Rauzy.occurrence_count] at hl
  exact hl

theorem jump_of_height (height : HeightLaw) {x : ℕ}
    (hi : Function.Injective (fun i : ℕ => T^[i] x)) : Jumps (bits x) := by
  intro C
  obtain ⟨q,H,hcode⟩ := codingLaw x (12*C+2) (2*C+1)
  obtain ⟨L,hL⟩ := height q H
  refine ⟨L+1,by omega,?_⟩
  intro R
  obtain ⟨r,hr⟩ := hcode (56*C*R+2)
  obtain ⟨n₀,h₀⟩ := hL r R
  refine ⟨max n₀ 4,?_⟩
  intro n hn hc
  obtain ⟨hn₀,hn₄⟩ := max_le_iff.mp hn
  refine (many_words hi ?_).le
  intro t ht
  obtain ⟨V,s,hq,hH,hs,hp⟩ := parse_low hc (distinct_tails hi) hn₄ R t ht
  obtain ⟨ι,I,a,b,c,y,hι,hab,hc',hcoeff,he,hy⟩ := hr n (by omega) V t s hq hH hs hp
  have h := h₀ n hn₀ t ht ι hι a b c hab hc' hcoeff y he
  refine (hy.trans h).trans_lt ?_
  apply pow_lt_pow_right₀ (by decide : 1 < (2:ℕ))
  rw [add_mul,one_mul]
  omega

theorem Jumps.superlinear {y : ℕ → Bool} (hj : Jumps y) (C M : ℕ) :
    ∃ n ≥ M, C*n < factors y n := by
  obtain ⟨K,hK,h⟩ := hj C
  obtain ⟨n₀,h₀⟩ := h (C*K+1)
  let n := max (max n₀ M) 1
  have hm : M ≤ n := by unfold n; omega
  by_cases hsmall : factors y n ≤ C*n
  · have hl := h₀ n (by unfold n; omega) hsmall
    refine ⟨K*n,hm.trans (Nat.le_mul_of_pos_left n hK),?_⟩
    rw [add_mul,one_mul,mul_assoc] at hl
    have : 0 < n := by unfold n; omega
    omega
  exact ⟨n,hm,not_le.mp hsmall⟩

end CollatzAlphabet
