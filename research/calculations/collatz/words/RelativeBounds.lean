import RelativeGrowth
import LZParsing
import RotationCuts

/-!
# Finite lower bounds measured relative to input length

The comparator can be any finite word with at most K times w distinct
internal length-w factors, and can vary at every observation horizon.
-/

namespace CollatzAlphabet.Novel
open Finset
variable {f : ℕ → ℕ} {seq : ℕ → ℕ → Bool}

lemma finite_mismatch_first (y z : ℕ → Bool) (N : ℕ) :
    FirstHits y N (mismatches y z N) (finiteWords z N) := by
  intro w a hw ha _ hn
  by_contra he
  apply hn
  apply mem_image.mpr
  refine ⟨a,mem_range.mpr (by omega),?_⟩
  funext i
  have hi := i.isLt
  change z (a+i.val) = y (a+i.val)
  by_contra hm
  have hc : a+i.val ∈ mismatches y z N :=
    mem_filter.mpr ⟨mem_range.mpr (by omega),Ne.symm hm⟩
  exact he ⟨_,hc,by omega,by omega⟩

theorem RichPrefixes.relative_lz (h : RichPrefixes f seq) (A : ℕ) :
    ∃ H : ℕ, ∀ {N J x k : ℕ}, H*(J+1) < N → x ≤ 2^J →
      Set.InjOn (fun i : ℕ => f^[i] x) (Set.Iio N) →
      LZParse (seq x) N k → A * Nat.log 2 (N/(J+1)) < k := by
  obtain ⟨H,hh⟩ := h.relative_cost A 0
  refine ⟨H,?_⟩
  intro N J x k hN hx hi hp
  obtain ⟨P,hcard,hp⟩ := hp.cover
  have hs := hh hN hx hi (hp.first.bounds (fun _ _ ↦ by simp))
  exact hs.trans_le (card_image_le.trans hcard)

theorem RichPrefixes.relative_hamming (h : RichPrefixes f seq) (A K : ℕ) :
    ∃ H : ℕ, ∀ {N J x : ℕ} {z : ℕ → Bool}, H*(J+1) < N → x ≤ 2^J →
      Set.InjOn (fun i : ℕ => f^[i] x) (Set.Iio N) →
      (∀ w > 0, #(finiteWords z N w) ≤ K*w) →
      A * Nat.log 2 (N/(J+1)) < hamming (seq x) z N := by
  obtain ⟨H,hh⟩ := h.relative_cost A K
  refine ⟨H,?_⟩
  intro N J x z hN hx hi hz
  exact hh hN hx hi ((finite_mismatch_first _ _ _).bounds hz)

end CollatzAlphabet.Novel
