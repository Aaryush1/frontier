import FirstHits

/-! # Mismatches from a word with few factors are sufficient cuts -/

namespace CollatzAlphabet.Novel
open Finset

def mismatches (y z : ℕ → Bool) (N : ℕ) : Finset ℕ :=
  (range N).filter fun i ↦ y i ≠ z i

def hamming (y z : ℕ → Bool) (N : ℕ) : ℕ := #(mismatches y z N)

theorem mismatch_first (y z : ℕ → Bool) (N : ℕ) :
    FirstHits y N (mismatches y z N) (fun w ↦ (range N).image (Rauzy.word z w)) := by
  intro w a hw ha _ hmiss
  by_contra! h
  apply hmiss
  apply mem_image.mpr
  refine ⟨a,mem_range.mpr (by omega),?_⟩
  funext i
  have hi := i.isLt
  change z (a+i.val) = y (a+i.val)
  by_contra he
  have hm : a+i.val ∈ mismatches y z N :=
    mem_filter.mpr ⟨mem_range.mpr (by omega),Ne.symm he⟩
  have := h (a+i.val) hm
  omega

theorem mismatch_bound {y z : ℕ → Bool} {N K : ℕ}
    (hz : ∀ w > 0, prefixCount z w N ≤ K*w) :
    BoundsFactors y N K (mismatches y z N) :=
  (mismatch_first y z N).bounds hz

end CollatzAlphabet.Novel
