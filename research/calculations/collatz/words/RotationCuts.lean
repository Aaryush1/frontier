import HammingCuts

/-!
# Rotating a finite comparison word

A cyclic rotation preserves the number of mismatches. One extra cut
accounts for every factor that crosses the wrap point. Only factors
entirely contained in the original finite comparison word are counted.
-/

namespace CollatzAlphabet.Novel
open Finset

noncomputable def finiteWords (z : ℕ → Bool) (N : ℕ) : Language :=
  fun w ↦ (range (N+1-w)).image (Rauzy.word z w)

def rotated (y : ℕ → Bool) (N a i : ℕ) := y ((i+a)%N)

def rotatedCuts (y z : ℕ → Bool) (N a : ℕ) :=
  insert (N-a) ((range N).filter fun i ↦ (i+a)%N ∈ mismatches y z N)

lemma rotated_card (y z : ℕ → Bool) (N a : ℕ) :
    #(rotatedCuts y z N a) ≤ hamming y z N + 1 := by
  apply (card_insert_le _ _).trans
  apply Nat.add_le_add_right
  apply card_le_card_of_injOn (fun i : ℕ ↦ (i+a)%N)
  · exact fun _ hi ↦ (mem_filter.mp hi).2
  intro i hi j hj he
  have hi' := mem_range.mp (mem_filter.mp hi).1
  have hj' := mem_range.mp (mem_filter.mp hj).1
  exact (Nat.ModEq.add_right_cancel' a (show i+a ≡ j+a [MOD N] from he)).eq_of_lt_of_lt hi' hj'

private lemma rotate_interval {a N i w : ℕ}
    (ha : a < N) (hi : i+w ≤ N) (hcut : N-a < i ∨ i+w ≤ N-a) :
    ∃ b : ℕ, b+w ≤ N ∧ ∀ j < w, (i+j+a)%N = b+j := by
  rcases hcut with h|h
  · refine ⟨i+a-N,by omega,?_⟩
    intro j hj
    rw [Nat.mod_eq_sub_mod (by omega : N ≤ i+j+a),
      Nat.mod_eq_of_lt (by omega : i+j+a-N < N)]
    omega
  refine ⟨i+a,by omega,?_⟩
  intro j hj
  rw [Nat.mod_eq_of_lt (by omega : i+j+a < N)]
  omega

theorem rotated_first (y z : ℕ → Bool) {a N : ℕ} (ha : a < N) :
    FirstHits (rotated y N a) N (rotatedCuts y z N a) (finiteWords z N) := by
  intro w i hw hi _ hn
  by_contra he
  have hcut : N-a < i ∨ i+w ≤ N-a := by
    by_contra! h
    exact he ⟨N-a,mem_insert_self _ _,h.1,h.2⟩
  obtain ⟨b,hb,hr⟩ := rotate_interval ha hi hcut
  apply hn
  apply mem_image.mpr
  refine ⟨b,mem_range.mpr (by omega),?_⟩
  funext j
  have hj := j.isLt
  change z (b+j.val) = y ((i+j.val+a)%N)
  rw [hr _ hj]
  by_contra hm
  have hz : b+j.val ∈ mismatches y z N := mem_filter.mpr ⟨mem_range.mpr (by omega),Ne.symm hm⟩
  have hz' : i+j.val ∈ rotatedCuts y z N a := by
    apply mem_insert_of_mem
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),by rwa [hr _ hj]⟩
  exact he ⟨_,hz',by omega,by omega⟩

end CollatzAlphabet.Novel
