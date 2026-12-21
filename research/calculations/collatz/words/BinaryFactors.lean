import ParseGraphApi

/-!
# Gaps of factor complexity and right-special factors

Over a binary alphabet the possible extensions on the right are two
families. Their intersection consists of the factors with non-deterministic
continuation. The size of the intersection is bounded by the first
difference of the factor count, small at some scale between 2n and 4n.
-/

namespace CollatzAlphabet.Rauzy
open Finset
open scoped Classical
noncomputable section

def word (y : ℕ → Bool) (w i : ℕ) : Fin w → Bool := fun k => y (i+k.val)

def occurrences (y : ℕ → Bool) (w : ℕ) : Finset (Fin w → Bool) :=
  (Set.range (word y w)).toFinite.toFinset

lemma word_mem (y : ℕ → Bool) (w i : ℕ) : word y w i ∈ occurrences y w :=
  by simp [occurrences]

lemma occurrence_count (y : ℕ → Bool) (w : ℕ) :
    #(occurrences y w) = factors y w :=
  (Set.ncard_eq_toFinset_card _ (Set.range (word y w)).toFinite).symm

lemma word_of_block {y : ℕ → Bool} {i j w : ℕ} (h : block y i w = block y j w) :
    word y w i = word y w j :=
  eq_of_heq (Sigma.mk.inj h).2

lemma block_of_word {y : ℕ → Bool} {i j w : ℕ} (h : word y w i = word y w j) :
    block y i w = block y j w :=
  congrArg (fun f : Fin w → Bool => (⟨w,f⟩ : Letter)) h

lemma block_at {y : ℕ → Bool} {i j w k : ℕ} (h : block y i w = block y j w) (hk : k < w) :
    y (i+k) = y (j+k) :=
  congrFun (word_of_block h) ⟨k,hk⟩

lemma block_ext {y : ℕ → Bool} {i j w : ℕ} (h : ∀ k < w, y (i+k) = y (j+k)) :
    block y i w = block y j w :=
  block_of_word (funext fun k => h k.val k.isLt)

def extensions (y : ℕ → Bool) (w : ℕ) (b : Bool) : Finset (Fin (w+1) → Bool) :=
  (occurrences y (w+1)).filter (fun f => f (Fin.last w) = b)

def prefixes (y : ℕ → Bool) (w : ℕ) (b : Bool) : Finset (Fin w → Bool) :=
  (extensions y w b).image fun f => fun k => f (Fin.castSucc k)

lemma prefix_mem (y : ℕ → Bool) (w i : ℕ) :
    word y w i ∈ prefixes y w (y (i+w)) :=
  mem_image.mpr ⟨word y (w+1) i,mem_filter.mpr ⟨word_mem _ _ _,rfl⟩,rfl⟩

lemma prefix_cover (y : ℕ → Bool) (w : ℕ) :
    occurrences y w ⊆ prefixes y w false ∪ prefixes y w true := by
  intro f hf
  obtain ⟨i,rfl⟩ : ∃ i, word y w i = f := by simpa [occurrences] using hf
  have h := prefix_mem y w i
  cases e : y (i+w) with
  | false => rw [e] at h; exact mem_union_left _ h
  | true => rw [e] at h; exact mem_union_right _ h

def special (y : ℕ → Bool) (w : ℕ) : Finset Letter :=
  (prefixes y w false ∩ prefixes y w true).image (fun f => (⟨w,f⟩ : Letter))

lemma special_count (y : ℕ → Bool) (w : ℕ) :
    factors y w + #(special y w) ≤ factors y (w+1) := by
  have hs : #(extensions y w false) + #(extensions y w true) = #(occurrences y (w+1)) := by
    have h := card_filter_add_card_filter_not (s:=occurrences y (w+1))
      (fun f => f (Fin.last w) = false)
    simpa [extensions] using h
  rw [← occurrence_count,← occurrence_count,← hs]
  calc
    _ ≤ #(prefixes y w false ∪ prefixes y w true) +
          #(prefixes y w false ∩ prefixes y w true) :=
      Nat.add_le_add (card_le_card (prefix_cover _ _)) card_image_le
    _ = _ := card_union_add_card_inter _ _
    _ ≤ _ := Nat.add_le_add card_image_le card_image_le

lemma special_of_two {y : ℕ → Bool} {w i j : ℕ}
    (h : block y i w = block y j w) (he : y (i+w) ≠ y (j+w)) :
    block y i w ∈ special y w := by
  have hi := prefix_mem y w i
  have hj := prefix_mem y w j
  rw [← word_of_block h] at hj
  refine mem_image.mpr ⟨word y w i,mem_inter.mpr ?_,rfl⟩
  cases ei : y (i+w) <;> cases ej : y (j+w) <;>
    simp only [ei,ej,ne_eq,not_true_eq_false] at hi hj he
  · exact ⟨hi,hj⟩
  · exact ⟨hj,hi⟩

lemma block_succ {y : ℕ → Bool} {w i j : ℕ}
    (h : block y i w = block y j w) (he : y (i+w) = y (j+w)) :
    block y (i+1) w = block y (j+1) w := by
  apply block_ext
  intro k hk
  rw [Nat.add_assoc, Nat.add_assoc]
  rcases lt_or_eq_of_le (by omega : 1+k ≤ w) with h'|h'
  · exact block_at h h'
  rwa [h']

lemma deterministic {y : ℕ → Bool} {w i j : ℕ}
    (h : block y i w = block y j w) (hs : block y i w ∉ special y w) :
    block y (i+1) w = block y (j+1) w :=
  block_succ h (by_contra fun he => hs (special_of_two h he))

theorem factors_mono (y : ℕ → Bool) : Monotone (factors y) := by
  apply monotone_nat_of_le_succ
  intro w
  exact (Nat.le_add_right _ _).trans (special_count y w)

/-- A bound at just one width suffices. -/
theorem choose_width {y : ℕ → Bool} {C n : ℕ}
    (h4 : factors y (4*n) ≤ C*(4*n)) (hn : 0 < n) :
    ∃ w, 2*n ≤ w ∧ w ≤ 4*n ∧ #(special y w) ≤ 2*C := by
  by_contra! h
  have growth (d : ℕ) (hd : d ≤ 2*n) :
      (2*C+1)*d ≤ factors y (2*n+d) := by
    induction d with
    | zero => simp
    | succ k ih =>
      have hg := special_count y (2*n+k)
      have hh := h (2*n+k) (by omega) (by omega)
      have hk := ih (by omega)
      rw [Nat.mul_succ,← Nat.add_assoc (2*n) k 1]
      omega
  have hl := growth (2*n) le_rfl
  rw [show 2*n+2*n = 4*n by omega] at hl
  nlinarith

end
end CollatzAlphabet.Rauzy
