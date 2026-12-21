import WindowCover

/-!
# First occurrences between arbitrary cut positions

A first occurrence of a factor fits inside a cut-free interval or crosses
a cut. The cost of a crossing is at most one block length per cut. We
keep one block length of slack for the initial positions of each window.
-/

namespace CollatzAlphabet.Fragments
open Finset
open scoped Classical
noncomputable section

def FirstAt (y : ℕ → Bool) (w i : ℕ) : Prop :=
  ∀ j < i, Rauzy.word y w i ≠ Rauzy.word y w j

/-- Starts of first occurrences whose entire block fits into [a,b). -/
def entries (y : ℕ → Bool) (w a b : ℕ) :=
  (Ico a (b+1-w)).filter (FirstAt y w)

/-- In any uncut interval the new blocks at each width number at most K
times that width. The language may vary freely between these intervals. -/
def Budget (y : ℕ → Bool) (N K : ℕ) (S : Finset ℕ) : Prop :=
  ∀ a b, a ≤ b → b ≤ N → S ∩ Ioo a b = ∅ → ∀ w > 0, #(entries y w a b) ≤ K*w

variable {y : ℕ → Bool} {S : Finset ℕ} {N K w i a b j : ℕ}

lemma mem_entries : i ∈ entries y w a b ↔ a ≤ i ∧ i+w ≤ b ∧ FirstAt y w i := by
  simp only [entries,mem_filter,mem_Ico]
  rw [show i < b+1-w ↔ i+w ≤ b by omega,and_assoc]

lemma entries_injective (y : ℕ → Bool) (w a b : ℕ) :
    Set.InjOn (Rauzy.word y w) ↑(entries y w a b) := by
  intro i hi j hj he
  rcases lt_trichotomy i j with h|h|h
  · exact ((mem_entries.mp hj).2.2 _ h he.symm).elim
  · exact h
  exact ((mem_entries.mp hi).2.2 _ h he).elim

lemma entry_split (y : ℕ → Bool) (w a b j : ℕ) :
    #(entries y w a b) ≤ #(entries y w a j) + #(entries y w j b) + w := by
  have hs : entries y w a b ⊆ (entries y w a j ∪ entries y w j b) ∪ Ico (j-w) j := by
    intro i hi
    obtain ⟨ha,hb,h⟩ := mem_entries.mp hi
    by_cases hl : i+w ≤ j
    · exact mem_union_left _ (mem_union_left _ (mem_entries.mpr ⟨ha,hl,h⟩))
    by_cases hr : j ≤ i
    · exact mem_union_left _ (mem_union_right _ (mem_entries.mpr ⟨hr,hb,h⟩))
    exact mem_union_right _ (mem_Ico.mpr ⟨by omega,by omega⟩)
  exact (card_le_card hs).trans ((card_union_le _ _).trans
    (Nat.add_le_add (card_union_le _ _) (by rw [Nat.card_Ico]; omega)))

lemma cut_split (h : j ∈ S ∩ Ioo a b) :
    #(S ∩ Ioo a j) + #(S ∩ Ioo j b) + 1 ≤ #(S ∩ Ioo a b) := by
  obtain ⟨hj,hk⟩ := mem_Ioo.mp (mem_inter.mp h).2
  have hd : Disjoint (S ∩ Ioo a j) (S ∩ Ioo j b) := by
    rw [disjoint_left]
    intro i hi he
    exact (mem_Ioo.mp (mem_inter.mp hi).2).2.not_ge (mem_Ioo.mp (mem_inter.mp he).2).1.le
  have hn : j ∉ (S ∩ Ioo a j) ∪ (S ∩ Ioo j b) := by simp
  rw [← card_union_of_disjoint hd,← card_insert_of_notMem hn]
  apply card_le_card
  intro i hi
  rcases mem_insert.mp hi with rfl|hi
  · exact h
  rcases mem_union.mp hi with hi|hi
  · obtain ⟨hs,hl⟩ := mem_inter.mp hi
    exact mem_inter.mpr ⟨hs,mem_Ioo.mpr ⟨(mem_Ioo.mp hl).1,(mem_Ioo.mp hl).2.trans hk⟩⟩
  obtain ⟨hs,hl⟩ := mem_inter.mp hi
  exact mem_inter.mpr ⟨hs,mem_Ioo.mpr ⟨hj.trans (mem_Ioo.mp hl).1,(mem_Ioo.mp hl).2⟩⟩

lemma Budget.count {a b : ℕ} (h : Budget y N K S) (hw : 0 < w) (ha : a ≤ b) (hb : b ≤ N) :
    #(entries y w a b) + w ≤ (K+1)*(#(S ∩ Ioo a b)+1)*w := by
  by_cases hz : S ∩ Ioo a b = ∅
  · rw [hz,card_empty,zero_add,mul_one,add_mul,one_mul]
    exact Nat.add_le_add (h a b ha hb hz w hw) le_rfl
  obtain ⟨j,hj⟩ := nonempty_iff_ne_empty.mpr hz
  obtain ⟨hl,hr⟩ := mem_Ioo.mp (mem_inter.mp hj).2
  have hleft := Budget.count h hw hl.le (hr.le.trans hb)
  have hright := Budget.count h hw hr.le hb
  have hsum : #(S ∩ Ioo a j)+1+(#(S ∩ Ioo j b)+1) ≤ #(S ∩ Ioo a b)+1 := by
    have := cut_split hj
    omega
  apply le_trans _ (Nat.mul_le_mul_right w (Nat.mul_le_mul_left (K+1) hsum))
  rw [mul_add,add_mul]
  have := entry_split y w a b j
  omega
termination_by b-a
decreasing_by all_goals omega

lemma prefix_entries (y : ℕ → Bool) (w n m : ℕ) :
    prefixCount y w m ≤ n + #(entries y w n (m+w)) := by
  let A := range n ∪ entries y w n (m+w)
  have hs : (range m).image (Rauzy.word y w) ⊆ A.image (Rauzy.word y w) := by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    have he : ∃ k, Rauzy.word y w k = Rauzy.word y w i := ⟨i,rfl⟩
    let k := Nat.find he
    have hk : k ≤ i := Nat.find_min' he rfl
    refine mem_image.mpr ⟨k,?_,Nat.find_spec he⟩
    by_cases hn : k < n
    · exact mem_union_left _ (mem_range.mpr hn)
    refine mem_union_right _ (mem_entries.mpr ⟨not_lt.mp hn,?_,?_⟩)
    · have := mem_range.mp hi
      omega
    intro j hj hjk
    exact Nat.find_min he hj (hjk.symm.trans (Nat.find_spec he))
  exact (card_le_card hs).trans (card_image_le.trans
    ((card_union_le _ _).trans (by rw [card_range])))

theorem Budget.bounds (h : Budget y N K S) : Novel.BoundsFactors y N K S := by
  intro n m hn hm
  have hk : S ∩ Ioo n (m+8*n) ⊆ S ∩ Ico n (m+8*n) := by
    intro i hi
    obtain ⟨hs,hl⟩ := mem_inter.mp hi
    exact mem_inter.mpr ⟨hs,mem_Ico.mpr ⟨(mem_Ioo.mp hl).1.le,(mem_Ioo.mp hl).2⟩⟩
  apply (prefix_entries y (8*n) n m).trans
  rw [add_comm n]
  exact (Nat.add_le_add le_rfl (by omega : n ≤ 8*n)).trans
    ((h.count (by omega) (by omega) hm).trans
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.add_le_add (card_le_card hk) le_rfl))))

end
end CollatzAlphabet.Fragments
