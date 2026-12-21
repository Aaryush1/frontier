import Cube

/-! A size criterion via any fractional packing of the nonempty rows. -/
open Finset UnionClosed FranklPacking
namespace FranklBlocks
variable {α : Type*} [DecidableEq α]
variable {T F S : Finset (Finset α)}

/-- If two independent generators share a point, that point is present
in at least three quarters of their cube of subunions. -/
theorem shared_point (hF : IsUnionClosed F) (he : ∅ ∈ F)
    (hT : T ⊆ F) (hp : Private T) (ho : ¬Separate T) :
    ∃ i : α, 3 * 2 ^ T.card ≤ 4 * (F.filter (i ∈ ·)).card := by
  unfold Separate at ho
  push Not at ho
  obtain ⟨A,ha,B,hb,hne,i,hiA,hiB⟩ := ho
  let W := T.filter (i ∉ ·)
  have hsub : W ⊆ (T.erase A).erase B := by
    intro C hC
    obtain ⟨hc,hic⟩ := mem_filter.mp hC
    exact mem_erase.mpr ⟨by rintro rfl; contradiction,
      mem_erase.mpr ⟨by rintro rfl; contradiction,hc⟩⟩
  have hw : W.card + 2 ≤ T.card := by
    have hu := card_le_card hsub
    have h₁ := card_erase_add_one ha
    have h₂ := card_erase_add_one (mem_erase.mpr ⟨hne,hb⟩)
    omega
  have hh : (2:ℕ)^W.card * 4 ≤ 2 ^ T.card := by
    rw [show (4:ℕ)=2^2 by norm_num, ← pow_add]
    exact Nat.pow_le_pow_right (by decide) hw
  have hc := card_filter_add_card_filter_not (s:=cube T) (fun x => i ∈ x)
  rw [cube_card hp,cube_omit hp] at hc
  change ((cube T).filter (i ∈ ·)).card + 2^W.card = 2^T.card at hc
  have hf := card_le_card (filter_subset_filter (fun x => i ∈ x) (cube_subset hF he hT))
  exact ⟨i, by omega⟩

/-- The half conclusion if a generated cube has at least two thirds the size of F. -/
theorem private_rows (hF : IsUnionClosed F) (he : ∅ ∈ F)
    (hT : T ⊆ F) (ht : T.Nonempty) (hp : Private T)
    (hsize : 2 * F.card ≤ 3 * 2^T.card) :
    ∃ i : α, (1/2 : ℚ) * F.card ≤ ((F.filter (i ∈ ·)).card : ℚ) := by
  by_cases hd : Separate T
  · have hn : ∀ A ∈ T,A.Nonempty := by
      intro A ha
      obtain ⟨i,hi,_⟩ := hp _ ha
      exact ⟨i,hi⟩
    exact disjoint_rows hF he hT ht hn hd (by rw [pow_succ]; omega)
  obtain ⟨i,hi⟩ := shared_point hF he hT hp hd
  have hh : F.card ≤ 2 * (F.filter (i ∈ ·)).card := by omega
  refine ⟨i,?_⟩
  have hc : (F.card : ℚ) ≤ 2 * ((F.filter (i ∈ ·)).card : ℚ) := by exact_mod_cast hh
  linarith

/-- A sufficient condition purely in terms of a weighted row collection.
Each point may carry total row weight at most one. -/
theorem fractional_rows (hF : IsUnionClosed F) (he : ∅ ∈ F) (hs : S ⊆ F)
    (hn : ∀ A ∈ S,A.Nonempty) (w : Finset α → ℝ)
    (hw : ∀ A ∈ S,0 ≤ w A) (hp : ∀ i : α,(∑ A ∈ S.filter (i ∈ ·), w A) ≤ 1)
    (k : ℕ) (hweight : (k : ℝ) < ∑ A ∈ S, w A)
    (hsize : F.card ≤ 3 * 2^k) :
    ∃ i : α, (1/2 : ℚ) * F.card ≤ ((F.filter (i ∈ ·)).card : ℚ) := by
  obtain ⟨T,hT,ht,hc⟩ := roundPacking S w (fun _ => 1) 1 hn hw zero_le_one hp
  simp only [mul_one,one_mul,sum_const,nsmul_eq_mul] at hc
  have hk : k < T.card := by exact_mod_cast hweight.trans_le hc
  have hu := Nat.pow_le_pow_right (n:=2) (by decide) (Nat.succ_le_of_lt hk)
  rw [pow_succ] at hu
  exact private_rows hF he (Subset.trans hT hs) (card_pos.mp (by omega)) ht (by omega)


/-- The integer endpoint of the fractional criterion gains a larger range
of family sizes, by the equality case of the rounding argument. -/
theorem fractional_endpoint (hF : IsUnionClosed F) (he : ∅ ∈ F) (hs : S ⊆ F)
    (hn : ∀ A ∈ S,A.Nonempty) (w : Finset α → ℝ)
    (hw : ∀ A ∈ S,0 ≤ w A) (hp : ∀ i : α,(∑ A ∈ S.filter (i ∈ ·), w A) ≤ 1)
    (k : ℕ) (hk : 0 < k) (hweight : (k : ℝ) ≤ ∑ A ∈ S, w A)
    (hsize : F.card ≤ 2^(k+1)) :
    ∃ i : α, (1/2 : ℚ) * F.card ≤ ((F.filter (i ∈ ·)).card : ℚ) := by
  obtain ⟨T,hT,ht,hc,ha⟩ := roundStrong S w (fun _ => 1) 1 hn hw zero_le_one hp
  simp only [mul_one,one_mul,sum_const,nsmul_eq_mul] at hc ha
  have hle : k ≤ T.card := by exact_mod_cast hweight.trans hc
  have hne : T.Nonempty := card_pos.mp (hk.trans_le hle)
  rcases hle.eq_or_lt with heq | hlt
  · have hdis : Separate T := ha (hc.antisymm (heq ▸ hweight))
    rw [heq] at hsize
    exact disjoint_rows hF he (Subset.trans hT hs) hne (fun _ h => hn _ (hT h)) hdis hsize
  have hu := Nat.pow_le_pow_right (n:=2) (by decide) (Nat.succ_le_of_lt hlt)
  exact private_rows hF he (Subset.trans hT hs) hne ht (by omega)

/-- Arbitrary families can first have the empty row adjoined. -/
theorem insert_empty_closed (hF : IsUnionClosed F) : IsUnionClosed (insert ∅ F) := by
  intro A ha B hb
  rcases mem_insert.mp ha with rfl | h
  · simpa using hb
  rcases mem_insert.mp hb with rfl | h'
  · simpa using (mem_insert_of_mem h : A ∈ insert ∅ F)
  exact mem_insert_of_mem (hF _ h _ h')

theorem remove_empty_conclusion
    (h : ∃ i : α, (1/2 : ℚ) * (insert ∅ F).card ≤
       (((insert ∅ F).filter (i ∈ ·)).card : ℚ)) :
    ∃ i : α, (1/2 : ℚ) * F.card ≤ ((F.filter (i ∈ ·)).card : ℚ) := by
  obtain ⟨i,hi⟩ := h
  have he : (insert ∅ F).filter (i ∈ ·) = F.filter (i ∈ ·) := by
    ext y
    rw [mem_filter,mem_filter,mem_insert]
    constructor
    · rintro ⟨h | h,hi⟩
      · subst y
        exact (notMem_empty _ hi).elim
      exact ⟨h,hi⟩
    exact fun h => ⟨Or.inr h.1,h.2⟩
  rw [he] at hi
  refine ⟨i,le_trans ?_ hi⟩
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr
    (card_le_card (subset_insert ∅ F))) (by norm_num)

end FranklBlocks
#print axioms FranklBlocks.fractional_rows
#print axioms FranklBlocks.fractional_endpoint
#print axioms FranklBlocks.remove_empty_conclusion
