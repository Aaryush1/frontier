import Blocks
import Packing

/-!
# Frankl's conclusion for large cubes of disjoint rows

For a union-closed family containing the empty row and k disjoint nonempty
rows, the half-frequency conclusion holds if its size is at most 2^(k+1).
-/
open Finset UnionClosed FranklPacking
namespace FranklBlocks
variable {α : Type*} [DecidableEq α]
variable {T F : Finset (Finset α)} {A : Finset α}

def cube (T : Finset (Finset α)) := T.powerset.image fun S => S.biUnion id

theorem cube_mem {x : Finset α} :
    x ∈ cube T ↔ ∃ S ⊆ T, S.biUnion id = x := by
  simp only [cube,mem_image,mem_powerset]

private theorem union_mem (hF : IsUnionClosed F) (he : ∅ ∈ F)
    (hT : T ⊆ F) : T.biUnion id ∈ F := by
  induction T using Finset.induction_on with
  | empty => simpa using he
  | @insert A S _ ih =>
    rw [biUnion_insert]
    exact hF A (hT (mem_insert_self ..)) _
      (ih (Subset.trans (subset_insert _ _) hT))

theorem cube_subset (hF : IsUnionClosed F) (he : ∅ ∈ F)
    (hT : T ⊆ F) : cube T ⊆ F := by
  intro x hx
  obtain ⟨S,hs,rfl⟩ := cube_mem.mp hx
  exact union_mem hF he (Subset.trans hs hT)

private lemma recover {S U : Finset (Finset α)} (hp : Private T) (hs : S ⊆ T)
    (hu : U ⊆ T) (he : S.biUnion id = U.biUnion id) : S ⊆ U := by
  intro A ha
  obtain ⟨i,hi,h⟩ := hp _ (hs ha)
  have hi' : i ∈ U.biUnion id := he ▸ mem_biUnion.mpr ⟨A,ha,hi⟩
  obtain ⟨B,hb,hib⟩ := mem_biUnion.mp hi'
  rwa [h B (hu hb) hib]

theorem cube_card (hp : Private T) : (cube T).card = 2 ^ T.card := by
  rw [cube,card_image_of_injOn,card_powerset]
  intro S hs U hu he
  exact Subset.antisymm (recover hp (mem_powerset.mp hs) (mem_powerset.mp hu) he)
    (recover hp (mem_powerset.mp hu) (mem_powerset.mp hs) he.symm)

theorem cube_omit (hp : Private T) (i : α) :
    ((cube T).filter (i ∉ ·)).card = 2 ^ (T.filter (i ∉ ·)).card := by
  let H := T.filter (i ∉ ·)
  have hs : H ⊆ T := filter_subset _ _
  have hh : Private H := by
    intro A ha
    obtain ⟨j,hj,hj'⟩ := hp _ (hs ha)
    exact ⟨j,hj,fun B hb => hj' B (hs hb)⟩
  rw [← cube_card hh]
  congr 1
  ext x
  rw [mem_filter,cube_mem,cube_mem]
  constructor
  · rintro ⟨⟨S,hS,rfl⟩,h⟩
    exact ⟨S,fun A ha => mem_filter.mpr ⟨hS ha,fun hi =>
      h (mem_biUnion.mpr ⟨A,ha,hi⟩)⟩,rfl⟩
  rintro ⟨S,hS,rfl⟩
  refine ⟨⟨S,Subset.trans hS hs,rfl⟩,?_⟩
  intro h
  obtain ⟨A,ha,hi⟩ := mem_biUnion.mp h
  exact (mem_filter.mp (hS ha)).2 hi

theorem separate_private (hd : Separate T) (hn : ∀ A ∈ T, A.Nonempty) :
    Private T := by
  intro A ha
  obtain ⟨i,hi⟩ := hn A ha
  exact ⟨i,hi,fun B hb hib => by
    by_contra h
    exact hd _ ha _ hb (Ne.symm h) _ hi hib⟩

private theorem extreme {y : Finset α} (hd : Separate T) (ha : A ∈ T)
    (hy : y ∈ cube T) : y ∩ A = ∅ ∨ y ∩ A = A := by
  obtain ⟨S,hS,rfl⟩ := cube_mem.mp hy
  by_cases h : A ∈ S
  · exact Or.inr (inter_eq_right.mpr (fun i hi => mem_biUnion.mpr ⟨A,h,hi⟩))
  left
  apply eq_empty_of_forall_notMem
  intro i hi
  obtain ⟨hy,ha'⟩ := mem_inter.mp hi
  obtain ⟨B,hb,hi'⟩ := mem_biUnion.mp hy
  exact hd _ ha B (hS hb) (by rintro rfl; exact h hb) i ha' hi'

private theorem cancel {x : Finset α} (hd : Separate T) (ha : A ∈ T)
    (hx : x ∪ A ∈ cube T) (he : x ∩ A = ∅) : x ∈ cube T := by
  obtain ⟨S,hS,hs⟩ := cube_mem.mp hx
  refine cube_mem.mpr ⟨S.erase A,Subset.trans (erase_subset _ _) hS,?_⟩
  ext i
  constructor
  · intro hi
    obtain ⟨B,hb,hiB⟩ := mem_biUnion.mp hi
    obtain ⟨hne,hb⟩ := mem_erase.mp hb
    have hu : i ∈ x ∪ A := hs ▸ mem_biUnion.mpr ⟨B,hb,hiB⟩
    exact (mem_union.mp hu).resolve_right (fun h => hd _ ha _ (hS hb) hne i h hiB)
  intro hi
  have hu : i ∈ S.biUnion id := by rw [hs]; exact mem_union_left _ hi
  obtain ⟨B,hb,hiB⟩ := mem_biUnion.mp hu
  refine mem_biUnion.mpr ⟨B,mem_erase.mpr ⟨?_,hb⟩,hiB⟩
  rintro rfl
  exact notMem_empty i (he ▸ mem_inter.mpr ⟨hi,hiB⟩)

theorem outside_boundary (hF : IsUnionClosed F) (hT : T ⊆ F)
    (hd : Separate T) : Boundary T (F \ cube T) := by
  intro A ha x hx hbad
  obtain ⟨hx,hm⟩ := mem_sdiff.mp hx
  have hc : x ∪ A ∈ cube T := by
    by_contra h
    exact hbad (mem_sdiff.mpr ⟨hF _ hx _ (hT ha),h⟩)
  refine ⟨fun he => hm (cancel hd ha hc he),?_,?_⟩
  · intro he
    exact hm ((union_eq_left.mpr (inter_eq_right.mp he)) ▸ hc)
  intro B hb hne
  have h : (x ∪ A) ∩ B = x ∩ B := by
    ext i
    simp only [mem_inter,mem_union]
    exact ⟨fun h => ⟨h.1.resolve_right (hd _ hb _ ha hne.symm i h.2),h.2⟩,
      fun h => ⟨Or.inl h.1,h.2⟩⟩
  rw [← h]
  exact extreme hd hb hc

theorem cube_balanced (hd : Separate T) (hp : Private T)
    {r : Finset α → α} (hr : Reps T r) :
    2 * misses T (cube T) r = (T.card : ℝ) * (cube T).card := by
  unfold misses
  rw [mul_sum,← nsmul_eq_mul,← sum_const]
  apply sum_congr rfl
  intro A ha
  have he : T.filter (r A ∉ ·) = T.erase A := by
    ext B
    rw [mem_filter,mem_erase]
    exact ⟨fun h => ⟨by rintro rfl; exact h.2 (hr _ h.1),h.1⟩,
      fun h => ⟨h.2,hd _ ha _ h.2 h.1 _ (hr _ ha)⟩⟩
  rw [cube_omit hp,cube_card hp,he]
  have hc : T.card = (T.erase A).card + 1 := (card_erase_add_one ha).symm
  rw [hc,pow_succ]
  push_cast
  ring

theorem from_misses (hT : T.Nonempty) {r : Finset α → α}
    (h : 2 * misses T F r ≤ (T.card : ℝ) * F.card) :
    ∃ i : α, (1/2 : ℚ) * F.card ≤ ((F.filter (i ∈ ·)).card : ℚ) := by
  by_contra! hbad
  rw [misses,mul_sum,← nsmul_eq_mul,← sum_const] at h
  apply h.not_gt
  apply sum_lt_sum_of_nonempty hT
  intro A _
  have hn : F.card < 2 * (F.filter (r A ∉ ·)).card := by
    have hh := hbad (r A)
    have he := card_filter_add_card_filter_not (s:=F) (fun x => r A ∈ x)
    have hk : 2 * (F.filter (r A ∈ ·)).card < F.card := by
      exact_mod_cast (show 2 * ((F.filter (r A ∈ ·)).card : ℚ) < F.card by linarith)
    omega
  exact_mod_cast hn

/-- The half-frequency conclusion for a family with many disjoint rows. -/
theorem disjoint_rows (hF : IsUnionClosed F) (he : ∅ ∈ F)
    (hT : T ⊆ F) (ht : T.Nonempty) (hn : ∀ A ∈ T,A.Nonempty)
    (hd : Separate T) (hm : F.card ≤ 2^(T.card+1)) :
    ∃ i : α, (1/2 : ℚ) * F.card ≤ ((F.filter (i ∈ ·)).card : ℚ) := by
  have hp := separate_private hd hn
  have hc := cube_subset hF he hT
  let Q := F \ cube T
  have hq : Q.card + (cube T).card = F.card := card_sdiff_add_card_eq_card hc
  have hsmall : Q.card ≤ 2^T.card := by
    rw [cube_card hp] at hq
    rw [pow_succ] at hm
    omega
  have hr : ∃ r, Reps T r := by
    classical
    obtain ⟨A,ha⟩ := ht
    obtain ⟨i,_⟩ := hn _ ha
    refine ⟨fun B => if hb : B ∈ T then (hn _ hb).choose else i,?_⟩
    intro B hb
    simpa [hb] using (hn B hb).choose_spec
  obtain ⟨r,hr,hb⟩ := (boundary_misses hd (outside_boundary hF hT hd) hr).2
  apply from_misses ht (r:=r)
  rw [misses_partition hc,mul_add,cube_balanced hd hp hr]
  have hq' : (Q.card : ℝ) + (cube T).card = F.card := by exact_mod_cast hq
  rw [← hq',mul_add]
  linarith [cost_le hsmall]

end FranklBlocks
#print axioms FranklBlocks.disjoint_rows
