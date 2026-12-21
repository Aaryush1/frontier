import EntropyCost

/-!
# Counting occupied blocks by upgrading individual coordinates

Take pairwise disjoint nonempty blocks and choose a representative in each.
If a family is closed under replacing any block's contents by the entire
block, the mean number of missed representatives is at most half the
binary logarithm of the family size. A second argument treats the family
obtained by deleting all unions of blocks.
-/
noncomputable section
open Finset
namespace FranklBlocks
variable {α : Type*} [DecidableEq α]
variable {T Q : Finset (Finset α)} {A x : Finset α}

def Separate (T : Finset (Finset α)) : Prop :=
  ∀ A ∈ T, ∀ B ∈ T, B ≠ A → ∀ i ∈ A, i ∉ B

def Reps (T : Finset (Finset α)) (r : Finset α → α) : Prop := ∀ A ∈ T, r A ∈ A

def Up (T Q : Finset (Finset α)) : Prop :=
  ∀ A ∈ T, ∀ x ∈ Q, x ∪ A ∈ Q

def Boundary (T Q : Finset (Finset α)) : Prop :=
  ∀ A ∈ T, ∀ x ∈ Q, x ∪ A ∉ Q →
    x ∩ A ≠ ∅ ∧ x ∩ A ≠ A ∧
    ∀ B ∈ T, B ≠ A → x ∩ B = ∅ ∨ x ∩ B = B

def misses (T Q : Finset (Finset α)) (r : Finset α → α) : ℝ :=
  ∑ A ∈ T, ((Q.filter (fun y => r A ∉ y)).card : ℝ)

def part (Q : Finset (Finset α)) (A x : Finset α) :=
  Q.filter fun y => y ∩ A = x ∩ A

private lemma part_sub (Q : Finset (Finset α)) (A x : Finset α) : part Q A x ⊆ Q :=
  filter_subset _ _

private lemma part_mem (hx : x ∈ Q) (A : Finset α) : x ∈ part Q A x :=
  mem_filter.mpr ⟨hx,rfl⟩

private lemma stable {B y : Finset α} (hd : Separate T) (ha : A ∈ T)
    (hb : B ∈ T) (hne : B ≠ A) : (y ∪ B) ∩ A = y ∩ A := by
  ext i
  simp only [mem_inter,mem_union]
  exact ⟨fun h => ⟨h.1.resolve_right (hd A ha B hb hne i h.2),h.2⟩,
    fun h => ⟨Or.inl h.1,h.2⟩⟩

private lemma avoid {B y : Finset α} (hd : Separate T) (ha : A ∈ T)
    (hb : B ∈ T) (hn : x ∩ A ≠ A) (hy : y ∉ part Q A x) (hyq : y ∈ Q) :
    y ∪ B ∉ part Q A x := by
  intro hh
  have hh := (mem_filter.mp hh).2
  by_cases h : B = A
  · subst B
    apply hn
    rw [← hh]
    exact union_inter_cancel_right
  rw [stable hd ha hb h] at hh
  exact hy (mem_filter.mpr ⟨hyq,hh⟩)

theorem misses_partition {G : Finset (Finset α)} (h : G ⊆ Q)
    (T : Finset (Finset α)) (r : Finset α → α) :
    misses T Q r = misses T G r + misses T (Q \ G) r := by
  unfold misses
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro B _
  have hs : (Q \ G).filter (fun y => r B ∉ y) =
      Q.filter (fun y => r B ∉ y) \ G.filter (fun y => r B ∉ y) := by
    ext y
    simp only [mem_filter,mem_sdiff]
    tauto
  rw [hs, add_comm, ← Nat.cast_add, card_sdiff_add_card_eq_card (filter_subset_filter _ h)]

private lemma erase_charge {G : Finset (Finset α)} (ha : A ∈ T)
    (r : Finset α → α) :
    misses T G r ≤ misses (T.erase A) G r + G.card := by
  unfold misses
  rw [← sum_erase_add _ _ ha]
  exact add_le_add_right (Nat.cast_le.mpr (card_filter_le _ _)) _

private lemma erase_exact {G : Finset (Finset α)} (ha : A ∈ T)
    {r : Finset α → α} (hh : ∀ y ∈ G, r A ∈ y) :
    misses T G r = misses (T.erase A) G r := by
  have he : G.filter (fun y => r A ∉ y) = ∅ :=
    eq_empty_of_forall_notMem fun y hy =>
      (mem_filter.mp hy).2 (hh y (mem_filter.mp hy).1)
  unfold misses
  rw [← sum_erase_add _ _ ha,he]
  simp

private lemma subReps {r : Finset α → α} (hr : Reps T r) (A : Finset α) :
    Reps (T.erase A) r := fun _ hb => hr _ (mem_erase.mp hb).2

private lemma subSeparate (hd : Separate T) (A : Finset α) :
    Separate (T.erase A) := fun _ h₁ _ h₂ => hd _ (mem_erase.mp h₁).2 _ (mem_erase.mp h₂).2

private lemma part_small (hu : Up T Q) (ha : A ∈ T) (hn : x ∩ A ≠ A) :
    (part Q A x).card ≤ (Q \ part Q A x).card := by
  apply card_le_card_of_injOn (fun y => y ∪ A)
  · intro y hy
    refine mem_sdiff.mpr ⟨hu _ ha y (part_sub _ _ _ hy),?_⟩
    intro he
    have hh := (mem_filter.mp he).2
    exact hn (hh.symm.trans (union_inter_cancel_right))
  intro y hy z hz he
  change y ∪ A = z ∪ A at he
  have h : y ∩ A = z ∩ A := (mem_filter.mp hy).2.trans (mem_filter.mp hz).2.symm
  ext i
  by_cases hi : i ∈ A
  · simpa [hi] using (show i ∈ y ∩ A ↔ i ∈ z ∩ A by rw [h])
  simpa [hi] using (show i ∈ y ∪ A ↔ i ∈ z ∪ A by rw [he])

/-- The logarithmic estimate for a family stable under all block upgrades. -/
theorem upper_misses (hd : Separate T) (hu : Up T Q)
    {r : Finset α → α} (hr : Reps T r) :
    misses T Q r ≤ cost Q.card := by
  induction Q using Finset.strongInductionOn generalizing T with
  | _ Q ih =>
    by_cases hall : ∀ A ∈ T, ∀ y ∈ Q, r A ∈ y
    · have he : misses T Q r = 0 := by
        apply sum_eq_zero
        intro A ha
        have hem : Q.filter (fun y => r A ∉ y) = ∅ :=
          eq_empty_of_forall_notMem fun y hy =>
            (mem_filter.mp hy).2 (hall _ ha y (mem_filter.mp hy).1)
        simp [hem]
      rw [he]
      exact cost_nn _
    push Not at hall
    obtain ⟨A,ha,x,hx,hmiss⟩ := hall
    have hn : x ∩ A ≠ A := fun he =>
      hmiss (mem_inter.mp (show r A ∈ x ∩ A by rw [he]; exact hr _ ha)).1
    let G := part Q A x
    let R := Q \ G
    have hg : G ⊆ Q := part_sub _ _ _
    have hG : G ⊂ Q := (ssubset_iff_of_subset hg).mpr
      ⟨x ∪ A,hu _ ha _ hx,by
        intro he
        exact hn ((mem_filter.mp he).2.symm.trans (union_inter_cancel_right))⟩
    have hR : R ⊂ Q := (ssubset_iff_of_subset sdiff_subset).mpr
      ⟨x,hx,fun he => (mem_sdiff.mp he).2 (part_mem hx A)⟩
    have hg' : Up (T.erase A) G := by
      intro B hb y hy
      obtain ⟨hne,hb⟩ := mem_erase.mp hb
      exact mem_filter.mpr ⟨hu _ hb y (hg hy),(stable hd ha hb hne).trans
        (mem_filter.mp hy).2⟩
    have hr' : Up T R := by
      intro B hb y hy
      obtain ⟨hy,hy'⟩ := mem_sdiff.mp hy
      exact mem_sdiff.mpr ⟨hu _ hb y hy,avoid hd ha hb hn hy' hy⟩
    have hi := ih G hG (subSeparate hd A) hg' (subReps hr A)
    have hj := ih R hR hd hr' hr
    have hm := merge (part_small hu ha hn)
    change cost G.card + cost R.card + G.card ≤ cost (G.card + R.card) at hm
    rw [add_comm G.card,card_sdiff_add_card_eq_card hg] at hm
    rw [misses_partition hg]
    linarith [erase_charge (G:=G) ha r]

/-- A row may leave the family on upgrade only through its sole partial block.
One can then choose representatives so the same bound holds. -/
theorem boundary_misses (hd : Separate T) (hb : Boundary T Q)
    (hrep : ∃ r, Reps T r) :
    (∀ r, Reps T r → misses T Q r ≤ cost Q.card + Q.card) ∧
    ∃ r, Reps T r ∧ misses T Q r ≤ cost Q.card := by
  induction Q using Finset.strongInductionOn with
  | _ Q ih =>
    by_cases hu : Up T Q
    · obtain ⟨r,hr⟩ := hrep
      exact ⟨fun _ h => (upper_misses hd hu h).trans (le_add_of_nonneg_right (Nat.cast_nonneg _)),
        r,hr,upper_misses hd hu hr⟩
    unfold Up at hu
    push Not at hu
    obtain ⟨A,ha,x,hx,hbad⟩ := hu
    obtain ⟨hne,hn,_⟩ := hb A ha x hx hbad
    let G := part Q A x
    let R := Q \ G
    have hg : G ⊆ Q := part_sub _ _ _
    have hR : R ⊂ Q := (ssubset_iff_of_subset sdiff_subset).mpr
      ⟨x,hx,fun he => (mem_sdiff.mp he).2 (part_mem hx A)⟩
    have hg' : Up (T.erase A) G := by
      intro B hB y hy
      obtain ⟨hBA,hB⟩ := mem_erase.mp hB
      have hy' := (mem_filter.mp hy).2
      refine mem_filter.mpr ⟨?_,(stable hd ha hB hBA).trans hy'⟩
      by_contra h
      have hr := (hb B hB y (hg hy) h).2.2 A ha hBA.symm
      rw [hy'] at hr
      exact hr.elim hne hn
    have hr' : Boundary T R := by
      intro B hB y hy h
      obtain ⟨hy,hy'⟩ := mem_sdiff.mp hy
      exact hb B hB y hy (fun h' => h (mem_sdiff.mpr ⟨h',avoid hd ha hB hn hy' hy⟩))
    obtain ⟨hweak,r,hr,hr_opt⟩ := ih R hR hr'
    have hq : R.card + G.card = Q.card := card_sdiff_add_card_eq_card hg
    have hc : (R.card : ℝ) + G.card = Q.card := by exact_mod_cast hq
    have hpart (s) (hs : Reps T s) : misses T G s ≤ cost G.card + G.card :=
      (erase_charge ha s).trans (add_le_add_left
        (upper_misses (subSeparate hd A) hg' (subReps hs A)) _)
    have hcost : cost R.card + cost G.card + (min R.card G.card : ℕ) ≤ cost Q.card := by
      rcases le_total R.card G.card with h | h
      · rw [min_eq_left h,← hq]
        exact merge h
      · rw [min_eq_right h,add_comm (cost R.card),← hq,add_comm R.card]
        exact merge h
    constructor
    · intro s hs
      rw [misses_partition hg]
      linarith [hpart s hs, hweak s hs, Nat.cast_nonneg (α:=ℝ) (min R.card G.card)]
    rcases le_total G.card R.card with h | h
    · refine ⟨r,hr,?_⟩
      rw [min_eq_right h] at hcost
      rw [misses_partition hg]
      linarith [hpart r hr]
    obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr hne
    let s := Function.update r A i
    have hs : Reps T s := by
      intro B hB
      by_cases he : B = A
      · subst B
        simpa [s] using (mem_inter.mp hi).2
      simpa [s,he] using hr _ hB
    have hh : ∀ y ∈ G, s A ∈ y := by
      intro y hy
      have he : y ∩ A = x ∩ A := (mem_filter.mp hy).2
      simpa [s] using (mem_inter.mp (show i ∈ y ∩ A by rw [he]; exact hi)).1
    refine ⟨s,hs,?_⟩
    rw [min_eq_left h] at hcost
    rw [misses_partition hg,erase_exact ha hh]
    linarith [upper_misses (subSeparate hd A) hg' (subReps hs A), hweak s hs]

end FranklBlocks
#print axioms FranklBlocks.boundary_misses
