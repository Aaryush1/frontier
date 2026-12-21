import Base
/-! Structural reduction on deleting canonical rows. -/
namespace FranklTrace
open Finset UnionClosed
variable {n : Type*} [DecidableEq n] {A : Finset (Finset n)} {U : Finset n}

/-- The canonical maximal row missing each point, plus the top row. -/
def canonical (A : Finset (Finset n)) :=
  insert (support A) ((support A).image (floorRow A))

def remainder (A : Finset (Finset n)) := A \ canonical A

lemma canonical_subset (uc : IsUnionClosed A) (he : ∅ ∈ A) : canonical A ⊆ A := by
  intro s hs
  rcases mem_insert.mp hs with rfl|hs
  · exact support_mem uc he Subset.rfl
  obtain ⟨x,_,rfl⟩ := mem_image.mp hs
  exact support_mem uc he (filter_subset _ _)

lemma top_fresh : support A ∉ (support A).image (floorRow A) := by
  intro hmem
  obtain ⟨x,hx,hx'⟩ := mem_image.mp hmem
  apply missed (A:=A) x
  rwa [hx']

lemma canonical_card (sp : Separates A) : (canonical A).card = (support A).card + 1 := by
  rw [canonical,card_insert_of_notMem top_fresh,card_image_of_injOn sp.inj]

lemma remainder_card (uc : IsUnionClosed A) (he : ∅ ∈ A) (sp : Separates A) :
    (remainder A).card + ((support A).card+1) = A.card := by
  rw [← canonical_card sp]
  exact card_sdiff_add_card_eq_card (canonical_subset uc he)

lemma remainder_degree (uc : IsUnionClosed A) (he : ∅ ∈ A) (x : n) :
    degree (remainder A) x + degree (canonical A) x = degree A x := by
  have e : (remainder A).filter (x ∈ ·) = A.filter (x ∈ ·) \ (canonical A).filter (x ∈ ·) := by
    ext s
    simp only [mem_filter,remainder,mem_sdiff]
    tauto
  unfold degree
  rw [e]
  exact card_sdiff_add_card_eq_card (filter_subset_filter _ (canonical_subset uc he))

/-- Every column is contained in an inclusion-maximal column. -/
lemma Separates.maxCol (sp : Separates A) {i : n} (hi : i ∈ support A) :
    ∃ y ∈ support A, A.filter (i ∈ ·) ⊆ A.filter (y ∈ ·) ∧
      ∀ x ∈ support A, x ≠ y → y ∈ floorRow A x := by
  let D := (support A).filter fun x ↦ A.filter (i ∈ ·) ⊆ A.filter (x ∈ ·)
  have di : i ∈ D := mem_filter.mpr ⟨hi,Subset.rfl⟩
  obtain ⟨y,hy,hm⟩ := exists_max_image D (degree A) ⟨i,di⟩
  obtain ⟨hy,le⟩ := mem_filter.mp hy
  refine ⟨y,hy,le,?_⟩
  intro x hx hn
  by_contra hh
  have sub : A.filter (y ∈ ·) ⊆ A.filter (x ∈ ·) := by
    intro s hs
    obtain ⟨ha,hs⟩ := mem_filter.mp hs
    refine mem_filter.mpr ⟨ha,?_⟩
    by_contra nx
    exact hh (floor_le ha nx hs)
  have lt : degree A y < degree A x := by
    exact card_lt_card ⟨sub,fun h ↦ sp _ hy _ hx hn.symm (Subset.antisymm sub h)⟩
  exact lt.not_ge (hm _ (mem_filter.mpr ⟨hx,le.trans sub⟩))

/-- Every residual frequency loses the whole support size relative to a
suitable larger original column. -/
theorem Separates.peel (sp : Separates A) (uc : IsUnionClosed A) (he : ∅ ∈ A)
    {i : n} (hi : i ∈ support A) :
    ∃ y ∈ support A, degree (remainder A) i + (support A).card ≤ degree A y := by
  obtain ⟨y,hy,le,hdom⟩ := sp.maxCol hi
  have ss : (canonical A).erase (floorRow A y) ⊆ (canonical A).filter (y ∈ ·) := by
    intro s hs
    obtain ⟨hne,hs⟩ := mem_erase.mp hs
    refine mem_filter.mpr ⟨hs,?_⟩
    rcases mem_insert.mp hs with rfl|hs
    · exact hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hs
    exact hdom _ hx (fun e ↦ hne (congrArg (floorRow A) e))
  have hf : floorRow A y ∈ canonical A :=
    mem_insert_of_mem (mem_image_of_mem _ hy)
  have lb : (support A).card ≤ degree (canonical A) y := by
    have h := card_le_card ss
    rwa [card_erase_of_mem hf,canonical_card sp,Nat.add_sub_cancel] at h
  have ub : degree (remainder A) i ≤ degree (remainder A) y := by
    apply card_le_card
    intro s hs
    obtain ⟨ha,hi⟩ := mem_filter.mp hs
    exact mem_filter.mpr ⟨ha,(mem_filter.mp (le (mem_filter.mpr ⟨(mem_sdiff.mp ha).1,hi⟩))).2⟩
  exact ⟨y,hy,(Nat.add_le_add ub lb).trans_eq (remainder_degree uc he y)⟩

def Rare (A : Finset (Finset n)) : Prop := ∀ i : n, 2 * degree A i < A.card

theorem peel_bound (sp : Separates A) (uc : IsUnionClosed A) (he : ∅ ∈ A)
    (hr : Rare A) (hne : (support A).Nonempty) :
    ∀ i : n, 2 * (degree (remainder A) i + (support A).card) < A.card := by
  intro i
  by_cases hi : i ∈ support A
  · obtain ⟨y,_,le⟩ := sp.peel uc he hi
    exact lt_of_le_of_lt (Nat.mul_le_mul_left _ le) (hr y)
  obtain ⟨j,hj⟩ := hne
  obtain ⟨y,_,le⟩ := sp.peel uc he hj
  have hz : degree (remainder A) i = 0 := by
    apply card_eq_zero.mpr
    refine eq_empty_of_forall_notMem ?_
    intro s hs
    obtain ⟨ha,his⟩ := mem_filter.mp hs
    exact hi (mem_biUnion.mpr ⟨s,(mem_sdiff.mp ha).1,his⟩)
  have h := hr y
  omega

lemma remainder_nonempty (sp : Separates A) (uc : IsUnionClosed A) (he : ∅ ∈ A)
    (hr : Rare A) (hne : (support A).Nonempty) :
    (remainder A).Nonempty := by
  have hn := card_pos.mpr hne
  obtain ⟨x,hx⟩ := hne
  have hf := peel_bound sp uc he hr ⟨x,hx⟩ x
  have hc := remainder_card uc he sp
  apply card_pos.mp
  omega

/-- A union growth estimate, in a form that can be supplied independently. -/
def UnionGrowth (n : Type*) [DecidableEq n] (c : ℝ) : Prop :=
  ∀ (A B : Finset (Finset n)), (∀ s ∈ B, ∀ t ∈ B, s ∪ t ∈ A) → B.Nonempty →
    ∀ p : ℝ, (∀ i : n, ((B.filter fun s ↦ i ∈ s).card : ℝ) ≤ p * B.card) →
       (1 - p) * c * Real.log B.card ≤ Real.log A.card

/-- Apply union growth to the rows left over after deleting the canonical
rows. The logarithmic loss is bounded by log 3, independently of A. -/
theorem peeled_growth {c : ℝ} (growth : UnionGrowth n c) (sp : Separates A)
    (uc : IsUnionClosed A) (he : ∅ ∈ A) (hr : Rare A) (hne : (support A).Nonempty) :
    ((A.card : ℝ) - 1) * c * Real.log (remainder A).card ≤
      2 * (remainder A).card * Real.log A.card := by
  let B := remainder A
  have hb : B.Nonempty := remainder_nonempty sp uc he hr hne
  have bpos : (0:ℝ) < B.card := by exact_mod_cast card_pos.mpr hb
  have hB : B ⊆ A := sdiff_subset
  have hc : (B.card : ℝ) + ((support A).card + 1) = A.card := by
    exact_mod_cast remainder_card uc he sp
  let p : ℝ := 1 - ((A.card : ℝ)-1)/(2*B.card)
  have hd : ∀ i, (degree B i : ℝ) ≤ p * B.card := by
    intro i
    have hf : (2:ℝ) * (degree B i + (support A).card) + 1 ≤ A.card := by
      exact_mod_cast Nat.succ_le_of_lt (peel_bound sp uc he hr hne i)
    dsimp [p]
    field_simp
    nlinarith only [hc,hf,bpos]
  have gr := growth A B (fun _ hs _ ht ↦ uc _ (hB hs) _ (hB ht)) hb p hd
  change ((A.card : ℝ) - 1) * c * Real.log B.card ≤ 2 * B.card * Real.log A.card
  have mult := mul_le_mul_of_nonneg_left gr (show (0:ℝ) ≤ 2 * B.card by positivity)
  rw [show (2:ℝ) * B.card * ((1-p) * c * Real.log B.card) =
      ((A.card:ℝ)-1) * c * Real.log B.card by dsimp [p]; field_simp; ring] at mult
  exact mult

theorem support_fraction {c : ℝ} (hc : 0 ≤ c) (growth : UnionGrowth n c) (sp : Separates A)
    (uc : IsUnionClosed A) (he : ∅ ∈ A) (hr : Rare A) (hne : (support A).Nonempty) :
    ((support A).card : ℝ) / (A.card - 1 : ℝ) ≤
      1 - c/2 + c/2 * Real.log 3 / Real.log A.card := by
  have hB := remainder_nonempty sp uc he hr hne
  have hb := card_pos.mpr hB
  have hcard := remainder_card uc he sp
  obtain ⟨i,hi⟩ := hne
  have hs := peel_bound sp uc he hr ⟨i,hi⟩ i
  have hm : (1:ℝ) < A.card := by exact_mod_cast (show 1 < A.card by omega)
  have hb' : (0:ℝ) < (remainder A).card := by exact_mod_cast hb
  have lmp := Real.log_pos hm
  have hn : (0:ℝ) < A.card - 1 := by linarith
  have htr : (A.card : ℝ) ≤ 3 * (remainder A).card := by
    exact_mod_cast (show A.card ≤ 3 * (remainder A).card by omega)
  have hlog := Real.log_le_log (zero_lt_one.trans hm) htr
  rw [Real.log_mul (by norm_num : (3:ℝ) ≠ 0) hb'.ne'] at hlog
  have hl := mul_le_mul_of_nonneg_left hlog (mul_nonneg hn.le hc)
  have h := peeled_growth growth sp uc he hr ⟨i,hi⟩
  have heq : (((remainder A).card : ℝ) + ((support A).card + 1)) = A.card := by
    exact_mod_cast hcard
  field_simp
  nlinarith only [h,hl,congrArg (fun x : ℝ ↦ x * Real.log A.card) heq]

def columns (A : Finset (Finset n)) :=
  (support A).image fun i ↦ A.filter (i ∈ ·)

/-- Project onto one representative of each nonzero column. The projection
preserves all rows, and each projected degree is bounded by its old degree. -/
theorem separating_quotient (uc : IsUnionClosed A) (he : ∅ ∈ A)
    (hr : Rare A) (hne : (support A).Nonempty) :
    ∃ B : Finset (Finset n), IsUnionClosed B ∧ ∅ ∈ B ∧ Rare B ∧ Separates B ∧
       B.card = A.card ∧ (support B).Nonempty ∧ (support B).card = (columns A).card := by
  obtain ⟨i,hi⟩ := hne
  let _ : Nonempty n := ⟨i⟩
  let col := fun j : n ↦ A.filter (j ∈ ·)
  let pick := fun c : Finset (Finset n) ↦ Classical.epsilon fun x ↦ x ∈ support A ∧ col x = c
  have hpick : ∀ c ∈ columns A, pick c ∈ support A ∧ col (pick c) = c := by
    intro c hc
    exact Classical.epsilon_spec (mem_image.mp hc)
  let T := (columns A).image pick
  let proj := fun s : Finset n ↦ s ∩ T
  let B := A.image proj
  have pickin : ∀ x ∈ support A, pick (col x) ∈ T := by
    intro x hx
    exact mem_image_of_mem pick (mem_image_of_mem _ hx)
  have lift : ∀ s ∈ A, ∀ t ∈ A, proj s = proj t → s ⊆ t := by
    intro s hs t ht e x hx
    have xs : x ∈ support A := mem_biUnion.mpr ⟨s,hs,hx⟩
    have ce := (hpick (col x) (mem_image_of_mem _ xs)).2
    have sm : s ∈ col (pick (col x)) := ce.symm ▸ (show s ∈ col x from mem_filter.mpr ⟨hs,hx⟩)
    have st : pick (col x) ∈ proj t := by
      rw [← e]
      exact mem_inter.mpr ⟨(mem_filter.mp sm).2,pickin x xs⟩
    have tm : t ∈ col (pick (col x)) := mem_filter.mpr ⟨ht,(mem_inter.mp st).1⟩
    rw [ce] at tm
    exact (mem_filter.mp tm).2
  have inj : Set.InjOn proj ↑A := fun _ hs _ ht e ↦
    Subset.antisymm (lift _ hs _ ht e) (lift _ ht _ hs e.symm)
  have cb : B.card = A.card := card_image_of_injOn inj
  have st : support B = T := by
    ext j
    constructor
    · intro hj
      obtain ⟨s,hs,h⟩ := mem_biUnion.mp hj
      obtain ⟨s,_,rfl⟩ := mem_image.mp hs
      exact (mem_inter.mp h).2
    · intro hj
      obtain ⟨c,hc,rfl⟩ := mem_image.mp hj
      obtain ⟨s,hs,h⟩ := mem_biUnion.mp (hpick c hc).1
      exact mem_biUnion.mpr ⟨proj s,mem_image_of_mem _ hs,mem_inter.mpr ⟨h,hj⟩⟩
  refine ⟨B,?_,?_,?_,?_,cb,?_,?_⟩
  · intro s hs t ht
    obtain ⟨s,hsA,rfl⟩ := mem_image.mp hs
    obtain ⟨t,htA,rfl⟩ := mem_image.mp ht
    exact mem_image.mpr ⟨s∪t,uc _ hsA _ htA,union_inter_distrib_right _ _ _⟩
  · exact mem_image.mpr ⟨∅,he,empty_inter _⟩
  · intro j
    have dd : degree B j ≤ degree A j := by
      refine le_trans (card_le_card (t := (col j).image proj) ?_) card_image_le
      intro s hs
      obtain ⟨ha,hj⟩ := mem_filter.mp hs
      obtain ⟨s,hsA,rfl⟩ := mem_image.mp ha
      exact mem_image_of_mem _ (mem_filter.mpr ⟨hsA,(mem_inter.mp hj).1⟩)
    rw [cb]
    exact lt_of_le_of_lt (Nat.mul_le_mul_left _ dd) (hr j)
  · intro x hx y hy hn eq
    rw [st] at hx hy
    have le : ∀ a ∈ T, ∀ b, B.filter (a ∈ ·) = B.filter (b ∈ ·) → col a ⊆ col b := by
      intro a ha b e s hs
      obtain ⟨hs,hsa⟩ := mem_filter.mp hs
      have h : proj s ∈ B.filter (b ∈ ·) := by
        rw [← e]
        exact mem_filter.mpr ⟨mem_image_of_mem _ hs,mem_inter.mpr ⟨hsa,ha⟩⟩
      exact mem_filter.mpr ⟨hs,(mem_inter.mp (mem_filter.mp h).2).1⟩
    have cxy := Subset.antisymm (le _ hx _ eq) (le _ hy _ eq.symm)
    obtain ⟨c,hc,rfl⟩ := mem_image.mp hx
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hy
    rw [(hpick c hc).2,(hpick d hd).2] at cxy
    exact hn (congrArg pick cxy)
  · rw [st]
    exact ⟨_,pickin _ hi⟩
  · rw [st]
    exact card_image_of_injOn fun c hc d hd e ↦
      (hpick _ hc).2.symm.trans ((congrArg col e).trans (hpick _ hd).2)

/-- Any strict counterexample provides a separating one with the empty row.
The number of rows of the result is exactly that of the original after
adjoining the empty row. -/
theorem reduce [Nonempty n] (uc : IsUnionClosed A) (hA : A ≠ {∅})
    (bad : ¬ ∃ i : n, (1 / 2 : ℚ) * #A ≤ #{x ∈ A | i ∈ x}) :
    ∃ B : Finset (Finset n), IsUnionClosed B ∧ ∅ ∈ B ∧ Rare B ∧ Separates B ∧
       B.card = (insert ∅ A).card ∧ (support B).Nonempty ∧
       (support B).card = (columns (insert ∅ A)).card := by
  push Not at bad
  have rare : Rare A := by
    intro i
    have h : 2 * ((A.filter (i ∈ ·)).card : ℚ) < A.card := by linarith [bad i]
    exact_mod_cast h
  refine separating_quotient ?_ (mem_insert_self _ _) ?_ ?_
  · intro s hs t ht
    rcases mem_insert.mp hs with rfl|hs
    · simpa using ht
    rcases mem_insert.mp ht with rfl|ht
    · simp [hs]
    exact mem_insert_of_mem (uc _ hs _ ht)
  · intro i
    have eq : degree (insert ∅ A) i = degree A i := by
      unfold degree
      rw [filter_insert]
      simp
    rw [eq]
    exact lt_of_lt_of_le (rare i) (card_le_card (subset_insert _ _))
  · by_contra emp
    have sub : A ⊆ {∅} := by
      intro s hs
      apply mem_singleton.mpr
      refine eq_empty_of_forall_notMem ?_
      exact fun i hi ↦ emp ⟨i,mem_biUnion.mpr ⟨s,mem_insert_of_mem hs,hi⟩⟩
    have none : A = ∅ := by
      refine eq_empty_of_forall_notMem ?_
      intro s hs
      have : s = ∅ := mem_singleton.mp (sub hs)
      subst s
      exact hA (Subset.antisymm sub (singleton_subset_iff.mpr hs))
    obtain ⟨i⟩ := ‹Nonempty n›
    have h := rare i
    simp [none] at h

end FranklTrace
