import FormalConjectures.Wikipedia.UnionClosed

/-!
# Smaller obstructions to the half bound

Local Lean research on Frankl's union-closed sets conjecture.
Author: OpenAI GPT-6, December 2026. See README.md for the scope.
The final theorem reduce_failure starts at the negation of the original
statement and derives necessary conditions. It does not assume Frankl.
-/

/-
# Deleting two nearly equal columns' distinguishing rows

Suppose every degree is at most half and i and j differ on just one
row in each direction. Delete the two exceptional rows, then delete
one smallest remaining row through i. This leaves a strict failure of
the half bound. Neither separation nor an empty-row hypothesis is needed.
-/

namespace FranklDescent
open Finset UnionClosed

variable {α : Type*} [DecidableEq α] {F G : Finset (Finset α)}
    {i j z : α} {R S : Finset α}

def rows (F : Finset (Finset α)) (i : α) := F.filter (i ∈ ·)
def Ceiling (F : Finset (Finset α)) : Prop := ∀ i, 2 * #(rows F i) ≤ #F
def Strict (F : Finset (Finset α)) : Prop :=
  F ≠ {∅} ∧ IsUnionClosed F ∧ ∀ i, 2 * #(rows F i) < #F

structure Sole (F : Finset (Finset α)) (i j : α) (R : Finset α) : Prop where
  mem : R ∈ F
  yes : i ∈ R
  no : j ∉ R
  unique : ∀ X ∈ F, i ∈ X → j ∉ X → X = R

lemma sole_of_one (h : #(rows F i \ rows F j) = 1) : ∃ R, Sole F i j R := by
  obtain ⟨R,hr⟩ := card_eq_one.mp h
  have hm : R ∈ rows F i \ rows F j := by simp [hr]
  obtain ⟨hi,hj⟩ := mem_sdiff.mp hm
  obtain ⟨hF,hi⟩ := mem_filter.mp hi
  refine ⟨R,hF,hi,fun hj' => hj (mem_filter.mpr ⟨hF,hj'⟩),?_⟩
  intro X hx hix hjx
  have he : X ∈ rows F i \ rows F j :=
    mem_sdiff.mpr ⟨mem_filter.mpr ⟨hx,hix⟩,fun h => hjx (mem_filter.mp h).2⟩
  exact mem_singleton.mp (hr ▸ he)

lemma Sole.erase_closed (h : Sole F i j R) (uc : IsUnionClosed G) (sub : G ⊆ F) :
    IsUnionClosed (G.erase R) := by
  intro X hx Y hy
  obtain ⟨hx',hx⟩ := mem_erase.mp hx
  obtain ⟨hy',hy⟩ := mem_erase.mp hy
  refine mem_erase.mpr ⟨?_,uc _ hx _ hy⟩
  intro he
  have hi := h.yes
  have hj := h.no
  rw [← he] at hi hj
  rcases mem_union.mp hi with ha|hb
  · exact hx' (h.unique _ (sub hx) ha (fun hz => hj (mem_union_left _ hz)))
  · exact hy' (h.unique _ (sub hy) hb (fun hz => hj (mem_union_right _ hz)))

lemma Sole.domination (h : Sole F i j R) (uc : IsUnionClosed F)
    (sub : G ⊆ F) (hz : z ∉ R) : rows G z ⊆ rows G j := by
  intro X hx
  obtain ⟨hx,hz'⟩ := mem_filter.mp hx
  refine mem_filter.mpr ⟨hx,?_⟩
  by_contra hj
  have he := h.unique (R ∪ X) (uc _ h.mem _ (sub hx))
    (mem_union_left _ h.yes) (fun h' => (mem_union.mp h').elim h.no hj)
  exact hz (he ▸ mem_union_right R hz')

lemma erase_min (uc : IsUnionClosed F) (hm : (rows F i).Nonempty) :
    ∃ M ∈ rows F i, IsUnionClosed (F.erase M) := by
  obtain ⟨M,hM,hmin⟩ := exists_min_image (rows F i) Finset.card hm
  refine ⟨M,hM,?_⟩
  intro X hx Y hy
  obtain ⟨hx',hx⟩ := mem_erase.mp hx
  obtain ⟨hy',hy⟩ := mem_erase.mp hy
  refine mem_erase.mpr ⟨?_,uc _ hx _ hy⟩
  intro he
  have hi := (mem_filter.mp hM).2
  rw [← he] at hi
  rcases mem_union.mp hi with ha|hb
  · exact hx' (eq_of_subset_of_card_le (he ▸ subset_union_left) (hmin X (mem_filter.mpr ⟨hx,ha⟩)))
  · exact hy' (eq_of_subset_of_card_le (he ▸ subset_union_right) (hmin Y (mem_filter.mpr ⟨hy,hb⟩)))

lemma drop_two (cap : Ceiling F) (sub : G ⊆ F) (hc : #G + 3 = #F)
    (hr : R ∈ F) (hs : S ∈ F) (hne : R ≠ S) (hr' : R ∉ G) (hs' : S ∉ G)
    (hir : i ∈ R) (his : i ∈ S) : 2 * #(rows G i) < #G := by
  have hi : insert R (insert S (rows G i)) ⊆ rows F i := by
    intro X hx
    rcases mem_insert.mp hx with rfl|hx
    · exact mem_filter.mpr ⟨hr,hir⟩
    rcases mem_insert.mp hx with rfl|hx
    · exact mem_filter.mpr ⟨hs,his⟩
    obtain ⟨hx,hi⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨sub hx,hi⟩
  have hh := card_le_card hi
  rw [card_insert_of_notMem (by simp [rows,hne,hr']),
      card_insert_of_notMem (by simp [rows,hs'])] at hh
  have := cap i
  omega

theorem close_descent (uc : IsUnionClosed F) (cap : Ceiling F) (hm : 5 ≤ #F)
    (hij : #(rows F i \ rows F j) = 1) (hji : #(rows F j \ rows F i) = 1) :
    ∃ B ⊆ F, #B + 3 = #F ∧ Strict B := by
  obtain ⟨R,hr⟩ := sole_of_one hij
  obtain ⟨S,hs⟩ := sole_of_one hji
  let G := (F.erase R).erase S
  have rs : S ≠ R := by intro he; exact hr.no (he ▸ hs.yes)
  have hG : IsUnionClosed G :=
    hs.erase_closed (hr.erase_closed uc Subset.rfl) (erase_subset _ _)
  have hsub : G ⊆ F := (erase_subset _ _).trans (erase_subset _ _)
  have hne : (rows G i).Nonempty := by
    have hi : i ∈ R ∪ S := mem_union_left _ hr.yes
    have hj : j ∈ R ∪ S := mem_union_right _ hs.yes
    have nr : R ∪ S ≠ R := by intro he; exact hr.no (he ▸ hj)
    have ns : R ∪ S ≠ S := by intro he; exact hs.no (he ▸ hi)
    exact ⟨R ∪ S,mem_filter.mpr
      ⟨mem_erase.mpr ⟨ns,mem_erase.mpr ⟨nr,uc _ hr.mem _ hs.mem⟩⟩,hi⟩⟩
  obtain ⟨M,hM,hB⟩ := erase_min hG hne
  obtain ⟨hM,hiM⟩ := mem_filter.mp hM
  have ms : M ≠ S := (mem_erase.mp hM).1
  have mr : M ≠ R := (mem_erase.mp (mem_erase.mp hM).2).1
  have hjM : j ∈ M := by
    by_contra h
    exact mr (hr.unique _ (hsub hM) hiM h)
  let B := G.erase M
  have sub : B ⊆ F := (erase_subset _ _).trans hsub
  have hc : #B + 3 = #F := by
    have h1 := card_erase_add_one hr.mem
    have h2 : #G + 1 = #(F.erase R) := card_erase_add_one (mem_erase.mpr ⟨rs,hs.mem⟩)
    have h3 : #B + 1 = #G := card_erase_add_one hM
    omega
  have hr' : R ∉ B := by simp [B,G]
  have hs' : S ∉ B := by simp [B,G]
  have hm' : M ∉ B := notMem_erase _ _
  have hi : 2 * #(rows B i) < #B :=
    drop_two cap sub hc hr.mem (hsub hM) mr.symm hr' hm' hr.yes hiM
  have hj : 2 * #(rows B j) < #B :=
    drop_two cap sub hc hs.mem (hsub hM) ms.symm hs' hm' hs.yes hjM
  refine ⟨B,sub,hc,?_,hB,?_⟩
  · intro he
    rw [he,card_singleton] at hc
    omega
  intro z
  by_cases hz : z ∈ R
  · by_cases hz' : z ∈ S
    · exact drop_two cap sub hc hr.mem hs.mem rs.symm hr' hs' hz hz'
    have := card_le_card (hs.domination uc sub hz')
    omega
  have := card_le_card (hr.domination uc sub hz)
  omega

end FranklDescent
#print axioms FranklDescent.close_descent

/-
# The exact cost of removing a maximal row missing one point

Inserting a single implication j → i into the membership conditions
removes exactly the rows containing j but missing i, and preserves
union closure. Conversely any closed subfamily omitting the largest
row missing i has lost all these rows for some j in that largest row.
-/

namespace FranklDescent
open Finset UnionClosed

variable {α : Type*} [DecidableEq α] {F G : Finset (Finset α)}
    {i j : α} {R : Finset α}

def Regular (F : Finset (Finset α)) : Prop :=
  ∀ i, (rows F i).Nonempty → 2 * #(rows F i) = #F

structure LargestMiss (F : Finset (Finset α)) (i : α) (R : Finset α) : Prop where
  mem : R ∈ F
  no : i ∉ R
  largest : ∀ X ∈ F, i ∉ X → X ⊆ R

lemma Regular.ceiling (h : Regular F) : Ceiling F := by
  intro i
  rcases (rows F i).eq_empty_or_nonempty with he|hne
  · simp [he]
  exact (h i hne).le

lemma exists_largest (uc : IsUnionClosed F) (hi : ∃ X ∈ F, i ∉ X) :
    ∃ R, LargestMiss F i R := by
  have he : (F.filter (i ∉ ·)).Nonempty :=
    let ⟨X,hx,hn⟩ := hi
    ⟨X,mem_filter.mpr ⟨hx,hn⟩⟩
  obtain ⟨R,hr,hmax⟩ := exists_max_image _ Finset.card he
  obtain ⟨hr,hno⟩ := mem_filter.mp hr
  refine ⟨R,hr,hno,?_⟩
  intro X hx hix
  have hu : R ∪ X ∈ F.filter (i ∉ ·) :=
    mem_filter.mpr ⟨uc _ hr _ hx,fun h => (mem_union.mp h).elim hno hix⟩
  have heq : R = R ∪ X := eq_of_subset_of_card_le subset_union_left (hmax _ hu)
  exact heq.symm ▸ (show X ⊆ R ∪ X from subset_union_right)

lemma one_way_closed (uc : IsUnionClosed F) (i j : α) :
    IsUnionClosed (F \ (rows F j \ rows F i)) := by
  intro X hx Y hy
  obtain ⟨hx,hx'⟩ := mem_sdiff.mp hx
  obtain ⟨hy,hy'⟩ := mem_sdiff.mp hy
  refine mem_sdiff.mpr ⟨uc _ hx _ hy,?_⟩
  intro hu
  obtain ⟨hj,hi⟩ := mem_sdiff.mp hu
  have hno : i ∉ X ∪ Y := fun h => hi (mem_filter.mpr ⟨uc _ hx _ hy,h⟩)
  rcases mem_union.mp (mem_filter.mp hj).2 with h|h
  · exact hx' (mem_sdiff.mpr ⟨mem_filter.mpr ⟨hx,h⟩,
      fun hm => hno (mem_union_left _ (mem_filter.mp hm).2)⟩)
  · exact hy' (mem_sdiff.mpr ⟨mem_filter.mpr ⟨hy,h⟩,
      fun hm => hno (mem_union_right _ (mem_filter.mp hm).2)⟩)

lemma LargestMiss.forced (hr : LargestMiss F i R) (hne : R.Nonempty)
    (sub : G ⊆ F) (uc : IsUnionClosed G) (gone : R ∉ G) :
    ∃ j ∈ R, rows F j \ rows F i ⊆ F \ G := by
  by_cases h : ∃ X ∈ G, i ∉ X
  · obtain ⟨T,ht⟩ := exists_largest uc h
    have hs := hr.largest _ (sub ht.mem) ht.no
    have hst : T ⊂ R := Finset.ssubset_iff_subset_ne.mpr
      ⟨hs,fun he => gone (he ▸ ht.mem)⟩
    obtain ⟨j,hj,hj'⟩ := (ssubset_iff_of_subset hs).mp hst
    refine ⟨j,hj,?_⟩
    intro X hx
    obtain ⟨hX,hi⟩ := mem_sdiff.mp hx
    obtain ⟨hX,hjX⟩ := mem_filter.mp hX
    exact mem_sdiff.mpr ⟨hX,fun hg =>
      hj' (ht.largest _ hg (fun hh => hi (mem_filter.mpr ⟨hX,hh⟩)) hjX)⟩
  obtain ⟨j,hj⟩ := hne
  refine ⟨j,hj,?_⟩
  intro X hx
  obtain ⟨hX,hi⟩ := mem_sdiff.mp hx
  have hF := (mem_filter.mp hX).1
  exact mem_sdiff.mpr ⟨hF,fun hg => h ⟨X,hg,fun hh => hi (mem_filter.mpr ⟨hF,hh⟩)⟩⟩

theorem coatom_cost (uc : IsUnionClosed F) (hr : LargestMiss F i R) (hne : R.Nonempty)
    (k : ℕ) :
    (∃ G ⊆ F, IsUnionClosed G ∧ R ∉ G ∧ #(F \ G) ≤ k) ↔
      ∃ j ∈ R, #(rows F j \ rows F i) ≤ k := by
  constructor
  · rintro ⟨G,sub,hg,gone,hk⟩
    obtain ⟨j,hj,h⟩ := hr.forced hne sub hg gone
    exact ⟨j,hj,(card_le_card h).trans hk⟩
  rintro ⟨j,hj,hk⟩
  refine ⟨_,sdiff_subset,one_way_closed uc i j,?_,?_⟩
  · exact fun h => (mem_sdiff.mp h).2
      (mem_sdiff.mpr ⟨mem_filter.mpr ⟨hr.mem,hj⟩,fun H => hr.no (mem_filter.mp H).2⟩)
  apply le_trans _ hk
  apply card_le_card
  intro X hx
  obtain ⟨hX,hX'⟩ := mem_sdiff.mp hx
  by_contra hh
  exact hX' (mem_sdiff.mpr ⟨hX,hh⟩)

theorem removable_descent (uc : IsUnionClosed F) (reg : Regular F)
    (hm : 5 ≤ #F) (hi : (rows F i).Nonempty) (hr : LargestMiss F i R) (removable : IsUnionClosed (F.erase R)) :
    ∃ B ⊆ F, #B + 3 = #F ∧ Strict B := by
  have hsize := F.card_filter_add_card_filter_not (i ∈ ·)
  have hc := reg.ceiling i
  unfold rows at hc
  have hne : R.Nonempty := by
    by_contra! he
    have hs : F.filter (i ∉ ·) ⊆ {∅} := by
      intro X hx
      obtain ⟨hx,hix⟩ := mem_filter.mp hx
      have hh := hr.largest _ hx hix
      rw [he] at hh
      exact mem_singleton.mpr (subset_empty.mp hh)
    have hh := card_le_card hs
    rw [card_singleton] at hh
    omega
  obtain ⟨j,hj,hsub⟩ := hr.forced hne (erase_subset _ _) removable (notMem_erase _ _)
  have hji : rows F j \ rows F i = {R} := by
    ext X
    rw [mem_singleton]
    constructor
    · intro hx
      obtain ⟨hmX,hn⟩ := mem_sdiff.mp (hsub hx)
      by_contra h
      exact hn (mem_erase.mpr ⟨h,hmX⟩)
    rintro rfl
    exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨hr.mem,hj⟩,fun H => hr.no (mem_filter.mp H).2⟩
  have he : #(rows F i) = #(rows F j) := by
    have h1 := reg i hi
    have h2 := reg j ⟨R,mem_filter.mpr ⟨hr.mem,hj⟩⟩
    omega
  have h1 : #(rows F j \ rows F i) = 1 := by rw [hji,card_singleton]
  exact close_descent uc reg.ceiling hm ((card_sdiff_comm he).trans h1) h1

end FranklDescent
#print axioms FranklDescent.coatom_cost
#print axioms FranklDescent.removable_descent

/-
# Identifying two points and deleting the disagreement rows

The rows agreeing on i and j are union closed. If both directional
differences are nonempty and one contains at least two rows, every
degree in the reduced family is at most the old half bound minus two.
In particular a four-row deletion preserves the half ceiling, and a
three-row deletion gives a strict failure.
-/

namespace FranklDescent
open Finset UnionClosed

variable {α : Type*} [DecidableEq α] {F : Finset (Finset α)} {i j : α}

def agree (F : Finset (Finset α)) (i j : α) :=
  F.filter fun X => i ∈ X ↔ j ∈ X

def gap (F : Finset (Finset α)) (i j : α) := #(rows F i \ rows F j)

lemma mem_gap {X : Finset α} :
    X ∈ rows F i \ rows F j ↔ X ∈ F ∧ i ∈ X ∧ j ∉ X := by
  simp only [rows,mem_filter,mem_sdiff]
  tauto

lemma agree_closed (uc : IsUnionClosed F) (i j : α) : IsUnionClosed (agree F i j) := by
  intro X hx Y hy
  obtain ⟨hx,h⟩ := mem_filter.mp hx
  obtain ⟨hy,h'⟩ := mem_filter.mp hy
  exact mem_filter.mpr ⟨uc _ hx _ hy,by simp only [mem_union,h,h']⟩

lemma agree_card (F : Finset (Finset α)) (i j : α) :
    #(agree F i j) + gap F i j + gap F j i = #F := by
  have e : agree F i j ∪ ((rows F i \ rows F j) ∪ (rows F j \ rows F i)) = F := by
    ext X
    simp only [agree,mem_union,mem_filter,mem_gap]
    tauto
  have hd : Disjoint (agree F i j) ((rows F i \ rows F j) ∪ (rows F j \ rows F i)) := by
    rw [disjoint_left]
    intro X hx hy
    simp only [agree,mem_union,mem_filter,mem_gap] at hx hy
    tauto
  have hd' : Disjoint (rows F i \ rows F j) (rows F j \ rows F i) := by
    rw [disjoint_left]
    exact fun _ hx hy => (mem_gap.mp hx).2.2 (mem_gap.mp hy).2.1
  have hc := congrArg Finset.card e
  rw [card_union_of_disjoint hd,card_union_of_disjoint hd',← add_assoc] at hc
  exact hc

lemma join_with_gap (uc : IsUnionClosed F) (hg : 0 < gap F i j)
    {z : α} (h : ¬ rows F z ⊆ rows F j) :
    ∃ X ∈ rows F i \ rows F j, z ∈ X := by
  obtain ⟨X,hx⟩ := card_pos.mp hg
  obtain ⟨hx,hix,hjx⟩ := mem_gap.mp hx
  obtain ⟨Y,hy,hy'⟩ := not_subset.mp h
  obtain ⟨hy,hzy⟩ := mem_filter.mp hy
  have hjy : j ∉ Y := fun H => hy' (mem_filter.mpr ⟨hy,H⟩)
  exact ⟨_,mem_gap.mpr ⟨uc _ hx _ hy,mem_union_left _ hix,
    fun H => (mem_union.mp H).elim hjx hjy⟩,mem_union_right _ hzy⟩

theorem agreement_bound (uc : IsUnionClosed F) (cap : Ceiling F)
    (hij : 2 ≤ gap F i j) (hji : 0 < gap F j i) (z : α) :
    2 * (#(rows (agree F i j) z) + 2) ≤ #F := by
  let G := agree F i j
  have sub : G ⊆ F := filter_subset _ _
  have hi : 2 * (#(rows G i) + 2) ≤ #F := by
    have hs : rows G i ⊆ rows F i ∩ rows F j := by
      intro X hx
      obtain ⟨hx,hix⟩ := mem_filter.mp hx
      have hjx := (mem_filter.mp hx).2.mp hix
      exact mem_inter.mpr ⟨mem_filter.mpr ⟨sub hx,hix⟩,mem_filter.mpr ⟨sub hx,hjx⟩⟩
    have h1 := card_le_card hs
    have h2 := card_sdiff_add_card_inter (rows F i) (rows F j)
    have h3 := cap i
    unfold gap at hij
    omega
  have hd (h : rows G z ⊆ rows G i) : 2 * (#(rows G z) + 2) ≤ #F := by
    have := card_le_card h
    omega
  by_cases hzi : rows F z ⊆ rows F i
  · apply hd
    intro X hx
    obtain ⟨hx,hzx⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hx,(mem_filter.mp (hzi (mem_filter.mpr ⟨sub hx,hzx⟩))).2⟩
  by_cases hzj : rows F z ⊆ rows F j
  · apply hd
    intro X hx
    obtain ⟨hx,hzx⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hx,(mem_filter.mp hx).2.mpr
      (mem_filter.mp (hzj (mem_filter.mpr ⟨sub hx,hzx⟩))).2⟩
  obtain ⟨X,hx,hzx⟩ := join_with_gap uc (show 0 < gap F i j by omega) hzj
  obtain ⟨Y,hy,hzy⟩ := join_with_gap uc hji hzi
  obtain ⟨hx,hix,hjx⟩ := mem_gap.mp hx
  obtain ⟨hy,hjy,hiy⟩ := mem_gap.mp hy
  have hxy : X ≠ Y := fun h => hiy (h ▸ hix)
  have hn : X ∉ G := fun h => hjx ((mem_filter.mp h).2.mp hix)
  have hn' : Y ∉ G := fun h => hiy ((mem_filter.mp h).2.mpr hjy)
  have hs : insert X (insert Y (rows G z)) ⊆ rows F z := by
    intro Z hz
    rcases mem_insert.mp hz with rfl|hz
    · exact mem_filter.mpr ⟨hx,hzx⟩
    rcases mem_insert.mp hz with rfl|hz
    · exact mem_filter.mpr ⟨hy,hzy⟩
    obtain ⟨hz,hzz⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨sub hz,hzz⟩
  have hh := card_le_card hs
  rw [card_insert_of_notMem (by simp [rows,hn,hxy]),
      card_insert_of_notMem (by simp [rows,hn'])] at hh
  change 2 * (#(rows G z) + 2) ≤ #F
  have := cap z
  omega

theorem three_descent (uc : IsUnionClosed F) (cap : Ceiling F) (hm : 5 ≤ #F)
    (hij : gap F i j = 2) (hji : gap F j i = 1) :
    ∃ B ⊆ F, #B + 3 = #F ∧ Strict B := by
  have hc : #(agree F i j) + 3 = #F := by
    have := agree_card F i j
    omega
  refine ⟨agree F i j,filter_subset _ _,hc,?_,agree_closed uc i j,?_⟩
  · intro he
    rw [he,card_singleton] at hc
    omega
  intro z
  have := agreement_bound uc cap hij.ge (show 0 < gap F j i by omega) z
  omega

theorem four_descent (uc : IsUnionClosed F) (cap : Ceiling F)
    (hij : 2 ≤ gap F i j) (hji : 0 < gap F j i)
    (ht : gap F i j + gap F j i = 4) :
    ∃ B ⊆ F, #B + 4 = #F ∧ IsUnionClosed B ∧ Ceiling B := by
  have hc : #(agree F i j) + 4 = #F := by
    have := agree_card F i j
    omega
  refine ⟨agree F i j,filter_subset _ _,hc,agree_closed uc i j,?_⟩
  intro z
  have := agreement_bound uc cap hij hji z
  omega

end FranklDescent
#print axioms FranklDescent.agreement_bound
#print axioms FranklDescent.three_descent
#print axioms FranklDescent.four_descent

/-
# Many distinct strictly sub-half columns after a four-row deletion

When both directed gaps are two, the disagreement rows in one direction
are X ⊂ Y. The rows of the reduced family omitting i can be encoded by
their incidences with the strictly sub-half columns and their union with X,
which must equal X or Y. Identical columns count only once.
-/

namespace FranklDescent
open Finset UnionClosed

variable {α : Type*} [DecidableEq α] {F : Finset (Finset α)} {i j : α}

def low (F : Finset (Finset α)) :=
  ((F.biUnion id).filter (fun z => 2 * #(rows F z) < #F)).image (rows F)

lemma low_mem {Z : Finset α} {z : α} (hZ : Z ∈ F) (hz : z ∈ Z)
    (h : 2 * #(rows F z) < #F) : rows F z ∈ low F :=
  mem_image.mpr ⟨z,mem_filter.mpr ⟨mem_biUnion.mpr ⟨Z,hZ,hz⟩,h⟩,rfl⟩

lemma two_chain (uc : IsUnionClosed F) (h : gap F i j = 2) :
    ∃ X ∈ rows F i \ rows F j, ∀ Y ∈ rows F i \ rows F j, X ⊆ Y := by
  obtain ⟨X,Y,_,hxy⟩ := card_eq_two.mp h
  have hx : X ∈ rows F i \ rows F j := by simp [hxy]
  have hy : Y ∈ rows F i \ rows F j := by simp [hxy]
  obtain ⟨hx',hix,hjx⟩ := mem_gap.mp hx
  obtain ⟨hy',_,hjy⟩ := mem_gap.mp hy
  have hu : X ∪ Y ∈ rows F i \ rows F j := mem_gap.mpr
    ⟨uc _ hx' _ hy',mem_union_left _ hix,fun H => (mem_union.mp H).elim hjx hjy⟩
  rw [hxy,mem_insert,mem_singleton] at hu
  rcases hu with hu|hu
  · refine ⟨Y,hy,?_⟩
    intro Z hz
    rw [hxy,mem_insert,mem_singleton] at hz
    rcases hz with h|h <;> subst Z
    · exact hu ▸ (show Y ⊆ X ∪ Y from subset_union_right)
    exact Subset.rfl
  · refine ⟨X,hx,?_⟩
    intro Z hz
    rw [hxy,mem_insert,mem_singleton] at hz
    rcases hz with h|h <;> subst Z
    · exact Subset.rfl
    exact hu ▸ (show X ⊆ X ∪ Y from subset_union_left)

lemma forced_low (uc : IsUnionClosed F) (cap : Ceiling F)
    (ha : gap F i j = 2) (hb : gap F j i = 2) {X : Finset α}
    (least : ∀ Y ∈ rows F i \ rows F j, X ⊆ Y)
    {Z : Finset α} (hZ : Z ∈ agree F i j) (hiZ : i ∉ Z) {z : α} (hz : z ∈ Z)
    (hx : z ∈ X) : rows (agree F i j) z ∈ low (agree F i j) := by
  let G := agree F i j
  have hz' : ¬ rows F z ⊆ rows F i := by
    intro h
    exact hiZ (mem_filter.mp (h (mem_filter.mpr ⟨(mem_filter.mp hZ).1,hz⟩))).2
  obtain ⟨T,ht,hzt⟩ := join_with_gap uc (show 0 < gap F j i by omega) hz'
  obtain ⟨ht,hjt,hit⟩ := mem_gap.mp ht
  have hsub : insert T (rows F i \ rows F j) ⊆ rows F z \ rows G z := by
    intro Y hy
    rcases mem_insert.mp hy with rfl|hy
    · exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨ht,hzt⟩,
        fun h => hit ((mem_filter.mp (mem_filter.mp h).1).2.mpr hjt)⟩
    obtain ⟨hy',hiy,hjy⟩ := mem_gap.mp hy
    exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨hy',least _ hy hx⟩,
      fun h => hjy ((mem_filter.mp (mem_filter.mp h).1).2.mp hiy)⟩
  have he : T ∉ rows F i \ rows F j := fun h => hit (mem_gap.mp h).2.1
  have hh := card_le_card hsub
  rw [card_insert_of_notMem he] at hh
  have hsub' : rows G z ⊆ rows F z := by
    intro Y hy
    obtain ⟨hy,hzy⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨(mem_filter.mp hy).1,hzy⟩
  have hcard := card_sdiff_add_card_eq_card hsub'
  have hc : #G + 2 + 2 = #F := by simpa only [ha,hb] using agree_card F i j
  apply low_mem hZ hz
  change 2 * #(rows G z) < #G
  have h := cap z
  unfold gap at ha
  omega

theorem many_strict (uc : IsUnionClosed F) (cap : Ceiling F)
    (ha : gap F i j = 2) (hb : gap F j i = 2) :
    (agree F i j).card ≤ 4 * 2 ^ #(low (agree F i j)) := by
  let G := agree F i j
  let A := G.filter (i ∉ ·)
  let B := rows F i \ rows F j
  let code (Z : Finset α) := (low G).filter (fun col => Z ∈ col)
  obtain ⟨X,hX,hmin⟩ := two_chain uc ha
  obtain ⟨hX,hiX,hjX⟩ := mem_gap.mp hX
  have hs : #A ≤ #((low G).powerset ×ˢ B) := by
    apply card_le_card_of_injOn (fun Z => (code Z, X ∪ Z))
    · intro Z hZ
      obtain ⟨hZ,hiZ⟩ := mem_filter.mp hZ
      obtain ⟨hZ,hZ'⟩ := mem_filter.mp hZ
      refine mem_product.mpr ⟨mem_powerset.mpr (filter_subset _ _),mem_gap.mpr
        ⟨uc _ hX _ hZ,mem_union_left _ hiX,?_⟩⟩
      exact fun h => (mem_union.mp h).elim hjX (fun hz => hiZ (hZ'.mpr hz))
    · intro Z hZ W hW he
      have hcode : code Z = code W := congrArg Prod.fst he
      have hunion : X ∪ Z = X ∪ W := congrArg Prod.snd he
      obtain ⟨hZ,hiZ⟩ := mem_filter.mp hZ
      obtain ⟨hW,hiW⟩ := mem_filter.mp hW
      ext z
      by_cases hx : z ∈ X
      · constructor
        · intro hz
          have hm : rows G z ∈ code Z := mem_filter.mpr
            ⟨forced_low uc cap ha hb hmin hZ hiZ hz hx,mem_filter.mpr ⟨hZ,hz⟩⟩
          rw [hcode] at hm
          exact (mem_filter.mp (mem_filter.mp hm).2).2
        · intro hz
          have hm : rows G z ∈ code W := mem_filter.mpr
            ⟨forced_low uc cap ha hb hmin hW hiW hz hx,mem_filter.mpr ⟨hW,hz⟩⟩
          rw [← hcode] at hm
          exact (mem_filter.mp (mem_filter.mp hm).2).2
      have hu : z ∈ X ∪ Z ↔ z ∈ X ∪ W := by rw [hunion]
      simpa only [mem_union,hx,false_or] using hu
  rw [card_product,card_powerset] at hs
  have he : #B = 2 := ha
  rw [he] at hs
  have h1 : 2 * (#(rows G i) + 2) ≤ #F :=
    agreement_bound uc cap ha.ge (show 0 < gap F j i by omega) _
  have h2 : #(rows G i) + #A = #G := G.card_filter_add_card_filter_not (i ∈ ·)
  have h3 : #G + 2 + 2 = #F := by simpa only [ha,hb] using agree_card F i j
  change #G ≤ 4 * 2 ^ #(low G)
  omega

theorem strict_four_descent (uc : IsUnionClosed F) (cap : Ceiling F)
    (ha : gap F i j = 2) (hb : gap F j i = 2) (hm : 9 ≤ #F) :
    ∃ G ⊆ F, #G + 4 = #F ∧ IsUnionClosed G ∧ Ceiling G ∧
      (low G).Nonempty ∧ #G ≤ 4 * 2 ^ #(low G) := by
  let G := agree F i j
  have hc : #G + 2 + 2 = #F := by simpa only [ha,hb] using agree_card F i j
  have he : #G ≤ 4 * 2 ^ #(low G) := many_strict uc cap ha hb
  refine ⟨G,filter_subset _ _,by omega,agree_closed uc i j,?_,?_,he⟩
  · intro z
    have hh : 2 * (#(rows G z) + 2) ≤ #F :=
      agreement_bound uc cap ha.ge (show 0 < gap F j i by omega) _
    omega
  · by_contra! hn
    rw [hn,card_empty,pow_zero] at he
    omega

end FranklDescent
#print axioms FranklDescent.many_strict
#print axioms FranklDescent.strict_four_descent

/-
# Local restrictions on a possible failure of equality classification

Assume every smaller union-closed subfamily still below or at the
half ceiling is regular. This is a local hypothesis on proper subsets,
as in a minimal-counterexample argument. It does not assert Frankl.
-/

namespace FranklDescent
open Finset UnionClosed

variable {α : Type*} [DecidableEq α] {F : Finset (Finset α)} {i j : α}

def SmallerRegular (F : Finset (Finset α)) : Prop :=
  ∀ G ⊆ F, #G < #F → IsUnionClosed G → Ceiling G → Regular G

lemma Regular.low_empty (h : Regular F) : low F = ∅ := by
  apply eq_empty_of_forall_notMem
  intro R hr
  obtain ⟨z,hz,_⟩ := mem_image.mp hr
  obtain ⟨hz,hz'⟩ := mem_filter.mp hz
  obtain ⟨Z,hZ,hzZ⟩ := mem_biUnion.mp hz
  exact hz'.ne (h z ⟨Z,mem_filter.mpr ⟨hZ,hzZ⟩⟩)

lemma Strict.not_regular (h : Strict F) (hm : 2 ≤ #F) : ¬Regular F := by
  intro hr
  have hs : F ⊆ {∅} := by
    intro X hx
    rw [mem_singleton]
    apply eq_empty_of_forall_notMem
    intro i hi
    exact (h.2.2 i).ne (hr i ⟨X,mem_filter.mpr ⟨hx,hi⟩⟩)
  have := card_le_card hs
  rw [card_singleton] at this
  omega

lemma SmallerRegular.no_three (sm : SmallerRegular F) (hm : 5 ≤ #F) :
    ¬∃ B ⊆ F, #B + 3 = #F ∧ Strict B := by
  rintro ⟨B,hb,hc,hs⟩
  exact hs.not_regular (by omega)
    (sm B hb (by omega) hs.2.1 (fun z => (hs.2.2 z).le))

lemma agree_deg (F : Finset (Finset α)) (i j : α) :
    #(rows (agree F i j) i) + gap F i j = #(rows F i) := by
  have he : rows (agree F i j) i = rows F i ∩ rows F j := by
    ext X
    simp only [rows,agree,mem_filter,mem_inter]
    tauto
  rw [he,add_comm]
  exact card_sdiff_add_card_inter _ _

lemma one_loss (uc : IsUnionClosed F) (cap : Ceiling F) (ha : 0 < gap F i j)
    (z : α) : 2 * (#(rows (agree F i j) z) + 1) ≤ #F := by
  let G := agree F i j
  have hsub : G ⊆ F := filter_subset _ _
  by_cases hz : rows F z ⊆ rows F j
  · have hs : rows G z ⊆ rows G i := by
      intro X hx
      obtain ⟨hx,hzx⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨hx,(mem_filter.mp hx).2.mpr
        (mem_filter.mp (hz (mem_filter.mpr ⟨hsub hx,hzx⟩))).2⟩
    have h1 := card_le_card hs
    have h2 := agree_deg F i j
    have h3 := cap i
    unfold G at h1
    omega
  obtain ⟨X,hx,hzx⟩ := join_with_gap uc ha hz
  obtain ⟨hx,hix,hjx⟩ := mem_gap.mp hx
  have hn : X ∉ rows G z := fun h => hjx ((mem_filter.mp (mem_filter.mp h).1).2.mp hix)
  have hs : insert X (rows G z) ⊆ rows F z := by
    intro Y hy
    rcases mem_insert.mp hy with rfl|hy
    · exact mem_filter.mpr ⟨hx,hzx⟩
    obtain ⟨hy,hzy⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨hsub hy,hzy⟩
  have hh := card_le_card hs
  rw [card_insert_of_notMem hn] at hh
  have h := cap z
  unfold G at hh
  omega

lemma agreement_nonempty (uc : IsUnionClosed F) (hi : (rows F i).Nonempty)
    (hj : (rows F j).Nonempty) : (rows (agree F i j) i).Nonempty := by
  obtain ⟨X,hx⟩ := hi
  obtain ⟨Y,hy⟩ := hj
  obtain ⟨hx,hix⟩ := mem_filter.mp hx
  obtain ⟨hy,hjy⟩ := mem_filter.mp hy
  have h1 : i ∈ X ∪ Y := mem_union_left _ hix
  have h2 : j ∈ X ∪ Y := mem_union_right _ hjy
  exact ⟨_,mem_filter.mpr ⟨mem_filter.mpr ⟨uc _ hx _ hy,iff_of_true h1 h2⟩,h1⟩⟩

lemma SmallerRegular.equal_gaps (sm : SmallerRegular F)
    (uc : IsUnionClosed F) (cap : Ceiling F)
    (hi : (rows F i).Nonempty) (hj : (rows F j).Nonempty)
    (hc : Ceiling (agree F i j)) : gap F i j = gap F j i := by
  have hcard := agree_card F i j
  by_cases h : #(agree F i j) < #F
  · have he := sm (agree F i j) (filter_subset _ _) h (agree_closed uc i j) hc
    have hi' := he _ (agreement_nonempty uc hi hj)
    have hj' := he j (by
      obtain ⟨X,hX⟩ := agreement_nonempty uc hi hj
      obtain ⟨hX,hix⟩ := mem_filter.mp hX
      exact ⟨X,mem_filter.mpr ⟨hX,(mem_filter.mp hX).2.mp hix⟩⟩)
    have h1 := agree_deg F i j
    have h2 := agree_deg F j i
    have hswap : agree F j i = agree F i j := by
      ext X
      simp only [agree,mem_filter]
      tauto
    rw [hswap] at h2
    have h3 := cap i
    have h4 := cap j
    omega
  omega

theorem gap_restriction (uc : IsUnionClosed F) (cap : Ceiling F) (hm : 9 ≤ #F)
    (sm : SmallerRegular F) (hi : (rows F i).Nonempty) (hj : (rows F j).Nonempty)
    (ha : 0 < gap F i j) (hmax : gap F j i ≤ gap F i j) :
    3 ≤ gap F i j ∧ (0 < gap F j i → 5 ≤ gap F i j + gap F j i) := by
  have hfail : ¬(gap F i j = 1 ∧ gap F j i = 1) := by
    rintro ⟨h1,h2⟩
    exact sm.no_three (by omega) (close_descent uc cap (by omega) h1 h2)
  have hfail' : ¬(gap F i j = 2 ∧ gap F j i = 2) := by
    rintro ⟨h1,h2⟩
    obtain ⟨G,hsub,hc,hu,hg,hl,_⟩ := strict_four_descent uc cap h1 h2 hm
    exact nonempty_iff_ne_empty.mp hl (sm _ hsub (by omega) hu hg).low_empty
  have hsum : 2 < gap F i j + gap F j i := by
    by_contra! h
    have he := sm.equal_gaps uc cap hi hj (by
      intro z
      have := one_loss uc cap ha z
      have := agree_card F i j
      omega)
    omega
  have hb (h : 0 < gap F j i) : 5 ≤ gap F i j + gap F j i := by
    by_contra! hh
    have he := sm.equal_gaps uc cap hi hj (by
      intro z
      have := agreement_bound uc cap (by omega : 2 ≤ gap F i j) h z
      have := agree_card F i j
      omega)
    omega
  exact ⟨by omega,hb⟩

theorem regular_distance (uc : IsUnionClosed F) (reg : Regular F) (hm : 9 ≤ #F)
    (sm : SmallerRegular F) (hi : (rows F i).Nonempty) (hj : (rows F j).Nonempty)
    (hne : rows F i ≠ rows F j) : 3 ≤ gap F i j ∧ 3 ≤ gap F j i := by
  have he : #(rows F i) = #(rows F j) := by
    have := reg i hi
    have := reg j hj
    omega
  have hg : gap F i j = gap F j i := card_sdiff_comm he
  have ha : 0 < gap F i j := by
    by_contra! hn
    have hs : rows F i ⊆ rows F j := by
      intro X hx
      by_contra hy
      exact hn.not_gt (card_pos.mpr ⟨X,mem_sdiff.mpr ⟨hx,hy⟩⟩)
    exact hne (eq_of_subset_of_card_le hs he.ge)
  have h := (gap_restriction uc reg.ceiling hm sm hi hj ha hg.ge).1
  exact ⟨h,hg ▸ h⟩

end FranklDescent
#print axioms FranklDescent.gap_restriction
#print axioms FranklDescent.regular_distance

/-
# Local tests at a strictly sub-half used column

In a smallest nonregular family satisfying the half ceiling, identifying
any distinct used column with a strictly sub-half used column violates
the ceiling. Therefore such columns have a directed difference of at
least three, even without any prior bound on the family size.
-/

namespace FranklDescent
open Finset UnionClosed

variable {α : Type*} [DecidableEq α] {F : Finset (Finset α)} {i j : α}

lemma gap_swap (F : Finset (Finset α)) (i j : α) :
    agree F i j = agree F j i := by
  ext X
  simp only [agree,mem_filter]
  tauto

lemma gap_nonzero (h : rows F i ≠ rows F j) :
    0 < gap F i j + gap F j i := by
  by_contra! hh
  apply h
  apply Subset.antisymm
  · intro X hx
    by_contra hX
    have h1 : 0 < gap F i j := card_pos.mpr ⟨X,mem_sdiff.mpr ⟨hx,hX⟩⟩
    omega
  · intro X hx
    by_contra hX
    have h1 : 0 < gap F j i := card_pos.mpr ⟨X,mem_sdiff.mpr ⟨hx,hX⟩⟩
    omega

theorem agreement_violation (uc : IsUnionClosed F) (cap : Ceiling F)
    (sm : SmallerRegular F) (hi : (rows F i).Nonempty) (hj : (rows F j).Nonempty)
    (hstrict : 2 * #(rows F i) < #F) (hne : rows F i ≠ rows F j) :
    ∃ z, #(agree F i j) < 2 * #(rows (agree F i j) z) := by
  by_contra! hn
  have hc := agree_card F i j
  have hs := gap_nonzero hne
  have hr := sm (agree F i j) (filter_subset _ _) (by omega) (agree_closed uc i j) hn
  have he := sm.equal_gaps uc cap hi hj hn
  have hi' := hr _ (agreement_nonempty uc hi hj)
  have h1 := agree_deg F i j
  omega

theorem strict_gap (uc : IsUnionClosed F) (cap : Ceiling F)
    (sm : SmallerRegular F) (hi : (rows F i).Nonempty) (hj : (rows F j).Nonempty)
    (hstrict : 2 * #(rows F i) < #F) (hne : rows F i ≠ rows F j) :
    3 ≤ max (gap F i j) (gap F j i) ∧
      (0 < gap F i j → 0 < gap F j i → 5 ≤ gap F i j + gap F j i) := by
  obtain ⟨z,hz⟩ := agreement_violation uc cap sm hi hj hstrict hne
  have hsum := gap_nonzero hne
  have hc := agree_card F i j
  have h3 : 3 ≤ gap F i j + gap F j i := by
    by_cases ha : 0 < gap F i j
    · have := one_loss uc cap ha z
      omega
    have h := one_loss uc cap (by omega : 0 < gap F j i) z
    rw [gap_swap F j i] at h
    omega
  have h5 (ha : 0 < gap F i j) (hb : 0 < gap F j i) :
      5 ≤ gap F i j + gap F j i := by
    by_cases h : 2 ≤ gap F i j
    · have := agreement_bound uc cap h hb z
      omega
    have he := agreement_bound uc cap (by omega : 2 ≤ gap F j i) ha z
    rw [gap_swap F j i] at he
    omega
  exact ⟨by omega,h5⟩

lemma top_exists (uc : IsUnionClosed F) (hne : F.Nonempty) :
    ∃ T ∈ F, ∀ X ∈ F, X ⊆ T := by
  obtain ⟨T,hT,hmax⟩ := exists_max_image F Finset.card hne
  refine ⟨T,hT,?_⟩
  intro X hx
  have he : T = T ∪ X := eq_of_subset_of_card_le subset_union_left
    (hmax _ (uc _ hT _ hx))
  exact he.symm ▸ (show X ⊆ T ∪ X from subset_union_right)

lemma nonsingleton (uc : IsUnionClosed F) (hstrict : 2 * #(rows F i) < #F)
    {X : Finset α} (hx : X ∈ rows F i) :
    ∃ j ∈ X, rows F i ≠ rows F j := by
  by_contra! hn
  obtain ⟨hx,hix⟩ := mem_filter.mp hx
  have hs : #(F.filter (i ∉ ·)) ≤ #(rows F i) := by
    apply card_le_card_of_injOn (fun Y => X ∪ Y)
    · intro Y hy
      exact mem_filter.mpr ⟨uc _ hx _ (mem_filter.mp hy).1,mem_union_left _ hix⟩
    · intro Y hy Z hz he
      have hmiss (W : Finset α) (hw : W ∈ F.filter (i ∉ ·)) (a : α) (ha : a ∈ X) :
          a ∉ W := by
        intro ha'
        obtain ⟨hw,hiw⟩ := mem_filter.mp hw
        have hh : W ∈ rows F a := mem_filter.mpr ⟨hw,ha'⟩
        rw [← hn _ ha] at hh
        exact hiw (mem_filter.mp hh).2
      ext a
      by_cases ha : a ∈ X
      · simp [hmiss Y hy a ha,hmiss Z hz a ha]
      change X ∪ Y = X ∪ Z at he
      have hh : a ∈ X ∪ Y ↔ a ∈ X ∪ Z := by rw [he]
      simpa only [mem_union,ha,false_or] using hh
  have he : #(rows F i) + #(F.filter (i ∉ ·)) = #F :=
    F.card_filter_add_card_filter_not (i ∈ ·)
  omega

lemma degree_one (uc : IsUnionClosed F) (cap : Ceiling F)
    (sm : SmallerRegular F) (hm : 3 ≤ #F) (hi : (rows F i).Nonempty) :
    2 ≤ #(rows F i) := by
  by_contra! hn
  have he : #(rows F i) = 1 := by have := card_pos.mpr hi; omega
  obtain ⟨T,hT,hu⟩ := top_exists uc (card_pos.mp (by omega))
  obtain ⟨X,hx⟩ := hi
  obtain ⟨hx,hix⟩ := mem_filter.mp hx
  have hit := hu _ hx hix
  have hu' : rows F i = {T} := eq_of_subset_of_card_le
    (s := {T}) (t := rows F i) (singleton_subset_iff.mpr (mem_filter.mpr ⟨hT,hit⟩))
    (by rw [he,card_singleton])
    |>.symm
  have sub : F.erase T ⊆ F := erase_subset _ _
  have hc := card_erase_add_one hT
  have huc : IsUnionClosed (F.erase T) := by
    intro Y hy Z hz
    obtain ⟨hy',hy⟩ := mem_erase.mp hy
    obtain ⟨hz',hz⟩ := mem_erase.mp hz
    refine mem_erase.mpr ⟨?_,uc _ hy _ hz⟩
    intro h
    rw [← h] at hit
    rcases mem_union.mp hit with hiY|hiZ
    · exact hy' (mem_singleton.mp (hu' ▸ (show Y ∈ rows F i from mem_filter.mpr ⟨hy,hiY⟩)))
    exact hz' (mem_singleton.mp (hu' ▸ (show Z ∈ rows F i from mem_filter.mpr ⟨hz,hiZ⟩)))
  have hs : Strict (F.erase T) := by
    refine ⟨?_,huc,?_⟩
    · intro hh
      rw [hh,card_singleton] at hc
      omega
    intro z
    by_cases hzt : z ∈ T
    · have hsub : insert T (rows (F.erase T) z) ⊆ rows F z := by
        intro Y hy
        rcases mem_insert.mp hy with rfl|hy
        · exact mem_filter.mpr ⟨hT,hzt⟩
        obtain ⟨hy,hzy⟩ := mem_filter.mp hy
        exact mem_filter.mpr ⟨sub hy,hzy⟩
      have hh := card_le_card hsub
      rw [card_insert_of_notMem (by simp [rows])] at hh
      have := cap z
      omega
    have hz : rows (F.erase T) z = ∅ := by
      apply eq_empty_of_forall_notMem
      intro Y hy
      obtain ⟨hy,hzy⟩ := mem_filter.mp hy
      exact hzt (hu Y (sub hy) hzy)
    rw [hz,card_empty]
    omega
  exact hs.not_regular (by omega) (sm _ sub (by omega) huc (fun z => (hs.2.2 z).le))

end FranklDescent
#print axioms FranklDescent.agreement_violation
#print axioms FranklDescent.strict_gap
#print axioms FranklDescent.degree_one

/-
# Removing a chain of incident rows

For a point appearing p times, delete all p incident rows. If they
form a chain, every degree in the remaining family is at most the
original half bound minus p−1. The argument only needs a least row X
and a point present in every incident row other than X.
-/

namespace FranklDescent
open Finset UnionClosed

variable {α : Type*} [DecidableEq α] {F : Finset (Finset α)} {i z : α}

def avoid (F : Finset (Finset α)) (i : α) := F.filter (i ∉ ·)
def ChainAt (F : Finset (Finset α)) (i : α) : Prop :=
  ∀ X ∈ rows F i, ∀ Y ∈ rows F i, X ⊆ Y ∨ Y ⊆ X

lemma split (F : Finset (Finset α)) (i : α) : #(rows F i) + #(avoid F i) = #F :=
  F.card_filter_add_card_filter_not _

lemma split_at (F : Finset (Finset α)) (i z : α) :
    #(rows (rows F i) z) + #(rows (avoid F i) z) = #(rows F z) := by
  have h1 : rows (rows F i) z = (rows F z).filter (i ∈ ·) := by
    ext X
    simp [rows,and_comm,and_left_comm]
  have h2 : rows (avoid F i) z = (rows F z).filter (i ∉ ·) := by
    ext X
    simp [rows,avoid,and_comm,and_left_comm]
  rw [h1,h2]
  exact card_filter_add_card_filter_not _

lemma avoid_closed (uc : IsUnionClosed F) (i : α) : IsUnionClosed (avoid F i) := by
  intro X hx Y hy
  obtain ⟨hx,hi⟩ := mem_filter.mp hx
  obtain ⟨hy,hj⟩ := mem_filter.mp hy
  exact mem_filter.mpr ⟨uc _ hx _ hy,fun h => (mem_union.mp h).elim hi hj⟩

lemma chain_min (ch : ChainAt F i) {S : Finset (Finset α)}
    (hs : S ⊆ rows F i) (hne : S.Nonempty) :
    ∃ X ∈ S, ∀ Y ∈ S, X ⊆ Y := by
  obtain ⟨X,hx,hmin⟩ := exists_min_image S Finset.card hne
  refine ⟨X,hx,?_⟩
  intro Y hy
  rcases ch X (hs hx) Y (hs hy) with h|h
  · exact h
  exact (eq_of_subset_of_card_le h (hmin _ hy)).symm.subset

lemma chain_core (ch : ChainAt F i) (hp : 2 ≤ #(rows F i)) :
    ∃ X ∈ rows F i, (∀ Y ∈ rows F i, X ⊆ Y) ∧
      ∃ u, u ∉ X ∧ ∀ Y ∈ (rows F i).erase X, u ∈ Y := by
  have hne : (rows F i).Nonempty := card_pos.mp (by omega)
  obtain ⟨X,hx,hmin⟩ := chain_min ch Subset.rfl hne
  have hs : ((rows F i).erase X).Nonempty := by
    have := card_erase_add_one hx
    exact card_pos.mp (by omega)
  obtain ⟨Y,hy,hmin'⟩ := chain_min ch (erase_subset _ _) hs
  obtain ⟨hy',hy⟩ := mem_erase.mp hy
  have hsub := hmin Y hy
  have hstrict : X ⊂ Y := Finset.ssubset_iff_subset_ne.mpr ⟨hsub,hy'.symm⟩
  obtain ⟨u,hu,hux⟩ := (ssubset_iff_of_subset hsub).mp hstrict
  exact ⟨X,hx,hmin,u,hux,fun Z hz => hmin' _ hz hu⟩

theorem core_avoid_bound (uc : IsUnionClosed F) (cap : Ceiling F)
    {X : Finset α} (hx : X ∈ rows F i) (hmin : ∀ Y ∈ rows F i, X ⊆ Y)
    {u : α} (hu : u ∉ X) (he : ∀ Y ∈ (rows F i).erase X, u ∈ Y) (z : α) :
    2 * #(rows (avoid F i) z) + 2 * #(rows F i) ≤ #F + 2 := by
  by_cases hz : z ∈ X
  · have heq : rows (rows F i) z = rows F i :=
      filter_eq_self.mpr fun Y hy => hmin Y hy hz
    have hh := split_at F i z
    rw [heq] at hh
    have := cap z
    omega
  have hsub : rows (avoid F i) z ⊆ rows (avoid F i) u := by
    intro Y hy
    obtain ⟨hy,hzy⟩ := mem_filter.mp hy
    have h : X ∪ Y ∈ rows F i :=
      mem_filter.mpr ⟨uc _ (mem_filter.mp hx).1 _ (mem_filter.mp hy).1,
        mem_union_left _ (mem_filter.mp hx).2⟩
    have hn : X ∪ Y ≠ X := by intro e; exact hz (e ▸ mem_union_right X hzy)
    exact mem_filter.mpr ⟨hy,(mem_union.mp (he _ (mem_erase.mpr ⟨hn,h⟩))).resolve_left hu⟩
  have hs : (rows F i).erase X ⊆ rows (rows F i) u :=
    fun Y hy => mem_filter.mpr ⟨(mem_erase.mp hy).2,he Y hy⟩
  have h1 := card_le_card hs
  have h2 := card_le_card hsub
  have h3 := card_erase_add_one hx
  have h4 := split_at F i u
  have h5 := cap u
  omega

theorem chain_descent (uc : IsUnionClosed F) (cap : Ceiling F)
    (ch : ChainAt F i) (hp : 3 ≤ #(rows F i)) : Strict (avoid F i) := by
  obtain ⟨_,hx,hmin,_,hu,he⟩ := chain_core ch (by omega)
  have hc := split F i
  have hcap := cap i
  refine ⟨?_,avoid_closed uc i,?_⟩
  · intro hh
    rw [hh,card_singleton] at hc
    omega
  intro z
  have := core_avoid_bound uc cap hx hmin hu he z
  omega

theorem no_strict_chain (uc : IsUnionClosed F) (cap : Ceiling F)
    (sm : SmallerRegular F) (hs : 2 * #(rows F i) < #F)
    (hp : 2 ≤ #(rows F i)) : ¬ChainAt F i := by
  intro ch
  obtain ⟨X,hx,hmin,_,hu,he⟩ := chain_core ch hp
  have hc := split F i
  have hcap : Ceiling (avoid F i) := by
    intro z
    have := core_avoid_bound uc cap hx hmin hu he z
    omega
  have hr := sm (avoid F i) (filter_subset _ _) (by omega) (avoid_closed uc i) hcap
  obtain ⟨j,hj,hne⟩ := nonsingleton uc hs hx
  have hji : rows F i ⊆ rows F j :=
    fun Y hy => mem_filter.mpr ⟨(mem_filter.mp hy).1,hmin Y hy hj⟩
  have hn : (rows (avoid F i) j).Nonempty := by
    obtain ⟨Y,hy,hy'⟩ := not_subset.mp (show ¬ rows F j ⊆ rows F i from
      fun h => hne (Subset.antisymm hji h))
    obtain ⟨hy,hjy⟩ := mem_filter.mp hy
    exact ⟨Y,mem_filter.mpr ⟨mem_filter.mpr ⟨hy,fun hi => hy'
      (mem_filter.mpr ⟨hy,hi⟩)⟩,hjy⟩⟩
  have heq : rows (rows F i) j = rows F i := filter_eq_self.mpr fun Y hy => hmin Y hy hj
  have hh := split_at F i j
  rw [heq] at hh
  have h1 := hr j hn
  have h2 := cap j
  omega

end FranklDescent
#print axioms FranklDescent.core_avoid_bound
#print axioms FranklDescent.chain_descent
#print axioms FranklDescent.no_strict_chain

/-
# A minimum positive degree forces a majority in the avoiding part

Work at the same ambient type throughout. In a smallest nonregular
family subject to the half ceiling, take a point i of minimum positive
degree. If the rows avoiding i still satisfied the ceiling, they would
be regular. Intersecting the incident rows with the support of the
avoiding part would then preserve their number and force the ceiling.
Adding the empty row gives a smaller strictly sub-half family.
-/

namespace FranklDescent
open Finset UnionClosed

variable {α : Type*} [DecidableEq α] {F : Finset (Finset α)} {i : α}

def Minimal (F : Finset (Finset α)) : Prop :=
  ∀ G : Finset (Finset α), #G < #F → IsUnionClosed G → Ceiling G → Regular G

def MinPoint (F : Finset (Finset α)) (i : α) : Prop :=
  (rows F i).Nonempty ∧ ∀ z, (rows F z).Nonempty → #(rows F i) ≤ #(rows F z)

lemma Minimal.smaller (minF : Minimal F) : SmallerRegular F :=
  fun G _ => minF G

lemma incident_closed (uc : IsUnionClosed F) (i : α) : IsUnionClosed (rows F i) := by
  intro X hx Y hy
  obtain ⟨hx,hix⟩ := mem_filter.mp hx
  obtain ⟨hy,_⟩ := mem_filter.mp hy
  exact mem_filter.mpr ⟨uc _ hx _ hy,mem_union_left _ hix⟩

lemma active_at (F : Finset (Finset α)) (z : α) :
    z ∈ F.biUnion id ↔ (rows F z).Nonempty := by
  simp [rows,Finset.Nonempty]

lemma not_regular_point (cap : Ceiling F) (irr : ¬Regular F) :
    ∃ i, MinPoint F i ∧ 2 * #(rows F i) < #F := by
  unfold Regular at irr
  push Not at irr
  obtain ⟨j,hj,hne⟩ := irr
  have hj' := (active_at F j).mpr hj
  obtain ⟨i,hi,hmin⟩ := exists_min_image (F.biUnion id) (fun z => #(rows F z)) ⟨j,hj'⟩
  refine ⟨i,⟨(active_at F i).mp hi,fun z hz => hmin z ((active_at F z).mpr hz)⟩,?_⟩
  have := hmin j hj'
  have := cap j
  omega

lemma MinPoint.needed (mi : MinPoint F i) {X Y : Finset α}
    (hx : X ∈ rows F i) (hy : Y ∈ rows F i) {z : α} (hzx : z ∈ X) (hzy : z ∉ Y) :
    z ∈ (avoid F i).biUnion id := by
  have hz : (rows F z).Nonempty := ⟨X,mem_filter.mpr ⟨(mem_filter.mp hx).1,hzx⟩⟩
  have hs : ¬ rows F z ⊆ rows F i := by
    intro h
    have he := eq_of_subset_of_card_le h (mi.2 _ hz)
    rw [← he] at hy
    exact hzy (mem_filter.mp hy).2
  obtain ⟨T,ht,ht'⟩ := not_subset.mp hs
  obtain ⟨ht,hzt⟩ := mem_filter.mp ht
  exact mem_biUnion.mpr ⟨T,mem_filter.mpr ⟨ht,fun hi =>
    ht' (mem_filter.mpr ⟨ht,hi⟩)⟩,hzt⟩

lemma MinPoint.faithful (mi : MinPoint F i) :
    Set.InjOn (fun X => X ∩ (avoid F i).biUnion id) (rows F i) := by
  intro X hx Y hy he
  change X ∩ (avoid F i).biUnion id = Y ∩ (avoid F i).biUnion id at he
  ext z
  constructor
  · intro hz
    by_contra h
    have hm := mem_inter.mpr ⟨hz,mi.needed hx hy hz h⟩
    rw [he] at hm
    exact h (mem_inter.mp hm).1
  · intro hz
    by_contra h
    have hm := mem_inter.mpr ⟨hz,mi.needed hy hx hz h⟩
    rw [← he] at hm
    exact h (mem_inter.mp hm).1

lemma no_empty_image (uc : IsUnionClosed F) (hs : 2 * #(rows F i) < #F) :
    ∅ ∉ (rows F i).image (fun X => X ∩ (avoid F i).biUnion id) := by
  intro hh
  obtain ⟨X,hx,hX⟩ := mem_image.mp hh
  obtain ⟨hx,hix⟩ := mem_filter.mp hx
  have hcard : #(avoid F i) ≤ #(rows F i) := by
    apply card_le_card_of_injOn (fun Y => X ∪ Y)
    · intro Y hy
      exact mem_filter.mpr ⟨uc _ hx _ (mem_filter.mp hy).1,mem_union_left _ hix⟩
    · intro Y hy Z hz he
      change X ∪ Y = X ∪ Z at he
      have hmiss (T) (ht : T ∈ avoid F i) (z) (hzt : z ∈ T) : z ∉ X := by
        intro h
        have hh : z ∈ X ∩ (avoid F i).biUnion id :=
          mem_inter.mpr ⟨h,mem_biUnion.mpr ⟨T,ht,hzt⟩⟩
        rw [hX] at hh
        exact notMem_empty _ hh
      ext z
      constructor
      · intro h
        have h' := mem_union_right X h
        rw [he] at h'
        exact (mem_union.mp h').resolve_left (hmiss _ hy z h)
      · intro h
        have h' := mem_union_right X h
        rw [← he] at h'
        exact (mem_union.mp h').resolve_left (hmiss _ hz z h)
  have := split F i
  omega

lemma extend_empty (uc : IsUnionClosed F) (cap : Ceiling F) (hne : F.Nonempty)
    (he : ∅ ∉ F) : Strict (insert ∅ F) := by
  have hc := card_insert_of_notMem he
  refine ⟨?_,?_,?_⟩
  · intro h
    rw [h,card_singleton] at hc
    have := card_pos.mpr hne
    omega
  · intro X hx Y hy
    rcases mem_insert.mp hx with rfl|hx
    · simpa using hy
    rcases mem_insert.mp hy with rfl|hy
    · simpa using mem_insert_of_mem (b := (∅ : Finset α)) hx
    exact mem_insert_of_mem (uc _ hx _ hy)
  intro z
  have hz : rows (insert ∅ F) z = rows F z := by simp [rows,filter_insert]
  rw [hz]
  have := cap z
  omega

theorem avoid_majority (uc : IsUnionClosed F) (cap : Ceiling F)
    (minF : Minimal F) (mi : MinPoint F i) (hs : 2 * #(rows F i) < #F) :
    ∃ z, #(avoid F i) < 2 * #(rows (avoid F i) z) := by
  by_contra! hh
  let A := avoid F i
  let U := A.biUnion id
  let B := rows F i
  let C := B.image (fun X => X ∩ U)
  have hp : 0 < #B := card_pos.mpr mi.1
  have hsplit : #B + #A = #F := split F i
  have hr : Regular A := minF A (by omega) (avoid_closed uc i) hh
  have hc : #C = #B := card_image_of_injOn mi.faithful
  have huc : IsUnionClosed C := by
    intro X hx Y hy
    obtain ⟨V,hv,rfl⟩ := mem_image.mp hx
    obtain ⟨W,hw,rfl⟩ := mem_image.mp hy
    exact mem_image.mpr ⟨_,incident_closed uc i _ hv _ hw,union_inter_distrib_right _ _ _⟩
  have hcap : Ceiling C := by
    intro z
    by_cases hz : z ∈ U
    · have sub : rows C z ⊆ (rows B z).image (fun X => X ∩ U) := by
        intro X hx
        obtain ⟨hx,hzx⟩ := mem_filter.mp hx
        obtain ⟨V,hv,rfl⟩ := mem_image.mp hx
        exact mem_image.mpr ⟨V,mem_filter.mpr ⟨hv,(mem_inter.mp hzx).1⟩,rfl⟩
      have hh' := (card_le_card sub).trans card_image_le
      have he := hr z ((active_at A z).mp hz)
      have hs' : #(rows B z) + #(rows A z) = #(rows F z) := split_at F i z
      have := cap z
      omega
    have hz' : rows C z = ∅ := by
      apply eq_empty_of_forall_notMem
      intro X hx
      obtain ⟨hx,hzx⟩ := mem_filter.mp hx
      obtain ⟨_,_,rfl⟩ := mem_image.mp hx
      exact hz (mem_inter.mp hzx).2
    simp [hz']
  have hzero : ∅ ∉ C := no_empty_image uc hs
  have he := extend_empty huc hcap (card_pos.mp (by omega)) hzero
  have hcard := card_insert_of_notMem hzero
  change 2 * #B < #F at hs
  exact he.not_regular (by omega) (minF _ (by omega) he.2.1 (fun z => (he.2.2 z).le))

end FranklDescent
#print axioms FranklDescent.MinPoint.faithful
#print axioms FranklDescent.avoid_majority

/-
# A small joint column with many possible upper traces

Fix i and choose a point z whose frequency exceeds one half on the
rows avoiding i, maximizing its degree on the rows through i. Write
p for the degree of i and b for the joint degree. On the latter p
rows, z is in a maximal proper incidence column. The p−b rows missing
z are distinguished by the sets of their supersets among the b rows
containing z. The top row is in every such set.
-/

namespace FranklDescent
open Finset UnionClosed

variable {α : Type*} [DecidableEq α] {F : Finset (Finset α)} {i z : α}

def Heavy (F : Finset (Finset α)) (i z : α) : Prop :=
  #(avoid F i) < 2 * #(rows (avoid F i) z)

structure Partner (F : Finset (Finset α)) (i z : α) : Prop where
  heavy : Heavy F i z
  best : ∀ u, Heavy F i u → #(rows (rows F i) u) ≤ #(rows (rows F i) z)

lemma exists_partner (h : ∃ z, Heavy F i z) : ∃ z, Partner F i z := by
  classical
  let S := ((avoid F i).biUnion id).filter (Heavy F i)
  have hm (u) (hu : Heavy F i u) : u ∈ S := by
    refine mem_filter.mpr ⟨(active_at _ _).mpr (card_pos.mp ?_),hu⟩
    unfold Heavy at hu
    omega
  obtain ⟨v,hv⟩ := h
  obtain ⟨z,hz,hmax⟩ := exists_max_image S (fun u => #(rows (rows F i) u)) ⟨v,hm v hv⟩
  exact ⟨z,(mem_filter.mp hz).2,fun u hu => hmax u (hm u hu)⟩

lemma Partner.joint_small (h : Partner F i z) (cap : Ceiling F) :
    2 * #(rows (rows F i) z) < #(rows F i) := by
  have h1 := split F i
  have h2 := split_at F i z
  have h3 := cap z
  have h4 := h.heavy
  unfold Heavy at h4
  omega

lemma Partner.joint_nonempty (h : Partner F i z) (uc : IsUnionClosed F)
    (hi : (rows F i).Nonempty) : (rows (rows F i) z).Nonempty := by
  have hh := h.heavy
  unfold Heavy at hh
  obtain ⟨X,hx⟩ := hi
  obtain ⟨Y,hy⟩ := card_pos.mp (by omega : 0 < #(rows (avoid F i) z))
  obtain ⟨hx,hix⟩ := mem_filter.mp hx
  obtain ⟨hy,hzy⟩ := mem_filter.mp hy
  exact ⟨X ∪ Y,mem_filter.mpr ⟨mem_filter.mpr
    ⟨uc _ hx _ (mem_filter.mp hy).1,mem_union_left _ hix⟩,mem_union_right _ hzy⟩⟩

lemma Partner.maximal (h : Partner F i z) (uc : IsUnionClosed F) {u : α}
    (hs : rows (rows F i) z ⊆ rows (rows F i) u) {Y : Finset α}
    (hy : Y ∈ rows F i) (huy : u ∉ Y) : rows (rows F i) u ⊆ rows (rows F i) z := by
  have ha : rows (avoid F i) z ⊆ rows (avoid F i) u := by
    intro X hx
    obtain ⟨hx,hzx⟩ := mem_filter.mp hx
    have hh : Y ∪ X ∈ rows (rows F i) z :=
      mem_filter.mpr ⟨mem_filter.mpr
        ⟨uc _ (mem_filter.mp hy).1 _ (mem_filter.mp hx).1,mem_union_left _ (mem_filter.mp hy).2⟩,
        mem_union_right _ hzx⟩
    exact mem_filter.mpr ⟨hx,(mem_union.mp (mem_filter.mp (hs hh)).2).resolve_left huy⟩
  have hu : Heavy F i u := by
    have hz := h.heavy
    have := card_le_card ha
    unfold Heavy at hz ⊢
    omega
  exact (eq_of_subset_of_card_le hs (h.best u hu)).symm.subset

lemma Partner.recover (h : Partner F i z) (uc : IsUnionClosed F)
    {X Y : Finset α} (hx : X ∈ avoid (rows F i) z) (hy : Y ∈ avoid (rows F i) z)
    (he : ∀ W ∈ rows (rows F i) z, Y ⊆ W → X ⊆ W) : X ⊆ Y := by
  intro u hux
  by_contra huy
  obtain ⟨hx,hzx⟩ := mem_filter.mp hx
  obtain ⟨hy,_⟩ := mem_filter.mp hy
  have hs : rows (rows F i) z ⊆ rows (rows F i) u := by
    intro W hw
    obtain ⟨hw,hzw⟩ := mem_filter.mp hw
    have hh := he (Y ∪ W) (mem_filter.mpr
      ⟨incident_closed uc i _ hy _ hw,mem_union_right _ hzw⟩) subset_union_left
    exact mem_filter.mpr ⟨hw,(mem_union.mp (hh hux)).resolve_left huy⟩
  exact hzx (mem_filter.mp (h.maximal uc hs hy huy (mem_filter.mpr ⟨hx,hux⟩))).2

theorem Partner.trace_bound (h : Partner F i z) (uc : IsUnionClosed F)
    (hi : (rows F i).Nonempty) :
    #(avoid (rows F i) z) ≤ 2 ^ (#(rows (rows F i) z) - 1) := by
  let C := rows (rows F i) z
  let D := avoid (rows F i) z
  obtain ⟨T,ht,hmax⟩ := top_exists uc (card_pos.mp (by
    have := card_pos.mpr hi
    have := split F i
    omega))
  obtain ⟨V,hv⟩ := h.joint_nonempty uc hi
  obtain ⟨hv,hzv⟩ := mem_filter.mp hv
  obtain ⟨hv,hiv⟩ := mem_filter.mp hv
  have ht' : T ∈ C := mem_filter.mpr
    ⟨mem_filter.mpr ⟨ht,hmax V hv hiv⟩,hmax V hv hzv⟩
  let code (X : Finset α) := (C.erase T).filter (X ⊆ ·)
  have hsub {X Y : Finset α} (hx : X ∈ D) (hy : Y ∈ D) (he : code X = code Y) : X ⊆ Y := by
    apply h.recover uc hx hy
    intro W hw hyw
    by_cases hh : W = T
    · subst W
      exact hmax X (mem_filter.mp (mem_filter.mp hx).1).1
    have hm : W ∈ code Y := mem_filter.mpr ⟨mem_erase.mpr ⟨hh,hw⟩,hyw⟩
    rw [← he] at hm
    exact (mem_filter.mp hm).2
  have hc : #D ≤ #((C.erase T).powerset) := card_le_card_of_injOn code
    (fun _ _ => mem_powerset.mpr (filter_subset _ _))
    (fun _ hx _ hy he => Subset.antisymm (hsub hx hy he) (hsub hy hx he.symm))
  rw [card_powerset,card_erase_of_mem ht'] at hc
  exact hc

theorem Partner.no_least (h : Partner F i z) (uc : IsUnionClosed F)
    (cap : Ceiling F) {W : Finset α} (hw : W ∈ rows (rows F i) z)
    (least : ∀ V ∈ rows (rows F i) z, W ⊆ V) : False := by
  let C := rows (rows F i) z
  let D := avoid (rows F i) z
  have hs {X Y : Finset α} (hx : X ∈ D) (hy : Y ∈ D) (he : X ∪ W = Y ∪ W) :
      X ⊆ Y := by
    apply h.recover uc hx hy
    intro V hv hyv
    apply Subset.trans (subset_union_left (s₂ := W))
    rw [he]
    exact union_subset hyv (least _ hv)
  have hh : #D ≤ #C := by
    apply card_le_card_of_injOn (fun X => X ∪ W)
    · intro X hx
      exact mem_filter.mpr ⟨incident_closed uc i _ (mem_filter.mp hx).1 _
        (mem_filter.mp hw).1,mem_union_right _ (mem_filter.mp hw).2⟩
    · intro X hx Y hy he
      exact Subset.antisymm (hs hx hy he) (hs hy hx he.symm)
  have hc : #C + #D = #(rows F i) := split _ _
  have hlt : 2 * #C < #(rows F i) := h.joint_small cap
  omega

theorem Partner.counts (h : Partner F i z) (uc : IsUnionClosed F)
    (cap : Ceiling F) (hi : (rows F i).Nonempty) :
    3 ≤ #(rows (rows F i) z) ∧ 7 ≤ #(rows F i) := by
  have hh := h.trace_bound uc hi
  have h1 := split (rows F i) z
  have h2 := h.joint_small cap
  have h3 := card_pos.mpr (h.joint_nonempty uc hi)
  have h4 : 3 ≤ #(rows (rows F i) z) := by
    by_contra! hn
    by_cases hz : #(rows (rows F i) z) = 1
    · rw [hz,Nat.sub_self,pow_zero] at hh
      omega
    have h : #(rows (rows F i) z) - 1 ≤ 1 := by omega
    have he := Nat.pow_le_pow_right (by norm_num : 0 < 2) h
    norm_num at he
    omega
  omega

end FranklDescent
#print axioms FranklDescent.Partner.maximal
#print axioms FranklDescent.Partner.trace_bound
#print axioms FranklDescent.Partner.no_least
#print axioms FranklDescent.Partner.counts

/-
# Saturation of the trace encoding at p=7

There are three joint rows, two of which lie below the top. The four
other rows through i have all possible codes on this pair. This gives
a least incident row. Moreover, any point with degree at most three on the
incident rows is absent from all four rows in the encoding domain.
-/

namespace FranklDescent
open Finset UnionClosed

variable {α : Type*} [DecidableEq α] {F : Finset (Finset α)} {i z : α}

private lemma card_two_lower {S : Finset (Finset α)} {X Y : Finset α}
    (hx : X ∈ S) (hy : Y ∈ S) (hne : X ≠ Y) : 2 ≤ #S := by
  have hs : {X,Y} ⊆ S := by
    intro Z hz
    rcases mem_insert.mp hz with rfl|h
    · exact hx
    rwa [mem_singleton.mp h]
  simpa [hne] using card_le_card hs

theorem Partner.saturated (h : Partner F i z) (uc : IsUnionClosed F) (cap : Ceiling F)
    (hp : #(rows F i) = 7) :
    (∃ X ∈ rows F i, ∀ Y ∈ rows F i, X ⊆ Y) ∧
      ∀ u, #(rows (rows F i) u) ≤ 3 → rows F u ⊆ rows F z := by
  let B := rows F i
  let C := rows B z
  let D := avoid B z
  have hi : B.Nonempty := card_pos.mp (by unfold B; omega)
  have huc := incident_closed uc i
  have h1 : 3 ≤ #C := (h.counts uc cap hi).1
  have h2 : 2 * #C < 7 := hp ▸ h.joint_small cap
  have hc : #C = 3 := by omega
  have hd : #D = 4 := by
    have hsum : #C + #D = 7 := by rw [← hp]; exact split B z
    omega
  obtain ⟨T,ht,hmax⟩ := top_exists huc hi
  obtain ⟨W,hw⟩ := h.joint_nonempty uc hi
  obtain ⟨hw,hzw⟩ := mem_filter.mp hw
  have hT : T ∈ C := mem_filter.mpr ⟨ht,hmax W hw hzw⟩
  let S := C.erase T
  have hs : #S = 2 := by unfold S; rw [card_erase_of_mem hT,hc]
  let code (X : Finset α) := S.filter (X ⊆ ·)
  have horder {X Y : Finset α} (hx : X ∈ D) (hy : Y ∈ D) (he : code Y ⊆ code X) :
      X ⊆ Y := by
    apply h.recover uc hx hy
    intro V hv hyv
    by_cases hh : V = T
    · subst V
      exact hmax X (mem_filter.mp hx).1
    exact (mem_filter.mp (he (mem_filter.mpr ⟨mem_erase.mpr ⟨hh,hv⟩,hyv⟩))).2
  have hinj : Set.InjOn code D := by
    intro X hx Y hy he
    exact Subset.antisymm (horder hx hy he.ge) (horder hy hx he.le)
  have hfull : D.image code = S.powerset := by
    apply eq_of_subset_of_card_le
    · intro U hu
      obtain ⟨X,_,rfl⟩ := mem_image.mp hu
      exact mem_powerset.mpr (filter_subset _ _)
    rw [card_image_of_injOn hinj,card_powerset,hs,hd]
    norm_num
  have hit (U) (hu : U ⊆ S) : ∃ X ∈ D, code X = U := by
    apply mem_image.mp
    rw [hfull]
    exact mem_powerset.mpr hu
  constructor
  · obtain ⟨X,hx,he⟩ := hit S Subset.rfl
    refine ⟨X,(mem_filter.mp hx).1,?_⟩
    intro Y hy
    by_cases hzy : z ∈ Y
    · by_cases hyt : Y = T
      · subst Y
        exact hmax _ (mem_filter.mp hx).1
      have hm : Y ∈ code X := by
        rw [he]
        exact mem_erase.mpr ⟨hyt,mem_filter.mpr ⟨hy,hzy⟩⟩
      exact (mem_filter.mp hm).2
    exact horder hx (mem_filter.mpr ⟨hy,hzy⟩) (by rw [he]; exact filter_subset _ _)
  intro u hu
  change #(rows B u) ≤ 3 at hu
  have low (X) (hx : X ∈ D) (hne : (code X).Nonempty) : u ∉ X := by
    intro hux
    have hcode := nonempty_iff_ne_empty.mp hne
    obtain ⟨V,hv⟩ := hne
    obtain ⟨hv,hxv⟩ := mem_filter.mp hv
    obtain ⟨hvt,hv⟩ := mem_erase.mp hv
    have huv := hxv hux
    obtain ⟨Y,hy,he⟩ := hit ∅ (empty_subset _)
    have hxy : X ⊆ Y := horder hx hy (by rw [he]; exact empty_subset _)
    have hn : X ≠ Y := by
      intro h'
      rw [← h'] at he
      exact hcode he
    have hj : 2 ≤ #(rows C u) := card_two_lower
      (mem_filter.mpr ⟨hv,huv⟩) (mem_filter.mpr ⟨hT,hmax _ (mem_filter.mp hv).1 huv⟩) hvt
    have hk : 2 ≤ #(rows D u) := card_two_lower
      (mem_filter.mpr ⟨hx,hux⟩) (mem_filter.mpr ⟨hy,hxy hux⟩) hn
    have hsplit : #(rows C u) + #(rows D u) = #(rows B u) := split_at B z u
    omega
  obtain ⟨U,V,huv,he⟩ := card_eq_two.mp hs
  obtain ⟨X,hx,hx'⟩ := hit {U} (by simp [he])
  obtain ⟨Y,hy,hy'⟩ := hit {V} (by simp [he])
  have hxy : X ∪ Y ∈ D := avoid_closed huc z _ hx _ hy
  have hsub (Z) (hz : Z ∈ D) : Z ⊆ X ∪ Y := by
    apply horder hz hxy
    intro R hr
    obtain ⟨hr,hxy'⟩ := mem_filter.mp hr
    have h1' : R ∈ code X := mem_filter.mpr ⟨hr,Subset.trans subset_union_left hxy'⟩
    have h2' : R ∈ code Y := mem_filter.mpr ⟨hr,Subset.trans subset_union_right hxy'⟩
    rw [hx',mem_singleton] at h1'
    rw [hy',mem_singleton] at h2'
    exact False.elim (huv (h1'.symm.trans h2'))
  intro Z hz
  obtain ⟨hz,huz⟩ := mem_filter.mp hz
  refine mem_filter.mpr ⟨hz,?_⟩
  by_contra hzz
  have hh : X ∪ Z ∈ D := mem_filter.mpr
    ⟨mem_filter.mpr ⟨uc _ (mem_filter.mp (mem_filter.mp hx).1).1 _ hz,
      mem_union_left _ (mem_filter.mp (mem_filter.mp hx).1).2⟩,
      fun h => (mem_union.mp h).elim (mem_filter.mp hx).2 hzz⟩
  have huxy := hsub _ hh (mem_union_right _ huz)
  exact (mem_union.mp huxy).elim (low X hx (by simp [hx'])) (low Y hy (by simp [hy']))

end FranklDescent
#print axioms FranklDescent.Partner.saturated

/-
# Eliminating saturation and bounding the least positive degree

At p = 7 every majority in the avoiding part is supported inside
the same column, whose excess is exactly one. Removing a smallest
row of this column gives a regular subfamily. It must avoid all
points of the least incident row, contradicting the cardinality
comparison obtained by taking unions with that row.
-/

namespace FranklDescent
open Finset UnionClosed

variable {α : Type*} [DecidableEq α] {F : Finset (Finset α)} {i z : α}

theorem Partner.exclude_seven (h : Partner F i z) (uc : IsUnionClosed F)
    (cap : Ceiling F) (sm : SmallerRegular F)
    (hs : 2 * #(rows F i) < #F) (hp : #(rows F i) = 7) : False := by
  let A := avoid F i
  let B := rows F i
  have hsp : #B + #A = #F := split F i
  change #B = 7 at hp
  change 2 * #B < #F at hs
  have hi : B.Nonempty := card_pos.mp (by omega)
  have hj : #(rows B z) = 3 := by
    have h1 : 3 ≤ #(rows B z) := (h.counts uc cap hi).1
    have h2 : 2 * #(rows B z) < #B := h.joint_small cap
    omega
  have hq : 2 * #(rows A z) = #A + 1 := by
    have h1 : #(rows B z) + #(rows A z) = #(rows F z) := split_at F i z
    have h2 : #A < 2 * #(rows A z) := h.heavy
    have h3 := cap z
    omega
  obtain ⟨⟨X,hx,hmin⟩,hdom⟩ := h.saturated uc cap hp
  obtain ⟨M,hM,huc⟩ := erase_min (avoid_closed uc i)
    (show (rows A z).Nonempty from card_pos.mp (by omega))
  change M ∈ rows A z at hM
  let G := A.erase M
  have hsub : G ⊆ A := erase_subset _ _
  have hF : G ⊆ F := hsub.trans (filter_subset _ _)
  have hc : #G + 1 = #A := card_erase_add_one (mem_filter.mp hM).1
  have hcap : Ceiling G := by
    have hz : 2 * #(rows G z) ≤ #G := by
      have hz' : rows G z ⊆ (rows A z).erase M := by
        intro Y hy
        obtain ⟨hy,hzy⟩ := mem_filter.mp hy
        exact mem_erase.mpr ⟨(mem_erase.mp hy).1,mem_filter.mpr ⟨hsub hy,hzy⟩⟩
      have h1 := card_le_card hz'
      have h2 := card_erase_add_one hM
      omega
    intro u
    by_cases hu : Heavy F i u
    · have hsmall : #(rows B u) ≤ 3 := (h.best u hu).trans hj.le
      have hsub' : rows G u ⊆ rows G z := by
        intro Y hy
        obtain ⟨hy,huy⟩ := mem_filter.mp hy
        exact mem_filter.mpr ⟨hy,(mem_filter.mp
          (hdom u hsmall (mem_filter.mpr ⟨hF hy,huy⟩))).2⟩
      have := card_le_card hsub'
      omega
    · change ¬#A < 2 * #(rows A u) at hu
      have hsub' : rows G u ⊆ rows A u := by
        intro Y hy
        obtain ⟨hy,huy⟩ := mem_filter.mp hy
        exact mem_filter.mpr ⟨hsub hy,huy⟩
      have := card_le_card hsub'
      omega
  have hr : Regular G := sm G hF (by omega) huc hcap
  have hd (Y) (hy : Y ∈ G) (u) (huy : u ∈ Y) : u ∉ X := by
    intro hux
    have he : rows B u = B := filter_eq_self.mpr fun V hv => hmin V hv hux
    have hsu : rows G u ⊆ rows A u := by
      intro V hv
      obtain ⟨hv,huv⟩ := mem_filter.mp hv
      exact mem_filter.mpr ⟨hsub hv,huv⟩
    have hh : #(rows B u) + #(rows A u) = #(rows F u) := split_at F i u
    rw [he] at hh
    have hcount := hr u ⟨Y,mem_filter.mpr ⟨hy,huy⟩⟩
    have he' := card_le_card hsu
    have hmax := cap u
    omega
  have hsize : #G ≤ #B := by
    apply card_le_card_of_injOn (fun Y => X ∪ Y)
    · intro Y hy
      exact mem_filter.mpr ⟨uc _ (mem_filter.mp hx).1 _ (hF hy),
        mem_union_left _ (mem_filter.mp hx).2⟩
    · intro Y hy Z hz he
      change X ∪ Y = X ∪ Z at he
      ext u
      constructor
      · intro huy
        have hu := mem_union_right X huy
        rw [he] at hu
        exact (mem_union.mp hu).resolve_left (hd Y hy u huy)
      · intro huz
        have hu := mem_union_right X huz
        rw [← he] at hu
        exact (mem_union.mp hu).resolve_left (hd Z hz u huz)
  omega

theorem Partner.lower_nine (h : Partner F i z) (uc : IsUnionClosed F)
    (cap : Ceiling F) (sm : SmallerRegular F) (hs : 2 * #(rows F i) < #F)
    (hi : (rows F i).Nonempty) :
    4 ≤ #(rows (rows F i) z) ∧ 9 ≤ #(rows F i) := by
  have h1 := h.joint_small cap
  have h2 := h.counts uc cap hi
  have h3 := h.trace_bound uc hi
  have h4 := split (rows F i) z
  have hn := h.exclude_seven uc cap sm hs
  have hh : 4 ≤ #(rows (rows F i) z) := by
    by_contra! hx
    have he : #(rows (rows F i) z) = 3 := by omega
    rw [he] at h3
    norm_num at h3
    apply hn
    omega
  omega

theorem min_degree_nine (uc : IsUnionClosed F) (cap : Ceiling F)
    (irr : ¬Regular F) (minF : Minimal F) {u : α} (hu : (rows F u).Nonempty) :
    9 ≤ #(rows F u) := by
  obtain ⟨i,mi,hs⟩ := not_regular_point cap irr
  obtain ⟨z,hz⟩ := exists_partner (i := i) (avoid_majority uc cap minF mi hs)
  exact (hz.lower_nine uc cap minF.smaller hs mi.1).2.trans (mi.2 _ hu)

end FranklDescent
#print axioms FranklDescent.Partner.exclude_seven
#print axioms FranklDescent.Partner.lower_nine
#print axioms FranklDescent.min_degree_nine

/-
# Necessary conditions for a violation of the half conjecture

The reduced family uses the same ground type. It is allowed to have
points at exactly half, but at least one used point is strictly below
half. The existence statement is one-way. Ruling out all of these reduced
families would establish Frankl's conjecture.
-/

namespace FranklDescent
open Finset UnionClosed

variable {α : Type*} [DecidableEq α] {F : Finset (Finset α)}

theorem minimal_exists (uc : IsUnionClosed F) (cap : Ceiling F) (irr : ¬Regular F) :
    ∃ G : Finset (Finset α), #G ≤ #F ∧ IsUnionClosed G ∧ Ceiling G ∧ ¬Regular G ∧ Minimal G := by
  classical
  let P (m : ℕ) := ∃ G : Finset (Finset α), #G = m ∧ IsUnionClosed G ∧ Ceiling G ∧ ¬Regular G
  have hp : P #F := ⟨F,rfl,uc,cap,irr⟩
  have hex : ∃ m, P m := ⟨_,hp⟩
  obtain ⟨G,hg,hu,hc,hn⟩ := Nat.find_spec hex
  refine ⟨G,hg.le.trans (Nat.find_min' hex hp),hu,hc,hn,?_⟩
  intro B hb huc hcap
  by_contra hr
  exact Nat.find_min hex (hb.trans_eq hg) ⟨B,rfl,huc,hcap,hr⟩

structure Reduced (F : Finset (Finset α)) (i z : α) : Prop where
  closed : IsUnionClosed F
  ceiling : Ceiling F
  minimal : Minimal F
  point : MinPoint F i
  below : 2 * #(rows F i) < #F
  size : 20 ≤ #F
  least : 9 ≤ #(rows F i)
  branching : ¬ChainAt F i
  partner : Partner F i z
  joint : 4 ≤ #(rows (rows F i) z)
  minority : 2 * #(rows (rows F i) z) < #(rows F i)
  trace : #(avoid (rows F i) z) ≤ 2 ^ (#(rows (rows F i) z) - 1)
  noLeast : ¬∃ W ∈ rows (rows F i) z, ∀ V ∈ rows (rows F i) z, W ⊆ V
  violation : ∀ j, (rows F j).Nonempty → rows F i ≠ rows F j →
    ∃ u, #(agree F i j) < 2 * #(rows (agree F i j) u)
  separation : ∀ u v, (rows F u).Nonempty → (rows F v).Nonempty →
    0 < gap F u v → gap F v u ≤ gap F u v →
    3 ≤ gap F u v ∧ (0 < gap F v u → 5 ≤ gap F u v + gap F v u)

theorem reduce_ceiling (uc : IsUnionClosed F) (cap : Ceiling F) (irr : ¬Regular F) :
    ∃ G : Finset (Finset α), #G ≤ #F ∧ ∃ i z, Reduced G i z := by
  obtain ⟨G,hg,hu,hc,hn,hm⟩ := minimal_exists uc cap irr
  obtain ⟨i,mi,hi⟩ := not_regular_point hc hn
  obtain ⟨z,hz⟩ := exists_partner (i := i) (avoid_majority hu hc hm mi hi)
  obtain ⟨hb,hp⟩ := hz.lower_nine hu hc hm.smaller hi mi.1
  have hs : 20 ≤ #G := by
    have h1 := split G i
    have h2 := split_at G i z
    have h3 := hc z
    have h4 := hz.heavy
    unfold Heavy at h4
    omega
  refine ⟨G,hg,i,z,hu,hc,hm,mi,hi,hs,hp,
    no_strict_chain hu hc hm.smaller hi (by omega),hz,hb,hz.joint_small hc,
    hz.trace_bound hu mi.1,?_,?_,?_⟩
  · rintro ⟨W,hw,hmin⟩
    exact hz.no_least hu hc hw hmin
  · exact fun _ hj he => agreement_violation hu hc hm.smaller mi.1 hj hi he
  exact fun _ _ => gap_restriction hu hc (by omega) hm.smaller

theorem reduce_failure [Nonempty α] (hne : F ≠ {∅}) (uc : IsUnionClosed F)
    (fail : ¬∃ i, (1 / 2 : ℚ) * #F ≤ #{X ∈ F | i ∈ X}) :
    ∃ G : Finset (Finset α), #G ≤ #F ∧ ∃ i z, Reduced G i z := by
  push Not at fail
  have hh (i : α) : 2 * #(rows F i) < #F := by
    have hq : 2 * (#(rows F i) : ℚ) < #F := by unfold rows; linarith [fail i]
    exact_mod_cast hq
  apply reduce_ceiling uc (fun i => (hh i).le)
  intro hr
  have hs : F ⊆ {∅} := by
    intro X hx
    apply mem_singleton.mpr
    apply eq_empty_of_forall_notMem
    intro i hi
    exact (hh i).ne (hr i ⟨X,mem_filter.mpr ⟨hx,hi⟩⟩)
  obtain ⟨i⟩ := ‹Nonempty α›
  have hpos : 0 < #F := (Nat.zero_le _).trans_lt (hh i)
  exact hne (eq_of_subset_of_card_le hs (by rw [card_singleton]; omega))

theorem small_family [Nonempty α] (hne : F ≠ {∅}) (uc : IsUnionClosed F)
    (hsize : #F ≤ 19) : ∃ i, (1 / 2 : ℚ) * #F ≤ #{X ∈ F | i ∈ X} := by
  by_contra h
  obtain ⟨G,hg,_,_,hr⟩ := reduce_failure hne uc h
  exact (not_lt_of_ge hr.size) (hg.trans_lt (by omega))

end FranklDescent
#print axioms FranklDescent.minimal_exists
#print axioms FranklDescent.reduce_ceiling
#print axioms FranklDescent.reduce_failure
#print axioms FranklDescent.small_family
