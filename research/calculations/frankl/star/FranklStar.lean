import FranklDescent

/-!
# Joint rows through two half-columns of a union-closed family

Lean research on Frankl's union-closed sets conjecture.
Author: OpenAI GPT-6, December 2026. See README.md for the scope.
-/

/-
# A count for two separating blocks

Let D and E be two families of distinct sets. Suppose no pair of
distinct points can be simultaneously absent in a row on each side.
If the two degrees at any point occurring on both sides add up to at
most the smaller block size, then their sum is at least this size
minus one at any such point. The bound below actually needs the upper
hypothesis only on the points that mediate the comparison.
-/

namespace FranklDescent
open Finset UnionClosed

variable {α : Type*} [DecidableEq α] {U : Finset α} {D E : Finset (Finset α)} {u v : α}

/-- No pair of distinct points of U can be omitted on both sides. -/
def Cross (U : Finset α) (D E : Finset (Finset α)) : Prop :=
  ∀ u ∈ U, ∀ v ∈ U, u ≠ v →
    ∀ Y ∈ E, u ∉ Y → v ∉ Y → ∀ X ∈ D, u ∉ X → v ∈ X

/-- Sum of the appearances of v on the two sides. -/
def Balanced (D E : Finset (Finset α)) : Prop :=
  ∀ v ∈ E.biUnion id, v ∈ D.biUnion id → #(rows D v) + #(rows E v) ≤ #D

/-- Rows avoiding u, except possibly one, meet the distinguishing set L. -/
lemma sparse_count {L : Finset α}
    (hl : ∀ v ∈ E.biUnion id, v ≠ u → (avoid (avoid E u) v).Nonempty → v ∈ L) :
    #(avoid E u) ≤ 1 + ∑ v ∈ L, #(rows E v) := by
  let R := L.biUnion (rows E)
  have hs : #(avoid E u \ R) ≤ 1 := by
    apply card_le_one.mpr
    intro X hx Y hy
    have sub (A B : Finset α) (ha : A ∈ avoid E u \ R) (hb : B ∈ avoid E u \ R) :
        A ⊆ B := by
      obtain ⟨ha,hna⟩ := mem_sdiff.mp ha
      intro v hva
      by_contra hvb
      have hv := hl v (mem_biUnion.mpr ⟨A,(mem_filter.mp ha).1,hva⟩)
        (by rintro rfl; exact (mem_filter.mp ha).2 hva)
        ⟨B,mem_filter.mpr ⟨(mem_sdiff.mp hb).1,hvb⟩⟩
      exact hna (mem_biUnion.mpr ⟨v,hv,mem_filter.mpr ⟨(mem_filter.mp ha).1,hva⟩⟩)
    exact Subset.antisymm (sub X Y hx hy) (sub Y X hy hx)
  have hr : #R ≤ ∑ v ∈ L, #(rows E v) := card_biUnion_le
  have hh := card_le_card (show avoid E u ⊆ (avoid E u \ R) ∪ R from by
    intro X hx
    by_cases h : X ∈ R
    · exact mem_union_right _ h
    exact mem_union_left _ (mem_sdiff.mpr ⟨hx,h⟩))
  exact hh.trans ((card_union_le _ _).trans (Nat.add_le_add hs hr))

lemma scarce_joint (E : Finset (Finset α)) (v w : α)
    (h : #(rows E v) + #(rows E w) < #E) :
    ∃ Y ∈ E, v ∉ Y ∧ w ∉ Y := by
  by_contra! hn
  have hs : avoid E v ⊆ rows E w := by
    intro Y hy
    obtain ⟨hy,hv⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨hy,hn Y hy hv⟩
  have := card_le_card hs
  have := split E v
  omega

theorem cross_count (cross : Cross U D E) (cap : Balanced D E)
    (sub : E.biUnion id ⊆ U) (hu : u ∈ U) (hd : 2 * #(rows D u) < min #D #E) :
    #E ≤ 1 + #(rows D u) + #(rows E u) := by
  classical
  let L := ((E.biUnion id).erase u).filter fun v => (avoid (avoid E u) v).Nonempty
  have low : #(avoid E u) ≤ 1 + ∑ v ∈ L, #(rows E v) :=
    sparse_count (fun _ hv hn h => mem_filter.mpr ⟨mem_erase.mpr ⟨hn,hv⟩,h⟩)
  have force (v : α) (hv : v ∈ L) : avoid D v ⊆ rows D u := by
    obtain ⟨hv,⟨Y,hy⟩⟩ := mem_filter.mp hv
    obtain ⟨hn,hv⟩ := mem_erase.mp hv
    obtain ⟨hy,hvy⟩ := mem_filter.mp hy
    obtain ⟨hy,huy⟩ := mem_filter.mp hy
    intro X hx
    obtain ⟨hx,hvx⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hx,cross v (sub hv) u hu hn Y hy hvy huy X hx hvx⟩
  have minor (v : α) (hv : v ∈ L) : #(rows E v) ≤ #(avoid D v) := by
    have h1 := card_le_card (force v hv)
    have h2 := split D v
    have h3 := cap v (mem_erase.mp (mem_filter.mp hv).1).2
      ((active_at D v).mpr (card_pos.mp (by omega)))
    omega
  have dis : (L : Set α).PairwiseDisjoint (avoid D) := by
    intro v hv w hw hne
    have h1 := (minor v hv).trans (card_le_card (force v hv))
    have h2 := (minor w hw).trans (card_le_card (force w hw))
    obtain ⟨Y,hy,hvy,hwy⟩ := scarce_joint E v w (by omega)
    apply disjoint_left.mpr
    intro X hx hx'
    obtain ⟨hx,hvx⟩ := mem_filter.mp hx
    exact (mem_filter.mp hx').2 (cross v (sub (mem_erase.mp (mem_filter.mp hv).1).2) w
      (sub (mem_erase.mp (mem_filter.mp hw).1).2) hne Y hy hvy hwy X hx hvx)
  have up : (∑ v ∈ L, #(rows E v)) ≤ #(rows D u) := by
    apply (sum_le_sum minor).trans
    rw [← card_biUnion dis]
    apply card_le_card
    intro X hx
    obtain ⟨v,hv,hx⟩ := mem_biUnion.mp hx
    exact force v hv hx
  have he := split E u
  omega

end FranklDescent
#print axioms FranklDescent.cross_count

/-
# Opposite cells of a two-point split

After removing their respective tops, the two one-point cells
satisfy the hypotheses of the preceding cross count. This forces
every degree in the neither cell A to be at most one.
-/

namespace FranklDescent
open Finset UnionClosed

variable {α : Type*} [DecidableEq α] {U : Finset α} {A C D E : Finset (Finset α)}
  {u : α} {T : Finset α}

structure Square (U : Finset α) (A D E : Finset (Finset α)) : Prop where
  left : D.biUnion id ⊆ U
  right : E.biUnion id ⊆ U
  base : A.biUnion id ⊆ U
  cross : Cross U D E
  cap : ∀ u, (u ∈ D.biUnion id ∧ u ∈ E.biUnion id) ∨ (rows A u).Nonempty →
    #(rows D u) + #(rows E u) + #(rows A u) ≤ min #D #E

lemma Square.flip (q : Square U A D E) : Square U A E D := by
  refine ⟨q.right,q.left,q.base,?_,?_⟩
  · intro u hu v hv hn X hx hux hvx Y hy huy
    by_contra h
    exact hvx (q.cross u hu v hv hn Y hy huy h X hx hux)
  intro u hu
  have h := q.cap u (by tauto)
  omega

lemma Square.balanced (q : Square U A D E) : Balanced D E := by
  intro v hv hv'
  have h := q.cap v (.inl ⟨hv',hv⟩)
  omega

theorem Square.sparse_degree (q : Square U A D E) (u : α) :
    #(rows A u) ≤ 1 := by
  by_contra! h
  have hu : (rows A u).Nonempty := card_pos.mp (by omega)
  have hU := q.base ((active_at A u).mpr hu)
  have hc := q.cap u (.inr hu)
  by_cases hh : 2 * #(rows D u) < min #D #E
  · have := cross_count q.cross q.balanced q.right hU hh
    omega
  have := cross_count q.flip.cross q.flip.balanced q.left hU (by omega)
  omega

lemma tiny_of_sparse_degree (uc : IsUnionClosed A) (h : ∀ u, #(rows A u) ≤ 1) :
    #A ≤ 2 := by
  by_cases ha : A.Nonempty
  · obtain ⟨T,ht,hmax⟩ := top_exists uc ha
    have sub : A ⊆ {T, ∅} := by
      intro X hx
      by_cases he : X = ∅
      · simp [he]
      obtain ⟨u,hu⟩ := nonempty_iff_ne_empty.mpr he
      have eq : X = T := card_le_one.mp (h u) X (mem_filter.mpr ⟨hx,hu⟩)
        T (mem_filter.mpr ⟨ht,hmax X hx hu⟩)
      exact mem_insert.mpr (.inl eq)
    exact (card_le_card sub).trans (card_le_two)
  have : #A = 0 := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp ha)
  omega

/-- Every row omits at most one of the ambient coordinates. -/
def SparseJoint (U : Finset α) (C : Finset (Finset α)) : Prop :=
  ∀ X ∈ C, ∀ u ∈ U, u ∉ X → ∀ v ∈ U, v ∉ X → u = v

lemma SparseJoint.high (h : SparseJoint U C) (sub : C.biUnion id ⊆ U)
    (hu : u ∈ U) : #C ≤ #(rows C u) + 1 := by
  have hs : #(avoid C u) ≤ 1 := by
    apply card_le_one.mpr
    intro X hx Y hy
    have forced (W : Finset α) (hw : W ∈ avoid C u)
        (Z : Finset α) (hz : Z ∈ avoid C u) : W ⊆ Z := by
      obtain ⟨hw,huw⟩ := mem_filter.mp hw
      obtain ⟨hz,huz⟩ := mem_filter.mp hz
      intro v hv
      by_contra hvz
      have eq := h Z hz u hu huz v (sub (mem_biUnion.mpr ⟨W,hw,hv⟩)) hvz
      exact huw (eq ▸ hv)
    exact Subset.antisymm (forced X hx Y hy) (forced Y hy X hx)
  have := split C u
  omega

lemma top_degree (ht : T ∈ D) (hu : u ∈ T) :
    #(rows D u) = #(rows (D.erase T) u) + 1 := by
  have he : rows (D.erase T) u = (rows D u).erase T := by
    ext X
    simp only [rows,mem_filter,mem_erase]
    tauto
  rw [he,card_erase_add_one (show T ∈ rows D u from mem_filter.mpr ⟨ht,hu⟩)]

lemma top_support (ht : ∀ X ∈ D, X ⊆ T) : (D.erase T).biUnion id ⊆ T := by
  intro u hu
  obtain ⟨X,hx,hu⟩ := mem_biUnion.mp hu
  exact ht X (mem_erase.mp hx).2 hu

lemma square_of_sparse {V : Finset α} (sparse : SparseJoint U C)
    (sub : C.biUnion id ⊆ U) (ht : T ∈ D) (hv : V ∈ E)
    (hmt : ∀ X ∈ D, X ⊆ T) (hmv : ∀ X ∈ E, X ⊆ V)
    (htu : T ⊆ U) (hvu : V ⊆ U)
    (hat : A.biUnion id ⊆ T) (hav : A.biUnion id ⊆ V)
    (mix : ∀ X ∈ D, ∀ Y ∈ E, X ∪ Y ∈ C)
    (cap : ∀ u ∈ T, u ∈ V → #(rows D u) + #(rows E u) + #(rows A u) + #(rows C u) ≤
      min (#D + #C) (#E + #C)) :
    Square U A (D.erase T) (E.erase V) := by
  have ht' := top_support hmt
  have hv' := top_support hmv
  have hde := card_erase_add_one ht
  have hev := card_erase_add_one hv
  refine ⟨ht'.trans htu,hv'.trans hvu,hat.trans htu,?_,?_⟩
  · intro u hu v hw hn Y hy huy hwy X hx hux
    by_contra hwx
    exact hn (sparse _ (mix X (mem_erase.mp hx).2 Y (mem_erase.mp hy).2) u hu
      (fun h => (mem_union.mp h).elim hux huy) v hw
      (fun h => (mem_union.mp h).elim hwx hwy))
  intro u hu
  have hubs : u ∈ T ∧ u ∈ V := by
    rcases hu with ⟨hu,hu'⟩|hu
    · exact ⟨ht' hu,hv' hu'⟩
    exact ⟨hat ((active_at A u).mpr hu),hav ((active_at A u).mpr hu)⟩
  have hc := cap u hubs.1 hubs.2
  rw [top_degree ht hubs.1,top_degree hv hubs.2] at hc
  have hp := sparse.high sub (htu hubs.1)
  omega

end FranklDescent
#print axioms FranklDescent.Square.sparse_degree
#print axioms FranklDescent.square_of_sparse

/-
# A sparse joint block at two half-columns

Assume F is union closed and has the half ceiling. Let i and z be
distinct incidence columns at the ceiling. If each row containing
both omits at most one used point, then at most two rows contain both,
and at most two contain neither.
-/

namespace FranklDescent
open Finset UnionClosed

variable {α : Type*} [DecidableEq α] {F : Finset (Finset α)} {i z : α}

/-- Each point appearing outside both individual columns has degree
at most the smaller one. The two outside witnesses may differ. -/
def Dominant (F : Finset (Finset α)) (i z : α) : Prop :=
  ∀ u, (rows (avoid F i) u).Nonempty → (rows (avoid F z) u).Nonempty →
    #(rows F u) ≤ min #(rows F i) #(rows F z)

theorem dominant_sparse (uc : IsUnionClosed F) (dom : Dominant F i z)
    (hn : (avoid (rows F i) z).Nonempty) (hn' : (rows (avoid F i) z).Nonempty)
    (sparse : SparseJoint (F.biUnion id) (rows (rows F i) z)) :
    #(avoid (avoid F i) z) ≤ 2 ∧ ∀ u, #(rows (avoid (avoid F i) z) u) ≤ 1 := by
  let A := avoid (avoid F i) z
  let C := rows (rows F i) z
  let D := avoid (rows F i) z
  let E := rows (avoid F i) z
  have hd : #C + #D = #(rows F i) := split (rows F i) z
  have hpair : #C + #E = #(rows F z) := split_at F i z
  obtain ⟨T,ht,hmt⟩ := top_exists (avoid_closed (incident_closed uc i) z) hn
  obtain ⟨V,hv,hmv⟩ := top_exists (incident_closed (avoid_closed uc i) z) hn'
  have hh : ∀ u ∈ T, u ∈ V →
      #(rows D u) + #(rows E u) + #(rows A u) + #(rows C u) ≤ min (#D + #C) (#E + #C) := by
    intro u hut huv
    have h1 : #(rows C u) + #(rows D u) = #(rows (rows F i) u) := split_at _ z u
    have h2 : #(rows E u) + #(rows A u) = #(rows (avoid F i) u) := split_at _ z u
    have h3 := split_at F i u
    have h4 := dom u ⟨V,mem_filter.mpr ⟨(mem_filter.mp hv).1,huv⟩⟩
      ⟨T,mem_filter.mpr ⟨mem_filter.mpr
        ⟨(mem_filter.mp (mem_filter.mp ht).1).1,(mem_filter.mp ht).2⟩,hut⟩⟩
    omega
  have sq : Square (F.biUnion id) A (D.erase T) (E.erase V) := by
    refine square_of_sparse sparse ?_ ht hv hmt hmv ?_ ?_ ?_ ?_ ?_ hh
    · intro u hu
      obtain ⟨X,hx,hu⟩ := mem_biUnion.mp hu
      exact mem_biUnion.mpr ⟨X,(mem_filter.mp (mem_filter.mp hx).1).1,hu⟩
    · intro u hu
      exact mem_biUnion.mpr ⟨T,(mem_filter.mp (mem_filter.mp ht).1).1,hu⟩
    · intro u hu
      exact mem_biUnion.mpr ⟨V,(mem_filter.mp (mem_filter.mp hv).1).1,hu⟩
    · intro u hu
      obtain ⟨X,hx,hu⟩ := mem_biUnion.mp hu
      obtain ⟨hx,hzx⟩ := mem_filter.mp hx
      obtain ⟨hx,_⟩ := mem_filter.mp hx
      obtain ⟨ht,hzt⟩ := mem_filter.mp ht
      obtain ⟨ht,hit⟩ := mem_filter.mp ht
      have h : X ∪ T ∈ D := mem_filter.mpr ⟨mem_filter.mpr
        ⟨uc _ hx _ ht,mem_union_right _ hit⟩,fun h => (mem_union.mp h).elim hzx hzt⟩
      exact hmt _ h (mem_union_left _ hu)
    · intro u hu
      obtain ⟨X,hx,hu⟩ := mem_biUnion.mp hu
      obtain ⟨hv,hzv⟩ := mem_filter.mp hv
      have h : X ∪ V ∈ E := mem_filter.mpr ⟨avoid_closed uc i _ (mem_filter.mp hx).1
        _ hv,mem_union_right _ hzv⟩
      exact hmv _ h (mem_union_left _ hu)
    intro X hx Y hy
    obtain ⟨hx,_⟩ := mem_filter.mp hx
    obtain ⟨hx,hix⟩ := mem_filter.mp hx
    obtain ⟨hy,hzy⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨uc _ hx _ (mem_filter.mp hy).1,
      mem_union_left _ hix⟩,mem_union_right _ hzy⟩
  have ha : #A ≤ 2 :=
    tiny_of_sparse_degree (avoid_closed (avoid_closed uc i) z) sq.sparse_degree
  exact ⟨ha,sq.sparse_degree⟩

theorem sparse_joint_bound (uc : IsUnionClosed F) (cap : Ceiling F)
    (hi : 2 * #(rows F i) = #F) (hz : 2 * #(rows F z) = #F)
    (hne : rows F i ≠ rows F z)
    (sparse : SparseJoint (F.biUnion id) (rows (rows F i) z)) :
    #(rows (rows F i) z) = #(avoid (avoid F i) z) ∧ #(rows (rows F i) z) ≤ 2 ∧
      ∀ u, #(rows (avoid (avoid F i) z) u) ≤ 1 := by
  let A := avoid (avoid F i) z
  let C := rows (rows F i) z
  let D := avoid (rows F i) z
  let E := rows (avoid F i) z
  have hs : #(rows F i) + #(avoid F i) = #F := split F i
  have hd : #C + #D = #(rows F i) := split (rows F i) z
  have he : #E + #A = #(avoid F i) := split (avoid F i) z
  have hpair : #C + #E = #(rows F z) := split_at F i z
  have de : #D = #E := by omega
  have ac : #C = #A := by omega
  have hn : D.Nonempty := by
    obtain ⟨X,hx,hz'⟩ := not_subset.mp (show ¬rows F i ⊆ rows F z from
      fun h => hne (eq_of_subset_of_card_le h (by omega)))
    exact ⟨X,mem_filter.mpr ⟨hx,fun hz => hz' (mem_filter.mpr ⟨(mem_filter.mp hx).1,hz⟩)⟩⟩
  have hn' : E.Nonempty := card_pos.mp (de ▸ card_pos.mpr hn)
  have dom : Dominant F i z := by
    intro u _ _
    have := cap u
    omega
  have h := dominant_sparse uc dom hn hn' sparse
  exact ⟨ac,ac.trans_le h.1,h.2⟩

end FranklDescent
#print axioms FranklDescent.dominant_sparse
#print axioms FranklDescent.sparse_joint_bound

/-
# Small joint cells and sparse joint cells

At two distinct saturated columns, a least joint row makes the map
taking union with that row injective on each of the opposite blocks.
In particular, the joint cell can have one or two rows only in a
family of size four or eight.
-/

namespace FranklDescent
open Finset UnionClosed

variable {α : Type*} [DecidableEq α] {F : Finset (Finset α)} {i z u : α}

lemma saturated_avoids (cap : Ceiling F) (hz : 2 * #(rows F z) = #F)
    {X : Finset α} (hx : X ∈ F) (hzx : z ∉ X) (hux : u ∈ X) :
    ∃ Y ∈ rows F z, u ∉ Y := by
  by_contra! h
  have hs : rows F z ⊆ rows F u :=
    fun Y hy => mem_filter.mpr ⟨(mem_filter.mp hy).1,h Y hy⟩
  have he := eq_of_subset_of_card_le hs (by have := cap u; omega)
  exact hzx (mem_filter.mp (show X ∈ rows F z from he.symm ▸
    (show X ∈ rows F u from mem_filter.mpr ⟨hx,hux⟩))).2

theorem saturated_least_joint (uc : IsUnionClosed F) (cap : Ceiling F)
    (hz : 2 * #(rows F z) = #F) {W : Finset α} (hw : W ∈ rows (rows F i) z)
    (least : ∀ V ∈ rows (rows F i) z, W ⊆ V) :
    #(avoid (rows F i) z) ≤ #(rows (rows F i) z) := by
  have recover (X Y : Finset α) (hx : X ∈ avoid (rows F i) z)
      (hy : Y ∈ avoid (rows F i) z) (he : X ∪ W = Y ∪ W) : X ⊆ Y := by
    intro u hu
    by_contra huy
    obtain ⟨hx,hzx⟩ := mem_filter.mp hx
    obtain ⟨hy,_⟩ := mem_filter.mp hy
    obtain ⟨hy,hiy⟩ := mem_filter.mp hy
    obtain ⟨Z,hz',huz⟩ := saturated_avoids cap hz (mem_filter.mp hx).1 hzx hu
    obtain ⟨hz',hzz⟩ := mem_filter.mp hz'
    have h : Y ∪ Z ∈ rows (rows F i) z := mem_filter.mpr ⟨mem_filter.mpr
      ⟨uc _ hy _ hz',mem_union_left _ hiy⟩,mem_union_right _ hzz⟩
    have hu' := mem_union_left W hu
    rw [he] at hu'
    exact (mem_union.mp (least _ h ((mem_union.mp hu').resolve_left huy))).elim huy huz
  apply card_le_card_of_injOn (fun X => X ∪ W)
  · intro X hx
    exact mem_filter.mpr ⟨incident_closed uc i _ (mem_filter.mp hx).1 _
      (mem_filter.mp hw).1,mem_union_right _ (mem_filter.mp hw).2⟩
  intro X hx Y hy he
  exact Subset.antisymm (recover X Y hx hy he) (recover Y X hy hx he.symm)

lemma least_of_tiny (uc : IsUnionClosed F) (h : #F ≤ 2) (hne : F.Nonempty) :
    ∃ X ∈ F, ∀ Y ∈ F, X ⊆ Y := by
  obtain ⟨T,ht,hmax⟩ := top_exists uc hne
  have h1 := card_erase_add_one ht
  by_cases hn : (F.erase T).Nonempty
  · obtain ⟨X,hx⟩ := hn
    refine ⟨X,(mem_erase.mp hx).2,?_⟩
    intro Y hy
    by_cases he : Y = T
    · rw [he]
      exact hmax _ (mem_erase.mp hx).2
    exact (card_le_one.mp (by omega : #(F.erase T) ≤ 1) X hx Y
      (mem_erase.mpr ⟨he,hy⟩)).subset
  refine ⟨T,ht,?_⟩
  intro Y hy
  have he : Y = T := by
    by_contra hy'
    exact hn ⟨Y,mem_erase.mpr ⟨hy',hy⟩⟩
  exact he.symm.subset

theorem small_joint_size (uc : IsUnionClosed F) (cap : Ceiling F)
    (hi : 2 * #(rows F i) = #F) (hz : 2 * #(rows F z) = #F)
    (hne : rows F i ≠ rows F z) (tiny : #(rows (rows F i) z) ≤ 2) :
    #F = 4 ∨ #F = 8 := by
  let A := avoid (avoid F i) z
  let C := rows (rows F i) z
  let D := avoid (rows F i) z
  let E := rows (avoid F i) z
  have hs : #(rows F i) + #(avoid F i) = #F := split F i
  have hd : #C + #D = #(rows F i) := split (rows F i) z
  have he : #E + #A = #(avoid F i) := split (avoid F i) z
  have hpair : #C + #E = #(rows F z) := split_at F i z
  change #C ≤ 2 at tiny
  obtain ⟨X,hx,hz'⟩ := not_subset.mp (show ¬rows F i ⊆ rows F z from
    fun h => hne (eq_of_subset_of_card_le h (by omega)))
  have hdx : X ∈ D := mem_filter.mpr ⟨hx,fun h => hz' (mem_filter.mpr ⟨(mem_filter.mp hx).1,h⟩)⟩
  have dd : 0 < #D := card_pos.mpr ⟨X,hdx⟩
  obtain ⟨Y,hy⟩ := card_pos.mp (by omega : 0 < #E)
  have hc : X ∪ Y ∈ C := mem_filter.mpr ⟨mem_filter.mpr
    ⟨uc _ (mem_filter.mp hx).1 _ (mem_filter.mp (mem_filter.mp hy).1).1,
      mem_union_left _ (mem_filter.mp hx).2⟩,mem_union_right _ (mem_filter.mp hy).2⟩
  obtain ⟨W,hw,hmin⟩ := least_of_tiny (incident_closed (incident_closed uc i) z) tiny ⟨_,hc⟩
  have hle : #D ≤ #C := saturated_least_joint uc cap hz hw hmin
  by_contra! hm
  have ha : ¬A ⊆ {∅} := by
    intro hs
    have hh := card_le_card hs
    rw [card_singleton] at hh
    omega
  obtain ⟨R,hr,hr'⟩ := not_subset.mp ha
  obtain ⟨u,hur⟩ := nonempty_iff_ne_empty.mpr (fun h : R = ∅ => hr' (mem_singleton.mpr h))
  obtain ⟨hr',hzr⟩ := mem_filter.mp hr
  obtain ⟨hxr,hixr⟩ := mem_filter.mp hr'
  have huA : 0 < #(rows A u) := card_pos.mpr ⟨R,mem_filter.mpr ⟨hr,hur⟩⟩
  have huD : 0 < #(rows D u) := by
    refine card_pos.mpr ⟨R ∪ X,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr
      ⟨uc _ hxr _ (mem_filter.mp hx).1,mem_union_right _ (mem_filter.mp hx).2⟩,?_⟩,
      mem_union_left _ hur⟩⟩
    exact fun h => (mem_union.mp h).elim hzr (mem_filter.mp hdx).2
  have huE : 0 < #(rows E u) := by
    obtain ⟨hy,hzy⟩ := mem_filter.mp hy
    obtain ⟨hy,hiy⟩ := mem_filter.mp hy
    exact card_pos.mpr ⟨R ∪ Y,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr
      ⟨uc _ hxr _ hy,fun h => (mem_union.mp h).elim hixr hiy⟩,mem_union_right _ hzy⟩,
      mem_union_left _ hur⟩⟩
  have huC : 0 < #(rows C u) := by
    obtain ⟨hc,hzc⟩ := mem_filter.mp hc
    obtain ⟨hc,hic⟩ := mem_filter.mp hc
    exact card_pos.mpr ⟨R ∪ (X ∪ Y),mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr
      ⟨uc _ hxr _ hc,mem_union_right _ hic⟩,mem_union_right _ hzc⟩,mem_union_left _ hur⟩⟩
  have h1 : #(rows C u) + #(rows D u) = #(rows (rows F i) u) := split_at _ z u
  have h2 : #(rows E u) + #(rows A u) = #(rows (avoid F i) u) := split_at _ z u
  have h3 := split_at F i u
  have h4 := cap u
  omega

theorem sparse_joint_size (uc : IsUnionClosed F) (cap : Ceiling F)
    (hi : 2 * #(rows F i) = #F) (hz : 2 * #(rows F z) = #F)
    (hne : rows F i ≠ rows F z)
    (sparse : SparseJoint (F.biUnion id) (rows (rows F i) z)) :
    #F = 4 ∨ #F = 8 :=
  small_joint_size uc cap hi hz hne (sparse_joint_bound uc cap hi hz hne sparse).2.1

end FranklDescent
#print axioms FranklDescent.saturated_least_joint
#print axioms FranklDescent.small_joint_size
#print axioms FranklDescent.sparse_joint_size

/-
# Every pair in a separating regular family needs an extra row

With at least nine rows, a pair of active points belongs simultaneously
to at least as many rows as there are active points. The extra row
above the top and usual coatoms omits at least two active points.
-/

namespace FranklDescent
open Finset UnionClosed

variable {α : Type*} [DecidableEq α] {F : Finset (Finset α)} {i z : α}

def Separated (F : Finset (Finset α)) : Prop :=
  ∀ i ∈ F.biUnion id, ∀ z ∈ F.biUnion id, rows F i = rows F z → i = z

lemma regular_coatom (uc : IsUnionClosed F) (r : Regular F)
    (sep : Separated F) (hi : i ∈ F.biUnion id) :
    ∃ X ∈ F, i ∉ X ∧ ∀ u ∈ F.biUnion id, u ≠ i → u ∈ X := by
  have hi' := (active_at F i).mp hi
  have hs := split F i
  have hh := r i hi'
  have hp := card_pos.mpr hi'
  obtain ⟨X,hx,hmax⟩ := top_exists (avoid_closed uc i) (card_pos.mp (by omega))
  refine ⟨X,(mem_filter.mp hx).1,(mem_filter.mp hx).2,?_⟩
  intro u hu hne
  have he := r u ((active_at F u).mp hu)
  obtain ⟨Y,hy,hy'⟩ := not_subset.mp (show ¬rows F u ⊆ rows F i from
    fun h => hne (sep u hu i hi (eq_of_subset_of_card_le h (by omega))))
  obtain ⟨hy,huy⟩ := mem_filter.mp hy
  exact hmax Y (mem_filter.mpr ⟨hy,fun h => hy' (mem_filter.mpr ⟨hy,h⟩)⟩) huy

theorem regular_joint (uc : IsUnionClosed F) (r : Regular F) (sep : Separated F)
    (hm : #F ≠ 4) (hm' : #F ≠ 8)
    (hi : i ∈ F.biUnion id) (hz : z ∈ F.biUnion id) (hne : i ≠ z) :
    #(F.biUnion id) ≤ #(rows (rows F i) z) := by
  classical
  let U := F.biUnion id
  let C := rows (rows F i) z
  have ns : ¬SparseJoint U C := by
    intro sp
    exact (sparse_joint_size uc r.ceiling (r _ ((active_at F i).mp hi))
      (r _ ((active_at F z).mp hz)) (fun h => hne (sep i hi z hz h)) sp).elim hm hm'
  unfold SparseJoint at ns
  push Not at ns
  obtain ⟨W,hw,u,hu,huw,v,hv,hvw,huv⟩ := ns
  obtain ⟨T,ht,hmax⟩ := top_exists uc
    ⟨W,(mem_filter.mp (mem_filter.mp hw).1).1⟩
  have top (a) (ha : a ∈ U) : a ∈ T := by
    obtain ⟨X,hx,ha⟩ := mem_biUnion.mp ha
    exact hmax X hx ha
  have ht' : T ∈ C := mem_filter.mpr ⟨mem_filter.mpr ⟨ht,top i hi⟩,top z hz⟩
  have hw' : W ∈ C.erase T :=
    mem_erase.mpr ⟨by rintro rfl; exact huw (top _ hu),hw⟩
  choose f hf using (fun a (ha : a ∈ U) => regular_coatom uc r sep ha)
  let g (a : α) := if ha : a ∈ U then f a ha else ∅
  have hg (a : α) (ha : a ∈ U) : g a ∈ F ∧ a ∉ g a ∧ ∀ b ∈ U, b ≠ a → b ∈ g a := by
    simp only [g,dif_pos ha]
    exact hf a ha
  let S := (U.erase i).erase z
  have su : S ⊆ U := (erase_subset _ _).trans (erase_subset _ _)
  have low : #S ≤ #((C.erase T).erase W) := by
    apply card_le_card_of_injOn g
    · intro a ha
      obtain ⟨ha',ha⟩ := mem_erase.mp ha
      obtain ⟨hai,ha⟩ := mem_erase.mp ha
      obtain ⟨hgf,hag,hall⟩ := hg a ha
      have ne : g a ≠ W := by
        intro h
        rw [h] at hall
        by_cases e : u = a
        · exact hvw (hall v hv (fun e' => huv (e.trans e'.symm)))
        exact huw (hall u hu e)
      have ne' : g a ≠ T := fun h => hag (h.symm ▸ top a ha)
      exact mem_erase.mpr ⟨ne,mem_erase.mpr ⟨ne',mem_filter.mpr
        ⟨mem_filter.mpr ⟨hgf,hall i hi hai.symm⟩,hall z hz ha'.symm⟩⟩⟩
    intro a ha b hb eq
    by_contra h
    have : a ∈ g b := (hg b (su hb)).2.2 a (su ha) h
    exact (hg a (su ha)).2.1 (eq.symm ▸ this)
  have hzi : z ∈ U.erase i := mem_erase.mpr ⟨hne.symm,hz⟩
  have h1 := card_erase_add_one ht'
  have h2 := card_erase_add_one hw'
  have h3 := card_erase_add_one hzi
  have h4 := card_erase_add_one (show i ∈ U from hi)
  change #U ≤ #C
  change #((U.erase i).erase z) ≤ _ at low
  omega

end FranklDescent
#print axioms FranklDescent.regular_joint

/-
# A criterion for the original one-half bound

Pick two incomparable columns. Suppose every coordinate used outside
each one has degree at most the smaller column degree. If the joint
rows have a least member, or each of them omits at most one active
coordinate, then the two column degrees sum to at least the family
size. One of those columns witnesses the desired one-half bound.
-/

namespace FranklDescent
open Finset UnionClosed

variable {α : Type*} [DecidableEq α] {F : Finset (Finset α)} {i z u : α}

lemma rival_missing {X : Finset α} (hx : X ∈ F) (hi : i ∉ X) (hu : u ∈ X)
    (hle : #(rows F u) ≤ #(rows F i)) :
    ∃ Y ∈ rows F i, u ∉ Y := by
  by_contra! h
  have hs : rows F i ⊆ rows F u :=
    fun Y hy => mem_filter.mpr ⟨(mem_filter.mp hy).1,h Y hy⟩
  have he := eq_of_subset_of_card_le hs hle
  have h' : X ∈ rows F i := by rw [he]; exact mem_filter.mpr ⟨hx,hu⟩
  exact hi (mem_filter.mp h').2

lemma Dominant.omits (h : Dominant F i z) (uc : IsUnionClosed F)
    {X : Finset α} (hx : X ∈ avoid (avoid F i) z) (hu : u ∈ X) :
    ∃ Y ∈ rows (rows F i) z, u ∉ Y := by
  obtain ⟨hx,hz⟩ := mem_filter.mp hx
  have hh := h u ⟨X,mem_filter.mpr ⟨hx,hu⟩⟩
    ⟨X,mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp hx).1,hz⟩,hu⟩⟩
  obtain ⟨hx,hi⟩ := mem_filter.mp hx
  obtain ⟨Y,hy,hy'⟩ := rival_missing hx hi hu (le_min_iff.mp hh).1
  obtain ⟨Z,hz,hz'⟩ := rival_missing hx hz hu (le_min_iff.mp hh).2
  obtain ⟨hy,hiy⟩ := mem_filter.mp hy
  obtain ⟨hz,hzz⟩ := mem_filter.mp hz
  exact ⟨_,mem_filter.mpr ⟨mem_filter.mpr
    ⟨uc _ hy _ hz,mem_union_left _ hiy⟩,mem_union_right _ hzz⟩,
    fun h => (mem_union.mp h).elim hy' hz'⟩

lemma dominant_union (uc : IsUnionClosed F) {X W : Finset α}
    (hx : X ∈ avoid (avoid F i) z) (hw : W ∈ rows (rows F i) z) :
    X ∪ W ∈ rows (rows F i) z := by
  obtain ⟨hw,hzw⟩ := mem_filter.mp hw
  obtain ⟨hw,hiw⟩ := mem_filter.mp hw
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨uc _
    (mem_filter.mp (mem_filter.mp hx).1).1 _ hw,mem_union_right _ hiw⟩,mem_union_right _ hzw⟩

theorem Dominant.least_sum (h : Dominant F i z) (uc : IsUnionClosed F)
    {W : Finset α} (hw : W ∈ rows (rows F i) z)
    (least : ∀ V ∈ rows (rows F i) z, W ⊆ V) :
    #F ≤ #(rows F i) + #(rows F z) := by
  have hle : #(avoid (avoid F i) z) ≤ #(rows (rows F i) z) := by
    apply card_le_card_of_injOn (fun X => X ∪ W) (fun _ hx => dominant_union uc hx hw)
    intro X hx Y hy he
    have sub (A B : Finset α) (ha : A ∈ avoid (avoid F i) z)
        (eq : A ∪ W = B ∪ W) : A ⊆ B := by
      intro u hu
      obtain ⟨V,hv,hv'⟩ := h.omits uc ha hu
      have hh := mem_union_left W hu
      rw [eq] at hh
      exact (mem_union.mp hh).resolve_right (fun h' => hv' (least _ hv h'))
    exact Subset.antisymm (sub X Y hx he) (sub Y X hy he.symm)
  have h1 := split F i
  have h2 := split (avoid F i) z
  have h3 := split_at F i z
  omega

theorem Dominant.sparse_sum (h : Dominant F i z) (uc : IsUnionClosed F)
    (hd : (avoid (rows F i) z).Nonempty) (he : (rows (avoid F i) z).Nonempty)
    (sparse : SparseJoint (F.biUnion id) (rows (rows F i) z)) :
    #F ≤ #(rows F i) + #(rows F z) := by
  have h1 := split F i
  have h2 := split (avoid F i) z
  have h3 := split_at F i z
  have hsmall := (dominant_sparse uc h hd he sparse).1
  by_contra! hn
  obtain ⟨X,hx⟩ := hd
  obtain ⟨Y,hy⟩ := he
  obtain ⟨hx,hix⟩ := mem_filter.mp (mem_filter.mp hx).1
  obtain ⟨hy,hzy⟩ := mem_filter.mp hy
  have hne : (rows (rows F i) z).Nonempty :=
    ⟨_,mem_filter.mpr ⟨mem_filter.mpr
      ⟨uc _ hx _ (mem_filter.mp hy).1,mem_union_left _ hix⟩,mem_union_right _ hzy⟩⟩
  obtain ⟨W,hw,hmin⟩ := least_of_tiny (incident_closed (incident_closed uc i) z)
    (by omega) hne
  exact hn.not_ge (h.least_sum uc hw hmin)

theorem dominant_half (uc : IsUnionClosed F) (h : Dominant F i z)
    (hd : (avoid (rows F i) z).Nonempty) (he : (rows (avoid F i) z).Nonempty)
    (test : SparseJoint (F.biUnion id) (rows (rows F i) z) ∨
      ∃ W ∈ rows (rows F i) z, ∀ V ∈ rows (rows F i) z, W ⊆ V) :
    ∃ t, (1 / 2 : ℚ) * #F ≤ #{X ∈ F | t ∈ X} := by
  have hs : #F ≤ #(rows F i) + #(rows F z) := by
    rcases test with sp|⟨W,hw,hmin⟩
    · exact h.sparse_sum uc hd he sp
    exact h.least_sum uc hw hmin
  have witness (t : α) (ht : #F ≤ 2 * #(rows F t)) :
      (1 / 2 : ℚ) * #F ≤ #{X ∈ F | t ∈ X} := by
    have hq : (#F : ℚ) ≤ 2 * (#(rows F t) : ℚ) := by exact_mod_cast ht
    unfold rows at hq
    linarith
  by_cases hi : #F ≤ 2 * #(rows F i)
  · exact ⟨i,witness i hi⟩
  exact ⟨z,witness z (by omega)⟩

end FranklDescent
#print axioms FranklDescent.Dominant.least_sum
#print axioms FranklDescent.Dominant.sparse_sum
#print axioms FranklDescent.dominant_half

/-
# Codes on the proper joint rows

A point present in the neither cell is identified by the largest
joint row omitting it. A nonempty row from a strict counterexample
must contain three distinct incidence columns, so its code excludes
at least three joint rows.
-/

namespace FranklDescent
open Finset UnionClosed

variable {α : Type*} [DecidableEq α] {F : Finset (Finset α)} {i z u : α}
    {X W : Finset α}

theorem Strict.three_classes (st : Strict F) (hx : X ∈ F) (hne : X.Nonempty) :
    3 ≤ #(X.image (rows F)) := by
  obtain ⟨i,hi⟩ := hne
  obtain ⟨j,hj,hij⟩ := nonsingleton st.2.1 (st.2.2 i) (mem_filter.mpr ⟨hx,hi⟩)
  by_cases h : ∃ u ∈ X, rows F u ≠ rows F i ∧ rows F u ≠ rows F j
  · obtain ⟨u,hu,hui,huj⟩ := h
    have hsub : {rows F u, rows F i, rows F j} ⊆ X.image (rows F) := by
      intro Y hy
      rcases mem_insert.mp hy with rfl|hy
      · exact mem_image_of_mem _ hu
      rcases mem_insert.mp hy with rfl|hy
      · exact mem_image_of_mem _ hi
      rw [mem_singleton.mp hy]
      exact mem_image_of_mem _ hj
    have hcard := card_le_card hsub
    simpa [hui,huj,hij] using hcard
  push Not at h
  have miss (Z : Finset α) (hz : Z ∈ avoid (avoid F i) j) (u) (hu : u ∈ Z) :
      u ∉ X := by
    intro hux
    obtain ⟨hz,hjz⟩ := mem_filter.mp hz
    obtain ⟨hz,hiz⟩ := mem_filter.mp hz
    have hm : Z ∈ rows F u := mem_filter.mpr ⟨hz,hu⟩
    by_cases he : rows F u = rows F i
    · rw [he] at hm
      exact hiz (mem_filter.mp hm).2
    rw [h u hux he] at hm
    exact hjz (mem_filter.mp hm).2
  have hle : #(avoid (avoid F i) j) ≤ #(rows (rows F i) j) := by
    apply card_le_card_of_injOn (fun Y => Y ∪ X)
    · intro Y hy
      exact mem_filter.mpr ⟨mem_filter.mpr
        ⟨st.2.1 _ (mem_filter.mp (mem_filter.mp hy).1).1 _ hx,
          mem_union_right _ hi⟩,mem_union_right _ hj⟩
    intro Y hy Z hz he
    change Y ∪ X = Z ∪ X at he
    ext u
    constructor
    · intro h
      have hh := mem_union_left X h
      rw [he] at hh
      exact (mem_union.mp hh).resolve_right (miss _ hy u h)
    intro h
    have hh := mem_union_left X h
    rw [← he] at hh
    exact (mem_union.mp hh).resolve_right (miss _ hz u h)
  have h1 := split F i
  have h2 := split (avoid F i) j
  have h3 := split_at F i j
  have h4 := st.2.2 i
  have h5 := st.2.2 j
  omega

def Excluded (C : Finset (Finset α)) (X : Finset α) := C.filter (fun V => ¬X ⊆ V)

theorem Dominant.record (h : Dominant F i z) (uc : IsUnionClosed F)
    (hx : X ∈ avoid (avoid F i) z) (hu : u ∈ X) :
    ∃ W ∈ Excluded (rows (rows F i) z) X, rows F u = F.filter (fun Y => ¬Y ⊆ W) := by
  let C := rows (rows F i) z
  obtain ⟨V,hv,huv⟩ := h.omits uc hx hu
  obtain ⟨W,hw,hmax⟩ := top_exists
    (avoid_closed (incident_closed (incident_closed uc i) z) u)
    ⟨V,mem_filter.mpr ⟨hv,huv⟩⟩
  obtain ⟨hw,huw⟩ := mem_filter.mp hw
  refine ⟨W,mem_filter.mpr ⟨hw,fun hs => huw (hs hu)⟩,?_⟩
  ext Y
  simp only [rows,mem_filter]
  constructor
  · rintro ⟨hy,huy⟩
    exact ⟨hy,fun hs => huw (hs huy)⟩
  rintro ⟨hy,hns⟩
  refine ⟨hy,?_⟩
  by_contra huy
  obtain ⟨hw,hzw⟩ := mem_filter.mp hw
  obtain ⟨hw,hiw⟩ := mem_filter.mp hw
  have hm : Y ∪ W ∈ avoid C u := mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr
    ⟨uc _ hy _ hw,mem_union_right _ hiw⟩,mem_union_right _ hzw⟩,
    fun h => (mem_union.mp h).elim huy huw⟩
  exact hns (subset_union_left.trans (hmax _ hm))

theorem Dominant.record_size (h : Dominant F i z) (uc : IsUnionClosed F)
    (hx : X ∈ avoid (avoid F i) z) :
    #(X.image (rows F)) ≤ #(Excluded (rows (rows F i) z) X) := by
  have hs : X.image (rows F) ⊆ (Excluded (rows (rows F i) z) X).image
      (fun W => F.filter (fun Y => ¬Y ⊆ W)) := by
    intro R hr
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hr
    obtain ⟨W,hw,he⟩ := h.record uc hx hu
    exact mem_image.mpr ⟨W,hw,he.symm⟩
  exact (card_le_card hs).trans card_image_le

lemma Dominant.excluded_inj (h : Dominant F i z) (uc : IsUnionClosed F) :
    Set.InjOn (Excluded (rows (rows F i) z)) (avoid (avoid F i) z) := by
  have sub (X Y : Finset α) (hx : X ∈ avoid (avoid F i) z)
      (hy : Y ∈ avoid (avoid F i) z)
      (he : Excluded (rows (rows F i) z) X = Excluded (rows (rows F i) z) Y) :
      X ⊆ Y := by
    intro u hu
    obtain ⟨V,hv,huv⟩ := h.omits uc hx hu
    by_contra huy
    have hm : Y ∪ V ∈ Excluded (rows (rows F i) z) X :=
      mem_filter.mpr ⟨dominant_union uc hy hv,fun hs =>
        (mem_union.mp (hs hu)).elim huy huv⟩
    rw [he] at hm
    exact (mem_filter.mp hm).2 subset_union_left
  intro X hx Y hy he
  exact Subset.antisymm (sub X Y hx hy he) (sub Y X hy hx he.symm)

def codeCount (b : ℕ) : ℕ :=
  1 + ∑ k ∈ Icc 3 (b-1), (b-1).choose k

theorem Dominant.excluded_bound (h : Dominant F i z) (st : Strict F)
    (hc : (rows (rows F i) z).Nonempty) :
    #(avoid (avoid F i) z) ≤ codeCount #(rows (rows F i) z) := by
  let C := rows (rows F i) z
  let A := avoid (avoid F i) z
  obtain ⟨T,ht,hmax⟩ := top_exists (incident_closed (incident_closed st.2.1 i) z) hc
  have htop (X) (hx : X ∈ A) : X ⊆ T :=
    subset_union_left.trans (hmax _ (dominant_union st.2.1 hx ht))
  let S := C.erase T
  let P := (Icc 3 #S).biUnion (fun k => S.powersetCard k)
  have hle : #A ≤ #(insert ∅ P) := by
    refine card_le_card_of_injOn (Excluded C) ?_ (h.excluded_inj st.2.1)
    intro X hx
    by_cases h0 : X = ∅
    · subst X
      simp [Excluded]
    apply mem_insert_of_mem
    have low := (st.three_classes (mem_filter.mp (mem_filter.mp hx).1).1
      (nonempty_iff_ne_empty.mpr h0)).trans (h.record_size st.2.1 hx)
    have sub : Excluded C X ⊆ S := by
      intro W hw
      obtain ⟨hw,hns⟩ := mem_filter.mp hw
      exact mem_erase.mpr ⟨by rintro rfl; exact hns (htop _ hx),hw⟩
    exact mem_biUnion.mpr ⟨#(Excluded C X),mem_Icc.mpr ⟨low,card_le_card sub⟩,
      mem_powersetCard.mpr ⟨sub,rfl⟩⟩
  have hup : #P ≤ ∑ k ∈ Icc 3 #S, #((S.powersetCard k)) := card_biUnion_le
  simp only [card_powersetCard] at hup
  have he : #S = #C - 1 := card_erase_of_mem ht
  have hs := card_insert_le (∅ : Finset (Finset α)) P
  rw [he] at hup
  change #A ≤ codeCount #C
  unfold codeCount
  omega

end FranklDescent
#print axioms FranklDescent.Strict.three_classes
#print axioms FranklDescent.Dominant.record_size
#print axioms FranklDescent.Dominant.excluded_bound

/-
# Consequences for every strict failure

Choose a column i of largest degree. Then choose z of largest degree
among columns used by rows avoiding i. Neither column contains the
other. No minimization, separation, or enlargement of the ground
type or the family is needed.
-/

namespace FranklDescent
open Finset UnionClosed

variable {α : Type*} [DecidableEq α] {F : Finset (Finset α)} {i z : α}

lemma used_nonempty (ne : F ≠ {∅}) (nf : F.Nonempty) : (F.biUnion id).Nonempty := by
  by_contra nn
  apply ne
  have hs : F ⊆ {∅} := by
    intro X hx
    apply mem_singleton.mpr
    apply eq_empty_of_forall_notMem
    intro u hu
    exact nn ⟨u,mem_biUnion.mpr ⟨X,hx,hu⟩⟩
  exact eq_of_subset_of_card_le hs (by rw [card_singleton]; exact card_pos.mpr nf)

lemma five_of_code {b : ℕ} (hb : 0 < b) (hh : b < codeCount b) : 5 ≤ b := by
  by_contra! h
  interval_cases b <;> revert hh <;> decide

structure DominantFailure (F : Finset (Finset α)) (i z : α) : Prop where
  first : ∀ u, #(rows F u) ≤ #(rows F i)
  next : ∀ u, (rows (avoid F i) u).Nonempty → #(rows F u) ≤ #(rows F z)
  dominant : Dominant F i z
  left : (avoid (rows F i) z).Nonempty
  right : (rows (avoid F i) z).Nonempty
  joint : 5 ≤ #(rows (rows F i) z)
  more : #(rows (rows F i) z) < #(avoid (avoid F i) z)
  count : #(avoid (avoid F i) z) ≤ codeCount #(rows (rows F i) z)
  noLeast : ¬∃ W ∈ rows (rows F i) z, ∀ V ∈ rows (rows F i) z, W ⊆ V
  witness : ∃ W ∈ rows (rows F i) z, ∃ u ∈ F.biUnion id, u ∉ W ∧
    ∃ v ∈ F.biUnion id, v ∉ W ∧ u ≠ v

theorem Strict.dominant_failure [Nonempty α] (st : Strict F) :
    ∃ i z, DominantFailure F i z := by
  obtain ⟨u⟩ := ‹Nonempty α›
  have hnf : F.Nonempty := card_pos.mp ((Nat.zero_le _).trans_lt (st.2.2 u))
  obtain ⟨i,hi,hmax⟩ := exists_max_image (F.biUnion id) (fun t => #(rows F t))
    (used_nonempty st.1 hnf)
  have first (v : α) : #(rows F v) ≤ #(rows F i) := by
    by_cases hv : (rows F v).Nonempty
    · exact hmax v ((active_at F v).mpr hv)
    rw [not_nonempty_iff_eq_empty.mp hv,card_empty]
    omega
  have h1 := split F i
  have h2 := st.2.2 i
  have h3 := card_pos.mpr ((active_at F i).mp hi)
  have hne : avoid F i ≠ {∅} := by
    intro he
    rw [he,card_singleton] at h1
    omega
  obtain ⟨z,hz,hmax'⟩ := exists_max_image ((avoid F i).biUnion id) (fun t => #(rows F t))
    (used_nonempty hne (card_pos.mp (by omega)))
  have second (v : α) (h : (rows (avoid F i) v).Nonempty) :
      #(rows F v) ≤ #(rows F z) := hmax' v ((active_at (avoid F i) v).mpr h)
  have dom : Dominant F i z :=
    fun v h _ => le_min (first v) (second v h)
  have he := (active_at (avoid F i) z).mp hz
  have h4 := first z
  have h5 := card_pos.mpr he
  have h6 := split_at F i z
  have h7 := split (rows F i) z
  have h8 := split (avoid F i) z
  have h9 := st.2.2 z
  have hd : (avoid (rows F i) z).Nonempty := card_pos.mp (by omega)
  have hc : (rows (rows F i) z).Nonempty := by
    obtain ⟨X,hx⟩ := hd
    obtain ⟨Y,hy⟩ := he
    obtain ⟨hx,hix⟩ := mem_filter.mp (mem_filter.mp hx).1
    obtain ⟨hy,hzy⟩ := mem_filter.mp hy
    exact ⟨_,mem_filter.mpr ⟨mem_filter.mpr
      ⟨st.2.1 _ hx _ (mem_filter.mp hy).1,mem_union_left _ hix⟩,mem_union_right _ hzy⟩⟩
  have more : #(rows (rows F i) z) < #(avoid (avoid F i) z) := by omega
  have count := dom.excluded_bound st hc
  refine ⟨i,z,first,second,dom,hd,he,five_of_code (card_pos.mpr hc) (more.trans_le count),
    more,count,?_,?_⟩
  · rintro ⟨W,hw,hmin⟩
    have := dom.least_sum st.2.1 hw hmin
    omega
  have ns : ¬SparseJoint (F.biUnion id) (rows (rows F i) z) := by
    intro sp
    have := dom.sparse_sum st.2.1 hd he sp
    omega
  unfold SparseJoint at ns
  push Not at ns
  exact ns

theorem dominant_reduction [Nonempty α] (hne : F ≠ {∅}) (uc : IsUnionClosed F)
    (fail : ¬∃ i, (1 / 2 : ℚ) * #F ≤ #{X ∈ F | i ∈ X}) :
    ∃ i z, DominantFailure F i z := by
  push Not at fail
  apply Strict.dominant_failure
  refine ⟨hne,uc,?_⟩
  intro i
  have hq : 2 * (#(rows F i) : ℚ) < #F := by unfold rows; linarith [fail i]
  exact_mod_cast hq

end FranklDescent
#print axioms FranklDescent.Strict.dominant_failure
#print axioms FranklDescent.dominant_reduction

/-
# Removing coincident columns

Replace each label u in a row by its incidence column. This identifies
coincident labels but keeps all rows distinct and preserves degrees.
The sparse-joint criterion therefore also applies when a joint row may
omit many labels provided their columns coincide.
-/

namespace FranklDescent
open Finset UnionClosed

variable {α : Type*} [DecidableEq α] {F : Finset (Finset α)} {i z u : α} {X : Finset α}

def label (F : Finset (Finset α)) (X : Finset α) := X.image (rows F)
def relabeled (F : Finset (Finset α)) := F.image (label F)

lemma mem_label (hx : X ∈ F) : rows F u ∈ label F X ↔ u ∈ X := by
  constructor
  · intro h
    obtain ⟨v,hv,he⟩ := mem_image.mp h
    have hh : X ∈ rows F v := mem_filter.mpr ⟨hx,hv⟩
    rw [he] at hh
    exact (mem_filter.mp hh).2
  exact mem_image_of_mem _

lemma label_inj (F : Finset (Finset α)) : Set.InjOn (label F) F := by
  intro X hx Y hy he
  ext u
  rw [← mem_label hx,← mem_label hy,he]

lemma relabeled_card (F : Finset (Finset α)) : #(relabeled F) = #F :=
  card_image_of_injOn (label_inj F)

lemma relabeled_degree (F : Finset (Finset α)) (i : α) :
    #(rows (relabeled F) (rows F i)) = #(rows F i) := by
  have eq : rows (relabeled F) (rows F i) = (rows F i).image (label F) := by
    ext Z
    constructor
    · intro hz
      obtain ⟨hz,hiz⟩ := mem_filter.mp hz
      obtain ⟨X,hx,rfl⟩ := mem_image.mp hz
      exact mem_image.mpr ⟨_,mem_filter.mpr ⟨hx,(mem_label hx).mp hiz⟩,rfl⟩
    intro hz
    obtain ⟨X,hx,rfl⟩ := mem_image.mp hz
    obtain ⟨hx,hix⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨mem_image_of_mem _ hx,(mem_label hx).mpr hix⟩
  rw [eq]
  exact card_image_of_injOn ((label_inj F).mono (show (rows F i : Set (Finset α)) ⊆ F from
    fun _ h => (mem_filter.mp h).1))

lemma relabeled_closed (uc : IsUnionClosed F) : IsUnionClosed (relabeled F) := by
  intro X hx Y hy
  obtain ⟨V,hv,rfl⟩ := mem_image.mp hx
  obtain ⟨W,hw,rfl⟩ := mem_image.mp hy
  exact mem_image.mpr ⟨V ∪ W,uc _ hv _ hw,image_union _ _⟩

lemma relabeled_outside (h : (rows (avoid (relabeled F) (rows F i)) (rows F u)).Nonempty) :
    (rows (avoid F i) u).Nonempty := by
  obtain ⟨Z,hz⟩ := h
  obtain ⟨hz,huz⟩ := mem_filter.mp hz
  obtain ⟨hz,hiz⟩ := mem_filter.mp hz
  obtain ⟨X,hx,rfl⟩ := mem_image.mp hz
  exact ⟨_,mem_filter.mpr ⟨mem_filter.mpr
    ⟨hx,fun h => hiz ((mem_label hx).mpr h)⟩,(mem_label hx).mp huz⟩⟩

lemma Dominant.relabel (dom : Dominant F i z) :
    Dominant (relabeled F) (rows F i) (rows F z) := by
  intro v hv hv'
  have h : ∃ u, rows F u = v := by
    obtain ⟨Z,hz⟩ := hv
    obtain ⟨hz,hvz⟩ := mem_filter.mp hz
    obtain ⟨X,_,rfl⟩ := mem_image.mp (mem_filter.mp hz).1
    obtain ⟨u,_,hu⟩ := mem_image.mp hvz
    exact ⟨u,hu⟩
  obtain ⟨u,rfl⟩ := h
  rw [relabeled_degree,relabeled_degree,relabeled_degree]
  exact dom u (relabeled_outside hv) (relabeled_outside hv')

def SparseClasses (F : Finset (Finset α)) (i z : α) : Prop :=
  ∀ X ∈ rows (rows F i) z, ∀ u ∈ F.biUnion id, u ∉ X →
    ∀ v ∈ F.biUnion id, v ∉ X → rows F u = rows F v

theorem Dominant.class_sum (dom : Dominant F i z) (uc : IsUnionClosed F)
    (hd : (avoid (rows F i) z).Nonempty) (he : (rows (avoid F i) z).Nonempty)
    (sp : SparseClasses F i z) : #F ≤ #(rows F i) + #(rows F z) := by
  rw [← relabeled_card F,← relabeled_degree F i,← relabeled_degree F z]
  apply dom.relabel.sparse_sum (relabeled_closed uc)
  · obtain ⟨X,hx⟩ := hd
    obtain ⟨hx,hzx⟩ := mem_filter.mp hx
    obtain ⟨hx,hix⟩ := mem_filter.mp hx
    exact ⟨label F X,mem_filter.mpr ⟨mem_filter.mpr
      ⟨mem_image_of_mem _ hx,(mem_label hx).mpr hix⟩,fun h => hzx ((mem_label hx).mp h)⟩⟩
  · obtain ⟨X,hx⟩ := he
    obtain ⟨hx,hzx⟩ := mem_filter.mp hx
    obtain ⟨hx,hix⟩ := mem_filter.mp hx
    exact ⟨label F X,mem_filter.mpr ⟨mem_filter.mpr
      ⟨mem_image_of_mem _ hx,fun h => hix ((mem_label hx).mp h)⟩,(mem_label hx).mpr hzx⟩⟩
  have repr (w) (hw : w ∈ (relabeled F).biUnion id) : ∃ u ∈ F.biUnion id, rows F u = w := by
    obtain ⟨Z,hz,hw⟩ := mem_biUnion.mp hw
    obtain ⟨X,hx,rfl⟩ := mem_image.mp hz
    obtain ⟨u,hu,he⟩ := mem_image.mp hw
    exact ⟨u,mem_biUnion.mpr ⟨X,hx,hu⟩,he⟩
  intro Z hz u hu huz v hv hvz
  obtain ⟨hz,hzz⟩ := mem_filter.mp hz
  obtain ⟨hz,hiz⟩ := mem_filter.mp hz
  obtain ⟨X,hx,rfl⟩ := mem_image.mp hz
  obtain ⟨a,ha,rfl⟩ := repr _ hu
  obtain ⟨b,hb,rfl⟩ := repr _ hv
  exact sp X (mem_filter.mpr ⟨mem_filter.mpr ⟨hx,(mem_label hx).mp hiz⟩,
    (mem_label hx).mp hzz⟩) _ ha (fun h => huz ((mem_label hx).mpr h)) _
    hb (fun h => hvz ((mem_label hx).mpr h))

theorem DominantFailure.distinguished (h : DominantFailure F i z) (st : Strict F) :
    ∃ W ∈ rows (rows F i) z, ∃ u ∈ F.biUnion id, u ∉ W ∧
      ∃ v ∈ F.biUnion id, v ∉ W ∧ rows F u ≠ rows F v := by
  have ns : ¬SparseClasses F i z := by
    intro sp
    have h1 := h.dominant.class_sum st.2.1 h.left h.right sp
    have h2 := st.2.2 i
    have h3 := st.2.2 z
    omega
  unfold SparseClasses at ns
  push Not at ns
  exact ns

end FranklDescent
#print axioms FranklDescent.relabeled_degree
#print axioms FranklDescent.Dominant.class_sum
#print axioms FranklDescent.DominantFailure.distinguished

/-
# A correction for comparable proper joint rows

The witness omits two distinguishable incidence classes.
Taking its union with a distinguishing row
produces a larger proper joint row. Exclusion codes are downsets,
so any code containing the latter row but not the former is forbidden.
-/

namespace FranklDescent
open Finset UnionClosed

variable {α : Type*} [DecidableEq α] {F : Finset (Finset α)} {i z : α}
  {β : Type*} [DecidableEq β] {S Q : Finset β} {k : ℕ}

def highSets (k : ℕ) (S : Finset β) : Finset (Finset β) :=
  (Icc k #S).biUnion (fun j => S.powersetCard j)

lemma mem_highSets : Q ∈ highSets k S ↔ Q ⊆ S ∧ k ≤ #Q := by
  constructor
  · intro h
    obtain ⟨j,hj,hq⟩ := mem_biUnion.mp h
    obtain ⟨hs,he⟩ := mem_powersetCard.mp hq
    exact ⟨hs,he.symm ▸ (mem_Icc.mp hj).1⟩
  rintro ⟨hs,hk⟩
  exact mem_biUnion.mpr ⟨#Q,mem_Icc.mpr ⟨hk,card_le_card hs⟩,
    mem_powersetCard.mpr ⟨hs,rfl⟩⟩

lemma highSets_card (k : ℕ) (S : Finset β) :
    #(highSets k S) = ∑ j ∈ Icc k #S, (#S).choose j := by
  have h : ((Icc k #S : Finset ℕ) : Set ℕ).PairwiseDisjoint (fun j => S.powersetCard j) := by
    intro v _ w _ hn
    apply disjoint_left.mpr
    intro X hx hx'
    exact hn ((mem_powersetCard.mp hx).2.symm.trans (mem_powersetCard.mp hx').2)
  unfold highSets
  rw [card_biUnion h]
  simp only [card_powersetCard]

omit [DecidableEq α] in
lemma counted_downsets {A : Finset (Finset α)} {f : Finset α → Finset β}
    {v w : β} (hv : v ∈ S) (hw : w ∈ S) (hne : v ≠ w)
    (hinj : Set.InjOn f A) (range : ∀ X ∈ A, f X = ∅ ∨ f X ∈ highSets 3 S)
    (imp : ∀ X ∈ A, v ∈ f X → w ∈ f X) :
    #A + (∑ j ∈ Icc 2 (#S - 2), (#S - 2).choose j) ≤
      1 + ∑ j ∈ Icc 3 #S, (#S).choose j := by
  let R := (S.erase v).erase w
  let B := (highSets 2 R).image (insert v)
  have hnv (X) (hx : X ∈ highSets 2 R) : v ∉ X :=
    fun hm => (mem_erase.mp (mem_erase.mp ((mem_highSets.mp hx).1 hm)).2).1 rfl
  have hcard : #B = #(highSets 2 R) := by
    apply card_image_of_injOn
    intro X hx Y hy he
    have eq := congrArg (fun T : Finset β => T.erase v) he
    simpa [hnv X hx,hnv Y hy] using eq
  have dis : Disjoint (A.image f) B := by
    apply disjoint_left.mpr
    intro Y hy hy'
    obtain ⟨X,hx,rfl⟩ := mem_image.mp hy
    obtain ⟨Z,hz,he⟩ := mem_image.mp hy'
    have hm : v ∈ f X := he ▸ mem_insert_self v Z
    have hh := imp X hx hm
    rw [← he] at hh
    have hwz := (mem_insert.mp hh).resolve_left hne.symm
    exact (mem_erase.mp ((mem_highSets.mp hz).1 hwz)).1 rfl
  have sub : (A.image f) ∪ B ⊆ insert ∅ (highSets 3 S) := by
    intro X hx
    rcases mem_union.mp hx with hx|hx
    · obtain ⟨Y,hy,rfl⟩ := mem_image.mp hx
      exact mem_insert.mpr (range _ hy)
    obtain ⟨Y,hy,rfl⟩ := mem_image.mp hx
    obtain ⟨hs,hk⟩ := mem_highSets.mp hy
    apply mem_insert_of_mem
    apply mem_highSets.mpr
    refine ⟨insert_subset hv (hs.trans ((erase_subset _ _).trans (erase_subset _ _))),?_⟩
    rw [card_insert_of_notMem (hnv Y hy)]
    omega
  have hc := (card_le_card sub).trans (card_insert_le _ _)
  have hR : #R = #S - 2 := by
    have h1 := card_erase_add_one hv
    have h2 := card_erase_add_one (show w ∈ S.erase v from mem_erase.mpr ⟨hne.symm,hw⟩)
    unfold R
    omega
  rw [card_union_of_disjoint dis,card_image_of_injOn hinj,hcard,highSets_card,highSets_card,hR] at hc
  omega

def missingCount (b : ℕ) := ∑ k ∈ Icc 2 (b-3), (b-3).choose k

theorem DominantFailure.corrected_count (h : DominantFailure F i z)
    (st : Strict F) :
    #(avoid (avoid F i) z) + missingCount #(rows (rows F i) z) ≤
      codeCount #(rows (rows F i) z) := by
  let A := avoid (avoid F i) z
  let C := rows (rows F i) z
  obtain ⟨W,hw,u,hu,huw,v,hv,hvw,ne⟩ := h.distinguished st
  have diff : ∃ Y ∈ F, (u ∈ Y ∧ v ∉ Y) ∨ (v ∈ Y ∧ u ∉ Y) := by
    by_contra! hn
    apply ne
    ext Y
    simp only [rows,mem_filter]
    constructor
    · exact fun ⟨hy,hu⟩ => ⟨hy,(hn Y hy).1 hu⟩
    exact fun ⟨hy,hv⟩ => ⟨hy,(hn Y hy).2 hv⟩
  obtain ⟨Y,hy,hdiff⟩ := diff
  obtain ⟨T,ht,hmax⟩ := top_exists st.2.1 ⟨Y,hy⟩
  have top (u : α) (hu : u ∈ F.biUnion id) : u ∈ T := by
    obtain ⟨Z,hz,hu⟩ := mem_biUnion.mp hu
    exact hmax Z hz hu
  obtain ⟨hw,hzw⟩ := mem_filter.mp hw
  obtain ⟨hw,hiw⟩ := mem_filter.mp hw
  have ht' : T ∈ C := mem_filter.mpr ⟨mem_filter.mpr ⟨ht,hmax W hw hiw⟩,hmax W hw hzw⟩
  let S := C.erase T
  have hws : W ∈ S := mem_erase.mpr ⟨by rintro rfl; exact huw (top _ hu),
    mem_filter.mpr ⟨mem_filter.mpr ⟨hw,hiw⟩,hzw⟩⟩
  have hys : W ∪ Y ∈ S := by
    refine mem_erase.mpr ⟨?_,mem_filter.mpr ⟨mem_filter.mpr
      ⟨st.2.1 _ hw _ hy,mem_union_left _ hiw⟩,mem_union_left _ hzw⟩⟩
    intro he
    rcases hdiff with ⟨_,hvy⟩|⟨_,huy⟩
    · have := top _ hv
      rw [← he] at this
      exact (mem_union.mp this).elim hvw hvy
    have := top _ hu
    rw [← he] at this
    exact (mem_union.mp this).elim huw huy
  have neq : W ∪ Y ≠ W := by
    intro he
    rcases hdiff with ⟨huy,_⟩|⟨hvy,_⟩
    · exact huw (he ▸ mem_union_right W huy)
    exact hvw (he ▸ mem_union_right W hvy)
  have range (X : Finset α) (hx : X ∈ A) :
      Excluded C X = ∅ ∨ Excluded C X ∈ highSets 3 S := by
    by_cases he : X = ∅
    · subst X
      simp [Excluded]
    refine .inr (mem_highSets.mpr ⟨?_,(st.three_classes (mem_filter.mp
      (mem_filter.mp hx).1).1 (nonempty_iff_ne_empty.mpr he)).trans
      (h.dominant.record_size st.2.1 hx)⟩)
    intro Z hz
    obtain ⟨hz,hns⟩ := mem_filter.mp hz
    exact mem_erase.mpr ⟨by rintro rfl; exact hns (hmax _ (mem_filter.mp
      (mem_filter.mp hx).1).1),hz⟩
  have imp (X) (_ : X ∈ A) (hx : W ∪ Y ∈ Excluded C X) : W ∈ Excluded C X :=
    mem_filter.mpr ⟨(mem_erase.mp hws).2,fun hs =>
      (mem_filter.mp hx).2 (hs.trans subset_union_left)⟩
  have hh := counted_downsets hys hws neq (h.dominant.excluded_inj st.2.1) range imp
  have hs : #S = #C - 1 := card_erase_of_mem ht'
  have hs' : #S - 2 = #C - 3 := by omega
  rw [hs',hs] at hh
  exact hh

theorem DominantFailure.joint_six (h : DominantFailure F i z)
    (st : Strict F) :
    6 ≤ #(rows (rows F i) z) := by
  have h1 := h.corrected_count st
  have h2 := h.joint
  have h3 := h.more
  by_contra! hn
  have he : #(rows (rows F i) z) = 5 := by omega
  rw [he,show missingCount 5 = 1 from by decide,show codeCount 5 = 6 from by decide] at h1
  omega

end FranklDescent
#print axioms FranklDescent.DominantFailure.corrected_count
#print axioms FranklDescent.DominantFailure.joint_six

/-
# Consolidated necessary conditions in the original family
-/

namespace FranklDescent
open Finset UnionClosed

variable {α : Type*} [DecidableEq α] {F : Finset (Finset α)}

theorem dominant_obstruction [Nonempty α] (hne : F ≠ {∅}) (uc : IsUnionClosed F)
    (fail : ¬∃ i, (1 / 2 : ℚ) * #F ≤ #{X ∈ F | i ∈ X}) :
    ∃ i z, DominantFailure F i z ∧ 6 ≤ #(rows (rows F i) z) ∧
      #(avoid (avoid F i) z) + missingCount #(rows (rows F i) z) ≤
        codeCount #(rows (rows F i) z) ∧
      ∃ W ∈ rows (rows F i) z, ∃ u ∈ F.biUnion id, u ∉ W ∧
        ∃ v ∈ F.biUnion id, v ∉ W ∧ rows F u ≠ rows F v := by
  obtain ⟨i,z,h⟩ := dominant_reduction hne uc fail
  push Not at fail
  have st : Strict F := by
    refine ⟨hne,uc,?_⟩
    intro u
    have hq : 2 * (#(rows F u) : ℚ) < #F := by unfold rows; linarith [fail u]
    exact_mod_cast hq
  exact ⟨i,z,h,h.joint_six st,h.corrected_count st,h.distinguished st⟩

end FranklDescent
#print axioms FranklDescent.dominant_obstruction
