import FormalConjectures.Wikipedia.UnionClosed

/-!
# A balanced covering pair and Frankl's conjecture at small breadth

Author: OpenAI GPT-6, December 2026.

FranklBalance.Best.balance controls the singleton cells of a maximizing
two-point cover at breadth at most two. FranklBalance.Thin.two_thirds
bounds the largest degree among nonempty rows. FranklBalance.one_triple
gives the exact half bound at breadth at most three in the presence of
one nonempty row of size at most three. FranklBalance.gamma_le gives
a projection estimate for any minimal row. FranklBalance.four_or_less
uses it to reach one nonempty row of size at most four. The final
theorem FranklFive.five_or_less reaches size five via the threshold
estimate FranklBalance.tail_le and kernel-checked integer certificates.
-/

/-
# A pair with a large common column in a family of breadth two

A pair covering the nonempty rows, chosen to maximize its double cell,
has at least as many rows in the double cell as in either singleton cell.
Here we work on a family B already stripped of the empty row.
-/

namespace FranklBalance
open Finset UnionClosed

variable {α : Type*} [DecidableEq α]
variable {B E L H : Finset (Finset α)} {x y z : α}

/-- No three rows have three private points. -/
def Thin (B : Finset (Finset α)) : Prop :=
  ∀ (x y z : α) (U V W : Finset α), U ∈ B → V ∈ B → W ∈ B →
    x ∈ U → y ∉ U → z ∉ U → y ∈ V → z ∉ V → x ∉ V →
    z ∈ W → x ∉ W → y ∉ W → False

def Common (B : Finset (Finset α)) (x : α) := ∀ U ∈ B, x ∈ U

def Covers (B : Finset (Finset α)) (x y : α) := ∀ U ∈ B, x ∈ U ∨ y ∈ U

def single (B : Finset (Finset α)) (x y : α) := B.filter fun U => x ∈ U ∧ y ∉ U

def both (B : Finset (Finset α)) (x y : α) := B.filter fun U => x ∈ U ∧ y ∈ U

structure Best (B : Finset (Finset α)) (x y : α) : Prop where
  cover : Covers B x y
  no : ∀ z, ¬ Common B z
  max : ∀ a b, Covers B a b → #(both B a b) ≤ #(both B x y)

lemma both_comm (B : Finset (Finset α)) (x y : α) : both B x y = both B y x := by
  ext
  simp [both,and_comm]

lemma Best.swap (h : Best B x y) : Best B y x :=
  ⟨fun U hu => (h.cover U hu).symm,h.no,fun a b hc => by rw [both_comm B y]; exact h.max a b hc⟩

lemma Best.different (h : Best B x y) : x ≠ y := by
  rintro rfl
  exact h.no x (fun U hU => or_self_iff.mp (h.cover U hU))

lemma Best.witness (h : Best B x y) : (single B x y).Nonempty := by
  have hy := h.no y
  unfold Common at hy
  push Not at hy
  obtain ⟨U,hU,hn⟩ := hy
  exact ⟨U,mem_filter.mpr ⟨hU,(h.cover _ hU).resolve_right hn,hn⟩⟩

lemma Best.active (h : Best B x y) : x ∈ B.biUnion id := by
  obtain ⟨U,hU⟩ := h.witness
  have hi := mem_filter.mp hU
  exact mem_biUnion.mpr ⟨U,hi.1,hi.2.1⟩

lemma Thin.cover (thin : Thin B) (hne : ∀ U ∈ B, U.Nonempty) (hB : B.Nonempty)
    (hn : ∀ z, ¬ Common B z) :
    ∃ x ∈ B.biUnion id, ∃ y ∈ B.biUnion id, Covers B x y := by
  classical
  let S := B.biUnion id
  let wins (D : Finset α) := ∀ U ∈ B, ∃ a ∈ D, a ∈ U
  let C := S.powerset.filter wins
  have hs : S ∈ C := by
    refine mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,?_⟩
    intro U hU
    obtain ⟨a,ha⟩ := hne U hU
    exact ⟨a,mem_biUnion.mpr ⟨U,hU,ha⟩,ha⟩
  obtain ⟨D,hD,hmin⟩ := exists_min_image C card ⟨S,hs⟩
  obtain ⟨hd,hc⟩ := mem_filter.mp hD
  have hu := mem_powerset.mp hd
  have priv (i : α) (hi : i ∈ D) : ∃ U ∈ B, i ∈ U ∧ ∀ j ∈ D, j ∈ U → j = i := by
    have h' : ¬ ∀ U ∈ B, ∃ j ∈ D.erase i, j ∈ U := by
      intro hh
      have hsnd := (erase_subset i D).trans hu
      exact (card_erase_lt_of_mem hi).not_ge
        (hmin _ (mem_filter.mpr ⟨mem_powerset.mpr hsnd,hh⟩))
    push Not at h'
    obtain ⟨U,hU,hi'⟩ := h'
    have only (j : α) (hj : j ∈ D) (hh : j ∈ U) : j = i := by
      by_contra he
      exact hi' j (mem_erase.mpr ⟨he,hj⟩) hh
    obtain ⟨j,hj,hju⟩ := hc U hU
    exact ⟨U,hU,only j hj hju ▸ hju,only⟩
  have hle : #D ≤ 2 := by
    by_contra! hh
    obtain ⟨T,ht,ht'⟩ := exists_subset_card_eq (show 3 ≤ #D by omega)
    obtain ⟨x,y,z,hxy,hxz,hyz,rfl⟩ := card_eq_three.mp ht'
    have hx := ht (show x ∈ ({x,y,z} : Finset α) by simp)
    have hy := ht (show y ∈ ({x,y,z} : Finset α) by simp)
    have hz := ht (show z ∈ ({x,y,z} : Finset α) by simp)
    obtain ⟨U,hU,hxU,pU⟩ := priv x hx
    obtain ⟨V,hV,hyV,pV⟩ := priv y hy
    obtain ⟨W,hW,hzW,pW⟩ := priv z hz
    exact thin x y z U V W hU hV hW hxU (fun h => hxy (pU _ hy h).symm)
      (fun h => hxz (pU _ hz h).symm) hyV (fun h => hyz (pV _ hz h).symm)
      (fun h => hxy (pV _ hx h)) hzW (fun h => hxz (pW _ hx h)) (fun h => hyz (pW _ hy h))
  have h₂ : #D = 2 := by
    obtain ⟨U,hU⟩ := hB
    obtain ⟨x,hx,_⟩ := hc U hU
    have hpos := card_pos.mpr (show D.Nonempty from ⟨x,hx⟩)
    by_contra he
    obtain ⟨z,hz⟩ := card_eq_one.mp (show #D = 1 by omega)
    apply hn z
    intro V hV
    obtain ⟨i,hi,hiv⟩ := hc V hV
    exact mem_singleton.mp (hz ▸ hi : i ∈ ({z} : Finset α)) ▸ hiv
  obtain ⟨x,y,_,he⟩ := card_eq_two.mp h₂
  refine ⟨x,hu (by simp [he]),y,hu (by simp [he]),?_⟩
  intro U hU
  obtain ⟨i,hi,hU'⟩ := hc U hU
  rw [he,mem_insert,mem_singleton] at hi
  rcases hi with rfl | rfl <;> tauto

lemma Thin.best (thin : Thin B) (hne : ∀ U ∈ B, U.Nonempty) (hB : B.Nonempty)
    (hn : ∀ z, ¬ Common B z) : ∃ x y, Best B x y := by
  classical
  let S := B.biUnion id
  let C := (S ×ˢ S).filter fun xy => Covers B xy.1 xy.2
  obtain ⟨x,hx,y,hy,hxy⟩ := thin.cover hne hB hn
  have hc : C.Nonempty :=
    ⟨(x,y),mem_filter.mpr ⟨mem_product.mpr ⟨hx,hy⟩,hxy⟩⟩
  obtain ⟨⟨a,b⟩,hm,hmax⟩ := exists_max_image C (fun p => #(both B p.1 p.2)) hc
  refine ⟨a,b,(mem_filter.mp hm).2,hn,?_⟩
  intro i j h
  have act (k : α) (hk : ∀ U ∈ B, k ∈ U ∨ j ∈ U) : k ∈ S := by
    have hj' := hn j
    unfold Common at hj'
    push Not at hj'
    obtain ⟨U,hU,hj⟩ := hj'
    exact mem_biUnion.mpr ⟨U,hU,(hk U hU).resolve_right hj⟩
  have hi' := hn i
  unfold Common at hi'
  push Not at hi'
  obtain ⟨U,hU,hi⟩ := hi'
  have hj : j ∈ S := mem_biUnion.mpr ⟨U,hU,(h U hU).resolve_left hi⟩
  exact hmax (i,j) (mem_filter.mpr ⟨mem_product.mpr ⟨act i h,hj⟩,h⟩)

end FranklBalance
#print axioms FranklBalance.Thin.best

/-
# Charging the rows that see a point forced on the opposite side

An exchange of one covering point bounds each individual charge. For
two incomparable columns on one side, the available rows in the double
cell are disjoint, by the absence of three private points.
-/

namespace FranklBalance
open Finset UnionClosed
variable {α : Type*} [DecidableEq α]
variable {B : Finset (Finset α)} {x y z w : α}

def col (E : Finset (Finset α)) (z : α) := E.filter (z ∈ ·)

def gap (H : Finset (Finset α)) (z : α) := H.filter (z ∉ ·)

def sees (E : Finset (Finset α)) (C : Finset α) := E.filter fun U => ∃ z ∈ C, z ∈ U

def lacks (H : Finset (Finset α)) (C : Finset α) := H.filter fun U => ∃ z ∈ C, z ∉ U

lemma Best.price (h : Best B x y) (hz : Common (single B x y) z) :
    #(col (single B y x) z) ≤ #(gap (both B x y) z) := by
  have ht : Covers B z y := by
    intro U hU
    by_cases he : y ∈ U
    · exact Or.inr he
    exact Or.inl (hz U (mem_filter.mpr ⟨hU,(h.cover U hU).resolve_right he,he⟩))
  have hu : col (single B y x) z ∪ col (both B x y) z ⊆ both B z y := by
    intro U hU
    simp only [mem_union,col,single,both,mem_filter] at hU ⊢
    tauto
  have hd : Disjoint (col (single B y x) z) (col (both B x y) z) := by
    apply disjoint_left.mpr
    intro U hu hv
    exact (mem_filter.mp (mem_filter.mp hu).1).2.2 (mem_filter.mp (mem_filter.mp hv).1).2.1
  have hp := (card_le_card hu).trans (h.max z y ht)
  rw [card_union_of_disjoint hd] at hp
  have he : #(col (both B x y) z) + #(gap (both B x y) z) = #(both B x y) :=
    card_filter_add_card_filter_not _
  omega

lemma exclusive {E : Finset (Finset α)} (h : ¬ col E z ⊆ col E w) :
    ∃ U ∈ E, z ∈ U ∧ w ∉ U := by
  obtain ⟨U,hu,hv⟩ := not_subset.mp h
  exact ⟨U,(mem_filter.mp hu).1,(mem_filter.mp hu).2,fun hw =>
    hv (mem_filter.mpr ⟨(mem_filter.mp hu).1,hw⟩)⟩

lemma Thin.separate (thin : Thin B)
    (hzw : ¬ col (single B y x) z ⊆ col (single B y x) w)
    (hwz : ¬ col (single B y x) w ⊆ col (single B y x) z) :
    Disjoint (gap (both B x y) z) (gap (both B x y) w) := by
  obtain ⟨U,hU,hzU,hwU⟩ := exclusive hzw
  obtain ⟨V,hV,hwV,hzV⟩ := exclusive hwz
  obtain ⟨hu,_,hxU⟩ := mem_filter.mp hU
  obtain ⟨hv,_,hxV⟩ := mem_filter.mp hV
  apply disjoint_left.mpr
  intro W hz hw
  obtain ⟨hW,hzW⟩ := mem_filter.mp hz
  obtain ⟨hw',hxW,_⟩ := mem_filter.mp hW
  exact thin z w x U V W hu hv hw' hzU hwU hxU hwV hxV hzV hxW hzW (mem_filter.mp hw).2

lemma Best.pay (h : Best B x y) (thin : Thin B) (C : Finset α)
    (hc : ∀ z ∈ C, Common (single B x y) z) :
    #(sees (single B y x) C) ≤ #(lacks (both B x y) C) := by
  induction C using Finset.strongInductionOn with
  | _ C ih =>
    rcases C.eq_empty_or_nonempty with rfl | hn
    · simp [sees]
    let E := single B y x
    let H := both B x y
    obtain ⟨z,hz,hmax⟩ := exists_max_image C (fun w => #(col E w)) hn
    let D := C.filter (fun w => ¬ col E w ⊆ col E z)
    have hs : D ⊆ C := filter_subset _ _
    have hd : D ⊂ C := (ssubset_iff_of_subset hs).mpr
      ⟨z,hz,fun h' => (mem_filter.mp h').2 Subset.rfl⟩
    have he : sees E C ⊆ col E z ∪ sees E D := by
      intro U hU
      obtain ⟨hu,w,hw,hwU⟩ := mem_filter.mp hU
      by_cases h' : col E w ⊆ col E z
      · exact mem_union_left _ (h' (mem_filter.mpr ⟨hu,hwU⟩))
      · exact mem_union_right _ (mem_filter.mpr ⟨hu,w,mem_filter.mpr ⟨hw,h'⟩,hwU⟩)
    have hh : gap H z ∪ lacks H D ⊆ lacks H C := by
      intro U hU
      rcases mem_union.mp hU with hu | hu
      · exact mem_filter.mpr ⟨(mem_filter.mp hu).1,z,hz,(mem_filter.mp hu).2⟩
      · obtain ⟨hv,w,hw,hwU⟩ := mem_filter.mp hu
        exact mem_filter.mpr ⟨hv,w,hs hw,hwU⟩
    have hj : Disjoint (gap H z) (lacks H D) := by
      apply disjoint_left.mpr
      intro U hu hv
      obtain ⟨hU,w,hw,hwU⟩ := mem_filter.mp hv
      obtain ⟨hwc,hwn⟩ := mem_filter.mp hw
      have h' : ¬ col E z ⊆ col E w := by
        intro hl
        exact hwn (eq_of_subset_of_card_le hl (hmax w hwc)).symm.subset
      exact disjoint_left.mp (thin.separate h' hwn) hu (mem_filter.mpr ⟨hU,hwU⟩)
    calc
      _ ≤ #(col E z ∪ sees E D) := card_le_card he
      _ ≤ #(col E z) + #(sees E D) := card_union_le _ _
      _ ≤ #(gap H z) + #(lacks H D) :=
        Nat.add_le_add (h.price (hc z hz)) (ih _ hd fun w hw => hc w (hs hw))
      _ = #(gap H z ∪ lacks H D) := (card_union_of_disjoint hj).symm
      _ ≤ _ := card_le_card hh

end FranklBalance
#print axioms FranklBalance.Best.pay

/-
# Injecting the remaining singleton rows into the double cell

After omitting all rows seeing a point common on the opposite side,
two incomparable extensions of the same row would give three private
points. For a row that has a strict extension, avoid one new point of
a minimal extension. Adjoining a row on the opposite side that misses
this point then uniquely encodes the original row.
-/

namespace FranklBalance
open Finset UnionClosed
variable {α : Type*} [DecidableEq α]
variable {B : Finset (Finset α)} {x y z : α} {U V W : Finset α}

def roots (B : Finset (Finset α)) (x y : α) :=
  ((single B y x).biUnion id).filter fun z => ∀ U ∈ single B x y, z ∈ U

def free (B : Finset (Finset α)) (x y : α) :=
  single B y x \ sees (single B y x) (roots B x y)

lemma root_common (hz : z ∈ roots B x y) : Common (single B x y) z :=
  (mem_filter.mp hz).2

lemma free_single (h : U ∈ free B x y) : U ∈ single B y x := (mem_sdiff.mp h).1

lemma opposite (h : U ∈ free B x y) (hz : z ∈ U) :
    ∃ V ∈ single B x y, z ∉ V := by
  by_contra! hc
  have hr : z ∈ roots B x y :=
    mem_filter.mpr ⟨mem_biUnion.mpr ⟨U,free_single h,hz⟩,hc⟩
  exact (mem_sdiff.mp h).2 (mem_filter.mpr ⟨free_single h,z,hr,hz⟩)

lemma free_union (uc : IsUnionClosed B) (hU : U ∈ free B x y) (hV : V ∈ free B x y) :
    U ∪ V ∈ free B x y := by
  obtain ⟨hu,hyu,hxu⟩ := mem_filter.mp (free_single hU)
  obtain ⟨hv,_,hxv⟩ := mem_filter.mp (free_single hV)
  refine mem_sdiff.mpr ⟨mem_filter.mpr
    ⟨uc U hu V hv,mem_union_left _ hyu,by simp [hxu,hxv]⟩,?_⟩
  intro hs
  obtain ⟨_,z,hz,h⟩ := mem_filter.mp hs
  rcases mem_union.mp h with he | he
  · exact (mem_sdiff.mp hU).2 (mem_filter.mpr ⟨free_single hU,z,hz,he⟩)
  · exact (mem_sdiff.mp hV).2 (mem_filter.mpr ⟨free_single hV,z,hz,he⟩)

lemma Thin.linear (thin : Thin B) (hU : U ∈ free B x y) (hV : V ∈ free B x y)
    (hW : W ∈ free B x y) (huv : U ⊆ V) (huw : U ⊆ W) : V ⊆ W ∨ W ⊆ V := by
  by_contra! hh
  obtain ⟨z,hzv,hzw⟩ := not_subset.mp hh.1
  obtain ⟨w,hww,hwv⟩ := not_subset.mp hh.2
  obtain ⟨A,hA,hza⟩ := opposite hV hzv
  obtain ⟨D,hD,hwd⟩ := opposite hW hww
  obtain ⟨ha,hxa,hya⟩ := mem_filter.mp hA
  obtain ⟨hd,hxd,hyd⟩ := mem_filter.mp hD
  obtain ⟨hu,hyu,_⟩ := mem_filter.mp (free_single hU)
  obtain ⟨hv,_,hxv⟩ := mem_filter.mp (free_single hV)
  obtain ⟨hw,_,hxw⟩ := mem_filter.mp (free_single hW)
  have hit (X : Finset α) (hx : X ∈ B) (hxx : x ∈ X) : z ∈ X ∨ w ∈ X := by
    by_contra! ho
    exact thin z w x V W X hv hw hx hzv hwv hxv hww hxw hzw hxx ho.1 ho.2
  exact thin y w z U A D hu ha hd hyu (fun he => hwv (huv he)) (fun he => hzw (huw he))
    ((hit _ ha hxa).resolve_left hza) hza hya ((hit _ hd hxd).resolve_right hwd) hyd hwd

lemma Best.encode (h : Best B x y) (uc : IsUnionClosed B) (thin : Thin B)
    (hU : U ∈ free B x y) :
    ∃ A ∈ single B x y, ∀ W ∈ free B x y, W ⊆ U ∪ A → W ⊆ U := by
  let T := (free B x y).filter (U ⊂ ·)
  rcases T.eq_empty_or_nonempty with he | hn
  · obtain ⟨A,hA⟩ := h.witness
    refine ⟨A,hA,fun W hW _ => ?_⟩
    by_contra hs
    have ht : U ∪ W ∈ T := mem_filter.mpr
      ⟨free_union uc hU hW,subset_union_left,fun h' => hs (subset_union_right.trans h')⟩
    exact notMem_empty _ (he ▸ ht)
  obtain ⟨V,hV,hm⟩ := exists_min_image T card hn
  obtain ⟨hv,huv⟩ := mem_filter.mp hV
  obtain ⟨z,hzv,hzu⟩ := (ssubset_iff_of_subset huv.1).mp huv
  obtain ⟨A,hA,hza⟩ := opposite hv hzv
  refine ⟨A,hA,fun W hW hs => ?_⟩
  by_contra hwu
  have hw := free_union uc hU hW
  have ht : U ∪ W ∈ T := mem_filter.mpr
    ⟨hw,subset_union_left,fun h' => hwu (subset_union_right.trans h')⟩
  have hsub : V ⊆ U ∪ W := by
    rcases thin.linear hU hv hw huv.1 subset_union_left with hl | hl
    · exact hl
    · exact (eq_of_subset_of_card_le hl (hm _ ht)).symm.subset
  exact (mem_union.mp ((union_subset subset_union_left hs) (hsub hzv))).elim hzu hza

lemma Best.inject (h : Best B x y) (uc : IsUnionClosed B) (thin : Thin B) :
    #(free B x y) ≤ #(both B x y \ lacks (both B x y) (roots B x y)) := by
  choose! A ha hp using fun U (hU : U ∈ free B x y) => h.encode uc thin hU
  apply card_le_card_of_injOn (fun U => U ∪ A U)
  · intro U hU
    obtain ⟨hu,hy,_⟩ := mem_filter.mp (free_single hU)
    obtain ⟨hv,hx,_⟩ := mem_filter.mp (ha U hU)
    refine mem_sdiff.mpr ⟨mem_filter.mpr
      ⟨uc _ hu _ hv,mem_union_right _ hx,mem_union_left _ hy⟩,?_⟩
    intro hl
    obtain ⟨_,z,hz,hne⟩ := mem_filter.mp hl
    exact hne (mem_union_right U (root_common hz _ (ha U hU)))
  · intro U hU V hV he
    change U ∪ A U = V ∪ A V at he
    exact Subset.antisymm (hp V hV U hU (he ▸ subset_union_left))
      (hp U hU V hV (he.symm ▸ subset_union_left))

/-- In any maximizing pair, neither singleton cell is larger than
the common cell. Apply to the swapped pair for the other side. -/
theorem Best.balance (h : Best B x y) (uc : IsUnionClosed B) (thin : Thin B) :
    #(single B y x) ≤ #(both B x y) := by
  have ha := h.pay thin (roots B x y) (fun _ => root_common)
  have hb := h.inject uc thin
  have hs : sees (single B y x) (roots B x y) ⊆ single B y x := filter_subset _ _
  have ht : lacks (both B x y) (roots B x y) ⊆ both B x y := filter_subset _ _
  have hc := card_le_card hs
  have hd := card_le_card ht
  rw [free,card_sdiff_of_subset hs,card_sdiff_of_subset ht] at hb
  omega

end FranklBalance
#print axioms FranklBalance.Best.balance

/- A two-thirds point among the nonempty rows at breadth two. -/

namespace FranklBalance
open Finset UnionClosed
variable {α : Type*} [DecidableEq α] {B : Finset (Finset α)} {x y : α}

lemma Best.whole (h : Best B x y) :
    #B = #(single B x y) + #(single B y x) + #(both B x y) := by
  have eq : B = single B x y ∪ single B y x ∪ both B x y := by
    ext U
    have := h.cover U
    simp only [single,both,mem_union,mem_filter]
    tauto
  have hd : Disjoint (single B x y) (single B y x) := by
    simp only [disjoint_left,single,mem_filter]
    tauto
  have hd' : Disjoint (single B x y ∪ single B y x) (both B x y) := by
    simp only [disjoint_left,single,both,mem_union,mem_filter]
    tauto
  exact (congrArg card eq).trans (by rw [card_union_of_disjoint hd',card_union_of_disjoint hd])

lemma column (B : Finset (Finset α)) (x y : α) :
    #(col B x) = #(single B x y) + #(both B x y) := by
  have eq : col B x = single B x y ∪ both B x y := by
    ext U
    simp only [col,single,both,mem_union,mem_filter]
    tauto
  have hd : Disjoint (single B x y) (both B x y) := by
    simp only [disjoint_left,single,both,mem_filter]
    tauto
  exact (congrArg card eq).trans (card_union_of_disjoint hd)

theorem Best.third (h : Best B x y) (uc : IsUnionClosed B) (thin : Thin B) :
    #B ≤ 3 * #(both B x y) := by
  have hl := h.swap.balance uc thin
  rw [both_comm B y] at hl
  have hr := h.balance uc thin
  have := h.whole
  omega

theorem Thin.two_thirds (thin : Thin B) (uc : IsUnionClosed B) (hB : B.Nonempty)
    (hne : ∀ U ∈ B, U.Nonempty) : ∃ x, 2 * #B ≤ 3 * #(B.filter (x ∈ ·)) := by
  by_cases h : ∃ z, Common B z
  · obtain ⟨z,hz⟩ := h
    refine ⟨z,?_⟩
    rw [filter_true_of_mem hz]
    omega
  push Not at h
  obtain ⟨x,y,hxy⟩ := thin.best hne hB h
  have ht := hxy.third uc thin
  have hw := hxy.whole
  have hx := column B x y
  have hy := column B y x
  rw [both_comm B y] at hy
  by_cases he : 2 * #B ≤ 3 * #(col B x)
  · exact ⟨x,he⟩
  exact ⟨y,show 2 * #B ≤ 3 * #(col B y) by omega⟩

def credit (x y : α) (U : Finset α) : ℤ := 6 * (if x ∈ U ∧ y ∈ U then 1 else 0) - 2

lemma Best.credit_nonneg (h : Best B x y) (uc : IsUnionClosed B) (thin : Thin B) :
    0 ≤ ∑ U ∈ B, credit x y U := by
  have ht := h.third uc thin
  simp only [credit,sum_sub_distrib,← mul_sum,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  unfold both at ht
  omega

end FranklBalance
#print axioms FranklBalance.Thin.two_thirds
#print axioms FranklBalance.Best.third

/-
# Local certificates for two disjoint transversals

The family on a fixed outside trace is union closed and contains
the whole selected row. A small set of integer linear inequalities
will control every such local family.
-/
namespace FranklBalanceFiber
open Finset UnionClosed

variable {α : Type*} [DecidableEq α] {F A : Finset (Finset α)} {R X Y Z : Finset α}

structure Local (A : Finset (Finset α)) (R : Finset α) : Prop where
  closed : IsUnionClosed A
  small : ∀ s ∈ A, s ⊆ R
  top : R ∈ A

def Meet (A : Finset (Finset α)) (P : Finset α) : Prop :=
  ∀ s ∈ A, ∃ x ∈ s, x ∈ P

def value (A : Finset (Finset α)) (X : Finset α) : ℤ :=
  if X ∈ A then 1 else 0

def gain (A : Finset (Finset α)) (n c d : ℤ) : ℤ :=
  ∑ X ∈ A, (c * (2 * (#X : ℤ) - n) + d)

lemma Local.expand (h : Local A R) (n c d : ℤ) :
    gain A n c d = ∑ X ∈ R.powerset, (c * (2 * (#X : ℤ) - n) + d) * value A X := by
  have he : R.powerset.filter (· ∈ A) = A := by
    ext X
    rw [mem_filter,mem_powerset]
    exact ⟨And.right,fun hx => ⟨h.small X hx,hx⟩⟩
  unfold gain value
  simp only [mul_ite,mul_one,mul_zero,← sum_filter,he]

lemma local_top (h : Local A R) : value A R = 1 := by simp [value,h.top]

lemma zero_of_miss (h : Meet A R) (X : Finset α) (hx : ∀ x ∈ X, x ∉ R) :
    value A X = 0 := by
  have hn : X ∉ A := by
    intro hX
    obtain ⟨x,hx',hxr⟩ := h X hX
    exact hx x hx' hxr
  simp [value,hn]

lemma vnn (A : Finset (Finset α)) (X : Finset α) : 0 ≤ value A X := by
  unfold value
  split <;> decide

lemma vle (A : Finset (Finset α)) (X : Finset α) : value A X ≤ 1 := by
  unfold value
  split <;> decide

lemma vor (A : Finset (Finset α)) (X : Finset α) : value A X = 0 ∨ value A X = 1 := by
  unfold value
  split <;> simp

lemma vunion (uc : IsUnionClosed A) (X Y Z : Finset α) (he : X ∪ Y = Z) :
    value A X + value A Y ≤ value A Z + 1 := by
  by_cases hx : X ∈ A
  · by_cases hy : Y ∈ A
    · have hz : Z ∈ A := he ▸ uc _ hx _ hy
      simp [value,hx,hy,hz]
    have hu := vnn A Z
    simp only [value,if_pos hx,if_neg hy] at *
    omega
  have hu := vnn A Z
  have hv := vle A Y
  simp only [value,if_neg hx] at *
  omega

end FranklBalanceFiber
#print axioms FranklBalanceFiber.Local.expand
#print axioms FranklBalanceFiber.vunion

/-
# Lifting a local score to Frankl's bound

Split the rows by their trace outside a selected minimal row R.
Every nonempty outside trace must pass the corresponding certificate.
The empty outside trace costs at most twice the external weight.
-/
namespace FranklBalanceFiber
open Finset UnionClosed

variable {α : Type*} [DecidableEq α] {F A : Finset (Finset α)}
  {R S P Y : Finset α}

def Rare (F : Finset (Finset α)) := ∀ i : α, 2 * #{X ∈ F | i ∈ X} < #F

def Hits (F : Finset (Finset α)) (P : Finset α) :=
  ∀ X ∈ F, X.Nonempty → ∃ i ∈ X, i ∈ P

structure Atom (F : Finset (Finset α)) (R : Finset α) : Prop where
  mem : R ∈ F
  ne : R.Nonempty
  minimal : ∀ X ∈ F, X.Nonempty → X ⊆ R → X = R

def weight (S X : Finset α) : ℤ := 2 * (#(X ∩ S) : ℤ) - #S

lemma weight_bound (hr : Rare F) (S : Finset α) :
    (∑ X ∈ F, weight S X) ≤ -(#S : ℤ) := by
  have he (X : Finset α) :
      weight S X = ∑ i ∈ S, (2 * (if i ∈ X then (1:ℤ) else 0) - 1) := by
    simp [weight,sum_sub_distrib,inter_comm,mul_comm]
  simp_rw [he]
  rw [sum_comm]
  calc
    _ ≤ ∑ _i ∈ S, (-1:ℤ) := by
      apply sum_le_sum
      intro i _
      have hi := hr i
      simp only [sum_sub_distrib,← mul_sum,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
      omega
    _ = _ := by simp

def cuts (F : Finset (Finset α)) (R : Finset α) := F.image (· \ R)
def slot (F : Finset (Finset α)) (R Y : Finset α) := F.filter (fun X => X \ R = Y)
def pieces (F : Finset (Finset α)) (R Y : Finset α) :=
  (slot F R Y).image (· ∩ R)

lemma pieces_local (uc : IsUnionClosed F) (h : Atom F R) (hy : Y ∈ cuts F R) :
    Local (pieces F R Y) R := by
  constructor
  · intro s hs t ht
    obtain ⟨X,hX,rfl⟩ := mem_image.mp hs
    obtain ⟨Z,hZ,rfl⟩ := mem_image.mp ht
    obtain ⟨hX,hx⟩ := mem_filter.mp hX
    obtain ⟨hZ,hz⟩ := mem_filter.mp hZ
    refine mem_image.mpr ⟨X ∪ Z,mem_filter.mpr ⟨uc X hX Z hZ,?_⟩,union_inter_distrib_right _ _ _⟩
    rw [union_sdiff_distrib,hx,hz,union_idempotent]
  · intro s hs
    obtain ⟨_,_,rfl⟩ := mem_image.mp hs
    exact inter_subset_right
  obtain ⟨X,hX,rfl⟩ := mem_image.mp hy
  refine mem_image.mpr ⟨X ∪ R,mem_filter.mpr ⟨uc X hX R h.mem,union_sdiff_right _ _⟩,?_⟩
  exact inter_eq_right.mpr subset_union_right

lemma pieces_meet (hh : Hits F P) (hn : Y.Nonempty) (hs : ∀ i ∈ P, i ∉ Y)
    {T : Finset α} (ht : ∀ i ∈ P, i ∈ R → i ∈ T) : Meet (pieces F R Y) T := by
  intro s h
  obtain ⟨X,hX,rfl⟩ := mem_image.mp h
  obtain ⟨hf,rfl⟩ := mem_filter.mp hX
  obtain ⟨j,hj⟩ := hn
  obtain ⟨i,hi,hp⟩ := hh X hf ⟨j,(mem_sdiff.mp hj).1⟩
  have hr : i ∈ R := by
    by_contra he
    exact hs i hp (mem_sdiff.mpr ⟨hi,he⟩)
  exact ⟨i,mem_inter.mpr ⟨hi,hr⟩,ht i hp hr⟩

lemma cuts_disjoint (hy : Y ∈ cuts F R) : Disjoint R Y := by
  obtain ⟨X,_,rfl⟩ := mem_image.mp hy
  exact disjoint_sdiff_self_right

lemma transfer (F : Finset (Finset α)) (hd : Disjoint R S) (c d : ℤ) :
    ∑ X ∈ F, (c * weight R X + d * weight S X) =
      ∑ Y ∈ cuts F R, gain (pieces F R Y) (#R : ℤ) c (d * weight S Y) := by
  have hm (X : Finset α) (hx : X ∈ F) : X \ R ∈ cuts F R := mem_image_of_mem _ hx
  rw [← sum_fiberwise_of_maps_to hm]
  apply sum_congr rfl
  intro Y _
  rw [gain,pieces,sum_image]
  · apply sum_congr rfl
    intro X hx
    have he : X ∩ S = Y ∩ S := by
      have hy := (mem_filter.mp hx).2
      rw [← hy]
      ext i
      simp only [mem_inter,mem_sdiff]
      exact ⟨fun h => ⟨⟨h.1,fun hr => disjoint_left.mp hd hr h.2⟩,h.2⟩,
        fun h => ⟨h.1.1,h.2⟩⟩
    simp only [weight,he]
  intro X hx Z hz he
  have hX := (mem_filter.mp hx).2
  change X ∩ R = Z ∩ R at he
  have hZ := (mem_filter.mp hz).2
  calc
    X = X \ R ∪ X ∩ R := (sdiff_union_inter _ _).symm
    _ = Z \ R ∪ Z ∩ R := by rw [hX,hZ,he]
    _ = Z := sdiff_union_inter _ _

lemma empty_slot (h : Atom F R) :
    pieces F R ∅ = {R} ∨ pieces F R ∅ = {∅,R} := by
  have ht : R ∈ pieces F R ∅ := mem_image.mpr
    ⟨R,mem_filter.mpr ⟨h.mem,by simp⟩,inter_self _⟩
  have he (s : Finset α) (hs : s ∈ pieces F R ∅) : s = ∅ ∨ s = R := by
    obtain ⟨X,hX,rfl⟩ := mem_image.mp hs
    obtain ⟨hX,hx⟩ := mem_filter.mp hX
    have hu := sdiff_eq_empty_iff_subset.mp hx
    rw [inter_eq_left.mpr hu]
    exact or_iff_not_imp_left.mpr fun hn => h.minimal X hX (nonempty_iff_ne_empty.mpr hn) hu
  by_cases hn : ∅ ∈ pieces F R ∅
  · right
    ext s
    rw [mem_insert,mem_singleton]
    exact ⟨he s,fun e => e.elim (fun e => e.symm ▸ hn) (fun e => e.symm ▸ ht)⟩
  left
  ext s
  rw [mem_singleton]
  exact ⟨fun hs => (he s hs).resolve_left (fun e => hn (e ▸ hs)),fun e => e.symm ▸ ht⟩

lemma empty_lower (h : Atom F R) (S : Finset α) {c d : ℤ} (hc : 0 ≤ c) (hd : 0 ≤ d) :
    -(2*d*#S) ≤ gain (pieces F R ∅) (#R : ℤ) c (d * weight S ∅) := by
  have he : (∅ : Finset α) ≠ R := h.ne.ne_empty.symm
  rcases empty_slot h with hs | hs
  · rw [hs,gain,sum_singleton]
    simp only [weight,empty_inter,card_empty,Nat.cast_zero]
    nlinarith [mul_nonneg hc (Int.natCast_nonneg #R),mul_nonneg hd (Int.natCast_nonneg #S)]
  rw [hs,gain,sum_insert (show ∅ ∉ ({R} : Finset (Finset α)) by simp [he]),sum_singleton]
  simp only [weight,empty_inter,card_empty,Nat.cast_zero]
  exact le_of_eq (by ring)

theorem via_fibers (h : Atom F R) (hr : Rare F) (hd : Disjoint R S)
    {c d : ℤ} (hc : 0 ≤ c) (hd' : 0 ≤ d) (hgt : d * #S < c * #R)
    (hl : ∀ Y ∈ cuts F R, Y.Nonempty →
      0 ≤ gain (pieces F R Y) (#R : ℤ) c (d * weight S Y)) : False := by
  have ht : ∅ ∈ cuts F R := mem_image.mpr ⟨R,h.mem,by simp⟩
  have hu := transfer F hd c d
  rw [sum_add_distrib,← mul_sum,← mul_sum] at hu
  have h₁ := mul_le_mul_of_nonneg_left (weight_bound hr R) hc
  have h₂ := mul_le_mul_of_nonneg_left (weight_bound hr S) hd'
  have hw : 0 ≤ ∑ Y ∈ (cuts F R).erase ∅, gain (pieces F R Y) (#R : ℤ) c (d * weight S Y) :=
    sum_nonneg fun Y hy => hl Y (mem_erase.mp hy).2 (nonempty_iff_ne_empty.mpr (mem_erase.mp hy).1)
  have hb := empty_lower h S hc hd'
  rw [← add_sum_erase _ _ ht] at hu
  linarith

end FranklBalanceFiber
#print axioms FranklBalanceFiber.transfer
#print axioms FranklBalanceFiber.via_fibers

namespace FranklBalanceFiber
open Finset UnionClosed
variable {α : Type*} [DecidableEq α] {F : Finset (Finset α)} {R S : Finset α}

lemma no_external (h : Atom F R) (hr : Rare F)
    (hl : ∀ Y ∈ cuts F R, Y.Nonempty → 0 ≤ gain (pieces F R Y) (#R : ℤ) 1 0) :
    False := by
  have hpos : (0:ℤ) < #R := by exact_mod_cast card_pos.mpr h.ne
  refine via_fibers (S:=∅) (c:=1) (d:=0) h hr (by simp) (by decide) (by decide)
    (by simpa using hpos) ?_
  intro Y hy hn
  simpa using hl Y hy hn

lemma short (h : Atom F R) (uc : IsUnionClosed F) (hr : Rare F) (hk : #R ≤ 2) :
    False := by
  apply no_external h hr
  intro Y hy _
  have hh := pieces_local uc h hy
  have hpos := card_pos.mpr h.ne
  by_cases he : #R = 1
  · obtain ⟨a,rfl⟩ := card_eq_one.mp he
    rw [hh.expand]
    have hs (f : Finset α → ℤ) : (∑ t ∈ ({a} : Finset α).powerset, f t) = f ∅ + f {a} := by
      simpa using sum_powerset_insert (notMem_empty a) f
    rw [hs]
    norm_num [local_top hh]
    linarith only [vle (pieces F {a} Y) ∅]
  obtain ⟨a,b,hab,rfl⟩ := card_eq_two.mp (show #R = 2 by omega)
  rw [hh.expand]
  have ha : a ∉ ({b} : Finset α) := by simp [hab]
  have hs (f : Finset α → ℤ) : (∑ t ∈ ({b} : Finset α).powerset, f t) = f ∅ + f {b} := by
    simpa using sum_powerset_insert (notMem_empty b) f
  simp only [sum_powerset_insert ha,hs,insert_empty_eq]
  norm_num [hab,local_top hh]
  linarith only [vle (pieces F {a,b} Y) ∅]

lemma atom_exists (h : S ∈ F) (hn : S.Nonempty) :
    ∃ R ⊆ S, Atom F R := by
  let A := F.filter (fun X => X.Nonempty ∧ X ⊆ S)
  obtain ⟨R,hr,hm⟩ := exists_min_image A card
    ⟨S,mem_filter.mpr ⟨h,hn,Subset.rfl⟩⟩
  obtain ⟨hf,hr,hs⟩ := mem_filter.mp hr
  refine ⟨R,hs,hf,hr,?_⟩
  intro X hx hn hu
  exact eq_of_subset_of_card_le hu (hm X
    (mem_filter.mpr ⟨hx,hn,hu.trans hs⟩))

end FranklBalanceFiber

/- Scores for families of traces on a three-element row. -/

namespace FranklBalanceFiber
open Finset UnionClosed
variable {α : Type*} [DecidableEq α] {A : Finset (Finset α)} {R : Finset α}

def OneSingleton (A : Finset (Finset α)) := ∀ i j, {i} ∈ A → {j} ∈ A → i = j

lemma OneSingleton.two (h : OneSingleton A) {a b : α} (hab : a ≠ b) :
    value A {a} + value A {b} ≤ 1 := by
  by_cases ha : {a} ∈ A
  · have hb : {b} ∉ A := fun hb => hab (h a b ha hb)
    simp [value,ha,hb]
  simpa [value,ha] using vle A {b}

structure TripleScores (A : Finset (Finset α)) : Prop where
  one : -2 ≤ gain A 3 2 0
  two : 4 ≤ gain A 3 2 2
  clear : ∅ ∉ A → 0 ≤ gain A 3 2 0
  misses : ∅ ∉ A → OneSingleton A → 0 ≤ gain A 3 2 (-2)
  plus : 0 ≤ gain A 3 3 1
  minus : ∅ ∉ A → 0 ≤ gain A 3 3 (-1)

set_option maxHeartbeats 1000000 in
lemma triple_scores (h : Local A R) (hr : #R = 3) : TripleScores A := by
  obtain ⟨a,b,c,hab,hac,hbc,rfl⟩ := card_eq_three.mp hr
  have ma : a ∉ ({b,c} : Finset α) := by simp [hab,hac]
  have mb : b ∉ ({c} : Finset α) := by simp [hbc]
  have sone (f : Finset α → ℤ) : (∑ t ∈ ({c} : Finset α).powerset, f t) = f ∅ + f {c} := by
    simpa using sum_powerset_insert (notMem_empty c) f
  have c3 : #({a,b} : Finset α) = 2 := by simp [hab]
  have c5 : #({a,c} : Finset α) = 2 := by simp [hac]
  have c6 : #({b,c} : Finset α) = 2 := by simp [hbc]
  have c7 : #({a,b,c} : Finset α) = 3 := by simp [hab,hac,hbc]
  have va := vunion h.closed {a} {b} {a,b} (by ext; grind)
  have vb := vunion h.closed {a} {c} {a,c} (by ext; grind)
  have vc := vunion h.closed {b} {c} {b,c} (by ext; grind)
  have v₁ := vnn A {a,b}
  have v₂ := vnn A {a,c}
  have v₃ := vnn A {b,c}
  have v₄ := vle A ∅
  have h₀ (he : ∅ ∉ A) : value A ∅ = 0 := by simp [value,he]
  have h₁ : value A {a} + value A {b} + value A {c} ≤
      1 + value A {a,b} + value A {a,c} + value A {b,c} := by
    rcases vor A {a} with hx | hx <;> omega
  constructor <;>
    rw [h.expand] <;>
    simp only [sum_powerset_insert ma,sum_powerset_insert mb,sone,insert_empty_eq] <;>
    norm_num only [c3,c5,c6,c7,card_empty,card_singleton,local_top h]
  · omega
  · omega
  · intro he
    specialize h₀ he
    omega
  · intro he ho
    specialize h₀ he
    have := ho.two hab
    have : value A {a} + value A {c} ≤ 1 := ho.two hac
    have := ho.two hbc
    omega
  · omega
  · intro he
    specialize h₀ he
    omega

end FranklBalanceFiber
#print axioms FranklBalanceFiber.triple_scores

/- Restrictions imposed by a fixed row in a family of breadth three. -/

namespace FranklBalance
open Finset UnionClosed FranklBalanceFiber
variable {α : Type*} [DecidableEq α]
variable {F : Finset (Finset α)} {R Y : Finset α} {x y : α}

def BreadthThree (F : Finset (Finset α)) : Prop :=
  ∀ T : Finset α, #T = 4 → ¬ ∀ i ∈ T, ∃ X ∈ F, X ∩ T = {i}

lemma BreadthThree.clash (b : BreadthThree F) (x y z w : α) (A B C D : Finset α)
    (hA : A ∈ F) (hB : B ∈ F) (hC : C ∈ F) (hD : D ∈ F)
    (ax : x ∈ A) (ay : y ∉ A) (az : z ∉ A) (aw : w ∉ A)
    (bx : x ∉ B) (by' : y ∈ B) (bz : z ∉ B) (bw : w ∉ B)
    (cx : x ∉ C) (cy : y ∉ C) (cz : z ∈ C) (cw : w ∉ C)
    (dx : x ∉ D) (dy : y ∉ D) (dz : z ∉ D) (dw : w ∈ D) : False := by
  have hxy : x ≠ y := fun he => ay (he ▸ ax)
  have hxz : x ≠ z := fun he => az (he ▸ ax)
  have hxw : x ≠ w := fun he => aw (he ▸ ax)
  have hyz : y ≠ z := fun he => bz (he ▸ by')
  have hyw : y ≠ w := fun he => bw (he ▸ by')
  have hzw : z ≠ w := fun he => cw (he ▸ cz)
  have hc : #({x,y,z,w} : Finset α) = 4 := by simp [hxy,hxz,hxw,hyz,hyw,hzw]
  apply b _ hc
  intro i hi
  simp only [mem_insert,mem_singleton] at hi
  rcases hi with rfl | rfl | rfl | rfl
  · exact ⟨A,hA,by ext; grind⟩
  · exact ⟨B,hB,by ext; grind⟩
  · exact ⟨C,hC,by ext; grind⟩
  · exact ⟨D,hD,by ext; grind⟩

/-- The family of nonempty rows disjoint from R. -/
def apart (F : Finset (Finset α)) (R : Finset α) :=
  F.filter fun X => X.Nonempty ∧ Disjoint X R

lemma apart_ne (X : Finset α) (hx : X ∈ apart F R) : X.Nonempty := (mem_filter.mp hx).2.1

lemma apart_uc (uc : IsUnionClosed F) (R : Finset α) : IsUnionClosed (apart F R) := by
  intro U hU V hV
  obtain ⟨hu,hn,hd⟩ := mem_filter.mp hU
  obtain ⟨hv,_,he⟩ := mem_filter.mp hV
  exact mem_filter.mpr ⟨uc U hu V hv,hn.mono subset_union_left,disjoint_union_left.mpr ⟨hd,he⟩⟩

lemma BreadthThree.thin (b : BreadthThree F) (hr : R ∈ F) (hn : R.Nonempty) :
    Thin (apart F R) := by
  intro x y z A B C hA hB hC ax ay az by' bz bx cz cx cy
  obtain ⟨w,hw⟩ := hn
  obtain ⟨ha,_,da⟩ := mem_filter.mp hA
  obtain ⟨hb,_,db⟩ := mem_filter.mp hB
  obtain ⟨hc,_,dc⟩ := mem_filter.mp hC
  exact b.clash x y z w A B C R ha hb hc hr ax ay az (disjoint_right.mp da hw)
    bx by' bz (disjoint_right.mp db hw) cx cy cz (disjoint_right.mp dc hw)
    (disjoint_left.mp da ax) (disjoint_left.mp db by') (disjoint_left.mp dc cz) hw

lemma apart_sub : apart F R ⊆ (cuts F R).erase ∅ := by
  intro U hu
  obtain ⟨hU,hn,hd⟩ := mem_filter.mp hu
  exact mem_erase.mpr ⟨hn.ne_empty,mem_image.mpr ⟨U,hU,sdiff_eq_self_of_disjoint hd⟩⟩

lemma apart_outside (h : x ∈ (apart F R).biUnion id) : x ∉ R := by
  obtain ⟨U,hu,hx⟩ := mem_biUnion.mp h
  exact disjoint_left.mp (mem_filter.mp hu).2.2 hx

lemma no_zero (hn : Y.Nonempty) (hy : Y ∉ apart F R) : ∅ ∉ pieces F R Y := by
  intro h
  obtain ⟨X,hX,he⟩ := mem_image.mp h
  obtain ⟨hx,rfl⟩ := mem_filter.mp hX
  have hd := disjoint_iff_inter_eq_empty.mpr he
  apply hy
  rw [sdiff_eq_self_of_disjoint hd]
  exact mem_filter.mpr ⟨hx,hn.mono sdiff_subset,hd⟩

lemma Best.one_singleton (h : Best (apart F R) x y) (b : BreadthThree F)
    (hx : x ∉ Y) (hy : y ∉ Y) : OneSingleton (pieces F R Y) := by
  obtain ⟨A,hA⟩ := h.witness
  obtain ⟨B,hB⟩ := h.swap.witness
  obtain ⟨ha,ax,ay⟩ := mem_filter.mp hA
  obtain ⟨hb,by',bx⟩ := mem_filter.mp hB
  obtain ⟨ha',_,da⟩ := mem_filter.mp ha
  obtain ⟨hb',_,db⟩ := mem_filter.mp hb
  intro z w hz hw
  by_contra hzw
  obtain ⟨C,hC,hcz⟩ := mem_image.mp hz
  obtain ⟨D,hD,hdw⟩ := mem_image.mp hw
  obtain ⟨hc,hec⟩ := mem_filter.mp hC
  obtain ⟨hd,hed⟩ := mem_filter.mp hD
  have hz' := mem_inter.mp (show z ∈ C ∩ R by simp [hcz])
  have hw' := mem_inter.mp (show w ∈ D ∩ R by simp [hdw])
  have hzD : z ∉ D := fun he => hzw (mem_singleton.mp
    (hdw ▸ mem_inter.mpr ⟨he,hz'.2⟩ : z ∈ ({w} : Finset α)))
  have hwC : w ∉ C := fun he => hzw (mem_singleton.mp
    (hcz ▸ mem_inter.mpr ⟨he,hw'.2⟩ : w ∈ ({z} : Finset α))).symm
  exact b.clash x y z w A B C D ha' hb' hc hd ax ay
    (disjoint_right.mp da hz'.2) (disjoint_right.mp da hw'.2) bx by'
    (disjoint_right.mp db hz'.2) (disjoint_right.mp db hw'.2)
    (fun he => hx (hec ▸ mem_sdiff.mpr ⟨he,disjoint_left.mp da ax⟩))
    (fun he => hy (hec ▸ mem_sdiff.mpr ⟨he,disjoint_left.mp db by'⟩)) hz'.1 hwC
    (fun he => hx (hed ▸ mem_sdiff.mpr ⟨he,disjoint_left.mp da ax⟩))
    (fun he => hy (hed ▸ mem_sdiff.mpr ⟨he,disjoint_left.mp db by'⟩)) hzD hw'.1

end FranklBalance
#print axioms FranklBalance.BreadthThree.thin
#print axioms FranklBalance.Best.one_singleton

/- Combining the pair bound on the disjoint family with the local scores. -/

namespace FranklBalance
open Finset UnionClosed FranklBalanceFiber
variable {α : Type*} [DecidableEq α]
variable {F : Finset (Finset α)} {R S Y : Finset α} {x y : α}

lemma poor_empty (uc : IsUnionClosed F) (hr : Rare F) (h : Atom F R) (hk : #R = 3)
    (hB : apart F R = ∅) : False := by
  refine via_fibers (S := ∅) (c := 2) (d := 0) h hr (by simp) (by decide) (by decide)
    (by norm_num [hk]) ?_
  intro Y hY hn
  have hs := triple_scores (pieces_local uc h hY) hk
  simpa [hk] using hs.clear (no_zero hn (by simp [hB]))

lemma poor_single (uc : IsUnionClosed F) (hr : Rare F) (h : Atom F R) (hk : #R = 3)
    (hB : (apart F R).Nonempty) (hx : Common (apart F R) x) : False := by
  obtain ⟨U,hU⟩ := hB
  have hx' : x ∉ R := disjoint_left.mp (mem_filter.mp hU).2.2 (hx _ hU)
  refine via_fibers (S := {x}) (c := 3) (d := 1) h hr (by simp [hx']) (by decide)
    (by decide) (by norm_num [hk]) ?_
  intro Y hY hn
  have hs := triple_scores (pieces_local uc h hY) hk
  by_cases he : x ∈ Y
  · simpa [hk,weight,inter_singleton_of_mem he] using hs.plus
  have hy : Y ∉ apart F R := fun hv => he (hx _ hv)
  simpa [hk,weight,inter_singleton_of_notMem he] using hs.minus (no_zero hn hy)

lemma Best.local_score (p : Best (apart F R) x y)
    (uc : IsUnionClosed F) (b : BreadthThree F) (h : Atom F R) (hk : #R = 3)
    (hY : Y ∈ cuts F R) (hn : Y.Nonempty) :
    (if Y ∈ apart F R then credit x y Y else 0) ≤
      gain (pieces F R Y) (#R : ℤ) 2 (1 * weight {x,y} Y) := by
  have s := triple_scores (pieces_local uc h hY) hk
  have hxy := p.different
  rw [one_mul,hk,Nat.cast_ofNat]
  by_cases hx : x ∈ Y
  · by_cases hy : y ∈ Y
    · have he : weight {x,y} Y = 2 := by
        simp [weight,inter_insert_of_mem hx,inter_singleton_of_mem hy,hxy]
      rw [he]
      apply le_trans _ s.two
      unfold credit
      split <;> simp [hx,hy]
    · have he : weight {x,y} Y = 0 := by
        simp [weight,inter_insert_of_mem hx,inter_singleton_of_notMem hy,hxy]
      rw [he]
      split
      · simpa [credit,hy] using s.one
      · next ht => exact s.clear (no_zero hn ht)
  · by_cases hy : y ∈ Y
    · have he : weight {x,y} Y = 0 := by
        simp [weight,inter_insert_of_notMem hx,inter_singleton_of_mem hy,hxy]
      rw [he]
      split
      · simpa [credit,hx] using s.one
      · next ht => exact s.clear (no_zero hn ht)
    · have ht : Y ∉ apart F R := fun hv => (p.cover Y hv).elim hx hy
      have he : weight {x,y} Y = -2 := by
        simp [weight,inter_insert_of_notMem hx,inter_singleton_of_notMem hy,hxy]
      rw [he,if_neg ht]
      exact s.misses (no_zero hn ht) (p.one_singleton b hx hy)

lemma Best.poor_pair (p : Best (apart F R) x y) (uc : IsUnionClosed F)
    (b : BreadthThree F) (hr : Rare F) (h : Atom F R) (hk : #R = 3) : False := by
  let T := (cuts F R).erase ∅
  let g := fun Y => gain (pieces F R Y) (#R : ℤ) 2 (1 * weight {x,y} Y)
  have he : T.filter (· ∈ apart F R) = apart F R := by
    ext Y
    rw [mem_filter]
    exact ⟨And.right,fun hy => ⟨apart_sub hy,hy⟩⟩
  have hg : 0 ≤ ∑ Y ∈ T, g Y := by
    calc
      _ ≤ ∑ Y ∈ apart F R, credit x y Y :=
        p.credit_nonneg (apart_uc uc _) (b.thin h.mem h.ne)
      _ = ∑ Y ∈ T, if Y ∈ apart F R then credit x y Y else 0 := by
        rw [← sum_filter,he]
      _ ≤ _ := sum_le_sum fun _ hy => p.local_score uc b h hk
          (mem_erase.mp hy).2 (nonempty_iff_ne_empty.mpr (mem_erase.mp hy).1)
  have hd : Disjoint R {x,y} := by
    simp [apart_outside p.active,apart_outside p.swap.active]
  have ht : ∅ ∈ cuts F R := mem_image.mpr ⟨R,h.mem,by simp⟩
  have hu := transfer F hd 2 1
  rw [sum_add_distrib,← mul_sum,← mul_sum,← add_sum_erase _ _ ht] at hu
  have h₁ := weight_bound hr R
  have h₂ := weight_bound hr {x,y}
  have hb := empty_lower h {x,y} (c := 2) (d := 1) (by decide) (by decide)
  have hc : #({x,y} : Finset α) = 2 := by simp [p.different]
  unfold T g at hg
  rw [hc] at h₂ hb
  rw [hk] at h₁
  omega

lemma small_atom (uc : IsUnionClosed F) (b : BreadthThree F) (hr : Rare F)
    (h : Atom F R) (hk : #R ≤ 3) : False := by
  by_cases hc : #R ≤ 2
  · exact short h uc hr hc
  have h₃ : #R = 3 := by omega
  rcases (apart F R).eq_empty_or_nonempty with he | hn
  · exact poor_empty uc hr h h₃ he
  by_cases hs : ∃ x, Common (apart F R) x
  · obtain ⟨x,hx⟩ := hs
    exact poor_single uc hr h h₃ hn hx
  push Not at hs
  obtain ⟨x,y,p⟩ := (b.thin h.mem h.ne).best apart_ne hn hs
  exact p.poor_pair uc b hr h h₃

/-- One nonempty row of size at most three suffices at join breadth at most three. -/
theorem one_triple (uc : IsUnionClosed F) (b : BreadthThree F) (hS : S ∈ F)
    (hn : S.Nonempty) (hs : #S ≤ 3) :
    ∃ i : α, (1 / 2 : ℚ) * #F ≤ #{X ∈ F | i ∈ X} := by
  obtain ⟨R,hR,ha⟩ := atom_exists hS hn
  by_contra! hr
  refine small_atom uc b ?_ ha ((card_le_card hR).trans hs)
  intro i
  have hi : (2 : ℚ) * #{X ∈ F | i ∈ X} < #F := by linarith only [hr i]
  exact_mod_cast hi

end FranklBalance
#print axioms FranklBalance.one_triple

/-
# Projection after deleting one column

For a nonempty row R and i in R, project the rows missing i onto
their parts outside R, then discard the empty projection. If F has
join breadth at most three, this projected family has breadth at most
two. We organize the resulting estimates by the fibers outside R.
-/
namespace FranklBalance
open Finset UnionClosed FranklBalanceFiber
variable {α : Type*} [DecidableEq α] {F A : Finset (Finset α)}
variable {R Y : Finset α} {i x y : α}

def gamma (A : Finset (Finset α)) (i : α) : ℤ :=
  if ∃ U ∈ A, i ∉ U then 2 else -3 * (#A : ℤ)

def away (F : Finset (Finset α)) (R : Finset α) (i : α) :=
  ((cuts F R).erase ∅).filter fun Y => ∃ U ∈ pieces F R Y, i ∉ U

lemma away_sub : away F R i ⊆ (cuts F R).erase ∅ := filter_subset _ _

lemma away_ne (Y : Finset α) (hy : Y ∈ away F R i) : Y.Nonempty :=
  nonempty_iff_ne_empty.mpr (mem_erase.mp (away_sub hy)).1

lemma away_iff (hi : i ∈ R) :
    Y ∈ away F R i ↔ Y.Nonempty ∧ ∃ X ∈ F, i ∉ X ∧ X \ R = Y := by
  constructor
  · intro h
    refine ⟨away_ne _ h,?_⟩
    obtain ⟨_,U,hU,hui⟩ := mem_filter.mp h
    obtain ⟨X,hX,rfl⟩ := mem_image.mp hU
    obtain ⟨hx,he⟩ := mem_filter.mp hX
    exact ⟨X,hx,fun hix => hui (mem_inter.mpr ⟨hix,hi⟩),he⟩
  · rintro ⟨hn,X,hX,hiX,rfl⟩
    refine mem_filter.mpr ⟨mem_erase.mpr ⟨hn.ne_empty,mem_image_of_mem _ hX⟩,X ∩ R,?_,?_⟩
    · exact mem_image.mpr ⟨X,mem_filter.mpr ⟨hX,rfl⟩,rfl⟩
    · exact fun he => hiX (mem_inter.mp he).1

lemma away_uc (uc : IsUnionClosed F) (hi : i ∈ R) : IsUnionClosed (away F R i) := by
  intro X hx Y hy
  obtain ⟨hn,U,hu,hui,rfl⟩ := (away_iff hi).mp hx
  obtain ⟨_,V,hv,hvi,rfl⟩ := (away_iff hi).mp hy
  exact (away_iff hi).mpr ⟨hn.mono subset_union_left,U ∪ V,uc _ hu _ hv,by simp [hui,hvi],
    union_sdiff_distrib _ _ _⟩

lemma away_outside (hx : x ∈ (away F R i).biUnion id) : x ∉ R := by
  obtain ⟨Y,hy,hx'⟩ := mem_biUnion.mp hx
  exact disjoint_right.mp (cuts_disjoint (mem_erase.mp (away_sub hy)).2) hx'

lemma BreadthThree.away_thin (b : BreadthThree F) (hr : R ∈ F) (hi : i ∈ R) :
    Thin (away F R i) := by
  intro x y z A B C hA hB hC ax ay az by' bz bx cz cx cy
  obtain ⟨_,U,hu,hui,rfl⟩ := (away_iff hi).mp hA
  obtain ⟨_,V,hv,hvi,rfl⟩ := (away_iff hi).mp hB
  obtain ⟨_,W,hw,hwi,rfl⟩ := (away_iff hi).mp hC
  obtain ⟨ux,hx⟩ := mem_sdiff.mp ax
  obtain ⟨vy,hy⟩ := mem_sdiff.mp by'
  obtain ⟨wz,hz⟩ := mem_sdiff.mp cz
  exact b.clash x y z i U V W R hu hv hw hr
    ux (fun he => ay (mem_sdiff.mpr ⟨he,hy⟩)) (fun he => az (mem_sdiff.mpr ⟨he,hz⟩)) hui
    (fun he => bx (mem_sdiff.mpr ⟨he,hx⟩)) vy (fun he => bz (mem_sdiff.mpr ⟨he,hz⟩)) hvi
    (fun he => cx (mem_sdiff.mpr ⟨he,hx⟩)) (fun he => cy (mem_sdiff.mpr ⟨he,hy⟩)) wz hwi
    hx hy hz hi

lemma away_copies (uc : IsUnionClosed F) (h : Atom F R) (hi : i ∈ R)
    (hy : Y ∈ away F R i) : 2 ≤ #(pieces F R Y) := by
  obtain ⟨hc,U,hu,hui⟩ := mem_filter.mp hy
  have hl := pieces_local uc h (mem_erase.mp hc).2
  have he : U ≠ R := fun e => hui (e.symm ▸ hi)
  exact one_lt_card.mpr ⟨U,hu,R,hl.top,he⟩

lemma gamma_present (hy : Y ∈ away F R i) : gamma (pieces F R Y) i = 2 :=
  if_pos (mem_filter.mp hy).2

lemma gamma_absent (hc : Y ∈ (cuts F R).erase ∅) (hy : Y ∉ away F R i) :
    gamma (pieces F R Y) i = -3 * (#(pieces F R Y) : ℤ) :=
  if_neg fun hm => hy (mem_filter.mpr ⟨hc,hm⟩)

end FranklBalance
#print axioms FranklBalance.BreadthThree.away_thin
#print axioms FranklBalance.away_copies

/- A per-coordinate inequality for every minimal nonempty row, regardless of size. -/

namespace FranklBalance
open Finset UnionClosed FranklBalanceFiber
variable {α : Type*} [DecidableEq α] {F : Finset (Finset α)}
variable {R S Y : Finset α} {i x y : α}

def exterior (F : Finset (Finset α)) (R S Y : Finset α) : ℤ :=
  weight S Y * (#(pieces F R Y) : ℤ)

lemma exterior_bound (h : Atom F R) (hr : Rare F) (hd : Disjoint R S) :
    (∑ Y ∈ (cuts F R).erase ∅, exterior F R S Y) ≤ (#S : ℤ) := by
  have ht : ∅ ∈ cuts F R := mem_image.mpr ⟨R,h.mem,by simp⟩
  have hu := transfer F hd 0 1
  have hb := empty_lower h S (c := 0) (d := 1) (by decide) (by decide)
  have hs := weight_bound hr S
  rw [← add_sum_erase _ _ ht] at hu
  have he (Y : Finset α) :
      gain (pieces F R Y) (#R : ℤ) 0 (1 * weight S Y) = exterior F R S Y := by
    simp [gain,exterior,mul_comm]
  simp only [he] at hu hb
  simp only [zero_mul,zero_add,one_mul] at hu hb
  omega

lemma point_deficit (hc : Y ∈ (cuts F R).erase ∅) (hy : Y ∉ away F R i) (hs : #S ≤ 2) :
    2 * gamma (pieces F R Y) i ≤ 3 * exterior F R S Y := by
  have hw : (-2 : ℤ) ≤ weight S Y := by unfold weight; omega
  have ht := mul_le_mul_of_nonneg_right hw (Int.natCast_nonneg #(pieces F R Y))
  rw [gamma_absent hc hy,exterior]
  linarith only [ht]

lemma Best.point_credit (p : Best (away F R i) x y) (uc : IsUnionClosed F)
    (h : Atom F R) (hi : i ∈ R) (hY : Y ∈ away F R i) :
    2 * credit x y Y + 2 * gamma (pieces F R Y) i ≤ 3 * exterior F R {x,y} Y := by
  have hn := away_copies uc h hi hY
  have hxy := p.different
  rw [gamma_present hY,exterior]
  by_cases hx : x ∈ Y
  · by_cases hy : y ∈ Y
    · have hw : weight {x,y} Y = 2 := by
        simp [weight,inter_insert_of_mem hx,inter_singleton_of_mem hy,hxy]
      rw [hw]
      simp only [credit,hx,hy,and_self,if_true]
      omega
    · have hw : weight {x,y} Y = 0 := by
        simp [weight,inter_insert_of_mem hx,inter_singleton_of_notMem hy,hxy]
      simp [hw,credit,hy]
  · have hy := (p.cover Y hY).resolve_left hx
    have hw : weight {x,y} Y = 0 := by
      simp [weight,inter_insert_of_notMem hx,inter_singleton_of_mem hy,hxy]
    simp [hw,credit,hx]

lemma Best.gamma_le (p : Best (away F R i) x y) (uc : IsUnionClosed F)
    (b : BreadthThree F) (hr : Rare F) (h : Atom F R) (hi : i ∈ R) :
    (∑ Y ∈ (cuts F R).erase ∅, gamma (pieces F R Y) i) ≤ 3 := by
  let T := (cuts F R).erase ∅
  have hs : #({x,y} : Finset α) = 2 := by simp [p.different]
  have hd : Disjoint R {x,y} := by simp [away_outside p.active,away_outside p.swap.active]
  have hu := exterior_bound h hr hd
  rw [hs] at hu
  have hc := p.credit_nonneg (away_uc uc hi) (b.away_thin h.mem hi)
  have he : T.filter (· ∈ away F R i) = away F R i := by
    ext Y
    rw [mem_filter]
    exact ⟨And.right,fun hy => ⟨away_sub hy,hy⟩⟩
  have ht : 2 * (∑ Y ∈ away F R i, credit x y Y) +
      2 * (∑ Y ∈ T, gamma (pieces F R Y) i) ≤ 3 * (∑ Y ∈ T, exterior F R {x,y} Y) := by
    have he' : (∑ Y ∈ away F R i, credit x y Y) =
        ∑ Y ∈ T, if Y ∈ away F R i then credit x y Y else 0 := by rw [← sum_filter,he]
    rw [he',mul_sum,mul_sum,mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro Y hy
    by_cases hw : Y ∈ away F R i
    · rw [if_pos hw]
      exact p.point_credit uc h hi hw
    rw [if_neg hw,mul_zero,zero_add]
    exact point_deficit hy hw hs.le
  unfold T at ht
  omega

lemma common_gamma (hx : Common (away F R i) x) (hn : (away F R i).Nonempty)
    (uc : IsUnionClosed F) (hr : Rare F) (h : Atom F R) (hi : i ∈ R) :
    (∑ Y ∈ (cuts F R).erase ∅, gamma (pieces F R Y) i) ≤ 3 := by
  obtain ⟨U,hU⟩ := hn
  have he := away_outside (mem_biUnion.mpr ⟨U,hU,hx _ hU⟩ : x ∈ (away F R i).biUnion id)
  have hu := exterior_bound h hr (show Disjoint R {x} by simp [he])
  have ht : 2 * (∑ Y ∈ (cuts F R).erase ∅, gamma (pieces F R Y) i) ≤
      3 * (∑ Y ∈ (cuts F R).erase ∅, exterior F R {x} Y) := by
    rw [mul_sum,mul_sum]
    apply sum_le_sum
    intro Y hy
    by_cases hw : Y ∈ away F R i
    · have hn := away_copies uc h hi hw
      have hw' : weight {x} Y = 1 := by simp [weight,inter_singleton_of_mem (hx _ hw)]
      rw [gamma_present hw,exterior,hw']
      omega
    exact point_deficit hy hw (by simp)
  rw [card_singleton] at hu
  omega

/-- Let c(Y) count the rows with outside part Y. On nonempty outside parts,
give two units if some such row omits i, and debit three times c(Y)
otherwise. Under strict rarity the resulting sum is at most three. -/
theorem gamma_le (uc : IsUnionClosed F) (b : BreadthThree F) (hr : Rare F)
    (h : Atom F R) (hi : i ∈ R) :
    (∑ Y ∈ (cuts F R).erase ∅, gamma (pieces F R Y) i) ≤ 3 := by
  rcases (away F R i).eq_empty_or_nonempty with he | hn
  · apply le_trans _ (show (0 : ℤ) ≤ 3 by decide)
    apply sum_nonpos
    intro Y hy
    rw [gamma_absent (i := i) hy (by simp [he])]
    omega
  by_cases hc : ∃ z, Common (away F R i) z
  · obtain ⟨z,hz⟩ := hc
    exact common_gamma hz hn uc hr h hi
  push Not at hc
  obtain ⟨x,y,p⟩ := (b.away_thin h.mem hi).best away_ne hn hc
  exact p.gamma_le uc b hr h hi

end FranklBalance
#print axioms FranklBalance.gamma_le

/- Scores assigned to the incidences of an individual point in a local family. -/
namespace FranklBalance
open Finset UnionClosed FranklBalanceFiber
variable {α : Type*} [DecidableEq α] {A F : Finset (Finset α)}
variable {R : Finset α} {i : α}

def signed (i : α) (X : Finset α) : ℤ := if i ∈ X then 1 else -1

def score (A : Finset (Finset α)) (i : α) : ℤ := ∑ U ∈ A, signed i U

lemma gamma_cases (A : Finset (Finset α)) (i : α) :
    gamma A i = 2 ∨ (gamma A i = -3 * (#A : ℤ) ∧ score A i = (#A : ℤ)) := by
  unfold gamma
  split
  · exact Or.inl rfl
  next he =>
    push Not at he
    refine Or.inr ⟨rfl,?_⟩
    unfold score
    exact (sum_congr rfl (fun X hX => show signed i X = 1 from if_pos (he X hX))).trans
      (by simp)

lemma score_bound (h : Atom F R) (hr : Rare F) (hi : i ∈ R) :
    (∑ Y ∈ (cuts F R).erase ∅, score (pieces F R Y) i) ≤ -1 := by
  have ht : ∅ ∈ cuts F R := mem_image.mpr ⟨R,h.mem,by simp⟩
  have he : (∑ X ∈ F, signed i X) = ∑ Y ∈ cuts F R, score (pieces F R Y) i := by
    have hm (X : Finset α) (hx : X ∈ F) : X \ R ∈ cuts F R := mem_image_of_mem _ hx
    rw [← sum_fiberwise_of_maps_to hm]
    apply sum_congr rfl
    intro Y _
    rw [score,pieces,sum_image]
    · exact sum_congr rfl fun X _ => by simp [signed,hi]
    intro X hx Z hz he
    have hX := (mem_filter.mp hx).2
    change X ∩ R = Z ∩ R at he
    have hZ := (mem_filter.mp hz).2
    calc
      X = X \ R ∪ X ∩ R := (sdiff_union_inter _ _).symm
      _ = Z \ R ∪ Z ∩ R := by rw [hX,hZ,he]
      _ = Z := sdiff_union_inter _ _
  have hp : 0 ≤ score (pieces F R ∅) i := by
    rcases empty_slot h with hs | hs
    · simp [score,hs,signed,hi]
    · rw [hs,score,sum_insert (show ∅ ∉ ({R} : Finset (Finset α)) by simp [h.ne.ne_empty.symm])]
      simp [signed,hi]
  have hw : (∑ X ∈ F, signed i X) ≤ -1 := by
    have hs (X : Finset α) : signed i X = 2 * (if i ∈ X then 1 else 0) - 1 := by
      by_cases hx : i ∈ X <;> simp [signed,hx]
    have hh := hr i
    simp only [hs,sum_sub_distrib,← mul_sum,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    omega
  rw [← add_sum_erase _ _ ht] at he
  omega

lemma powers (h : Local A R) (f : Finset α → ℤ) :
    ∑ U ∈ A, f U = ∑ U ∈ R.powerset, f U * value A U := by
  have he : R.powerset.filter (· ∈ A) = A := by
    ext X
    rw [mem_filter,mem_powerset]
    exact ⟨And.right,fun hx => ⟨h.small X hx,hx⟩⟩
  unfold value
  simp only [mul_ite,mul_one,mul_zero,← sum_filter,he]

end FranklBalance
#print axioms FranklBalance.score_bound

/- Exact arithmetic for the four-coordinate scores. -/
namespace FranklBalance

set_option maxHeartbeats 6000000 in
lemma arithmetic
    (x0 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 n v ga gb gc gd : ℤ)
    (b0 : 0 ≤ x0 ∧ x0 ≤ 1)
    (b2 : 0 ≤ x2 ∧ x2 ≤ 1)
    (b3 : 0 ≤ x3 ∧ x3 ≤ 1)
    (b4 : 0 ≤ x4 ∧ x4 ≤ 1)
    (b5 : 0 ≤ x5 ∧ x5 ≤ 1)
    (b6 : 0 ≤ x6 ∧ x6 ≤ 1)
    (b7 : 0 ≤ x7 ∧ x7 ≤ 1)
    (b8 : 0 ≤ x8 ∧ x8 ≤ 1)
    (b9 : 0 ≤ x9 ∧ x9 ≤ 1)
    (b10 : 0 ≤ x10 ∧ x10 ≤ 1)
    (b11 : 0 ≤ x11 ∧ x11 ≤ 1)
    (b12 : 0 ≤ x12 ∧ x12 ≤ 1)
    (b13 : 0 ≤ x13 ∧ x13 ≤ 1)
    (b14 : 0 ≤ x14 ∧ x14 ≤ 1)
    (u2_4 : x2 + x4 ≤ x6 + 1)
    (u2_8 : x2 + x8 ≤ x10 + 1)
    (u4_8 : x4 + x8 ≤ x12 + 1)
    (u3_5 : x3 + x5 ≤ x7 + 1)
    (u3_9 : x3 + x9 ≤ x11 + 1)
    (u5_9 : x5 + x9 ≤ x13 + 1)
    (u2_5 : x2 + x5 ≤ x7 + 1)
    (u2_9 : x2 + x9 ≤ x11 + 1)
    (u4_3 : x4 + x3 ≤ x7 + 1)
    (u4_9 : x4 + x9 ≤ x13 + 1)
    (u8_3 : x8 + x3 ≤ x11 + 1)
    (u8_5 : x8 + x5 ≤ x13 + 1)
    (hn : n = x0 + x2 + x3 + x4 + x5 + x6 + x7 + x8 + x9 + x10 + x11 + x12 + x13 + x14 + 1)
    (hv : v = -10 * x0 + -4 * x2 + -2 * x3 + -4 * x4 + -2 * x5 +
      2 * x6 + 4 * x7 + -4 * x8 + -2 * x9 + 2 * x10 +
      4 * x11 + 2 * x12 + 4 * x13 + 8 * x14 + 10)
    (ha : ga = 2 ∨ (ga = -3 * n ∧ x0 + x2 + x4 + x6 + x8 + x10 + x12 + x14 = 0))
    (hb : gb = 2 ∨ (gb = -3 * n ∧ x0 + x4 + x5 + x8 + x9 + x12 + x13 = 0))
    (hc : gc = 2 ∨ (gc = -3 * n ∧ x0 + x2 + x3 + x8 + x9 + x10 + x11 = 0))
    (hd : gd = 2 ∨ (gd = -3 * n ∧ x0 + x2 + x3 + x4 + x5 + x6 + x7 = 0))
    : 0 ≤ 4 * v + 3 * (ga + gb + gc + gd) := by
  have h₁ : x3 + x5 + x9 ≤ 1 + x7 + x11 + x13 := by
    rcases (show x3 = 0 ∨ x3 = 1 by omega) with hu | hu
    · linarith only [hu,u5_9,b7.1,b11.1]
    · linarith only [hu,u3_5,u3_9,b13.1]
  have h₂ : 2 * (x2 + x4 + x8) ≤ 3 + x6 + x10 + x12 := by
    linarith only [u2_4,u2_8,u4_8]
  have h₃ : 2 ≤ x2 + x4 + x8 → 1 ≤ x3 + x5 + x9 → 1 ≤ x7 + x11 + x13 := by
    intro ha' hb'
    rcases (show x3 = 1 ∨ x5 = 1 ∨ x9 = 1 by omega) with hu | hu | hu
    · linarith only [hu,ha',u4_3,u8_3,b2.2,b13.1]
    · linarith only [hu,ha',u2_5,u8_5,b4.2,b11.1]
    · linarith only [hu,ha',u2_9,u4_9,b8.2,b7.1]
  have h₄ : 2 * (x2 + x4 + x8) + x3 + x5 + x9 ≤
      3 + x6 + x10 + x12 + 2 * (x7 + x11 + x13) := by
    by_cases h : 2 ≤ x2 + x4 + x8
    · by_cases h' : 1 ≤ x3 + x5 + x9
      · linarith only [h₁,h₂,h₃ h h']
      · have : x3 + x5 + x9 ≤ 0 := by omega
        linarith only [this,h₂,b7.1,b11.1,b13.1]
    · have : x2 + x4 + x8 ≤ 1 := by omega
      linarith only [this,h₁,b6.1,b10.1,b12.1,b7.1,b11.1,b13.1]
  rcases ha with ha | ⟨ha,za⟩ <;>
    rcases hb with hb | ⟨hb,zb⟩ <;>
    rcases hc with hc | ⟨hc,zc⟩ <;>
    rcases hd with hd | ⟨hd,zd⟩
  · linarith only [ha, hb, hc, hd, hv, h₄, b0.2, b14.1]
  · linarith only [ha, hb, hc, hd, hv, hn, zd, b0.1, b2.1, b3.1,
      b4.1, b5.1, b6.1, b7.1, b8.2, b9.2, b10.2, b11.1, b12.2, b13.1, b14.1]
  · linarith only [ha, hb, hc, hd, hv, hn, zc, b0.1, b2.1, b3.1,
      b4.2, b5.2, b6.2, b7.1, b8.1, b9.1, b10.1, b11.1, b12.2, b13.1, b14.1]
  · linarith only [ha, hb, hc, hd, hv, hn, zc, zd, b0.1, b2.1,
      b3.1, b4.1, b5.1, b6.1, b7.1, b8.1, b9.1, b10.1, b11.1, b12.2, b13.2, b14.1]
  · linarith only [ha, hb, hc, hd, hv, hn, zb, b0.1, b2.2, b3.2,
      b4.1, b5.1, b6.2, b7.1, b8.1, b9.1, b10.2, b11.1, b12.1, b13.1, b14.1]
  · linarith only [ha, hb, hc, hd, hv, hn, zb, zd, b0.1, b2.1,
      b3.1, b4.1, b5.1, b6.1, b7.1, b8.1, b9.1, b10.2, b11.2, b12.1, b13.1, b14.1]
  · linarith only [ha, hb, hc, hd, hv, hn, zb, zc, b0.1, b2.1,
      b3.1, b4.1, b5.1, b6.2, b7.2, b8.1, b9.1, b10.1, b11.1, b12.1, b13.1, b14.1]
  · linarith only [ha, hb, hc, hd, hv, hn, zb, zc, zd, b0.1,
      b2.1, b3.1, b4.1, b5.1, b6.1, b7.1, b8.1, b9.1, b10.1, b11.1, b12.1, b13.1, b14.1]
  · linarith only [ha, hb, hc, hd, hv, hn, za, h₁, b0.1, b2.1,
      b3.2, b4.1, b5.2, b6.1, b7.1, b8.1, b9.2, b10.1, b11.1, b12.1, b13.1, b14.1]
  · linarith only [ha, hb, hc, hd, hv, hn, za, zd, b0.1, b2.1,
      b3.1, b4.1, b5.1, b6.1, b7.1, b8.1, b9.2, b10.1, b11.2, b12.1, b13.2, b14.1]
  · linarith only [ha, hb, hc, hd, hv, hn, za, zc, b0.1, b2.1,
      b3.1, b4.1, b5.2, b6.1, b7.2, b8.1, b9.1, b10.1, b11.1, b12.1, b13.2, b14.1]
  · linarith only [ha, hb, hc, hd, hv, hn, za, zc, zd, b0.1,
      b2.1, b3.1, b4.1, b5.1, b6.1, b7.1, b8.1, b9.1, b10.1, b11.1, b12.1, b13.2, b14.1]
  · linarith only [ha, hb, hc, hd, hv, hn, za, zb, b0.1, b2.1,
      b3.2, b4.1, b5.1, b6.1, b7.2, b8.1, b9.1, b10.1, b11.2, b12.1, b13.1, b14.1]
  · linarith only [ha, hb, hc, hd, hv, hn, za, zb, zd, b0.1,
      b2.1, b3.1, b4.1, b5.1, b6.1, b7.1, b8.1, b9.1, b10.1, b11.2, b12.1, b13.1, b14.1]
  · linarith only [ha, hb, hc, hd, hv, hn, za, zb, zc, b0.1,
      b2.1, b3.1, b4.1, b5.1, b6.1, b7.2, b8.1, b9.1, b10.1, b11.1, b12.1, b13.1, b14.1]
  · linarith only [ha, hb, hc, hd, hv, hn, za, zb, zc, zd,
      b0.1, b2.1, b3.1, b4.1, b5.1, b6.1, b7.1, b8.1, b9.1, b10.1, b11.1, b12.1, b13.1, b14.1]

end FranklBalance
#print axioms FranklBalance.arithmetic

/- The local inequality for a four-element row with one forbidden singleton. -/

namespace FranklBalance
open Finset UnionClosed FranklBalanceFiber
variable {α : Type*} [DecidableEq α] {A : Finset (Finset α)}
variable {a b c d : α}

set_option maxHeartbeats 3500000 in
lemma four_score (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (h : Local A {a,b,c,d}) (ha : {a} ∉ A) :
    0 ≤ 4 * (score A a + 3 * (score A b + score A c + score A d)) +
      3 * (gamma A a + gamma A b + gamma A c + gamma A d) := by
  have ma : a ∉ ({b,c,d} : Finset α) := by simp [hab,hac,had]
  have mb : b ∉ ({c,d} : Finset α) := by simp [hbc,hbd]
  have mc : c ∉ ({d} : Finset α) := by simp [hcd]
  have last (f : Finset α → ℤ) :
      (∑ t ∈ ({d} : Finset α).powerset, f t) = f ∅ + f {d} := by
    simpa using sum_powerset_insert (notMem_empty d) f
  have va : value A {a} = 0 := by simp [value,ha]
  have expand (f : Finset α → ℤ) : (∑ U ∈ A, f U) =
      f ∅ * value A ∅ + f {b} * value A {b} + f {a,b} * value A {a,b} +
      f {c} * value A {c} + f {a,c} * value A {a,c} + f {b,c} * value A {b,c} +
      f {a,b,c} * value A {a,b,c} + f {d} * value A {d} + f {a,d} * value A {a,d} +
      f {b,d} * value A {b,d} + f {a,b,d} * value A {a,b,d} + f {c,d} * value A {c,d} +
      f {a,c,d} * value A {a,c,d} + f {b,c,d} * value A {b,c,d} +
      f {a,b,c,d} := by
    rw [powers h]
    simp only [sum_powerset_insert ma,sum_powerset_insert mb,sum_powerset_insert mc,
      last,insert_empty_eq,local_top h,va]
    ring
  have hn := expand (fun _ => 1)
  simp only [sum_const,nsmul_eq_mul,mul_one,one_mul] at hn
  have hs (i : α) := expand (signed i)
  have sa := hs a
  simp [signed,hab,hac,had] at sa
  have sb := hs b
  simp [signed,Ne.symm hab,hbc,hbd] at sb
  have sc := hs c
  simp [signed,Ne.symm hac,Ne.symm hbc,hcd] at sc
  have sd := hs d
  simp [signed,Ne.symm had,Ne.symm hbd,Ne.symm hcd] at sd
  unfold score signed
  refine arithmetic
    (value A ∅) (value A {b}) (value A {a,b}) (value A {c}) (value A {a,c})
    (value A {b,c}) (value A {a,b,c}) (value A {d}) (value A {a,d}) (value A {b,d})
    (value A {a,b,d}) (value A {c,d}) (value A {a,c,d}) (value A {b,c,d})
    (#A : ℤ) _ _ _ _ _
    ⟨vnn A _,vle A _⟩ ⟨vnn A _,vle A _⟩ ⟨vnn A _,vle A _⟩
    ⟨vnn A _,vle A _⟩ ⟨vnn A _,vle A _⟩ ⟨vnn A _,vle A _⟩
    ⟨vnn A _,vle A _⟩ ⟨vnn A _,vle A _⟩ ⟨vnn A _,vle A _⟩
    ⟨vnn A _,vle A _⟩ ⟨vnn A _,vle A _⟩ ⟨vnn A _,vle A _⟩
    ⟨vnn A _,vle A _⟩ ⟨vnn A _,vle A _⟩
    (vunion h.closed {b} {c} {b,c} (by clear expand hs sa sb sc sd hn; ext; grind))
    (vunion h.closed {b} {d} {b,d} (by clear expand hs sa sb sc sd hn; ext; grind))
    (vunion h.closed {c} {d} {c,d} (by clear expand hs sa sb sc sd hn; ext; grind))
    (vunion h.closed {a,b} {a,c} {a,b,c} (by clear expand hs sa sb sc sd hn; ext; grind))
    (vunion h.closed {a,b} {a,d} {a,b,d} (by clear expand hs sa sb sc sd hn; ext; grind))
    (vunion h.closed {a,c} {a,d} {a,c,d} (by clear expand hs sa sb sc sd hn; ext; grind))
    (vunion h.closed {b} {a,c} {a,b,c} (by clear expand hs sa sb sc sd hn; ext; grind))
    (vunion h.closed {b} {a,d} {a,b,d} (by clear expand hs sa sb sc sd hn; ext; grind))
    (vunion h.closed {c} {a,b} {a,b,c} (by clear expand hs sa sb sc sd hn; ext; grind))
    (vunion h.closed {c} {a,d} {a,c,d} (by clear expand hs sa sb sc sd hn; ext; grind))
    (vunion h.closed {d} {a,b} {a,b,d} (by clear expand hs sa sb sc sd hn; ext; grind))
    (vunion h.closed {d} {a,c} {a,c,d} (by clear expand hs sa sb sc sd hn; ext; grind))
    hn ?_ ?_ ?_ ?_ ?_
  · rw [sa,sb,sc,sd]
    ring
  · rcases gamma_cases A a with hh | ⟨hg,he⟩
    · exact Or.inl hh
    refine Or.inr ⟨hg,?_⟩
    unfold score signed at he
    linarith only [sa,hn,he]
  · rcases gamma_cases A b with hh | ⟨hg,he⟩
    · exact Or.inl hh
    refine Or.inr ⟨hg,?_⟩
    unfold score signed at he
    linarith only [sb,hn,he]
  · rcases gamma_cases A c with hh | ⟨hg,he⟩
    · exact Or.inl hh
    refine Or.inr ⟨hg,?_⟩
    unfold score signed at he
    linarith only [sc,hn,he]
  · rcases gamma_cases A d with hh | ⟨hg,he⟩
    · exact Or.inl hh
    refine Or.inr ⟨hg,?_⟩
    unfold score signed at he
    linarith only [sd,hn,he]

end FranklBalance
#print axioms FranklBalance.four_score

/- The half bound from one row of size at most four at breadth three. -/

namespace FranklBalance
open Finset UnionClosed FranklBalanceFiber
variable {α : Type*} [DecidableEq α] {F : Finset (Finset α)} {R S : Finset α}

lemma four_atom (uc : IsUnionClosed F) (hb : BreadthThree F) (hr : Rare F)
    (h : Atom F R) (hk : #R = 4) : False := by
  have ht := hb R hk
  push Not at ht
  obtain ⟨a,ha,hno⟩ := ht
  obtain ⟨b,c,d,hbc,hbd,hcd,he⟩ := card_eq_three.mp (show #(R.erase a) = 3 by
    rw [card_erase_of_mem ha,hk])
  have hbr : b ∈ R.erase a := by simp [he]
  have hcr : c ∈ R.erase a := by simp [he]
  have hdr : d ∈ R.erase a := by simp [he]
  obtain ⟨hba,hb'⟩ := mem_erase.mp hbr
  obtain ⟨hca,hc'⟩ := mem_erase.mp hcr
  obtain ⟨hda,hd'⟩ := mem_erase.mp hdr
  have hw : R = {a,b,c,d} := by rw [← he,insert_erase ha]
  have hp : 0 ≤ ∑ Y ∈ (cuts F R).erase ∅,
      (4 * (score (pieces F R Y) a + 3 * (score (pieces F R Y) b +
        score (pieces F R Y) c + score (pieces F R Y) d)) +
        3 * (gamma (pieces F R Y) a + gamma (pieces F R Y) b +
          gamma (pieces F R Y) c + gamma (pieces F R Y) d)) := by
    apply sum_nonneg
    intro Y hy
    have hl : Local (pieces F R Y) {a,b,c,d} := by
      rw [← hw]
      exact pieces_local uc h (mem_erase.mp hy).2
    apply four_score hba.symm hca.symm hda.symm hbc hbd hcd hl
    intro hm
    obtain ⟨X,hX,hx⟩ := mem_image.mp hm
    exact hno X (mem_filter.mp hX).1 hx
  simp only [sum_add_distrib,← mul_sum] at hp
  have sa := score_bound h hr ha
  have sb := score_bound h hr hb'
  have sc := score_bound h hr hc'
  have sd := score_bound h hr hd'
  have ga := gamma_le uc hb hr h ha
  have gb := gamma_le uc hb hr h hb'
  have gc := gamma_le uc hb hr h hc'
  have gd := gamma_le uc hb hr h hd'
  omega

/-- At join breadth at most three it suffices that one nonempty
row has size at most four. -/
theorem four_or_less (uc : IsUnionClosed F) (hb : BreadthThree F) (hS : S ∈ F)
    (hn : S.Nonempty) (hs : #S ≤ 4) :
    ∃ i : α, (1 / 2 : ℚ) * #F ≤ #{X ∈ F | i ∈ X} := by
  obtain ⟨R,hR,ha⟩ := atom_exists hS hn
  have hle := (card_le_card hR).trans hs
  by_cases he : #R ≤ 3
  · exact one_triple uc hb ha.mem ha.ne he
  by_contra! hr
  refine four_atom uc hb ?_ ha (by omega)
  intro i
  have hi : (2 : ℚ) * #{X ∈ F | i ∈ X} < #F := by linarith only [hr i]
  exact_mod_cast hi

end FranklBalance
#print axioms FranklBalance.four_or_less

/-
# Threshold versions of the projection estimate

The number c of rows over one outside part can be much larger than two.
At a chosen threshold k, a part lying in the common cell contributes at
least k minus the positive part of k-c. This gives new tests that can be
combined without assuming any upper bound on the size of the selected row.
-/

namespace FranklBalance
open Finset UnionClosed FranklBalanceFiber
variable {α : Type*} [DecidableEq α] {A F : Finset (Finset α)}
variable {R S Y : Finset α} {i x y : α}

def rate (k n : ℕ) : ℤ := k - 3 * max ((k : ℤ) - n) 0

def tail (A : Finset (Finset α)) (i : α) (k : ℕ) : ℤ :=
  if ∃ U ∈ A, i ∉ U then rate k (#A) else -3 * (#A : ℤ)

lemma tail_present (hy : Y ∈ away F R i) (k : ℕ) :
    tail (pieces F R Y) i k = rate k (#(pieces F R Y)) :=
  if_pos (mem_filter.mp hy).2

lemma tail_deficit (hc : Y ∈ (cuts F R).erase ∅) (hy : Y ∉ away F R i) (hs : #S ≤ 2)
    (k : ℕ) : 2 * tail (pieces F R Y) i k ≤ 3 * exterior F R S Y := by
  have he : tail (pieces F R Y) i k = gamma (pieces F R Y) i := by
    rw [gamma_absent hc hy,tail,if_neg (fun hm => hy (mem_filter.mpr ⟨hc,hm⟩))]
  rw [he]
  exact point_deficit hc hy hs

lemma Best.tail_credit (p : Best (away F R i) x y) (hY : Y ∈ away F R i) (k : ℕ) :
    (k : ℤ) * credit x y Y + 2 * tail (pieces F R Y) i k ≤
      3 * exterior F R {x,y} Y := by
  have hxy := p.different
  rw [tail_present hY,exterior]
  by_cases hx : x ∈ Y
  · by_cases hy : y ∈ Y
    · have hw : weight {x,y} Y = 2 := by
        simp [weight,inter_insert_of_mem hx,inter_singleton_of_mem hy,hxy]
      rw [hw]
      simp only [credit,hx,hy,and_self,if_true,rate]
      omega
    · have hw : weight {x,y} Y = 0 := by
        simp [weight,inter_insert_of_mem hx,inter_singleton_of_notMem hy,hxy]
      simp [hw,credit,hy,rate]
      omega
  · have hy := (p.cover Y hY).resolve_left hx
    have hw : weight {x,y} Y = 0 := by
      simp [weight,inter_insert_of_notMem hx,inter_singleton_of_mem hy,hxy]
    simp [hw,credit,hx,rate]
    omega

lemma Best.tail_le (p : Best (away F R i) x y) (uc : IsUnionClosed F)
    (b : BreadthThree F) (hr : Rare F) (h : Atom F R) (hi : i ∈ R) (k : ℕ) :
    (∑ Y ∈ (cuts F R).erase ∅, tail (pieces F R Y) i k) ≤ 3 := by
  let T := (cuts F R).erase ∅
  have hs : #({x,y} : Finset α) = 2 := by simp [p.different]
  have hd : Disjoint R {x,y} := by simp [away_outside p.active,away_outside p.swap.active]
  have hu := exterior_bound h hr hd
  rw [hs] at hu
  have hc := mul_nonneg (Int.natCast_nonneg k)
    (p.credit_nonneg (away_uc uc hi) (b.away_thin h.mem hi))
  have he : T.filter (· ∈ away F R i) = away F R i := by
    ext Y
    rw [mem_filter]
    exact ⟨And.right,fun hy => ⟨away_sub hy,hy⟩⟩
  have ht : (k : ℤ) * (∑ Y ∈ away F R i, credit x y Y) +
      2 * (∑ Y ∈ T, tail (pieces F R Y) i k) ≤
      3 * (∑ Y ∈ T, exterior F R {x,y} Y) := by
    have he' : (∑ Y ∈ away F R i, credit x y Y) =
        ∑ Y ∈ T, if Y ∈ away F R i then credit x y Y else 0 := by rw [← sum_filter,he]
    rw [he',mul_sum,mul_sum,mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro Y hy
    by_cases hw : Y ∈ away F R i
    · rw [if_pos hw]
      exact p.tail_credit hw k
    rw [if_neg hw,mul_zero,zero_add]
    exact tail_deficit hy hw hs.le k
  unfold T at ht
  omega

lemma common_tail (hx : Common (away F R i) x) (hn : (away F R i).Nonempty)
    (hr : Rare F) (h : Atom F R) (k : ℕ) :
    (∑ Y ∈ (cuts F R).erase ∅, tail (pieces F R Y) i k) ≤ 3 := by
  obtain ⟨U,hU⟩ := hn
  have he := away_outside (mem_biUnion.mpr ⟨U,hU,hx _ hU⟩ : x ∈ (away F R i).biUnion id)
  have hu := exterior_bound h hr (show Disjoint R {x} by simp [he])
  have ht : 2 * (∑ Y ∈ (cuts F R).erase ∅, tail (pieces F R Y) i k) ≤
      3 * (∑ Y ∈ (cuts F R).erase ∅, exterior F R {x} Y) := by
    rw [mul_sum,mul_sum]
    apply sum_le_sum
    intro Y hy
    by_cases hw : Y ∈ away F R i
    · have hw' : weight {x} Y = 1 := by simp [weight,inter_singleton_of_mem (hx _ hw)]
      rw [tail_present hw,exterior,hw',rate]
      omega
    exact tail_deficit hy hw (by simp) k
  rw [card_singleton] at hu
  omega

/-- A family of inequalities parameterized by a nonnegative threshold. -/
theorem tail_le (uc : IsUnionClosed F) (b : BreadthThree F) (hr : Rare F)
    (h : Atom F R) (hi : i ∈ R) (k : ℕ) :
    (∑ Y ∈ (cuts F R).erase ∅, tail (pieces F R Y) i k) ≤ 3 := by
  rcases (away F R i).eq_empty_or_nonempty with he | hn
  · apply le_trans _ (show (0 : ℤ) ≤ 3 by decide)
    apply sum_nonpos
    intro Y hy
    rw [tail,if_neg (fun hh =>
      (show Y ∉ away F R i by simp [he]) (mem_filter.mpr ⟨hy,hh⟩))]
    omega
  by_cases hc : ∃ z, Common (away F R i) z
  · obtain ⟨z,hz⟩ := hc
    exact common_tail hz hn hr h k
  push Not at hc
  obtain ⟨x,y,p⟩ := (b.away_thin h.mem hi).best away_ne hn hc
  exact p.tail_le uc b hr h hi k

end FranklBalance
#print axioms FranklBalance.tail_le

/-
# A finite lower-bound certificate on union-closed families of traces

Each trace on five points is a bit mask. Membership of a mask is either
decided or free. A present mask forces its unions with all earlier present
masks. For an undecided mask, charging the negative part of its cost is
always a lower bound. All numerical checks use kernel reduction.
-/

namespace FranklFive
open Finset

inductive Tree where
  | done
  | test (x : ℕ) (absent present : Tree)

def lower (w : ℕ → ℤ) (m : ℕ) (yes no : List ℕ) (x : ℕ) : ℤ :=
  if x ∈ yes then w x
  else if x ∈ no ∨ x &&& m ≠ m then 0
  else min 0 (w x)

def extend (x : ℕ) (yes : List ℕ) : List ℕ :=
  x :: (yes ++ yes.map (x ||| ·)).eraseDups

def accumulate (w : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | n + 1 => accumulate w n + w n

def Tree.ok (w : ℕ → ℤ) (m : ℕ) (offset : ℤ) : Tree → List ℕ → List ℕ → Bool
  | .done,yes,no => decide (0 ≤ offset + accumulate (lower w m yes no) 32)
  | .test x a b,yes,no =>
    a.ok w m offset yes (x :: no) && b.ok w m offset (extend x yes) no

lemma accumulate_sum (w : ℕ → ℤ) (n : ℕ) :
    accumulate w n = ∑ i ∈ range n, w i := by
  induction n with
  | zero => simp [accumulate]
  | succ n ih => rw [accumulate,ih,sum_range_succ]

variable {A : Finset ℕ} {m : ℕ} {w : ℕ → ℤ} {offset : ℤ}

structure Admissible (A : Finset ℕ) (m : ℕ) : Prop where
  bounded : ∀ x ∈ A, x < 32
  includes : ∀ x ∈ A, x &&& m = m
  closed : ∀ x ∈ A, ∀ y ∈ A, x ||| y ∈ A

lemma Tree.sound (h : Admissible A m) (t : Tree) (yes no : List ℕ)
    (hy : ∀ x ∈ yes, x ∈ A) (hn : ∀ x ∈ no, x ∉ A)
    (ok : t.ok w m offset yes no = true) : 0 ≤ offset + ∑ x ∈ A, w x := by
  induction t generalizing yes no with
  | done =>
    rw [Tree.ok,decide_eq_true_eq,accumulate_sum] at ok
    have he : (range 32).filter (· ∈ A) = A := by
      ext x
      rw [mem_filter,mem_range]
      exact ⟨And.right,fun hx => ⟨h.bounded x hx,hx⟩⟩
    refine ok.trans (add_le_add_right ?_ _)
    calc
      _ ≤ ∑ x ∈ range 32, if x ∈ A then w x else 0 := by
        apply sum_le_sum
        intro x _
        unfold lower
        by_cases hx : x ∈ A
        · have hx' : x ∉ no := fun hh => hn _ hh hx
          simp [hx,hx',h.includes x hx]
          split
          · exact le_rfl
          · exact min_le_right _ _
        · have hx' : x ∉ yes := fun hh => hx (hy _ hh)
          rw [if_neg hx',if_neg hx]
          split
          · exact le_rfl
          · exact min_le_left _ _
      _ = _ := by rw [← sum_filter,he]
  | test x a b ia ib =>
    rw [Tree.ok,Bool.and_eq_true] at ok
    by_cases hx : x ∈ A
    · refine ib _ _ ?_ hn ok.2
      intro y he
      rw [extend,List.mem_cons,List.mem_eraseDups,List.mem_append,List.mem_map] at he
      rcases he with rfl | hy' | ⟨z,hz,rfl⟩
      · exact hx
      · exact hy _ hy'
      · exact h.closed x hx z (hy _ hz)
    · refine ia _ _ hy ?_ ok.1
      intro y he
      rcases List.mem_cons.mp he with rfl | he
      · exact hx
      · exact hn _ he

end FranklFive
#print axioms FranklFive.Tree.sound

/- The linear costs used in the five-point certificates. -/

namespace FranklFive
open Finset

/-- A test contributes a nonnegative multiple of either a signed degree
or a projection estimate at threshold k. -/
inductive Test where
  | degree (i w : ℕ)
  | project (i k w : ℕ)

def Test.valid : Test → Bool
  | .degree i _ => decide (i < 5)
  | .project i k _ => decide (i < 5 ∧ k ≤ 4)

def Test.cap : Test → ℤ
  | .degree _ w => -(w : ℤ)
  | .project _ _ w => 3 * (w : ℤ)

def Test.start (m t : ℕ) : Test → ℤ
  | .degree _ _ => 0
  | .project i k w =>
    if m.testBit i then 0 else if t < k then -2 * k * w else (k : ℤ) * w

def Test.unit (m t : ℕ) : Test → ℕ → ℤ
  | .degree i w, x => if x.testBit i then w else -(w : ℤ)
  | .project i k w, _ =>
    if m.testBit i then -3 * w else if t < k then 3 * (w : ℤ) else 0

abbrev Plan := List Test

def cap : Plan → ℤ
  | [] => 0
  | v :: l => v.cap + cap l

def start (m t : ℕ) : Plan → ℤ
  | [] => 0
  | v :: l => v.start m t + start m t l

def cost (m t : ℕ) : Plan → ℕ → ℤ
  | [],_ => 0
  | v :: l,x => v.unit m t x + cost m t l x

def check (l : Plan) (b : List ℕ) (tree : ℕ → ℕ → Tree) (m t : ℕ) : Bool :=
  (tree m t).ok (cost m t l) m (start m t l) [31] b

def verify (l : Plan) (b : List ℕ) (tree : ℕ → ℕ → Tree) : Bool :=
  decide (cap l < 0) && l.all Test.valid &&
  (List.range 32).all fun m => (List.range 5).all fun t => check l b tree m t

structure Certificate (l : Plan) (b : List ℕ) : Prop where
  negative : cap l < 0
  valid : l.all Test.valid = true
  correct : ∀ m < 32, ∀ t < 5, ∀ A : Finset ℕ, Admissible A m → 31 ∈ A →
    (∀ x ∈ b, x ∉ A) → 0 ≤ start m t l + ∑ x ∈ A, cost m t l x

theorem certified {l : Plan} {b : List ℕ} (tree : ℕ → ℕ → Tree)
    (h : verify l b tree = true) : Certificate l b := by
  rw [verify,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
  refine ⟨h.1.1,h.1.2,?_⟩
  intro m hm t ht A ha top hb
  have u := List.all_eq_true.mp h.2 m (List.mem_range.mpr hm)
  have v := List.all_eq_true.mp u t (List.mem_range.mpr ht)
  exact (tree m t).sound ha _ _ (by simpa using top) hb v

end FranklFive
#print axioms FranklFive.certified

/- The five selected points and the bit masks of their local traces. -/
namespace FranklFive
open Finset UnionClosed FranklBalanceFiber

variable {α : Type*} [DecidableEq α]
variable {A : Finset (Finset α)} {d : ℕ → α}
variable {n : ℕ} {R X Y : Finset α}

def tag (d : ℕ → α) (X : Finset α) : ℕ → ℕ
  | 0 => 0
  | n + 1 => tag d X n ||| (if d n ∈ X then 2 ^ n else 0)

lemma bit (i : ℕ) : (tag d X n).testBit i = true ↔ i < n ∧ d i ∈ X := by
  induction n with
  | zero => simp [tag]
  | succ n ih =>
    rw [tag,Nat.testBit_or,Bool.or_eq_true,ih]
    by_cases h : d n ∈ X
    · simp only [h,if_true,Nat.testBit_two_pow,decide_eq_true_eq]
      by_cases he : n = i
      · subst i
        simp [h]
      · simp only [he,or_false]
        exact and_congr_left' (by omega)
    · simp only [h,if_false,Nat.zero_testBit,Bool.false_eq_true,or_false]
      by_cases e : i = n
      · simp [e,h]
      · exact and_congr_left' (by omega)

lemma tag_lt : tag d X n < 2 ^ n := by
  induction n with
  | zero => simp [tag]
  | succ n ih =>
    rw [tag]
    apply Nat.or_lt_two_pow
    · rw [pow_succ]
      omega
    · have h := Nat.two_pow_pos n
      rw [pow_succ]
      split <;> omega

lemma tag_union : tag d (X ∪ Y) n = tag d X n ||| tag d Y n := by
  apply Nat.eq_of_testBit_eq
  intro i
  apply Bool.eq_iff_iff.mpr
  rw [Nat.testBit_or,Bool.or_eq_true,bit,bit,bit,mem_union,and_or_left]

def packed (d : ℕ → α) (A : Finset (Finset α)) :=
  A.image fun X => tag d X 5

def shared (d : ℕ → α) (A : Finset (Finset α)) (R : Finset α) :=
  tag d (R.filter fun i => ∀ U ∈ A, i ∈ U) 5

def Enumerates (d : ℕ → α) (R : Finset α) := (range 5).image d = R

lemma Enumerates.mem (v : Enumerates d R) {i : ℕ} (hi : i < 5) : d i ∈ R := by
  rw [← show (range 5).image d = R from v]
  exact mem_image_of_mem _ (mem_range.mpr hi)

lemma Enumerates.shared_bit (v : Enumerates d R) {i : ℕ} (hi : i < 5) :
    (shared d A R).testBit i = true ↔ ∀ U ∈ A, d i ∈ U := by
  simp only [shared,bit,hi,v.mem hi,mem_filter,true_and]

lemma Enumerates.decode (v : Enumerates d R) (hu : X ⊆ R) :
    ((range 5).filter fun i => (tag d X 5).testBit i).image d = X := by
  ext z
  constructor
  · intro hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    exact ((bit i).mp (mem_filter.mp hi).2).2
  · intro hz
    have hw : z ∈ (range 5).image d := by rw [show (range 5).image d = R from v]; exact hu hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hw
    exact mem_image_of_mem d (mem_filter.mpr ⟨hi,(bit i).mpr ⟨mem_range.mp hi,hz⟩⟩)

lemma Enumerates.injOn (v : Enumerates d R) (h : Local A R) :
    Set.InjOn (fun X => tag d X 5) ↑A := by
  intro X hx Y hy he
  change tag d X 5 = tag d Y 5 at he
  exact (v.decode (h.small _ hx)).symm.trans (by rw [he,v.decode (h.small _ hy)])

lemma Enumerates.top (v : Enumerates d R) (h : Local A R) : 31 ∈ packed d A := by
  have ht (i : ℕ) (hi : i < 5) : d i ∈ R := v.mem hi
  refine mem_image.mpr ⟨R,h.top,?_⟩
  simp only [tag,ht 0 (by decide),ht 1 (by decide),ht 2 (by decide),
    ht 3 (by decide),ht 4 (by decide),if_true]
  decide

lemma valid_cube (d : ℕ → α) (h : Local A R) :
    Admissible (packed d A) (shared d A R) := by
  constructor
  · intro x hx
    obtain ⟨U,_,rfl⟩ := mem_image.mp hx
    exact tag_lt (n := 5)
  · intro x hx
    obtain ⟨U,hu,rfl⟩ := mem_image.mp hx
    apply Nat.eq_of_testBit_eq
    intro i
    apply Bool.eq_iff_iff.mpr
    rw [Nat.testBit_and,Bool.and_eq_true]
    refine ⟨And.right,fun hv => ⟨?_,hv⟩⟩
    obtain ⟨hi,hv⟩ := (bit i).mp hv
    exact (bit i).mpr ⟨hi,(mem_filter.mp hv).2 U hu⟩
  · intro x hx y hy
    obtain ⟨U,hu,rfl⟩ := mem_image.mp hx
    obtain ⟨V,hv,rfl⟩ := mem_image.mp hy
    exact mem_image.mpr ⟨U ∪ V,h.closed U hu V hv,tag_union⟩

end FranklFive
#print axioms FranklFive.valid_cube

/- Soundness of the five-point tests on the original family. -/

namespace FranklFive
open Finset UnionClosed FranklBalanceFiber FranklBalance
variable {α : Type*} [DecidableEq α]
variable {A F : Finset (Finset α)} {d : ℕ → α}
variable {R : Finset α} {l : Plan} {b : List ℕ}

def Test.pay (d : ℕ → α) (A : Finset (Finset α)) : Test → ℤ
  | .degree i w => w * score A (d i)
  | .project i k w => w * tail A (d i) k

def net (d : ℕ → α) (A : Finset (Finset α)) : Plan → ℤ
  | [] => 0
  | v :: l => v.pay d A + net d A l

lemma Test.evaluate (v : Enumerates d R) (f : Test) (hf : f.valid = true) :
    f.pay d A = f.start (shared d A R) (min 4 #A) +
      ∑ X ∈ A, f.unit (shared d A R) (min 4 #A) (tag d X 5) := by
  cases f with
  | degree i w =>
    simp only [valid,decide_eq_true_eq] at hf
    simp only [pay,score,mul_sum,start,zero_add,unit,bit,hf,true_and,signed,mul_ite,
      mul_one,mul_neg]
  | project i k w =>
    simp only [valid,decide_eq_true_eq] at hf
    simp only [pay,start,unit,v.shared_bit hf.1,sum_const,nsmul_eq_mul,FranklBalance.tail]
    by_cases he : ∃ X ∈ A, d i ∉ X
    · have hh : ¬ ∀ X ∈ A, d i ∈ X := by push Not; exact he
      rw [if_neg hh,if_neg hh,if_pos he,rate]
      by_cases h : min 4 #A < k
      · rw [if_pos h,if_pos h,max_eq_left (by omega)]
        ring
      · rw [if_neg h,if_neg h,max_eq_right (by omega)]
        ring
    · have hh : ∀ X ∈ A, d i ∈ X := by push Not at he; exact he
      rw [if_pos hh,if_pos hh,if_neg he]
      ring

lemma evaluate (v : Enumerates d R) (hl : l.all Test.valid = true) :
    net d A l = start (shared d A R) (min 4 #A) l +
      ∑ X ∈ A, cost (shared d A R) (min 4 #A) l (tag d X 5) := by
  induction l with
  | nil => simp [net,start,cost]
  | cons f l ih =>
    rw [List.all_cons,Bool.and_eq_true] at hl
    simp only [net,start,cost,sum_add_distrib,f.evaluate v hl.1,ih hl.2]
    ring

lemma Certificate.local_bound (c : Certificate l b) (v : Enumerates d R) (h : Local A R)
    (hb : ∀ x ∈ b, x ∉ packed d A) : 0 ≤ net d A l := by
  have hm : shared d A R < 32 := tag_lt (n := 5)
  have he := c.correct _ hm (min 4 #A) (by omega) _ (valid_cube d h) (v.top h) hb
  rw [evaluate v c.valid]
  rw [packed,sum_image (v.injOn h)] at he
  exact he

lemma Test.global_bound (v : Enumerates d R) (uc : IsUnionClosed F)
    (rank : BreadthThree F) (hr : Rare F) (h : Atom F R)
    (f : Test) (hf : f.valid = true) :
    (∑ Y ∈ (cuts F R).erase ∅, f.pay d (pieces F R Y)) ≤ f.cap := by
  cases f with
  | degree i w =>
    simp only [valid,decide_eq_true_eq] at hf
    simp only [pay,← mul_sum,cap]
    have ht := mul_le_mul_of_nonneg_left (score_bound h hr (v.mem hf)) (Int.natCast_nonneg w)
    simpa only [mul_neg,mul_one] using ht
  | project i k w =>
    simp only [valid,decide_eq_true_eq] at hf
    simp only [pay,← mul_sum,cap]
    have ht := mul_le_mul_of_nonneg_left (tail_le uc rank hr h (v.mem hf.1) k)
      (Int.natCast_nonneg w)
    exact ht.trans_eq (mul_comm _ _)

lemma global_bound (v : Enumerates d R) (uc : IsUnionClosed F)
    (rank : BreadthThree F) (hr : Rare F) (h : Atom F R) (hl : l.all Test.valid = true) :
    (∑ Y ∈ (cuts F R).erase ∅, net d (pieces F R Y) l) ≤ cap l := by
  induction l with
  | nil => simp [net,cap]
  | cons f l ih =>
    rw [List.all_cons,Bool.and_eq_true] at hl
    simp only [net,cap,sum_add_distrib]
    exact add_le_add (f.global_bound v uc rank hr h hl.1) (ih hl.2)

theorem Certificate.eliminate (c : Certificate l b) (v : Enumerates d R)
    (uc : IsUnionClosed F) (rank : BreadthThree F) (hr : Rare F) (h : Atom F R)
    (hb : ∀ Y, ∀ x ∈ b, x ∉ packed d (pieces F R Y)) : False := by
  have hu := global_bound v uc rank hr h c.valid
  refine c.negative.not_ge (le_trans ?_ hu)
  apply sum_nonneg
  intro Y hY
  exact c.local_bound v (pieces_local uc h (mem_erase.mp hY).2) (hb Y)

end FranklFive
#print axioms FranklFive.Certificate.eliminate

/- A complete five-point template certificate. -/

namespace FranklFive

def plan10001 : Plan :=
  [.degree 1 6, .degree 2 12, .degree 3 12, .degree 4 14,
   .project 2 2 1, .project 3 2 1, .project 4 2 1, .project 2 3 2,
   .project 3 3 2, .project 4 3 2, .project 0 4 1, .project 1 4 2]

def omit10001 : List ℕ := [1, 2, 3, 5, 9, 18]

def route10001 : ℕ → ℕ → Tree
  | 0, 3 =>
    .test 0 .done
      (.test 4
        (.test 8 .done
          (.test 16 .done .done))
        (.test 8
          (.test 16 .done .done)
          (.test 16 .done .done)))
  | 0, 4 =>
    .test 0
      (.test 4
        (.test 8 .done
          (.test 6 .done .done))
        (.test 16
          (.test 17 .done
            (.test 8 .done .done))
          (.test 8 .done .done)))
      (.test 4
        (.test 8
          (.test 16
            (.test 17 .done
              (.test 6
                (.test 7 .done .done) .done))
            (.test 6
              (.test 7
                (.test 10
                  (.test 11 .done .done) .done)
                (.test 10 .done .done))
              (.test 10
                (.test 11 .done .done) .done)))
          (.test 6
            (.test 7
              (.test 16
                (.test 17
                  (.test 19 .done .done)
                  (.test 10
                    (.test 11 .done .done) .done))
                (.test 10
                  (.test 11
                    (.test 17 .done
                      (.test 19 .done .done)) .done)
                  (.test 17 .done .done)))
              (.test 16
                (.test 17 .done .done) .done))
            (.test 16
              (.test 17
                (.test 19 .done .done) .done) .done)))
        (.test 16
          (.test 17
            (.test 19
              (.test 8
                (.test 10
                  (.test 11 .done .done) .done)
                (.test 6
                  (.test 7
                    (.test 10
                      (.test 11 .done .done) .done)
                    (.test 10 .done .done))
                  (.test 7
                    (.test 10 .done
                      (.test 11 .done .done)) .done)))
              (.test 8 .done .done))
            (.test 8
              (.test 10
                (.test 11
                  (.test 6
                    (.test 7 .done .done) .done) .done) .done)
              (.test 19 .done .done)))
          (.test 8
            (.test 10
              (.test 11
                (.test 6
                  (.test 7
                    (.test 17 .done
                      (.test 19 .done .done)) .done)
                  (.test 17 .done .done)) .done) .done)
            (.test 6
              (.test 10
                (.test 17 .done .done) .done) .done))))
  | 4, 4 =>
    .test 4 .done
      (.test 6 .done
        (.test 7 .done
          (.test 20
            (.test 12
              (.test 13
                (.test 21 .done .done) .done) .done) .done)))
  | 8, 4 =>
    .test 8 .done
      (.test 10 .done
        (.test 11 .done
          (.test 24
            (.test 12
              (.test 13
                (.test 25 .done .done) .done) .done) .done)))
  | 16, 4 =>
    .test 16 .done
      (.test 17 .done
        (.test 19 .done
          (.test 20
            (.test 21
              (.test 24
                (.test 25 .done .done) .done) .done) .done)))
  | _, _ => .done

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 3000 in
theorem checked10001 : Certificate plan10001 omit10001 :=
  certified route10001 (by decide +kernel)

end FranklFive
#print axioms FranklFive.checked10001

/- A complete five-point template certificate. -/

namespace FranklFive

def plan10000 : Plan :=
  [.degree 1 3, .degree 2 6, .degree 3 6, .degree 4 6,
   .project 0 3 2, .project 2 3 1, .project 3 3 1, .project 4 3 1]

def omit10000 : List ℕ := [1, 2, 3, 5, 9, 17]

def route10000 : ℕ → ℕ → Tree
  | 0, 3 | 0, 4 =>
    .test 0
      (.test 4 .done
        (.test 8 .done
          (.test 16 .done .done)))
      (.test 4
        (.test 8
          (.test 16
            (.test 6 .done
              (.test 10 .done .done))
            (.test 6
              (.test 7
                (.test 10
                  (.test 11 .done .done) .done) .done)
              (.test 10 .done .done)))
          (.test 6
            (.test 7
              (.test 16
                (.test 18
                  (.test 19 .done .done) .done)
                (.test 10
                  (.test 11
                    (.test 18
                      (.test 19 .done .done) .done) .done)
                  (.test 11 .done .done)))
              (.test 16 .done .done))
            (.test 16
              (.test 18 .done .done) .done)))
        (.test 8
          (.test 10
            (.test 11
              (.test 16
                (.test 18
                  (.test 19 .done .done) .done)
                (.test 6
                  (.test 7
                    (.test 18
                      (.test 19 .done .done) .done) .done)
                  (.test 7 .done .done)))
              (.test 16 .done .done))
            (.test 16
              (.test 18 .done .done) .done))
          (.test 16
            (.test 18
              (.test 19
                (.test 6
                  (.test 7
                    (.test 10
                      (.test 11 .done .done) .done) .done)
                  (.test 7 .done .done)) .done) .done)
            (.test 6
              (.test 10 .done .done) .done))))
  | 1, 3 | 1, 4 =>
    .test 7
      (.test 11 .done
        (.test 19 .done .done))
      (.test 11
        (.test 19 .done .done)
        (.test 19 .done
          (.test 25 .done
            (.test 13 .done .done))))
  | 3, 3 | 3, 4 =>
    .test 19 .done
      (.test 7 .done .done)
  | 5, 3 | 5, 4 =>
    .test 7 .done
      (.test 21 .done
        (.test 13 .done .done))
  | 9, 3 | 9, 4 =>
    .test 11 .done
      (.test 25 .done
        (.test 13 .done .done))
  | 17, 3 | 17, 4 =>
    .test 19 .done
      (.test 21 .done
        (.test 25 .done .done))
  | _, _ => .done

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 3000 in
theorem checked10000 : Certificate plan10000 omit10000 :=
  certified route10000 (by decide +kernel)

end FranklFive
#print axioms FranklFive.checked10000

/- A complete five-point template certificate. -/

namespace FranklFive

def plan10012 : Plan :=
  [.degree 0 4, .degree 1 5, .degree 2 5, .degree 3 9,
   .degree 4 9, .project 0 3 2, .project 2 3 2, .project 3 3 2,
   .project 4 3 2]

def omit10012 : List ℕ := [1, 2, 3, 4, 5, 10, 20]

def route10012 : ℕ → ℕ → Tree
  | 0, 3 | 0, 4 =>
    .test 0
      (.test 8 .done
        (.test 6 .done
          (.test 16 .done .done)))
      (.test 8
        (.test 16
          (.test 6 .done
            (.test 9
              (.test 17 .done .done) .done))
          (.test 12
            (.test 9
              (.test 6
                (.test 7 .done .done)
                (.test 17
                  (.test 7 .done .done) .done))
              (.test 6 .done .done))
            (.test 6 .done .done)))
        (.test 6
          (.test 7
            (.test 16
              (.test 18
                (.test 17 .done .done) .done)
              (.test 12
                (.test 9
                  (.test 17
                    (.test 18 .done .done) .done)
                  (.test 18 .done .done))
                (.test 9 .done .done)))
            (.test 16 .done .done))
          (.test 16
            (.test 18
              (.test 17
                (.test 9
                  (.test 7 .done .done) .done) .done) .done) .done)))
  | 8, 3 | 8, 4 =>
    .test 8 .done
      (.test 9 .done
        (.test 12 .done
          (.test 24
            (.test 11 .done .done) .done)))
  | 9, 3 | 9, 4 =>
    .test 9 .done
      (.test 11 .done
        (.test 13 .done .done))
  | 16, 3 | 16, 4 =>
    .test 16 .done
      (.test 17 .done
        (.test 18 .done
          (.test 24
            (.test 21 .done .done) .done)))
  | 17, 3 | 17, 4 =>
    .test 17 .done
      (.test 19 .done
        (.test 21 .done .done))
  | _, _ => .done

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 3000 in
theorem checked10012 : Certificate plan10012 omit10012 :=
  certified route10012 (by decide +kernel)

end FranklFive
#print axioms FranklFive.checked10012

/- A complete five-point template certificate. -/

namespace FranklFive

def plan10043 : Plan :=
  [.degree 0 1, .degree 1 3, .degree 2 3, .degree 3 3,
   .degree 4 3, .project 1 3 1, .project 2 3 1, .project 3 3 1,
   .project 4 3 1]

def omit10043 : List ℕ := [1, 2, 3, 5, 8, 16, 24]

def route10043 : ℕ → ℕ → Tree
  | 0, 3 | 0, 4 =>
    .test 0 .done
      (.test 4
        (.test 9 .done
          (.test 6
            (.test 18
              (.test 20 .done .done) .done) .done))
        (.test 10
          (.test 18
            (.test 9
              (.test 17 .done
                (.test 6
                  (.test 12 .done .done) .done))
              (.test 17
                (.test 6
                  (.test 20 .done .done) .done) .done))
            (.test 17 .done .done))
          (.test 18
            (.test 9 .done .done) .done)))
  | 4, 3 | 4, 4 =>
    .test 4 .done
      (.test 6
        (.test 12
          (.test 20 .done
            (.test 7 .done .done))
          (.test 7
            (.test 20 .done
              (.test 13 .done .done))
            (.test 20 .done .done)))
        (.test 12
          (.test 13
            (.test 20 .done
              (.test 7 .done .done))
            (.test 20 .done .done))
          (.test 20
            (.test 21
              (.test 7 .done .done) .done) .done)))
  | 6, 3 | 6, 4 =>
    .test 6 .done
      (.test 7 .done
        (.test 22 .done .done))
  | 8, 3 | 8, 4 =>
    .test 9 .done
      (.test 10 .done
        (.test 12 .done .done))
  | 10, 3 | 10, 4 =>
    .test 10 .done
      (.test 11 .done
        (.test 26 .done .done))
  | 12, 3 | 12, 4 =>
    .test 12 .done
      (.test 13 .done
        (.test 28 .done .done))
  | 16, 3 | 16, 4 =>
    .test 17 .done
      (.test 18 .done
        (.test 20 .done .done))
  | 18, 3 | 18, 4 =>
    .test 18 .done
      (.test 19 .done
        (.test 22 .done .done))
  | 20, 3 | 20, 4 =>
    .test 20 .done
      (.test 21 .done
        (.test 22 .done .done))
  | _, _ => .done

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 3000 in
theorem checked10043 : Certificate plan10043 omit10043 :=
  certified route10043 (by decide +kernel)

end FranklFive
#print axioms FranklFive.checked10043

/-
# Missing singletons and pairs

For each deleted point a, the other four points have some missing
singleton b. This forbids traces {b} and {a,b} on the whole row.
-/

namespace FranklFive
open Finset UnionClosed FranklBalanceFiber FranklBalance
variable {α : Type*} [DecidableEq α]
variable {F : Finset (Finset α)} {R : Finset α} {a b c d e : α}

def No (F : Finset (Finset α)) (R U : Finset α) := ∀ X ∈ F, X ∩ R ≠ U

lemma No.flip (h : No F R {a,b}) : No F R {b,a} := by
  rw [show ({b,a} : Finset α) = {a,b} by ext; grind]
  exact h

structure Ban (F : Finset (Finset α)) (R : Finset α) (a b : α) : Prop where
  point : No F R {b}
  edge : No F R {a,b}

structure Setup (F : Finset (Finset α)) (R : Finset α) : Prop where
  uc : IsUnionClosed F
  rank : BreadthThree F
  hr : Rare F
  atom : Atom F R
  size : #R = 5

lemma Setup.choose (h : Setup F R) (ha : a ∈ R) : ∃ b ∈ R, b ≠ a ∧ Ban F R a b := by
  have hm := h.rank (R.erase a) (by rw [card_erase_of_mem ha,h.size])
  push Not at hm
  obtain ⟨b,hb,he⟩ := hm
  obtain ⟨hne,hbr⟩ := mem_erase.mp hb
  refine ⟨b,hbr,hne,?_,?_⟩
  · intro X hx heq
    apply he X hx
    rw [inter_erase,heq]
    exact erase_eq_of_notMem (by simp [Ne.symm hne])
  · intro X hx heq
    apply he X hx
    rw [inter_erase,heq]
    ext
    grind

lemma Setup.four (h : Setup F R) (he : R = {a,b,c,d,e}) :
    Ban F R a b ∨ Ban F R a c ∨ Ban F R a d ∨ Ban F R a e := by
  obtain ⟨x,hx,hne,hh⟩ := h.choose (show a ∈ R by simp [he])
  simp only [he,mem_insert,mem_singleton,hne,false_or] at hx
  rcases hx with rfl | rfl | rfl | rfl <;> tauto

def labels (a b c d e : α) : ℕ → α
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => d
  | _ => e

lemma listed (he : R = {a,b,c,d,e}) : Enumerates (labels a b c d e) R := by
  unfold Enumerates
  rw [show range 5 = {0,1,2,3,4} by decide]
  simp only [image_insert,image_singleton,labels,he]

lemma omit_packed {D : ℕ → α} (v : Enumerates D R) (Y : Finset α) (x : ℕ)
    (hno : No F R (((range 5).filter fun i => x.testBit i).image D)) :
    x ∉ packed D (pieces F R Y) := by
  intro hu
  obtain ⟨U,hU,rfl⟩ := mem_image.mp hu
  obtain ⟨X,hX,rfl⟩ := mem_image.mp hU
  exact hno X (mem_filter.mp hX).1 (v.decode inter_subset_right).symm

end FranklFive
#print axioms FranklFive.Setup.choose

/- Application of the four sets of missing traces. -/

namespace FranklFive
open Finset
variable {α : Type*} [DecidableEq α]
variable {F : Finset (Finset α)} {R : Finset α} {a b c d e : α}

lemma case10000 (h : Setup F R) (he : R = {a,b,c,d,e})
    (h1 : No F R {a})
    (h2 : No F R {b})
    (h3 : No F R {a,b})
    (h5 : No F R {a,c})
    (h9 : No F R {a,d})
    (h17 : No F R {a,e}) : False := by
  have v := listed he
  refine checked10000.eliminate v h.uc h.rank h.hr h.atom ?_
  intro Y x hx
  simp only [omit10000,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
  · apply omit_packed v Y
    rw [show ((range 5).filter fun i => (1 : ℕ).testBit i) = {0} by decide]
    simpa only [image_insert,image_singleton,labels] using h1
  · apply omit_packed v Y
    rw [show ((range 5).filter fun i => (2 : ℕ).testBit i) = {1} by decide]
    simpa only [image_insert,image_singleton,labels] using h2
  · apply omit_packed v Y
    rw [show ((range 5).filter fun i => (3 : ℕ).testBit i) = {0,1} by decide]
    simpa only [image_insert,image_singleton,labels] using h3
  · apply omit_packed v Y
    rw [show ((range 5).filter fun i => (5 : ℕ).testBit i) = {0,2} by decide]
    simpa only [image_insert,image_singleton,labels] using h5
  · apply omit_packed v Y
    rw [show ((range 5).filter fun i => (9 : ℕ).testBit i) = {0,3} by decide]
    simpa only [image_insert,image_singleton,labels] using h9
  · apply omit_packed v Y
    rw [show ((range 5).filter fun i => (17 : ℕ).testBit i) = {0,4} by decide]
    simpa only [image_insert,image_singleton,labels] using h17

lemma case10001 (h : Setup F R) (he : R = {a,b,c,d,e})
    (h1 : No F R {a})
    (h2 : No F R {b})
    (h3 : No F R {a,b})
    (h5 : No F R {a,c})
    (h9 : No F R {a,d})
    (h18 : No F R {b,e}) : False := by
  have v := listed he
  refine checked10001.eliminate v h.uc h.rank h.hr h.atom ?_
  intro Y x hx
  simp only [omit10001,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
  · apply omit_packed v Y
    rw [show ((range 5).filter fun i => (1 : ℕ).testBit i) = {0} by decide]
    simpa only [image_insert,image_singleton,labels] using h1
  · apply omit_packed v Y
    rw [show ((range 5).filter fun i => (2 : ℕ).testBit i) = {1} by decide]
    simpa only [image_insert,image_singleton,labels] using h2
  · apply omit_packed v Y
    rw [show ((range 5).filter fun i => (3 : ℕ).testBit i) = {0,1} by decide]
    simpa only [image_insert,image_singleton,labels] using h3
  · apply omit_packed v Y
    rw [show ((range 5).filter fun i => (5 : ℕ).testBit i) = {0,2} by decide]
    simpa only [image_insert,image_singleton,labels] using h5
  · apply omit_packed v Y
    rw [show ((range 5).filter fun i => (9 : ℕ).testBit i) = {0,3} by decide]
    simpa only [image_insert,image_singleton,labels] using h9
  · apply omit_packed v Y
    rw [show ((range 5).filter fun i => (18 : ℕ).testBit i) = {1,4} by decide]
    simpa only [image_insert,image_singleton,labels] using h18

lemma case10012 (h : Setup F R) (he : R = {a,b,c,d,e})
    (h1 : No F R {a})
    (h2 : No F R {b})
    (h3 : No F R {a,b})
    (h4 : No F R {c})
    (h5 : No F R {a,c})
    (h10 : No F R {b,d})
    (h20 : No F R {c,e}) : False := by
  have v := listed he
  refine checked10012.eliminate v h.uc h.rank h.hr h.atom ?_
  intro Y x hx
  simp only [omit10012,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply omit_packed v Y
    rw [show ((range 5).filter fun i => (1 : ℕ).testBit i) = {0} by decide]
    simpa only [image_insert,image_singleton,labels] using h1
  · apply omit_packed v Y
    rw [show ((range 5).filter fun i => (2 : ℕ).testBit i) = {1} by decide]
    simpa only [image_insert,image_singleton,labels] using h2
  · apply omit_packed v Y
    rw [show ((range 5).filter fun i => (3 : ℕ).testBit i) = {0,1} by decide]
    simpa only [image_insert,image_singleton,labels] using h3
  · apply omit_packed v Y
    rw [show ((range 5).filter fun i => (4 : ℕ).testBit i) = {2} by decide]
    simpa only [image_insert,image_singleton,labels] using h4
  · apply omit_packed v Y
    rw [show ((range 5).filter fun i => (5 : ℕ).testBit i) = {0,2} by decide]
    simpa only [image_insert,image_singleton,labels] using h5
  · apply omit_packed v Y
    rw [show ((range 5).filter fun i => (10 : ℕ).testBit i) = {1,3} by decide]
    simpa only [image_insert,image_singleton,labels] using h10
  · apply omit_packed v Y
    rw [show ((range 5).filter fun i => (20 : ℕ).testBit i) = {2,4} by decide]
    simpa only [image_insert,image_singleton,labels] using h20

lemma case10043 (h : Setup F R) (he : R = {a,b,c,d,e})
    (h1 : No F R {a})
    (h2 : No F R {b})
    (h3 : No F R {a,b})
    (h5 : No F R {a,c})
    (h8 : No F R {d})
    (h16 : No F R {e})
    (h24 : No F R {d,e}) : False := by
  have v := listed he
  refine checked10043.eliminate v h.uc h.rank h.hr h.atom ?_
  intro Y x hx
  simp only [omit10043,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply omit_packed v Y
    rw [show ((range 5).filter fun i => (1 : ℕ).testBit i) = {0} by decide]
    simpa only [image_insert,image_singleton,labels] using h1
  · apply omit_packed v Y
    rw [show ((range 5).filter fun i => (2 : ℕ).testBit i) = {1} by decide]
    simpa only [image_insert,image_singleton,labels] using h2
  · apply omit_packed v Y
    rw [show ((range 5).filter fun i => (3 : ℕ).testBit i) = {0,1} by decide]
    simpa only [image_insert,image_singleton,labels] using h3
  · apply omit_packed v Y
    rw [show ((range 5).filter fun i => (5 : ℕ).testBit i) = {0,2} by decide]
    simpa only [image_insert,image_singleton,labels] using h5
  · apply omit_packed v Y
    rw [show ((range 5).filter fun i => (8 : ℕ).testBit i) = {3} by decide]
    simpa only [image_insert,image_singleton,labels] using h8
  · apply omit_packed v Y
    rw [show ((range 5).filter fun i => (16 : ℕ).testBit i) = {4} by decide]
    simpa only [image_insert,image_singleton,labels] using h16
  · apply omit_packed v Y
    rw [show ((range 5).filter fun i => (24 : ℕ).testBit i) = {3,4} by decide]
    simpa only [image_insert,image_singleton,labels] using h24

end FranklFive
#print axioms FranklFive.case10000
#print axioms FranklFive.case10001
#print axioms FranklFive.case10012
#print axioms FranklFive.case10043

/- Permutations of the labels on a five-point row. -/

namespace FranklFive
open Finset
variable {α : Type*} [DecidableEq α]
variable {F : Finset (Finset α)} {R : Finset α} {a b c d e : α}

lemma order01324 (he : R = {a,b,c,d,e}) : R = {a,b,d,c,e} := by
  ext
  simp only [he,mem_insert,mem_singleton]
  tauto

lemma order01342 (he : R = {a,b,c,d,e}) : R = {a,b,d,e,c} := by
  ext
  simp only [he,mem_insert,mem_singleton]
  tauto

lemma order01423 (he : R = {a,b,c,d,e}) : R = {a,b,e,c,d} := by
  ext
  simp only [he,mem_insert,mem_singleton]
  tauto

lemma order02134 (he : R = {a,b,c,d,e}) : R = {a,c,b,d,e} := by
  ext
  simp only [he,mem_insert,mem_singleton]
  tauto

lemma order02143 (he : R = {a,b,c,d,e}) : R = {a,c,b,e,d} := by
  ext
  simp only [he,mem_insert,mem_singleton]
  tauto

lemma order03124 (he : R = {a,b,c,d,e}) : R = {a,d,b,c,e} := by
  ext
  simp only [he,mem_insert,mem_singleton]
  tauto

lemma order03142 (he : R = {a,b,c,d,e}) : R = {a,d,b,e,c} := by
  ext
  simp only [he,mem_insert,mem_singleton]
  tauto

lemma order04123 (he : R = {a,b,c,d,e}) : R = {a,e,b,c,d} := by
  ext
  simp only [he,mem_insert,mem_singleton]
  tauto

lemma order04132 (he : R = {a,b,c,d,e}) : R = {a,e,b,d,c} := by
  ext
  simp only [he,mem_insert,mem_singleton]
  tauto

lemma order10234 (he : R = {a,b,c,d,e}) : R = {b,a,c,d,e} := by
  ext
  simp only [he,mem_insert,mem_singleton]
  tauto

lemma order10324 (he : R = {a,b,c,d,e}) : R = {b,a,d,c,e} := by
  ext
  simp only [he,mem_insert,mem_singleton]
  tauto

lemma order10342 (he : R = {a,b,c,d,e}) : R = {b,a,d,e,c} := by
  ext
  simp only [he,mem_insert,mem_singleton]
  tauto

lemma order10423 (he : R = {a,b,c,d,e}) : R = {b,a,e,c,d} := by
  ext
  simp only [he,mem_insert,mem_singleton]
  tauto

lemma order12034 (he : R = {a,b,c,d,e}) : R = {b,c,a,d,e} := by
  ext
  simp only [he,mem_insert,mem_singleton]
  tauto

lemma order12043 (he : R = {a,b,c,d,e}) : R = {b,c,a,e,d} := by
  ext
  simp only [he,mem_insert,mem_singleton]
  tauto

lemma order13024 (he : R = {a,b,c,d,e}) : R = {b,d,a,c,e} := by
  ext
  simp only [he,mem_insert,mem_singleton]
  tauto

lemma order13042 (he : R = {a,b,c,d,e}) : R = {b,d,a,e,c} := by
  ext
  simp only [he,mem_insert,mem_singleton]
  tauto

lemma order14023 (he : R = {a,b,c,d,e}) : R = {b,e,a,c,d} := by
  ext
  simp only [he,mem_insert,mem_singleton]
  tauto

lemma order14032 (he : R = {a,b,c,d,e}) : R = {b,e,a,d,c} := by
  ext
  simp only [he,mem_insert,mem_singleton]
  tauto

lemma order20134 (he : R = {a,b,c,d,e}) : R = {c,a,b,d,e} := by
  ext
  simp only [he,mem_insert,mem_singleton]
  tauto

lemma order20341 (he : R = {a,b,c,d,e}) : R = {c,a,d,e,b} := by
  ext
  simp only [he,mem_insert,mem_singleton]
  tauto

lemma order21304 (he : R = {a,b,c,d,e}) : R = {c,b,d,a,e} := by
  ext
  simp only [he,mem_insert,mem_singleton]
  tauto

lemma order21340 (he : R = {a,b,c,d,e}) : R = {c,b,d,e,a} := by
  ext
  simp only [he,mem_insert,mem_singleton]
  tauto

lemma order21403 (he : R = {a,b,c,d,e}) : R = {c,b,e,a,d} := by
  ext
  simp only [he,mem_insert,mem_singleton]
  tauto

lemma order23401 (he : R = {a,b,c,d,e}) : R = {c,d,e,a,b} := by
  ext
  simp only [he,mem_insert,mem_singleton]
  tauto

lemma order24301 (he : R = {a,b,c,d,e}) : R = {c,e,d,a,b} := by
  ext
  simp only [he,mem_insert,mem_singleton]
  tauto

lemma order30124 (he : R = {a,b,c,d,e}) : R = {d,a,b,c,e} := by
  ext
  simp only [he,mem_insert,mem_singleton]
  tauto

lemma order30241 (he : R = {a,b,c,d,e}) : R = {d,a,c,e,b} := by
  ext
  simp only [he,mem_insert,mem_singleton]
  tauto

lemma order31240 (he : R = {a,b,c,d,e}) : R = {d,b,c,e,a} := by
  ext
  simp only [he,mem_insert,mem_singleton]
  tauto

lemma order32401 (he : R = {a,b,c,d,e}) : R = {d,c,e,a,b} := by
  ext
  simp only [he,mem_insert,mem_singleton]
  tauto

lemma order34201 (he : R = {a,b,c,d,e}) : R = {d,e,c,a,b} := by
  ext
  simp only [he,mem_insert,mem_singleton]
  tauto

lemma order40123 (he : R = {a,b,c,d,e}) : R = {e,a,b,c,d} := by
  ext
  simp only [he,mem_insert,mem_singleton]
  tauto

lemma order40231 (he : R = {a,b,c,d,e}) : R = {e,a,c,d,b} := by
  ext
  simp only [he,mem_insert,mem_singleton]
  tauto

lemma order41230 (he : R = {a,b,c,d,e}) : R = {e,b,c,d,a} := by
  ext
  simp only [he,mem_insert,mem_singleton]
  tauto

lemma order42301 (he : R = {a,b,c,d,e}) : R = {e,c,d,a,b} := by
  ext
  simp only [he,mem_insert,mem_singleton]
  tauto

lemma order43201 (he : R = {a,b,c,d,e}) : R = {e,d,c,a,b} := by
  ext
  simp only [he,mem_insert,mem_singleton]
  tauto

end FranklFive

/- Checking the remaining assignments after fixing the first two arrows. -/

namespace FranklFive
open Finset
variable {α : Type*} [DecidableEq α]
variable {F : Finset (Finset α)} {R : Finset α} {a b c d e : α}

set_option maxHeartbeats 2000000 in
lemma route0 (h : Setup F R) (he : R = {a,b,c,d,e}) (h0 : Ban F R a b)
    (h1 : Ban F R b a) : False := by
  have hC := h.four (order20134 he)
  have hD := h.four (order30124 he)
  have hE := h.four (order40123 he)
  rcases hC with h2 | h2 | h2 | h2 <;>
    rcases hD with h3 | h3 | h3 | h3 <;>
    rcases hE with h4 | h4 | h4 | h4
  · exact case10000 h he h1.point h0.point h0.edge h2.edge.flip h3.edge.flip h4.edge.flip
  · exact case10001 h he h1.point h0.point h0.edge h2.edge.flip h3.edge.flip h4.edge.flip
  · exact case10001 h (order02134 he) h1.point h4.point h2.edge.flip h0.edge h3.edge.flip h4.edge.flip
  · exact case10001 h (order03124 he) h1.point h4.point h3.edge.flip h0.edge h2.edge.flip h4.edge.flip
  · exact case10001 h (order01423 he) h1.point h0.point h0.edge h4.edge.flip h2.edge.flip h3.edge.flip
  · exact case10001 h (order10342 he) h0.point h1.point h1.edge h3.edge.flip h4.edge.flip h2.edge.flip
  · exact case10012 h he h1.point h0.point h0.edge h4.point h2.edge.flip h3.edge.flip h4.edge.flip
  · exact case10012 h (order10324 he) h0.point h1.point h1.edge h4.point h3.edge.flip h2.edge.flip h4.edge.flip
  · exact case10001 h (order02143 he) h1.point h3.point h2.edge.flip h0.edge h4.edge.flip h3.edge.flip
  · exact case10012 h (order02134 he) h1.point h3.point h2.edge.flip h0.point h0.edge h3.edge.flip h4.edge.flip
  · exact case10001 h (order20341 he) h3.point h1.point h2.edge h3.edge.flip h4.edge.flip h0.edge
  · exact case10043 h (order32401 he) h4.point h3.point h3.edge h4.edge.flip h1.point h0.point h0.edge
  · exact case10001 h (order04123 he) h1.point h3.point h4.edge.flip h0.edge h2.edge.flip h3.edge.flip
  · exact case10012 h (order10423 he) h0.point h1.point h1.edge h3.point h4.edge.flip h2.edge.flip h3.edge.flip
  · exact case10043 h (order42301 he) h3.point h4.point h4.edge h3.edge.flip h1.point h0.point h0.edge
  · exact case10043 h he h1.point h0.point h0.edge h2.edge.flip h4.point h3.point h3.edge
  · exact case10001 h (order01342 he) h1.point h0.point h0.edge h3.edge.flip h4.edge.flip h2.edge.flip
  · exact case10001 h (order10423 he) h0.point h1.point h1.edge h4.edge.flip h2.edge.flip h3.edge.flip
  · exact case10012 h (order10234 he) h0.point h1.point h1.edge h4.point h2.edge.flip h3.edge.flip h4.edge.flip
  · exact case10012 h (order01324 he) h1.point h0.point h0.edge h4.point h3.edge.flip h2.edge.flip h4.edge.flip
  · exact case10001 h (order10234 he) h0.point h1.point h1.edge h2.edge.flip h3.edge.flip h4.edge.flip
  · exact case10000 h (order10234 he) h0.point h1.point h1.edge h2.edge.flip h3.edge.flip h4.edge.flip
  · exact case10001 h (order12034 he) h0.point h4.point h2.edge.flip h1.edge h3.edge.flip h4.edge.flip
  · exact case10001 h (order13024 he) h0.point h4.point h3.edge.flip h1.edge h2.edge.flip h4.edge.flip
  · exact case10012 h (order12034 he) h0.point h3.point h2.edge.flip h1.point h1.edge h3.edge.flip h4.edge.flip
  · exact case10001 h (order12043 he) h0.point h3.point h2.edge.flip h1.edge h4.edge.flip h3.edge.flip
  · exact case10001 h (order21340 he) h3.point h0.point h2.edge h3.edge.flip h4.edge.flip h1.edge
  · exact case10043 h (order32401 he) h4.point h3.point h3.edge h4.edge.flip h1.point h0.point h0.edge
  · exact case10012 h (order01423 he) h1.point h0.point h0.edge h3.point h4.edge.flip h2.edge.flip h3.edge.flip
  · exact case10001 h (order14023 he) h0.point h3.point h4.edge.flip h1.edge h2.edge.flip h3.edge.flip
  · exact case10043 h (order42301 he) h3.point h4.point h4.edge h3.edge.flip h1.point h0.point h0.edge
  · exact case10043 h (order10234 he) h0.point h1.point h1.edge h2.edge.flip h4.point h3.point h3.edge
  · exact case10001 h (order03142 he) h1.point h2.point h3.edge.flip h0.edge h4.edge.flip h2.edge.flip
  · exact case10012 h (order01342 he) h1.point h0.point h0.edge h2.point h3.edge.flip h4.edge.flip h2.edge.flip
  · exact case10043 h (order23401 he) h4.point h2.point h2.edge h4.edge.flip h1.point h0.point h0.edge
  · exact case10001 h (order30241 he) h2.point h1.point h3.edge h2.edge.flip h4.edge.flip h0.edge
  · exact case10012 h (order10342 he) h0.point h1.point h1.edge h2.point h3.edge.flip h4.edge.flip h2.edge.flip
  · exact case10001 h (order13042 he) h0.point h2.point h3.edge.flip h1.edge h4.edge.flip h2.edge.flip
  · exact case10043 h (order23401 he) h4.point h2.point h2.edge h4.edge.flip h1.point h0.point h0.edge
  · exact case10001 h (order31240 he) h2.point h0.point h3.edge h2.edge.flip h4.edge.flip h1.edge
  · exact case10043 h (order01423 he) h1.point h0.point h0.edge h4.edge.flip h3.point h2.point h2.edge
  · exact case10043 h (order10423 he) h0.point h1.point h1.edge h4.edge.flip h3.point h2.point h2.edge
  · exact case10043 h (order23401 he) h3.point h2.point h2.edge h4.edge.flip h1.point h0.point h0.edge
  · exact case10043 h (order32401 he) h2.point h3.point h3.edge h4.edge.flip h1.point h0.point h0.edge
  · exact case10043 h (order34201 he) h2.point h3.point h3.edge h2.edge.flip h1.point h0.point h0.edge
  · exact case10043 h (order34201 he) h2.point h3.point h3.edge h2.edge.flip h1.point h0.point h0.edge
  · exact case10043 h (order23401 he) h4.point h2.point h2.edge h4.edge.flip h1.point h0.point h0.edge
  · exact case10043 h (order34201 he) h2.point h3.point h3.edge h2.edge.flip h1.point h0.point h0.edge
  · exact case10001 h (order04132 he) h1.point h2.point h4.edge.flip h0.edge h3.edge.flip h2.edge.flip
  · exact case10012 h (order14023 he) h0.point h2.point h4.edge.flip h1.point h1.edge h2.edge.flip h3.edge.flip
  · exact case10043 h (order01324 he) h1.point h0.point h0.edge h3.edge.flip h4.point h2.point h2.edge
  · exact case10043 h (order43201 he) h2.point h4.point h4.edge h2.edge.flip h1.point h0.point h0.edge
  · exact case10012 h (order04123 he) h1.point h2.point h4.edge.flip h0.point h0.edge h2.edge.flip h3.edge.flip
  · exact case10001 h (order14032 he) h0.point h2.point h4.edge.flip h1.edge h3.edge.flip h2.edge.flip
  · exact case10043 h (order10324 he) h0.point h1.point h1.edge h3.edge.flip h4.point h2.point h2.edge
  · exact case10043 h (order43201 he) h2.point h4.point h4.edge h2.edge.flip h1.point h0.point h0.edge
  · exact case10043 h (order24301 he) h3.point h2.point h2.edge h3.edge.flip h1.point h0.point h0.edge
  · exact case10043 h (order24301 he) h3.point h2.point h2.edge h3.edge.flip h1.point h0.point h0.edge
  · exact case10043 h (order24301 he) h3.point h2.point h2.edge h3.edge.flip h1.point h0.point h0.edge
  · exact case10043 h (order23401 he) h3.point h4.point h3.edge.flip h2.edge h1.point h0.point h0.edge
  · exact case10001 h (order40231 he) h2.point h1.point h4.edge h2.edge.flip h3.edge.flip h0.edge
  · exact case10001 h (order41230 he) h2.point h0.point h4.edge h2.edge.flip h3.edge.flip h1.edge
  · exact case10043 h (order42301 he) h2.point h4.point h4.edge h3.edge.flip h1.point h0.point h0.edge
  · exact case10043 h (order43201 he) h2.point h4.point h4.edge h2.edge.flip h1.point h0.point h0.edge

end FranklFive
#print axioms FranklFive.route0

/- Checking the remaining assignments after fixing the first two arrows. -/

namespace FranklFive
open Finset
variable {α : Type*} [DecidableEq α]
variable {F : Finset (Finset α)} {R : Finset α} {a b c d e : α}

set_option maxHeartbeats 2000000 in
lemma route2 (h : Setup F R) (he : R = {a,b,c,d,e}) (h0 : Ban F R a b)
    (h1 : Ban F R b c) : False := by
  have hC := h.four (order20134 he)
  have hD := h.four (order30124 he)
  have hE := h.four (order40123 he)
  rcases hC with h2 | h2 | h2 | h2 <;>
    rcases hD with h3 | h3 | h3 | h3 <;>
    rcases hE with h4 | h4 | h4 | h4
  · exact case10001 h (order01342 he) h2.point h0.point h0.edge h3.edge.flip h4.edge.flip h1.edge
  · exact case10001 h he h2.point h0.point h0.edge h2.edge.flip h3.edge.flip h4.edge.flip
  · exact case10001 h (order02134 he) h2.point h1.point h2.edge.flip h0.edge h3.edge.flip h4.edge.flip
  · exact case10012 h (order01324 he) h2.point h0.point h0.edge h4.point h3.edge.flip h1.edge h4.edge.flip
  · exact case10001 h (order01423 he) h2.point h0.point h0.edge h4.edge.flip h2.edge.flip h3.edge.flip
  · exact case10000 h (order10234 he) h0.point h2.point h0.edge.flip h1.edge h3.edge.flip h4.edge.flip
  · exact case10001 h (order12034 he) h0.point h1.point h1.edge h0.edge.flip h3.edge.flip h4.edge.flip
  · exact case10001 h (order13024 he) h0.point h4.point h3.edge.flip h0.edge.flip h1.edge h4.edge.flip
  · exact case10001 h (order02143 he) h2.point h1.point h2.edge.flip h0.edge h4.edge.flip h3.edge.flip
  · exact case10001 h (order12043 he) h0.point h1.point h1.edge h0.edge.flip h4.edge.flip h3.edge.flip
  · exact case10001 h (order20341 he) h1.point h2.point h2.edge h3.edge.flip h4.edge.flip h0.edge
  · exact case10043 h (order32401 he) h4.point h1.point h3.edge h4.edge.flip h2.point h0.point h0.edge
  · exact case10012 h (order01423 he) h2.point h0.point h0.edge h3.point h4.edge.flip h1.edge h3.edge.flip
  · exact case10001 h (order14023 he) h0.point h3.point h4.edge.flip h0.edge.flip h1.edge h3.edge.flip
  · exact case10043 h (order42301 he) h3.point h1.point h4.edge h3.edge.flip h2.point h0.point h0.edge
  · exact case10043 h he h2.point h0.point h0.edge h2.edge.flip h4.point h3.point h3.edge
  · exact case10001 h (order01342 he) h3.point h0.point h0.edge h3.edge.flip h4.edge.flip h1.edge
  · exact case10001 h (order10423 he) h0.point h3.point h0.edge.flip h4.edge.flip h1.edge h3.edge.flip
  · exact case10012 h (order10234 he) h0.point h3.point h0.edge.flip h1.point h1.edge h3.edge.flip h4.edge.flip
  · exact case10012 h (order01324 he) h3.point h0.point h0.edge h4.point h3.edge.flip h1.edge h4.edge.flip
  · exact case10001 h (order10234 he) h0.point h4.point h0.edge.flip h1.edge h3.edge.flip h4.edge.flip
  · exact case10000 h (order12034 he) h0.point h1.point h1.edge h0.edge.flip h3.edge.flip h4.edge.flip
  · exact case10001 h (order12034 he) h0.point h1.point h1.edge h0.edge.flip h3.edge.flip h4.edge.flip
  · exact case10001 h (order13024 he) h0.point h4.point h3.edge.flip h0.edge.flip h1.edge h4.edge.flip
  · exact case10012 h (order12034 he) h0.point h1.point h1.edge h4.point h0.edge.flip h3.edge.flip h4.edge.flip
  · exact case10001 h (order12043 he) h0.point h1.point h1.edge h0.edge.flip h4.edge.flip h3.edge.flip
  · exact case10001 h (order21340 he) h1.point h0.point h2.edge h3.edge.flip h4.edge.flip h0.edge.flip
  · exact case10012 h (order21304 he) h1.point h0.point h2.edge h4.point h3.edge.flip h0.edge.flip h4.edge.flip
  · exact case10012 h (order01423 he) h4.point h0.point h0.edge h3.point h4.edge.flip h1.edge h3.edge.flip
  · exact case10001 h (order14023 he) h0.point h3.point h4.edge.flip h0.edge.flip h1.edge h3.edge.flip
  · exact case10012 h (order21403 he) h1.point h0.point h2.edge h3.point h4.edge.flip h0.edge.flip h3.edge.flip
  · exact case10043 h (order12034 he) h0.point h1.point h1.edge h0.edge.flip h4.point h3.point h3.edge
  · exact case10043 h (order01423 he) h3.point h0.point h0.edge h4.edge.flip h1.point h2.point h2.edge
  · exact case10001 h (order12043 he) h0.point h1.point h1.edge h0.edge.flip h4.edge.flip h2.edge
  · exact case10043 h (order23401 he) h1.point h2.point h2.edge h4.edge.flip h3.point h0.point h0.edge
  · exact case10001 h (order30241 he) h2.point h3.point h3.edge h2.edge.flip h4.edge.flip h0.edge
  · exact case10043 h (order01423 he) h4.point h0.point h0.edge h4.edge.flip h1.point h2.point h2.edge
  · exact case10001 h (order12043 he) h0.point h1.point h1.edge h0.edge.flip h4.edge.flip h2.edge
  · exact case10001 h (order12034 he) h0.point h1.point h1.edge h0.edge.flip h3.edge.flip h4.edge.flip
  · exact case10001 h (order13024 he) h0.point h2.point h3.edge.flip h0.edge.flip h1.edge h4.edge.flip
  · exact case10043 h (order01423 he) h4.point h0.point h0.edge h4.edge.flip h1.point h2.point h2.edge
  · exact case10001 h (order12043 he) h0.point h1.point h1.edge h0.edge.flip h4.edge.flip h2.edge
  · exact case10001 h (order21340 he) h1.point h0.point h1.edge.flip h2.edge h4.edge.flip h0.edge.flip
  · exact case10012 h (order21304 he) h1.point h0.point h1.edge.flip h2.point h2.edge h0.edge.flip h4.edge.flip
  · exact case10043 h (order01423 he) h4.point h0.point h0.edge h4.edge.flip h1.point h2.point h2.edge
  · exact case10043 h (order12034 he) h0.point h1.point h1.edge h0.edge.flip h2.point h3.point h3.edge
  · exact case10043 h (order12034 he) h0.point h1.point h1.edge h0.edge.flip h2.point h3.point h3.edge
  · exact case10043 h (order12034 he) h0.point h1.point h1.edge h0.edge.flip h2.point h3.point h3.edge
  · exact case10043 h (order01324 he) h3.point h0.point h0.edge h3.edge.flip h1.point h2.point h2.edge
  · exact case10043 h (order01324 he) h3.point h0.point h0.edge h3.edge.flip h1.point h2.point h2.edge
  · exact case10043 h (order01324 he) h3.point h0.point h0.edge h3.edge.flip h1.point h2.point h2.edge
  · exact case10043 h (order01324 he) h3.point h0.point h0.edge h3.edge.flip h1.point h2.point h2.edge
  · exact case10001 h (order12034 he) h0.point h1.point h1.edge h0.edge.flip h3.edge.flip h2.edge
  · exact case10001 h (order12034 he) h0.point h1.point h1.edge h0.edge.flip h3.edge.flip h2.edge
  · exact case10001 h (order12034 he) h0.point h1.point h1.edge h0.edge.flip h3.edge.flip h2.edge
  · exact case10043 h (order12043 he) h0.point h1.point h1.edge h0.edge.flip h2.point h4.point h4.edge
  · exact case10043 h (order24301 he) h1.point h2.point h2.edge h3.edge.flip h4.point h0.point h0.edge
  · exact case10001 h (order12043 he) h0.point h1.point h1.edge h0.edge.flip h4.edge.flip h3.edge.flip
  · exact case10001 h (order21340 he) h1.point h0.point h1.edge.flip h3.edge.flip h2.edge h0.edge.flip
  · exact case10043 h (order12043 he) h0.point h1.point h1.edge h0.edge.flip h2.point h4.point h4.edge
  · exact case10001 h (order40231 he) h2.point h4.point h4.edge h2.edge.flip h3.edge.flip h0.edge
  · exact case10001 h (order14023 he) h0.point h2.point h4.edge.flip h0.edge.flip h1.edge h3.edge.flip
  · exact case10012 h (order21403 he) h1.point h0.point h1.edge.flip h2.point h2.edge h0.edge.flip h3.edge.flip
  · exact case10043 h (order12034 he) h0.point h1.point h1.edge h0.edge.flip h4.point h2.point h3.edge

end FranklFive
#print axioms FranklFive.route2

/- A five-point row suffices at join breadth three. -/

namespace FranklFive
open Finset UnionClosed FranklBalanceFiber FranklBalance
variable {α : Type*} [DecidableEq α] {F : Finset (Finset α)} {R S : Finset α}

lemma Setup.impossible (h : Setup F R) : False := by
  obtain ⟨a,ha⟩ := h.atom.ne
  obtain ⟨b,hb,hne,h0⟩ := h.choose ha
  have hb' : b ∈ R.erase a := mem_erase.mpr ⟨hne,hb⟩
  obtain ⟨c,d,e,_,_,_,he'⟩ := card_eq_three.mp (show #((R.erase a).erase b) = 3 by
    rw [card_erase_of_mem hb',card_erase_of_mem ha,h.size])
  have he : R = {a,b,c,d,e} := by rw [← he',insert_erase hb',insert_erase ha]
  rcases h.four (order10234 he) with h1|h1|h1|h1
  · exact route0 h he h0 h1
  · exact route2 h he h0 h1
  · exact route2 h (order01324 he) h0 h1
  · exact route2 h (order01423 he) h0 h1

/-- At join breadth at most three it suffices that one nonempty
row has size at most five. -/
theorem five_or_less (uc : IsUnionClosed F) (hb : BreadthThree F) (hS : S ∈ F)
    (hn : S.Nonempty) (hs : #S ≤ 5) :
    ∃ i : α, (1 / 2 : ℚ) * #F ≤ #{X ∈ F | i ∈ X} := by
  obtain ⟨R,hR,ha⟩ := atom_exists hS hn
  have hle := (card_le_card hR).trans hs
  by_cases he : #R ≤ 4
  · exact four_or_less uc hb ha.mem ha.ne he
  by_contra! hr
  refine Setup.impossible (F := F) (R := R) ⟨uc,hb,?_,ha,by omega⟩
  intro i
  have hi : (2 : ℚ) * #{X ∈ F | i ∈ X} < #F := by linarith only [hr i]
  exact_mod_cast hi

end FranklFive
#print axioms FranklFive.five_or_less
