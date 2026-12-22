import FormalConjectures.Wikipedia.UnionClosed

/-!
# Frankl's conjecture for a link covered by two points

Author: OpenAI GPT-6, December 2026.

FranklLink.Arc.cover_two_half proves the half bound at join breadth
three if the family of pair transversals of nonempty x-free rows is
covered by two points. The first part reuses our earlier matching and
star development. The general case allows common neighbors as well as
an edge between the centers.
-/

/-
# The graph of pairs completing a transversal

Work with the nonempty rows omitting x. Every transversal for these rows
that is disjoint from a row U containing x has a subtransversal of size
at most two. Consequently, a vertex cover of the two-point transversals
missed by U suffices to extend U inside the original family.
-/

namespace FranklLink
open Finset UnionClosed
variable {α : Type*} [DecidableEq α]
variable {F : Finset (Finset α)} {x : α} {P Q U V : Finset α}

def BreadthThree (F : Finset (Finset α)) : Prop :=
  ∀ T : Finset α, #T = 4 → ¬ ∀ i ∈ T, ∃ X ∈ F, X ∩ T = {i}

def Covers (F : Finset (Finset α)) (x : α) (P : Finset α) : Prop :=
  ∀ X ∈ F, X.Nonempty → x ∉ X → (X ∩ P).Nonempty

lemma BreadthThree.bound (h : BreadthThree F) (hu : U ∈ F) (hx : x ∈ U)
    (hd : Disjoint P U)
    (hp : ∀ i ∈ P, ∃ X ∈ F, x ∉ X ∧ X ∩ P = {i}) : #P ≤ 2 := by
  by_contra! he
  obtain ⟨S,hs,hc⟩ := exists_subset_card_eq (show 3 ≤ #P by omega)
  have xn : x ∉ S := fun ht => disjoint_left.mp hd (hs ht) hx
  apply h (insert x S) (by rw [card_insert_of_notMem xn,hc])
  intro i hi
  rcases mem_insert.mp hi with rfl | hi
  · refine ⟨U,hu,?_⟩
    rw [inter_insert_of_mem hx,disjoint_iff_inter_eq_empty.mp (hd.mono_left hs).symm]
    rfl
  obtain ⟨X,hX,hxn,hp'⟩ := hp i (hs hi)
  refine ⟨X,hX,?_⟩
  rw [inter_insert_of_notMem hxn]
  apply Subset.antisymm ((inter_subset_inter Subset.rfl hs).trans hp'.subset)
  apply singleton_subset_iff.mpr
  exact mem_inter.mpr ⟨(mem_inter.mp (hp'.symm ▸ mem_singleton_self i)).1,hi⟩

lemma Covers.reduce (h : BreadthThree F) (hu : U ∈ F) (hx : x ∈ U)
    (hd : Disjoint P U) (hp : Covers F x P) :
    ∃ Q ⊆ P, #Q ≤ 2 ∧ Covers F x Q := by
  classical
  let C := P.powerset.filter (Covers F x)
  have hn : C.Nonempty := ⟨P,mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,hp⟩⟩
  obtain ⟨Q,hQ,hm⟩ := exists_min_image C card hn
  obtain ⟨hs,hc⟩ := mem_filter.mp hQ
  have hs' := mem_powerset.mp hs
  refine ⟨Q,hs',h.bound hu hx (hd.mono_left hs') ?_,hc⟩
  intro i hi
  have he : ¬ Covers F x (Q.erase i) := by
    intro ht
    have hh := hm (Q.erase i) (mem_filter.mpr
      ⟨mem_powerset.mpr ((erase_subset i Q).trans hs'),ht⟩)
    exact (card_erase_lt_of_mem hi).not_ge hh
  unfold Covers at he
  push Not at he
  obtain ⟨X,hX,hne,hxn,hmiss⟩ := he
  obtain ⟨j,hj⟩ := hc _ hX hne hxn
  have ht (t : α) (h : t ∈ X ∩ Q) : t = i := by
    by_contra hh
    obtain ⟨ha,hb⟩ := mem_inter.mp h
    have hw : t ∈ X ∩ Q.erase i := mem_inter.mpr ⟨ha,mem_erase.mpr ⟨hh,hb⟩⟩
    simp [hmiss] at hw
  refine ⟨X,hX,hxn,Subset.antisymm ?_ (singleton_subset_iff.mpr ?_)⟩
  · exact fun t hm' => mem_singleton.mpr (ht t hm')
  · exact ht _ hj ▸ hj

/-- Every transversal of size at most two belongs to E.
This hypothesis allows the pairs to overlap. -/
def Complete (F : Finset (Finset α)) (x : α) (E : Finset (Finset α)) : Prop :=
  ∀ P, #P ≤ 2 → Covers F x P → P ∈ E

lemma Complete.realize {E : Finset (Finset α)} (c : Complete F x E)
    (h : BreadthThree F) (hu : U ∈ F) (hx : x ∈ U)
    (hit : ∀ e ∈ E, Disjoint e U → (e ∩ V).Nonempty) :
    ∃ X ∈ F, X.Nonempty ∧ x ∉ X ∧ X ⊆ U ∪ V := by
  by_contra! he
  let P := F.biUnion id \ (U ∪ V)
  have hd : Disjoint P U := disjoint_left.mpr fun _ hi hu' =>
    (mem_sdiff.mp hi).2 (mem_union_left V hu')
  have ht : Covers F x P := by
    intro X hX hne hxn
    obtain ⟨j,hj,hjn⟩ := not_subset.mp (he X hX hne hxn)
    exact ⟨j,mem_inter.mpr ⟨hj,
      mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨X,hX,hj⟩,hjn⟩⟩⟩
  obtain ⟨Q,hQ,hk,hc⟩ := ht.reduce h hu hx hd
  obtain ⟨j,hj⟩ := hit Q (c Q hk hc) (hd.mono_left hQ)
  obtain ⟨hjq,hjv⟩ := mem_inter.mp hj
  exact (mem_sdiff.mp (hQ hjq)).2 (mem_union_right U hjv)

end FranklLink
#print axioms FranklLink.Complete.realize

/-
# Data of a matching and the choices on its missed edges

For a row containing x, we can adjoin an arbitrary choice of one point
from each missed edge without adding any other points. The argument
uses the rank bound only in the preceding realization lemma.
-/

namespace FranklLink
open Finset UnionClosed
variable {α : Type*} [DecidableEq α]
variable {F E M : Finset (Finset α)} {x : α} {e f U : Finset α}

structure Matching (E : Finset (Finset α)) : Prop where
  pair : ∀ e ∈ E, #e = 2
  sep : ∀ e ∈ E, ∀ f ∈ E, e ≠ f → Disjoint e f

structure Link (F : Finset (Finset α)) (x : α) (E : Finset (Finset α)) : Prop where
  ne : E.Nonempty
  matching : Matching E
  hit : ∀ e ∈ E, Covers F x e
  complete : Complete F x E

def miss (E : Finset (Finset α)) (U : Finset α) := E.filter (Disjoint · U)

def full (E : Finset (Finset α)) (U : Finset α) := E.filter (· ⊆ U)

def finish (E : Finset (Finset α)) (U : Finset α) := U ∪ (miss E U).biUnion id

omit [DecidableEq α] in
lemma Matching.restrict (h : Matching E) (sub : M ⊆ E) : Matching M :=
  ⟨fun _ he => h.pair _ (sub he),fun _ he _ hf => h.sep _ (sub he) _ (sub hf)⟩

lemma Matching.missed (h : Matching E) (U : Finset α) : Matching (miss E U) :=
  h.restrict (filter_subset _ _)

lemma Matching.eq (h : Matching E) (he : e ∈ E) (hf : f ∈ E)
    (hx : x ∈ e) (hy : x ∈ f) : e = f := by
  by_contra hn
  exact disjoint_left.mp (h.sep _ he _ hf hn) hx hy

def Chooses (M : Finset (Finset α)) (a : Finset α → α) := ∀ e ∈ M, a e ∈ e

variable {a b : Finset α → α}

lemma Chooses.inj (ha : Chooses M a) (hm : Matching M) : Set.InjOn a ↑M := by
  intro e he f hf heq
  exact hm.eq he hf (ha e he) (heq.symm ▸ ha f hf)

lemma Chooses.disjoint (ha : Chooses M a) (hm : Matching M) (hb : Chooses M b)
    (hne : ∀ e ∈ M, a e ≠ b e) : Disjoint (M.image a) (M.image b) := by
  apply disjoint_left.mpr
  intro i hi hj
  obtain ⟨e,he,rfl⟩ := mem_image.mp hi
  obtain ⟨f,hf,hf'⟩ := mem_image.mp hj
  have heq := hm.eq he hf (ha e he) (hf' ▸ hb f hf)
  subst f
  exact hne e he hf'.symm

lemma Chooses.avoid (ha : Chooses (miss E U) a) :
    Disjoint ((miss E U).image a) U := by
  apply disjoint_left.mpr
  intro i hi hu
  obtain ⟨e,he,rfl⟩ := mem_image.mp hi
  exact disjoint_left.mp (mem_filter.mp he).2 (ha e he) hu

lemma Link.choice (l : Link F x E) (h : BreadthThree F) (hu : U ∈ F) (hx : x ∈ U)
    (ha : Chooses (miss E U) a) :
    ∃ X ∈ F, x ∉ X ∧ X ⊆ U ∪ (miss E U).image a ∧ (miss E U).image a ⊆ X := by
  have hit (e : Finset α) (he : e ∈ E) (hd : Disjoint e U) :
      (e ∩ (miss E U).image a).Nonempty := by
    have he' : e ∈ miss E U := mem_filter.mpr ⟨he,hd⟩
    exact ⟨a e,mem_inter.mpr ⟨ha e he',mem_image_of_mem _ he'⟩⟩
  obtain ⟨X,hX,hne,hxn,hs⟩ := l.complete.realize h hu hx hit
  refine ⟨X,hX,hxn,hs,?_⟩
  intro i hi
  obtain ⟨e,he,rfl⟩ := mem_image.mp hi
  obtain ⟨he',hd⟩ := mem_filter.mp he
  obtain ⟨j,hj⟩ := l.hit e he' X hX hne hxn
  obtain ⟨hjx,hje⟩ := mem_inter.mp hj
  have hjm := (mem_union.mp (hs hjx)).resolve_left (disjoint_left.mp hd hje)
  obtain ⟨f,hf,rfl⟩ := mem_image.mp hjm
  have heq := (l.matching.missed U).eq he hf hje (ha _ hf)
  subst f
  exact hjx

lemma Link.isolate (l : Link F x E) (h : BreadthThree F) (hu : U ∈ F) (hx : x ∈ U)
    (ha : Chooses (miss E U) a) (hb : Chooses (miss E U) b)
    (hd : Disjoint ((miss E U).image a) ((miss E U).image b))
    (he : e ∈ miss E U) :
    ∃ X ∈ F, x ∉ X ∧ X ∩ (miss E U).image a = {a e} := by
  let v := fun f => if f = e then a f else b f
  have hv : Chooses (miss E U) v := by
    intro f hf
    dsimp [v]
    split
    · exact ha f hf
    · exact hb f hf
  obtain ⟨X,hX,hxn,hs,ht⟩ := l.choice h hu hx hv
  refine ⟨X,hX,hxn,Subset.antisymm ?_ (singleton_subset_iff.mpr ?_)⟩
  · intro i hi
    obtain ⟨hix,hia⟩ := mem_inter.mp hi
    have him := (mem_union.mp (hs hix)).resolve_left (disjoint_left.mp ha.avoid hia)
    obtain ⟨f,hf,rfl⟩ := mem_image.mp him
    by_cases heq : f = e
    · simp [v,heq]
    have hne : v f = b f := if_neg heq
    exact (disjoint_left.mp hd hia (hne.symm ▸ mem_image_of_mem b hf)).elim
  · refine mem_inter.mpr ⟨ht ?_,mem_image_of_mem _ he⟩
    exact mem_image.mpr ⟨e,he,by simp [v]⟩

end FranklLink
#print axioms FranklLink.Link.choice
#print axioms FranklLink.Link.isolate

/-
# The completion operation

Every row containing x misses at most two edges, and can be completed by
adjoining both endpoints of each missed edge. A completion determines
its original row once the set of missed edges is specified.
-/

namespace FranklLink
open Finset UnionClosed
variable {α : Type*} [DecidableEq α]
variable {F E M : Finset (Finset α)} {x : α} {e f U V : Finset α}

lemma Link.finish_row (l : Link F x E) (h : BreadthThree F) (uc : IsUnionClosed F)
    (hu : U ∈ F) (hx : x ∈ U) : #(miss E U) ≤ 2 ∧ finish E U ∈ F := by
  classical
  let : Nonempty α := ⟨x⟩
  let M := miss E U
  have hm := l.matching.missed U
  choose! a b hn he using fun e (he : e ∈ M) => card_eq_two.mp (hm.pair e he)
  have ha : Chooses M a := by
    intro e h'
    have hv : a e ∈ ({a e,b e} : Finset α) := by simp
    rw [← he e h'] at hv
    exact hv
  have hb : Chooses M b := by
    intro e h'
    have hv : b e ∈ ({a e,b e} : Finset α) := by simp
    rw [← he e h'] at hv
    exact hv
  have hd := ha.disjoint hm hb hn
  constructor
  · change #M ≤ 2
    rw [← card_image_of_injOn (ha.inj hm)]
    apply h.bound hu hx ha.avoid
    intro i hi
    obtain ⟨e,hE,rfl⟩ := mem_image.mp hi
    exact l.isolate h hu hx ha hb hd hE
  have him : M.biUnion id = M.image a ∪ M.image b := by
    ext i
    simp only [mem_biUnion,id_eq,mem_union,mem_image]
    constructor
    · rintro ⟨e,hE,hi⟩
      rw [he e hE] at hi
      rcases mem_insert.mp hi with rfl | h'
      · exact Or.inl ⟨e,hE,rfl⟩
      exact Or.inr ⟨e,hE,(mem_singleton.mp h').symm⟩
    · rintro (⟨e,hE,rfl⟩ | ⟨e,hE,rfl⟩)
      · exact ⟨e,hE,ha _ hE⟩
      · exact ⟨e,hE,hb _ hE⟩
  obtain ⟨A,hA,_,ha',ha''⟩ := l.choice h hu hx ha
  obtain ⟨B,hB,_,hb',hb''⟩ := l.choice h hu hx hb
  have heq : finish E U = U ∪ (A ∪ B) := by
    change U ∪ M.biUnion id = _
    rw [him]
    exact Subset.antisymm
      (union_subset_union_right (union_subset_union ha'' hb''))
      (union_subset subset_union_left (union_subset
        (ha'.trans (union_subset_union_right subset_union_left))
        (hb'.trans (union_subset_union_right subset_union_right))))
  rw [heq]
  exact uc U hu _ (uc _ hA _ hB)

lemma opens (he : e ∈ E) (hu : e ∈ miss E U) :
    e ∈ full E (finish E U) := by
  refine mem_filter.mpr ⟨he,fun i hi => mem_union_right _ ?_⟩
  exact mem_biUnion.mpr ⟨e,hu,hi⟩

lemma full_eq (h : Matching E) (U : Finset α) :
    full E (finish E U) = full E U ∪ miss E U := by
  ext e
  constructor
  · intro he
    obtain ⟨he',hs⟩ := mem_filter.mp he
    by_cases ht : e ⊆ U
    · exact mem_union_left _ (mem_filter.mpr ⟨he',ht⟩)
    obtain ⟨i,hi,hni⟩ := not_subset.mp ht
    obtain ⟨f,hf,hif⟩ := mem_biUnion.mp ((mem_union.mp (hs hi)).resolve_left hni)
    have heq := h.eq he' (mem_filter.mp hf).1 hi hif
    exact mem_union_right _ (heq.symm ▸ hf)
  · intro he
    rcases mem_union.mp he with hf | hm
    · obtain ⟨he',hs⟩ := mem_filter.mp hf
      exact mem_filter.mpr ⟨he',hs.trans subset_union_left⟩
    exact opens (mem_filter.mp hm).1 hm

lemma not_both (h : Matching E) (U : Finset α) : Disjoint (full E U) (miss E U) := by
  apply disjoint_left.mpr
  intro e he hm
  obtain ⟨he',hs⟩ := mem_filter.mp he
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < #e by rw [h.pair e he']; decide)
  exact disjoint_left.mp (mem_filter.mp hm).2 hi (hs hi)

lemma no_miss (h : Matching E) (U : Finset α) : miss E (finish E U) = ∅ := by
  apply eq_empty_of_forall_notMem
  intro e he
  have he' : e ∈ miss E U := mem_filter.mpr
    ⟨(mem_filter.mp he).1,(mem_filter.mp he).2.mono_right subset_union_left⟩
  exact disjoint_left.mp (not_both h _) (opens (mem_filter.mp he).1 he') he

lemma finish_idem (h : Matching E) (U : Finset α) :
    finish E (finish E U) = finish E U := by
  rw [finish,no_miss h]
  simp

lemma recover (E : Finset (Finset α)) (U : Finset α) :
    finish E U \ (miss E U).biUnion id = U := by
  have hd : Disjoint U ((miss E U).biUnion id) := by
    apply disjoint_left.mpr
    intro i hi hj
    obtain ⟨f,hf,hif⟩ := mem_biUnion.mp hj
    exact disjoint_left.mp (mem_filter.mp hf).2 hif hi
  rw [finish,union_sdiff_right,sdiff_eq_self_of_disjoint hd]

end FranklLink
#print axioms FranklLink.Link.finish_row
#print axioms FranklLink.recover

/-
# Counting by completion

If the completion contains k full edges and the original row missed t
edges, the original row has score k - 2t. Within a completion class the
missed set distinguishes the rows. Only k = 1, 2, 3 can give a negative
score, and in each case the completion itself pays the whole deficit.
-/

namespace FranklLink
open Finset UnionClosed
variable {α : Type*} [DecidableEq α]
variable {F E A : Finset (Finset α)} {x : α} {U V : Finset α}

def score (E : Finset (Finset α)) (U : Finset α) : ℤ :=
  #(full E U) - (#(miss E U) : ℤ)

lemma sum_paid (A : Finset (Finset α)) (V : Finset α) (s : Finset α → ℤ)
    (hv : V ∈ A) (cost : ℤ)
    (hpay : (#{U ∈ A | s U < 0} : ℤ) * cost ≤ s V)
    (hlo : ∀ U ∈ A, -cost ≤ s U) :
    0 ≤ ∑ U ∈ A, s U := by
  calc
    _ ≤ (∑ U ∈ A, if U = V then s V else 0) -
        (∑ U ∈ A, if s U < 0 then cost else 0) := by
      have he : (∑ U ∈ A, if U = V then s V else 0) = s V := by simp [hv]
      rw [he,← sum_filter,sum_const,nsmul_eq_mul]
      exact sub_nonneg.mpr hpay
    _ ≤ ∑ U ∈ A, s U := by
      rw [← sum_sub_distrib]
      apply sum_le_sum
      intro U hu
      have ht := hlo U hu
      by_cases he : U = V
      · subst U
        simp only [if_true]
        split <;> omega
      simp only [if_neg he]
      split <;> omega

lemma fiber_bound (h : Matching E) (hv : V ∈ A)
    (hc : ∀ U ∈ A, finish E U = V) (ht : ∀ U ∈ A, #(miss E U) ≤ 2) :
    0 ≤ ∑ U ∈ A, score E U := by
  let k := #(full E V)
  have hk (U) (hu : U ∈ A) : #(full E U) + #(miss E U) = k := by
    change _ = #(full E V)
    rw [← hc U hu,full_eq h,card_union_of_disjoint (not_both h U)]
  have hv' : score E V = k := by
    have hmiss : miss E V = ∅ := by rw [← hc V hv,no_miss h]
    simp [score,hmiss,k]
  have hneg (n : ℕ) (hh : ∀ U ∈ A, score E U < 0 → #(miss E U) = n) :
      #{U ∈ A | score E U < 0} ≤ k.choose n := by
    change _ ≤ (#(full E V)).choose n
    rw [← card_powersetCard]
    apply card_le_card_of_injOn (miss E)
    · intro U hu
      obtain ⟨hu',hs⟩ := mem_filter.mp hu
      refine mem_powersetCard.mpr ⟨?_,hh U hu' hs⟩
      rw [← hc _ hu',full_eq h]
      exact subset_union_right
    · intro U hu W hw he
      have hU := recover E U
      have hW := recover E W
      rw [hc U (mem_filter.mp hu).1,he] at hU
      rw [hc W (mem_filter.mp hw).1] at hW
      exact hU.symm.trans hW
  by_cases hz : k = 1
  · apply sum_paid A V _ hv 1
    · have hn := hneg 1 (by
        intro U hu hs
        have hm := hk _ hu
        unfold score at hs
        omega)
      rw [hz] at hn
      norm_num at hn
      omega
    · intro U hu
      have hm := hk _ hu
      unfold score
      omega
  by_cases he : k = 2
  · apply sum_paid A V _ hv 2
    · have hn := hneg 2 (by
        intro U hu hs
        have hm := hk _ hu
        unfold score at hs
        omega)
      rw [he] at hn
      norm_num at hn
      omega
    · intro U hu
      have hm := ht _ hu
      unfold score
      omega
  by_cases hi : k = 3
  · apply sum_paid A V _ hv 1
    · have hn := hneg 2 (by
        intro U hu hs
        have hm := hk _ hu
        have ht' := ht _ hu
        unfold score at hs
        omega)
      rw [hi] at hn
      have ht' : Nat.choose 3 2 = 3 := by decide
      omega
    · intro U hu
      have hm := hk _ hu
      have ht' := ht _ hu
      unfold score
      omega
  apply sum_nonneg
  intro U hu
  have hm := hk _ hu
  have ht' := ht _ hu
  unfold score
  omega

lemma Link.conditional (l : Link F x E) (h : BreadthThree F) (uc : IsUnionClosed F) :
    0 ≤ ∑ U ∈ F.filter (x ∈ ·), score E U := by
  let C := F.filter (x ∈ ·)
  have hm : ∀ U ∈ C, finish E U ∈ C.image (finish E) := fun _ hu => mem_image_of_mem _ hu
  rw [← sum_fiberwise_of_maps_to hm]
  apply sum_nonneg
  intro V hv
  obtain ⟨U,hu,rfl⟩ := mem_image.mp hv
  obtain ⟨hu',hx⟩ := mem_filter.mp hu
  refine fiber_bound l.matching ?_ (fun _ ht => (mem_filter.mp ht).2) ?_
  · exact mem_filter.mpr ⟨mem_filter.mpr
      ⟨(l.finish_row h uc hu' hx).2,mem_union_left _ hx⟩,finish_idem l.matching U⟩
  intro W hw
  obtain ⟨hw',hx'⟩ := mem_filter.mp (mem_filter.mp hw).1
  exact (l.finish_row h uc hw' hx').1

end FranklLink
#print axioms FranklLink.Link.conditional

/-
# From the conditional estimate to the half bound

The x-free nonempty rows all meet each pair, and some meet it twice.
This also pays for the possible empty row.
-/

namespace FranklLink
open Finset UnionClosed
variable {α : Type*} [DecidableEq α]
variable {F E A : Finset (Finset α)} {x a b : α} {U V e : Finset α}

def prize (e U : Finset α) : ℤ :=
  (if e ⊆ U then 1 else 0) - (if Disjoint e U then 1 else 0)

lemma prize_sum (E : Finset (Finset α)) (U : Finset α) :
    score E U = ∑ e ∈ E, prize e U := by
  simp only [score,full,miss,prize,sum_sub_distrib,← sum_filter,sum_const,nsmul_eq_mul,mul_one]

lemma Complete.witness (c : Complete F x E) (pair : ∀ e ∈ E, #e = 2) (a : α) :
    ∃ U ∈ F, U.Nonempty ∧ x ∉ U ∧ a ∉ U := by
  have hn : ¬ Covers F x {a} := by
    intro hc
    have he := pair _ (c _ (by simp) hc)
    simp at he
  unfold Covers at hn
  push Not at hn
  obtain ⟨U,hu,hne,hx,he⟩ := hn
  refine ⟨U,hu,hne,hx,?_⟩
  intro ha
  have : a ∈ U ∩ {a} := mem_inter.mpr ⟨ha,mem_singleton_self _⟩
  simp [he] at this

lemma Complete.double (c : Complete F x E) (pair : ∀ e ∈ E, #e = 2)
    (uc : IsUnionClosed F) (he : e ∈ E) (hit : Covers F x e) :
    ∃ U ∈ F, x ∉ U ∧ e ⊆ U := by
  obtain ⟨a,b,_,rfl⟩ := card_eq_two.mp (pair e he)
  obtain ⟨U,hu,hne,hx,ha⟩ := c.witness pair a
  obtain ⟨V,hv,hne',hx',hb⟩ := c.witness pair b
  obtain ⟨i,hi⟩ := hit U hu hne hx
  obtain ⟨j,hj⟩ := hit V hv hne' hx'
  refine ⟨U ∪ V,uc _ hu _ hv,by simp [hx,hx'],?_⟩
  intro t ht
  grind

lemma Complete.other (c : Complete F x E) (pair : ∀ e ∈ E, #e = 2)
    (uc : IsUnionClosed F) (he : e ∈ E) (hit : Covers F x e) :
    0 ≤ ∑ U ∈ F.filter (x ∉ ·), prize e U := by
  let B := F.filter (x ∉ ·)
  obtain ⟨V,hv,hx,hs⟩ := c.double pair uc he hit
  have hV : V ∈ B := mem_filter.mpr ⟨hv,hx⟩
  have hp : prize e V = 1 := by
    have hn : ¬ Disjoint e V := by
      obtain ⟨i,hi⟩ := card_pos.mp (show 0 < #e by rw [pair e he]; decide)
      exact fun hd => disjoint_left.mp hd hi (hs hi)
    simp [prize,hs,hn]
  change 0 ≤ ∑ U ∈ B, _
  calc
    _ ≤ (∑ U ∈ B, if U = V then (1 : ℤ) else 0) -
        (∑ U ∈ B, if U = ∅ then (1 : ℤ) else 0) := by
      simp [hV]
      split <;> omega
    _ ≤ ∑ U ∈ B, prize e U := by
      rw [← sum_sub_distrib]
      apply sum_le_sum
      intro U hu
      by_cases hv' : U = V
      · subst U
        rw [hp,if_pos rfl]
        split <;> omega
      rw [if_neg hv']
      by_cases hn : U = ∅
      · rw [if_pos hn,prize]
        split_ifs <;> omega
      obtain ⟨hu',hx'⟩ := mem_filter.mp hu
      obtain ⟨i,hi⟩ := hit U hu' (nonempty_iff_ne_empty.mpr hn) hx'
      have hd : ¬ Disjoint e U := fun hd =>
        disjoint_left.mp hd (mem_inter.mp hi).2 (mem_inter.mp hi).1
      rw [if_neg hn,prize,if_neg hd]
      split <;> omega

lemma Link.total (l : Link F x E) (h : BreadthThree F) (uc : IsUnionClosed F) :
    0 ≤ ∑ e ∈ E, ∑ U ∈ F, prize e U := by
  have hp := l.conditional h uc
  simp only [prize_sum] at hp
  rw [sum_comm] at hp
  have ho := sum_nonneg (s := E) (fun e he => l.complete.other l.matching.pair uc he (l.hit e he))
  have ht := add_nonneg hp ho
  rw [← sum_add_distrib] at ht
  simpa only [sum_filter_add_sum_filter_not] using ht

lemma prize_pair (a b : α) (U : Finset α) :
    prize {a,b} U = (if a ∈ U then 1 else 0) + (if b ∈ U then 1 else 0) - 1 := by
  by_cases ha : a ∈ U <;> by_cases hb : b ∈ U <;>
    simp [prize,ha,hb,insert_subset_iff]

/-- A union-closed family of breadth at most three satisfies Frankl's
half bound if, at some point x, the family of transversals of size at
most two for the nonempty x-free rows is a nonempty matching. -/
theorem half (uc : IsUnionClosed F) (h : BreadthThree F) (l : Link F x E) :
    ∃ i : α, (1 / 2 : ℚ) * #F ≤ #{X ∈ F | i ∈ X} := by
  by_contra! hr
  have rare (i : α) : 2 * #{U ∈ F | i ∈ U} < #F := by
    have hi : (2 : ℚ) * #{U ∈ F | i ∈ U} < #F := by linarith only [hr i]
    exact_mod_cast hi
  apply (l.total h uc).not_gt
  apply sum_neg _ l.ne
  intro e he
  obtain ⟨a,b,_,rfl⟩ := card_eq_two.mp (l.matching.pair e he)
  simp only [prize_pair,sum_sub_distrib,sum_add_distrib,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  have ha := rare a
  have hb := rare b
  omega

end FranklLink
#print axioms FranklLink.Link.total
#print axioms FranklLink.half

/-
# A star of pairs completing a transversal

If the link of x is a star with center y and leaves L, a row through x
missing both y and a leaf can be extended by adjoining y alone, by
adjoining all leaves, or by adjoining both.
-/

namespace FranklLink
open Finset UnionClosed
variable {α : Type*} [DecidableEq α]
variable {F E A : Finset (Finset α)} {x y a b : α} {U V L : Finset α}

structure Star (F : Finset (Finset α)) (x y : α) (L : Finset α) : Prop where
  ne : L.Nonempty
  apart : y ∉ L
  hit : ∀ i ∈ L, Covers F x {y,i}
  complete : Complete F x (L.image fun i => {y,i})

lemma Star.toggle (s : Star F x y L) (h : BreadthThree F) (uc : IsUnionClosed F)
    (hu : U ∈ F) (hx : x ∈ U) (ha : a ∈ L) (hna : a ∉ U) : insert y U ∈ F := by
  obtain ⟨X,hX,hne,hxn,hs⟩ := s.complete.realize (V := {y}) h hu hx (by
    intro e he _
    obtain ⟨i,_,rfl⟩ := mem_image.mp he
    exact ⟨y,by simp⟩)
  have hy : y ∈ X ∨ y ∈ U := by
    obtain ⟨i,hi⟩ := s.hit a ha _ hX hne hxn
    have hay : a ≠ y := fun he => s.apart (he ▸ ha)
    grind
  have he : insert y U = U ∪ X := by grind
  exact he.symm ▸ uc U hu X hX

lemma Star.fill (s : Star F x y L) (h : BreadthThree F) (uc : IsUnionClosed F)
    (hu : U ∈ F) (hx : x ∈ U) (hy : y ∉ U) : U ∪ L ∈ F := by
  obtain ⟨X,hX,hne,hxn,hs⟩ := s.complete.realize (V := L) h hu hx (by
    intro e he _
    obtain ⟨i,hi,rfl⟩ := mem_image.mp he
    exact ⟨i,by simp [hi]⟩)
  have hny : y ∉ X := fun ht => (mem_union.mp (hs ht)).elim hy s.apart
  have hl : L ⊆ X := by
    intro i hi
    obtain ⟨j,hj⟩ := s.hit i hi _ hX hne hxn
    grind
  have he : U ∪ L = U ∪ X :=
    Subset.antisymm (union_subset_union_right hl) (union_subset subset_union_left hs)
  exact he.symm ▸ uc U hu X hX

lemma Star.both (s : Star F x y L) (h : BreadthThree F) (uc : IsUnionClosed F)
    (hu : U ∈ F) (hx : x ∈ U) (hy : y ∉ U)
    (ha : a ∈ L) (hna : a ∉ U) : insert y (U ∪ L) ∈ F := by
  have ht := s.toggle h uc hu hx ha hna
  have hf := s.fill h uc hu hx hy
  rw [show insert y (U ∪ L) = insert y U ∪ (U ∪ L) by ext; grind]
  exact uc _ ht _ hf

def avoid2 (A : Finset (Finset α)) (a b : α) :=
  A.filter (fun U => a ∉ U ∧ b ∉ U)

lemma avoid2.trade {d : α} (hu : U ∈ avoid2 A a b) (hd : d ∈ U)
    (hm : #(avoid2 A a b) ≤ #(avoid2 A d b)) :
    ∃ W ∈ A, a ∈ W ∧ d ∉ W ∧ b ∉ W := by
  by_contra! he
  have hs : avoid2 A d b ⊆ avoid2 A a b := by
    intro X hX
    obtain ⟨hX',hd',hb'⟩ := mem_filter.mp hX
    exact mem_filter.mpr ⟨hX',fun ha' => hb' (he X hX' ha' hd'),hb'⟩
  have heq := eq_of_subset_of_card_le hs hm
  exact (mem_filter.mp (show U ∈ avoid2 A d b from heq.symm ▸ hu)).2.1 hd

lemma avoid2.swap (A : Finset (Finset α)) (a b : α) :
    avoid2 A a b = avoid2 A b a := by
  ext
  simp only [avoid2,mem_filter,and_comm]

lemma avoid2.minimize (A : Finset (Finset α)) (hne : L.Nonempty) :
    ∃ a ∈ L, ∃ b ∈ L, ∀ i ∈ L, ∀ j ∈ L, #(avoid2 A a b) ≤ #(avoid2 A i j) := by
  obtain ⟨p,hp,hm⟩ := exists_min_image (L ×ˢ L) (fun p => #(avoid2 A p.1 p.2))
    (hne.product hne)
  obtain ⟨ha,hb⟩ := mem_product.mp hp
  exact ⟨p.1,ha,p.2,hb,fun i hi j hj => hm (i,j) (mem_product.mpr ⟨hi,hj⟩)⟩

end FranklLink
#print axioms FranklLink.Star.both

/-
# Two leaves and an injection

Minimize the number of rows avoiding two selected leaves. Every row
in that class has the same trace on all leaves. Otherwise a difference
would yield the fourth witness forbidden by the rank bound.
-/

namespace FranklLink
open Finset UnionClosed
variable {α : Type*} [DecidableEq α]
variable {F A C : Finset (Finset α)} {x y a b : α} {U V L : Finset α}

def Uniform (A : Finset (Finset α)) (L : Finset α) (a b : α) :=
  ∀ U ∈ avoid2 A a b, ∀ V ∈ avoid2 A a b, U ∩ L ⊆ V

lemma Uniform.swap (h : Uniform A L a b) : Uniform A L b a := by
  unfold Uniform
  rw [avoid2.swap]
  exact h

lemma BreadthThree.uniform (h : BreadthThree F) (hne : L.Nonempty)
    (sub : A ⊆ F) (absent : ∀ U ∈ A, y ∉ U)
    (gate : ∀ U ∈ A, ∀ d ∈ L, d ∉ U → ∃ W ∈ F, y ∈ W ∧ W ∩ L ⊆ U) :
    ∃ a ∈ L, ∃ b ∈ L, Uniform A L a b := by
  obtain ⟨a,ha,b,hb,hm⟩ := avoid2.minimize A hne
  refine ⟨a,ha,b,hb,?_⟩
  intro U hu V hv d hd
  obtain ⟨hdu,hdl⟩ := mem_inter.mp hd
  by_contra hdv
  obtain ⟨hu',hau,hbu⟩ := mem_filter.mp hu
  obtain ⟨hv',hav,hbv⟩ := mem_filter.mp hv
  obtain ⟨W,hw,hyw,hs⟩ := gate V hv' d hdl hdv
  obtain ⟨R,hr,har,hdr,hbr⟩ := avoid2.trade hu hdu (hm d hdl b hb)
  rw [avoid2.swap] at hu
  have hm' := hm a ha d hdl
  rw [avoid2.swap A a b,avoid2.swap A a d] at hm'
  obtain ⟨S,ht,hbt,hdt,hat⟩ := avoid2.trade hu hdu hm'
  have hab : a ≠ b := fun he => hbr (he ▸ har)
  have had : a ≠ d := fun he => hdr (he ▸ har)
  have hbd : b ≠ d := fun he => hdt (he ▸ hbt)
  have hp : #({a,b,d} : Finset α) ≤ 2 := by
    apply h.bound hw hyw
    · apply disjoint_left.mpr
      intro i hi hiw
      have hil : i ∈ L := by grind
      have hiv := hs (mem_inter.mpr ⟨hiw,hil⟩)
      grind
    intro i hi
    simp only [mem_insert,mem_singleton] at hi
    rcases hi with rfl | rfl | rfl
    · exact ⟨R,sub hr,absent _ hr,by ext; grind⟩
    · exact ⟨S,sub ht,absent _ ht,by ext; grind⟩
    · exact ⟨U,sub hu',absent _ hu',by ext; grind⟩
  simp [hab,had,hbd] at hp

def both2 (C : Finset (Finset α)) (y b : α) :=
  C.filter (fun U => y ∈ U ∧ b ∈ U)

lemma Star.cross (s : Star F x y L) (h : BreadthThree F) (uc : IsUnionClosed F)
    (ha : a ∈ L) (hb : b ∈ L)
    (hp : Uniform ((F.filter (x ∈ ·)).filter (y ∉ ·)) L a b) :
    #(avoid2 (F.filter (x ∈ ·)) y a) ≤ #(both2 (F.filter (x ∈ ·)) y b) := by
  let move := fun U : Finset α => if b ∈ U then insert y U else insert y (U ∪ L)
  have hay : a ≠ y := fun he => s.apart (he ▸ ha)
  apply card_le_card_of_injOn move
  · intro U hu
    obtain ⟨hu',hy,hna⟩ := mem_filter.mp hu
    obtain ⟨huf,hx⟩ := mem_filter.mp hu'
    by_cases ht : b ∈ U
    · have hw := s.toggle h uc huf hx ha hna
      simp [both2,move,ht,hw,hx]
    have hw := s.both h uc huf hx hy ha hna
    simp [both2,move,ht,hw,hx,hb]
  intro U hu V hv he
  obtain ⟨hu',hy,hna⟩ := mem_filter.mp hu
  obtain ⟨hv',hy',hna'⟩ := mem_filter.mp hv
  dsimp only [move] at he
  by_cases ht : b ∈ U <;> by_cases ht' : b ∈ V
  · rw [if_pos ht,if_pos ht'] at he
    have hf := congrArg (fun S : Finset α => S.erase y) he
    simpa only [erase_insert hy,erase_insert hy'] using hf
  · rw [if_pos ht,if_neg ht'] at he
    have hh : a ∈ insert y U := he.symm ▸ mem_insert_of_mem (mem_union_right _ ha)
    simp [hay,hna] at hh
  · rw [if_neg ht,if_pos ht'] at he
    have hh : a ∈ insert y V := he ▸ mem_insert_of_mem (mem_union_right _ ha)
    simp [hay,hna'] at hh
  rw [if_neg ht,if_neg ht'] at he
  have hU : U ∈ avoid2 ((F.filter (x ∈ ·)).filter (y ∉ ·)) a b :=
    mem_filter.mpr ⟨mem_filter.mpr ⟨hu',hy⟩,hna,ht⟩
  have hV : V ∈ avoid2 ((F.filter (x ∈ ·)).filter (y ∉ ·)) a b :=
    mem_filter.mpr ⟨mem_filter.mpr ⟨hv',hy'⟩,hna',ht'⟩
  have h₁ := hp _ hU _ hV
  have h₂ := hp _ hV _ hU
  have h₃ : U ∪ L = V ∪ L := by
    have hf := congrArg (fun S : Finset α => S.erase y) he
    simpa only [erase_insert (show y ∉ U ∪ L by simp [hy,s.apart]),
      erase_insert (show y ∉ V ∪ L by simp [hy',s.apart])] using hf
  apply Subset.antisymm
  · intro i hi
    have hm : i ∈ V ∪ L := h₃ ▸ mem_union_left _ hi
    exact (mem_union.mp hm).elim id fun hl => h₁ (mem_inter.mpr ⟨hi,hl⟩)
  · intro i hi
    have hm : i ∈ U ∪ L := h₃.symm ▸ mem_union_left _ hi
    exact (mem_union.mp hm).elim id fun hl => h₂ (mem_inter.mpr ⟨hi,hl⟩)

end FranklLink
#print axioms FranklLink.BreadthThree.uniform
#print axioms FranklLink.Star.cross

/-
# A star of any size suffices

For the selected leaves a,b, rows missing y,a inject into rows through
y,b and conversely with a,b exchanged. The two score sums therefore
have nonnegative total.
-/

namespace FranklLink
open Finset UnionClosed
variable {α : Type*} [DecidableEq α]
variable {F A : Finset (Finset α)} {x y a b : α} {U V L : Finset α}

lemma pair_total (A : Finset (Finset α)) (a b : α) :
    (∑ U ∈ A, prize {a,b} U) = #(both2 A a b) - (#(avoid2 A a b) : ℤ) := by
  have he (U : Finset α) : prize {a,b} U =
      (if a ∈ U ∧ b ∈ U then (1 : ℤ) else 0) -
      (if a ∉ U ∧ b ∉ U then (1 : ℤ) else 0) := by
    by_cases ha : a ∈ U <;> by_cases hb : b ∈ U <;> simp [prize_pair,ha,hb]
  simp only [he,sum_sub_distrib,← sum_filter,sum_const,nsmul_eq_mul,mul_one,both2,avoid2]

lemma Star.other (s : Star F x y L) (uc : IsUnionClosed F) (ha : a ∈ L) :
    0 ≤ ∑ U ∈ F.filter (x ∉ ·), prize {y,a} U := by
  apply s.complete.other _ uc (mem_image_of_mem _ ha) (s.hit a ha)
  intro e he
  obtain ⟨i,hi,rfl⟩ := mem_image.mp he
  have hyi : y ≠ i := fun he => s.apart (he.symm ▸ hi)
  simp [hyi]

lemma Star.total (s : Star F x y L) (h : BreadthThree F) (uc : IsUnionClosed F) :
    ∃ a ∈ L, ∃ b ∈ L,
      0 ≤ (∑ U ∈ F, prize {y,a} U) + (∑ U ∈ F, prize {y,b} U) := by
  let C := F.filter (x ∈ ·)
  let A := C.filter (y ∉ ·)
  have hs : A ⊆ F := (filter_subset _ _).trans (filter_subset _ _)
  have hab : ∀ U ∈ A, y ∉ U := fun _ hu => (mem_filter.mp hu).2
  have hg : ∀ U ∈ A, ∀ d ∈ L, d ∉ U → ∃ W ∈ F, y ∈ W ∧ W ∩ L ⊆ U := by
    intro U hu d hd hdu
    obtain ⟨hu',hx⟩ := mem_filter.mp (mem_filter.mp hu).1
    refine ⟨insert y U,s.toggle h uc hu' hx hd hdu,mem_insert_self _ _,?_⟩
    intro i hi
    obtain ⟨hiu,hil⟩ := mem_inter.mp hi
    rcases mem_insert.mp hiu with rfl | he
    · exact (s.apart hil).elim
    exact he
  obtain ⟨a,ha,b,hb,hp⟩ := h.uniform s.ne hs hab hg
  refine ⟨a,ha,b,hb,?_⟩
  have hc : 0 ≤ (∑ U ∈ C, prize {y,a} U) + (∑ U ∈ C, prize {y,b} U) := by
    rw [pair_total,pair_total]
    have h₁ := s.cross h uc ha hb hp
    have h₂ := s.cross h uc hb ha hp.swap
    unfold C
    omega
  have ha' := sum_filter_add_sum_filter_not F (x ∈ ·) (prize {y,a})
  have hb' := sum_filter_add_sum_filter_not F (x ∈ ·) (prize {y,b})
  rw [← ha',← hb',add_add_add_comm]
  exact
    add_nonneg hc (add_nonneg (s.other uc ha) (s.other uc hb))

/-- The half bound for a star of pairs at any pivot. -/
theorem star_half (uc : IsUnionClosed F) (h : BreadthThree F) (s : Star F x y L) :
    ∃ i : α, (1 / 2 : ℚ) * #F ≤ #{X ∈ F | i ∈ X} := by
  by_contra! hr
  have rare (i : α) : 2 * #{U ∈ F | i ∈ U} < #F := by
    have hi : (2 : ℚ) * #{U ∈ F | i ∈ U} < #F := by linarith only [hr i]
    exact_mod_cast hi
  obtain ⟨a,_,b,_,hp⟩ := s.total h uc
  simp only [prize_pair,sum_sub_distrib,sum_add_distrib,← sum_filter,sum_const,nsmul_eq_mul,mul_one] at hp
  have ha := rare a
  have hb := rare b
  have hy := rare y
  omega

end FranklLink
#print axioms FranklLink.Star.total
#print axioms FranklLink.star_half

/-
# Four center masks and two pairs of marked leaves

For a fixed trace off two centers, o, i, j, p indicate the occurrence
of the four center masks in order ∅, first, second, both. The two stars
need not have disjoint leaves. A flag on one side means that both its
marks are missing and there is a row lacking this center. The amounts
asked from filling one or both leaf sets are called single and joint.
-/

namespace FranklLink.Arc
open Finset UnionClosed

structure Cell where
  o : ℤ
  i : ℤ
  j : ℤ
  p : ℤ
  a : Bool
  b : Bool
  s : ℤ
  t : ℤ

namespace Cell

def flip (X : Cell) : Cell := ⟨X.o,X.j,X.i,X.p,X.b,X.a,X.t,X.s⟩

structure Good (X : Cell) : Prop where
  bo : 0 ≤ X.o ∧ X.o ≤ 1
  bi : 0 ≤ X.i ∧ X.i ≤ 1
  bj : 0 ≤ X.j ∧ X.j ≤ 1
  bp : 0 ≤ X.p ∧ X.p ≤ 1
  bs : 0 ≤ X.s ∧ X.s ≤ 2
  bt : 0 ≤ X.t ∧ X.t ≤ 2
  fs : X.a = false → X.s = 2
  ft : X.b = false → X.t = 2
  left : X.a = true → X.b = false → X.o ≤ X.i ∧ X.j ≤ X.p
  right : X.a = false → X.b = true → X.o ≤ X.j ∧ X.i ≤ X.p
  both : X.a = true → X.b = true → X.p = 1

variable {X Y : Cell} {w z : Bool}

lemma Good.reversed (h : X.Good) : X.flip.Good :=
  ⟨h.bo,h.bj,h.bi,h.bp,h.bt,h.bs,h.ft,h.fs,
    fun hb ha => h.right ha hb,fun hb ha => h.left ha hb,fun hb ha => h.both ha hb⟩

@[simp] lemma flip_flip (X : Cell) : X.flip.flip = X := rfl

def flag (X : Cell) : Prop := X.s = 0 ∧ 0 < X.o + X.j
instance (X : Cell) : Decidable X.flag := by unfold flag; infer_instance

def marked (X : Cell) : ℤ := 2*X.o + X.i + X.j
def score (X : Cell) : ℤ := (X.s+X.t)*(X.o+X.i+X.j+X.p) - 2*X.marked

lemma marked_flip (X : Cell) : X.flip.marked = X.marked := by
  simp only [flip,marked]
  ring

lemma score_flip (X : Cell) : X.flip.score = X.score := by
  rw [score,marked_flip]
  simp only [flip,score]
  ring

-- w is true when both marks of the second star lie outside the first.
def single (X : Cell) (w : Bool) : ℤ :=
  if X.flag then
    if X.t = 2 then (if X.b then 0 else 2*X.o)
    else if X.t = 1 then X.marked
    else if X.flip.flag ∧ w = false then X.marked else 2
  else 0

def joint (X : Cell) (w : Bool) : ℤ :=
  if X.flag ∧ X.flip.flag ∧ w = true then max 0 (X.marked-2) else 0

def base (X : Cell) : ℤ :=
  if X.p = 0 then 2*X.i else if X.o = 1 then 2+X.i+X.j else 4*X.j

def reduced (X : Cell) : ℤ :=
  if X.o = 1 then 2*X.i else if X.p = 1 then 2*X.j else 0

def offer (X : Cell) (w : Bool) : ℤ :=
  if X.a then 0 else if X.b then
    (if X.t = 0 then (if X.p = 1 then 2*X.j else 0) else X.base)
  else if w then X.reduced else X.base

def bonus (X : Cell) (w : Bool) : ℤ :=
  if X.a = false ∧ X.b = false ∧ w = true ∧ X.p = 1 then
    (if X.o = 1 then X.i+X.j else 2)
  else 0

lemma Good.marked (h : X.Good) : 0 ≤ X.marked := by
  have := h.bo
  have := h.bi
  have := h.bj
  unfold Cell.marked
  omega

lemma Good.single (h : X.Good) (w : Bool) : 0 ≤ X.single w := by
  have hm := h.marked
  have ho := h.bo
  unfold Cell.single
  split_ifs <;> omega

lemma Good.joint (X : Cell) (w : Bool) : 0 ≤ X.joint w := by
  unfold Cell.joint
  split_ifs <;> omega

lemma Good.offer (h : X.Good) (w : Bool) : 0 ≤ X.offer w := by
  have hi := h.bi
  have hj := h.bj
  unfold Cell.offer base reduced
  split_ifs <;> omega

lemma Good.bonus (h : X.Good) (w : Bool) : 0 ≤ X.bonus w := by
  have hi := h.bi
  have hj := h.bj
  unfold Cell.bonus
  split_ifs <;> omega

lemma Good.active (h : X.Good) (hf : X.flag) : X.a = true := by
  by_contra! ha
  exact (by have := h.fs (Bool.eq_false_iff.mpr ha); have := hf.1; omega)

end Cell
end FranklLink.Arc

/-
# Checking the local payment rule

At a fixed trace one must consider whether both leaf sets are partial,
one is partial, or both are full. The first case has demands only and
the last has offers only.
-/

namespace FranklLink.Arc
open Finset UnionClosed

namespace Cell
variable {X Y : Cell} {w z : Bool}

def net (X : Cell) (w : Bool) : ℤ :=
  X.single w + X.joint w - X.offer w - X.bonus w

lemma net_active (ha : X.a = true) (w : Bool) :
    X.net w = X.single w + X.joint w := by simp [net,offer,bonus,ha]

lemma net_full (h : X.Good) (ha : X.a = false) (w : Bool) :
    X.net w = -X.offer w - X.bonus w := by
  have hn : ¬ X.flag := fun hf => by simpa [ha] using h.active hf
  simp [net,single,joint,hn]

lemma both_need (hf : X.flag) (hg : X.flip.flag) (w : Bool) :
    X.marked ≤ X.single w + X.joint w := by
  have ht : X.t = 0 := hg.1
  cases w <;> simp [single,joint,ht,hf,hg]
  omega

lemma zero_left (h : X.Good) (hs : X.s = 0) (ht : X.t = 0) (hf : ¬ X.flip.flag)
    (w : Bool) : 2*X.marked ≤ X.single w + X.joint w := by
  have h₁ := h.bo
  have h₂ := h.bi
  have h₃ := h.bj
  have h₄ := hf
  simp only [flag,flip,ht,true_and] at h₄
  by_cases hx : X.flag
  · simp [single,joint,hx,hf,ht,marked]; omega
  · have hn := hx
    simp only [flag,hs,true_and] at hn
    simp [single,joint,hx,marked]; omega

lemma one_left (h : X.Good) (hs : X.s = 0) (ht : X.t = 1)
    (w : Bool) : 3*X.o+X.i+X.j-1 ≤ X.single w := by
  have h₁ := h.bo
  have h₂ := h.bi
  have h₃ := h.bj
  simp [single,flag,hs,ht,marked]
  split_ifs <;> omega

lemma active_both (h : X.Good) (ha : X.a = true) (hb : X.b = true)
    (w z : Bool) : 0 ≤ X.score + X.net w + X.flip.net z := by
  rw [net_active ha,net_active (show X.flip.a = true from hb)]
  have ho := h.bo
  have hi := h.bi
  have hj := h.bj
  have hs := h.bs
  have ht := h.bt
  have hp := h.both ha hb
  have hn₁ := h.single w
  have hn₂ := h.reversed.single z
  have hm₁ := Good.joint X w
  have hm₂ := Good.joint X.flip z
  rw [score,hp]
  by_cases h₁ : X.s + X.t = 0
  · rw [h₁,zero_mul]
    by_cases hf : X.flag
    · by_cases hg : X.flip.flag
      · have hd := both_need hf hg w
        have he := both_need hg hf z
        rw [marked_flip] at he
        omega
      have hd := zero_left h (by omega) (by omega) hg w
      omega
    have he := zero_left h.reversed (show X.t = 0 by omega) (show X.s = 0 by omega) hf z
    rw [marked_flip] at he
    omega
  unfold marked
  by_cases h₂ : X.s + X.t = 1
  · rw [h₂,one_mul]
    by_cases h₃ : X.s = 0
    · have hd := one_left h h₃ (by omega) w
      omega
    have he := one_left h.reversed (show X.t = 0 by omega) (show X.s = 1 by omega) z
    change 3*X.o+X.j+X.i-1 ≤ X.flip.single z at he
    omega
  have he := mul_le_mul_of_nonneg_right (show (2 : ℤ) ≤ X.s+X.t by omega)
    (show 0 ≤ X.o+X.i+X.j+1 by omega)
  omega

lemma active_first (h : X.Good) (ha : X.a = true) (hb : X.b = false)
    (w z : Bool) : 0 ≤ X.score + X.net w + X.flip.net z := by
  rw [net_active ha,net_full h.reversed (show X.flip.a = false from hb)]
  have h₁ := h.bo
  have h₂ := h.bi
  have h₃ := h.bj
  have h₄ := h.bp
  have h₅ := h.left ha hb
  have hs := h.bs
  have ht := h.ft hb
  have hn := h.single w
  have hm := Good.joint X w
  rw [score,ht]
  have hf : X.flip.bonus z = 0 := by simp [bonus,flip,ha]
  rw [hf]
  by_cases h₆ : X.s = 0
  · have hd : 2*X.o ≤ X.single w := by
      simp [single,flag,h₆,ht,hb]
      split_ifs <;> omega
    simp [offer,flip,hb,ha,h₆,marked]
    split_ifs <;> omega
  have he := mul_le_mul_of_nonneg_right (show (3 : ℤ) ≤ X.s+2 by omega)
    (show 0 ≤ X.o+X.i+X.j+X.p by omega)
  simp [offer,base,flip,hb,ha,h₆,marked]
  split_ifs <;> omega

lemma inactive (h : X.Good) (ha : X.a = false) (hb : X.b = false)
    (w z : Bool) : 0 ≤ X.score + X.net w + X.flip.net z := by
  rw [net_full h ha,net_full h.reversed (show X.flip.a = false from hb)]
  have h₁ := h.bo
  have h₂ := h.bi
  have h₃ := h.bj
  have h₄ := h.bp
  rw [score,h.fs ha,h.ft hb]
  cases w <;> cases z <;> simp [offer,base,reduced,bonus,marked,flip,ha,hb] <;>
    split_ifs <;> omega

lemma local_bound (h : X.Good) (w z : Bool) : 0 ≤ X.score + X.net w + X.flip.net z := by
  cases ha : X.a <;> cases hb : X.b
  · exact inactive h ha hb w z
  · have hh := active_first h.reversed hb ha z w
    rw [score_flip,flip_flip] at hh
    omega
  · exact active_first h ha hb w z
  · exact active_both h ha hb w z

end Cell
end FranklLink.Arc
#print axioms FranklLink.Arc.Cell.local_bound

/-
# Two overlapping stars

The two centers form a vertex cover. They may be adjacent and may
have common neighbors. At each center choose two marked leaves using
the same minimum principle as for a single star.
-/

namespace FranklLink.Arc
open Finset UnionClosed
variable {α : Type*} [DecidableEq α]
variable {F E C : Finset (Finset α)} {x u v i : α}
variable {L K U V Q R : Finset α}

structure Stars (F : Finset (Finset α)) (x : α) (E : Finset (Finset α))
    (u v : α) (L K : Finset α) : Prop where
  ne : u ≠ v
  leaf : L.Nonempty
  other : K.Nonempty
  left : u ∉ L ∧ v ∉ L
  right : v ∉ K ∧ u ∉ K
  complete : Complete F x E
  pair : ∀ e ∈ E, #e = 2
  hit : ∀ e ∈ E, Covers F x e
  edges : ∀ i ∈ L, {u,i} ∈ E
  edges' : ∀ i ∈ K, {v,i} ∈ E
  shape : ∀ e ∈ E, (∃ i ∈ L, e = {u,i}) ∨ (∃ i ∈ K, e = {v,i}) ∨ e = {u,v}

def rows (F : Finset (Finset α)) (x : α) := F.filter (x ∈ ·)

structure Pick (F : Finset (Finset α)) (x u : α) (L : Finset α) where
  a : α
  b : α
  ha : a ∈ L
  hb : b ∈ L
  fixed : Uniform ((rows F x).filter (u ∉ ·)) L a b

namespace Stars
variable (g : Stars F x E u v L K)
include g

lemma reverse : Stars F x E v u K L := by
  refine ⟨g.ne.symm,g.other,g.leaf,g.right,g.left,g.complete,g.pair,g.hit,g.edges',g.edges,?_⟩
  intro e he
  rcases g.shape e he with h | h | h
  · exact Or.inr (Or.inl h)
  · exact Or.inl h
  exact Or.inr (Or.inr (h.trans (pair_comm _ _)))

lemma gate (h : BreadthThree F) (hu : U ∈ rows F x) (_hn : u ∉ U) (hs : ¬ L ⊆ U)
    (V : Finset α) (hx : ∀ e ∈ E, Disjoint e U → (e ∩ V).Nonempty)
    (hd : Disjoint L V) :
    ∃ W ∈ F, W.Nonempty ∧ x ∉ W ∧ W ⊆ U ∪ V ∧ u ∈ W := by
  obtain ⟨hu',hxu⟩ := mem_filter.mp hu
  obtain ⟨W,hw,hne,hxn,ht⟩ := g.complete.realize h hu' hxu hx
  obtain ⟨i,hi,hin⟩ := not_subset.mp hs
  have hiw : i ∉ W := fun h' =>
    disjoint_left.mp hd hi ((mem_union.mp (ht h')).resolve_left hin)
  obtain ⟨j,hj⟩ := g.hit _ (g.edges _ hi) W hw hne hxn
  refine ⟨W,hw,hne,hxn,ht,?_⟩
  grind

lemma both_meet (e) (he : e ∈ E) : (e ∩ ({u,v} : Finset α)).Nonempty := by
  rcases g.shape _ he with ⟨i,_,rfl⟩ | ⟨i,_,rfl⟩ | rfl
  · exact ⟨u,by simp⟩
  · exact ⟨v,by simp⟩
  exact ⟨u,by simp⟩

lemma select (h : BreadthThree F) : Nonempty (Pick F x u L) := by
  let B := (rows F x).filter (u ∉ ·)
  have hs : B ⊆ F := (filter_subset _ _).trans (filter_subset _ _)
  have hn : ∀ U ∈ B, u ∉ U := fun _ hu => (mem_filter.mp hu).2
  have ht : ∀ U ∈ B, ∀ d ∈ L, d ∉ U → ∃ W ∈ F, u ∈ W ∧ W ∩ L ⊆ U := by
    intro U hu d hd hdn
    obtain ⟨hu',hnu⟩ := mem_filter.mp hu
    have hx : Disjoint L ({u,v} : Finset α) := by
      simp [disjoint_left]
      have := g.left
      grind
    obtain ⟨W,hw,_,_,hm,huw⟩ := g.gate h hu' hnu (fun he => hdn (he hd)) {u,v}
      (fun e he _ => g.both_meet e he) hx
    refine ⟨W,hw,huw,?_⟩
    intro j hj
    obtain ⟨hjw,hjl⟩ := mem_inter.mp hj
    exact (mem_union.mp (hm hjw)).resolve_right (disjoint_left.mp hx hjl)
  obtain ⟨a,ha,b,hb,hp⟩ := h.uniform g.leaf hs hn ht
  exact ⟨⟨a,b,ha,hb,hp⟩⟩

end Stars

structure Plan (F : Finset (Finset α)) (x : α) (E : Finset (Finset α))
    (u v : α) (L K : Finset α) where
  g : Stars F x E u v L K
  h : BreadthThree F
  uc : IsUnionClosed F
  fst : Pick F x u L
  snd : Pick F x v K

namespace Plan
variable (p : Plan F x E u v L K)

def rev : Plan F x E v u K L := ⟨p.g.reverse,p.h,p.uc,p.snd,p.fst⟩

@[simp] lemma rev_rev : p.rev.rev = p := rfl

include p in
lemma join (hu : U ∈ rows F x) (hv : V ∈ rows F x) : U ∪ V ∈ rows F x :=
  mem_filter.mpr ⟨p.uc _ (mem_filter.mp hu).1 _ (mem_filter.mp hv).1,
    mem_union_left _ (mem_filter.mp hu).2⟩

include p in
lemma center (hu : U ∈ rows F x) (hn : u ∉ U)
    (hs : ¬ L ⊆ U) (ht : K ⊆ U) : insert u U ∈ rows F x := by
  have hh (e) (he : e ∈ E) (hd : Disjoint e U) :
      (e ∩ ({u} : Finset α)).Nonempty := by
    rcases p.g.shape e he with ⟨i,_,rfl⟩ | ⟨i,hi,rfl⟩ | rfl
    · exact ⟨u,by simp⟩
    · exact (disjoint_left.mp hd (mem_insert_of_mem (mem_singleton_self i)) (ht hi)).elim
    exact ⟨u,by simp⟩
  obtain ⟨W,hw,_,_,hw',huw⟩ := p.g.gate p.h hu hn hs {u} hh
    (by simp [p.g.left.1])
  have he : insert u U = U ∪ W := by ext; grind
  rw [he]
  exact mem_filter.mpr ⟨p.uc _ (mem_filter.mp hu).1 _ hw,
    mem_union_left _ (mem_filter.mp hu).2⟩

end Plan
end FranklLink.Arc
#print axioms FranklLink.Arc.Stars.select

/-
# Rows and traces outside the two centers

The image of a row with a missing center can always be moved to the
trace obtained by filling that center's leaves while still omitting
the center. Both centers can be added when both stars are active.
-/

namespace FranklLink.Arc
open Finset UnionClosed
variable {α : Type*} [DecidableEq α]
variable {F E C : Finset (Finset α)} {x u v i : α}
variable {L K U V Q R : Finset α}

def cut (u v : α) (U : Finset α) := U \ {u,v}
def cells (F : Finset (Finset α)) (x u v : α) := (rows F x).image (cut u v)
def cap (u v : α) (Q : Finset α) := insert u (insert v Q)

lemma cut_rev (u v : α) (U : Finset α) : cut v u U = cut u v U := by
  rw [cut,cut,pair_comm]

lemma cells_rev (F : Finset (Finset α)) (x u v : α) : cells F x v u = cells F x u v := by
  have he : cut v u = cut u v := funext (cut_rev u v)
  rw [cells,cells,he]

lemma cap_rev (u v : α) (Q : Finset α) : cap v u Q = cap u v Q := insert_comm _ _ _

lemma plain (hq : Q ∈ cells F x u v) : u ∉ Q ∧ v ∉ Q := by
  obtain ⟨U,_,rfl⟩ := mem_image.mp hq
  simp [cut]

lemma cut_eq (hu : u ∉ Q) (hv : v ∉ Q) (U : Finset α) :
    cut u v U = Q ↔ U = Q ∨ U = insert u Q ∨ U = insert v Q ∨ U = cap u v Q := by
  have sub (he : cut u v U = Q) (i : α) :
      i ∈ Q ↔ i ∈ U ∧ i ≠ u ∧ i ≠ v := by
    rw [← he]
    simp [cut]
  constructor
  · intro he
    by_cases h₁ : u ∈ U <;> by_cases h₂ : v ∈ U
    · right; right; right
      ext i
      simp only [cap,mem_insert,sub he]
      grind
    · right; left
      ext i
      simp only [mem_insert,sub he]
      grind
    · right; right; left
      ext i
      simp only [mem_insert,sub he]
      grind
    · left
      ext i
      simp only [sub he]
      grind
  rintro (rfl|rfl|rfl|rfl) <;> ext i <;> simp only [cap,cut,mem_sdiff,mem_insert,mem_singleton] <;>
    grind

lemma missing (hne : u ≠ v) (hq : Q ∈ cells F x u v) :
    (∃ U ∈ rows F x, cut u v U = Q ∧ u ∉ U) ↔
    Q ∈ rows F x ∨ insert v Q ∈ rows F x := by
  obtain ⟨h₁,h₂⟩ := plain hq
  constructor
  · rintro ⟨U,hu,he,hn⟩
    rcases (cut_eq h₁ h₂ _).mp he with rfl|rfl|rfl|rfl
    · exact Or.inl hu
    · simp at hn
    · exact Or.inr hu
    · simp [cap] at hn
  rintro (hh|hh)
  · exact ⟨_,hh,(cut_eq h₁ h₂ _).mpr (Or.inl rfl),h₁⟩
  exact ⟨_,hh,(cut_eq h₁ h₂ _).mpr (Or.inr (Or.inr (Or.inl rfl))),by simp [hne,h₁]⟩

namespace Plan
variable (p : Plan F x E u v L K)
include p

lemma both (hq : Q ∈ cells F x u v) (hl : ¬ L ⊆ Q) (hk : ¬ K ⊆ Q) :
    cap u v Q ∈ rows F x := by
  obtain ⟨U,hu,rfl⟩ := mem_image.mp hq
  obtain ⟨hU,hx⟩ := mem_filter.mp hu
  obtain ⟨W,hw,hne,hxn,hs⟩ := p.g.complete.realize (V := {u,v}) p.h hU hx
    (fun e he _ => p.g.both_meet e he)
  obtain ⟨a,ha,han⟩ := not_subset.mp hl
  obtain ⟨b,hb,hbn⟩ := not_subset.mp hk
  obtain ⟨i,hi⟩ := p.g.hit _ (p.g.edges _ ha) W hw hne hxn
  obtain ⟨j,hj⟩ := p.g.hit _ (p.g.edges' _ hb) W hw hne hxn
  have he : cap u v (cut u v U) = U ∪ W := by
    have hl' := p.g.left
    have hk' := p.g.right
    unfold cut at han hbn
    ext d
    simp only [cap,cut,mem_insert,mem_union,mem_sdiff,mem_singleton]
    grind
  rw [he]
  exact mem_filter.mpr ⟨p.uc _ hU _ hw,mem_union_left _ hx⟩

lemma fill (hu : U ∈ rows F x) (hn : u ∉ U) :
    ∃ V ∈ rows F x, cut u v V = cut u v U ∪ L ∧ u ∉ V := by
  have ht (e) (he : e ∈ E) (_ : Disjoint e U) :
      (e ∩ insert v L).Nonempty := by
    rcases p.g.shape _ he with ⟨i,hi,rfl⟩ | ⟨i,_,rfl⟩ | rfl
    · exact ⟨i,by simp [hi]⟩
    · exact ⟨v,by simp⟩
    exact ⟨v,by simp⟩
  obtain ⟨hU,hx⟩ := mem_filter.mp hu
  obtain ⟨W,hw,hne,hxn,hs⟩ := p.g.complete.realize p.h hU hx ht
  have hnw : u ∉ W := fun h => (mem_union.mp (hs h)).elim hn
    (show u ∉ insert v L by simp [p.g.ne,p.g.left.1])
  have hL : L ⊆ W := by
    intro i hi
    obtain ⟨j,hj⟩ := p.g.hit _ (p.g.edges _ hi) W hw hne hxn
    grind
  refine ⟨U ∪ W,mem_filter.mpr ⟨p.uc _ hU _ hw,mem_union_left _ hx⟩,?_,by simp [hn,hnw]⟩
  have hl := p.g.left
  ext i
  simp only [cut,mem_union,mem_sdiff,mem_insert,mem_singleton]
  grind

end Plan
end FranklLink.Arc
#print axioms FranklLink.Arc.Plan.fill

/-
# A payment can be collected from a larger trace

The transfer compares a trace X with a trace Y obtained by filling one
leaf set or both. The union of a row of X and a row of Y stays in Y. In
particular if Y includes the empty center mask it includes every mask
from X, and if X includes the full center mask then so does Y.
-/

namespace FranklLink.Arc
open Finset UnionClosed

namespace Cell
variable {X Y : Cell} {w : Bool}

structure Above (X Y : Cell) : Prop where
  full : X.p ≤ Y.p
  copy : Y.o = 1 → X.i ≤ Y.i ∧ X.j ≤ Y.j
  both : X.i = 1 → Y.j ≤ Y.p

lemma base_large (h : X.Good) (g : Y.Good) (up : X.Above Y)
    (hp : X.p = 1) (hm : 0 < Y.o + Y.j) : X.marked ≤ Y.base ∧ 2 ≤ Y.base := by
  have h₁ := h.bo
  have h₂ := h.bi
  have h₃ := h.bj
  have h₄ := g.bo
  have h₅ := g.bi
  have h₆ := g.bj
  have h₇ := up.full
  have h₈ := up.copy
  unfold marked base
  split_ifs <;> omega

lemma single_le (h : X.Good) (g : Y.Good) (up : X.Above Y)
    (hf : X.flag) (hy : Y.a = false) (hm : 0 < Y.o+Y.j)
    (ht : X.t ≤ Y.t) (hw : w = true → Y.t = X.t) (hz : w = false → 1 ≤ Y.t) :
    X.single w ≤ Y.offer w := by
  have h₁ := h.bo
  have h₂ := g.bo
  have h₃ := g.bi
  have h₄ := g.bj
  have h₅ := g.bp
  have h₆ := up.copy
  have hs := h.active hf
  have h₇ := h.bt
  have h₈ := g.bt
  by_cases hx : X.t = 2
  · by_cases hb : X.b = true
    · simpa [single,hf,hx,hb] using g.offer w
    have hb' : X.b = false := by cases hz : X.b <;> simp_all
    have hl := h.left hs hb'
    have hi := h.bi
    have hh := up.both
    have he : Y.t = 2 := by omega
    simp only [single,hf,hx,hb',offer,hy,he,reduced,base]
    split_ifs <;> omega
  have hb : X.b = true := by
    cases he : X.b
    · exact (hx (h.ft he)).elim
    rfl
  have hp := h.both hs hb
  have hp' : Y.p = 1 := by have := up.full; omega
  obtain ⟨h₉,h₁₀⟩ := base_large h g up hp hm
  by_cases hzero : Y.t = 0
  · have hb' : Y.b = true := by
      cases he : Y.b
      · have := g.ft he; omega
      rfl
    have hw' : w = true := by
      cases he : w
      · have := hz he; omega
      rfl
    have hh := g.right hy hb'
    have hj : Y.j = 1 := by omega
    have ht' : X.t = 0 := by omega
    simp [single,hf,ht',hw',offer,hy,hb',hzero,hp',hj]
  have he : Y.offer w = Y.base := by
    cases hb' : Y.b
    · have hh := g.ft hb'
      have hn : w = false := by
        cases hw' : w
        · rfl
        have := hw hw'
        omega
      simp [offer,hy,hb',hn]
    simp [offer,hy,hb',hzero]
  rw [he,single,if_pos hf,if_neg hx]
  split_ifs <;> omega

lemma joint_le (h : X.Good) (g : Y.Good) (up : X.Above Y)
    (hy : Y.a = false) (hz : Y.b = false) (w : Bool) :
    X.joint w ≤ Y.bonus w := by
  by_cases he : X.flag ∧ X.flip.flag ∧ w = true
  · have hb : X.b = true := h.reversed.active he.2.1
    have hp := h.both (h.active he.1) hb
    have hp' : Y.p = 1 := by have := up.full; have := g.bp; omega
    have h₁ := h.bo
    have h₂ := h.bi
    have h₃ := h.bj
    have h₄ := up.copy
    have h₅ := g.bi
    have h₆ := g.bj
    rw [joint,if_pos he,bonus,if_pos ⟨hy,hz,he.2.2,hp'⟩]
    unfold marked
    split_ifs <;> omega
  rw [joint,if_neg he]
  exact g.bonus _

end Cell
end FranklLink.Arc
#print axioms FranklLink.Arc.Cell.single_le
#print axioms FranklLink.Arc.Cell.joint_le

/-
# Center masks of an exterior trace

These data satisfy the inequalities used by the numerical payment rule.
In particular, filling leaf sets can only increase the trace. Closure
under union relates its masks to those of the larger trace.
-/

namespace FranklLink.Arc
open Finset UnionClosed
variable {α : Type*} [DecidableEq α]
variable {F E C : Finset (Finset α)} {x u v i : α}
variable {L K U V Q R : Finset α}

def occ (C : Finset (Finset α)) (U : Finset α) : ℤ := if U ∈ C then 1 else 0
def bit (i : α) (U : Finset α) : ℤ := if i ∈ U then 1 else 0
def Pick.num (b : Pick F x u L) (U : Finset α) := bit b.a U + bit b.b U

lemma occ_le (h : U ∈ C → V ∈ C) : occ C U ≤ occ C V := by
  unfold occ
  split_ifs <;> first | omega | grind

lemma occ_bound (C : Finset (Finset α)) (U : Finset α) : 0 ≤ occ C U ∧ occ C U ≤ 1 := by
  unfold occ; split <;> omega

lemma Pick.bound (b : Pick F x u L) (U : Finset α) : 0 ≤ b.num U ∧ b.num U ≤ 2 := by
  unfold num bit; split_ifs <;> omega

lemma Pick.full (b : Pick F x u L) (hs : L ⊆ Q) : b.num Q = 2 := by
  norm_num [num,bit,hs b.ha,hs b.hb]

namespace Plan
variable (p : Plan F x E u v L K)

def data (Q : Finset α) : Cell :=
  let A := rows F x
  ⟨occ A Q,occ A (insert u Q),occ A (insert v Q),occ A (cap u v Q),
    decide (¬ L ⊆ Q),decide (¬ K ⊆ Q),p.fst.num Q,p.snd.num Q⟩

def remote : Bool := decide (p.snd.a ∉ L ∧ p.snd.b ∉ L)

lemma flipped (Q : Finset α) : p.rev.data Q = (p.data Q).flip := by
  simp only [data,Cell.flip,rev,cap_rev u v]

include p in
lemma add_one (hq : Q ∈ cells F x u v) (hl : ¬ L ⊆ Q) (hk : K ⊆ Q) :
    occ (rows F x) Q ≤ occ (rows F x) (insert u Q) ∧
    occ (rows F x) (insert v Q) ≤ occ (rows F x) (cap u v Q) := by
  obtain ⟨hu,_⟩ := plain hq
  refine ⟨occ_le (fun hh => p.center hh hu hl hk),occ_le ?_⟩
  intro hh
  have hl' : ¬ L ⊆ insert v Q := by
    intro hs
    apply hl
    intro i hi
    exact (mem_insert.mp (hs hi)).resolve_left (fun he => p.g.left.2 (he ▸ hi))
  exact p.center hh (by simp [p.g.ne,hu]) hl' (hk.trans (subset_insert _ _))

lemma valid (hq : Q ∈ cells F x u v) : (p.data Q).Good := by
  refine ⟨occ_bound _ _,occ_bound _ _,occ_bound _ _,occ_bound _ _,p.fst.bound Q,p.snd.bound Q,
    ?_,?_,?_,?_,?_⟩
  · simp only [data,decide_eq_false_iff_not,not_not]
    exact p.fst.full
  · simp only [data,decide_eq_false_iff_not,not_not]
    exact p.snd.full
  · simp only [data,decide_eq_true_eq,decide_eq_false_iff_not,not_not]
    exact p.add_one hq
  · simp only [data,decide_eq_true_eq,decide_eq_false_iff_not,not_not]
    intro hl hk
    have hq' : Q ∈ cells F x v u := by rwa [cells_rev]
    have he := p.rev.add_one hq' hk hl
    rwa [cap_rev u v] at he
  simp only [data,decide_eq_true_eq]
  intro hl hk
  exact if_pos (p.both hq hl hk)

lemma grows (hr : R ∈ cells F x u v) (hs : Q ⊆ R) : (p.data Q).Above (p.data R) := by
  obtain ⟨W,hw,hwe⟩ := mem_image.mp hr
  obtain ⟨h₁,h₂⟩ := plain (show R ∈ cells F x u v from mem_image.mpr ⟨W,hw,hwe⟩)
  have hc := (cut_eq h₁ h₂ _).mp hwe
  unfold cap at hc
  constructor
  · apply occ_le
    intro hh
    have hj := p.join hh hw
    have he : cap u v Q ∪ W = cap u v R := by ext; unfold cap; grind
    rwa [he] at hj
  · intro ho
    have ht : R ∈ rows F x := by simpa [data,occ] using ho
    constructor
    · apply occ_le
      intro hh
      have hj := p.join hh ht
      rw [show insert u Q ∪ R = insert u R by ext; grind] at hj
      exact hj
    apply occ_le
    intro hh
    have hj := p.join hh ht
    rw [show insert v Q ∪ R = insert v R by ext; grind] at hj
    exact hj
  intro hi
  have ht : insert u Q ∈ rows F x := by simpa [data,occ] using hi
  apply occ_le
  intro hh
  have hj := p.join ht hh
  rw [show insert u Q ∪ insert v R = cap u v R by ext; unfold cap; grind] at hj
  exact hj

lemma flag_iff (hq : Q ∈ cells F x u v) :
    (p.data Q).flag ↔ p.fst.a ∉ Q ∧ p.fst.b ∉ Q ∧
      ∃ U ∈ rows F x, cut u v U = Q ∧ u ∉ U := by
  rw [missing p.g.ne hq]
  simp only [Cell.flag,data,Pick.num,occ,bit]
  split_ifs <;> simp_all

end Plan
end FranklLink.Arc
#print axioms FranklLink.Arc.Plan.valid
#print axioms FranklLink.Arc.Plan.grows

/-
# Filling one leaf set and filling both

For a flagged cell, the trace on the corresponding leaf set is fixed.
Filling it is therefore injective on flagged cells, as is filling both
leaf sets on the doubly flagged cells.
-/

namespace FranklLink.Arc
open Finset UnionClosed
variable {α : Type*} [DecidableEq α]
variable {F E C : Finset (Finset α)} {x u v i : α}
variable {L K U V Q R : Finset α}

namespace Plan
variable (p : Plan F x E u v L K)

lemma cut_marks (hu : U ∈ rows F x) (he : cut u v U = Q)
    (hn : u ∉ U) (hf : (p.data Q).flag) :
    U ∈ avoid2 ((rows F x).filter (u ∉ ·)) p.fst.a p.fst.b := by
  have hq : Q ∈ cells F x u v := mem_image.mpr ⟨U,hu,he⟩
  obtain ⟨ha,hb,_⟩ := (p.flag_iff hq).mp hf
  rw [← he] at ha hb
  have h₁ := p.fst.ha
  have h₂ := p.fst.hb
  have h₃ := p.g.left
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨hu,hn⟩,?_⟩
  unfold cut at ha hb
  grind

lemma trace_sub (hq : Q ∈ cells F x u v) (hr : R ∈ cells F x u v)
    (hf : (p.data Q).flag) (hg : (p.data R).flag) : Q ∩ L ⊆ R := by
  obtain ⟨_,_,U,hu,he,hnu⟩ := (p.flag_iff hq).mp hf
  obtain ⟨_,_,V,hv,he',hnv⟩ := (p.flag_iff hr).mp hg
  have hh := p.fst.fixed _ (p.cut_marks hu he hnu hf) _ (p.cut_marks hv he' hnv hg)
  rw [← he,← he']
  intro d hd
  obtain ⟨hdq,hdl⟩ := mem_inter.mp hd
  exact mem_sdiff.mpr ⟨hh (mem_inter.mpr ⟨(mem_sdiff.mp hdq).1,hdl⟩), (mem_sdiff.mp hdq).2⟩

lemma reverse_flag (hf : (p.data Q).flip.flag) : (p.rev.data Q).flag :=
  (p.flipped _).symm ▸ hf

lemma trace_union (hq : Q ∈ cells F x u v) (hr : R ∈ cells F x u v)
    (hf : (p.data Q).flag ∧ (p.data Q).flip.flag)
    (hg : (p.data R).flag ∧ (p.data R).flip.flag) : Q ∩ (L ∪ K) ⊆ R := by
  have hd : Q ∩ L ⊆ R := p.trace_sub hq hr hf.1 hg.1
  have he : Q ∩ K ⊆ R := p.rev.trace_sub (by rwa [cells_rev]) (by rwa [cells_rev])
    (p.reverse_flag hf.2) (p.reverse_flag hg.2)
  intro d hm
  obtain ⟨hdq,hdlk⟩ := mem_inter.mp hm
  exact (mem_union.mp hdlk).elim
    (fun hl => hd (mem_inter.mpr ⟨hdq,hl⟩)) (fun hk => he (mem_inter.mpr ⟨hdq,hk⟩))

lemma enlarge (hq : Q ∈ cells F x u v) (hf : (p.data Q).flag) :
    Q ∪ L ∈ cells F x u v ∧ 0 < (p.data (Q ∪ L)).o + (p.data (Q ∪ L)).j := by
  obtain ⟨_,_,U,hu,he,hnu⟩ := (p.flag_iff hq).mp hf
  obtain ⟨V,hv,he',hnv⟩ := p.fill hu hnu
  rw [he] at he'
  have hr : Q ∪ L ∈ cells F x u v := mem_image.mpr ⟨V,hv,he'⟩
  have hm := (missing p.g.ne hr).mp ⟨V,hv,he',hnv⟩
  refine ⟨hr,?_⟩
  simp only [data,occ]
  split_ifs <;> first | omega | tauto

lemma together (hq : Q ∈ cells F x u v) (hf : (p.data Q).flag ∧ (p.data Q).flip.flag) :
    Q ∪ (L ∪ K) ∈ cells F x u v := by
  have h₁ := (p.enlarge hq hf.1).1
  have h₂ := (p.rev.enlarge (by rwa [cells_rev]) (p.reverse_flag hf.2)).1
  rw [cells_rev] at h₂
  obtain ⟨U,hu,he⟩ := mem_image.mp h₁
  obtain ⟨V,hv,he'⟩ := mem_image.mp h₂
  refine mem_image.mpr ⟨U ∪ V,p.join hu hv,?_⟩
  rw [show cut u v (U ∪ V) = cut u v U ∪ cut u v V by ext; unfold cut; grind,he,he']
  ext
  grind

lemma single_bound (hq : Q ∈ cells F x u v) (hf : (p.data Q).flag) :
    (p.data Q).single p.remote ≤ (p.data (Q ∪ L)).offer p.remote := by
  obtain ⟨hr,hm⟩ := p.enlarge hq hf
  apply Cell.single_le (p.valid hq) (p.valid hr) (p.grows hr subset_union_left)
    hf _ hm
  · simp only [data,Pick.num,bit,mem_union]
    split_ifs <;> first | omega | tauto
  · simp only [remote,decide_eq_true_eq,data,Pick.num,bit,mem_union]
    rintro ⟨ha,hb⟩
    simp [ha,hb]
  · simp only [remote,decide_eq_false_iff_not,data,Pick.num,bit,mem_union]
    intro hn
    split_ifs <;> first | omega | tauto
  simp [data,subset_union_right]

lemma double_bound (hq : Q ∈ cells F x u v)
    (hf : (p.data Q).flag ∧ (p.data Q).flip.flag) :
    (p.data Q).joint p.remote ≤ (p.data (Q ∪ (L ∪ K))).bonus p.remote := by
  have hr := p.together hq hf
  apply Cell.joint_le (p.valid hq) (p.valid hr) (p.grows hr subset_union_left)
  · simp [data,show L ⊆ Q ∪ (L ∪ K) from subset_union_left.trans subset_union_right]
  · simp [data,show K ⊆ Q ∪ (L ∪ K) from subset_union_right.trans subset_union_right]

end Plan
end FranklLink.Arc
#print axioms FranklLink.Arc.Plan.single_bound
#print axioms FranklLink.Arc.Plan.double_bound

/-
# Summing over traces

Each kind of demand is bounded by its own offer under an injective map.
Subtract these four payments from the local inequality to obtain a
nonnegative total score.
-/

namespace FranklLink.Arc
open Finset UnionClosed
variable {α : Type*} [DecidableEq α]
variable {F E C : Finset (Finset α)} {x u v i : α}
variable {L K U V Q R : Finset α}

lemma collect (A : Finset (Finset α)) (P : Finset α → Prop) [DecidablePred P]
    (S : Finset α) (f g : Finset α → ℤ)
    (hz : ∀ Q ∈ A, ¬ P Q → f Q = 0)
    (hn : ∀ R ∈ A, 0 ≤ g R)
    (hh : ∀ Q ∈ A, P Q → Q ∪ S ∈ A)
    (hs : ∀ Q ∈ A, ∀ R ∈ A, P Q → P R → Q ∩ S ⊆ R)
    (hb : ∀ Q ∈ A, P Q → f Q ≤ g (Q ∪ S)) :
    (∑ Q ∈ A, f Q) ≤ ∑ R ∈ A, g R := by
  let B := A.filter P
  let m := fun Q : Finset α => Q ∪ S
  have hi : Set.InjOn m ↑B := by
    intro Q hq R hr he
    obtain ⟨hq',hp⟩ := mem_filter.mp hq
    obtain ⟨hr',hp'⟩ := mem_filter.mp hr
    have h₁ := hs _ hq' _ hr' hp hp'
    have h₂ := hs _ hr' _ hq' hp' hp
    change Q ∪ S = R ∪ S at he
    ext i
    have ht := congrArg (fun U : Finset α => i ∈ U) he
    grind
  have hm : B.image m ⊆ A := by
    intro R hr
    obtain ⟨Q,hq,rfl⟩ := mem_image.mp hr
    exact hh Q (mem_filter.mp hq).1 (mem_filter.mp hq).2
  calc
    _ = ∑ Q ∈ B, f Q := by
      symm
      apply sum_subset (filter_subset _ _)
      intro Q hq hn'
      exact hz Q hq fun hp => hn' (mem_filter.mpr ⟨hq,hp⟩)
    _ ≤ ∑ Q ∈ B, g (m Q) :=
      sum_le_sum fun Q hq => hb _ (mem_filter.mp hq).1 (mem_filter.mp hq).2
    _ = ∑ R ∈ B.image m, g R := (sum_image hi).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hm (fun R hr _ => hn R hr)

namespace Plan
variable (p : Plan F x E u v L K)

lemma pay_single :
    (∑ Q ∈ cells F x u v, (p.data Q).single p.remote)
    ≤ ∑ Q ∈ cells F x u v, (p.data Q).offer p.remote := by
  apply collect _ (fun Q => (p.data Q).flag) L
  · intro Q _ hn
    simp [Cell.single,hn]
  · exact fun _ hq => (p.valid hq).offer _
  · exact fun _ hq hf => (p.enlarge hq hf).1
  · exact fun _ hq _ hr => p.trace_sub hq hr
  exact fun _ hq => p.single_bound hq

lemma pay_joint :
    (∑ Q ∈ cells F x u v, (p.data Q).joint p.remote)
    ≤ ∑ Q ∈ cells F x u v, (p.data Q).bonus p.remote := by
  apply collect _ (fun Q => (p.data Q).flag ∧ (p.data Q).flip.flag) (L ∪ K)
  · intro Q _ hn
    unfold Cell.joint
    split_ifs <;> tauto
  · exact fun _ hq => (p.valid hq).bonus _
  · exact fun _ hq => p.together hq
  · exact fun _ hq _ hr => p.trace_union hq hr
  exact fun _ hq => p.double_bound hq

lemma pay_net : (∑ Q ∈ cells F x u v, (p.data Q).net p.remote) ≤ 0 := by
  simp only [Cell.net,sum_sub_distrib,sum_add_distrib]
  have h₁ := p.pay_single
  have h₂ := p.pay_joint
  omega

lemma total_cells : 0 ≤ ∑ Q ∈ cells F x u v, (p.data Q).score := by
  have he (Q) (hq : Q ∈ cells F x u v) :
      0 ≤ (p.data Q).score + (p.data Q).net p.remote + (p.rev.data Q).net p.rev.remote := by
    rw [p.flipped]
    exact Cell.local_bound (p.valid hq) _ _
  have ht := sum_nonneg he
  rw [sum_add_distrib,sum_add_distrib] at ht
  have h₁ := p.pay_net
  have h₂ := p.rev.pay_net
  rw [cells_rev] at h₂
  omega

end Plan
end FranklLink.Arc
#print axioms FranklLink.Arc.Plan.total_cells

/-
# The four edge prizes

For every trace the cell score is precisely the sum of the four
selected pair prizes over its rows. These same prizes have nonnegative
total on the rows avoiding the pivot.
-/

namespace FranklLink.Arc
open Finset UnionClosed
variable {α : Type*} [DecidableEq α]
variable {F E C : Finset (Finset α)} {x u v i : α}
variable {L K U V Q R : Finset α}

lemma four_sum {A B D G : Finset α} (h₁ : A ≠ B) (h₂ : A ≠ D) (h₃ : A ≠ G)
    (h₄ : B ≠ D) (h₅ : B ≠ G) (h₆ : D ≠ G) (f : Finset α → ℤ) :
    (∑ U ∈ ({A,B,D,G} : Finset (Finset α)).filter (· ∈ C), f U) =
    occ C A * f A + occ C B * f B + occ C D * f D + occ C G * f G := by
  rw [sum_filter,sum_insert (by simp [h₁,h₂,h₃]),sum_insert (by simp [h₄,h₅]),
    sum_insert (by simp [h₆]),sum_singleton]
  simp [occ,ite_mul,add_assoc]

namespace Plan
variable (p : Plan F x E u v L K)

def gain (U : Finset α) :=
  prize {u,p.fst.a} U + prize {u,p.fst.b} U +
    (prize {v,p.snd.a} U + prize {v,p.snd.b} U)

lemma gain_at (he : cut u v U = Q) :
    p.gain U = p.fst.num Q + p.snd.num Q - 4 + 2*bit u U + 2*bit v U := by
  have hh (i : α) (hi : i ∈ L ∨ i ∈ K) : bit i U = bit i Q := by
    have h₁ := p.g.left
    have h₂ := p.g.right
    have hn : i ≠ u ∧ i ≠ v := by grind
    rw [← he]
    simp [cut,bit,hn.1,hn.2]
  rw [Pick.num,Pick.num,← hh _ (Or.inl p.fst.ha),← hh _ (Or.inl p.fst.hb),
    ← hh _ (Or.inr p.snd.ha),← hh _ (Or.inr p.snd.hb)]
  simp only [gain,prize_pair,bit]
  ring

lemma score_cell (hq : Q ∈ cells F x u v) :
    (∑ U ∈ (rows F x).filter (cut u v · = Q), p.gain U) = (p.data Q).score := by
  obtain ⟨hu,hv⟩ := plain hq
  have h₀ := p.g.ne
  have hm : (rows F x).filter (cut u v · = Q) =
      ({Q,insert u Q,insert v Q,cap u v Q} : Finset (Finset α)).filter (· ∈ rows F x) := by
    ext U
    simp only [mem_filter,cut_eq hu hv,mem_insert,mem_singleton]
    tauto
  have ha : Q ≠ insert u Q := by grind
  have hb : Q ≠ insert v Q := by grind
  have hc : Q ≠ cap u v Q := by unfold cap; grind
  have hd : insert u Q ≠ insert v Q := by grind
  have he : insert u Q ≠ cap u v Q := by
    intro heq
    have : v ∈ insert u Q := heq.symm ▸ (show v ∈ cap u v Q by simp [cap])
    exact hv ((mem_insert.mp this).resolve_left (Ne.symm h₀))
  have hf : insert v Q ≠ cap u v Q := by unfold cap; grind
  rw [hm,four_sum ha hb hc hd he hf]
  rw [p.gain_at ((cut_eq hu hv Q).mpr (Or.inl rfl)),
    p.gain_at ((cut_eq hu hv (insert u Q)).mpr (Or.inr (Or.inl rfl))),
    p.gain_at ((cut_eq hu hv (insert v Q)).mpr (Or.inr (Or.inr (Or.inl rfl)))),
    p.gain_at ((cut_eq hu hv (cap u v Q)).mpr (Or.inr (Or.inr (Or.inr rfl))))]
  simp [data,Cell.score,Cell.marked,bit,cap,hu,hv,h₀,Ne.symm h₀]
  ring

lemma through : 0 ≤ ∑ U ∈ rows F x, p.gain U := by
  have hm : ∀ U ∈ rows F x, cut u v U ∈ cells F x u v := fun _ hu => mem_image_of_mem _ hu
  rw [← sum_fiberwise_of_maps_to hm]
  exact p.total_cells.trans_eq (sum_congr rfl fun _ hq => (p.score_cell hq).symm)

lemma total : 0 ≤ ∑ U ∈ F, p.gain U := by
  have hp (e) (he : e ∈ E) : 0 ≤ ∑ U ∈ F.filter (x ∉ ·), prize e U :=
    p.g.complete.other p.g.pair p.uc he (p.g.hit _ he)
  rw [← sum_filter_add_sum_filter_not F (x ∈ ·)]
  apply add_nonneg p.through
  simp only [gain,sum_add_distrib]
  exact add_nonneg (add_nonneg (hp _ (p.g.edges _ p.fst.ha)) (hp _ (p.g.edges _ p.fst.hb)))
    (add_nonneg (hp _ (p.g.edges' _ p.snd.ha)) (hp _ (p.g.edges' _ p.snd.hb)))

end Plan

theorem Stars.half (s : Stars F x E u v L K) (h : BreadthThree F) (uc : IsUnionClosed F) :
    ∃ i : α, (1 / 2 : ℚ) * #F ≤ #{X ∈ F | i ∈ X} := by
  by_contra! hr
  have rare (i : α) : 2 * #{U ∈ F | i ∈ U} < #F := by
    have hi : (2 : ℚ) * #{U ∈ F | i ∈ U} < #F := by linarith only [hr i]
    exact_mod_cast hi
  obtain ⟨f⟩ := s.select h
  obtain ⟨g⟩ := s.reverse.select h
  let p : Plan F x E u v L K := ⟨s,h,uc,f,g⟩
  have h₁ := p.total
  simp only [Plan.gain,prize_pair,sum_sub_distrib,sum_add_distrib,← sum_filter,sum_const,
    nsmul_eq_mul,mul_one] at h₁
  have ha := rare p.fst.a
  have hb := rare p.fst.b
  have hc := rare p.snd.a
  have hd := rare p.snd.b
  have hu := rare u
  have hv := rare v
  omega

end FranklLink.Arc
#print axioms FranklLink.Arc.Plan.total
#print axioms FranklLink.Arc.Stars.half

/-
# Pair transversals meeting one of two centers

A vertex cover of size two suffices, including the case when the two
centers share an edge, have common neighbors, or together have both.
-/

namespace FranklLink.Arc
open Finset UnionClosed
variable {α : Type*} [DecidableEq α]
variable {F E C : Finset (Finset α)} {x u v i : α}
variable {L K U V Q R : Finset α}

def neighbors (E : Finset (Finset α)) (u : α) :=
  (E.biUnion id).filter fun i => {u,i} ∈ E

lemma peel {e : Finset α} (he : #e = 2) (hu : u ∈ e) :
    ∃ i, i ≠ u ∧ e = {u,i} := by
  obtain ⟨a,b,hn,rfl⟩ := card_eq_two.mp he
  rcases mem_insert.mp hu with rfl | hb
  · exact ⟨b,hn.symm,rfl⟩
  obtain rfl := mem_singleton.mp hb
  exact ⟨a,hn,pair_comm a u⟩

lemma nb {e : Finset α} (he : e ∈ E) (hu : e = {u,i}) : i ∈ neighbors E u :=
  mem_filter.mpr ⟨mem_biUnion.mpr ⟨e,he,by simp [hu]⟩,hu ▸ he⟩

lemma away (hp : ∀ e ∈ E, #e = 2) (u : α) : u ∉ neighbors E u := by
  intro hu
  have hh := hp _ (mem_filter.mp hu).2
  simp at hh

lemma hub (hn : E.Nonempty) (hp : ∀ e ∈ E, #e = 2) (hc : Complete F x E)
    (ht : ∀ e ∈ E, Covers F x e) (hi : ∀ e ∈ E, u ∈ e) : Star F x u (neighbors E u) := by
  obtain ⟨e,he⟩ := hn
  obtain ⟨i,_,hh⟩ := peel (hp _ he) (hi _ he)
  refine ⟨⟨i,nb he hh⟩,away hp _,fun _ h => ht _ (mem_filter.mp h).2,?_⟩
  intro S hs hS
  have hm := hc S hs hS
  obtain ⟨j,_,heq⟩ := peel (hp _ hm) (hi _ hm)
  exact mem_image.mpr ⟨j,nb hm heq,heq.symm⟩

lemma nb_ne (hp : ∀ e ∈ E, #e = 2) (cover : ∀ e ∈ E, u ∈ e ∨ v ∈ e)
    (hv : ¬ ∀ e ∈ E, v ∈ e) : ((neighbors E u).erase v).Nonempty := by
  push Not at hv
  obtain ⟨e,he,hvn⟩ := hv
  obtain ⟨i,_,hi⟩ := peel (hp _ he) ((cover _ he).resolve_right hvn)
  exact ⟨i,mem_erase.mpr ⟨by grind,nb he hi⟩⟩

/-- The half bound for every breadth-three family whose nonempty x-free
rows have a nonempty link of pair transversals covered by two points. -/
theorem cover_two_half (uc : IsUnionClosed F) (h : BreadthThree F)
    (hn : E.Nonempty) (hp : ∀ e ∈ E, #e = 2) (hc : Complete F x E)
    (ht : ∀ e ∈ E, Covers F x e) (cover : ∀ e ∈ E, u ∈ e ∨ v ∈ e) :
    ∃ i : α, (1 / 2 : ℚ) * #F ≤ #{X ∈ F | i ∈ X} := by
  by_cases hu : ∀ e ∈ E, u ∈ e
  · exact star_half uc h (hub hn hp hc ht hu)
  by_cases hv : ∀ e ∈ E, v ∈ e
  · exact star_half uc h (hub hn hp hc ht hv)
  have ne : u ≠ v := by
    intro he
    subst v
    exact hu (fun e he => (cover e he).elim id id)
  have s : Stars F x E u v ((neighbors E u).erase v) ((neighbors E v).erase u) := by
    refine ⟨ne,nb_ne hp cover hv,nb_ne hp (fun e he => (cover e he).symm) hu,
      ⟨fun hh => away hp _ (mem_erase.mp hh).2,notMem_erase _ _⟩,
      ⟨fun hh => away hp _ (mem_erase.mp hh).2,notMem_erase _ _⟩,
      hc,hp,ht,fun _ hh => (mem_filter.mp (mem_erase.mp hh).2).2,
      fun _ hh => (mem_filter.mp (mem_erase.mp hh).2).2,?_⟩
    intro e he
    rcases cover e he with he' | he'
    · obtain ⟨i,_,hi⟩ := peel (hp _ he) he'
      by_cases hh : i = v
      · exact Or.inr (Or.inr (hh ▸ hi))
      exact Or.inl ⟨i,mem_erase.mpr ⟨hh,nb he hi⟩,hi⟩
    obtain ⟨i,_,hi⟩ := peel (hp _ he) he'
    by_cases hh : i = u
    · subst i
      exact Or.inr (Or.inr (hi.trans (pair_comm _ _)))
    exact Or.inr (Or.inl ⟨i,mem_erase.mpr ⟨hh,nb he hi⟩,hi⟩)
  exact s.half h uc

end FranklLink.Arc
#print axioms FranklLink.Arc.cover_two_half
