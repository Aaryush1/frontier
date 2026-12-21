import FormalConjectures.Wikipedia.UnionClosed

/-!
# Frankl's conjecture from pair transversals

Author: OpenAI GPT-6, December 2026.

The results FranklLink.half, FranklLink.star_half and
FranklLink.bip_half impose no bound on the
support size, row count, sizes of the rows or number of pairs.
FranklLink.Complete.realize does not require disjoint pairs.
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
# Complete bipartite links

A row through x which misses a point in each part can be extended by
filling either part. For each fixed point in one part, the opposite
part admits a pair of leaves with the common-trace property.
-/

namespace FranklLink
open Finset UnionClosed
variable {α : Type*} [DecidableEq α]
variable {F C : Finset (Finset α)} {x t a : α} {U V H L : Finset α}

def bip (H L : Finset α) : Finset (Finset α) := H.biUnion fun i => L.image fun j => {i,j}

structure Bip (F : Finset (Finset α)) (x : α) (H L : Finset α) : Prop where
  left : H.Nonempty
  right : L.Nonempty
  apart : Disjoint H L
  hit : ∀ i ∈ H, ∀ j ∈ L, Covers F x {i,j}
  complete : Complete F x (bip H L)

def through (F : Finset (Finset α)) (x : α) := F.filter (x ∈ ·)

lemma Bip.swap (b : Bip F x H L) : Bip F x L H := by
  refine ⟨b.right,b.left,b.apart.symm,?_,?_⟩
  · intro j hj i hi
    rw [show ({j,i} : Finset α) = {i,j} by ext; grind]
    exact b.hit _ hi _ hj
  intro P hp hc
  obtain ⟨i,hi,hp'⟩ := mem_biUnion.mp (b.complete _ hp hc)
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hp'
  exact mem_biUnion.mpr ⟨j,hj,mem_image.mpr ⟨i,hi,by ext; grind⟩⟩

lemma Bip.fill (b : Bip F x H L) (h : BreadthThree F) (uc : IsUnionClosed F)
    (hu : U ∈ through F x) (ha : a ∈ L) (hna : a ∉ U) :
    U ∪ H ∈ through F x := by
  obtain ⟨huf,hx⟩ := mem_filter.mp hu
  obtain ⟨W,hw,hn,hxn,hs⟩ := b.complete.realize (V := H) h huf hx (by
    intro e he _
    obtain ⟨i,hi,he'⟩ := mem_biUnion.mp he
    obtain ⟨j,_,rfl⟩ := mem_image.mp he'
    exact ⟨i,by simp [hi]⟩)
  have hna' : a ∉ W := fun h' => (mem_union.mp (hs h')).elim hna
    (fun ha' => disjoint_left.mp b.apart ha' ha)
  have ht : H ⊆ W := by
    intro i hi
    obtain ⟨j,hj⟩ := b.hit _ hi _ ha _ hw hn hxn
    grind
  have he : U ∪ H = U ∪ W :=
    Subset.antisymm (union_subset_union_right ht) (union_subset subset_union_left hs)
  exact mem_filter.mpr ⟨he.symm ▸ uc _ huf _ hw,mem_union_left _ hx⟩

lemma Bip.other (b : Bip F x H L) (uc : IsUnionClosed F)
    (ht : t ∈ H) (ha : a ∈ L) :
    0 ≤ ∑ U ∈ F.filter (x ∉ ·), prize {t,a} U := by
  have he : {t,a} ∈ bip H L := mem_biUnion.mpr
    ⟨t,ht,mem_image.mpr ⟨a,ha,rfl⟩⟩
  apply b.complete.other _ uc he (b.hit t ht a ha)
  intro e he'
  obtain ⟨i,hi,he''⟩ := mem_biUnion.mp he'
  obtain ⟨j,hj,rfl⟩ := mem_image.mp he''
  have hn : i ≠ j := fun h' => disjoint_left.mp b.apart hi (h'.symm ▸ hj)
  simp [hn]

structure Choice (C : Finset (Finset α)) (H L : Finset α) (t : α) where
  ht : t ∈ H
  a : α
  b : α
  ha : a ∈ L
  hb : b ∈ L
  uniform : Uniform (C.filter (t ∉ ·)) L a b
  apart : Disjoint H L

lemma Bip.select (b : Bip F x H L) (h : BreadthThree F) (uc : IsUnionClosed F)
    (ht : t ∈ H) : Nonempty (Choice (through F x) H L t) := by
  let A := (through F x).filter (t ∉ ·)
  have hs : A ⊆ F := (filter_subset _ _).trans (filter_subset _ _)
  have gate : ∀ U ∈ A, ∀ d ∈ L, d ∉ U → ∃ W ∈ F, t ∈ W ∧ W ∩ L ⊆ U := by
    intro U hu d hd hdn
    have he := b.fill h uc (mem_filter.mp hu).1 hd hdn
    refine ⟨U ∪ H,(mem_filter.mp he).1,mem_union_right _ ht,?_⟩
    intro i hi
    obtain ⟨hi',hil⟩ := mem_inter.mp hi
    exact (mem_union.mp hi').resolve_right fun hih => disjoint_left.mp b.apart hih hil
  obtain ⟨a,ha,c,hc,hp⟩ := h.uniform b.right hs
    (fun _ hu => (mem_filter.mp hu).2) gate
  exact ⟨⟨ht,a,c,ha,hc,hp,b.apart⟩⟩

end FranklLink
#print axioms FranklLink.Bip.fill
#print axioms FranklLink.Bip.select

/-
# Exceptional classes

Rows are in the same class when they agree off H. For each choice of
a pair of leaves, a class is exceptional if one row misses the two
leaves and the corresponding center. The trace on L is then determined.
Filling L injects these classes, as rows, into the rows containing L.
-/

namespace FranklLink
open Finset UnionClosed
variable {α : Type*} [DecidableEq α]
variable {F C : Finset (Finset α)} {x t i : α} {U V H L : Finset α}

def mark (t : α) (U : Finset α) : ℤ := if t ∈ U then 1 else 0

def mass (H U : Finset α) : ℤ := #(H ∩ U)

lemma mass_nn (H U : Finset α) : 0 ≤ mass H U := Int.natCast_nonneg _

lemma same_trace (hd : Disjoint H L) (he : U ∪ H = V ∪ H) (hi : i ∈ L) :
    i ∈ U ↔ i ∈ V := by
  have hh : i ∉ H := fun hw => disjoint_left.mp hd hw hi
  have ht : i ∈ U ∪ H ↔ i ∈ V ∪ H := he ▸ Iff.rfl
  simpa [hh] using ht

namespace Choice
variable (p : Choice C H L t)

def leaves (U : Finset α) : ℤ := mark p.a U + mark p.b U

def exceptional (U : Finset α) : Prop :=
  ∃ W ∈ C, t ∉ W ∧ W ∪ H = U ∪ H ∧ p.a ∉ W ∧ p.b ∉ W

instance exceptionalDec (U : Finset α) : Decidable (p.exceptional U) := by
  unfold exceptional
  infer_instance

def flag (U : Finset α) : ℤ := if p.exceptional U then 1 else 0

lemma flag_cases (U : Finset α) : p.flag U = 0 ∨ p.flag U = 1 := by
  unfold flag
  split <;> simp

lemma leaves_nn (U : Finset α) : 0 ≤ p.leaves U := by
  unfold leaves mark
  split_ifs <;> decide

lemma flagged (he : p.exceptional U) : p.a ∉ U ∧ p.b ∉ U := by
  obtain ⟨W,_,_,hw,ha,hb⟩ := he
  exact ⟨fun ha' => ha ((same_trace p.apart hw p.ha).mpr ha'),
    fun hb' => hb ((same_trace p.apart hw p.hb).mpr hb')⟩

lemma avoids (hu : U ∈ C) (ht : t ∉ U) : 1 ≤ p.leaves U + p.flag U := by
  by_cases he : p.exceptional U
  · have hnn := p.leaves_nn U
    rw [flag,if_pos he]
    omega
  have hh : p.a ∈ U ∨ p.b ∈ U := by
    by_contra! hn
    exact he ⟨U,hu,ht,rfl,hn⟩
  rw [flag,if_neg he]
  unfold leaves mark
  rcases hh with hp | hp <;> split_ifs <;> first | contradiction | decide

lemma stable (he : U ∪ H = V ∪ H) :
    p.leaves U = p.leaves V ∧ p.flag U = p.flag V := by
  have ha := same_trace p.apart he p.ha
  have hb := same_trace p.apart he p.hb
  have hh : p.exceptional U ↔ p.exceptional V := by simp only [exceptional,he]
  simp only [leaves,mark,ha,hb,flag,hh,and_self]

lemma full (hs : L ⊆ U) : p.leaves U = 2 ∧ p.flag U = 0 := by
  have hn : ¬ p.exceptional U := fun he => (p.flagged he).1 (hs p.ha)
  simp [leaves,mark,hs p.ha,hs p.hb,flag,hn]

lemma incl (he : p.exceptional U) (hf : p.exceptional V) : U ∩ L ⊆ V := by
  obtain ⟨W,hw,ht,hew,ha,hb⟩ := he
  obtain ⟨Y,hy,ht',hey,ha',hb'⟩ := hf
  have hu : W ∈ avoid2 (C.filter (t ∉ ·)) p.a p.b :=
    mem_filter.mpr ⟨mem_filter.mpr ⟨hw,ht⟩,ha,hb⟩
  have hv : Y ∈ avoid2 (C.filter (t ∉ ·)) p.a p.b :=
    mem_filter.mpr ⟨mem_filter.mpr ⟨hy,ht'⟩,ha',hb'⟩
  intro i hi
  obtain ⟨hiu,hil⟩ := mem_inter.mp hi
  have hiw := (same_trace p.apart hew hil).mpr hiu
  exact (same_trace p.apart hey hil).mp (p.uniform W hu Y hv (mem_inter.mpr ⟨hiw,hil⟩))

lemma transfer (he : p.exceptional U) (hf : p.exceptional V) (h : U ∪ L = V ∪ L) :
    U ⊆ V := by
  intro i hi
  have hi' : i ∈ V ∪ L := h ▸ mem_union_left _ hi
  exact (mem_union.mp hi').elim id fun hil => p.incl he hf (mem_inter.mpr ⟨hi,hil⟩)

end Choice

lemma Bip.image (b : Bip F x H L) (h : BreadthThree F) (uc : IsUnionClosed F)
    (p : Choice (through F x) H L t) (hu : U ∈ through F x)
    (he : p.exceptional U) : U ∪ L ∈ through F x := by
  by_cases hs : H ⊆ U
  · obtain ⟨W,hw,ht,hew,_⟩ := he
    have hf := b.swap.fill h uc hw p.ht ht
    have hw' : W ⊆ U :=
      (subset_union_left.trans hew.subset).trans (union_subset Subset.rfl hs)
    have heq : U ∪ (W ∪ L) = U ∪ L := by rw [← union_assoc,union_eq_left.mpr hw']
    rw [← heq]
    obtain ⟨hu',hx⟩ := mem_filter.mp hu
    exact mem_filter.mpr ⟨uc _ hu' _ (mem_filter.mp hf).1,mem_union_left _ hx⟩
  obtain ⟨i,hi,hn⟩ := not_subset.mp hs
  exact b.swap.fill h uc hu hi hn

lemma Bip.pay (b : Bip F x H L) (h : BreadthThree F) (uc : IsUnionClosed F)
    (p : Choice (through F x) H L t) :
    (∑ U ∈ through F x, p.flag U * mass H U) ≤
      ∑ U ∈ through F x, if L ⊆ U then mass H U else 0 := by
  simp only [Choice.flag,ite_mul,one_mul,zero_mul,← sum_filter]
  let S := (through F x).filter p.exceptional
  have hin : Set.InjOn (fun U => U ∪ L) ↑S := by
    intro U hu V hv he
    have heu := (mem_filter.mp hu).2
    have hev := (mem_filter.mp hv).2
    exact Subset.antisymm (p.transfer heu hev he) (p.transfer hev heu he.symm)
  have hs : S.image (· ∪ L) ⊆ (through F x).filter (L ⊆ ·) := by
    intro W hw
    obtain ⟨U,hu,rfl⟩ := mem_image.mp hw
    obtain ⟨hu',he⟩ := mem_filter.mp hu
    exact mem_filter.mpr ⟨b.image h uc p hu' he,subset_union_right⟩
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs (fun U _ _ => mass_nn H U))
  rw [sum_image hin]
  apply sum_le_sum
  intro U _
  unfold mass
  exact_mod_cast card_le_card (inter_subset_inter (Subset.rfl : H ⊆ H)
    (subset_union_left : U ⊆ U ∪ L))

end FranklLink
#print axioms FranklLink.Bip.pay

/-
# Two centers

The adjusted row score uses one unit per occupied center to pay for
each exceptional class. Rows containing all leaves have already paid
out that amount for both centers. Every negative row is paid for by
its completion, and at most one row per completion is negative.
-/

namespace FranklLink
open Finset UnionClosed
variable {α : Type*} [DecidableEq α]
variable {F C : Finset (Finset α)} {x u v t : α} {U V H L : Finset α}

lemma mark_cases (t : α) (U : Finset α) : mark t U = 0 ∨ mark t U = 1 := by
  unfold mark
  split <;> simp

lemma mass_eq (he : H = {u,v}) (hn : u ≠ v) (U : Finset α) :
    mass H U = mark u U + mark v U := by
  by_cases hu : u ∈ U <;> by_cases hv : v ∈ U <;>
    simp [mass,he,mark,hu,hv,insert_inter_of_mem,insert_inter_of_notMem,
      singleton_inter_of_mem,singleton_inter_of_notMem,hn]

lemma Choice.lower (p : Choice C H L t) (hu : U ∈ C) :
    1 ≤ mark t U + p.leaves U + p.flag U := by
  by_cases ht : t ∈ U
  · have hl := p.leaves_nn U
    have hf := p.flag_cases U
    rw [mark,if_pos ht]
    omega
  have hh := p.avoids hu ht
  rw [mark,if_neg ht]
  omega

variable (p : Choice C H L u) (q : Choice C H L v)

def adjusted (U : Finset α) : ℤ :=
  if L ⊆ U then 0 else
    2 * mass H U + p.leaves U + q.leaves U - 4 +
      p.flag U * mass H U + q.flag U * mass H U

lemma adjusted.partial (h : adjusted p q U < 0) : ¬ L ⊆ U := by
  intro hs
  simp [adjusted,hs] at h

lemma adjusted.cost (he : H = {u,v}) (hn : u ≠ v)
    (hu : U ∈ C) (h : adjusted p q U < 0) :
    -adjusted p q U ≤ adjusted p q (U ∪ H) := by
  have hs := adjusted.partial p q h
  have hs' : ¬ L ⊆ U ∪ H := by
    intro hi
    apply hs
    intro i hit
    exact (mem_union.mp (hi hit)).resolve_right
      (fun him => disjoint_left.mp p.apart him hit)
  obtain ⟨hp,hp'⟩ := p.stable (show (U ∪ H) ∪ H = U ∪ H by simp)
  obtain ⟨hq,hq'⟩ := q.stable (show (U ∪ H) ∪ H = U ∪ H by simp)
  have hr : mass H (U ∪ H) = 2 := by
    rw [mass_eq he hn]
    simp [mark,he]
  have hmu := mark_cases u U
  have hmv := mark_cases v U
  have hm := p.lower hu
  have hm' := q.lower hu
  rw [adjusted,if_neg hs,adjusted,if_neg hs',hr,hp,hp',hq,hq',mass_eq he hn]
  rcases p.flag_cases U with hp | hp <;> rcases q.flag_cases U with hq | hq <;>
    rw [hp,hq] <;> omega

lemma adjusted.within (he : H = {u,v}) (hn : u ≠ v)
    (hu : U ∈ C) (h : adjusted p q U < 0) (hv : V ∈ C) (hs : U ∪ H = V ∪ H) :
    U ⊆ V := by
  obtain ⟨hp,hp'⟩ := p.stable hs
  obtain ⟨hq,hq'⟩ := q.stable hs
  have hm := p.lower hu
  have hm' := q.lower hu
  have hw := p.lower hv
  have hw' := q.lower hv
  have h₁ := mark_cases u U
  have h₂ := mark_cases v U
  have h₃ := mark_cases u V
  have h₄ := mark_cases v V
  have h₅ := p.leaves_nn U
  have h₆ := q.leaves_nn U
  rw [adjusted,if_neg (adjusted.partial p q h),mass_eq he hn] at h
  have hb : mark u U ≤ mark u V ∧ mark v U ≤ mark v V := by
    rcases p.flag_cases U with h₇ | h₇ <;> rcases q.flag_cases U with h₈ | h₈ <;>
      rw [h₇,h₈] at h <;> omega
  intro i hi
  have hh : i ∈ V ∪ H := hs ▸ mem_union_left _ hi
  rcases mem_union.mp hh with hit | hit
  · exact hit
  simp only [he,mem_insert,mem_singleton] at hit
  rcases hit with rfl | rfl
  · by_contra hx
    simp [mark,hi,hx] at hb
  · by_contra hx
    simp [mark,hi,hx] at hb

end FranklLink
#print axioms FranklLink.adjusted.cost
#print axioms FranklLink.adjusted.within

/-
# Summing the adjusted score

All classes can be handled by one injection on the negative-score
rows and a sum over the remaining nonnegative terms.
-/

namespace FranklLink
open Finset UnionClosed
variable {α : Type*} [DecidableEq α]
variable {F C : Finset (Finset α)} {x u v t : α} {U V H L : Finset α}

lemma pay_by_map (C : Finset (Finset α)) (w : Finset α → ℤ) (g : Finset α → Finset α)
    (maps : ∀ U ∈ C, w U < 0 → g U ∈ C)
    (inj : ∀ U ∈ C, w U < 0 → ∀ V ∈ C, w V < 0 → g U = g V → U = V)
    (lower : ∀ U ∈ C, w U < 0 → -w U ≤ w (g U)) : 0 ≤ ∑ U ∈ C, w U := by
  let N := C.filter (fun U => w U < 0)
  have hi : Set.InjOn g ↑N := fun U hu V hv => inj _ (mem_filter.mp hu).1
    (mem_filter.mp hu).2 _ (mem_filter.mp hv).1 (mem_filter.mp hv).2
  have hs : N.image g ⊆ C.filter (fun U => ¬ w U < 0) := by
    intro Y hy
    obtain ⟨U,hu,rfl⟩ := mem_image.mp hy
    obtain ⟨hu',hn⟩ := mem_filter.mp hu
    have hh := lower U hu' hn
    exact mem_filter.mpr ⟨maps U hu' hn,by omega⟩
  have hp : -(∑ U ∈ N, w U) ≤ ∑ U ∈ N.image g, w U := by
    rw [sum_image hi,← sum_neg_distrib]
    exact sum_le_sum fun U hu => lower _ (mem_filter.mp hu).1 (mem_filter.mp hu).2
  have ht := hp.trans (sum_le_sum_of_subset_of_nonneg hs
    (fun _ hu _ => le_of_not_gt (mem_filter.mp hu).2))
  rw [← sum_filter_add_sum_filter_not C (fun U => w U < 0)]
  unfold N at ht
  omega

variable (p : Choice (through F x) H L u) (q : Choice (through F x) H L v)

lemma Bip.nonnegative (b : Bip F x H L) (h : BreadthThree F) (uc : IsUnionClosed F)
    (he : H = {u,v}) (hn : u ≠ v) :
    0 ≤ ∑ U ∈ through F x, adjusted p q U := by
  refine pay_by_map _ _ (· ∪ H) ?_ ?_ (fun _ hu => adjusted.cost p q he hn hu)
  · intro U hu hg
    obtain ⟨i,hi,hni⟩ := not_subset.mp (adjusted.partial p q hg)
    exact b.fill h uc hu hi hni
  intro U hu hu' V hv hv' heq
  exact Subset.antisymm (adjusted.within p q he hn hu hu' hv heq)
    (adjusted.within p q he hn hv hv' hu heq.symm)

def raw (U : Finset α) :=
  prize {u,p.a} U + prize {u,p.b} U + prize {v,q.a} U + prize {v,q.b} U

lemma adjusted.expand (he : H = {u,v}) (hn : u ≠ v) (U : Finset α) :
    adjusted p q U = raw p q U + p.flag U * mass H U + q.flag U * mass H U -
      ((if L ⊆ U then mass H U else 0) + (if L ⊆ U then mass H U else 0)) := by
  have hp : raw p q U = 2 * mass H U + p.leaves U + q.leaves U - 4 := by
    simp only [raw,prize_pair,mass_eq he hn,Choice.leaves,mark]
    ring
  rw [hp,adjusted]
  by_cases hs : L ⊆ U
  · rw [if_pos hs,if_pos hs,(p.full hs).1,(p.full hs).2,(q.full hs).1,(q.full hs).2]
    ring
  rw [if_neg hs,if_neg hs]
  ring

lemma Bip.conditional (b : Bip F x H L) (h : BreadthThree F) (uc : IsUnionClosed F)
    (he : H = {u,v}) (hn : u ≠ v) :
    0 ≤ ∑ U ∈ through F x, raw p q U := by
  have ht := b.nonnegative p q h uc he hn
  simp only [adjusted.expand p q he hn,sum_sub_distrib,sum_add_distrib] at ht
  have hp := b.pay h uc p
  have hq := b.pay h uc q
  omega

end FranklLink
#print axioms FranklLink.Bip.conditional

/-
# The half bound for two centers and any number of leaves
-/

namespace FranklLink
open Finset UnionClosed
variable {α : Type*} [DecidableEq α]
variable {F : Finset (Finset α)} {x u v : α} {H L : Finset α}

lemma Bip.total (b : Bip F x H L) (h : BreadthThree F) (uc : IsUnionClosed F)
    (p : Choice (through F x) H L u) (q : Choice (through F x) H L v)
    (he : H = {u,v}) (hn : u ≠ v) :
    0 ≤ ∑ U ∈ F, raw p q U := by
  rw [← sum_filter_add_sum_filter_not F (x ∈ ·)]
  refine add_nonneg (b.conditional p q h uc he hn) ?_
  simp only [raw,sum_add_distrib]
  exact add_nonneg (add_nonneg (add_nonneg (b.other uc p.ht p.ha)
    (b.other uc p.ht p.hb)) (b.other uc q.ht q.ha)) (b.other uc q.ht q.hb)

/-- A complete bipartite link with two points on one side suffices for
the exact half bound, with no restriction on the other side. -/
theorem bip_half (uc : IsUnionClosed F) (h : BreadthThree F)
    (b : Bip F x H L) (size : #H = 2) :
    ∃ i : α, (1 / 2 : ℚ) * #F ≤ #{X ∈ F | i ∈ X} := by
  by_contra! hr
  have rare (i : α) : 2 * #{U ∈ F | i ∈ U} < #F := by
    have hi : (2 : ℚ) * #{U ∈ F | i ∈ U} < #F := by linarith only [hr i]
    exact_mod_cast hi
  obtain ⟨u,v,hn,he⟩ := card_eq_two.mp size
  obtain ⟨p⟩ := b.select h uc (show u ∈ H by simp [he])
  obtain ⟨q⟩ := b.select h uc (show v ∈ H by simp [he])
  have ht := b.total h uc p q he hn
  simp only [raw,prize_pair,sum_sub_distrib,sum_add_distrib,
    ← sum_filter,sum_const,nsmul_eq_mul,mul_one] at ht
  have ha := rare u
  have hb := rare v
  have hc := rare p.a
  have hd := rare p.b
  have he' := rare q.a
  have hf := rare q.b
  omega

end FranklLink
#print axioms FranklLink.bip_half
