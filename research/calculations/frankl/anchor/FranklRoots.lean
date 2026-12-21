import FormalConjectures.Wikipedia.UnionClosed

/-!
# Frankl's conjecture with no shattered triple above a nonempty row

Author: OpenAI GPT-6, December 2026. The main results are
FranklRoots.two_columns and FranklRoots.anchored_half. The initial
rooted-obstruction argument gives separate bounds for minimal
counterexamples. The main proof starts with the private-row criterion
and uses no induction on the union-closed conjecture.
-/

/-
# Avoiding a point by a maximal subrow

For a point x, send each row containing x to the union of its
subrows avoiding x. Every row outside the image produces a rooted
dependency among the other points.
-/
namespace FranklRoots
open Finset UnionClosed

variable {α : Type*} [DecidableEq α] {F : Finset (Finset α)} {x : α}
  {a b T S : Finset α}

def off (F : Finset (Finset α)) (x : α) := F.filter (x ∉ ·)
def on (F : Finset (Finset α)) (x : α) := F.filter (x ∈ ·)

def lower (F : Finset (Finset α)) (x : α) (b : Finset α) :=
  ((off F x).filter (· ⊆ b)).biUnion id

def missed (F : Finset (Finset α)) (x : α) :=
  off F x \ (on F x).image (lower F x)

def Hits (F : Finset (Finset α)) (x : α) (T : Finset α) : Prop :=
  ∀ b ∈ on F x, ∃ i ∈ T, i ∈ b

def Barrier (F : Finset (Finset α)) (x : α) (a S : Finset α) : Prop :=
  ∀ c ∈ off F x, (∀ i ∈ S, i ∉ c) → c ⊆ a

def Sharp (F : Finset (Finset α)) (x : α) (a S : Finset α) : Prop :=
  Barrier F x a S ∧ ∀ i ∈ S, ¬ Barrier F x a (S.erase i)

lemma sizes (F : Finset (Finset α)) (x : α) : #(on F x) + #(off F x) = #F :=
  card_filter_add_card_filter_not _

lemma missed_count (F : Finset (Finset α)) (x : α) :
    #F ≤ 2 * #(on F x) + #(missed F x) := by
  have h := sizes F x
  have h1 := card_image_le (f:=lower F x) (s:=on F x)
  have h2 := card_le_card (show off F x ⊆ missed F x ∪ (on F x).image (lower F x) from by
    intro c hc
    by_cases he : c ∈ (on F x).image (lower F x)
    · exact mem_union_right _ he
    exact mem_union_left _ (mem_sdiff.mpr ⟨hc,he⟩))
  have h3 := card_union_le (missed F x) ((on F x).image (lower F x))
  omega

lemma exists_minimal {P : Finset α → Prop} (h : P S) :
    ∃ T ⊆ S, P T ∧ ∀ i ∈ T, ¬ P (T.erase i) := by
  classical
  let L := S.powerset.filter P
  obtain ⟨T,ht,hm⟩ := exists_min_image L card
    ⟨S,mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,h⟩⟩
  obtain ⟨hs,hp⟩ := mem_filter.mp ht
  have hs' := mem_powerset.mp hs
  refine ⟨T,hs',hp,?_⟩
  intro i hi he
  exact (card_erase_lt_of_mem hi).not_ge
    (hm _ (mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset _ _).trans hs'),he⟩))

lemma sharp_exists (F : Finset (Finset α)) (x : α) (a : Finset α) :
    ∃ S ⊆ (off F x).biUnion id \ a, Sharp F x a S := by
  apply exists_minimal (P:=Barrier F x a)
  intro c hc hn i hi
  by_contra h
  exact hn i (mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨c,hc,hi⟩,h⟩) hi

lemma barrier_hits (uc : IsUnionClosed F) (ha : a ∈ missed F x)
    (hs : Barrier F x a S) (hd : ∀ i ∈ S, i ∉ a) : Hits F x S := by
  intro b hb
  by_contra! he
  obtain ⟨ha',hm⟩ := mem_sdiff.mp ha
  have hu : a ∪ b ∈ on F x := mem_filter.mpr
    ⟨uc a (mem_filter.mp ha').1 b (mem_filter.mp hb).1,
      mem_union_right _ (mem_filter.mp hb).2⟩
  apply hm
  refine mem_image.mpr ⟨a ∪ b,hu,?_⟩
  apply Subset.antisymm
  · intro i hi
    obtain ⟨c,hc,hi⟩ := mem_biUnion.mp hi
    obtain ⟨hc,hsu⟩ := mem_filter.mp hc
    exact hs c hc (fun j hj h => (mem_union.mp (hsu h)).elim (hd j hj) (he j hj)) hi
  intro i hi
  exact mem_biUnion.mpr ⟨a,mem_filter.mpr ⟨ha',subset_union_left⟩,hi⟩

lemma sharp_private (h : Sharp F x a S) (i : α) (hi : i ∈ S) :
    ∃ c ∈ off F x, i ∈ c ∧ ∀ j ∈ S, j ∈ c → j = i := by
  have he := h.2 i hi
  unfold Barrier at he
  push Not at he
  obtain ⟨c,hc,hn,hs⟩ := he
  refine ⟨c,hc,?_,?_⟩
  · by_contra he
    apply hs
    apply h.1 c hc
    intro j hj
    by_cases e : j = i
    · rwa [e]
    exact hn j (mem_erase.mpr ⟨e,hj⟩)
  intro j hj h
  by_contra e
  exact hn j (mem_erase.mpr ⟨e,hj⟩) h

end FranklRoots
#print axioms FranklRoots.barrier_hits
#print axioms FranklRoots.missed_count

/-
# All patterns except the singleton root

A minimal set meeting every row through x, chosen within a minimal
barrier, has exactly one forbidden pattern together with x. Each
permitted pattern is realized above the original missed row.
-/
namespace FranklRoots
open Finset UnionClosed

variable {α : Type*} [DecidableEq α] {F : Finset (Finset α)} {x : α}
  {a b T S : Finset α}

def upper (F : Finset (Finset α)) (a : Finset α) := F.filter (a ⊆ ·)

def trace (F : Finset (Finset α)) (T : Finset α) := F.image (· ∩ T)

structure Rooted (F : Finset (Finset α)) (x : α) (a T : Finset α) : Prop where
  excluded : x ∉ T
  away : ∀ i ∈ T, i ∉ a
  hits : Hits F x T
  off_trace : ∀ U ⊆ T, ∃ c ∈ upper (off F x) a, c ∩ T = U
  on_trace : ∀ U ⊆ T, U.Nonempty → ∃ c ∈ upper (on F x) a, c ∩ T = U

lemma sharp_off (uc : IsUnionClosed F) (ha : a ∈ off F x) (hs : Sharp F x a S)
    (hd : ∀ i ∈ S, i ∉ a) (ht : T ⊆ S) :
    ∀ U ⊆ T, ∃ c ∈ upper (off F x) a, c ∩ T = U := by
  intro U
  induction U using Finset.induction_on with
  | empty =>
    intro _
    refine ⟨a,mem_filter.mpr ⟨ha,Subset.rfl⟩,?_⟩
    exact eq_empty_iff_forall_notMem.mpr fun i hi =>
      hd i (ht (mem_inter.mp hi).2) (mem_inter.mp hi).1
  | @insert i U _ ih =>
    intro hu
    have hi := hu (mem_insert_self i U)
    obtain ⟨c,hc,he⟩ := ih ((subset_insert _ _).trans hu)
    obtain ⟨d,hdd,hd',hdm⟩ := sharp_private hs i (ht hi)
    obtain ⟨hc',hca⟩ := mem_filter.mp hc
    obtain ⟨hcf,hcx⟩ := mem_filter.mp hc'
    obtain ⟨hdf,hdx⟩ := mem_filter.mp hdd
    refine ⟨c ∪ d,mem_filter.mpr ⟨mem_filter.mpr ⟨uc _ hcf _ hdf,by simp [hcx,hdx]⟩,
      hca.trans subset_union_left⟩,?_⟩
    have hdT : d ∩ T = {i} := by
      ext j
      rw [mem_inter,mem_singleton]
      exact ⟨fun h => hdm j (ht h.2) h.1,fun e => e.symm ▸ ⟨hd',hi⟩⟩
    rw [union_inter_distrib_right,he,hdT,union_comm,singleton_union]

lemma minimal_private (h : ∀ i ∈ T, ¬ Hits F x (T.erase i))
    (i : α) (hi : i ∈ T) : ∃ b ∈ on F x, ∀ j ∈ T, j ∈ b → j = i := by
  have he := h i hi
  unfold Hits at he
  push Not at he
  obtain ⟨b,hb,hn⟩ := he
  refine ⟨b,hb,?_⟩
  intro k hk hkb
  by_contra e
  exact hn k (mem_erase.mpr ⟨e,hk⟩) hkb

theorem rooted_of_missed (uc : IsUnionClosed F) (ha : a ∈ missed F x) :
    ∃ T, Rooted F x a T := by
  obtain ⟨S,hs,hsh⟩ := sharp_exists F x a
  have hd (i : α) (hi : i ∈ S) : i ∉ a := (mem_sdiff.mp (hs hi)).2
  have he := barrier_hits uc ha hsh.1 hd
  obtain ⟨T,ht,hit,hmin⟩ := exists_minimal he
  have hof := sharp_off uc (mem_sdiff.mp ha).1 hsh hd ht
  refine ⟨T,⟨?_,fun i hi => hd i (ht hi),hit,hof,?_⟩⟩
  · intro hx
    obtain ⟨c,hc,hxc⟩ := mem_biUnion.mp (mem_sdiff.mp (hs (ht hx))).1
    exact (mem_filter.mp hc).2 hxc
  intro U hu hU
  obtain ⟨i,hi⟩ := hU
  obtain ⟨b,hb,hb'⟩ := minimal_private hmin i (hu hi)
  obtain ⟨c,hc,he⟩ := hof U hu
  obtain ⟨hcf,hac⟩ := mem_filter.mp hc
  obtain ⟨hbf,hxb⟩ := mem_filter.mp hb
  refine ⟨c ∪ b,mem_filter.mpr ⟨mem_filter.mpr
    ⟨uc _ (mem_filter.mp hcf).1 _ hbf,mem_union_right _ hxb⟩,
    hac.trans subset_union_left⟩,?_⟩
  rw [union_inter_distrib_right,he,union_eq_left]
  intro j hj
  rwa [hb' j (mem_inter.mp hj).2 (mem_inter.mp hj).1]

lemma Rooted.counts (r : Rooted F x a T) :
    2^#T ≤ #(upper (off F x) a) ∧ 2^#T ≤ #(upper (on F x) a) + 1 := by
  have ho : T.powerset ⊆ trace (upper (off F x) a) T :=
    fun U hu => mem_image.mpr (r.off_trace U (mem_powerset.mp hu))
  have hi : T.powerset.erase ∅ ⊆ trace (upper (on F x) a) T := by
    intro U hu
    obtain ⟨hn,hU⟩ := mem_erase.mp hu
    exact mem_image.mpr (r.on_trace U (mem_powerset.mp hU) (nonempty_iff_ne_empty.mpr hn))
  have hc := (card_le_card ho).trans (show #(trace (upper (off F x) a) T) ≤ _ from card_image_le)
  have hd := (card_le_card hi).trans (show #(trace (upper (on F x) a) T) ≤ _ from card_image_le)
  rw [card_erase_of_mem (mem_powerset.mpr (empty_subset _)),card_powerset] at hd
  rw [card_powerset] at hc
  omega

lemma Rooted.exact_trace (r : Rooted F x a T) :
    trace (upper F a) (insert x T) = (insert x T).powerset.erase {x} := by
  ext U
  rw [trace,mem_image,mem_erase,mem_powerset]
  constructor
  · rintro ⟨c,hc,rfl⟩
    refine ⟨?_,inter_subset_right⟩
    intro e
    have hx : x ∈ c := (mem_inter.mp (e.symm ▸ mem_singleton_self x :
      x ∈ c ∩ insert x T)).1
    obtain ⟨i,hi,hic⟩ := r.hits c (mem_filter.mpr ⟨(mem_filter.mp hc).1,hx⟩)
    have he : i ∈ c ∩ insert x T := mem_inter.mpr ⟨hic,mem_insert_of_mem hi⟩
    rw [e,mem_singleton] at he
    exact r.excluded (he ▸ hi)
  rintro ⟨hne,hu⟩
  by_cases hx : x ∈ U
  · have hsub : U.erase x ⊆ T := fun i hi =>
      (mem_insert.mp (hu (mem_erase.mp hi).2)).resolve_left (mem_erase.mp hi).1
    have hn : (U.erase x).Nonempty := by
      by_contra! hs
      apply hne
      rw [← insert_erase hx,hs]
      rfl
    obtain ⟨c,hc,he⟩ := r.on_trace _ hsub hn
    obtain ⟨hcf,hac⟩ := mem_filter.mp hc
    obtain ⟨hcf,hxc⟩ := mem_filter.mp hcf
    refine ⟨c,mem_filter.mpr ⟨hcf,hac⟩,?_⟩
    rw [inter_insert_of_mem hxc,he,insert_erase hx]
  have hsub : U ⊆ T := fun i hi => (mem_insert.mp (hu hi)).resolve_left
    (fun e => hx (e ▸ hi))
  obtain ⟨c,hc,he⟩ := r.off_trace U hsub
  obtain ⟨hcf,hac⟩ := mem_filter.mp hc
  obtain ⟨hcf,hxc⟩ := mem_filter.mp hcf
  exact ⟨c,mem_filter.mpr ⟨hcf,hac⟩,by rw [inter_insert_of_notMem hxc,he]⟩

end FranklRoots
#print axioms FranklRoots.rooted_of_missed
#print axioms FranklRoots.Rooted.exact_trace

/-
# Anchors through an abundant point of the smaller family

A missed row can be chosen with an extra point y whenever y is
abundant among rows avoiding the maximum degree point x.
-/
namespace FranklRoots
open Finset UnionClosed

variable {α : Type*} [DecidableEq α] {F : Finset (Finset α)} {x y : α}
  {a b T : Finset α}

def MaxPoint (F : Finset (Finset α)) (x : α) : Prop :=
  ∀ z, #(on F z) ≤ #(on F x)

def Rare (F : Finset (Finset α)) : Prop := ∀ z, 2 * #(on F z) < #F

lemma lower_sub (F : Finset (Finset α)) (x : α) (b : Finset α) :
    lower F x b ⊆ b := by
  intro i hi
  obtain ⟨c,hc,hi⟩ := mem_biUnion.mp hi
  exact (mem_filter.mp hc).2 hi

lemma split (F : Finset (Finset α)) (x y : α) :
    #(on (on F x) y) + #(on (off F x) y) = #(on F y) := by
  have h₁ : on (on F x) y = on (on F y) x := by
    ext b
    simp [on,and_comm,and_left_comm]
  have h₂ : on (off F x) y = off (on F y) x := by
    ext b
    simp [on,off,and_comm,and_left_comm]
  rw [h₁,h₂,sizes]

lemma missed_through (F : Finset (Finset α)) (x y : α) :
    #(on (off F x) y) ≤ #(on (on F x) y) + #(on (missed F x) y) := by
  let C := on (on F x) y
  have h : on (off F x) y ⊆ C.image (lower F x) ∪ on (missed F x) y := by
    intro c hc
    obtain ⟨ha,hy⟩ := mem_filter.mp hc
    by_cases e : c ∈ (on F x).image (lower F x)
    · obtain ⟨b,hb,rfl⟩ := mem_image.mp e
      exact mem_union_left _ (mem_image.mpr ⟨b,mem_filter.mpr ⟨hb,lower_sub F x b hy⟩,rfl⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨ha,e⟩,hy⟩)
  exact (card_le_card h).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right card_image_le _))

lemma many_missed (hm : MaxPoint F x) (hy : #(off F x) ≤ 2 * #(on (off F x) y)) :
    #F ≤ 2 * #(on F x) + #(on (missed F x) y) := by
  have h₁ := sizes F x
  have h₂ := split F x y
  have h₃ := missed_through F x y
  have h₄ := hm y
  omega

lemma Rooted.two_le (r : Rooted F x a T) (hm : MaxPoint F x)
    (hpos : (on F x).Nonempty) : 2 ≤ #T := by
  obtain ⟨b,hb⟩ := hpos
  obtain ⟨i,hi,_⟩ := r.hits b hb
  have hpos := card_pos.mpr (show T.Nonempty from ⟨i,hi⟩)
  by_contra! hs
  obtain ⟨z,rfl⟩ := card_eq_one.mp (show #T = 1 from by omega)
  have hsub : on F x ⊆ on F z := by
    intro c hc
    obtain ⟨j,hj,hjc⟩ := r.hits c hc
    rw [mem_singleton] at hj
    exact mem_filter.mpr ⟨(mem_filter.mp hc).1,hj ▸ hjc⟩
  have he := eq_of_subset_of_card_le hsub (hm z)
  obtain ⟨c,hc,hcz⟩ := r.off_trace {z} Subset.rfl
  obtain ⟨hcf,hcx⟩ := mem_filter.mp (mem_filter.mp hc).1
  have hzc : z ∈ c :=
    (mem_inter.mp (hcz.symm ▸ mem_singleton_self z : z ∈ c ∩ {z})).1
  have hon : c ∈ on F z := mem_filter.mpr ⟨hcf,hzc⟩
  rw [← he] at hon
  exact hcx (mem_filter.mp hon).2

lemma upper_le_on (F : Finset (Finset α)) (h : y ∈ a) :
    upper F a ⊆ on F y := by
  intro b hb
  exact mem_filter.mpr ⟨(mem_filter.mp hb).1,(mem_filter.mp hb).2 h⟩

lemma Rooted.degree (r : Rooted F x a T) (h : y ∈ a) :
    2^(#T+1) ≤ #(on F y) + 1 := by
  obtain ⟨ho,hi⟩ := r.counts
  have h₁ := card_le_card (upper_le_on (off F x) h)
  have h₂ := card_le_card (upper_le_on (on F x) h)
  rw [pow_succ,← split F x y]
  omega

lemma Rooted.size_bound (r : Rooted F x a T) (h : y ∈ a) (hm : MaxPoint F x)
    (hy : #(off F x) ≤ 2 * #(on (off F x) y)) :
    #F + 2^(#T+1) ≤ 3 * #(on F x) + 2 := by
  have hi := r.counts.2
  have h₁ := card_le_card (upper_le_on (on F x) h)
  have h₂ := sizes F x
  have h₃ := split F x y
  have h₄ := hm y
  rw [pow_succ]
  omega

theorem anchored (uc : IsUnionClosed F) (hm : MaxPoint F x)
    (hx : 2 * #(on F x) < #F) (hpos : (on F x).Nonempty)
    (hy : #(off F x) ≤ 2 * #(on (off F x) y)) :
    ∃ a ∈ missed F x, y ∈ a ∧ ∃ T, Rooted F x a T ∧ 2 ≤ #T ∧
      #F + 2^(#T+1) ≤ 3 * #(on F x) + 2 := by
  have h := many_missed hm hy
  obtain ⟨a,ha⟩ := card_pos.mp
    (show 0 < #(on (missed F x) y) from by omega)
  obtain ⟨ha,hay⟩ := mem_filter.mp ha
  obtain ⟨T,hr⟩ := rooted_of_missed uc ha
  exact ⟨a,ha,hay,T,hr,hr.two_le hm hpos,hr.size_bound hay hm hy⟩

end FranklRoots
#print axioms FranklRoots.many_missed
#print axioms FranklRoots.anchored

/-
# A minimal counterexample has seven anchored patterns on three points
-/
namespace FranklRoots
open Finset UnionClosed

variable {α : Type*} [DecidableEq α] {F G : Finset (Finset α)} {x y : α}
  {a T S : Finset α}

lemma trace_mono (h : G ⊆ F) (T : Finset α) : trace G T ⊆ trace F T :=
  image_mono (· ∩ T) h

lemma upper_mono (h : G ⊆ F) (a : Finset α) : upper G a ⊆ upper F a :=
  filter_subset_filter _ h

lemma Rooted.trace_subset (r : Rooted F x a T) (hs : S ⊆ T) :
    (insert x S).powerset.erase {x} ⊆ trace (upper F a) (insert x S) := by
  intro U hu
  obtain ⟨hu,hU⟩ := mem_erase.mp hu
  have hsub := mem_powerset.mp hU
  have he : U ∈ trace (upper F a) (insert x T) := by
    rw [r.exact_trace]
    exact mem_erase.mpr ⟨hu,mem_powerset.mpr (hsub.trans (insert_subset_insert x hs))⟩
  obtain ⟨c,hc,h⟩ := mem_image.mp he
  refine mem_image.mpr ⟨c,hc,Subset.antisymm ?_ ?_⟩
  · rw [← h]
    exact inter_subset_inter Subset.rfl (insert_subset_insert x hs)
  exact subset_inter (h ▸ inter_subset_left) hsub

lemma Rooted.seven (r : Rooted F x a T) (ht : 2 ≤ #T) :
    ∃ J, #J = 3 ∧ 7 ≤ #(trace (upper F a) J) := by
  obtain ⟨S,hs,hn⟩ := exists_subset_card_eq ht
  have hx : x ∉ S := fun h => r.excluded (hs h)
  have hj : #(insert x S) = 3 := by rw [card_insert_of_notMem hx,hn]
  refine ⟨insert x S,hj,?_⟩
  have h := card_le_card (r.trace_subset hs)
  have he : {x} ∈ (insert x S).powerset :=
    mem_powerset.mpr (singleton_subset_iff.mpr (mem_insert_self x S))
  rw [card_erase_of_mem he,card_powerset,hj] at h
  exact h

lemma off_closed (uc : IsUnionClosed F) (x : α) : IsUnionClosed (off F x) := by
  intro b hb c hc
  obtain ⟨hb,h₁⟩ := mem_filter.mp hb
  obtain ⟨hc,h₂⟩ := mem_filter.mp hc
  exact mem_filter.mpr ⟨uc _ hb _ hc,by simp [h₁,h₂]⟩

lemma point_exists [Nonempty α] (hn : F ≠ {∅}) (hr : Rare F) :
    ∃ x, MaxPoint F x ∧ (on F x).Nonempty := by
  have hF := card_pos.mp (show 0 < #F from (Nat.zero_le _).trans_lt
    (hr (Classical.arbitrary α)))
  have hd : (F.biUnion id).Nonempty := by
    by_contra h
    have ha (a : Finset α) (ha : a ∈ F) : a = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun i hi => h ⟨i,mem_biUnion.mpr ⟨a,ha,hi⟩⟩
    apply hn
    obtain ⟨a,ha'⟩ := hF
    ext c
    rw [mem_singleton]
    exact ⟨ha c,fun e => (e.symm ▸ ((ha _ ha') ▸ ha' : ∅ ∈ F))⟩
  obtain ⟨x,hx,hm⟩ := exists_max_image _ (fun z => #(on F z)) hd
  obtain ⟨a,ha,hxa⟩ := mem_biUnion.mp hx
  refine ⟨x,?_,⟨a,mem_filter.mpr ⟨ha,hxa⟩⟩⟩
  intro z
  by_cases hz : (on F z).Nonempty
  · obtain ⟨b,hb⟩ := hz
    exact hm z (mem_biUnion.mpr ⟨b,(mem_filter.mp hb).1,(mem_filter.mp hb).2⟩)
  rw [not_nonempty_iff_eq_empty.mp hz,card_empty]
  exact Nat.zero_le _

structure Minimal (F : Finset (Finset α)) : Prop where
  nontrivial : F ≠ {∅}
  closed : IsUnionClosed F
  rare : Rare F
  min : ∀ G ⊆ F, G ≠ {∅} → IsUnionClosed G → Rare G → #F ≤ #G

lemma minimal_exists (hn : F ≠ {∅}) (uc : IsUnionClosed F) (hr : Rare F) :
    ∃ G ⊆ F, Minimal G := by
  classical
  let B := F.powerset.filter (fun G => G ≠ {∅} ∧ IsUnionClosed G ∧ Rare G)
  obtain ⟨G,hg,hm⟩ := exists_min_image B card
    ⟨F,mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,hn,uc,hr⟩⟩
  obtain ⟨hG,hn,uc,hr⟩ := mem_filter.mp hg
  have hsub := mem_powerset.mp hG
  refine ⟨G,hsub,⟨hn,uc,hr,?_⟩⟩
  intro A hA hna uca hra
  exact hm _ (mem_filter.mpr ⟨mem_powerset.mpr (hA.trans hsub),hna,uca,hra⟩)

lemma Minimal.off_abundant (h : Minimal F) (hx : (on F x).Nonempty) :
    ∃ y, #(off F x) ≤ 2 * #(on (off F x) y) := by
  have hpos := card_pos.mpr hx
  have hs := sizes F x
  have hr := h.rare x
  have hn : off F x ≠ {∅} := by
    intro e
    have ho := congrArg card e
    rw [card_singleton] at ho
    omega
  by_contra! he
  have hge := h.min (off F x) (filter_subset _ _) hn (off_closed h.closed x) he
  omega

theorem Minimal.patterns [Nonempty α] (h : Minimal F) :
    ∃ a ∈ F, a.Nonempty ∧ ∃ J, #J = 3 ∧ 7 ≤ #(trace (upper F a) J) := by
  obtain ⟨x,hm,hx⟩ := point_exists h.nontrivial h.rare
  obtain ⟨y,hy⟩ := h.off_abundant hx
  obtain ⟨a,ha,hay,T,r,ht,_⟩ := anchored h.closed hm (h.rare x) hx hy
  exact ⟨a,(mem_filter.mp (mem_sdiff.mp ha).1).1,⟨y,hay⟩,r.seven ht⟩

/-- A sufficient condition using only the traces of principal filters. -/
theorem six_patterns [Nonempty α] (hn : F ≠ {∅}) (uc : IsUnionClosed F)
    (h : ∀ a ∈ F, a.Nonempty → ∀ J : Finset α, #J = 3 → #(trace (upper F a) J) ≤ 6) :
    ∃ i : α, (1 / 2 : ℚ) * #F ≤ #{s ∈ F | i ∈ s} := by
  by_contra! he
  have hr : Rare F := by
    intro z
    have hz : (#(on F z) : ℚ) < 1/2 * #F := he z
    have hlt : (2 : ℚ) * #(on F z) < #F := by linarith
    exact_mod_cast hlt
  obtain ⟨G,hg,hG⟩ := minimal_exists hn uc hr
  obtain ⟨a,ha,ha',J,hJ,hj⟩ := hG.patterns
  have hl := card_le_card (trace_mono (upper_mono hg a) J)
  have hu := h a (hg ha) ha' J hJ
  omega

end FranklRoots
#print axioms FranklRoots.Minimal.patterns
#print axioms FranklRoots.six_patterns

/-
# Private rows and anchored shattering

The next results replace the bound of six patterns by seven.
-/
namespace FranklRoots
open Finset UnionClosed

variable {α : Type*} [DecidableEq α] {F G : Finset (Finset α)}
  {i j k z : α} {a T : Finset α}

def core (F : Finset (Finset α)) (i j : α) := off (off F i) j
def side (F : Finset (Finset α)) (i j : α) := on (off F j) i
def both (F : Finset (Finset α)) (i j : α) := on (on F i) j

lemma mem_core : a ∈ core F i j ↔ a ∈ F ∧ i ∉ a ∧ j ∉ a := by
  simp [core,off,and_assoc]

lemma mem_side : a ∈ side F i j ↔ a ∈ F ∧ i ∈ a ∧ j ∉ a := by
  simp [side,on,off,and_assoc,and_comm]

lemma mem_both : a ∈ both F i j ↔ a ∈ F ∧ i ∈ a ∧ j ∈ a := by
  simp [both,on,and_assoc]

lemma core_symm (F : Finset (Finset α)) (i j : α) :
    core F i j = core F j i := by
  ext a
  rw [mem_core,mem_core,and_comm (a:=i ∉ a)]

def Mandatory (A : Finset (Finset α)) (z : α) : Prop :=
  ∀ a ∈ A, z ∈ a

def NoFork (F : Finset (Finset α)) : Prop :=
  ∀ i j z, (∃ a ∈ core F i j, a.Nonempty ∧ z ∉ a) →
    (∃ b ∈ core F i j, z ∈ b) →
    Mandatory (side F i j) z ∨ Mandatory (side F j i) z

def NoCube (F : Finset (Finset α)) : Prop :=
  ∀ a ∈ F, a.Nonempty → ∀ T : Finset α, #T = 3 → trace (upper F a) T ≠ T.powerset

lemma NoCube.mono (h : NoCube F) (hg : G ⊆ F) : NoCube G := by
  intro a ha hn T ht he
  apply h a (hg ha) hn T ht
  apply Subset.antisymm
  · intro U hu
    obtain ⟨c,_,rfl⟩ := mem_image.mp hu
    exact mem_powerset.mpr inter_subset_right
  rw [← he]
  exact trace_mono (upper_mono hg a) T

lemma private_shatter (uc : IsUnionClosed F) (ha : a ∈ F) (hd : ∀ i ∈ T, i ∉ a)
    (h : ∀ i ∈ T, ∃ b ∈ F, b ∩ T = {i}) :
    trace (upper F a) T = T.powerset := by
  apply Subset.antisymm
  · intro U hu
    obtain ⟨c,_,rfl⟩ := mem_image.mp hu
    exact mem_powerset.mpr inter_subset_right
  intro U hu
  induction U using Finset.induction_on with
  | empty =>
    exact mem_image.mpr ⟨a,mem_filter.mpr ⟨ha,Subset.rfl⟩,
      eq_empty_iff_forall_notMem.mpr fun i hi =>
        hd i (mem_inter.mp hi).2 (mem_inter.mp hi).1⟩
  | @insert i U _ ih =>
    have hsub := mem_powerset.mp hu
    obtain ⟨b,hb,hb'⟩ := h i (hsub (mem_insert_self _ _))
    obtain ⟨c,hc,hc'⟩ := mem_image.mp (ih (mem_powerset.mpr ((subset_insert _ _).trans hsub)))
    obtain ⟨hc,hs⟩ := mem_filter.mp hc
    exact mem_image.mpr ⟨b ∪ c,mem_filter.mpr ⟨uc b hb c hc,hs.trans subset_union_right⟩,
      by rw [union_inter_distrib_right,hb',hc',singleton_union]⟩

lemma NoCube.noFork (h : NoCube F) (uc : IsUnionClosed F) : NoFork F := by
  intro i j z ha hb
  obtain ⟨a,ha,hn,hza⟩ := ha
  obtain ⟨b,hb,hzb⟩ := hb
  obtain ⟨ha,hia,hja⟩ := mem_core.mp ha
  obtain ⟨hb,hib,hjb⟩ := mem_core.mp hb
  by_contra! he
  obtain ⟨hc,hd⟩ := he
  unfold Mandatory at hc hd
  push Not at hc hd
  obtain ⟨c,hc,hzc⟩ := hc
  obtain ⟨d,hd,hzd⟩ := hd
  obtain ⟨hcf,hic,hjc⟩ := mem_side.mp hc
  obtain ⟨hdf,hjd,hid⟩ := mem_side.mp hd
  have hij : i ≠ j := fun e => hjc (e ▸ hic)
  have hiz : i ≠ z := fun e => hzc (e ▸ hic)
  have hjz : j ≠ z := fun e => hzd (e ▸ hjd)
  apply h a ha hn {i,j,z} (by simp [hij,hiz,hjz])
  refine private_shatter uc ha ?_ ?_
  · intro w hw
    simp only [mem_insert,mem_singleton] at hw
    rcases hw with rfl | rfl | rfl
    · exact hia
    · exact hja
    exact hza
  intro w hw
  simp only [mem_insert,mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ⟨c,hcf,by simp [inter_insert_of_mem hic,inter_insert_of_notMem hjc,
      inter_singleton_of_notMem hzc]⟩
  · exact ⟨d,hdf,by simp [inter_insert_of_notMem hid,inter_insert_of_mem hjd,
      inter_singleton_of_notMem hzd]⟩
  exact ⟨b,hb,by simp [inter_insert_of_notMem hib,inter_insert_of_notMem hjb,
    inter_singleton_of_mem hzb]⟩

lemma core_large (hr : Rare F) (i j : α) : #(both F i j) < #(core F i j) := by
  have hi := hr i
  have hj := hr j
  have h₁ := sizes F i
  have h₂ := split F i j
  have h₃ := sizes (off F i) j
  unfold both core
  omega

end FranklRoots
#print axioms FranklRoots.NoCube.noFork

/-
# A cover by three distinct points

A minimal hitting set for all nonempty rows has private witnesses.
Four witnesses immediately give a shattered triple above a nonempty row.
-/
namespace FranklRoots
open Finset UnionClosed

variable {α : Type*} [DecidableEq α] {F : Finset (Finset α)}
  {i j k z : α} {a S : Finset α}

def Meets (F : Finset (Finset α)) (S : Finset α) : Prop :=
  ∀ a ∈ F, a.Nonempty → ∃ i ∈ S, i ∈ a

def Low (F : Finset (Finset α)) (i j : α) : Prop :=
  #(on F i) + #(on F j) < #F

structure Cover (F : Finset (Finset α)) (i j k : α) : Prop where
  active₁ : i ∈ F.biUnion id
  active₂ : j ∈ F.biUnion id
  active₃ : k ∈ F.biUnion id
  ne₁₂ : i ≠ j
  ne₁₃ : i ≠ k
  ne₂₃ : j ≠ k
  hits : ∀ a ∈ F, a.Nonempty → i ∈ a ∨ j ∈ a ∨ k ∈ a

lemma Low.symm (h : Low F i j) : Low F j i := by
  unfold Low at *
  rwa [add_comm]

lemma Low.large (h : Low F i j) : #(both F i j) < #(core F i j) := by
  have h₁ := sizes F i
  have h₂ := split F i j
  have h₃ := sizes (off F i) j
  unfold Low at h
  unfold both core
  omega

lemma active_both (uc : IsUnionClosed F) (hi : i ∈ F.biUnion id)
    (hj : j ∈ F.biUnion id) : (both F i j).Nonempty := by
  obtain ⟨a,ha,hia⟩ := mem_biUnion.mp hi
  obtain ⟨b,hb,hjb⟩ := mem_biUnion.mp hj
  exact ⟨a ∪ b,mem_both.mpr ⟨uc a ha b hb,mem_union_left _ hia,mem_union_right _ hjb⟩⟩

lemma Low.no_pair (h : Low F i j) (uc : IsUnionClosed F)
    (hi : i ∈ F.biUnion id) (hj : j ∈ F.biUnion id) : ¬ Meets F {i,j} := by
  intro hm
  have hb := card_pos.mpr (active_both uc hi hj)
  have hc := h.large
  have hd : core F i j ⊆ {∅} := by
    intro a ha
    obtain ⟨ha,hn,hj⟩ := mem_core.mp ha
    rw [mem_singleton]
    by_contra he
    obtain ⟨k,hk,hka⟩ := hm a ha (nonempty_iff_ne_empty.mpr he)
    simp only [mem_insert,mem_singleton] at hk
    exact hk.elim (fun e => hn (e ▸ hka)) (fun e => hj (e ▸ hka))
  have hp := card_le_card hd
  rw [card_singleton] at hp
  omega

lemma transversal_private (hm : Meets F S) (hmin : ∀ i ∈ S, ¬ Meets F (S.erase i))
    (i : α) (hi : i ∈ S) :
    ∃ a ∈ F, a.Nonempty ∧ i ∈ a ∧ ∀ j ∈ S, j ∈ a → j = i := by
  have hh := hmin i hi
  unfold Meets at hh
  push Not at hh
  obtain ⟨a,ha,hn,h⟩ := hh
  have hw (j : α) (hj : j ∈ S) (hja : j ∈ a) : j = i := by
    by_contra he
    exact h j (mem_erase.mpr ⟨he,hj⟩) hja
  obtain ⟨j,hj,hja⟩ := hm a ha hn
  exact ⟨a,ha,hn,hw j hj hja ▸ hja,hw⟩

lemma NoCube.transversal (h : NoCube F) (uc : IsUnionClosed F) :
    ∃ S ⊆ F.biUnion id, Meets F S ∧ #S ≤ 3 := by
  have hfull : Meets F (F.biUnion id) := by
    intro a ha hn
    obtain ⟨i,hi⟩ := hn
    exact ⟨i,mem_biUnion.mpr ⟨a,ha,hi⟩,hi⟩
  obtain ⟨S,hs,hm,hmin⟩ := exists_minimal hfull
  refine ⟨S,hs,hm,?_⟩
  by_contra! he
  obtain ⟨T,ht,hc⟩ := exists_subset_card_eq he.le
  obtain ⟨z,hz,hzt⟩ := not_subset.mp (show ¬ S ⊆ T from fun H =>
    he.not_ge (hc ▸ card_le_card H))
  obtain ⟨a,ha,hn,_,hp⟩ := transversal_private hm hmin z hz
  apply h a ha hn T hc
  refine private_shatter uc ha ?_ ?_
  · intro i hi hia
    exact hzt (hp i (ht hi) hia ▸ hi)
  intro i hi
  obtain ⟨b,hb,_,hib,hp⟩ := transversal_private hm hmin i (ht hi)
  refine ⟨b,hb,?_⟩
  ext j
  rw [mem_inter,mem_singleton]
  exact ⟨fun hj => hp j (ht hj.2) hj.1,fun e => e.symm ▸ ⟨hib,hi⟩⟩

omit [DecidableEq α] in
lemma Meets.mono (hm : Meets F S) {T : Finset α} (h : S ⊆ T) : Meets F T := by
  intro a ha hn
  obtain ⟨i,hi,hia⟩ := hm a ha hn
  exact ⟨i,h hi,hia⟩

lemma NoCube.cover (h : NoCube F) (uc : IsUnionClosed F)
    (h₂ : 2 ≤ #(F.biUnion id))
    (hl : ∀ i ∈ F.biUnion id, ∀ j ∈ F.biUnion id, i ≠ j → Low F i j) :
    ∃ i j k, Cover F i j k := by
  obtain ⟨S,hs,hm,hn⟩ := h.transversal uc
  by_cases hsmall : #S ≤ 2
  · obtain ⟨T,ht,hT,htwo⟩ := exists_subsuperset_card_eq hs hsmall h₂
    obtain ⟨i,j,hij,rfl⟩ := card_eq_two.mp htwo
    have hi := hT (mem_insert_self i {j})
    have hj := hT (mem_insert_of_mem (mem_singleton_self j))
    exact ((hl i hi j hj hij).no_pair uc hi hj (hm.mono ht)).elim
  obtain ⟨i,j,k,hij,hik,hjk,rfl⟩ := card_eq_three.mp (show #S = 3 from by omega)
  refine ⟨i,j,k,⟨hs (by simp),hs (by simp),hs (by simp),hij,hik,hjk,?_⟩⟩
  intro a ha hna
  obtain ⟨w,hw,hwa⟩ := hm a ha hna
  simp only [mem_insert,mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact .inl hwa
  · exact .inr (.inl hwa)
  exact .inr (.inr hwa)

end FranklRoots
#print axioms FranklRoots.NoCube.transversal
#print axioms FranklRoots.NoCube.cover

/-
# An optimal three-point cover

Minimize the sum of three powers of three. Each exponent counts
rows meeting the cover in that point alone. This encodes the
lexicographic order of the three counts sorted largest first.
-/
namespace FranklRoots
open Finset UnionClosed

variable {α : Type*} [DecidableEq α] {F : Finset (Finset α)}
  {i j k z : α} {a : Finset α}

def sole (F : Finset (Finset α)) (i j k : α) := on (core F j k) i
def duo (F : Finset (Finset α)) (i j k : α) := both (off F k) i j

lemma mem_sole : a ∈ sole F i j k ↔ a ∈ F ∧ i ∈ a ∧ j ∉ a ∧ k ∉ a := by
  rw [sole,on,mem_filter,mem_core]
  tauto

lemma mem_duo : a ∈ duo F i j k ↔ a ∈ F ∧ i ∈ a ∧ j ∈ a ∧ k ∉ a := by
  rw [duo,mem_both,off,mem_filter]
  tauto

lemma sole_symm (F : Finset (Finset α)) (i j k : α) :
    sole F i j k = sole F i k j := by rw [sole,core_symm]; rfl

lemma duo_symm (F : Finset (Finset α)) (i j k : α) :
    duo F i j k = duo F j i k := by
  ext a
  rw [mem_duo,mem_duo]
  tauto

lemma Cover.swap (c : Cover F i j k) : Cover F i k j :=
  ⟨c.active₁,c.active₃,c.active₂,c.ne₁₃,c.ne₁₂,c.ne₂₃.symm,
    fun a ha hn => by simpa only [or_comm (a:=j ∈ a)] using c.hits a ha hn⟩

lemma Cover.rot (c : Cover F i j k) : Cover F j k i :=
  ⟨c.active₂,c.active₃,c.active₁,c.ne₂₃,c.ne₁₂.symm,c.ne₁₃.symm,
    fun a ha hn => by have hh := c.hits a ha hn; tauto⟩

lemma Cover.core_le (c : Cover F i j k) :
    #(core F j k) ≤ #(sole F i j k) + 1 := by
  have hs : core F j k ⊆ insert ∅ (sole F i j k) := by
    intro a ha
    by_cases he : a = ∅
    · exact mem_insert.mpr (.inl he)
    obtain ⟨hf,hj,hk⟩ := mem_core.mp ha
    have hi := (c.hits a hf (nonempty_iff_ne_empty.mpr he)).resolve_right
      (fun h => h.elim hj hk)
    exact mem_insert_of_mem (mem_filter.mpr ⟨ha,hi⟩)
  exact (card_le_card hs).trans (card_insert_le _ _)

lemma Cover.compare (c : Cover F i j k) (uc : IsUnionClosed F) (h : Low F j k) :
    #(duo F j k i) < #(sole F i j k) := by
  have hu := h.large
  have hc := c.core_le
  have hs : duo F j k i ⊆ both F j k := by
    intro b hb
    obtain ⟨hf,hj,hk,_⟩ := mem_duo.mp hb
    exact mem_both.mpr ⟨hf,hj,hk⟩
  have hn : ¬ both F j k ⊆ duo F j k i := by
    obtain ⟨a,ha,hia⟩ := mem_biUnion.mp c.active₁
    obtain ⟨b,hb⟩ := active_both uc c.active₂ c.active₃
    obtain ⟨hb,hj,hk⟩ := mem_both.mp hb
    intro he
    have h' := he (mem_both.mpr ⟨uc a ha b hb,mem_union_right _ hj,mem_union_right _ hk⟩)
    exact (mem_duo.mp h').2.2.2 (mem_union_left _ hia)
  have hl := card_lt_card (show duo F j k i ⊂ both F j k from ⟨hs,hn⟩)
  omega

def score (F : Finset (Finset α)) (i j k : α) :=
  3^#(sole F i j k) + 3^#(sole F j i k) + 3^#(sole F k i j)

structure Optimal (F : Finset (Finset α)) (i j k : α) : Prop extends Cover F i j k where
  min : ∀ x y z, Cover F x y z → score F i j k ≤ score F x y z

lemma optimal_exists (c : Cover F i j k) : ∃ x y z, Optimal F x y z := by
  classical
  let U := F.biUnion id
  let C := (U ×ˢ U ×ˢ U).filter (fun p => Cover F p.1 p.2.1 p.2.2)
  have hc (x y z : α) (h : Cover F x y z) : (x,y,z) ∈ C :=
    mem_filter.mpr ⟨mem_product.mpr ⟨h.active₁,mem_product.mpr ⟨h.active₂,h.active₃⟩⟩,h⟩
  obtain ⟨⟨x,y,z⟩,hm,he⟩ := exists_min_image C (fun p => score F p.1 p.2.1 p.2.2)
    ⟨(i,j,k),hc i j k c⟩
  exact ⟨x,y,z,(mem_filter.mp hm).2,fun u v w h => he (u,v,w) (hc u v w h)⟩

lemma Optimal.swap (c : Optimal F i j k) : Optimal F i k j := by
  have he : score F i k j = score F i j k := by
    unfold score
    rw [sole_symm F i k j]
    omega
  exact ⟨c.toCover.swap,fun x y z h => he ▸ c.min x y z h⟩

lemma Optimal.rot (c : Optimal F i j k) : Optimal F j k i := by
  have he : score F j k i = score F i j k := by
    unfold score
    rw [sole_symm F j k i,sole_symm F k j i]
    omega
  exact ⟨c.toCover.rot,fun x y z h => he ▸ c.min x y z h⟩

lemma two_powers {a b l : ℕ} (ha : a < l) (hb : b < l) : 3^a + 3^b < 3^l := by
  have h₁ := Nat.pow_le_pow_right (show 0 < 3 by decide) ha
  have h₂ := Nat.pow_le_pow_right (show 0 < 3 by decide) hb
  rw [pow_succ] at h₁ h₂
  have h₃ : 0 < (3:ℕ)^l := by positivity
  omega

lemma Optimal.no_drop (c : Optimal F i j k) (c' : Cover F i z k)
    (hm : sole F z i k = sole F j i k)
    (hl : #(sole F i z k) < #(sole F i j k))
    (hr : #(sole F k i z) < #(sole F i j k) ∨ #(sole F k i z) ≤ #(sole F k i j)) :
    False := by
  have h := c.min i z k c'
  unfold score at h
  rw [hm] at h
  rcases hr with hh | hh
  · have hu := two_powers hl hh
    have hp := Nat.zero_le (3^#(sole F k i j))
    omega
  have hu := Nat.pow_le_pow_right (show 0 < 3 by decide) hh
  have hv := Nat.pow_lt_pow_right (show 1 < 3 by decide) hl
  omega

end FranklRoots
#print axioms FranklRoots.optimal_exists
#print axioms FranklRoots.Optimal.no_drop

/-
# Every varying coordinate is absent on one of the other sides

Suppose z varies on the first singleton cell. In the absence of an
anchored shattered triple, one of the two sides must always contain z.
Replace its marker by z. The old middle count is unchanged, the first
drops and the last can grow only if it stays below the old first count.
This contradicts optimality unless z misses the entire last cell.
-/
namespace FranklRoots
open Finset UnionClosed

variable {α : Type*} [DecidableEq α] {F : Finset (Finset α)}
  {i j k z : α} {a b : Finset α}

lemma side_alt (h : NoFork F) (ha : a ∈ sole F i j k) (hb : b ∈ sole F i j k)
    (hz : z ∈ a) (hn : z ∉ b) :
    Mandatory (side F j k) z ∨ Mandatory (side F k j) z :=
  h j k z ⟨b,(mem_filter.mp hb).1,⟨i,(mem_sole.mp hb).2.1⟩,hn⟩
    ⟨a,(mem_filter.mp ha).1,hz⟩

lemma Cover.change (c : Cover F i j k) (ha : a ∈ sole F i j k) (hb : b ∈ sole F i j k)
    (hz : z ∈ a) (hn : z ∉ b) (hm : Mandatory (side F j k) z) : Cover F i z k := by
  obtain ⟨hf,_,_,hk⟩ := mem_sole.mp ha
  have hi := (mem_sole.mp hb).2.1
  refine ⟨c.active₁,mem_biUnion.mpr ⟨a,hf,hz⟩,c.active₃,
    fun e => hn (e ▸ hi),c.ne₁₃,fun e => hk (e ▸ hz),?_⟩
  intro s hs hns
  rcases c.hits s hs hns with h | h | h
  · exact .inl h
  · by_cases hks : k ∈ s
    · exact .inr (.inr hks)
    exact .inr (.inl (hm s (mem_side.mpr ⟨hs,h,hks⟩)))
  exact .inr (.inr h)

lemma Cover.middle (c : Cover F i j k) (hm : Mandatory (side F j k) z) :
    sole F z i k = sole F j i k := by
  ext s
  rw [mem_sole,mem_sole]
  constructor
  · rintro ⟨hf,hz,hi,hk⟩
    have hj := ((c.hits s hf ⟨z,hz⟩).resolve_left hi).resolve_right hk
    exact ⟨hf,hj,hi,hk⟩
  rintro ⟨hf,hj,hi,hk⟩
  exact ⟨hf,hm s (mem_side.mpr ⟨hf,hj,hk⟩),hi,hk⟩

lemma smaller_first (hm : Mandatory (side F j k) z)
    (ha : a ∈ sole F i j k) (hz : z ∈ a) : #(sole F i z k) < #(sole F i j k) := by
  apply card_lt_card
  constructor
  · intro s hs
    obtain ⟨hf,hi,hn,hk⟩ := mem_sole.mp hs
    have hj : j ∉ s := fun e => hn (hm s (mem_side.mpr ⟨hf,e,hk⟩))
    exact mem_sole.mpr ⟨hf,hi,hj,hk⟩
  exact fun he => (mem_sole.mp (he ha)).2.2.1 hz

lemma smaller_last (uc : IsUnionClosed F) (h : NoFork F) (c : Cover F i j k)
    (hl : Low F j k) (hb : b ∈ sole F i j k) (hn : z ∉ b)
    (hz : z ∈ (sole F k i j).biUnion id) :
    #(sole F k i z) < #(sole F i j k) ∨ #(sole F k i z) ≤ #(sole F k i j) := by
  by_cases he : Mandatory (sole F k i j) z
  · left
    refine lt_of_le_of_lt (card_le_card ?_) (c.compare uc hl)
    intro s hs
    obtain ⟨hf,hk,hi,hn⟩ := mem_sole.mp hs
    have hj : j ∈ s := by
      by_contra hh
      exact hn (he s (mem_sole.mpr ⟨hf,hk,hi,hh⟩))
    exact mem_duo.mpr ⟨hf,hj,hk,hi⟩
  right
  unfold Mandatory at he
  push Not at he
  obtain ⟨e,he,hne⟩ := he
  obtain ⟨d,hd,hzd⟩ := mem_biUnion.mp hz
  have hj : Mandatory (side F j i) z := by
    apply (side_alt h hd he hzd hne).resolve_left
    intro hm
    obtain ⟨hf,hi,hj,_⟩ := mem_sole.mp hb
    exact hn (hm b (mem_side.mpr ⟨hf,hi,hj⟩))
  apply card_le_card
  intro s hs
  obtain ⟨hf,hk,hi,hn⟩ := mem_sole.mp hs
  have hh : j ∉ s := fun e => hn (hj s (mem_side.mpr ⟨hf,e,hi⟩))
  exact mem_sole.mpr ⟨hf,hk,hi,hh⟩

lemma Optimal.absent (c : Optimal F i j k) (uc : IsUnionClosed F) (h : NoFork F)
    (hl : Low F j k) (ha : a ∈ sole F i j k) (hb : b ∈ sole F i j k)
    (hz : z ∈ a) (hn : z ∉ b) (hm : Mandatory (side F j k) z) :
    z ∉ (sole F k i j).biUnion id := by
  intro he
  exact c.no_drop (c.toCover.change ha hb hz hn hm) (c.toCover.middle hm)
    (smaller_first hm ha hz) (smaller_last uc h c.toCover hl hb hn he)

theorem Optimal.visible (c : Optimal F i j k) (uc : IsUnionClosed F) (h : NoFork F)
    (hl : Low F j k) (ha : a ∈ sole F i j k) (hb : b ∈ sole F i j k)
    (hz : z ∈ a) (hn : z ∉ b) :
    z ∉ (sole F j i k).biUnion id ∨ z ∉ (sole F k i j).biUnion id := by
  rcases side_alt h ha hb hz hn with hh | hh
  · exact .inr (c.absent uc h hl ha hb hz hn hh)
  left
  rw [sole_symm F i j k] at ha hb
  exact c.swap.absent uc h hl.symm ha hb hz hn hh

end FranklRoots
#print axioms FranklRoots.Optimal.visible

/-
# Counting visible patterns

For cells A and B, project each row of A away from the support of B.
Such patterns can be recovered independently from any cross-union.
-/
namespace FranklRoots
open Finset UnionClosed

variable {α : Type*} [DecidableEq α] {F A B C : Finset (Finset α)}
  {i j k z : α} {a b : Finset α}

def proj (A B : Finset (Finset α)) := A.image (fun a => a \ B.biUnion id)

lemma recover (hb : b ∈ B) : (a ∪ b) \ B.biUnion id = a \ B.biUnion id := by
  ext z
  have hz : z ∈ b → z ∈ B.biUnion id := fun h => mem_biUnion.mpr ⟨b,hb,h⟩
  simp only [mem_sdiff,mem_union]
  tauto

lemma cross_product (h : ∀ a ∈ A, ∀ b ∈ B, a ∪ b ∈ C) :
    #(proj A B) * #(proj B A) ≤ #C := by
  have sub : proj A B ×ˢ proj B A ⊆
      C.image (fun s => (s \ B.biUnion id, s \ A.biUnion id)) := by
    rintro ⟨u,v⟩ huv
    obtain ⟨hu,hv⟩ := mem_product.mp huv
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hu
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hv
    refine mem_image.mpr ⟨_,h a ha b hb,?_⟩
    exact Prod.ext (recover hb) (by
      change (a ∪ b) \ A.biUnion id = b \ A.biUnion id
      rw [union_comm,recover ha])
  rw [← card_product]
  exact (card_le_card sub).trans card_image_le

lemma double_projection (h : ∀ a ∈ A, ∀ b ∈ A, ∀ z ∈ a, z ∉ b →
    z ∉ B.biUnion id ∨ z ∉ C.biUnion id) :
    #A ≤ #(proj A B) * #(proj A C) := by
  let f := fun s : Finset α => (s \ B.biUnion id, s \ C.biUnion id)
  have sub (a : Finset α) (ha : a ∈ A) (b : Finset α) (hb : b ∈ A)
      (he : f a = f b) : a ⊆ b := by
    intro z hz
    by_contra hn
    rcases h a ha b hb z hz hn with hs | hs
    · have he' : a \ B.biUnion id = b \ B.biUnion id := congrArg Prod.fst he
      have hp : z ∈ a \ B.biUnion id := mem_sdiff.mpr ⟨hz,hs⟩
      rw [he'] at hp
      exact hn (mem_sdiff.mp hp).1
    have he' : a \ C.biUnion id = b \ C.biUnion id := congrArg Prod.snd he
    have hp : z ∈ a \ C.biUnion id := mem_sdiff.mpr ⟨hz,hs⟩
    rw [he'] at hp
    exact hn (mem_sdiff.mp hp).1
  rw [← card_product]
  apply card_le_card_of_injOn f
  · intro a ha
    exact mem_product.mpr ⟨mem_image.mpr ⟨a,ha,rfl⟩,mem_image.mpr ⟨a,ha,rfl⟩⟩
  intro a ha b hb he
  exact Subset.antisymm (sub a ha b hb he) (sub b hb a ha he.symm)

def q (F : Finset (Finset α)) (i j k : α) :=
  #(proj (sole F i j k) (sole F j i k))

lemma duo_le (uc : IsUnionClosed F) (i j k : α) :
    q F i j k * q F j i k ≤ #(duo F i j k) := by
  apply cross_product
  intro a ha b hb
  obtain ⟨hf,hi,_,hk⟩ := mem_sole.mp ha
  obtain ⟨hg,hj,_,hl⟩ := mem_sole.mp hb
  exact mem_duo.mpr ⟨uc a hf b hg,mem_union_left _ hi,mem_union_right _ hj,
    by simp [hk,hl]⟩

lemma Optimal.sole_le (c : Optimal F i j k) (uc : IsUnionClosed F) (h : NoFork F)
    (hl : Low F j k) : #(sole F i j k) ≤ q F i j k * q F i k j := by
  unfold q
  rw [sole_symm F i k j]
  exact double_projection (fun _ ha _ hb _ hz hn => c.visible uc h hl ha hb hz hn)

lemma Optimal.cross_lt (c : Optimal F i j k) (uc : IsUnionClosed F) (h : NoFork F)
    (hl : Low F j k) : q F j k i * q F k j i < q F i j k * q F i k j :=
  (duo_le uc j k i).trans_lt ((c.toCover.compare uc hl).trans_le (c.sole_le uc h hl))

lemma strict_mul {a b c d : ℕ} (h : a < b) (k : c < d) : a*c < b*d :=
  (Nat.mul_le_mul_right _ h.le).trans_lt (Nat.mul_lt_mul_of_pos_left k
    ((Nat.zero_le _).trans_lt h))

theorem Optimal.pair (c : Optimal F i j k) (uc : IsUnionClosed F) (h : NoFork F) :
    ¬ Low F i j ∨ ¬ Low F j k ∨ ¬ Low F k i := by
  by_contra! hlow
  obtain ⟨hij,hjk,hki⟩ := hlow
  have h₁ := c.cross_lt uc h hjk
  have h₂ := c.rot.cross_lt uc h hki
  have h₃ := c.rot.rot.cross_lt uc h hij
  have hl := strict_mul (strict_mul h₁ h₂) h₃
  exact hl.not_ge (le_of_eq (by ac_rfl))

end FranklRoots
#print axioms FranklRoots.cross_product
#print axioms FranklRoots.double_projection
#print axioms FranklRoots.Optimal.pair

/-
# Two large columns

On families with no shattered triple above a nonempty row, two
distinct active points have degrees summing to at least the family
size whenever there are at least two active points.
-/
namespace FranklRoots
open Finset UnionClosed

variable {α : Type*} [DecidableEq α] {F : Finset (Finset α)}
  {a b c d T : Finset α}

theorem two_columns (uc : IsUnionClosed F) (h : NoCube F)
    (h₂ : 2 ≤ #(F.biUnion id)) :
    ∃ i ∈ F.biUnion id, ∃ j ∈ F.biUnion id, i ≠ j ∧ #F ≤ #(on F i) + #(on F j) := by
  by_contra! hl
  obtain ⟨i,j,k,cov⟩ := h.cover uc h₂ hl
  obtain ⟨x,y,z,c⟩ := optimal_exists cov
  rcases c.pair uc (h.noFork uc) with hp | hp | hp
  · exact hp (hl x c.active₁ y c.active₂ c.ne₁₂)
  · exact hp (hl y c.active₂ z c.active₃ c.ne₂₃)
  exact hp (hl z c.active₃ x c.active₁ c.ne₁₃.symm)

lemma Rare.support [Nonempty α] (hr : Rare F) (hn : F ≠ {∅}) :
    2 ≤ #(F.biUnion id) := by
  obtain ⟨x,_,hx⟩ := point_exists hn hr
  have hp := card_pos.mpr hx
  have hs := sizes F x
  have hl := hr x
  have hne : ¬ off F x ⊆ {∅} := by
    intro he
    have h := card_le_card he
    rw [card_singleton] at h
    omega
  obtain ⟨a,ha,ha'⟩ := not_subset.mp hne
  obtain ⟨b,hb⟩ := hx
  obtain ⟨ha,hx⟩ := mem_filter.mp ha
  rw [mem_singleton] at ha'
  obtain ⟨y,hy⟩ := nonempty_iff_ne_empty.mpr ha'
  exact one_lt_card.mpr ⟨x,mem_biUnion.mpr ⟨b,(mem_filter.mp hb).1,(mem_filter.mp hb).2⟩,
      y,mem_biUnion.mpr ⟨a,ha,hy⟩,fun e => hx (e.symm ▸ hy)⟩

theorem anchored_half [Nonempty α] (hn : F ≠ {∅}) (uc : IsUnionClosed F) (h : NoCube F) :
    ∃ i : α, (1 / 2 : ℚ) * #F ≤ #{s ∈ F | i ∈ s} := by
  by_contra! he
  have hr : Rare F := by
    intro z
    have hz : (#(on F z) : ℚ) < 1/2 * #F := he z
    have hlt : (2 : ℚ) * #(on F z) < #F := by linarith
    exact_mod_cast hlt
  obtain ⟨x,_,y,_,_,hp⟩ := two_columns uc h (hr.support hn)
  have hx := hr x
  have hy := hr y
  omega

/-- A principal filter through a nonempty row has join breadth at most two. -/
def LocalBreadth (F : Finset (Finset α)) : Prop :=
  ∀ a ∈ F, a.Nonempty → ∀ b ∈ upper F a, ∀ c ∈ upper F a, ∀ d ∈ upper F a,
    b ⊆ c ∪ d ∨ c ⊆ b ∪ d ∨ d ⊆ b ∪ c

lemma LocalBreadth.noCube (h : LocalBreadth F) : NoCube F := by
  intro a ha hn T ht he
  obtain ⟨x,y,z,hxy,hxz,hyz,rfl⟩ := card_eq_three.mp ht
  have privateRow (u : α) (hu : u ∈ ({x,y,z} : Finset α)) :
      ∃ b ∈ upper F a, b ∩ {x,y,z} = {u} := by
    have hi : {u} ∈ trace (upper F a) {x,y,z} := by
      rw [he]
      exact mem_powerset.mpr (singleton_subset_iff.mpr hu)
    exact mem_image.mp hi
  obtain ⟨b,hb,eb⟩ := privateRow x (by simp)
  obtain ⟨c,hc,ec⟩ := privateRow y (by simp)
  obtain ⟨d,hd,ed⟩ := privateRow z (by simp)
  have notSub {p q r : Finset α} {u v w : α}
      (ep : p ∩ {x,y,z} = {u}) (eq : q ∩ {x,y,z} = {v}) (er : r ∩ {x,y,z} = {w})
      (huv : u ≠ v) (huw : u ≠ w) : ¬ p ⊆ q ∪ r := by
    intro hp
    have hle := inter_subset_inter hp (Subset.rfl : ({x,y,z} : Finset α) ⊆ _)
    rw [ep,union_inter_distrib_right,eq,er,singleton_subset_iff] at hle
    simp [huv,huw] at hle
  rcases h a ha hn b hb c hc d hd with hp | hp | hp
  · exact notSub eb ec ed hxy hxz hp
  · exact notSub ec eb ed hxy.symm hyz hp
  exact notSub ed eb ec hxz.symm hyz.symm hp

lemma NoCube.breadth (h : NoCube F) (uc : IsUnionClosed F) : LocalBreadth F := by
  intro a ha hn b hb c hc d hd
  by_contra! he
  obtain ⟨hh,hg,hk⟩ := he
  obtain ⟨x,hxb,hx⟩ := not_subset.mp hh
  obtain ⟨y,hyc,hy⟩ := not_subset.mp hg
  obtain ⟨z,hzd,hz⟩ := not_subset.mp hk
  simp only [mem_union,not_or] at hx hy hz
  obtain ⟨hbf,hab⟩ := mem_filter.mp hb
  obtain ⟨hcf,hac⟩ := mem_filter.mp hc
  obtain ⟨hdf,had⟩ := mem_filter.mp hd
  have hna : x ∉ a := fun h => hx.1 (hac h)
  have hnb : y ∉ a := fun h => hy.1 (hab h)
  have hnc : z ∉ a := fun h => hz.1 (hab h)
  have he' := h.noFork uc x y z ⟨a,mem_core.mpr ⟨ha,hna,hnb⟩,hn,hnc⟩
    ⟨d,mem_core.mpr ⟨hdf,hx.2,hy.2⟩,hzd⟩
  rcases he' with hm | hm
  · exact hz.1 (hm b (mem_side.mpr ⟨hbf,hxb,hy.1⟩))
  exact hz.2 (hm c (mem_side.mpr ⟨hcf,hyc,hx.1⟩))

theorem local_breadth_iff (uc : IsUnionClosed F) : LocalBreadth F ↔ NoCube F :=
  ⟨LocalBreadth.noCube,fun h => h.breadth uc⟩

theorem breadth_half [Nonempty α] (hn : F ≠ {∅}) (uc : IsUnionClosed F) (h : LocalBreadth F) :
    ∃ i : α, (1 / 2 : ℚ) * #F ≤ #{s ∈ F | i ∈ s} :=
  anchored_half hn uc h.noCube

theorem vc_two_half [Nonempty α] (hn : F ≠ {∅}) (uc : IsUnionClosed F)
    (hv : ∀ T : Finset α, #T = 3 → trace F T ≠ T.powerset) :
    ∃ i : α, (1 / 2 : ℚ) * #F ≤ #{s ∈ F | i ∈ s} := by
  apply anchored_half hn uc
  intro a _ _ T ht he
  apply hv T ht
  apply Subset.antisymm
  · intro U hu
    obtain ⟨e,_,rfl⟩ := mem_image.mp hu
    exact mem_powerset.mpr inter_subset_right
  rw [← he]
  exact trace_mono (filter_subset _ _) T

end FranklRoots
#print axioms FranklRoots.two_columns
#print axioms FranklRoots.anchored_half
#print axioms FranklRoots.local_breadth_iff
#print axioms FranklRoots.breadth_half
#print axioms FranklRoots.vc_two_half
