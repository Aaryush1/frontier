import FormalConjectures.Wikipedia.UnionClosed
/-!
# Trace multiplicity in union-closed families

Choose a minimum transversal of the nonempty members. Any repeated
trace forces an entire family of repeated traces via deletion of a
single exterior point and another minimum transversal.
-/

namespace TransversalTrace
open Finset UnionClosed
variable {n : Type*} [DecidableEq n]
variable {A : Finset (Finset n)} {U : Finset n}

def Hits (A : Finset (Finset n)) (U : Finset n) : Prop :=
  ∀ s ∈ A, s ≠ ∅ → ∃ i ∈ s, i ∈ U

def Private (A : Finset (Finset n)) (U : Finset n) : Prop :=
  ∀ i ∈ U, ∃ s ∈ A, s ∩ U = {i}

def Least (A : Finset (Finset n)) (U : Finset n) : Prop :=
  Hits A U ∧ ∀ V, Hits A V → U.card ≤ V.card

lemma Hits.empty_trace (h : Hits A U) : ∀ s ∈ A, s ∩ U = ∅ → s = ∅ := by
  intro s hs he
  by_contra hne
  obtain ⟨i,hi,hi'⟩ := h s hs hne
  exact (nonempty_iff_ne_empty.mp ⟨i,mem_inter.mpr ⟨hi,hi'⟩⟩) he

lemma private_of_min (h : Hits A U)
    (hm : ∀ V ⊆ U, Hits A V → U.card ≤ V.card) : Private A U := by
  intro i hi
  have hno : ¬ Hits A (U.erase i) := by
    intro hv
    have hh := hm _ (erase_subset _ _) hv
    have hp := card_pos.mpr ⟨i,hi⟩
    rw [card_erase_of_mem hi] at hh
    omega
  unfold Hits at hno
  push Not at hno
  obtain ⟨s,hs,hn,he⟩ := hno
  have only : ∀ j ∈ s, j ∈ U → j = i := by
    intro j hj hu
    by_contra ne
    exact he j hj (mem_erase.mpr ⟨ne,hu⟩)
  obtain ⟨j,hj,hu⟩ := h s hs (nonempty_iff_ne_empty.mp hn)
  have hmem : i ∈ s := (only j hj hu) ▸ hj
  refine ⟨s,hs,?_⟩
  ext v
  simp only [mem_inter,mem_singleton]
  exact ⟨fun hv ↦ only _ hv.1 hv.2, fun hv ↦ hv.symm ▸ ⟨hmem,hi⟩⟩

lemma Least.priv (h : Least A U) : Private A U :=
  private_of_min h.1 (fun V _ hv ↦ h.2 V hv)

lemma Private.represent (h : Private A U) (uc : IsUnionClosed A)
    {b : Finset n} (hb : b ⊆ U) (hn : b.Nonempty) : ∃ s ∈ A, s ∩ U = b := by
  induction b using Finset.induction_on with
  | empty => simp at hn
  | @insert i b _ ih =>
    obtain ⟨s,hs,e⟩ := h i (hb (mem_insert_self _ _))
    rcases eq_empty_or_nonempty b with rfl|ne
    · exact ⟨s,hs,e⟩
    obtain ⟨t,ht,f⟩ := ih (subset_insert _ _ |>.trans hb) ne
    refine ⟨s ∪ t,uc _ hs _ ht,?_⟩
    rw [union_inter_distrib_right,e,f,singleton_union]

lemma Least.full (h : Least A U) (uc : IsUnionClosed A) (he : ∅ ∈ A) :
    ∀ b ⊆ U, 0 < (A.filter fun s ↦ s ∩ U = b).card := by
  intro b hb
  apply card_pos.mpr
  rcases eq_empty_or_nonempty b with rfl|hn
  · exact ⟨∅,mem_filter.mpr ⟨he,by simp⟩⟩
  obtain ⟨s,hs,e⟩ := h.priv.represent uc hb hn
  exact ⟨s,mem_filter.mpr ⟨hs,e⟩⟩

/-- On discarding rows containing one point, at most one place of a
minimum transversal can become redundant. -/
lemma Least.avoid (h : Least A U) (x : n) :
    ∃ V ⊆ U, U.card ≤ V.card+1 ∧ Private (A.filter fun s ↦ x ∉ s) V
         ∧ Hits (A.filter fun s ↦ x ∉ s) V := by
  classical
  let A₀ := A.filter fun s ↦ x ∉ s
  let vs := U.powerset.filter (Hits A₀)
  have su : U ∈ vs := mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,
    fun s hs hn ↦ h.1 s (mem_filter.mp hs).1 hn⟩
  obtain ⟨V,hv,hmin⟩ := exists_min_image vs card ⟨U,su⟩
  obtain ⟨hvu,hvh⟩ := mem_filter.mp hv
  have hvu := mem_powerset.mp hvu
  have hsub : Hits A (insert x V) := by
    intro s hs hn
    by_cases hx : x ∈ s
    · exact ⟨x,hx,mem_insert_self _ _⟩
    obtain ⟨b,hb,hb'⟩ := hvh s (mem_filter.mpr ⟨hs,hx⟩) hn
    exact ⟨b,hb,mem_insert_of_mem hb'⟩
  refine ⟨V,hvu,(h.2 _ hsub).trans (card_insert_le _ _),private_of_min hvh ?_,hvh⟩
  intro W hw hW
  exact hmin W (mem_filter.mpr ⟨mem_powerset.mpr (hw.trans hvu),hW⟩)

/-- Any repeated trace b forces at least 2^(k−1−|b|) repeated
supersets, where k is the minimum transversal size. -/
theorem Least.many {b : Finset n} (h : Least A U) (uc : IsUnionClosed A)
    (hd : 2 ≤ (A.filter fun s ↦ s ∩ U = b).card) :
    2^(U.card - 1 - b.card) ≤
      (U.powerset.filter fun j ↦ b ⊆ j ∧ 2 ≤ (A.filter fun s ↦ s ∩ U = j).card).card := by
  obtain ⟨s,hs,t,ht,x,hx,hm⟩ :
      ∃ s ∈ A.filter (fun s ↦ s ∩ U = b), ∃ t ∈ A.filter (fun t ↦ t ∩ U = b),
        ∃ x ∈ s, x ∉ t := by
    obtain ⟨s,hs,t,ht,ne⟩ := one_lt_card.mp hd
    by_contra! hno
    exact ne (Subset.antisymm (fun a ha ↦ hno s hs t ht a ha)
      (fun a ha ↦ hno t ht s hs a ha))
  obtain ⟨hs,Hs⟩ := mem_filter.mp hs
  obtain ⟨ht,Ht⟩ := mem_filter.mp ht
  have hu : b ⊆ U := Hs ▸ inter_subset_right
  have hn : t ≠ ∅ := by
    intro ht0
    have e : s = ∅ := h.1.empty_trace _ hs (by rw [Hs,← Ht,ht0,empty_inter])
    simp [e] at hx
  obtain ⟨V,hv,hl,hp,htv⟩ := h.avoid x
  let W := V \ b
  have hw : U.card - 1 - b.card ≤ W.card := by
    have he : V ⊆ W ∪ b := by
      intro z hz
      by_cases hb : z ∈ b
      · exact mem_union_right _ hb
      exact mem_union_left _ (mem_sdiff.mpr ⟨hz,hb⟩)
    have := (card_le_card he).trans (card_union_le _ _)
    omega
  refine le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) hw) ?_
  rw [← card_powerset]
  apply card_le_card_of_surjOn (fun j ↦ j ∩ W)
  intro J hJ
  have hj := mem_powerset.mp hJ
  obtain ⟨a,ha,hav⟩ := htv t (mem_filter.mpr ⟨ht,hm⟩) hn
  have ab : a ∈ b := by rw [← Ht]; exact mem_inter.mpr ⟨ha,hv hav⟩
  have uc' : IsUnionClosed (A.filter fun s ↦ x ∉ s) := by
    intro B hB C hC
    obtain ⟨hB,g⟩ := mem_filter.mp hB
    obtain ⟨hC,g'⟩ := mem_filter.mp hC
    exact mem_filter.mpr ⟨uc _ hB _ hC,by simp [g,g']⟩
  have wv : W ⊆ V := sdiff_subset
  obtain ⟨r,hr,er⟩ := hp.represent uc' (b:=insert a J)
    (insert_subset hav (hj.trans wv)) ⟨a,mem_insert_self _ _⟩
  obtain ⟨hr,hxr⟩ := mem_filter.mp hr
  refine ⟨(r ∩ U) ∪ b,mem_filter.mpr ⟨mem_powerset.mpr (union_subset inter_subset_right hu),
    subset_union_right,one_lt_card.mpr ?_⟩,?_⟩
  · refine ⟨r∪s,mem_filter.mpr ⟨uc _ hr _ hs,by rw [union_inter_distrib_right,Hs]⟩,
      r∪t,mem_filter.mpr ⟨uc _ hr _ ht,by rw [union_inter_distrib_right,Ht]⟩,?_⟩
    intro he
    have : x ∈ r ∪ t := he ▸ mem_union_right _ hx
    exact (mem_union.mp this).elim hxr hm
  · ext z
    change z ∈ ((r ∩ U) ∪ b) ∩ W ↔ z ∈ J
    constructor
    · intro hz
      obtain ⟨hu',hw'⟩ := mem_inter.mp hz
      have nz := (mem_sdiff.mp hw').2
      have hz' : z ∈ r ∩ V := mem_inter.mpr
        ⟨(mem_inter.mp ((mem_union.mp hu').resolve_right nz)).1,wv hw'⟩
      rw [er] at hz'
      exact (mem_insert.mp hz').resolve_left (fun e ↦ nz (e.symm ▸ ab))
    · intro hz
      have zm : z ∈ r ∩ V := by rw [er]; exact mem_insert_of_mem hz
      exact mem_inter.mpr ⟨mem_union_left _ (mem_inter.mpr
        ⟨(mem_inter.mp zm).1,hv (mem_inter.mp zm).2⟩),hj hz⟩

theorem Least.duplicates (h : Least A U) (uc : IsUnionClosed A) :
    ∀ i ∈ U, 2 ≤ (A.filter fun s ↦ s ∩ U = {i}).card →
      2^(U.card-2) ≤ (U.powerset.filter fun b ↦ i ∈ b ∧ 2 ≤
        (A.filter fun s ↦ s ∩ U = b).card).card := by
  intro i _ hd
  simpa only [card_singleton,singleton_subset_iff,Nat.sub_sub] using h.many uc hd


/-- All points varying in a singleton cell are avoided in exponentially many
cells containing that singleton. -/
theorem Least.avoidance (h : Least A U) (uc : IsUnionClosed A) :
    ∀ i ∈ U, ∀ s ∈ A, ∀ t ∈ A, s ∩ U = {i} → t ∩ U = {i} →
      ∀ x ∈ s, x ∉ t → 2^(U.card-2) ≤
        (U.powerset.filter fun b ↦ i ∈ b ∧ ∃ r ∈ A, r ∩ U = b ∧ x ∉ r).card := by
  intro i _ s _ t ht _ et x _ hxt
  obtain ⟨V,hv,hl,hp,htv⟩ := h.avoid x
  have tn : t ≠ ∅ := by rintro rfl; simp at et
  obtain ⟨a,ha,hav⟩ := htv t (mem_filter.mpr ⟨ht,hxt⟩) tn
  have ei : a = i := mem_singleton.mp (et ▸ mem_inter.mpr ⟨ha,hv hav⟩)
  subst a
  have uc' : IsUnionClosed (A.filter fun s ↦ x ∉ s) := by
    intro B hB C hC
    obtain ⟨hB,g⟩ := mem_filter.mp hB
    obtain ⟨hC,g'⟩ := mem_filter.mp hC
    exact mem_filter.mpr ⟨uc _ hB _ hC,by simp [g,g']⟩
  have hw : U.card - 2 ≤ (V.erase i).card := by
    rw [card_erase_of_mem hav]
    omega
  refine le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) hw) ?_
  rw [← card_powerset]
  apply card_le_card_of_surjOn (fun j ↦ (j ∩ V).erase i)
  intro J hJ
  have hj := mem_powerset.mp hJ
  obtain ⟨r,hr,er⟩ := hp.represent uc' (b:=insert i J)
    (insert_subset hav (hj.trans (erase_subset _ _))) ⟨i,mem_insert_self _ _⟩
  obtain ⟨hr,hxr⟩ := mem_filter.mp hr
  have im : i ∈ r ∩ V := by rw [er]; simp
  refine ⟨r ∩ U,mem_filter.mpr ⟨mem_powerset.mpr inter_subset_right,
    mem_inter.mpr ⟨(mem_inter.mp im).1,hv hav⟩,r,hr,rfl,hxr⟩,?_⟩
  change ((r ∩ U) ∩ V).erase i = J
  rw [inter_assoc,inter_eq_right.mpr hv,er,erase_insert]
  exact fun e ↦ notMem_erase _ _ (hj e)
def support (A : Finset (Finset n)) := A.biUnion id

def Separates (A : Finset (Finset n)) : Prop :=
  ∀ i ∈ support A, ∀ j ∈ support A, i ≠ j → A.filter (i ∈ ·) ≠ A.filter (j ∈ ·)

def degree (A : Finset (Finset n)) (i : n) := (A.filter (i ∈ ·)).card

def Best (A : Finset (Finset n)) (U : Finset n) : Prop :=
  Least A U ∧ ∀ V, Least A V → ∑ i ∈ V, degree A i ≤ ∑ i ∈ U, degree A i

lemma Least.support_sub (h : Least A U) : U ⊆ support A := by
  intro i hi
  obtain ⟨s,hs,he⟩ := h.priv i hi
  have hm : i ∈ s ∩ U := by simp [he]
  exact mem_biUnion.mpr ⟨s,hs,(mem_inter.mp hm).1⟩

theorem exists_best (A : Finset (Finset n)) : ∃ U, Best A U := by
  classical
  let vs := (support A).powerset.filter (Hits A)
  have hsup : support A ∈ vs := by
    refine mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,?_⟩
    intro s hs hn
    obtain ⟨x,hx⟩ := nonempty_iff_ne_empty.mpr hn
    exact ⟨x,hx,mem_biUnion.mpr ⟨s,hs,hx⟩⟩
  obtain ⟨V,hv,hmin⟩ := exists_min_image vs card ⟨_,hsup⟩
  have hl : Least A V := by
    refine ⟨(mem_filter.mp hv).2,fun W hw ↦ le_trans ?_ (card_le_card (inter_subset_left (s₂:=support A)))⟩
    refine hmin _ (mem_filter.mpr ⟨mem_powerset.mpr inter_subset_right,?_⟩)
    intro s hs hn
    obtain ⟨a,ha,hwa⟩ := hw s hs hn
    exact ⟨a,ha,mem_inter.mpr ⟨hwa,mem_biUnion.mpr ⟨s,hs,ha⟩⟩⟩
  obtain ⟨U,hu,hm⟩ := exists_max_image ((support A).powerset.filter (Least A))
    (fun S ↦ ∑ i ∈ S, degree A i) ⟨V,mem_filter.mpr ⟨mem_powerset.mpr hl.support_sub,hl⟩⟩
  exact ⟨U,(mem_filter.mp hu).2,fun W hw ↦ hm _ (mem_filter.mpr ⟨mem_powerset.mpr hw.support_sub,hw⟩)⟩

lemma Best.witness (h : Best A U) (sp : Separates A) (i : n) (hi : i ∈ U)
    {x : n} (hx : x ∈ support A \ U) :
    ∃ s ∈ A, i ∈ s ∧ x ∉ s := by
  obtain ⟨hs,hx⟩ := mem_sdiff.mp hx
  by_contra! hn
  have sub : A.filter (i ∈ ·) ⊆ A.filter (x ∈ ·) := by
    intro s h
    obtain ⟨ha,hi⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨ha,hn _ ha hi⟩
  have hlt : degree A i < degree A x := by
    apply card_lt_card
    exact ⟨sub,fun rev ↦ sp i (h.1.support_sub hi) x hs (by rintro rfl; exact hx hi)
      (Subset.antisymm sub rev)⟩
  let V := insert x (U.erase i)
  have nx : x ∉ U.erase i := fun he ↦ hx (mem_erase.mp he).2
  have hc : V.card = U.card := by
    have := card_pos.mpr ⟨i,hi⟩
    unfold V
    rw [card_insert_of_notMem nx,card_erase_of_mem hi]
    omega
  have hv : Least A V := by
    refine ⟨?_,fun W hw ↦ hc.le.trans (h.1.2 _ hw)⟩
    intro s ha hne
    obtain ⟨j,hj,hju⟩ := h.1.1 _ ha hne
    by_cases e : j = i
    · subst j
      exact ⟨x,hn _ ha hj,mem_insert_self _ _⟩
    exact ⟨j,hj,mem_insert_of_mem (mem_erase.mpr ⟨e,hju⟩)⟩
  have hsum := h.2 V hv
  unfold V at hsum
  rw [sum_insert nx,← add_sum_erase U _ hi] at hsum
  omega

lemma support_mem (uc : IsUnionClosed A) (he : ∅ ∈ A)
    {B : Finset (Finset n)} (h : B ⊆ A) : support B ∈ A := by
  unfold support
  induction B using Finset.induction_on with
  | empty => simpa
  | @insert s B hs ih =>
    rw [Finset.biUnion_insert]
    exact uc _ (h (mem_insert_self _ _)) _ (ih (Subset.trans (subset_insert _ _) h))

def floorRow (A : Finset (Finset n)) (x : n) := support (A.filter (x ∉ ·))

lemma missed (x : n) : x ∉ floorRow A x := by
  intro hx
  obtain ⟨s,hs,h⟩ := mem_biUnion.mp hx
  exact (mem_filter.mp hs).2 h

lemma floor_le {s : Finset n} (hs : s ∈ A) {x : n} (h : x ∉ s) : s ⊆ floorRow A x :=
  fun _ hi ↦ mem_biUnion.mpr ⟨s,mem_filter.mpr ⟨hs,h⟩,hi⟩

lemma Separates.inj (sp : Separates A) : Set.InjOn (floorRow A) (↑(support A)) := by
    intro x hx y hy hxy
    by_contra hn
    apply sp x hx y hy hn
    ext s
    simp only [mem_filter]
    constructor
    · rintro ⟨hs,hx⟩
      refine ⟨hs,?_⟩
      by_contra ns
      have xmem := floor_le hs ns hx
      rw [← hxy] at xmem
      exact missed _ xmem
    · rintro ⟨hs,hy⟩
      refine ⟨hs,?_⟩
      by_contra ns
      have ymem := floor_le hs ns hy
      rw [hxy] at ymem
      exact missed _ ymem

theorem Best.fullRow (h : Best A U) (sp : Separates A) (uc : IsUnionClosed A)
    (he : ∅ ∈ A) :
    (support A).card - U.card + 1 ≤ (A.filter fun s ↦ s ∩ U = U).card := by
  let d := support A \ U
  have inj : Set.InjOn (floorRow A) (↑d) := sp.inj.mono (fun _ h ↦ (mem_sdiff.mp h).1)
  have ss : insert (support A) (d.image (floorRow A)) ⊆ A.filter fun s ↦ s ∩ U = U := by
    intro s hs
    rcases mem_insert.mp hs with rfl|hs
    · exact mem_filter.mpr ⟨support_mem uc he Subset.rfl,inter_eq_right.mpr h.1.support_sub⟩
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hs
    refine mem_filter.mpr ⟨support_mem uc he (filter_subset _ _),inter_eq_right.mpr ?_⟩
    intro i hi
    obtain ⟨t,ht,h₁,h₂⟩ := h.witness sp _ hi hx
    exact floor_le ht h₂ h₁
  have nm : support A ∉ d.image (floorRow A) := by
    intro hmem
    obtain ⟨x,hx,hx'⟩ := mem_image.mp hmem
    apply missed (A:=A) x
    rw [hx']
    exact (mem_sdiff.mp hx).1
  have le := card_le_card ss
  rwa [card_insert_of_notMem nm,card_image_of_injOn inj,show d.card = _ from
    card_sdiff_of_subset h.1.support_sub] at le


end TransversalTrace


open Finset
namespace FranklQuant

variable {n : Type*} [DecidableEq n]
variable {A : Finset (Finset n)} {U : Finset n} {q : ℕ}

def size (A : Finset (Finset n)) (U b : Finset n) : ℕ :=
  (A.filter fun s ↦ s ∩ U = b).card

/-- Remove the one mandatory representative of each trace and the extra
q full-trace representatives. -/
def extra (A : Finset (Finset n)) (U : Finset n) (q : ℕ) (b : Finset n) : ℕ :=
  size A U b - 1 - if b = U then q else 0

def degree (U : Finset n) (w : Finset n → ℕ) (i : n) : ℕ :=
  ∑ b ∈ U.powerset, if i ∈ b then w b else 0

def large (w : Finset n → ℕ) (b : Finset n) : ℕ :=
  if 2 ≤ b.card then w b else 0

lemma decompose (hfull : ∀ b ⊆ U, 0 < size A U b)
    (htop : q+1 ≤ size A U U) {b : Finset n} (hb : b ∈ U.powerset) :
    size A U b = 1 + (if b = U then q else 0) + extra A U q b := by
  have := hfull _ (mem_powerset.mp hb)
  unfold extra
  by_cases e : b = U
  · subst b
    simp only [↓reduceIte]
    omega
  · simp only [e,↓reduceIte]
    omega

lemma zero_extra (hzero : ∀ s ∈ A, s ∩ U = ∅ → s = ∅) : extra A U q ∅ = 0 := by
  have z : size A U ∅ ≤ 1 := by
    apply card_le_one.mpr
    intro s hs t ht
    exact (hzero _ (mem_filter.mp hs).1 (mem_filter.mp hs).2).trans
      (hzero _ (mem_filter.mp ht).1 (mem_filter.mp ht).2).symm
  unfold extra
  omega

lemma decompose_card (hfull : ∀ b ⊆ U, 0 < size A U b)
    (htop : q+1 ≤ size A U U) :
    A.card = 2^U.card + q + ∑ b ∈ U.powerset, extra A U q b := by
  calc
    _ = ∑ b ∈ U.powerset, size A U b :=
      card_eq_sum_card_fiberwise (f:=fun s ↦ s ∩ U) (fun _ _ ↦ mem_powerset.mpr inter_subset_right)
    _ = ∑ b ∈ U.powerset, (1 + (if b = U then q else 0) + extra A U q b) :=
      sum_congr rfl (fun _ hb ↦ decompose hfull htop hb)
    _ = _ := by simp [sum_add_distrib]

lemma incidence_count {i : n} (hi : i ∈ U) :
    (U.powerset.filter fun b ↦ i ∈ b).card = 2^(U.card-1) := by
  have e : (U.powerset.filter fun b ↦ i ∈ b) = (U.erase i).powerset.image (insert i) := by
    ext b
    constructor
    · intro hb
      obtain ⟨h,mem⟩ := mem_filter.mp hb
      exact mem_image.mpr ⟨b.erase i, mem_powerset.mpr (erase_subset_erase _ (mem_powerset.mp h)),
        insert_erase mem⟩
    · intro hb
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hb
      exact mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hi
        ((mem_powerset.mp ha).trans (erase_subset _ _))),mem_insert_self _ _⟩
  rw [e,card_image_iff.mpr, card_powerset, card_erase_of_mem hi]
  intro b hb c hc he
  have bb : i ∉ b := fun h ↦ notMem_erase i U (mem_powerset.mp hb h)
  have cc : i ∉ c := fun h ↦ notMem_erase i U (mem_powerset.mp hc h)
  simpa only [erase_insert bb,erase_insert cc] using congrArg (fun s : Finset n ↦ s.erase i) he

lemma decompose_degree (hfull : ∀ b ⊆ U, 0 < size A U b)
    (htop : q+1 ≤ size A U U) {i : n} (hi : i ∈ U) :
    (A.filter fun s ↦ i ∈ s).card = 2^(U.card-1)+q+degree U (extra A U q) i := by
  let P := U.powerset.filter fun b ↦ i ∈ b
  have hP : U ∈ P := mem_filter.mpr ⟨mem_powerset_self U,hi⟩
  have hp : (A.filter fun s ↦ i ∈ s) = (A.filter fun s ↦ s ∩ U ∈ P) := by
    ext s
    simp [P,hi]
  rw [hp,← sum_card_fiberwise_eq_card_filter A P (fun s ↦ s ∩ U)]
  change (∑ b ∈ P, size A U b) = _
  calc
    _ = ∑ b ∈ P, (1 + (if b = U then q else 0) + extra A U q b) :=
      sum_congr rfl (fun _ hb ↦ decompose hfull htop (mem_filter.mp hb).1)
    _ = _ := by
      have card : P.card = 2^(U.card-1) := incidence_count hi
      rw [degree,← sum_filter]
      simp only [sum_add_distrib,sum_const,nsmul_eq_mul,Nat.cast_id,mul_one,
        sum_ite_eq',if_pos hP,card]
      rfl

lemma le_degree (hfull : ∀ b ⊆ U, 0 < (A.filter fun s ↦ s ∩ U = b).card)
    (htop : q+1 ≤ (A.filter fun s ↦ s ∩ U = U).card) {i : n} (hi : i ∈ U) :
    2^(U.card-1)+q ≤ (A.filter fun s ↦ i ∈ s).card := by
  rw [decompose_degree hfull htop hi]
  omega

lemma sum_degree (U : Finset n) (w : Finset n → ℕ) :
    (∑ i ∈ U, degree U w i) = ∑ b ∈ U.powerset, b.card * w b := by
  unfold degree
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro b hb
  rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr (mem_powerset.mp hb)]
  simp

lemma charge {w : Finset n → ℕ} (h : w ∅ = 0) (U : Finset n) :
    2*(∑ b ∈ U.powerset, w b) + (∑ i ∈ U, degree U (large w) i) ≤
      2*(∑ i ∈ U, degree U w i) := by
  rw [sum_degree,sum_degree, mul_sum, mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro b _
  unfold large
  split
  · have hl := Nat.mul_le_mul_right (w b) (by assumption : 2 ≤ b.card)
    omega
  · by_cases e : b.card = 0
    · rw [card_eq_zero.mp e,h]; simp
    · rw [show b.card = 1 by omega]; simp

omit [DecidableEq n] in
lemma singleton_if_le {b : Finset n} {i : n} (hi : i ∈ b) (hc : b.card ≤ 1) :
    b = {i} := eq_singleton_iff_unique_mem.mpr ⟨hi,fun _ hm ↦ card_le_one.mp hc _ hm _ hi⟩

lemma degree_large {i : n} (w : Finset n → ℕ) (hi : i ∈ U) :
    degree U w i = degree U (large w) i + w {i} := by
  have singleton : ({i} : Finset n) ∈ U.powerset := mem_powerset.mpr (singleton_subset_iff.mpr hi)
  have h : (∑ b ∈ U.powerset, if b = {i} then w {i} else 0) = w {i} := by
    simp [singleton]
  conv_rhs => rw [← h]
  unfold degree
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro b hb
  by_cases e : b = {i}
  · subst b; simp [large]
  · by_cases m : i ∈ b
    · have hc : 2 ≤ b.card := by
        by_contra! h'
        exact e (singleton_if_le m (by omega))
      simp [e,m,large,hc]
    · simp [e,m]

lemma many_extra {i : n} (_hi : i ∈ U)
    (lots : 2^(U.card-2) ≤ (U.powerset.filter fun b ↦ i ∈ b ∧ 2 ≤ size A U b).card) :
    2^(U.card-2) ≤ degree U (large (extra A U q)) i + 2 := by
  let R := U.powerset.filter fun b ↦ i ∈ b ∧ 2 ≤ size A U b
  let T := (R.erase {i}).erase U
  have ht : T ⊆ U.powerset := (erase_subset _ _).trans
    ((erase_subset _ _).trans (filter_subset _ _))
  have htcard : R.card ≤ T.card + 2 := by
    have cut (S : Finset (Finset n)) (T) : S.card ≤ (S.erase T).card + 1 := by
      by_cases h : T ∈ S
      · exact (card_erase_add_one h).symm.le
      · rw [erase_eq_of_notMem h]; omega
    have h1 := cut R {i}
    have h2 := cut (R.erase {i}) U
    unfold T
    omega
  have lower : T.card ≤ degree U (large (extra A U q)) i := by
    calc
      _ = ∑ _ ∈ T, (1:ℕ) := by simp
      _ ≤ ∑ b ∈ T, if i ∈ b then large (extra A U q) b else 0 := by
        apply sum_le_sum
        intro b hb
        obtain ⟨ne,hb⟩ := mem_erase.mp hb
        obtain ⟨ns,hb⟩ := mem_erase.mp hb
        obtain ⟨hb',hsize⟩ := (mem_filter.mp hb).2
        have hc : 2 ≤ b.card := by
          by_contra! he
          exact ns (singleton_if_le hb' (by omega))
        simp only [hb',large,hc,extra,ne,↓reduceIte]
        omega
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg ht (fun _ _ _ ↦ Nat.zero_le _)
  exact le_trans lots (htcard.trans (Nat.add_le_add_right lower 2))

/-- Sharpened minimum-cover inequality. Here h is the allowed excess
above 2^(k−1)+q in each coordinate, where k is the size of U. -/
theorem expansion {h : ℕ} (_hk : 2 ≤ U.card)
    (hfull : ∀ b ⊆ U, 0 < (A.filter fun s ↦ s ∩ U = b).card)
    (hzero : ∀ s ∈ A, s ∩ U = ∅ → s = ∅)
    (htop : q+1 ≤ (A.filter fun s ↦ s ∩ U = U).card)
    (hdup : ∀ i ∈ U, 2 ≤ (A.filter fun s ↦ s ∩ U = {i}).card →
      2^(U.card-2) ≤ (U.powerset.filter fun b ↦ i ∈ b ∧ 2 ≤ (A.filter fun s ↦ s ∩ U = b).card).card)
    (hf : ∀ i ∈ U, (A.filter fun s ↦ i ∈ s).card ≤ 2^(U.card-1)+q+h) :
    2*A.card + U.card * min h (2^(U.card-2)-2) ≤ 2 * (2^U.card+q+U.card*h) := by
  let w := extra A U q
  let M := min h (2^(U.card-2)-2)
  have bound : ∀ i ∈ U, degree U w i ≤ h := by
    intro i hi
    have t := hf _ hi
    rw [decompose_degree hfull htop hi] at t
    exact Nat.le_of_add_le_add_left t
  have each : ∀ i ∈ U, degree U w i + M ≤ h + degree U (large w) i := by
    intro i hi
    by_cases hw : w {i} = 0
    · rw [degree_large w hi,hw]
      unfold M
      omega
    have hs : 2 ≤ (A.filter fun s ↦ s ∩ U = {i}).card := by
      unfold w extra size at hw
      omega
    have hc : 2^(U.card-2) ≤ degree U (large w) i + 2 :=
      many_extra (q:=q) (A:=A) hi (hdup _ hi hs)
    have l := bound _ hi
    unfold M
    omega
  have sum := sum_le_sum each
  have sum' : (∑ i ∈ U, degree U w i) ≤ ∑ _ ∈ U, h := sum_le_sum bound
  simp only [sum_add_distrib, sum_const,nsmul_eq_mul,Nat.cast_id] at sum sum'
  have c : 2*(∑ b ∈ U.powerset, w b) + (∑ i ∈ U, degree U (large w) i) ≤
      2*(∑ i ∈ U, degree U w i) := charge (zero_extra hzero) U
  rw [decompose_card hfull htop]
  change 2*(2^U.card + q + ∑ b ∈ U.powerset, w b) + U.card*M ≤ _
  omega

end FranklQuant



open Finset
namespace FranklQuant

variable {n : Type*} [DecidableEq n]
variable {A : Finset (Finset n)} {U : Finset n} {q : ℕ}

def Duplication (A : Finset (Finset n)) (U : Finset n) : Prop :=
  ∀ ⦃b : Finset n⦄, 2 ≤ (A.filter fun s ↦ s ∩ U = b).card →
    2^(U.card - 1 - b.card) ≤
      (U.powerset.filter fun j ↦ b ⊆ j ∧ 2 ≤ (A.filter fun s ↦ s ∩ U = j).card).card

/-- Every point in a duplicated trace has to support all the distinct
forced repetitions, with a possible overlap at the full trace. -/
lemma rank_cost (hdup : Duplication A U) {b : Finset n} (hb : 2 ≤ size A U b) {i : n}
    (hi : i ∈ b) : 2^(U.card-1-b.card) ≤ degree U (extra A U q) i + 1 := by
  let R := U.powerset.filter fun j ↦ b ⊆ j ∧ 2 ≤ size A U j
  have p : R.card ≤ (R.erase U).card + 1 := by
    by_cases e : U ∈ R
    · exact (card_erase_add_one e).symm.le
    · rw [erase_eq_of_notMem e]; omega
  have sub : R.erase U ⊆ U.powerset := (erase_subset _ _).trans (filter_subset _ _)
  have c : (R.erase U).card ≤ degree U (extra A U q) i := by
    calc
      _ = ∑ _ ∈ R.erase U, (1:ℕ) := by simp
      _ ≤ ∑ j ∈ R.erase U, if i ∈ j then extra A U q j else 0 := by
        apply sum_le_sum
        intro j hj
        obtain ⟨ne,hj'⟩ := mem_erase.mp hj
        obtain ⟨bj,hs⟩ := (mem_filter.mp hj').2
        rw [if_pos (bj hi),extra,if_neg ne]
        omega
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ ↦ Nat.zero_le _)
  exact (hdup hb).trans (p.trans (Nat.add_le_add_right c 1))

/-- If the excess is too small to support a duplicate of rank below r,
all additional membership passes through cells of rank at least r. -/
theorem rank_bound {h r : ℕ}
    (hfull : ∀ b ⊆ U, 0 < (A.filter fun s ↦ s ∩ U = b).card)
    (hzero : ∀ s ∈ A, s ∩ U = ∅ → s = ∅)
    (htop : q+1 ≤ (A.filter fun s ↦ s ∩ U = U).card)
    (hdup : Duplication A U)
    (hf : ∀ i ∈ U, (A.filter fun s ↦ i ∈ s).card ≤ 2^(U.card-1)+q+h)
    (hh : h+1 < 2^(U.card-r)) :
    r*A.card ≤ r*(2^U.card+q)+U.card*h := by
  let w := extra A U q
  have bound : ∀ i ∈ U, degree U w i ≤ h := by
    intro i hi
    have f := hf _ hi
    rw [decompose_degree hfull htop hi] at f
    exact Nat.le_of_add_le_add_left f
  have hi : ∀ b ∈ U.powerset, r*w b ≤ b.card*w b := by
    intro b hb
    by_cases hw : w b = 0
    · rw [hw,mul_zero,mul_zero]
    have ne : b ≠ ∅ := fun he ↦ hw (he.symm ▸ (zero_extra (q:=q) hzero))
    obtain ⟨i,im⟩ := nonempty_iff_ne_empty.mpr ne
    have hc : 2 ≤ size A U b := by unfold w extra at hw; omega
    have d := rank_cost (q:=q) hdup hc im
    have e := bound _ (mem_powerset.mp hb im)
    have lb : r ≤ b.card := by
      by_contra! lt
      have exp : 2^(U.card-r) ≤ 2^(U.card-1-b.card) :=
        Nat.pow_le_pow_right (by decide) (by omega)
      unfold w at e
      omega
    exact Nat.mul_le_mul_right _ lb
  rw [decompose_card hfull htop,mul_add]
  apply Nat.add_le_add_left
  rw [mul_sum]
  apply (sum_le_sum hi).trans
  rw [← sum_degree]
  have hu : (∑ i ∈ U, degree U w i) ≤ ∑ _ ∈ U, h := sum_le_sum bound
  simpa using hu

lemma twice_power {k : ℕ} (hk : 0 < k) : 2^k = 2 * 2^(k-1) := by
  calc
    _ = 2^((k-1)+1) := by rw [Nat.sub_add_cancel hk]
    _ = _ := pow_succ' _ _

/-- Any counterexample has excess at least 2^⌊k/2⌋ − 1, k = |U|. -/
theorem floorlog_bound (hk : 2 ≤ U.card)
    (hfull : ∀ b ⊆ U, 0 < (A.filter fun s ↦ s ∩ U = b).card)
    (hzero : ∀ s ∈ A, s ∩ U = ∅ → s = ∅)
    (htop : q+1 ≤ (A.filter fun s ↦ s ∩ U = U).card)
    (hdup : Duplication A U)
    (hrare : ∀ i ∈ U, 2*(A.filter fun s ↦ i ∈ s).card < A.card) :
    2^U.card + 2*q + 2*2^(U.card/2) ≤ A.card+1 := by
  let k := U.card
  let r := k - k/2
  let h := (A.card-1)/2 - (2^(k-1)+q)
  have hk' : 2 ≤ k := hk
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < U.card by omega)
  have freq := le_degree hfull htop hi
  have e := hrare _ hi
  have t := twice_power (show 0 < k by omega)
  have f : ∀ i ∈ U, (A.filter fun s ↦ i ∈ s).card ≤ 2^(U.card-1)+q+h := by
    intro j hj
    have b := hrare _ hj
    unfold h k
    omega
  have lower : 2^(U.card-r) ≤ h+1 := by
    by_contra! hh
    have hr := rank_bound hfull hzero htop hdup f hh
    have kp : U.card ≤ r*2 := by unfold r k; omega
    have d1 := Nat.mul_le_mul_right h kp
    rw [mul_assoc r 2 h] at d1
    have lower' : 2^U.card + q + 2*h < A.card := by
      unfold h k
      unfold k at t
      omega
    have d2 := Nat.mul_lt_mul_of_pos_left lower' (show 0 < r by unfold r; omega)
    rw [mul_add r (2^U.card+q)] at d2
    omega
  rw [show U.card-r = U.card/2 by unfold r k; omega] at lower
  unfold h k at lower
  unfold k at t
  omega

end FranklQuant



open Finset

namespace FranklBoxes

variable {ι : Type*}

private lemma amgm {J : Finset ι} {z : ι → ℝ} {p : ℝ} (hp : 0 < p)
    (hz : ∀ j ∈ J, 0 ≤ z j) (hs : (∑ j ∈ J, z j) ≤ J.card * p) :
    (∏ j ∈ J, z j) ≤ p^J.card := by
  have h : (∑ j ∈ J, (z j / p - 1)) ≤ 0 := by
    rw [sum_sub_distrib, ← sum_div, sub_nonpos]
    simpa using (div_le_iff₀ hp).mpr hs
  calc
    _ ≤ ∏ j ∈ J, p * Real.exp (z j / p - 1) := by
      refine prod_le_prod hz ?_
      intro j _
      rw [mul_comm,← div_le_iff₀ hp]
      simpa using Real.add_one_le_exp (z j / p - 1)
    _ = p^J.card * Real.exp (∑ j ∈ J, (z j / p - 1)) := by
      rw [prod_mul_distrib, prod_const, Real.exp_sum]
    _ ≤ p^J.card * 1 := mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr h) (by positivity)
    _ = _ := mul_one _

private lemma box_side {I J : Finset ι} {A C : ι → ℕ} {a t : ℕ}
    (hJ : J ⊆ I) (ha : 0 < a) (ht : 0 < t)
    (hc : ∀ j ∈ I, 0 < C j) (hac : ∀ j ∈ I, A j ≤ C j)
    (ha' : a^J.card ≤ ∏ j ∈ I, A j)
    (hs : (∑ j ∈ J, (A j : ℝ) / C j) ≤ J.card * ((a : ℝ)/t)) :
    t^J.card ≤ ∏ j ∈ I, C j := by
  classical
  have hp : 0 < (a : ℝ) / t := by positivity
  have h : (a : ℝ)^J.card ≤ (∏ j ∈ I, (C j : ℝ)) * ((a : ℝ)/t)^J.card := by
    calc
      _ ≤ ∏ j ∈ I, (A j : ℝ) := by exact_mod_cast ha'
      _ ≤ ∏ j ∈ I, (C j : ℝ) * (if j ∈ J then (A j : ℝ) / C j else 1) := by
        apply prod_le_prod (by intros; positivity)
        intro j hj
        by_cases e : j ∈ J
        · have c : 0 < (C j : ℝ) := by exact_mod_cast hc _ hj
          rw [if_pos e, mul_div_cancel₀ _ c.ne']
        · rw [if_neg e, mul_one]
          exact_mod_cast hac _ hj
      _ = (∏ j ∈ I, (C j : ℝ)) * ∏ j ∈ J, (A j : ℝ) / C j := by
        rw [prod_mul_distrib, ← prod_filter, filter_mem_eq_inter, inter_eq_right.mpr hJ]
      _ ≤ _ := mul_le_mul_of_nonneg_left (amgm hp (by intros; positivity) hs) (by positivity)
  have h' : (t : ℝ)^J.card ≤ ∏ j ∈ I, (C j : ℝ) := by
    apply le_of_mul_le_mul_right _ (pow_pos hp J.card)
    rw [← mul_pow, mul_div_cancel₀ _ (by positivity : (t : ℝ) ≠ 0)]
    exact h
  exact_mod_cast h'

private lemma box_split {I J : Finset ι} {A B C : ι → ℕ} {a b : ℕ}
    (hJ : J ⊆ I) (ha : 0 < a) (hb : 0 < b)
    (hc : ∀ j ∈ I, 0 < C j)
    (hac : ∀ j ∈ I, A j ≤ C j)
    (hbc : ∀ j ∈ I, B j ≤ C j)
    (hs : ∀ j ∈ J, A j + B j ≤ C j)
    (ha' : a^J.card ≤ ∏ j ∈ I, A j)
    (hb' : b^J.card ≤ ∏ j ∈ I, B j) :
    (a+b)^J.card ≤ ∏ j ∈ I, C j := by
  have ht : 0 < a+b := by omega
  have balance : (∑ j ∈ J, (A j : ℝ) / C j) + (∑ j ∈ J, (B j : ℝ) / C j) ≤ J.card := by
    rw [← sum_add_distrib]
    calc
      _ ≤ ∑ _ ∈ J, (1:ℝ) := by
        apply sum_le_sum
        intro j hj
        have c : 0 < (C j : ℝ) := by exact_mod_cast hc _ (hJ hj)
        rw [← add_div, div_le_one c]
        exact_mod_cast hs _ hj
      _ = _ := by simp
  have split : J.card * ((a : ℝ) / ↑(a+b)) + J.card * ((b : ℝ) / ↑(a+b)) = J.card := by
    rw [← mul_add, ← add_div, ← Nat.cast_add, div_self (by positivity), mul_one]
  by_cases e : (∑ j ∈ J, (A j : ℝ) / C j) ≤ J.card * ((a : ℝ)/↑(a+b))
  · exact box_side hJ ha ht hc hac ha' e
  · exact box_side hJ hb ht hc hbc hb' (by linarith)

variable {n : Type*} [DecidableEq n]

def widths (T : Finset (Finset n)) (X : ι → Finset n) (j : ι) : ℕ :=
  (T.image fun s ↦ s ∩ X j).card

lemma widths_pos {T : Finset (Finset n)} (h : T.Nonempty) (X : ι → Finset n) (j : ι) :
    0 < widths T X j := card_pos.mpr (h.image _)

lemma widths_mono {T T' : Finset (Finset n)} (h : T ⊆ T') (X : ι → Finset n) (j : ι) :
    widths T X j ≤ widths T' X j := card_le_card (image_mono _ h)

lemma widths_split (T : Finset (Finset n)) (X : ι → Finset n) {j : ι} {x : n}
    (hx : x ∈ X j) :
    widths (T.filter fun s ↦ x ∈ s) X j + widths (T.filter fun s ↦ x ∉ s) X j ≤
      widths T X j := by
  let A := T.filter fun s ↦ x ∈ s
  let B := T.filter fun s ↦ x ∉ s
  let f := fun s : Finset n ↦ s ∩ X j
  have d : Disjoint (A.image f) (B.image f) := by
    rw [disjoint_left]
    intro y hya hyb
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hya
    obtain ⟨b,hb,e⟩ := mem_image.mp hyb
    have h : x ∈ f a := mem_inter.mpr ⟨(mem_filter.mp ha).2,hx⟩
    rw [← e] at h
    exact (mem_filter.mp hb).2 (mem_inter.mp h).1
  change (A.image f).card + (B.image f).card ≤ (T.image f).card
  rw [← card_union_of_disjoint d, ← image_union]
  exact card_le_card (image_mono _ (union_subset (filter_subset _ _) (filter_subset _ _)))

/-- A uniform projection inequality. The masks only need to cover variable
coordinates of T. Both the exponent and the number of masks may be zero. -/
theorem projection_bound {T : Finset (Finset n)} {I : Finset ι} {X : ι → Finset n} {r : ℕ}
    (ht : T.Nonempty)
    (h : ∀ s ∈ T, ∀ t ∈ T, ∀ x ∈ s, x ∉ t → r ≤ (I.filter fun j ↦ x ∈ X j).card) :
    T.card^r ≤ ∏ j ∈ I, widths T X j := by
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    have hc : ∀ j ∈ I, 0 < widths T X j := fun j _ ↦ widths_pos ht _ _
    by_cases e : T.card ≤ 1
    · have v := card_pos.mpr ht
      rw [show T.card = 1 by omega, one_pow]
      exact one_le_prod hc
    obtain ⟨s,hs,t,ht',x,hx,hxt⟩ :
        ∃ s ∈ T, ∃ t ∈ T, ∃ x ∈ s, x ∉ t := by
      by_contra! h'
      apply e
      apply card_le_one.mpr
      intro s hs t ht'
      exact Subset.antisymm (fun _ h₁ ↦ h' _ hs _ ht' _ h₁) (fun _ h₂ ↦ h' _ ht' _ hs _ h₂)
    obtain ⟨J,hj,ej⟩ := exists_subset_card_eq (h s hs t ht' x hx hxt)
    let A := T.filter fun a ↦ x ∈ a
    let B := T.filter fun a ↦ x ∉ a
    have ha : A.Nonempty := ⟨s,mem_filter.mpr ⟨hs,hx⟩⟩
    have hb : B.Nonempty := ⟨t,mem_filter.mpr ⟨ht',hxt⟩⟩
    have sa : A ⊂ T := filter_ssubset.mpr ⟨t,ht',hxt⟩
    have sb : B ⊂ T := filter_ssubset.mpr ⟨s,hs,not_not.mpr hx⟩
    have ia := ih A sa ha (fun _ h₁ _ h₂ ↦ h _ (sa.1 h₁) _ (sa.1 h₂))
    have ib := ih B sb hb (fun _ h₁ _ h₂ ↦ h _ (sb.1 h₁) _ (sb.1 h₂))
    have tc : A.card + B.card = T.card := card_filter_add_card_filter_not (fun a ↦ x ∈ a)
    rw [← ej,← tc]
    rw [← ej] at ia ib
    exact box_split (hj.trans (filter_subset _ _)) (card_pos.mpr ha) (card_pos.mpr hb)
      hc (fun j _ ↦ widths_mono sa.1 _ j) (fun j _ ↦ widths_mono sb.1 _ j)
      (fun j hm ↦ widths_split T X (mem_filter.mp (hj hm)).2) ia ib

end FranklBoxes



open Finset UnionClosed FranklBoxes
namespace FranklQuant

variable {n : Type*} [DecidableEq n]
variable {A : Finset (Finset n)} {U c b : Finset n} {q : ℕ}

def rows (A : Finset (Finset n)) (U b : Finset n) := A.filter fun s ↦ s ∩ U = b

def mask (A : Finset (Finset n)) (U b : Finset n) :=
  (A.biUnion id).filter fun x ↦ ∃ r ∈ A, r ∩ U = b ∧ x ∉ r

lemma extend (uc : IsUnionClosed A) (h : c ⊆ b) {s t : Finset n}
    (hs : s ∈ rows A U c) (ht : t ∈ rows A U b) : s ∪ t ∈ rows A U b := by
  obtain ⟨hs,es⟩ := mem_filter.mp hs
  obtain ⟨ht,et⟩ := mem_filter.mp ht
  exact mem_filter.mpr ⟨uc s hs t ht,by rw [union_inter_distrib_right,es,et,union_eq_right.mpr h]⟩

/-- Membership in all rows of a larger cell containing a given row
recovers its projection on the coordinates avoidable in that larger cell. -/
lemma encode (uc : IsUnionClosed A) (h : c ⊆ b) (hb : 0 < size A U b) :
    widths (rows A U c) (mask A U) b ≤ 2^(size A U b - 1) := by
  let B := rows A U b
  obtain ⟨m,hm,hmax⟩ := exists_max_image B card (card_pos.mp hb)
  change _ ≤ 2^(B.card-1)
  rw [← incidence_count hm]
  apply card_le_card_of_surjOn
    (fun p ↦ (mask A U b).filter fun x ↦ ∀ r ∈ p, x ∈ r)
  intro y hy
  obtain ⟨s,hs,rfl⟩ := mem_image.mp hy
  have sm : s ⊆ m := by
    have hu := extend uc h hs hm
    have e : m = s ∪ m := eq_of_subset_of_card_le subset_union_right (hmax _ hu)
    exact union_eq_right.mp e.symm
  refine ⟨B.filter fun r ↦ s ⊆ r,mem_filter.mpr ⟨mem_powerset.mpr (filter_subset _ _),
    mem_filter.mpr ⟨hm,sm⟩⟩,?_⟩
  ext x
  rw [mem_filter,mem_inter]
  constructor
  · rintro ⟨hx,all⟩
    obtain ⟨t,ht,et,hxt⟩ := (mem_filter.mp hx).2
    have ht' : t ∈ rows A U b := mem_filter.mpr ⟨ht,et⟩
    have hx' := all _ (mem_filter.mpr ⟨extend uc h hs ht',subset_union_left⟩)
    exact ⟨(mem_union.mp hx').resolve_right hxt,hx⟩
  · rintro ⟨hx,hxm⟩
    exact ⟨hxm,fun r hr ↦ (mem_filter.mp hr).2 hx⟩

def upper (U c : Finset n) :=
  ((U.powerset.filter fun b ↦ c ⊆ b).erase c).erase U

def upperCost (U c : Finset n) (w : Finset n → ℕ) :=
  ∑ b ∈ upper U c, w b

def Avoids (A : Finset (Finset n)) (U c : Finset n) (M : ℕ) : Prop :=
  ∀ s ∈ A, ∀ t ∈ A, s ∩ U = c → t ∩ U = c → ∀ x ∈ s, x ∉ t →
    M ≤ (U.powerset.filter fun b ↦ c ⊆ b ∧ ∃ r ∈ A, r ∩ U = b ∧ x ∉ r).card

private lemma cut (S : Finset (Finset n)) (t : Finset n) :
    S.card ≤ (S.erase t).card + 1 := by
  by_cases h : t ∈ S
  · exact (card_erase_add_one h).symm.le
  · rw [erase_eq_of_notMem h]; omega

lemma coverage {M : ℕ} (ha : Avoids A U c M) :
    ∀ s ∈ rows A U c, ∀ t ∈ rows A U c, ∀ x ∈ s, x ∉ t →
      M-2 ≤ ((upper U c).filter fun b ↦ x ∈ mask A U b).card := by
  intro s hs t ht x hx hxt
  obtain ⟨hs,es⟩ := mem_filter.mp hs
  obtain ⟨ht,et⟩ := mem_filter.mp ht
  let R := U.powerset.filter fun b ↦ c ⊆ b ∧ ∃ r ∈ A, r ∩ U = b ∧ x ∉ r
  have hm : M ≤ R.card := ha _ hs _ ht es et _ hx hxt
  have hs' : (R.erase c).erase U ⊆ ((upper U c).filter fun b ↦ x ∈ mask A U b) := by
    intro b hb
    obtain ⟨nu,hb⟩ := mem_erase.mp hb
    obtain ⟨nc,hb⟩ := mem_erase.mp hb
    obtain ⟨pb,cb,w⟩ := mem_filter.mp hb
    exact mem_filter.mpr ⟨mem_erase.mpr ⟨nu,mem_erase.mpr ⟨nc,mem_filter.mpr ⟨pb,cb⟩⟩⟩,
      mem_filter.mpr ⟨mem_biUnion.mpr ⟨s,hs,hx⟩,w⟩⟩
  have h1 := cut R c
  have h2 := cut (R.erase c) U
  exact le_trans (by omega) (card_le_card hs')

/-- For any cell of multiplicity z whose varying coordinates can each be
avoided in M supersets, the strict upper cells excluding U need at least
(M−2)·log₂ z extra members. -/
theorem multiplicity_cost {M : ℕ} (uc : IsUnionClosed A)
    (hfull : ∀ b ⊆ U, 0 < size A U b)
    (hc : c ⊆ U) (ha : Avoids A U c M) :
    (size A U c)^(M-2) ≤ 2^(upperCost U c (extra A U q)) := by
  have h := projection_bound (card_pos.mp (hfull c hc)) (coverage ha)
  refine h.trans ?_
  unfold upperCost
  rw [← prod_pow_eq_pow_sum]
  apply prod_le_prod'
  intro b hb
  obtain ⟨nu,hb⟩ := mem_erase.mp hb
  obtain ⟨_,hb⟩ := mem_erase.mp hb
  obtain ⟨pb,cb⟩ := mem_filter.mp hb
  rw [extra,if_neg nu,Nat.sub_zero]
  exact encode uc cb (hfull _ (mem_powerset.mp pb))

/-- The x-avoiding family admits a private transversal missing at most one
of U. Restrict this transversal outside c to obtain the lower cover bound. -/
theorem avoids_all (h : TransversalTrace.Least A U) (uc : IsUnionClosed A) (he : ∅ ∈ A)
    (hc : c ⊆ U) : Avoids A U c (2^(U.card-1-c.card)) := by
  intro s _ t ht _ et x _ hxt
  obtain ⟨V,hv,hl,hp,_⟩ := h.avoid x
  let W := V \ c
  have hw : U.card - 1 - c.card ≤ W.card := by
    have sub : V ⊆ W ∪ c := by
      intro a ha
      by_cases e : a ∈ c
      · exact mem_union_right _ e
      · exact mem_union_left _ (mem_sdiff.mpr ⟨ha,e⟩)
    have := (card_le_card sub).trans (card_union_le _ _)
    omega
  have uc' : IsUnionClosed (A.filter fun r ↦ x ∉ r) := by
    intro a ha b hb
    obtain ⟨ha,hxa⟩ := mem_filter.mp ha
    obtain ⟨hb,hxb⟩ := mem_filter.mp hb
    exact mem_filter.mpr ⟨uc _ ha _ hb,by simp [hxa,hxb]⟩
  refine le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) hw) ?_
  rw [← card_powerset]
  apply card_le_card_of_surjOn (fun j ↦ j ∩ W)
  intro J hJ
  have hj := mem_powerset.mp hJ
  have wv : W ⊆ V := sdiff_subset
  obtain ⟨r,hr,hxr,er⟩ : ∃ r ∈ A, x ∉ r ∧ r ∩ V = J := by
    rcases eq_empty_or_nonempty J with rfl|hn
    · exact ⟨∅,he,notMem_empty _,empty_inter _⟩
    obtain ⟨r,hr,er⟩ := hp.represent uc' (hj.trans wv) hn
    exact ⟨r,(mem_filter.mp hr).1,(mem_filter.mp hr).2,er⟩
  refine ⟨(r ∩ U) ∪ c,mem_filter.mpr ⟨mem_powerset.mpr (union_subset inter_subset_right hc),
    subset_union_right,r ∪ t,uc _ hr _ ht,by rw [union_inter_distrib_right,et],
    by simp [hxr,hxt]⟩,?_⟩
  change ((r ∩ U) ∪ c) ∩ W = J
  have d : c ∩ W = ∅ := by ext z; simp [W]
  rw [union_inter_distrib_right,d,union_empty,inter_assoc,inter_eq_right.mpr (wv.trans hv)]
  calc
    _ = (r ∩ V) ∩ W := by rw [inter_assoc,inter_eq_right.mpr wv]
    _ = J := by rw [er,inter_eq_left.mpr hj]

/-- Multiplicity bound for every trace of a minimum transversal. -/
theorem upper_bound (h : TransversalTrace.Least A U) (uc : IsUnionClosed A) (he : ∅ ∈ A)
    (hc : c ⊆ U) :
    (size A U c)^(2^(U.card-1-c.card)-2) ≤ 2^(upperCost U c (extra A U q)) :=
  multiplicity_cost uc (h.full uc he) hc (avoids_all h uc he hc)

lemma upper_degree (w : Finset n → ℕ) (hc : c ⊆ U) {i : n} (hi : i ∈ c) :
    w c + upperCost U c w ≤ degree U w i := by
  have non : c ∉ upper U c := by simp [upper]
  have sub : insert c (upper U c) ⊆ (U.powerset.filter fun j ↦ i ∈ j) := by
    intro j hj
    rcases mem_insert.mp hj with rfl|hj
    · exact mem_filter.mpr ⟨mem_powerset.mpr hc,hi⟩
    obtain ⟨pj,hj⟩ := mem_filter.mp (mem_erase.mp (mem_erase.mp hj).2).2
    exact mem_filter.mpr ⟨pj,hj hi⟩
  rw [degree,← sum_filter,upperCost,← sum_insert non]
  exact sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ ↦ Nat.zero_le _)

/-- Cost in each coordinate, including the original cell. -/
theorem amplified_degree {s : ℕ} (h : TransversalTrace.Least A U) (uc : IsUnionClosed A)
    (he : ∅ ∈ A) (hc : c ⊆ U) {i : n} (hi : i ∈ c)
    (hs : 2^s ≤ size A U c) :
    extra A U q c + s*(2^(U.card-1-c.card)-2) ≤ degree U (extra A U q) i := by
  let r := 2^(U.card-1-c.card)-2
  have h1 : 2^(s*r) ≤ 2^(upperCost U c (extra A U q)) := by
    rw [pow_mul]
    exact (Nat.pow_le_pow_left hs r).trans (upper_bound h uc he hc)
  have h2 : s*r ≤ upperCost U c (extra A U q) :=
    (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h1
  exact (Nat.add_le_add_left h2 _).trans (upper_degree _ hc hi)

end FranklQuant



open Finset UnionClosed

namespace FranklQuant

variable {n : Type*} [DecidableEq n]
variable {A : Finset (Finset n)} {U : Finset n} {q : ℕ}

/-- A singleton with many repetitions drives up the cost of the larger
cells containing that point. Below the cutoff it contributes at most
2^s−1 to the singleton budget. The bound holds for every cutoff. -/
theorem amplified_expansion (s : ℕ) {h : ℕ} (hl : TransversalTrace.Least A U)
    (uc : IsUnionClosed A) (he : ∅ ∈ A)
    (htop : q+1 ≤ (A.filter fun s ↦ s ∩ U = U).card)
    (hf : ∀ i ∈ U, (A.filter fun s ↦ i ∈ s).card ≤ 2^(U.card-1)+q+h) :
    2*A.card + U.card * min (h+1-2^s) (s*(2^(U.card-2)-2)) ≤
      2 * (2^U.card+q+U.card*h) := by
  let w := extra A U q
  let M := min (h+1-2^s) (s*(2^(U.card-2)-2))
  have hfull := hl.full uc he
  have bound : ∀ i ∈ U, degree U w i ≤ h := by
    intro i hi
    have t := hf _ hi
    rw [decompose_degree hfull htop hi] at t
    exact Nat.le_of_add_le_add_left t
  have each : ∀ i ∈ U, degree U w i + M ≤ h + degree U (large w) i := by
    intro i hi
    have b := bound _ hi
    have d := degree_large w hi
    by_cases hs : 2^s ≤ size A U {i}
    · have p := amplified_degree (q:=q) hl uc he (singleton_subset_iff.mpr hi)
        (mem_singleton_self _) hs
      rw [card_singleton,Nat.sub_sub] at p
      change w {i} + s*(2^(U.card-2)-2) ≤ degree U w i at p
      unfold M
      omega
    · have p : w {i} < 2^s := by unfold w extra; omega
      unfold M
      omega
  have sum := sum_le_sum each
  have sum' : (∑ i ∈ U, degree U w i) ≤ ∑ _ ∈ U, h := sum_le_sum bound
  simp only [sum_add_distrib, sum_const,nsmul_eq_mul,Nat.cast_id] at sum sum'
  have c : 2*(∑ b ∈ U.powerset, w b) + (∑ i ∈ U, degree U (large w) i) ≤
      2*(∑ i ∈ U, degree U w i) := charge (zero_extra hl.1.empty_trace) U
  rw [decompose_card hfull htop]
  change 2*(2^U.card + q + ∑ b ∈ U.powerset, w b) + U.card*M ≤ _
  omega

private lemma central_aux (k m : ℕ) (hm : 2*m ≤ k+1) :
    (∑ s ∈ range (m+1), (k+1).choose s * (k+1-2*s)) = (k+1)*k.choose m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ,ih (by omega),Nat.add_one_mul_choose_eq,
      ← mul_add, mul_comm (k+1) (k.choose _),Nat.choose_mul_succ_eq]
    congr 1
    omega

omit [DecidableEq n] in
/-- The total positive part of the imbalance on the cube. -/
lemma central_count (U : Finset n) (hk : 0 < U.card) :
    ∑ c ∈ U.powerset, (U.card-2*c.card) =
      U.card * (U.card-1).choose ((U.card-1)/2) := by
  rw [sum_powerset_apply_card (fun s ↦ U.card-2*s)]
  simp only [nsmul_eq_mul,Nat.cast_id]
  generalize U.card = k at *
  cases k with
  | zero => omega
  | succ k =>
    rw [Nat.succ_sub_one, ← central_aux k (k/2) (by omega)]
    symm
    apply sum_subset (range_mono (by omega))
    intro s _ hn
    rw [mem_range] at hn
    rw [show k+1-2*s = 0 by omega,mul_zero]

/-- For a weight function w, if each low-rank cell has weight at most z,
the surplus of total weight over twice the average degree is bounded by
z times the central binomial coefficient. -/
lemma lower_control (w : Finset n → ℕ) (U : Finset n) (hk : 0 < U.card)
    {z : ℕ} (hz : ∀ c ⊆ U, 2*c.card < U.card → w c ≤ z) :
    U.card*(∑ c ∈ U.powerset, w c) ≤ 2*(∑ i ∈ U, degree U w i) +
      U.card * (U.card-1).choose ((U.card-1)/2) * z := by
  rw [← central_count U hk, sum_degree,mul_sum,mul_sum,sum_mul,← sum_add_distrib]
  apply sum_le_sum
  intro c hc
  rw [← mul_assoc]
  by_cases e : 2*c.card < U.card
  · have h := Nat.mul_le_mul_left (U.card-2*c.card) (hz c (mem_powerset.mp hc) e)
    calc
      _ = (2*c.card+(U.card-2*c.card))*w c := by rw [Nat.add_sub_of_le e.le]
      _ ≤ _ := by rw [add_mul]; exact Nat.add_le_add_left h _
  · exact (Nat.mul_le_mul_right _ (le_of_not_gt e)).trans (Nat.le_add_right _ _)

private lemma power_twice {k : ℕ} (hk : 0 < k) : 2^k = 2 * 2^(k-1) := by
  conv_lhs => rw [← Nat.sub_add_cancel hk,pow_succ']

lemma imbalance (hk : 0 < U.card) (hl : TransversalTrace.Least A U)
    (uc : IsUnionClosed A) (he : ∅ ∈ A)
    (htop : q+1 ≤ (A.filter fun s ↦ s ∩ U = U).card)
    (hrare : ∀ i ∈ U, 2*(A.filter fun s ↦ i ∈ s).card < A.card) :
    2*(∑ i ∈ U, degree U (extra A U q) i) + U.card*(q+1) ≤
      U.card*(∑ c ∈ U.powerset, extra A U q c) := by
  have hfull := hl.full uc he
  have h := decompose_card hfull htop
  have pow := power_twice hk
  let w := extra A U q
  have each : ∀ i ∈ U, 2*degree U w i + (q+1) ≤ ∑ c ∈ U.powerset, w c := by
    intro i hi
    have t := hrare _ hi
    rw [decompose_degree hfull htop hi] at t
    unfold w
    omega
  have s := sum_le_sum each
  simpa only [sum_add_distrib,sum_const,nsmul_eq_mul,Nat.cast_id,← mul_sum,mul_add] using s

/-- There must be a low-rank cell having more than z excess members when
z times the central binomial coefficient does not exceed q. -/
lemma large_cell {z : ℕ} (hk : 0 < U.card) (hl : TransversalTrace.Least A U)
    (uc : IsUnionClosed A) (he : ∅ ∈ A)
    (htop : q+1 ≤ (A.filter fun s ↦ s ∩ U = U).card)
    (hrare : ∀ i ∈ U, 2*(A.filter fun s ↦ i ∈ s).card < A.card)
    (hz : (U.card-1).choose ((U.card-1)/2) * z ≤ q) :
    ∃ c ⊆ U, c.Nonempty ∧ 2*c.card < U.card ∧ z < extra A U q c := by
  by_contra! hn
  have hw : ∀ c ⊆ U, 2*c.card < U.card → extra A U q c ≤ z := by
    intro c hc hlow
    rcases eq_empty_or_nonempty c with rfl|cn
    · rw [zero_extra hl.1.empty_trace]
      omega
    · exact hn _ hc cn hlow
  have l := (imbalance hk hl uc he htop hrare).trans (lower_control _ U hk hw)
  rw [mul_assoc U.card (Nat.choose _ _)] at l
  have t := Nat.mul_lt_mul_of_pos_left (show (U.card-1).choose ((U.card-1)/2) * z < q+1 by omega) hk
  omega

/-- A bound uniform in all possible contrasts z and exponents s. At
z=0, s=1 it gives the baseline exponential obstruction. Taking larger z
uses the number of exterior points to force a higher multiplicity. -/
theorem central_bound {s z : ℕ} (hk : 0 < U.card) (hl : TransversalTrace.Least A U)
    (uc : IsUnionClosed A) (he : ∅ ∈ A)
    (htop : q+1 ≤ (A.filter fun s ↦ s ∩ U = U).card)
    (hrare : ∀ i ∈ U, 2*(A.filter fun s ↦ i ∈ s).card < A.card)
    (hz : (U.card-1).choose ((U.card-1)/2) * z ≤ q) (hs : 2^s ≤ z+2) :
    2^U.card + 2*q + 2*(z+1+s*(2^(U.card/2)-2)) + 1 ≤ A.card := by
  obtain ⟨c,hc,⟨i,hi⟩,hlow,hw⟩ := large_cell hk hl uc he htop hrare hz
  have hc' : 2^s ≤ size A U c := by unfold extra at hw; omega
  have d := amplified_degree (q:=q) hl uc he hc hi hc'
  have r : U.card/2 ≤ U.card-1-c.card := by omega
  have v := Nat.mul_le_mul_left s (Nat.sub_le_sub_right
    (Nat.pow_le_pow_right (by decide : 0 < 2) r) 2)
  have t := hrare _ (hc hi)
  rw [decompose_degree (hl.full uc he) htop (hc hi)] at t
  have p := power_twice hk
  omega


end FranklQuant



open Finset UnionClosed
namespace FranklQuant

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]

omit [DecidableEq ι] in
private lemma union_bound {R : Finset ι} {F : ι → Finset κ} {L : ℕ}
    (h : ∀ i ∈ R, (F i).card ≤ L) : (R.biUnion F).card ≤ R.card * L := by
  have t := sum_le_sum h
  exact (card_biUnion_le).trans (by simpa using t)

/-- Greedy packing with a uniform bound on far-pair intersections. -/
private theorem pack {D : Finset ι} {T : Finset κ} {F : ι → Finset κ} {N : ι → Finset ι}
    {P S L B : ℕ}
    (ht : ∀ x ∈ D, F x ⊆ T) (hs : ∀ x ∈ D, S ≤ (F x).card)
    (hb : ∀ x ∈ D, (N x).card ≤ B) (hrefl : ∀ x ∈ D, x ∈ N x)
    (hover : ∀ x ∈ D, ∀ y ∈ D, y ∉ N x → (F y ∩ F x).card ≤ L)
    (hp : T.card < P * (S-P*L)) : D.card ≤ P*B := by
  by_contra! hd
  have aux : ∀ t ≤ P, ∃ R ⊆ D, R.card = t ∧ t*(S-P*L) ≤ (R.biUnion F).card := by
    intro t ht'
    induction t with
    | zero => exact ⟨∅,empty_subset _,by simp⟩
    | succ t ih =>
      obtain ⟨R,hr,er,old⟩ := ih (by omega)
      have fresh : (R.biUnion N).card < D.card := by
        have h := union_bound (fun x hx ↦ hb x (hr hx))
        exact h.trans_lt ((Nat.mul_le_mul_right B (show R.card ≤ P by omega)).trans_lt hd)
      obtain ⟨y,hy,hn⟩ := exists_mem_notMem_of_card_lt_card fresh
      have hny : ∀ x ∈ R, y ∉ N x := fun x hx e ↦ hn (mem_biUnion.mpr ⟨x,hx,e⟩)
      have ny : y ∉ R := fun e ↦ hny y e (hrefl y hy)
      refine ⟨insert y R,insert_subset hy hr,by rw [card_insert_of_notMem ny,er],?_⟩
      have hOver : (F y ∩ R.biUnion F).card ≤ P*L := by
        have sub : F y ∩ R.biUnion F ⊆ R.biUnion (fun x ↦ F y ∩ F x) := by
          intro a ha
          obtain ⟨hay,ha⟩ := mem_inter.mp ha
          obtain ⟨x,hx,hax⟩ := mem_biUnion.mp ha
          exact mem_biUnion.mpr ⟨x,hx,mem_inter.mpr ⟨hay,hax⟩⟩
        exact (card_le_card sub).trans ((union_bound (fun x hx ↦
          hover _ (hr hx) _ hy (hny x hx))).trans (Nat.mul_le_mul_right L (by omega)))
      have h1 := card_union_add_card_inter (F y) (R.biUnion F)
      have h2 := hs _ hy
      have h3 : P*L ≤ S := by
        by_contra! h
        rw [Nat.sub_eq_zero_of_le h.le,mul_zero] at hp
        omega
      rw [biUnion_insert,Nat.succ_mul]
      omega
  obtain ⟨R,hr,_,large⟩ := aux P le_rfl
  have sub : R.biUnion F ⊆ T := by
    intro a ha
    obtain ⟨x,hx,hax⟩ := mem_biUnion.mp ha
    exact ht _ (hr hx) hax
  exact hp.not_ge (large.trans (card_le_card sub))

variable {n : Type*} [DecidableEq n]
variable {A : Finset (Finset n)} {U : Finset n}

def repeated (A : Finset (Finset n)) (U : Finset n) :=
  U.powerset.filter fun c ↦ 2 ≤ (A.filter fun s ↦ s ∩ U = c).card

def shadows (T : Finset (Finset n)) (c : Finset n) :=
  T.filter fun b ↦ c ⊆ b

lemma forced (h : TransversalTrace.Least A U) (uc : IsUnionClosed A) {c : Finset n}
    (hc : c ∈ repeated A U) :
    2^(U.card-1-c.card) ≤ (shadows (repeated A U) c).card := by
  have e := h.many uc (mem_filter.mp hc).2
  refine e.trans (card_le_card ?_)
  intro b hb
  obtain ⟨pb,cb,tb⟩ := mem_filter.mp hb
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨pb,tb⟩,cb⟩

lemma overlap {c d : Finset n} (hc : c ⊆ U) (hd : d ⊆ U) :
    (shadows (repeated A U) d ∩ shadows (repeated A U) c).card ≤
      2^(U.card-(c ∪ d).card) := by
  have e : U.card - (c ∪ d).card = (U \ (c ∪ d)).card :=
    (card_sdiff_of_subset (union_subset hc hd)).symm
  rw [e, ← card_powerset]
  apply card_le_card_of_surjOn (fun j ↦ (c ∪ d) ∪ j)
  intro b hb
  obtain ⟨hb₁,hb₂⟩ := mem_inter.mp hb
  obtain ⟨hb₁,hdb⟩ := mem_filter.mp hb₁
  have hcb := (mem_filter.mp hb₂).2
  have hbu := mem_powerset.mp (mem_filter.mp hb₁).1
  refine ⟨b \ (c ∪ d),mem_powerset.mpr (sdiff_subset_sdiff hbu Subset.rfl),?_⟩
  exact union_sdiff_of_subset (union_subset hcb hdb)

def volume (k t : ℕ) := ∑ j ∈ range (t+1), k.choose j

def small (U : Finset n) (t : ℕ) := U.powerset.filter fun c ↦ c.card ≤ t

omit [DecidableEq n] in
lemma ball_count (U : Finset n) (t : ℕ) : (small U t).card ≤ volume U.card t := by
  calc
    _ = ∑ c ∈ U.powerset, if c.card ≤ t then (1:ℕ) else 0 := by
      rw [← sum_filter]
      simp [small]
    _ = ∑ j ∈ range (U.card+1), if j ≤ t then U.card.choose j else 0 := by
      rw [sum_powerset_apply_card (fun j ↦ if j ≤ t then (1:ℕ) else 0)]
      apply sum_congr rfl
      intro j _
      split <;> simp_all
    _ ≤ _ := by
      rw [← sum_filter]
      apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ ↦ Nat.zero_le _)
      intro j hj
      exact mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hj).2)

private lemma radius {c d : Finset n} {u r : ℕ} (hc : r ≤ c.card)
    (h : (c ∪ d).card ≤ u) : (d \ c).card ≤ u-r := by
  have sub : d \ c ⊆ (c ∪ d) \ c := sdiff_subset_sdiff subset_union_right Subset.rfl
  have e := card_le_card sub
  rw [card_sdiff_of_subset subset_union_left] at e
  omega

private lemma close_count {D : Finset (Finset n)} {u r : ℕ}
    (hD : ∀ d ∈ D, d ⊆ U ∧ r ≤ d.card) {c : Finset n} (hc : c ∈ D) :
    (D.filter fun d ↦ (c ∪ d).card ≤ u).card ≤ volume U.card (2*(u-r)) := by
  refine le_trans ?_ (ball_count U _)
  apply card_le_card_of_injOn (fun d ↦ (c \ d) ∪ (d \ c))
  · intro d hd
    obtain ⟨hd,h⟩ := mem_filter.mp hd
    obtain ⟨dc,dr⟩ := hD d hd
    obtain ⟨cc,cr⟩ := hD c hc
    have p := radius cr h
    have q := radius dr (show (d ∪ c).card ≤ u by rw [union_comm]; exact h)
    refine mem_filter.mpr ⟨mem_powerset.mpr (union_subset (sdiff_subset.trans cc)
      (sdiff_subset.trans dc)),?_⟩
    exact (card_union_le _ _).trans (by omega)
  · intro d _ e _ he
    dsimp only at he
    ext x
    have a : x ∈ (c \ d) ∪ (d \ c) ↔ x ∈ (c \ e) ∪ (e \ c) := by rw [he]
    by_cases hx : x ∈ c <;> simp [hx] at a <;> tauto

lemma minimum_rank {r : ℕ} (h : TransversalTrace.Least A U) (uc : IsUnionClosed A)
    (hr : (repeated A U).card < 2^(U.card-r)) {c : Finset n} (hc : c ∈ repeated A U) :
    r ≤ c.card := by
  have h1 := (forced h uc hc).trans (card_le_card (filter_subset _ _))
  by_contra! hn
  have h2 : U.card-r ≤ U.card-1-c.card := by omega
  exact hr.not_ge ((Nat.pow_le_pow_right (by decide) h2).trans h1)

/-- A bound on the number of low repeated traces, with adjustable minimum
rank r, low-rank cutoff a, maximum close-pair union size u and packing size P. -/
theorem packing_bound {r a u P : ℕ} (h : TransversalTrace.Least A U) (uc : IsUnionClosed A)
    (hr : (repeated A U).card < 2^(U.card-r))
    (hau : a ≤ u)
    (hp : (repeated A U).card < P * (2^(U.card-1-a) - P*2^(U.card-1-u))) :
    ((repeated A U).filter fun c ↦ c.card ≤ a).card ≤ P*volume U.card (2*(u-r)) := by
  let T := repeated A U
  let D := T.filter fun c ↦ c.card ≤ a
  have d : ∀ c ∈ D, c ⊆ U ∧ r ≤ c.card := by
    intro c hc
    have hT : c ∈ T := (mem_filter.mp hc).1
    exact ⟨mem_powerset.mp (mem_filter.mp hT).1,minimum_rank h uc hr hT⟩
  apply pack (T:=T) (D:=D) (F:=shadows T)
    (N:=fun c ↦ D.filter fun j ↦ (c ∪ j).card ≤ u) _ _ _ _ _ hp
  · exact fun _ _ ↦ filter_subset _ _
  · intro c hc
    obtain ⟨ht,he⟩ := mem_filter.mp hc
    exact (Nat.pow_le_pow_right (by decide) (Nat.sub_le_sub_left he _)).trans (forced h uc ht)
  · exact fun c hc ↦ close_count d hc
  · intro c hc
    exact mem_filter.mpr ⟨hc,by rw [union_idempotent]; exact (mem_filter.mp hc).2.trans hau⟩
  · intro c hc b hb hn
    have t : u < (c ∪ b).card := lt_of_not_ge (fun e ↦ hn (mem_filter.mpr ⟨hb,e⟩))
    exact (overlap (d c hc).1 (d b hb).1).trans
      (Nat.pow_le_pow_right (by decide) (by omega))

end FranklQuant




open Finset UnionClosed FranklBoxes
namespace FranklQuant

variable {n : Type*} [DecidableEq n]
variable {A : Finset (Finset n)} {U c : Finset n} {q a : ℕ}

def near (A : Finset (Finset n)) (U : Finset n) (a : ℕ) :=
  (repeated A U).filter fun b ↦ b.card ≤ a

def high (U : Finset n) (a : ℕ) := U.powerset.filter fun b ↦ a < b.card

def low (A : Finset (Finset n)) (U : Finset n) :=
  (repeated A U).filter fun c ↦ 2*c.card < U.card

lemma pos_repeated {c : Finset n} (hc : c ∈ U.powerset) (hw : 0 < extra A U q c) :
    c ∈ repeated A U := by
  refine mem_filter.mpr ⟨hc,?_⟩
  change 2 ≤ size A U c
  unfold extra at hw
  omega

lemma repeated_cost {c : Finset n} (hc : c ∈ repeated A U) (hn : c ≠ U) :
    1 ≤ extra A U q c := by
  have t : 2 ≤ size A U c := (mem_filter.mp hc).2
  rw [extra,if_neg hn]
  omega

lemma repeated_count (A : Finset (Finset n)) (U : Finset n) (q : ℕ) :
    (repeated A U).card ≤ (∑ b ∈ U.powerset, extra A U q b) + 1 := by
  let T := repeated A U
  have base : T.card ≤ (T.erase U).card + 1 := by
    by_cases e : U ∈ T
    · exact (card_erase_add_one e).symm.le
    · rw [erase_eq_of_notMem e]; omega
  refine base.trans (Nat.add_le_add_right ?_ 1)
  calc
    _ = ∑ _ ∈ T.erase U, (1:ℕ) := by simp
    _ ≤ ∑ b ∈ T.erase U, extra A U q b := sum_le_sum (fun b h ↦
      repeated_cost (mem_erase.mp h).2 (mem_erase.mp h).1)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg ((erase_subset _ _).trans
      (filter_subset _ _)) (fun _ _ _ ↦ Nat.zero_le _)

lemma variable_repeats (uc : IsUnionClosed A) {s : Finset n} (hs : s ∈ rows A U c)
    {x : n} (hx : x ∈ s) {b : Finset n} (hb : b ∈ upper U c) (hm : x ∈ mask A U b) :
    b ∈ repeated A U := by
  obtain ⟨pb,cb⟩ := mem_filter.mp (mem_erase.mp (mem_erase.mp hb).2).2
  obtain ⟨t,ht,et,hxt⟩ := (mem_filter.mp hm).2
  have ht' : t ∈ rows A U b := mem_filter.mpr ⟨ht,et⟩
  refine mem_filter.mpr ⟨pb,one_lt_card.mpr ⟨s ∪ t,extend uc cb hs ht',t,ht',?_⟩⟩
  intro e
  exact hxt (e ▸ mem_union_left t hx)

lemma high_coverage {M : ℕ} (uc : IsUnionClosed A) (ha : Avoids A U c M) (a : ℕ) :
    ∀ s ∈ rows A U c, ∀ t ∈ rows A U c, ∀ x ∈ s, x ∉ t →
      M-2-(near A U a).card ≤
      (((upper U c).filter fun b ↦ a < b.card).filter fun b ↦ x ∈ mask A U b).card := by
  intro s hs t ht x hx hxt
  have h := coverage ha s hs t ht x hx hxt
  let R := (upper U c).filter fun b ↦ x ∈ mask A U b
  let Y := ((upper U c).filter fun b ↦ a < b.card).filter fun b ↦ x ∈ mask A U b
  have sub : R ⊆ Y ∪ near A U a := by
    intro b hb
    obtain ⟨hb,hm⟩ := mem_filter.mp hb
    rcases lt_or_ge a b.card with e|e
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr ⟨hb,e⟩,hm⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨variable_repeats uc hs hx hb hm,e⟩)
  exact Nat.sub_le_iff_le_add.mpr (h.trans ((card_le_card sub).trans (card_union_le _ _)))

/-- Logarithmic projection cost paid entirely by cells with rank above a. -/
lemma high_cost {s : ℕ} (hl : TransversalTrace.Least A U) (uc : IsUnionClosed A)
    (he : ∅ ∈ A) (hc : c ∈ low A U) (hs : 2^s ≤ size A U c) :
    s*(2^(U.card/2)-2-(near A U a).card) ≤ ∑ b ∈ high U a, extra A U q b := by
  obtain ⟨hc,hlo⟩ := mem_filter.mp hc
  have cu := mem_powerset.mp (mem_filter.mp hc).1
  let I := (upper U c).filter fun b ↦ a < b.card
  let r := 2^(U.card-1-c.card)-2-(near A U a).card
  let w := extra A U q
  have hcov := high_coverage uc (avoids_all hl uc he cu) a
  have p := projection_bound (card_pos.mp (hl.full uc he c cu)) hcov
  have sub : I ⊆ high U a := by
    intro b hb
    obtain ⟨hb,e⟩ := mem_filter.mp hb
    exact mem_filter.mpr ⟨(mem_filter.mp (mem_erase.mp (mem_erase.mp hb).2).2).1,e⟩
  have l : 2^(s*r) ≤ 2^(∑ b ∈ I, w b) := by
    rw [pow_mul]
    refine ((Nat.pow_le_pow_left hs r).trans p).trans ?_
    rw [← prod_pow_eq_pow_sum]
    apply prod_le_prod'
    intro b hb
    obtain ⟨nu,hb⟩ := mem_erase.mp (mem_filter.mp hb).1
    obtain ⟨pb,cb⟩ := mem_filter.mp (mem_erase.mp hb).2
    rw [show w b = size A U b - 1 by simp [w,extra,nu]]
    exact encode uc cb (hl.full uc he _ (mem_powerset.mp pb))
  have ll := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp l
  have rle : 2^(U.card/2)-2-(near A U a).card ≤ r := by
    have t : U.card/2 ≤ U.card-1-c.card := by omega
    have p' := Nat.pow_le_pow_right (by decide : 0 < 2) t
    unfold r
    omega
  exact (Nat.mul_le_mul_left s rle).trans
    (ll.trans (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ ↦ Nat.zero_le _)))

lemma low_subset {a : ℕ} (ha : U.card ≤ 2*a+1) : low A U ⊆ near A U a := by
  intro c hc
  obtain ⟨t,hc⟩ := mem_filter.mp hc
  exact mem_filter.mpr ⟨t,by omega⟩

lemma rank_imbalance {r g : ℕ} (hk : 0 < U.card) (hl : TransversalTrace.Least A U)
    (uc : IsUnionClosed A) (he : ∅ ∈ A)
    (htop : q+1 ≤ (A.filter fun s ↦ s ∩ U = U).card)
    (hrare : ∀ i ∈ U, 2*(A.filter fun s ↦ i ∈ s).card < A.card)
    (hr : (repeated A U).card < 2^(U.card-r)) (hg : U.card+g ≤ 2*(a+1)) :
    U.card*(q+1) + g*(∑ b ∈ high U a, extra A U q b) ≤
      (U.card-2*r)*(∑ c ∈ low A U, extra A U q c) := by
  let w := extra A U q
  have hi := imbalance hk hl uc he htop hrare
  have e : low A U = U.powerset.filter (fun c ↦ c ∈ low A U) := by
    ext c
    simp only [low,repeated,mem_filter]
    tauto
  have b : U.card*(∑ b ∈ U.powerset, w b) + g*(∑ b ∈ high U a, w b) ≤
      2*(∑ i ∈ U, degree U w i) + (U.card-2*r)*(∑ c ∈ low A U, w c) := by
    rw [e,high,sum_degree,sum_filter,sum_filter,mul_sum,mul_sum,mul_sum,mul_sum,
      ← sum_add_distrib,← sum_add_distrib]
    apply sum_le_sum
    intro c hc
    by_cases hw : w c = 0
    · simp [hw]
    have t : c ∈ repeated A U := pos_repeated (q:=q) hc (Nat.pos_of_ne_zero hw)
    have p := minimum_rank hl uc hr t
    by_cases h : a < c.card
    · have bound := Nat.mul_le_mul_right (w c) (show U.card+g ≤ 2*c.card by omega)
      rw [if_pos h,← add_mul,← mul_assoc]
      exact bound.trans (Nat.le_add_right _ _)
    rw [if_neg h,mul_zero,add_zero,← mul_assoc]
    by_cases l : 2*c.card < U.card
    · have lo : c ∈ low A U := mem_filter.mpr ⟨t,l⟩
      rw [if_pos lo,← add_mul]
      exact Nat.mul_le_mul_right _ (by omega)
    · exact (Nat.mul_le_mul_right _ (le_of_not_gt l)).trans (Nat.le_add_right _ _)
  unfold w at b
  omega

lemma total_imbalance {r g : ℕ} (hk : 0 < U.card) (hl : TransversalTrace.Least A U)
    (uc : IsUnionClosed A) (he : ∅ ∈ A)
    (htop : q+1 ≤ (A.filter fun s ↦ s ∩ U = U).card)
    (hrare : ∀ i ∈ U, 2*(A.filter fun s ↦ i ∈ s).card < A.card)
    (hr : (repeated A U).card < 2^(U.card-r)) (hg : U.card+g ≤ 2*(a+1)) :
    U.card*(q+1) + (U.card-2*r+g)*(∑ b ∈ high U a, extra A U q b) ≤
      (U.card-2*r)*(∑ c ∈ U.powerset, extra A U q c) := by
  let w := extra A U q
  have d : Disjoint (low A U) (high U a) := by
    apply disjoint_left.mpr
    intro c hc h
    have h₁ := (mem_filter.mp hc).2
    have h₂ := (mem_filter.mp h).2
    omega
  have sub : low A U ∪ high U a ⊆ U.powerset := union_subset
    ((filter_subset _ _).trans (filter_subset _ _)) (filter_subset _ _)
  have l : (∑ c ∈ low A U, w c) + (∑ b ∈ high U a, w b) ≤ ∑ c ∈ U.powerset, w c := by
    rw [← sum_union d]
    exact sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ ↦ Nat.zero_le _)
  have t := Nat.mul_le_mul_left (U.card-2*r) l
  rw [mul_add] at t
  rw [add_mul]
  have b := rank_imbalance hk hl uc he htop hrare hr hg
  unfold w at t
  omega

end FranklQuant



open Finset UnionClosed
namespace FranklQuant

variable {n : Type*} [DecidableEq n]
variable {A : Finset (Finset n)} {U : Finset n}
variable {q a r g s B u P : ℕ}

def neighborhoods (k r u P : ℕ) := P * volume k (2*(u-r))
def residual (k r u P : ℕ) := 2^(k/2) - 2 - neighborhoods k r u P

lemma first_high (hk : 0 < U.card) (hl : TransversalTrace.Least A U)
    (uc : IsUnionClosed A) (he : ∅ ∈ A)
    (htop : q+1 ≤ (A.filter fun s ↦ s ∩ U = U).card)
    (hrare : ∀ i ∈ U, 2*(A.filter fun s ↦ i ∈ s).card < A.card)
    (hn : (near A U a).card ≤ neighborhoods U.card r u P) :
    residual U.card r u P ≤ ∑ b ∈ high U a, extra A U q b := by
  obtain ⟨c,hc,_,lo,hw⟩ := large_cell (z:=0) hk hl uc he htop hrare (by simp)
  have t := pos_repeated (mem_powerset.mpr hc) hw
  have l : c ∈ low A U := mem_filter.mpr ⟨t,lo⟩
  have d := high_cost (a:=a) (q:=q) (s:=1) hl uc he l (by
    change 2 ≤ size A U c
    exact (mem_filter.mp t).2)
  rw [one_mul] at d
  exact (Nat.sub_le_sub_left hn _).trans d

lemma amplified_high (hk : 0 < U.card) (hl : TransversalTrace.Least A U)
    (uc : IsUnionClosed A) (he : ∅ ∈ A)
    (htop : q+1 ≤ (A.filter fun s ↦ s ∩ U = U).card)
    (hrare : ∀ i ∈ U, 2*(A.filter fun s ↦ i ∈ s).card < A.card)
    (hr : (repeated A U).card < 2^(U.card-r))
    (hg : U.card+g ≤ 2*(a+1)) (ha : U.card ≤ 2*a+1)
    (hn : (near A U a).card ≤ neighborhoods U.card r u P)
    (htiny : (U.card-2*r)*(neighborhoods U.card r u P*2^s) <
      U.card*(q+1) + g*residual U.card r u P) :
    s*residual U.card r u P ≤ ∑ b ∈ high U a, extra A U q b := by
  have h := rank_imbalance hk hl uc he htop hrare hr hg
  have first := first_high hk hl uc he htop hrare hn
  obtain ⟨c,hc,hs⟩ : ∃ c ∈ low A U, 2^s ≤ size A U c := by
    by_contra! nope
    have l : (∑ c ∈ low A U, extra A U q c) ≤ neighborhoods U.card r u P * 2^s := by
      calc
        _ ≤ ∑ _ ∈ low A U, 2^s := by
          apply sum_le_sum
          intro c hc
          have b := nope _ hc
          unfold extra
          omega
        _ = (low A U).card * 2^s := by simp
        _ ≤ _ := Nat.mul_le_mul_right _ ((card_le_card (low_subset ha)).trans hn)
    exact htiny.not_ge ((Nat.add_le_add_left (Nat.mul_le_mul_left g first) _).trans
      (h.trans (Nat.mul_le_mul_left _ l)))
  have d := high_cost (q:=q) (a:=a) hl uc he hc hs
  exact (Nat.mul_le_mul_left _ (Nat.sub_le_sub_left hn _)).trans d

/-- Every field is a finite arithmetic condition. The parameters describe
a minimum rank r, moderate rank a, overlap cutoff u, packing size P,
high-rank margin g and multiplicity exponent s. -/
structure Certificate (k q B r a u P g s : ℕ) : Prop where
  rank : 2*r < k
  size : B < 2^(k-r)
  cutoff : k ≤ 2*a+1
  margin : k+g ≤ 2*(a+1)
  radius : a ≤ u
  packing : B < P * (2^(k-1-a) - P*2^(k-1-u))
  tiny : (k-2*r)*(neighborhoods k r u P*2^s) < k*(q+1) + g*residual k r u P
  target : (k-2*r)*B ≤ k*(q+1) + (k-2*r+g)*(s*residual k r u P)

/-- Conditional only on the geometric trace facts and explicit integer
inequalities. For a separating family with maximum-degree least transversal
U, take q = |support|−|U| from TransversalTrace.Best.fullRow. -/
theorem packing_obstruction (hl : TransversalTrace.Least A U)
    (uc : IsUnionClosed A) (he : ∅ ∈ A)
    (htop : q+1 ≤ (A.filter fun s ↦ s ∩ U = U).card)
    (hrare : ∀ i ∈ U, 2*(A.filter fun s ↦ i ∈ s).card < A.card)
    (cert : Certificate U.card q B r a u P g s) :
    2^U.card + q + B ≤ A.card := by
  let E := ∑ c ∈ U.powerset, extra A U q c
  have equality : A.card = 2^U.card+q+E := decompose_card (hl.full uc he) htop
  by_contra! small
  have eh : E < B := by omega
  have t := repeated_count A U q
  have bound : (repeated A U).card ≤ B := t.trans eh
  have hr := bound.trans_lt cert.size
  have hk : 0 < U.card := (Nat.zero_le _).trans_lt cert.rank
  have hn : (near A U a).card ≤ neighborhoods U.card r u P :=
    packing_bound hl uc hr cert.radius (bound.trans_lt cert.packing)
  have hmass := amplified_high hk hl uc he htop hrare hr cert.margin cert.cutoff hn cert.tiny
  have htotal := total_imbalance hk hl uc he htop hrare hr cert.margin
  have cap : (U.card-2*r)*B ≤ (U.card-2*r)*E :=
    cert.target.trans ((Nat.add_le_add_left (Nat.mul_le_mul_left _ hmass) _).trans htotal)
  exact (Nat.mul_lt_mul_of_pos_left eh (Nat.sub_pos_of_lt cert.rank)).not_ge cap

theorem separating_obstruction (hb : TransversalTrace.Best A U) (sp : TransversalTrace.Separates A)
    (uc : IsUnionClosed A) (he : ∅ ∈ A)
    (hrare : ∀ i ∈ U, 2*(A.filter fun s ↦ i ∈ s).card < A.card)
    (cert : Certificate U.card ((TransversalTrace.support A).card-U.card) B r a u P g s) :
    2^U.card + ((TransversalTrace.support A).card-U.card) + B ≤ A.card :=
  packing_obstruction hb.1 uc he (hb.fullRow sp uc he) hrare cert

end FranklQuant




open Finset
namespace FranklQuant

lemma volume_bound {k t : ℕ} (ht : t ≤ k) : volume k t ≤ 2^(4*t+k/8+1) := by
  have h₁ : volume k t * 16^k ≤ 17^k * 16^t := by
    rw [volume,sum_mul,show (17:ℕ) = 1+16 by decide,add_pow,sum_mul]
    calc
      _ ≤ ∑ j ∈ range (t+1), ((1:ℕ)^j * 16^(k-j) * (k.choose j)) * 16^t := by
        apply sum_le_sum
        intro j hj
        have h := mem_range.mp hj
        rw [one_pow,one_mul,mul_comm (16^(k-j)),mul_assoc,← pow_add]
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (range_mono (by omega))
        (fun _ _ _ ↦ Nat.zero_le _)
  have h₂ : 17^k ≤ 2^(4*k+k/8+1) := by
    apply (Nat.pow_le_pow_iff_left (by decide : (8:ℕ) ≠ 0)).mp
    rw [← pow_mul,mul_comm k 8,pow_mul,← pow_mul 2 _ 8]
    exact (Nat.pow_le_pow_left (by decide : 17^8 ≤ 2^33) k).trans
      (by rw [← pow_mul]; exact Nat.pow_le_pow_right (by decide) (by omega))
  apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < (16:ℕ)^k)
  refine h₁.trans ((Nat.mul_le_mul_right _ h₂).trans ?_)
  rw [show (16:ℕ) = 2^4 by decide,← pow_mul,← pow_mul,← pow_add,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

lemma log_bound (k : ℕ) (hk : 65536 ≤ k) : 2048*(Nat.log 2 k+1) ≤ k := by
  have h : ∀ p ≥ 16, 2048*(p+1) ≤ 2^p := by
    intro p hp
    induction p, hp using Nat.le_induction with
    | base => decide
    | succ t ht ih => rw [pow_succ]; omega
  have hp : 16 ≤ Nat.log 2 k := Nat.le_log_of_pow_le (by decide : 1 < 2)
    (by exact hk)
  exact (h _ hp).trans (Nat.pow_log_le_self 2 (by omega))

def bonus (k t : ℕ) := (k/256 * (k/4 * 2^(k/2-1))) / (4*t+3)

lemma bonus_le {k t : ℕ} (h : k < 2^t) : bonus k t ≤ 2^(k/2+2*t) := by
  unfold bonus
  apply (Nat.div_le_self _ _).trans
  rw [pow_add,mul_comm (2^(k/2)),mul_comm 2 t,pow_mul,sq,← mul_assoc]
  exact Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega))
    (Nat.pow_le_pow_right (by decide) (by omega))

private lemma certificate_packing {k t a u p : ℕ}
    (h : k < 2^t) (hs : k-1-a = p+(k-1-u)+1)
    (hb : k/2+2*t < p+(p+(k-1-u))) :
    bonus k t < 2^p * (2^(k-1-a) - 2^p*2^(k-1-u)) := by
  have e : 2^(k-1-a) = 2^p*2^(k-1-u) + 2^p*2^(k-1-u) := by
    rw [hs,pow_succ,pow_add,mul_two]
  rw [e,Nat.add_sub_cancel,← pow_add,← pow_add]
  exact (bonus_le h).trans_lt ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mpr hb)

private lemma certificate_residual {k r u p : ℕ}
    (hk : 16 ≤ k) (hv : 2*(u-r) ≤ k)
    (hN : p + (4*(2*(u-r))+k/8+1) ≤ k/4-3) :
    2^(k/2-1) ≤ residual k r u (2^p) ∧
    neighborhoods k r u (2^p)*2^(k/4) < 2^(k/2-1) := by
  have hn : neighborhoods k r u (2^p) ≤ 2^(k/4-3) := by
    unfold neighborhoods
    exact (Nat.mul_le_mul_left _ (volume_bound hv)).trans (by
      rw [← pow_add]
      exact Nat.pow_le_pow_right (by decide) hN)
  constructor
  · have t := hn.trans (Nat.pow_le_pow_right (by decide : 0 < 2)
      (show k/4-3 ≤ k/2-2 by omega))
    have t' : 2 ≤ 2^(k/2-2) := by
      simpa using Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ k/2-2 by omega)
    have h₁ : 2^(k/2) = 2 * 2^(k/2-1) := by
      simpa only [Nat.sub_add_cancel (show 1 ≤ k/2 by omega)] using (pow_succ' 2 (k/2-1))
    have h₂ : 2^(k/2-1) = 2 * 2^(k/2-2) := by
      rw [← pow_succ',show k/2-2+1 = k/2-1 by omega]
    unfold residual
    omega
  · refine (Nat.mul_le_mul_right _ hn).trans_lt ?_
    rw [← pow_add]
    exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mpr (by omega)

set_option maxHeartbeats 200000 in
private lemma parameters (k t : ℕ) (hk : 65536 ≤ k)
    (ht : 2048*t ≤ k) :
    let r := k/2-2*t-1
    let a := k/2+k/512
    let u := k/2+k/512+k/512+2*t+5
    let p := k/512+2*t+4
    2*r < k ∧ k-2*r ≤ k/256 ∧ 2*(u-r) ≤ k ∧
    p+(4*(2*(u-r))+k/8+1) ≤ k/4-3 ∧
    k/2+2*t < k-r ∧ k ≤ 2*a+1 ∧ k+k/256 ≤ 2*(a+1) ∧
    a ≤ u ∧ k-1-a = p+(k-1-u)+1 ∧ k/2+2*t < p+(p+(k-1-u)) ∧
    k-2*r ≤ 4*t+3 := by
  dsimp only
  repeat' apply And.intro
  all_goals omega
lemma large_certificate (k q t : ℕ) (hk : 65536 ≤ k)
    (ht : 2048*t ≤ k) (ht' : k < 2^t) :
    Certificate k q (bonus k t) (k/2-2*t-1) (k/2+k/512)
      (k/2+k/512+k/512+2*t+5) (2^(k/512+2*t+4)) (k/256) (k/4) := by
  let r := k/2-2*t-1
  let a := k/2+k/512
  let u := k/2+k/512+k/512+2*t+5
  let p := k/512+2*t+4
  obtain ⟨hr,e,v,nc,hb,hcut,hmargin,hau,hsp,hsb,e'⟩ := parameters k t hk ht
  obtain ⟨res,tiny⟩ := certificate_residual (k:=k) (r:=r) (u:=u) (p:=p)
    ((by decide : 16 ≤ 65536).trans hk) v nc
  change Certificate k q (bonus k t) r a u (2^p) (k/256) (k/4)
  refine ⟨hr,?_,hcut,hmargin,hau,certificate_packing ht' hsp hsb,?_,?_⟩
  · exact (bonus_le ht').trans_lt ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mpr hb)
  · have l := Nat.mul_lt_mul_of_pos_left tiny (Nat.sub_pos_of_lt hr)
    exact l.trans_le ((Nat.mul_le_mul e res).trans (Nat.le_add_left _ _))
  · have b : (4*t+3)*bonus k t ≤ k/256 * (k/4 * 2^(k/2-1)) :=
      Nat.mul_div_le (k/256 * (k/4 * 2^(k/2-1))) (4*t+3)
    refine (Nat.mul_le_mul_right (bonus k t) e').trans (b.trans ?_)
    refine le_trans ?_ (Nat.le_add_left _ _)
    exact Nat.mul_le_mul (Nat.le_add_left _ _) (Nat.mul_le_mul_left _ res)

/-- The uniform large-transversal obstruction. All quantities are natural
numbers and all divisions are truncated. -/
theorem large_obstruction {n : Type*} [DecidableEq n] {A : Finset (Finset n)}
    {U : Finset n} {q : ℕ} (hl : TransversalTrace.Least A U)
    (uc : UnionClosed.IsUnionClosed A) (he : ∅ ∈ A)
    (htop : q+1 ≤ (A.filter fun s ↦ s ∩ U = U).card)
    (hrare : ∀ i ∈ U, 2*(A.filter fun s ↦ i ∈ s).card < A.card)
    (hk : 65536 ≤ U.card) :
    2^U.card + q + bonus U.card (Nat.log 2 U.card+1) ≤ A.card :=
  packing_obstruction hl uc he htop hrare
    (large_certificate _ _ _ hk (log_bound _ hk) (Nat.lt_pow_succ_log_self (by decide : 1 < 2) U.card))

theorem large_separating {n : Type*} [DecidableEq n] {A : Finset (Finset n)}
    {U : Finset n} (hb : TransversalTrace.Best A U) (sp : TransversalTrace.Separates A)
    (uc : UnionClosed.IsUnionClosed A) (he : ∅ ∈ A)
    (hrare : ∀ i ∈ U, 2*(A.filter fun s ↦ i ∈ s).card < A.card)
    (hk : 65536 ≤ U.card) :
    2^U.card + ((TransversalTrace.support A).card-U.card) +
      bonus U.card (Nat.log 2 U.card+1) ≤ A.card :=
  large_obstruction hb.1 uc he (hb.fullRow sp uc he) hrare hk

end FranklQuant

namespace FranklQuant
open Finset UnionClosed

variable {n : Type*} [DecidableEq n]
variable {A : Finset (Finset n)} {U : Finset n}

/-- The finite lower threshold for the normalized size including ∅.
The first bound works for every positive k. For large k the second proof
gives an additional factor of order k²/log k on the excess over 2^k. -/
def threshold (k : ℕ) :=
  max (2^k+2*2^(k/2)-1)
    (if 65536 ≤ k then 2^k + bonus k (Nat.log 2 k+1) else 0)

lemma adjoin_empty (hl : TransversalTrace.Least A U) (uc : IsUnionClosed A) :
    TransversalTrace.Least (insert ∅ A) U ∧ IsUnionClosed (insert ∅ A) := by
  constructor
  · constructor
    · intro s hs ne
      exact hl.1 _ ((mem_insert.mp hs).resolve_left ne) ne
    · intro V hV
      exact hl.2 V (fun s hs ↦ hV _ (mem_insert_of_mem hs))
  · intro s hs t ht
    rcases mem_insert.mp hs with rfl|hs
    · simpa using ht
    rcases mem_insert.mp ht with rfl|ht
    · simpa using (mem_insert_of_mem hs : s ∈ insert (∅ : Finset n) A)
    exact mem_insert_of_mem (uc _ hs _ ht)

/-- The threshold holds for the size of the family with ∅ adjoined even
when the family is not separating. Only coordinates of U need be rare. -/
theorem counterexample_threshold (hl : TransversalTrace.Least A U)
    (uc : IsUnionClosed A) (hk : 0 < U.card)
    (hrare : ∀ i ∈ U, 2*(A.filter fun s ↦ i ∈ s).card < A.card) :
    threshold U.card ≤ (insert (∅ : Finset n) A).card := by
  obtain ⟨h,u⟩ := adjoin_empty hl uc
  let B := insert (∅ : Finset n) A
  have he : ∅ ∈ B := mem_insert_self _ _
  have t : 0+1 ≤ (B.filter fun s ↦ s ∩ U = U).card := h.full u he U Subset.rfl
  have r : ∀ i ∈ U, 2*(B.filter fun s ↦ i ∈ s).card < B.card := by
    intro i hi
    have e : B.filter (fun s ↦ i ∈ s) = A.filter (fun s ↦ i ∈ s) := by
      ext s
      simp only [B,mem_filter,mem_insert]
      constructor
      · rintro ⟨hs,hx⟩
        exact ⟨hs.resolve_left (by rintro rfl; simp at hx),hx⟩
      · exact fun ⟨hs,hx⟩ ↦ ⟨Or.inr hs,hx⟩
    rw [e]
    exact (hrare i hi).trans_le (card_le_card (subset_insert _ _))
  apply max_le
  · have b := central_bound (s:=1) (z:=0) hk h u he t r (by simp) (by decide)
    have p : 2 ≤ 2^(U.card/2) := by
      by_cases q : U.card = 1
      · have impossible : ∃ c ⊆ U, c.Nonempty ∧ 2*c.card < U.card ∧ 0 < extra B U 0 c :=
          large_cell (z:=0) hk h u he t r (by simp)
        obtain ⟨c,_,cn,lt,_⟩ := impossible
        have := card_pos.mpr cn
        omega
      simpa using Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ U.card/2 by omega)
    omega
  · split
    · rename_i hlarge
      simpa using large_obstruction h u he t r hlarge
    · exact Nat.zero_le _

/-- Frankl's conclusion under the explicit minimum-transversal threshold.
The frequent point can be chosen from the given minimum transversal. -/
theorem abundant_in_least (hl : TransversalTrace.Least A U)
    (uc : IsUnionClosed A) (hk : 0 < U.card)
    (hm : (insert (∅ : Finset n) A).card < threshold U.card) :
    ∃ i ∈ U, (1/2 : ℚ) * A.card ≤ (A.filter fun s ↦ i ∈ s).card := by
  by_contra! hn
  apply hm.not_ge (counterexample_threshold hl uc hk ?_)
  intro i hi
  have q : (2:ℚ)*(A.filter fun s ↦ i ∈ s).card < A.card := by linarith [hn i hi]
  exact_mod_cast q

end FranklQuant


#print axioms FranklQuant.expansion
#print axioms FranklQuant.floorlog_bound
#print axioms FranklBoxes.projection_bound
#print axioms FranklQuant.upper_bound
#print axioms FranklQuant.amplified_expansion
#print axioms FranklQuant.central_bound
#print axioms FranklQuant.packing_bound
#print axioms FranklQuant.high_cost
#print axioms FranklQuant.separating_obstruction
#print axioms FranklQuant.large_separating
#print axioms FranklQuant.abundant_in_least
