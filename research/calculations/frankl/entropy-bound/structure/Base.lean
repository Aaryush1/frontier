import FormalConjectures.Wikipedia.UnionClosed
/-!
# Trace multiplicity in union-closed families

Choose a minimum transversal of the nonempty members. Any repeated
trace forces an entire family of repeated traces via deletion of a
single exterior point and another minimum transversal.
-/

namespace FranklTrace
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


end FranklTrace
