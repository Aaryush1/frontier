import FormalConjectures.Paper.Homogenous
/-!
# A compact space of subsets of the first uncountable ordinal

Inspired by shakayami's public chain-space example for Arhangel'skii's Problem 17
(Open Math Agents). We code each subset by exactly its nonempty initial segments
with a greatest element. For monolithicity a single pair-of-points argument
bounds the number of coordinate traces on every subspace.
-/

open Filter Set Topology TopologicalSpace Cardinal
open scoped Cardinal
noncomputable section
namespace OpenProblemsAttempt

abbrev W := (ℵ_ 1 : Cardinal.{0}).ord.ToType
abbrev I := W × Set W

/-- A point records all nonempty restrictions ending at a member of a subset.
Once a restriction is present, its entire earlier history is determined. -/
private def lower (i j : I) := j.1 ∈ i.2 ∧ j.2 = i.2 ∩ Iic j.1

private def K : Set (I → Bool) :=
  {f | ∀ i j : I, j.1 ≤ i.1 → f i = true → (f j = true ↔ lower i j)}

abbrev X := ↥K

private lemma closedK : IsClosed K := by
  let R : I → I → Set (Bool × Bool) := fun i j ↦
    {p | j.1 ≤ i.1 → p.1 = true → (p.2 = true ↔ lower i j)}
  have he : K = ⋂ i, ⋂ j, (fun f : I → Bool ↦ (f i, f j)) ⁻¹' R i j := by
    ext f
    simp only [K, mem_ofPred_eq, mem_iInter, mem_preimage, R]
  rw [he]
  exact isClosed_iInter fun i ↦ isClosed_iInter fun j ↦
    (isClosed_discrete _).preimage ((continuous_apply i).prodMk (continuous_apply j))

instance : CompactSpace X := isCompact_iff_compactSpace.mp closedK.isCompact

private def encode (A : Set W) : X := by
  classical
  refine ⟨fun i ↦ decide (i.1 ∈ A ∧ i.2 = A ∩ Iic i.1), ?_⟩
  intro i j hj hi
  simp only [decide_eq_true_eq] at hi ⊢
  rw [lower, hi.2, inter_assoc, inter_eq_self_of_subset_right (Iic_subset_Iic.mpr hj)]
  simp [hj]

private lemma encoded (A : Set W) (i : I) :
    (encode A).val i = true ↔ i.1 ∈ A ∧ i.2 = A ∩ Iic i.1 := by
  classical
  exact decide_eq_true_iff

private def entries (x : X) : Set W := {a | ∃ S, x.val (a,S) = true}

private lemma coord (x : X) (i : I) :
    x.val i = true ↔ i.1 ∈ entries x ∧ i.2 = entries x ∩ Iic i.1 := by
  have hi {p : I} (hp : x.val p = true) : p.2 = entries x ∩ Iic p.1 := by
    have hb := ((x.property p p le_rfl hp).mp hp).2
    ext a
    constructor
    · intro ha
      have hal := (show a ∈ p.2 ∩ Iic p.1 from hb ▸ ha).2
      exact ⟨⟨p.2 ∩ Iic a, (x.property p (a, _) hal hp).mpr ⟨ha,rfl⟩⟩, hal⟩
    · rintro ⟨⟨s,hs⟩,ha⟩
      exact ((x.property p (a,s) ha hp).mp hs).1
  constructor
  · exact fun h ↦ ⟨⟨i.2,h⟩,hi h⟩
  · rintro ⟨⟨s,hs⟩,he⟩
    have eq : s = i.2 := (hi hs).trans he.symm
    subst s
    exact hs

/-- Presence of the same longer record forces the same answers below it. -/
private lemma agree {x y : X} {i j : I} (hx : x.val i = true)
    (hy : y.val i = true) (hj : j.1 ≤ i.1) : x.val j = true ↔ y.val j = true :=
  (x.property i j hj hx).trans (y.property i j hj hy).symm


/-- A coordinate trace on a family is either empty or the set of members
containing all the records common to two members. -/
private def common {D : Type} (f : D → X) : Option (D × D) → Set D
  | none => ∅
  | some (x,y) => {z | ∀ j, (f x).val j = true → (f y).val j = true → (f z).val j = true}

private theorem traces {D : Type} (f : D → X) (i : I) :
    ∃ t, {z | (f z).val i = true} = common f t := by
  by_cases h : ∃ x, (f x).val i = true
  · obtain ⟨x,hx⟩ := h
    let bad : Set W := {a | ∃ j : I, j.1 = a ∧ (f x).val j = true ∧
      ∃ y, (f y).val i = true ∧ (f y).val j ≠ true}
    suffices ∃ y, (f y).val i = true ∧
        ∀ j : I, (f x).val j = true → (f y).val j = true → j.1 ∉ bad by
      obtain ⟨y,hy,hy'⟩ := this
      refine ⟨some (x,y), ?_⟩
      ext z
      constructor
      · intro hz j hj hk
        by_contra h
        exact hy' j hj hk ⟨j,rfl,hj,z,hz,h⟩
      · exact fun hz ↦ hz i hx hy
    by_cases hb : bad.Nonempty
    · let b := wellFounded_lt.min bad hb
      have hbm : b ∈ bad := wellFounded_lt.min_mem bad hb
      obtain ⟨k,hk,hxk,y,hy,hyk⟩ := hbm
      refine ⟨y,hy,?_⟩
      intro j h1 h2 hj
      have hle : b ≤ j.1 := wellFounded_lt.min_le hj
      exact hyk ((agree h1 h2 (hk.le.trans hle)).mp hxk)
    · exact ⟨x,hx, fun j _ _ hj ↦ hb ⟨_,hj⟩⟩
  · exact ⟨none, Set.eq_empty_iff_forall_notMem.mpr fun z hz ↦ h ⟨z,hz⟩⟩

private lemma rectangle {J Y : Type} [TopologicalSpace Y] {f : Y → J → Bool}
    (he : IsInducing f) {x : Y} {U : Set Y} (hu : U ∈ 𝓝 x) :
    ∃ s : Finset J, ∀ y, (∀ i ∈ s, f y i = f x i) → y ∈ U := by
  rw [he.nhds_eq_comap, nhds_pi] at hu
  obtain ⟨V,hV,hVU⟩ := Filter.mem_comap.mp hu
  obtain ⟨s,t,ht,hs⟩ := Filter.mem_pi'.mp hV
  refine ⟨s,fun y hy ↦ hVU (hs ?_)⟩
  intro i hi
  rw [hy i hi]
  exact mem_of_mem_nhds (ht i)

private theorem biggest (J : Set I) (hJ : J.Countable) : ∃ b : W, ∀ i ∈ J, i.1 < b := by
  have hw : #W = ℵ_ 1 := by simp [W]
  have hc (a : W) : (Iic a).Countable := by
    have hlt := Cardinal.mk_Iio_lt a (by rw [hw]; exact (Ordinal.type_toType _).symm)
    rw [hw, lt_aleph_one_iff, mk_le_aleph0_iff] at hlt
    rw [← Iio_insert]
    exact hlt.to_set.insert a
  have hd : (⋃ i ∈ J, Iic i.1).Countable := hJ.biUnion (fun i _ ↦ hc i.1)
  by_contra! hh
  have hu : (Set.univ : Set W).Countable := hd.mono (by
    intro a _
    obtain ⟨i,hi,ha⟩ := hh a
    exact Set.mem_biUnion hi ha)
  have he : #W ≤ ℵ₀ := mk_le_aleph0_iff.mpr (Set.countable_univ_iff.mp hu)
  rw [hw] at he
  exact (not_le_of_gt aleph0_lt_aleph_one) he

private lemma read (A : Set W) : entries (encode A) = A := by
  ext a
  constructor
  · rintro ⟨s,hs⟩
    exact ((encoded A (a,s)).mp hs).1
  · intro ha
    exact ⟨A ∩ Iic a, (encoded A _).mpr ⟨ha,rfl⟩⟩

/-- Changing a single membership bit beyond every position under
observation leaves the observed values unchanged. -/
private theorem split_point (x : X) {J : Set I} (hJ : J.Countable) :
    ∃ y : X, y ≠ x ∧ ∀ i ∈ J, y.val i = x.val i := by
  obtain ⟨b,hb⟩ := biggest J hJ
  let A := {a | a ∈ entries x ↔ a ≠ b}
  refine ⟨encode A, ?_, ?_⟩
  · intro he
    have hd : A = entries x := (read A).symm.trans (congrArg entries he)
    have ho : b ∈ A ↔ b ∉ entries x := by simp [A]
    rw [hd] at ho
    exact iff_not_self ho
  · intro i hi
    have h := hb i hi
    have he : A ∩ Iic i.1 = entries x ∩ Iic i.1 := by
      ext a
      by_cases ha : a ≤ i.1
      · simp [A, (ha.trans_lt h).ne]
      · simp [ha]
    rw [Bool.eq_iff_iff, encoded, coord, he]
    simp [A,h.ne]

private theorem nowhere (x : X) : ¬(𝓝 x).IsCountablyGenerated := by
  intro h
  obtain ⟨s,hs⟩ := (𝓝 x).exists_antitone_basis
  have hi : IsInducing (fun y : X ↦ y.val) := IsEmbedding.subtypeVal.isInducing
  choose t ht using fun n ↦ rectangle hi (hs.mem n)
  obtain ⟨y,hy,he⟩ := split_point x (J := ⋃ n, (↑(t n) : Set I))
    (Set.countable_iUnion fun n ↦ (t n).finite_toSet.countable)
  have hu : ({y}ᶜ : Set X) ∈ 𝓝 x := isClosed_singleton.isOpen_compl.mem_nhds hy.symm
  obtain ⟨n,hn⟩ := hs.mem_iff.mp hu
  exact hn (ht n y (fun i h ↦ he i (mem_iUnion.mpr ⟨n,h⟩))) rfl


private lemma weight_aux {Y : Type} [TopologicalSpace Y] (f : Y → X) (hf : IsInducing f) :
    networkWeight Y ≤ density Y := by
  classical
  obtain ⟨D,hD,hc⟩ := exists_dense_mk_add_aleph0_eq_density (X := Y)
  have hdr : #D ≤ density Y := by rw [← hc, add_comm]; exact le_add_self
  have hw : ℵ₀ ≤ density Y := aleph0_le_density
  let obs : I → Y → Bool := fun i y ↦ (f y).val i
  let E := Set.range obs
  let ev (p : E) : Set D := {d | p.val d.val = true}
  have inj : Function.Injective ev := by
    intro p q hp
    have hh (r : E) : Continuous r.val := by
      obtain ⟨u,i,rfl⟩ := r
      exact (continuous_apply i).comp (continuous_subtype_val.comp hf.continuous)
    have h : EqOn p.val q.val D := by
      intro y hy
      exact Bool.eq_iff_iff.mpr (show (⟨y,hy⟩ : D) ∈ ev p ↔ ⟨y,hy⟩ ∈ ev q by rw [hp])
    apply Subtype.ext
    exact funext fun y ↦ h.closure (hh p) (hh q) (hD y)
  have ht (p : E) : ∃ b, ev p = common (fun d : D ↦ f d.val) b := by
    obtain ⟨u,i,rfl⟩ := p
    exact traces (fun d : D ↦ f d.val) i
  choose iden hid using ht
  have hiden : Function.Injective iden := by
    intro p q h
    apply inj
    rw [hid, hid, h]
  have hE : #E ≤ density Y := by
    refine (mk_le_of_injective hiden).trans ?_
    rw [mk_option, mk_prod, Cardinal.lift_id]
    exact Cardinal.add_le_of_le hw ((mul_le_max _ _).trans (max_le (max_le hdr hdr) hw))
      (one_le_aleph0.trans hw)
  let cell (l : Finset (E × Bool)) : Set Y := {x | ∀ p ∈ l, p.1.val x = p.2}
  have hnet : IsNetwork (Set.range cell) := by
    intro U hu x hx
    have hin : IsInducing (fun y ↦ (f y).val) :=
      IsEmbedding.subtypeVal.isInducing.comp hf
    obtain ⟨s,hs⟩ := rectangle hin (hu.mem_nhds hx)
    let assoc (i : I) : E × Bool := (⟨obs i,i,rfl⟩,obs i x)
    refine ⟨cell (s.image assoc), Set.mem_range_self _, ?_, ?_⟩
    · intro p hp
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hp
      rfl
    · intro y hy
      exact hs y fun i hi ↦ hy (assoc i) (Finset.mem_image_of_mem _ hi)
  refine hnet.networkWeight_le.trans (Cardinal.add_le_of_le hw
    (mk_range_le.trans ?_) hw)
  rcases finite_or_infinite (E × Bool) with h | h
  · exact mk_le_aleph0.trans hw
  · rw [mk_finset_of_infinite, mk_prod, Cardinal.lift_id, Cardinal.lift_id]
    exact (mul_le_max _ _).trans (max_le (max_le hE (mk_le_aleph0.trans hw)) hw)

open Homogeneous

theorem solution : ¬ (∀ (X : Type) (_ : TopologicalSpace X), T2Space X → CompactSpace X →
    Nonempty X → MonolithicSpace X → ∃ x : X, (𝓝 x).IsCountablyGenerated) := by
  intro h
  have hm : MonolithicSpace X := ⟨fun _ ↦ weight_aux _ IsEmbedding.subtypeVal.isInducing⟩
  obtain ⟨x,hx⟩ := h X inferInstance inferInstance inferInstance ⟨encode ∅⟩ hm
  exact nowhere x hx

end OpenProblemsAttempt

