import FormalConjectures.ErdosProblems.«949»
/-! A regular-cardinal result for the Erdős 949 sum-free problem. -/

open Cardinal Filter
open scoped Pointwise
namespace OpenProblemsAttempt

set_option maxHeartbeats 1200000

private def Free949 (S : Set ℝ) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, x+y ∉ S

private def Cand949 (S : Set ℝ) (x : ℝ) : Prop :=
  x ∉ S ∧ 2*x ∉ S

private def Aim949 (S : Set ℝ) (c : Cardinal.{0}) : Prop :=
  ∃ A ⊆ Sᶜ, c ≤ #A ∧ A+A ⊆ Sᶜ

private structure Rule949 (S : Set ℝ) (F : Filter ℝ) : Prop where
  free : Free949 S
  move {P : ℝ → Prop} (f : ℝ → ℝ) (hf : Function.Injective f) :
    (∀ᶠ x in F, P x) → (∀ᶠ x in F, P (f x))
  thin (P : ℝ → Prop) (v : ℝ → ℝ) (hv : Function.Injective v)
    (can : ∀ x, P x → Cand949 S (v x))
    (ed : ∀ x, P x → ∀ᶠ y in F, P y → v x + v y ∉ S) : ∀ᶠ x in F, ¬P x

variable {S : Set ℝ} {F : Filter ℝ}
/- ## Extracting independent sets at singular cardinality -/

private theorem cofinal949 {c : Cardinal.{0}} (hs : c.ord.cof < c) :
    ∃ (I : Type) (d : I → Cardinal.{0}), #I < c ∧ (∀ i, d i < c) ∧
      ∀ t < c, ∃ i, t ≤ d i := by
  obtain ⟨A, hA, mA⟩ := Order.exists_cof_eq c.ord.ToType
  let r := ((· < ·) : c.ord.ToType → _ → Prop)
  refine ⟨A, fun a ↦ (Ordinal.typein r a.val).card, ?_, ?_, ?_⟩
  · rwa [mA, Ordinal.cof_toType]
  · intro i
    apply lt_ord.mp
    exact (Ordinal.typein_lt_type r i.val).trans_eq (Ordinal.type_toType _)
  · intro t ht
    have h : t.ord < Ordinal.type r := by
      change t.ord < Ordinal.type ((· < ·) : c.ord.ToType → _ → Prop)
      rwa [Ordinal.type_toType, ord_lt_ord]
    obtain ⟨i, hi⟩ := Ordinal.typein_surj r h
    obtain ⟨j, hj, hij⟩ := hA i
    refine ⟨⟨j,hj⟩, ?_⟩
    rw [← card_ord t, ← hi]
    exact Ordinal.card_le_card ((Ordinal.typein_le_typein r).mpr (not_lt.mpr hij))

private def nbr949 (N : ℝ → Set ℝ) (A : Set ℝ) : Set ℝ := ⋃ x : A, N x.val

private theorem nbr_small949 {N : ℝ → Set ℝ} {A : Set ℝ}
    {c d : Cardinal.{0}} (hc : ℵ₀ ≤ c) (hd : d < c) (ha : #A < c)
    (h : ∀ x ∈ A, #(N x) ≤ d) : #(nbr949 N A) < c := by
  refine (mk_iUnion_le _).trans_lt (mul_lt_of_lt hc ha ?_)
  exact (ciSup_le' (fun i : A ↦ h i.val i.property)).trans_lt hd

private theorem single_block949 {S X : Set ℝ} {N : ℝ → Set ℝ}
    {c : Cardinal.{0}} (hc : ℵ₀ < c) (hs : c.ord.cof < c)
    (hn : ∀ x ∈ X, #(N x) < c)
    (hg : ∀ d < c, ∃ A ⊆ X, d < #A ∧ #A < c ∧ A+A ⊆ Sᶜ)
    (B : Set ℝ) (hb : #B < c) :
    ∃ A ⊆ X, #B < #A ∧ #(nbr949 N A) < c ∧ A+A ⊆ Sᶜ ∧ Disjoint A B := by
  obtain ⟨I,d,hi,hd,cof⟩ := cofinal949 hs
  let t := max #B (max #I ℵ₀)
  obtain ⟨A,hAX,hA,mA,ind⟩ := hg t (max_lt hb (max_lt hi hc))
  let M := fun i ↦ {x | x ∈ A ∧ #(N x) ≤ d i}
  have cov : A ⊆ B ∪ ⋃ i, (M i \ B) := by
    intro x hx
    by_cases h : x ∈ B
    · exact Or.inl h
    obtain ⟨i,hi'⟩ := cof _ (hn x (hAX hx))
    exact Or.inr (Set.mem_iUnion.mpr ⟨i,⟨hx,hi'⟩,h⟩)
  have ex : ∃ i, #B < #↥(M i \ B) := by
    by_contra! h
    have low : #↥(⋃ i, M i \ B) ≤ #I * #B :=
      (mk_iUnion_le _).trans (mul_le_mul_right (ciSup_le' h) _)
    have inf : ℵ₀ ≤ t := le_max_of_le_right (le_max_right ..)
    have small : #↥(⋃ i, M i \ B) ≤ t := low.trans <| by
      calc
        #I * #B ≤ t * t := mul_le_mul' (le_max_of_le_right (le_max_left ..)) (le_max_left ..)
        _ = t := mul_eq_self inf
    exact hA.not_ge ((mk_le_mk_of_subset cov).trans <|
      (mk_union_le ..).trans ((add_le_add (le_max_left ..) small).trans_eq (add_eq_self inf)))
  obtain ⟨i,hi'⟩ := ex
  have sub : M i \ B ⊆ A := fun _ h ↦ h.1.1
  refine ⟨M i \ B, sub.trans hAX, hi', ?_, ?_, Set.disjoint_sdiff_left⟩
  · exact nbr_small949 hc.le (hd i) ((mk_le_mk_of_subset sub).trans_lt mA)
      (fun _ h ↦ h.1.2)
  · exact (Set.add_subset_add sub sub).trans ind
/-- In a candidate graph of singular size c, with every degree below c,
independent subsets unbounded in size below c give an independent subset of size at least c.
The proof builds separate blocks, each larger than all earlier neighborhoods together. -/
private theorem singular949 {S X : Set ℝ} {c : Cardinal.{0}}
    (hc : ℵ₀ < c) (hs : c.ord.cof < c)
    (hdeg : ∀ x ∈ X, #{y ∈ X | x + y ∈ S} < c)
    (hg : ∀ d < c, ∃ A ⊆ X, d < #A ∧ A+A ⊆ Sᶜ) :
    ∃ A ⊆ X, c ≤ #A ∧ A+A ⊆ Sᶜ := by
  by_contra hno
  have ha : ∀ A ⊆ X, c ≤ #A → ¬A+A ⊆ Sᶜ := fun A h hA hi ↦ hno ⟨A,h,hA,hi⟩
  have hg' : ∀ d < c, ∃ A ⊆ X, d < #A ∧ #A < c ∧ A+A ⊆ Sᶜ := by
    intro d hd
    obtain ⟨A,hAX,hA,hind⟩ := hg d hd
    refine ⟨A,hAX,hA,?_,hind⟩
    by_contra! h
    exact (ha A hAX h) hind
  let N := fun x ↦ insert x {y ∈ X | x + y ∈ S}
  have hn : ∀ x ∈ X, #(N x) < c := by
    intro x hx
    exact (mk_insert_le ..).trans_lt (add_lt_of_lt hc.le (hdeg _ hx)
      (one_lt_aleph0.trans hc))
  have subN : ∀ A : Set ℝ, A ⊆ nbr949 N A :=
    fun A x hx ↦ Set.mem_iUnion.mpr ⟨⟨x,hx⟩,Set.mem_insert ..⟩
  have monoN {A B : Set ℝ} (h : A ⊆ B) : nbr949 N A ⊆ nbr949 N B := by
    intro x hx
    obtain ⟨y,hy⟩ := Set.mem_iUnion.mp hx
    exact Set.mem_iUnion.mpr ⟨⟨y.val,h y.property⟩,hy⟩
  let good : Set (Set (Set ℝ)) := {C |
    (∀ A ∈ C, A ⊆ X ∧ #(nbr949 N A) < c) ∧
    (∀ A ∈ C, ∀ B ∈ C, A+B ⊆ Sᶜ ∧
      (A = B ∨ #(nbr949 N A) < #B ∨ #(nbr949 N B) < #A))}
  obtain ⟨C, ⟨hsub,hpair⟩, hmax⟩ := zorn_subset good (by
    intro D hD hchain
    refine ⟨⋃₀ D, ⟨?_, ?_⟩, fun t ht ↦ Set.subset_sUnion_of_mem ht⟩
    · rintro A ⟨U,hU,hAU⟩
      exact (hD hU).1 A hAU
    · rintro A ⟨U,hU,hAU⟩ B ⟨V,hV,hBV⟩
      obtain ⟨W,hW,hUW,hVW⟩ := hchain.directedOn _ hU _ hV
      exact (hD hW).2 _ (hUW hAU) _ (hVW hBV))
  let U := ⋃₀ C
  have hUX : U ⊆ X := by
    rintro x ⟨A,hAC,hx⟩
    exact (hsub _ hAC).1 hx
  have hU : #U < c := by
    by_contra! h
    apply ha U hUX h
    rw [Set.add_subset_iff]
    rintro x ⟨A,hAC,hx⟩ y ⟨B,hBC,hy⟩
    exact Set.add_subset_iff.mp (hpair A hAC B hBC).1 x hx y hy
  have size : ∀ A ∈ C, #A ≤ #U :=
    fun _ h ↦ mk_le_mk_of_subset (Set.subset_sUnion_of_mem h)
  have ex : ∃ d < c, ∀ A ∈ C, #(nbr949 N A) ≤ d := by
    by_cases h : ∀ A ∈ C, #(nbr949 N A) ≤ #U
    · exact ⟨_, hU,h⟩
    push Not at h
    obtain ⟨A,hAC,hA⟩ := h
    refine ⟨_, (hsub A hAC).2, ?_⟩
    intro B hBC
    rcases (hpair A hAC B hBC).2 with rfl | hab | hba
    · exact le_rfl
    · exact False.elim ((size _ hBC).not_gt (hA.trans hab))
    · exact (hba.le.trans (size _ hAC)).trans hA.le
  obtain ⟨d,hd,hd'⟩ := ex
  have hNU : #(nbr949 N U) < c := by
    apply nbr_small949 hc.le hd hU
    rintro x ⟨A,hAC,hx⟩
    exact (mk_le_mk_of_subset (show N x ⊆ nbr949 N A from
      fun _ h ↦ Set.mem_iUnion.mpr ⟨⟨x,hx⟩,h⟩)).trans (hd' A hAC)
  obtain ⟨B,hBX,hB,hnB,hind,disj⟩ := single_block949 hc hs hn hg' _ hNU
  have cross : B+U ⊆ Sᶜ := by
    rw [Set.add_subset_iff]
    intro b hb u hu he
    apply Set.disjoint_left.mp disj hb
    exact Set.mem_iUnion.mpr ⟨⟨u,hu⟩,Or.inr ⟨hBX hb,add_comm b u ▸ he⟩⟩
  have big : ∀ A ∈ C, #(nbr949 N A) < #B := fun _ h ↦
    (mk_le_mk_of_subset (monoN (Set.subset_sUnion_of_mem h))).trans_lt hB
  have hBC : insert B C ∈ good := by
    constructor
    · intro A h
      rcases Set.mem_insert_iff.mp h with rfl | hA
      · exact ⟨hBX,hnB⟩
      · exact hsub _ hA
    · intro A ha' D hd''
      rcases Set.mem_insert_iff.mp ha' with rfl | hA <;>
        rcases Set.mem_insert_iff.mp hd'' with rfl | hD
      · exact ⟨hind,Or.inl rfl⟩
      · exact ⟨(Set.add_subset_add (Set.Subset.rfl) (Set.subset_sUnion_of_mem hD)).trans cross,
          Or.inr (Or.inr (big _ hD))⟩
      · rw [add_comm A]
        exact ⟨(Set.add_subset_add Set.Subset.rfl (Set.subset_sUnion_of_mem hA)).trans cross,
          Or.inr (Or.inl (big _ hA))⟩
      · exact hpair _ hA _ hD
  have hmem : B ∈ C := (hmax (y := insert B C) hBC (Set.subset_insert ..)) (Set.mem_insert ..)
  exact hB.not_ge ((size _ hmem).trans (mk_le_mk_of_subset (subN U)))

/-- Necessary obstruction in a hypothetical negative answer at a singular cardinal.
For each family of candidates whose individual neighborhoods are small, there must
be a uniform upper bound below c on the sizes of its independent subsets. -/
theorem singular_obstruction949 {c : Cardinal.{0}} (hc : ℵ₀ < c) (hs : c.ord.cof < c)
    (ha : ¬Aim949 S c) {X : Set ℝ} (hX : X ⊆ Sᶜ)
    (hdeg : ∀ x ∈ X, #{y ∈ X | x + y ∈ S} < c) :
    ∃ d < c, ∀ A ⊆ X, A+A ⊆ Sᶜ → #A ≤ d := by
  by_contra! no
  have hg : ∀ d < c, ∃ A ⊆ X, d < #A ∧ A+A ⊆ Sᶜ := by
    intro d hd
    obtain ⟨A,hAX,hi,hA⟩ := no d hd
    exact ⟨A,hAX,hA,hi⟩
  obtain ⟨A,hAX,hA,hi⟩ := singular949 hc hs hdeg hg
  exact ha ⟨A,hAX.trans hX,hA,hi⟩

#print axioms singular949
#print axioms singular_obstruction949
end OpenProblemsAttempt
