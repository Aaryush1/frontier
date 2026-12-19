import FormalConjectures.ErdosProblems.«1032»
/-!
# Sparse witnesses of non-three-colorability

EthanYang's earlier disproof is recorded at Conjectures.io under
e76a593e-d1f7-4946-b724-a86f2b8ec5f8. The public mathematical outline
in lefttosolve2/open-math-agents, proofs/Erdos1032.erdos_1032.lean,
suggested branching on assignments that remove many available choices
and sparsifying the subsystem with lists of size at most two. No
earlier proof code was consulted.

Here a majority argument reduces branching to two vertices. Singleton
constraints are handled with one edge per vertex. A proof by maximal
sets of forced assignments supplies the linear certificate for lists
of size at most two. All bounds in the recursion are explicit.
-/
namespace OpenProblemsAttempt
open SimpleGraph Filter
abbrev Edges1032 (V : Type) := Finset (V × V)
abbrev Lists1032 (V : Type) := V → Finset (Fin 3)
abbrev Colors1032 (V : Type) := V → Fin 3

def Paint1032 {V : Type} (E : Edges1032 V) (L : Lists1032 V) (S : Finset V)
    (c : Colors1032 V) : Prop :=
  (∀ x ∈ S, c x ∈ L x) ∧
  ∀ x ∈ S, ∀ y ∈ S, (x,y) ∈ E → c x ≠ c y

def Fits1032 {V : Type} (E : Edges1032 V) (L : Lists1032 V) (S : Finset V) : Prop :=
  ∃ c : Colors1032 V, Paint1032 E L S c

def mass1032 {V : Type} [Fintype V] (L : Lists1032 V) : ℕ :=
  ∑ x : V, (L x).card

def trim1032 {V : Type} [DecidableEq V] (E : Edges1032 V) (L : Lists1032 V)
    (x : V) (i : Fin 3) : Lists1032 V := fun y ↦
  if (x,y) ∈ E then (L y).erase i else L y

def Dense1032 {V : Type} [Fintype V] [DecidableEq V] (E : Edges1032 V) (δ : ℕ) : Prop :=
  ∀ x : V, δ ≤ (Finset.univ.filter fun y : V ↦ (x,y) ∈ E).card

def Binary1032P (V : Type) [Fintype V] [DecidableEq V] : Prop :=
  ∀ (E : Edges1032 V) (L : Lists1032 V) (S : Finset V)
    (_h : ∀ v ∈ S, (L v).card ≤ 2) (_bad : ¬ Fits1032 E L S),
    ∃ F ⊆ E, F.card ≤ 8 * Fintype.card V ∧ ¬ Fits1032 F L S

def Median1032P (V : Type) [Fintype V] [DecidableEq V] : Prop :=
  ∀ (E : Edges1032 V) (A : Lists1032 V) (U : Finset V)
    (_h : ∀ v, (A v).card ≤ 2) (_hu : ∀ v ∈ U, (A v).card = 1)
    (_bad : ¬ Fits1032 E A Finset.univ),
    ∃ S ⊆ U, S.card ≤ 2 ∧ ¬ Fits1032 E A (Uᶜ ∪ S)

def Prepare1032P (V : Type) [Fintype V] [DecidableEq V] : Prop :=
  ∀ (E : Edges1032 V) (L : Lists1032 V) (δ : ℕ)
    (_hd : Dense1032 E δ) (_hn : ∀ v, (L v).Nonempty),
    ∃ (A : Lists1032 V) (U : Finset V) (F : Edges1032 V),
      F ⊆ E ∧ F.card ≤ Fintype.card V ∧
      (∀ v, A v ⊆ L v) ∧ (∀ v, (A v).card ≤ 2) ∧
      (∀ v ∈ U, (A v).card = 1) ∧
      (∀ v ∈ U, ∀ i ∈ L v, i ∉ A v →
        2 * mass1032 (trim1032 E L v i) + δ ≤ 2 * mass1032 L) ∧
      (∀ c, Paint1032 F L Finset.univ c → ∀ v ∉ U, c v ∈ A v)

/-- Work in a minimal infeasible vertex set T. After fixing one color,
a maximal set of forced values needs fewer edges than vertices. Closing
it by one further edge either creates a contradiction or forces a new
value, since every list has size at most two. -/
private theorem pinned1032 {V : Type} [Fintype V] [DecidableEq V]
    (E : Edges1032 V) (L : Lists1032 V) (T : Finset V)
    (h : ∀ v ∈ T, (L v).card ≤ 2) (bad : ¬ Fits1032 E L T)
    (minimal : ∀ B ⊂ T, Fits1032 E L B) (v : V) (hv : v ∈ T) (i : Fin 3) :
    ∃ F ⊆ E, F.card ≤ Fintype.card V ∧
      ¬ ∃ c, Paint1032 F L T c ∧ c v = i := by
  classical
  let Valid := fun F c ↦ Paint1032 F L T c ∧ c v = i
  let Forces := fun (F : Edges1032 V) (A : Finset V) ↦
    ∀ c d, Valid F c → Valid F d → ∀ x ∈ A, c x = d x
  let C := T.powerset.filter fun A ↦ ∃ F ⊆ E, F.card < A.card ∧ Forces F A
  have hsingle : {v} ∈ C := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr hv),
      ∅,Finset.empty_subset _,by simp,?_⟩
    intro c d hc hd x hx
    rw [Finset.mem_singleton.mp hx,hc.2,hd.2]
  obtain ⟨A,hA,hmax⟩ := C.exists_max_image Finset.card ⟨_,hsingle⟩
  obtain ⟨hAT,F,hF,hnum,hforce⟩ := Finset.mem_filter.mp hA
  have hsub := Finset.mem_powerset.mp hAT
  have hpos : A.Nonempty := Finset.card_pos.mp (Nat.zero_le _ |>.trans_lt hnum)
  have hsmall : T \ A ⊂ T := by
    obtain ⟨x,hx⟩ := hpos
    refine (Finset.ssubset_iff_of_subset Finset.sdiff_subset).mpr ⟨x,hsub hx,?_⟩
    exact fun hy ↦ (Finset.mem_sdiff.mp hy).2 hx
  obtain ⟨d,hd⟩ := minimal _ hsmall
  by_contra hn
  have soluble (R : Edges1032 V) (hR : R ⊆ E) (hsize : R.card ≤ Fintype.card V) :
      ∃ c, Valid R c := by
    by_contra hno
    exact hn ⟨R,hR,hsize,hno⟩
  obtain ⟨c,hc⟩ := soluble F hF (hnum.le.trans (Finset.card_le_univ _))
  let f : Colors1032 V := fun x ↦ if x ∈ A then c x else d x
  have hf (x : V) (hx : x ∈ T) : f x ∈ L x := by
    unfold f
    split
    · exact hc.1.1 _ hx
    next hnot => exact hd.1 _ (Finset.mem_sdiff.mpr ⟨hx,hnot⟩)
  have safe (x y : V) (hx : x ∈ A) (hy : y ∈ T)
      (edge : (x,y) ∈ E ∨ (y,x) ∈ E) : f x ≠ f y := by
    intro he
    have hed : ∃ e ∈ E, ∀ a, Valid (insert e F) a → a x ≠ a y := by
      rcases edge with he|he
      · exact ⟨(x,y),he,fun a ha ↦ ha.1.2 x (hsub hx) y hy (Finset.mem_insert_self ..)⟩
      · exact ⟨(y,x),he,fun a ha ↦ (ha.1.2 y hy x (hsub hx) (Finset.mem_insert_self ..)).symm⟩
    obtain ⟨e,heE,hgood⟩ := hed
    let R := insert e F
    have hR : R ⊆ E := Finset.insert_subset heE hF
    have hr : R.card ≤ A.card := (Finset.card_insert_le _ _).trans hnum
    have haF (a : Colors1032 V) (ha : Valid R a) : Valid F a :=
      ⟨⟨ha.1.1,fun z hz w hw hwz ↦ ha.1.2 z hz w hw (Finset.mem_insert_of_mem hwz)⟩,ha.2⟩
    have haX (a : Colors1032 V) (ha : Valid R a) : a x = f y :=
      (hforce _ _ (haF _ ha) hc x hx).trans ((if_pos hx).symm.trans he)
    by_cases hyA : y ∈ A
    · obtain ⟨a,ha⟩ := soluble R hR (hr.trans (Finset.card_le_univ _))
      apply hgood a ha
      rw [haX a ha, hforce _ _ (haF _ ha) hc y hyA]
      exact if_pos hyA
    · have hcard : ((L y).erase (f y)).card ≤ 1 := by
        rw [Finset.card_erase_of_mem (hf y hy)]
        have h2 := h y hy
        omega
      have hmem (a : Colors1032 V) (ha : Valid R a) : a y ∈ (L y).erase (f y) :=
        Finset.mem_erase.mpr ⟨fun e' ↦ hgood a ha ((haX a ha).trans e'.symm),ha.1.1 _ hy⟩
      have hnew : insert y A ∈ C := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.insert_subset hy hsub),
          R,hR,?_,?_⟩
        · rw [Finset.card_insert_of_notMem hyA]
          exact Nat.lt_succ_of_le hr
        · intro a b ha hb z hz
          rcases Finset.mem_insert.mp hz with rfl|hz'
          · exact Finset.card_le_one.mp hcard _ (hmem _ ha) _ (hmem _ hb)
          · exact hforce _ _ (haF _ ha) (haF _ hb) z hz'
      have hle := hmax _ hnew
      rw [Finset.card_insert_of_notMem hyA] at hle
      omega
  apply bad
  refine ⟨f,hf,?_⟩
  intro x hx y hy he
  by_cases hxA : x ∈ A
  · exact safe x y hxA hy (.inl he)
  by_cases hyA : y ∈ A
  · exact (safe y x hyA hx (.inr he)).symm
  simp only [f,if_neg hxA,if_neg hyA]
  exact hd.2 _ (Finset.mem_sdiff.mpr ⟨hx,hxA⟩) _ (Finset.mem_sdiff.mpr ⟨hy,hyA⟩) he

/-- Infeasibility of a two-list coloring has a linear-size edge witness.
Unite the obstructions for the possible colors of one vertex in a
minimal infeasible subsystem. -/
theorem binary1032 {V : Type} [Fintype V] [DecidableEq V]
    (E : Edges1032 V) (L : Lists1032 V) (S : Finset V)
    (h : ∀ v ∈ S, (L v).card ≤ 2) (bad : ¬ Fits1032 E L S) :
    ∃ F ⊆ E, F.card ≤ 8 * Fintype.card V ∧ ¬ Fits1032 F L S := by
  classical
  let C := S.powerset.filter fun T ↦ ¬ Fits1032 E L T
  have hS : S ∈ C :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.Subset.refl _),bad⟩
  obtain ⟨T,hT,hm⟩ := C.exists_min_image Finset.card ⟨_,hS⟩
  obtain ⟨hs,hbad⟩ := Finset.mem_filter.mp hT
  have hsub := Finset.mem_powerset.mp hs
  have hmin (B : Finset V) (hb : B ⊂ T) : Fits1032 E L B := by
    by_contra hno
    have hB : B ∈ C := Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (hb.1.trans hsub),hno⟩
    exact (Finset.card_lt_card hb).not_ge (hm _ hB)
  have hne : T.Nonempty := by
    by_contra he
    exact hbad ⟨fun _ ↦ 0,fun x hx ↦ (he ⟨x,hx⟩).elim,fun x hx ↦ (he ⟨x,hx⟩).elim⟩
  obtain ⟨v,hv⟩ := hne
  choose F hf hfc hno using pinned1032 E L T (fun w hw ↦ h _ (hsub hw)) hbad hmin v hv
  refine ⟨(L v).biUnion F,?_,?_,?_⟩
  · intro e he
    obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp he
    exact hf i hi
  · exact (Finset.card_biUnion_le_card_mul _ _ _ (fun i _ ↦ hfc i)).trans
      (Nat.mul_le_mul_right _ ((h v (hsub hv)).trans (by decide)))
  · rintro ⟨c,hc⟩
    refine hno (c v) ⟨c,⟨fun w hw ↦ hc.1 _ (hsub hw),?_⟩,rfl⟩
    intro x hx y hy he
    exact hc.2 x (hsub hx) y (hsub hy) (Finset.mem_biUnion.mpr ⟨_,hc.1 _ (hsub hv),he⟩)

/-- If lists have size at most two, at most two singleton-list vertices
are needed in addition to the unrestricted subsystem to witness failure.
In a minimal obstruction, deleting any one of three such vertices gives
a coloring. At every vertex at least two of those colorings are defined
and agree there. Those common values give a coloring of the obstruction. -/
theorem median1032 {V : Type} [Fintype V] [DecidableEq V]
    (E : Edges1032 V) (A : Lists1032 V) (U : Finset V)
    (h : ∀ v, (A v).card ≤ 2) (hu : ∀ v ∈ U, (A v).card = 1)
    (bad : ¬ Fits1032 E A Finset.univ) :
    ∃ S ⊆ U, S.card ≤ 2 ∧ ¬ Fits1032 E A (Uᶜ ∪ S) := by
  classical
  let C := U.powerset.filter fun S ↦ ¬ Fits1032 E A (Uᶜ ∪ S)
  have huU : Uᶜ ∪ U = Finset.univ := by
    ext v
    simp only [Finset.mem_union,Finset.mem_compl,Finset.mem_univ]
    tauto
  have hU : U ∈ C := Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.Subset.refl _),by rwa [huU]⟩
  obtain ⟨S,hS,hmin⟩ := C.exists_min_image Finset.card ⟨_,hU⟩
  obtain ⟨hs,hbad⟩ := Finset.mem_filter.mp hS
  have hsub := Finset.mem_powerset.mp hs
  refine ⟨S,hsub,?_,hbad⟩
  by_contra! hlarge
  obtain ⟨a,b,d,ha,hb,hd,hab,had,hbd⟩ := Finset.two_lt_card_iff.mp hlarge
  let D := fun v ↦ Uᶜ ∪ S.erase v
  have drop (v : V) (hv : v ∈ S) : Fits1032 E A (D v) := by
    by_contra hn
    have hmem : S.erase v ∈ C :=
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ((Finset.erase_subset _ _).trans hsub),hn⟩
    exact (Finset.card_lt_card (Finset.erase_ssubset hv)).not_ge (hmin _ hmem)
  obtain ⟨f,hf⟩ := drop a ha
  obtain ⟨g,hg⟩ := drop b hb
  obtain ⟨k,hk⟩ := drop d hd
  let vote := fun (v : V) (c : Colors1032 V) (x : V) (i : Fin 3) ↦ x ∈ D v ∧ c x = i
  have pick (x : V) (hx : x ∈ Uᶜ ∪ S) : ∃ i,
      (vote a f x i ∧ vote b g x i) ∨
      (vote a f x i ∧ vote d k x i) ∨
      (vote b g x i ∧ vote d k x i) := by
    have cover (v : V) (hn : x ≠ v) : x ∈ D v := by
      rcases Finset.mem_union.mp hx with h|h
      · exact Finset.mem_union_left _ h
      · exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hn,h⟩)
    by_cases hxu : x ∈ U
    · have eq := Finset.card_le_one.mp (hu x hxu).le
      by_cases hxa : x = a
      · have xb := cover b (hxa ▸ hab)
        have xd := cover d (hxa ▸ had)
        exact ⟨g x, .inr (.inr ⟨⟨xb,rfl⟩,xd,eq _ (hk.1 _ xd) _ (hg.1 _ xb)⟩)⟩
      have xa := cover a hxa
      by_cases hxb : x = b
      · have xd := cover d (hxb ▸ hbd)
        exact ⟨f x,.inr (.inl ⟨⟨xa,rfl⟩,xd,eq _ (hk.1 _ xd) _ (hf.1 _ xa)⟩)⟩
      have xb := cover b hxb
      exact ⟨f x,.inl ⟨⟨xa,rfl⟩,xb,eq _ (hg.1 _ xb) _ (hf.1 _ xa)⟩⟩
    · have cov (v : V) : x ∈ D v := Finset.mem_union_left _ (Finset.mem_compl.mpr hxu)
      by_cases e : g x = f x
      · exact ⟨f x,.inl ⟨⟨cov _,rfl⟩,cov _,e⟩⟩
      by_cases e' : k x = f x
      · exact ⟨f x,.inr (.inl ⟨⟨cov _,rfl⟩,cov _,e'⟩)⟩
      have eq : k x = g x := by
        by_contra hne
        apply (h x).not_gt
        exact Finset.two_lt_card_iff.mpr
          ⟨_,_,_,hk.1 _ (cov _),hg.1 _ (cov _),hf.1 _ (cov _),hne,e',e⟩
      exact ⟨g x,.inr (.inr ⟨⟨cov _,rfl⟩,cov _,eq⟩)⟩
  choose! c hc using pick
  apply hbad
  refine ⟨c,?_,?_⟩
  · intro x hx
    rcases hc x hx with ⟨⟨xa,he⟩,_⟩|⟨⟨xa,he⟩,_⟩|⟨⟨xb,he⟩,_⟩
    · exact he ▸ hf.1 _ xa
    · exact he ▸ hf.1 _ xa
    · exact he ▸ hg.1 _ xb
  · intro x hx y hy he
    have sep {v : V} {p : Colors1032 V} (hp : Paint1032 E A (D v) p)
        (hpx : vote v p x (c x)) (hpy : vote v p y (c y)) : c x ≠ c y := by
      rw [← hpx.2,← hpy.2]
      exact hp.2 _ hpx.1 _ hpy.1 he
    rcases hc x hx with ⟨xa,xb⟩|⟨xa,xd⟩|⟨xb,xd⟩ <;>
      rcases hc y hy with ⟨ya,yb⟩|⟨ya,yd⟩|⟨yb,yd⟩ <;>
      first | exact sep hf xa ya | exact sep hg xb yb | exact sep hk xd yd

/-- Where every neighbor has at least two options, deleting either of
two distinct colors across the neighborhood costs at least the degree
in total. Thus at most one color can cost less than half the degree. -/
private theorem pairCost1032 {V : Type} [Fintype V] [DecidableEq V]
    (E : Edges1032 V) (L : Lists1032 V) (δ : ℕ) (hd : Dense1032 E δ)
    (x : V) (h : ∀ y, (x,y) ∈ E → 2 ≤ (L y).card)
    (i j : Fin 3) (hne : i ≠ j) :
    mass1032 (trim1032 E L x i) + mass1032 (trim1032 E L x j) + δ ≤ 2 * mass1032 L := by
  apply le_trans (Nat.add_le_add_left (hd x) _)
  unfold mass1032
  rw [Finset.card_filter, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro y _
  unfold trim1032
  by_cases he : (x,y) ∈ E
  · simp only [if_pos he]
    have ha := h y he
    by_cases hi : i ∈ L y
    · have h₁ := Finset.card_erase_add_one hi
      have h₂ : ((L y).erase j).card ≤ (L y).card := Finset.card_erase_le
      omega
    · by_cases hj : j ∈ L y
      · have h₁ := Finset.card_erase_add_one hj
        have h₂ : ((L y).erase i).card ≤ (L y).card := Finset.card_erase_le
        omega
      · have h₁ := Finset.card_le_univ (insert i (insert j (L y)))
        rw [Finset.card_insert_of_notMem (by simp [hne,hi]),
            Finset.card_insert_of_notMem hj,Fintype.card_fin] at h₁
        omega
  · simp only [if_neg he]
    omega

/-- A full list either loses a color by one forced neighbor, or we
choose one preferred option so that all its alternatives are costly. -/
private theorem vertexPrep1032 {V : Type} [Fintype V] [DecidableEq V]
    (E : Edges1032 V) (L : Lists1032 V) (δ : ℕ)
    (hd : Dense1032 E δ) (hn : ∀ v, (L v).Nonempty) (x : V) :
    ∃ (A : Finset (Fin 3)) (u : Prop) (F : Edges1032 V),
      F ⊆ E ∧ F.card ≤ 1 ∧ A ⊆ L x ∧ A.card ≤ 2 ∧
      (u → A.card = 1) ∧
      (u → ∀ i ∈ L x, i ∉ A → 2 * mass1032 (trim1032 E L x i) + δ ≤ 2 * mass1032 L) ∧
      (∀ c, Paint1032 F L Finset.univ c → ¬ u → c x ∈ A) := by
  by_cases hx : (L x).card ≤ 2
  · exact ⟨L x, False, ∅, Finset.empty_subset _, by simp, Finset.Subset.refl _, hx,
      False.elim, False.elim, fun c hc _ ↦ hc.1 _ (Finset.mem_univ _)⟩
  have hc := Finset.card_le_univ (L x)
  rw [Fintype.card_fin] at hc
  by_cases hy : ∃ y, (x,y) ∈ E ∧ (L y).card = 1
  · obtain ⟨y,he,hy⟩ := hy
    obtain ⟨i,hi⟩ := Finset.card_eq_one.mp hy
    have him : i ∈ L x := by
      rw [Finset.eq_univ_of_card (L x) (by rw [Fintype.card_fin]; omega)]
      exact Finset.mem_univ _
    refine ⟨(L x).erase i, False, {(x,y)}, Finset.singleton_subset_iff.mpr he,
      by simp, Finset.erase_subset _ _, ?_, False.elim, False.elim, ?_⟩
    · have := Finset.card_erase_add_one him
      omega
    · intro c hcol _
      have e := hcol.1 y (Finset.mem_univ _)
      rw [hi,Finset.mem_singleton] at e
      refine Finset.mem_erase.mpr ⟨?_,hcol.1 _ (Finset.mem_univ _)⟩
      rw [← e]
      exact hcol.2 _ (Finset.mem_univ _) _ (Finset.mem_univ _) (Finset.mem_singleton_self _)
  have hs (y : V) (he : (x,y) ∈ E) : 2 ≤ (L y).card := by
    have hpos := Finset.card_pos.mpr (hn y)
    have hne : (L y).card ≠ 1 := fun h ↦ hy ⟨y,he,h⟩
    omega
  let cheap := fun i ↦ 2 * mass1032 (trim1032 E L x i) + δ > 2 * mass1032 L
  have pick : ∃ i ∈ L x, ∀ j ∈ L x, cheap j → j = i := by
    by_cases hb : ∃ i ∈ L x, cheap i
    · obtain ⟨i,hi,hcheap⟩ := hb
      refine ⟨i,hi,?_⟩
      intro j _ hj
      by_contra hne
      have hp := pairCost1032 E L δ hd x hs j i hne
      unfold cheap at hj hcheap
      omega
    · obtain ⟨i,hi⟩ := hn x
      exact ⟨i,hi,fun j hj hc' ↦ (hb ⟨j,hj,hc'⟩).elim⟩
  obtain ⟨i,hi,hpair⟩ := pick
  refine ⟨{i},True,∅,Finset.empty_subset _,by simp,Finset.singleton_subset_iff.mpr hi,
    by simp,by simp,?_,fun _ _ h ↦ (h trivial).elim⟩
  intro _ j hj hji
  exact le_of_not_gt (fun h ↦ hji (Finset.mem_singleton.mpr (hpair j hj h)))

/-- Collect one local certificate per vertex. -/
theorem prepare1032 {V : Type} [Fintype V] [DecidableEq V]
    (E : Edges1032 V) (L : Lists1032 V) (δ : ℕ)
    (hd : Dense1032 E δ) (hn : ∀ v, (L v).Nonempty) :
    ∃ (A : Lists1032 V) (U : Finset V) (F : Edges1032 V),
      F ⊆ E ∧ F.card ≤ Fintype.card V ∧
      (∀ v, A v ⊆ L v) ∧ (∀ v, (A v).card ≤ 2) ∧
      (∀ v ∈ U, (A v).card = 1) ∧
      (∀ v ∈ U, ∀ i ∈ L v, i ∉ A v →
        2 * mass1032 (trim1032 E L v i) + δ ≤ 2 * mass1032 L) ∧
      (∀ c, Paint1032 F L Finset.univ c → ∀ v ∉ U, c v ∈ A v) := by
  classical
  choose A u f hf hfc ha hac hu hdrop hcol using vertexPrep1032 E L δ hd hn
  let U := Finset.univ.filter u
  let F := Finset.univ.biUnion f
  refine ⟨A,U,F,?_,?_,ha,hac,?_,?_,?_⟩
  · intro e he
    obtain ⟨v,_,hv⟩ := Finset.mem_biUnion.mp he
    exact hf v hv
  · simpa only [Finset.card_univ,mul_one] using
      Finset.card_biUnion_le_card_mul Finset.univ f 1 (fun v _ ↦ hfc v)
  · exact fun v hv ↦ hu v (Finset.mem_filter.mp hv).2
  · exact fun v hv ↦ hdrop v (Finset.mem_filter.mp hv).2
  · intro c hc v hv
    refine hcol v c ⟨hc.1,?_⟩ (fun h ↦ hv (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))
    exact fun a ha b hb he ↦ hc.2 a ha b hb
      (Finset.mem_biUnion.mpr ⟨v,Finset.mem_univ _,he⟩)

section
variable {V : Type} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
theorem Paint1032.subset {E F : Edges1032 V} {L : Lists1032 V} {S : Finset V}
    {c : Colors1032 V} (h : Paint1032 E L S c) (hf : F ⊆ E) : Paint1032 F L S c :=
  ⟨h.1,fun a ha b hb h' ↦ h.2 a ha b hb (hf h')⟩

omit [Fintype V] in
theorem trimSub1032 (E : Edges1032 V) (L : Lists1032 V) (x : V) (i : Fin 3) (y : V) :
    trim1032 E L x i y ⊆ L y := by
  unfold trim1032
  split
  · exact Finset.erase_subset _ _
  · exact Finset.Subset.refl _

theorem notTrim1032 {E : Edges1032 V} {L : Lists1032 V}
    (bad : ¬ Fits1032 E L Finset.univ) (x : V) (i : Fin 3) :
    ¬ Fits1032 E (trim1032 E L x i) Finset.univ := by
  rintro ⟨c,hc⟩
  exact bad ⟨c,fun y hy ↦ trimSub1032 E L x i y (hc.1 y hy),hc.2⟩

/-- Keep the star of the vertex assigned i. Along with the certificate
for trimmed lists it rules out this specific assignment. -/
theorem star1032 {E F : Edges1032 V} {L : Lists1032 V} (x : V) (i : Fin 3)
    (hf : F ⊆ E) (h : ¬ Fits1032 F (trim1032 E L x i) Finset.univ) :
    ∃ R ⊆ E, R.card ≤ F.card + Fintype.card V ∧
      ∀ c, Paint1032 R L Finset.univ c → c x ≠ i := by
  let A := E.filter (fun a ↦ a.1 = x)
  have hA : A.card ≤ Fintype.card V := by
    rw [← Finset.card_univ]
    apply Finset.card_le_card_of_injOn Prod.snd (fun _ _ ↦ Finset.mem_univ _)
    intro a ha b hb hab
    exact Prod.ext ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm) hab
  refine ⟨F ∪ A, Finset.union_subset hf (Finset.filter_subset _ _),
    (Finset.card_union_le _ _).trans (Nat.add_le_add_left hA _), ?_⟩
  intro c hc he
  apply h
  refine ⟨c,?_, (hc.subset Finset.subset_union_left).2⟩
  intro y hy
  unfold trim1032
  split
  next hxy =>
    have hne := hc.2 x (Finset.mem_univ _) y hy
      (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hxy,rfl⟩))
    exact Finset.mem_erase.mpr ⟨he ▸ hne.symm,hc.1 y hy⟩
  · exact hc.1 y hy

/-- The depth bound permits only a fixed number of assignments that
delete at least δ/2 list entries. After two-list preprocessing and the
majority lemma, only two vertices can require branching at a time. -/
theorem sparse1032 (bin : Binary1032P V) (med : Median1032P V) (prep : Prepare1032P V)
    (E : Edges1032 V) (δ : ℕ) (hd : Dense1032 E δ) (d : ℕ)
    (L : Lists1032 V) (hm : 2 * mass1032 L < d * δ) (bad : ¬ Fits1032 E L Finset.univ) :
    ∃ F ⊆ E, F.card ≤ 32^d * Fintype.card V ∧ ¬ Fits1032 F L Finset.univ := by
  induction d generalizing L with
  | zero => simp at hm
  | succ d ih =>
    by_cases hn : ∀ v, (L v).Nonempty
    swap
    · push Not at hn
      obtain ⟨v,hv⟩ := hn
      refine ⟨∅,Finset.empty_subset _,by simp,?_⟩
      rintro ⟨c,h⟩
      have he := h.1 v (Finset.mem_univ _)
      simp [hv] at he
    obtain ⟨A,U,P,hP,hPN,hsub,hA,hU,hheavy,hforce⟩ := prep E L δ hd hn
    have hbad : ¬ Fits1032 E A Finset.univ := by
      rintro ⟨c,hc⟩
      exact bad ⟨c,fun v hv ↦ hsub v (hc.1 _ hv),hc.2⟩
    obtain ⟨S,hS,hSN,hsmall⟩ := med E A U hA hU hbad
    obtain ⟨B,hB,hBN,hfail⟩ := bin E A (Uᶜ ∪ S) (fun v _ ↦ hA v) hsmall
    let n := Fintype.card V
    let D := S ×ˢ (Finset.univ : Finset (Fin 3))
    have hD : D.card ≤ 6 := by
      simp only [D, Finset.card_product, Finset.card_univ,Fintype.card_fin]
      omega
    have force (z : V × Fin 3) : ∃ F ⊆ E, F.card ≤ 32^d*n+n ∧
        ∀ c, Paint1032 F L Finset.univ c → z ∈ D → c z.1 = z.2 → c z.1 ∈ A z.1 := by
      by_cases hz : z ∈ D ∧ z.2 ∈ L z.1 ∧ z.2 ∉ A z.1
      · have hv := hS (Finset.mem_product.mp hz.1).1
        have hdel := hheavy z.1 hv z.2 hz.2.1 hz.2.2
        have hd' : 2 * mass1032 (trim1032 E L z.1 z.2) < d*δ := by
          rw [Nat.succ_mul d δ] at hm
          omega
        obtain ⟨F,hf,hc,hf'⟩ := ih _ hd' (notTrim1032 bad _ _)
        obtain ⟨R,hr,hrn,hr'⟩ := star1032 z.1 z.2 hf hf'
        exact ⟨R,hr,hrn.trans (Nat.add_le_add_right hc _),
          fun c hp _ he ↦ (hr' c hp he).elim⟩
      · refine ⟨∅,Finset.empty_subset _,by simp,?_⟩
        intro c hp hd he
        by_contra hh
        exact hz ⟨hd,he ▸ hp.1 _ (Finset.mem_univ _),he ▸ hh⟩
    choose F hf hfc hfa using force
    let J := D.biUnion F
    have hJ : J ⊆ E := by
      intro e he
      obtain ⟨z,_,hz⟩ := Finset.mem_biUnion.mp he
      exact hf z hz
    have hJN : J.card ≤ 6*(32^d*n+n) :=
      (Finset.card_biUnion_le_card_mul D F _ (fun z _ ↦ hfc z)).trans (Nat.mul_le_mul_right _ hD)
    refine ⟨P ∪ B ∪ J, Finset.union_subset (Finset.union_subset hP hB) hJ, ?_, ?_⟩
    · refine (Finset.card_union_le _ _).trans ((Nat.add_le_add
        ((Finset.card_union_le _ _).trans (Nat.add_le_add hPN hBN)) hJN).trans ?_)
      change n + 8*n + 6*(32^d*n+n) ≤ 32^(d+1)*n
      have hpow : n ≤ 32^d*n := Nat.le_mul_of_pos_left _ (by positivity)
      rw [pow_succ]
      nlinarith
    · rintro ⟨c,hc⟩
      apply hfail
      refine ⟨c,?_,?_⟩
      · intro v hv
        rcases Finset.mem_union.mp hv with h|h
        · exact hforce c (hc.subset (Finset.subset_union_left.trans Finset.subset_union_left))
            v (Finset.mem_compl.mp h)
        · have hv' : (v,c v) ∈ D := Finset.mem_product.mpr ⟨h,Finset.mem_univ _⟩
          have hj : F (v,c v) ⊆ J := fun _ he ↦ Finset.mem_biUnion.mpr ⟨_,hv',he⟩
          exact hfa (v,c v) c (hc.subset (hj.trans Finset.subset_union_right)) hv' rfl
      · intro x _ y _ he
        exact hc.2 x (Finset.mem_univ _) y (Finset.mem_univ _)
          (Finset.mem_union_left _ (Finset.mem_union_right _ he))

end

section
variable {V : Type} [Fintype V] [DecidableEq V]

/-- Directed edges make the counting argument independent of the
representation of unordered pairs in the graph library. -/
def links1032 (G : SimpleGraph V) [DecidableRel G.Adj] : Edges1032 V :=
  Finset.univ.filter fun z ↦ G.Adj z.1 z.2

omit [DecidableEq V] in
theorem linkMem1032 {G : SimpleGraph V} [DecidableRel G.Adj] {a b : V} :
    (a,b) ∈ links1032 G ↔ G.Adj a b := by simp [links1032]

theorem denseGraph1032 (G : SimpleGraph V) [DecidableRel G.Adj] :
    Dense1032 (links1032 G) G.minDegree := by
  intro v
  have he : (Finset.univ.filter fun w ↦ (v,w) ∈ links1032 G) = G.neighborFinset v := by
    ext w
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,linkMem1032,mem_neighborFinset]
  rw [he,G.card_neighborFinset_eq_degree]
  exact G.minDegree_le_degree v

theorem denseCount1032 {E : Edges1032 V} {δ : ℕ} (hd : Dense1032 E δ) :
    Fintype.card V * δ ≤ E.card := by
  have h (v : V) : δ ≤ (E.filter fun p ↦ p.1 = v).card := by
    refine (hd v).trans (Finset.card_le_card_of_injOn (fun w ↦ (v,w)) ?_ ?_)
    · exact fun w hw ↦ Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hw).2,rfl⟩
    · exact fun _ _ _ _ he ↦ congrArg Prod.snd he
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun v _ ↦ h v)
  have he := Finset.sum_fiberwise E Prod.fst (fun _ ↦ (1:ℕ))
  simpa using hs.trans_eq (by simpa using he)

def all1032 (V : Type) : Lists1032 V := fun _ ↦ Finset.univ

omit [DecidableEq V] in
theorem obstruction1032 (G : SimpleGraph V) [DecidableRel G.Adj]
    (hg : Erdos1032.IsKCritical G 4) :
    ¬ Fits1032 (links1032 G) (all1032 V) Finset.univ := by
  rintro ⟨c,hc⟩
  have h : G.Colorable 3 :=
    ⟨Coloring.mk c (fun ha ↦ hc.2 _ (Finset.mem_univ _) _ (Finset.mem_univ _)
      (linkMem1032.mpr ha))⟩
  have h' := chromaticNumber_le_iff_colorable.mpr h
  rw [hg.1.1] at h'
  exact (by decide : ¬ (4:ℕ) ≤ 3) (ENat.natCast_le_natCast.mp h')

/-- In an edge-critical graph any obstruction must contain at least
one orientation of each edge. -/
theorem essential1032 (G : SimpleGraph V) [DecidableRel G.Adj]
    (hg : Erdos1032.IsKCritical G 4) (F : Edges1032 V) (hf : F ⊆ links1032 G)
    (hb : ¬ Fits1032 F (all1032 V) Finset.univ) : (links1032 G).card ≤ 2 * F.card := by
  have hsub : links1032 G ⊆ F ∪ F.image Prod.swap := by
    rintro ⟨v,w⟩ hvw
    by_contra hn
    have hcrit := hg.2 s(v,w) ((G.mem_edgeSet).mpr (linkMem1032.mp hvw))
    unfold SimpleGraph.IsCriticalEdge SimpleGraph.IsCriticalEdges at hcrit
    rw [hg.1.1] at hcrit
    have hcol : (G.deleteEdges {s(v,w)}).Colorable 3 :=
      chromaticNumber_le_iff_colorable.mp (ENat.lt_natCast_add_one_iff.mp hcrit)
    obtain ⟨c⟩ := hcol
    apply hb
    refine ⟨c,fun _ _ ↦ Finset.mem_univ _,?_⟩
    intro a _ b _ hab
    apply c.valid
    refine deleteEdges_adj.mpr ⟨linkMem1032.mp (hf hab),?_⟩
    intro h
    change s(a,b) = s(v,w) at h
    apply hn
    rcases Sym2.eq_iff.mp h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact Finset.mem_union_left _ hab
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_,hab,rfl⟩)
  rw [two_mul]
  exact (Finset.card_le_card hsub).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_image_le _))

theorem bound1032 (bin : Binary1032P V) (med : Median1032P V) (prep : Prepare1032P V)
    (G : SimpleGraph V) [DecidableRel G.Adj] (hg : Erdos1032.IsKCritical G 4)
    (d : ℕ) (hm : 6 * Fintype.card V < d * G.minDegree) :
    G.minDegree ≤ 2 * 32^d := by
  have hd := denseGraph1032 G
  have he : mass1032 (all1032 V) = Fintype.card V * 3 := by simp [mass1032, all1032]
  have hmass : 2 * mass1032 (all1032 V) < d * G.minDegree := by rw [he]; omega
  obtain ⟨F,hf,hfc,hb⟩ :=
    sparse1032 bin med prep _ _ hd d _ hmass (obstruction1032 G hg)
  have h := (denseCount1032 hd).trans
    ((essential1032 G hg F hf hb).trans (Nat.mul_le_mul_left 2 hfc))
  have hp : 0 < Fintype.card V := by
    by_contra! hz
    have : IsEmpty V := Fintype.card_eq_zero_iff.mp (by omega)
    exact obstruction1032 G hg ⟨fun _ ↦ 0,fun x ↦ isEmptyElim x,fun x ↦ isEmptyElim x⟩
  apply Nat.le_of_mul_le_mul_left _ hp
  rwa [show Fintype.card V * (2 * 32^d) = 2 * (32^d * Fintype.card V) by ring]

end

open scoped Classical in
theorem final1032
    (bin : ∀ V : Type, ∀ [Fintype V] [DecidableEq V], Binary1032P V)
    (med : ∀ V : Type, ∀ [Fintype V] [DecidableEq V], Median1032P V)
    (prep : ∀ V : Type, ∀ [Fintype V] [DecidableEq V], Prepare1032P V) :
    ¬ ∃ c : ℝ, 0 < c ∧ ∃ᶠ n : ℕ in atTop,
      ∃ G : SimpleGraph (Fin n), Erdos1032.IsKCritical G 4 ∧ c * (n : ℝ) ≤ (G.minDegree : ℝ) := by
  rintro ⟨c,hc,h⟩
  obtain ⟨d,hd⟩ := exists_nat_gt (6 / c)
  have hd' : 6 < (d:ℝ) * c := (div_lt_iff₀ hc).mp hd
  obtain ⟨m,hm⟩ := exists_nat_gt ((2 * 32^d : ℝ) / c)
  obtain ⟨n,⟨G,hg,hmin⟩,hn⟩ := (h.and_eventually (eventually_gt_atTop m)).exists
  have hdn : 6 * (n:ℝ) < (d:ℝ) * (G.minDegree:ℝ) := by
    calc
      _ < d*c*(n:ℝ) := mul_lt_mul_of_pos_right hd' (by exact_mod_cast Nat.zero_lt_of_lt hn)
      _ = d*(c*(n:ℝ)) := mul_assoc _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left hmin (by positivity)
  have hbd := bound1032 (bin _) (med _) (prep _) G hg d (by
    rw [Fintype.card_fin]
    exact_mod_cast hdn)
  have hl : 2 * 32^d < (G.minDegree : ℝ) := by
    calc
      _ < (m:ℝ)*c := (div_lt_iff₀ hc).mp hm
      _ < (n:ℝ)*c := mul_lt_mul_of_pos_right (by exact_mod_cast hn) hc
      _ = c*(n:ℝ) := mul_comm _ _
      _ ≤ _ := hmin
  exact hl.not_ge (by exact_mod_cast hbd)

open scoped Classical in
theorem solution :
    ¬ ∃ c : ℝ, 0 < c ∧ ∃ᶠ n : ℕ in atTop,
      ∃ G : SimpleGraph (Fin n), Erdos1032.IsKCritical G 4 ∧ c * (n : ℝ) ≤ (G.minDegree : ℝ) :=
  final1032 (fun _ ↦ binary1032) (fun _ ↦ median1032) (fun _ ↦ prepare1032)

end OpenProblemsAttempt
