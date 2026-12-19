import FormalConjectures.ErdosProblems.«1068»
/-!
# A graph without infinitely connected induced subgraphs

JenW1N's earlier disproof is credited in lefttosolve2/open-math-agents
PR 6568 (Conjectures.io result d5e35e41-6e20-43fa-8e9a-acead5e2bd48).
See also Mira Leung's formalization, as linked in Formal Conjectures
PR 9143. The public README, section headings and theorem names and
signatures from miraleung/formal-conjectures-proofs/erdos-1068 guided
the reconstruction, especially the child cones and finite word prefixes.
Proof bodies were not consulted. This Lean proof was written afresh.

A vertex is a countable ordinal sequence of finite words together with
an infinite label. Successive letters direct edges into prescribed child
cones. A robust subcone defeats any countable coloring. Finite prefixes
give finite cuts, excluding infinitely connected induced subgraphs.
-/
namespace OpenProblemsAttempt
open Cardinal SimpleGraph
abbrev Letter1068 := ℕ → Bool
abbrev Word1068 := List Letter1068
abbrev Label1068 := ℕ → Letter1068

structure Tree1068 where
  V : Type
  root : V
  ht : V → Ordinal.{0}
  ht_count : ∀ x, (ht x).card ≤ ℵ₀
  le : V → V → Prop
  refl : ∀ x, le x x
  trans : ∀ {x y z}, le x y → le y z → le x z
  hmono : ∀ {x y}, le x y → ht x ≤ ht y
  tree : ∀ {x y z}, le x z → le y z → ht x ≤ ht y → le x y
  eq : ∀ {x y}, le x y → ht x = ht y → x = y
  child : V → Word1068 → V
  extend : ∀ x s, le x (child x s)
  higher : ∀ x s, ht x < ht (child x s)
  split : ∀ {x y}, le x y → x ≠ y → ∃ s, le (child x s) y
  unique : ∀ {x y s t}, le (child x s) y → le (child x t) y → s = t
  upper : ∀ f : ℕ → V, (∀ n, le (f n) (f (n+1))) → ∃ z, ∀ n, le (f n) z
  small : #V ≤ 𝔠

/-- A supremum indexed by the naturals preserves countability of ordinals. -/
theorem countSup1068 (f : ℕ → Ordinal.{0}) (h : ∀ n, (f n).card ≤ ℵ₀) :
    (⨆ n, f n).card ≤ ℵ₀ :=
  Ordinal.card_iSup_le mk_nat.le h

/-- One extra level preserves countability. -/
theorem countSucc1068 {α : Ordinal.{0}} (h : α.card ≤ ℵ₀) : (α+1).card ≤ ℵ₀ := by
  rw [Ordinal.card_add_one, add_le_aleph0]
  exact ⟨h, one_le_aleph0⟩

/-- Countable ordinals color the graph. If every number-valued map
identifies adjacent vertices, no smaller cardinal can suffice. -/
theorem card1068 {V : Type} (G : SimpleGraph V) (height : V → Ordinal.{0})
    (hβ : ∀ x, (height x).card ≤ ℵ₀)
    (hne : ∀ x y, G.Adj x y → height x ≠ height y)
    (hdiag : ∀ c : V → ℕ, ∃ x y, G.Adj x y ∧ c x = c y) :
    G.chromaticCardinal = ℵ_ 1 := by
  let firstUncountable := (ℵ_ 1 : Cardinal.{0}).ord
  let f : V → Set.Iio firstUncountable := fun x ↦ ⟨height x, lt_ord.mpr (lt_aleph_one_iff.mpr (hβ x))⟩
  have hc : Nonempty (G.Coloring firstUncountable.ToType) := by
    refine ⟨Coloring.mk (fun x ↦ Ordinal.ToType.mk (f x)) ?_⟩
    intro x y hxy he
    exact hne x y hxy (congrArg Subtype.val (Ordinal.ToType.mk.injective he))
  have he : #firstUncountable.ToType = ℵ_ 1 := by simp [firstUncountable]
  unfold SimpleGraph.chromaticCardinal
  apply le_antisymm
  · exact csInf_le' ⟨firstUncountable.ToType, he, hc⟩
  · refine le_csInf ?_ ?_
    · exact ⟨_, firstUncountable.ToType, he, hc⟩
    rintro _ ⟨C, rfl, ⟨g⟩⟩
    apply aleph_one_le_iff.mpr
    by_contra! h
    have : Countable C := mk_le_aleph0_iff.mp h
    obtain ⟨e,he'⟩ := Countable.exists_injective_nat C
    obtain ⟨x,y,hxy,heq⟩ := hdiag (fun v ↦ e (g v))
    exact g.valid hxy (he' heq)

theorem mkLetter1068 : #Letter1068 = 𝔠 := by
  simp [Letter1068]

theorem mkLabel1068 : #Label1068 = 𝔠 := by
  simp [Label1068]

theorem mkWord1068 : #Word1068 = 𝔠 := by
  rw [Word1068, mk_list_eq_max, mkLetter1068, max_eq_right aleph0_le_continuum]

/-- There are at most continuum many words of countable ordinal length.
Each level has at most continuum many elements and there are ℵ₁ levels. -/
theorem small1068 : #(Σ α : (ℵ_ 1 : Cardinal.{0}).ord.ToType, Set.Iio α → Word1068) ≤ 𝔠 := by
  rw [mk_sigma]
  apply (sum_le_mk_mul_iSup _).trans
  refine (mul_le_mul' ?_ ?_).trans_eq continuum_mul_self
  · rw [mk_toType, card_ord]
    exact aleph_one_le_continuum
  · apply ciSup_le'
    intro i
    rw [mk_arrow, lift_id, lift_id, mkWord1068]
    exact (power_le_power_left continuum_ne_zero
      (lt_aleph_one_iff.mp (by simpa using mk_Iio_lt i))).trans_eq continuum_power_aleph0

/-- Every cone containing one full fiber of labels can be coded by letters. -/
theorem code1068 {V : Type} (hV : #V ≤ 𝔠) (S : Set (V × Label1068))
    (hS : ∃ t, ∀ b, (t,b) ∈ S) : Nonempty (Letter1068 ≃ ↥S) := by
  obtain ⟨t,ht⟩ := hS
  apply Cardinal.eq.mp
  rw [mkLetter1068]
  apply le_antisymm
  · rw [← mkLabel1068]
    exact mk_le_of_injective (f := fun b : Label1068 ↦ (⟨(t,b),ht b⟩ : ↥S))
      (fun _ _ h ↦ congrArg (fun p : ↥S ↦ p.val.2) h)
  · apply (mk_subtype_le _).trans
    rw [mk_prod, lift_id, lift_id, mkLabel1068]
    exact (mul_le_mul' hV le_rfl).trans_eq continuum_mul_self

/- The indexing tree consists of all countable ordinal sequences of finite
words. Its universe is small because its heights are represented by points
of the well-order of type ω₁. -/
namespace Levels1068

abbrev Ix := (ℵ_ 1 : Cardinal.{0}).ord.ToType
abbrev Node := Σ i : Ix, Set.Iio i → Word1068

noncomputable def rank (i : Ix) : Ordinal.{0} := i.toOrd.1

theorem rank_le {i j : Ix} : rank i ≤ rank j ↔ i ≤ j :=
  Ordinal.ToType.mk.symm.le_iff_le

theorem rank_lt {i j : Ix} : rank i < rank j ↔ i < j :=
  Ordinal.ToType.mk.symm.lt_iff_lt

theorem count (i : Ix) : (rank i).card ≤ ℵ₀ :=
  lt_aleph_one_iff.mp (lt_ord.mp i.toOrd.2)

noncomputable def index (α : Ordinal.{0}) (h : α.card ≤ ℵ₀) : Ix :=
  Ordinal.ToType.mk ⟨α, lt_ord.mpr (lt_aleph_one_iff.mpr h)⟩

theorem rank_index (α : Ordinal.{0}) (h : α.card ≤ ℵ₀) : rank (index α h) = α :=
  congrArg Subtype.val (Ordinal.ToType.mk.symm_apply_apply _)

noncomputable def nextIx (i : Ix) := index (rank i + 1) (countSucc1068 (count i))

theorem higher (i : Ix) : i < nextIx i := by
  rw [← rank_lt, nextIx, rank_index]
  exact lt_add_one _

theorem next_le {i j : Ix} (h : i < j) : nextIx i ≤ j := by
  rw [← rank_le, nextIx, rank_index]
  exact Order.succ_le_iff.mpr (rank_lt.mpr h)

/-- The extension order compares the overlapping words coordinate by
coordinate. The two membership proofs make transitivity direct. -/
def Below (x y : Node) : Prop :=
  x.1 ≤ y.1 ∧ ∀ i (hx : i < x.1) (hy : i < y.1), x.2 ⟨i, hx⟩ = y.2 ⟨i, hy⟩

theorem refl (x : Node) : Below x x := ⟨le_rfl, fun _ _ _ ↦ rfl⟩

theorem trans {x y z : Node} (h : Below x y) (k : Below y z) : Below x z :=
  ⟨h.1.trans k.1, fun i hx hz ↦
    (h.2 i hx (hx.trans_le h.1)).trans (k.2 i (hx.trans_le h.1) hz)⟩

theorem tree {x y z : Node} (h : Below x z) (k : Below y z) (l : x.1 ≤ y.1) :
    Below x y :=
  ⟨l, fun i hx hy ↦ (h.2 i hx (hx.trans_le h.1)).trans (k.2 i hy (hy.trans_le k.1)).symm⟩

theorem equal {x y : Node} (h : Below x y) (e : x.1 = y.1) : x = y := by
  obtain ⟨i,f⟩ := x
  obtain ⟨j,g⟩ := y
  change i = j at e
  subst j
  have hg : f = g := funext fun r ↦ h.2 r.1 r.2 r.2
  rw [hg]

noncomputable def child (x : Node) (s : Word1068) : Node :=
  ⟨nextIx x.1, fun j ↦ if h : j.1 < x.1 then x.2 ⟨j.1,h⟩ else s⟩

theorem extend (x : Node) (s : Word1068) : Below x (child x s) :=
  ⟨(higher x.1).le, fun _ hx _ ↦ by simp [child,hx]⟩

theorem last (x : Node) (s : Word1068) (h : x.1 < (child x s).1) :
    (child x s).2 ⟨x.1,h⟩ = s := dif_neg (lt_irrefl _)

theorem split {x y : Node} (h : Below x y) (ne : x ≠ y) :
    ∃ s, Below (child x s) y := by
  have hxy := lt_of_le_of_ne h.1 (fun e ↦ ne (equal h e))
  refine ⟨y.2 ⟨x.1,hxy⟩, next_le hxy, ?_⟩
  intro i hi hy
  rcases lt_trichotomy i x.1 with lt|e|gt
  · exact ((extend x _).2 i lt hi).symm.trans (h.2 i lt hy)
  · subst i
    exact last _ _ hi
  · exact (not_lt_of_ge (next_le gt) hi).elim

theorem unique {x y : Node} {s t : Word1068}
    (h : Below (child x s) y) (k : Below (child x t) y) : s = t := by
  have hy : x.1 < y.1 := (higher x.1).trans_le h.1
  have hs := h.2 x.1 (higher x.1) hy
  have ht := k.2 x.1 (higher x.1) hy
  exact (last x s (higher x.1)).symm.trans <|
    hs.trans <| ht.symm.trans (last x t (higher x.1))

/-- A countable chain has an upper bound obtained by retaining each word
once a stage is reached at which that coordinate is defined. -/
theorem upper (f : ℕ → Node) (hf : ∀ n, Below (f n) (f (n+1))) :
    ∃ z, ∀ n, Below (f n) z := by
  have mono {i j : ℕ} (h : i ≤ j) : Below (f i) (f j) := by
    induction j, h using Nat.le_induction with
    | base => exact refl _
    | succ j _ ih => exact trans ih (hf j)
  let g := fun n ↦ rank (f n).1
  let k := index (⨆ n, g n) (countSup1068 g fun n ↦ count _)
  have hk : rank k = ⨆ n, g n := rank_index _ _
  have he (n : ℕ) : (f n).1 ≤ k := rank_le.mp (hk.symm ▸ Ordinal.le_iSup g n)
  have hcover (i : Set.Iio k) : ∃ n, i.1 < (f n).1 := by
    have hi : rank i.1 < ⨆ n, g n := (rank_lt.mpr i.2).trans_eq hk
    obtain ⟨n,hn⟩ := (lt_ciSup_iff (Ordinal.bddAbove_of_small (s := Set.range g))).mp hi
    exact ⟨n, rank_lt.mp hn⟩
  choose pick hpick using hcover
  refine ⟨⟨k,fun i ↦ (f (pick i)).2 ⟨i.1,hpick i⟩⟩, fun n ↦ ⟨he n, ?_⟩⟩
  intro i hi hk'
  let j : Set.Iio k := ⟨i,hk'⟩
  rcases le_total n (pick j) with a|b
  · exact (mono a).2 i hi (hpick j)
  · exact ((mono b).2 i (hpick j) hi).symm

end Levels1068

open Levels1068 in
theorem tree1068 : Nonempty Tree1068 := by
  refine ⟨⟨Node, ⟨index 0 (by simp), fun _ ↦ []⟩, fun x ↦ rank x.1,
    fun x ↦ count x.1, Below, refl, trans, ?_, ?_, ?_, child, extend, ?_, split, unique,
    upper, small1068⟩⟩
  · exact fun h ↦ rank_le.mpr h.1
  · exact fun h k l ↦ tree h k (rank_le.mp l)
  · intro x y h e
    exact equal h (le_antisymm h.1 (rank_le.mp e.ge))
  · exact fun x _ ↦ rank_lt.mpr (higher x.1)

/-- A point of the support other than the endpoints is internal. -/
private theorem internal1068 {V : Type} {G : SimpleGraph V} {x y z : V} (w : G.Walk x y)
    (h : z ∈ w.support) (hx : z ≠ x) (hy : z ≠ y) : z ∈ w.support.tail.dropLast := by
  cases w with
  | nil => exact (hx (by simpa using h)).elim
  | cons _ w =>
    simp only [Walk.support_cons, List.mem_cons] at h
    change z ∈ w.support.dropLast
    exact List.mem_dropLast_of_mem_of_ne_getLast (h.resolve_left hx)
      (by simpa only [Walk.getLast_support] using hy)

/-- A walk whose ends lie on opposite sides of a cut contains a crossing
edge, and that edge avoids any vertices avoided by the walk. -/
private theorem walkCross1068 {V : Type} {G : SimpleGraph V} (P : V → Prop) (F : Finset V)
    {x y : V} (w : G.Walk x y) (h : ∀ z ∈ w.support, z ∉ F) (hx : P x) (hy : ¬ P y) :
    ∃ a b : V, a ∉ F ∧ b ∉ F ∧ P a ∧ ¬ P b ∧ G.Adj a b := by
  induction w with
  | nil => exact (hy hx).elim
  | @cons x v y he w ih =>
    have ht (z : V) (hz : z ∈ w.support) : z ∉ F := h _ (List.mem_cons_of_mem x hz)
    by_cases hv : P v
    · exact ih ht hv hy
    · exact ⟨x,v,h _ (List.mem_cons_self ..),ht _ w.start_mem_support,hx,hv,he⟩

/-- No finite set of vertices disjoint from the endpoints blocks every
edge across a cut separating them in an infinitely connected graph. -/
theorem avoid1068 {V : Type} (G : SimpleGraph V) (hG : G.InfinitelyConnected)
    (x y : V) (hxy : x ≠ y) (F : Finset V) (hx : x ∉ F) (hy : y ∉ F)
    (P : V → Prop) (hP : P x) (hnP : ¬ P y) :
    ∃ a b : V, a ∉ F ∧ b ∉ F ∧ P a ∧ ¬ P b ∧ G.Adj a b := by
  classical
  obtain ⟨W,hW,_,hd⟩ := hG.2 hxy
  have free : ∃ w : W, ∀ z ∈ w.val.support, z ∉ F := by
    by_contra! bad
    choose f hf hf' using bad
    let g : W → F := fun w ↦ ⟨f w, hf' w⟩
    have hi (w : W) : f w ∈ w.val.support.tail.dropLast :=
      internal1068 w.val (hf w) (fun e ↦ hx (e ▸ hf' w)) (fun e ↦ hy (e ▸ hf' w))
    have hg : Function.Injective g := by
      intro w u e
      by_contra hne
      have h := hd w.property u.property (fun h ↦ hne (Subtype.ext h))
      have he : f w = f u := congrArg Subtype.val e
      exact h (hi w) (he.symm ▸ hi u)
    exact hW (Set.finite_coe_iff.mp (Finite.of_injective g hg))
  obtain ⟨w,hw⟩ := free
  exact walkCross1068 P F w.val hw hP hnP

/-- The cut criterion expressed in the ambient vertex set. -/
theorem cross1068 {V : Type} (G : SimpleGraph V) (W : Set V)
    (hG : (G.induce W).InfinitelyConnected)
    (x y : V) (hx : x ∈ W) (hy : y ∈ W) (F : Set V) (hf : F.Finite)
    (hxf : x ∉ F) (hyf : y ∉ F) (P : V → Prop) (hP : P x) (hnP : ¬ P y) :
    ∃ a b : V, a ∈ W ∧ b ∈ W ∧ a ∉ F ∧ b ∉ F ∧ P a ∧ ¬ P b ∧ G.Adj a b := by
  classical
  have hfin : ((Subtype.val : W → V) ⁻¹' F).Finite :=
    hf.preimage Subtype.val_injective.injOn
  have hne : (⟨x,hx⟩ : W) ≠ ⟨y,hy⟩ := by
    intro e
    have he : x = y := congrArg Subtype.val e
    exact hnP (he ▸ hP)
  obtain ⟨a,b,ha,hb,hpa,hpb,hab⟩ := avoid1068 _ hG ⟨x,hx⟩ ⟨y,hy⟩ hne hfin.toFinset
    (mt hfin.mem_toFinset.mp hxf) (mt hfin.mem_toFinset.mp hyf) (fun z ↦ P z.val) hP hnP
  exact ⟨a,b,a.property,b.property,mt hfin.mem_toFinset.mpr ha,
    mt hfin.mem_toFinset.mpr hb,hpa,hpb,hab⟩

/-- There cannot be infinitely many distinct paths between two points of
a finite graph. -/
theorem infinite1068 {V : Type} (G : SimpleGraph V) (W : Set V)
    (hG : (G.induce W).InfinitelyConnected) : W.Infinite := by
  classical
  intro hfin
  let : Fintype W := hfin.fintype
  obtain ⟨x,y,hxy⟩ := hG.1.exists_pair_ne
  obtain ⟨U,hU,hp,_⟩ := hG.2 hxy
  let f : U → (G.induce W).Path x y := fun w ↦ ⟨w.val,hp w.val w.property⟩
  have hi : Function.Injective f := fun _ _ h ↦
    Subtype.ext (congrArg (fun p : (G.induce W).Path x y ↦ p.val) h)
  exact hU (Set.finite_coe_iff.mp (Finite.of_injective f hi))

/-- Every vertex has neighbours outside any given finite set. -/
theorem neighbour1068 {V : Type} (G : SimpleGraph V) (W : Set V)
    (hG : (G.induce W).InfinitelyConnected) (x : V) (hx : x ∈ W)
    (F : Set V) (hF : F.Finite) (hxf : x ∉ F) : ∃ y ∈ W, y ∉ F ∧ G.Adj x y := by
  classical
  obtain ⟨y,hy,hn⟩ := (infinite1068 G W hG).exists_notMem_finset
    (hF.insert x).toFinset
  have hny := mt (hF.insert x).mem_toFinset.mpr hn
  rw [Set.mem_insert_iff, not_or] at hny
  obtain ⟨a,b,_,hb,_,hbf,rfl,_,hab⟩ :=
    cross1068 G W hG x y hx hy F hF hxf hny.2 (fun a ↦ a = x) rfl hny.1
  exact ⟨b,hb,hbf,hab⟩

theorem twoNeighbours1068 {V : Type} (G : SimpleGraph V) (W : Set V)
    (hG : (G.induce W).InfinitelyConnected) (x : V) (hx : x ∈ W) :
    ∃ a b : V, a ∈ W ∧ b ∈ W ∧ a ≠ b ∧ G.Adj x a ∧ G.Adj x b := by
  obtain ⟨a,ha,_,hxa⟩ := neighbour1068 G W hG x hx ∅ Set.finite_empty (by simp)
  obtain ⟨b,hb,hba,hxb⟩ :=
    neighbour1068 G W hG x hx {a} (Set.finite_singleton a) hxa.ne
  exact ⟨a,b,ha,hb,Ne.symm hba,hxa,hxb⟩

/-- The first n letters of an infinite word. -/
def first1068 (b : Label1068) (n : ℕ) : Word1068 := List.ofFn (fun i : Fin n ↦ b i)

theorem firstLen1068 (b : Label1068) (n : ℕ) : (first1068 b n).length = n :=
  List.length_ofFn

theorem firstEq1068 {b c : Label1068} {n : ℕ} :
    first1068 b n = first1068 c n ↔ ∀ i < n, b i = c i := by
  rw [first1068, first1068, List.ofFn_inj]
  exact ⟨fun h i hi ↦ congrFun h ⟨i,hi⟩, fun h ↦ funext fun i ↦ h _ i.isLt⟩

theorem firstRec1068 (f : ℕ → Word1068 → Letter1068) :
    ∃ b : Label1068, ∀ n, b n = f n (first1068 b n) := by
  let w : ℕ → Word1068 :=
    Nat.rec (motive := fun _ ↦ Word1068) [] (fun n l ↦ l.concat (f n l))
  let b : Label1068 := fun n ↦ f n (w n)
  have eq (n : ℕ) : first1068 b n = w n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      change first1068 b (n+1) = (w n).concat (b n)
      rw [← ih]
      exact List.ofFn_succ' (fun i : Fin (n+1) ↦ b i)
  exact ⟨b,fun n ↦ by rw [eq]⟩

abbrev Points1068 (T : Tree1068) := T.V × Label1068

section
variable (T : Tree1068)

def cone1068 (t : T.V) : Set (Points1068 T) := {x | T.le t x.1}

noncomputable def letterMap1068 (t : T.V) : Letter1068 ≃ ↥(cone1068 T t) :=
  Classical.choice (code1068 T.small (cone1068 T t) ⟨t,fun _ ↦ T.refl t⟩)

/-- From a vertex above t, the prefix of length n of its label
specifies a child of t. The next letter selects a vertex in that cone. -/
noncomputable def next1068 (t : T.V) (b : Label1068) (n : ℕ) : Points1068 T :=
  (letterMap1068 T (T.child t (first1068 b n)) (b n)).val

theorem nextCone1068 (t : T.V) (b : Label1068) (n : ℕ) :
    T.le (T.child t (first1068 b n)) (next1068 T t b n).1 :=
  (letterMap1068 T (T.child t (first1068 b n)) (b n)).property

theorem nextHt1068 (t : T.V) (b : Label1068) (n : ℕ) :
    T.ht t < T.ht (next1068 T t b n).1 :=
  (T.higher _ _).trans_le (T.hmono (nextCone1068 T t b n))

theorem nextLe1068 (t : T.V) (b : Label1068) (n : ℕ) :
    T.le t (next1068 T t b n).1 :=
  T.trans (T.extend _ _) (nextCone1068 T t b n)

def arrow1068 (x y : Points1068 T) : Prop := ∃ n, next1068 T x.1 x.2 n = y

def graph1068 : SimpleGraph (Points1068 T) := fromRel (arrow1068 T)

theorem adj1068 {x y : Points1068 T} (h : (graph1068 T).Adj x y) :
    arrow1068 T x y ∨ arrow1068 T y x :=
  ((fromRel_adj _ _ _).mp h).2

theorem nextAdj1068 (x : Points1068 T) (n : ℕ) :
    (graph1068 T).Adj x (next1068 T x.1 x.2 n) := by
  apply (fromRel_adj _ _ _).mpr
  exact ⟨fun e ↦ (nextHt1068 T x.1 x.2 n).ne (congrArg (fun z ↦ T.ht z.1) e),
    Or.inl ⟨n,rfl⟩⟩

theorem comp1068 {x y : Points1068 T} (h : (graph1068 T).Adj x y) :
    T.le x.1 y.1 ∨ T.le y.1 x.1 := by
  rcases adj1068 T h with ⟨n,rfl⟩|⟨n,rfl⟩
  · exact .inl (nextLe1068 T _ _ _)
  · exact .inr (nextLe1068 T _ _ _)

/-- Pass to successively smaller cones, removing color n at step n
if possible. An upper bound of the chain is the base of a cone in which
each remaining color occurs in every subcone. -/
theorem robust1068 (c : Points1068 T → ℕ) :
    ∃ t : T.V, ∀ n : ℕ, (∃ x ∈ cone1068 T t, c x = n) →
      ∀ u, T.le t u → ∃ y ∈ cone1068 T u, c y = n := by
  let S := fun a n ↦ ∃ x ∈ cone1068 T a, c x = n
  have step (n : ℕ) (a : T.V) :
      ∃ b, T.le a b ∧ (S b n → ∀ u, T.le a u → S u n) := by
    by_cases h : ∃ u, T.le a u ∧ ¬ S u n
    · obtain ⟨u,hu,hn⟩ := h
      exact ⟨u,hu, fun hs ↦ (hn hs).elim⟩
    · exact ⟨a,T.refl _,fun _ u hu ↦ by_contra fun hn ↦ h ⟨u,hu,hn⟩⟩
  choose f hf using step
  let a : ℕ → T.V := Nat.rec (motive := fun _ ↦ T.V) T.root f
  obtain ⟨t,ht⟩ := T.upper a (fun n ↦ (hf n (a n)).1)
  refine ⟨t,?_⟩
  rintro n ⟨x,hx,he⟩ u hu
  exact (hf n (a n)).2 ⟨x,T.trans (ht (n+1)) hx,he⟩ u (T.trans (ht n) hu)

/-- Program the vertex at the base of the robust cone so that its
n-th neighbor has color n whenever that color occurs in the cone. -/
theorem diagonal1068 (c : Points1068 T → ℕ) :
    ∃ x y, (graph1068 T).Adj x y ∧ c x = c y := by
  obtain ⟨t,ht⟩ := robust1068 T c
  have pick (n : ℕ) (s : Word1068) : ∃ a : Letter1068,
      ∀ x ∈ cone1068 T t, c x = n →
        c (letterMap1068 T (T.child t s) a).val = n := by
    by_cases h : ∃ x ∈ cone1068 T t, c x = n
    · obtain ⟨y,hy,he⟩ := ht n h _ (T.extend t s)
      obtain ⟨a,ha⟩ := (letterMap1068 T (T.child t s)).surjective ⟨y,hy⟩
      exact ⟨a,fun _ _ _ ↦ by rw [ha]; exact he⟩
    · exact ⟨fun _ ↦ false,fun x hx he ↦ (h ⟨x,hx,he⟩).elim⟩
  choose f hf using pick
  obtain ⟨b,hb⟩ := firstRec1068 f
  let x : Points1068 T := (t,b)
  let n := c x
  refine ⟨x,_,nextAdj1068 T x n,?_⟩
  change n = c (letterMap1068 T (T.child t (first1068 b n)) (b n)).val
  rw [hb n]
  exact (hf n _ x (T.refl _) rfl).symm

theorem chromatic1068 : (graph1068 T).chromaticCardinal = ℵ_ 1 := by
  refine card1068 _ (fun x ↦ T.ht x.1) (fun x ↦ T.ht_count _) ?_ (diagonal1068 T)
  intro x y h
  rcases adj1068 T h with ⟨n,rfl⟩|⟨n,rfl⟩
  · exact (nextHt1068 T _ _ _).ne
  · exact (nextHt1068 T _ _ _).ne'

/-- After the base of a cone, comparable nodes belong to the same
child cone. -/
theorem childDown1068 {t u v : T.V} (s : Word1068)
    (htu : T.le t u) (hne : t ≠ u) (huv : T.le u v)
    (hs : T.le (T.child t s) v) : T.le (T.child t s) u := by
  obtain ⟨r,hr⟩ := T.split htu hne
  have e := T.unique hs (T.trans hr huv)
  rwa [e]

/-- Split the cone at t according to a length-k prefix of b. At the
base use each vertex's own label, elsewhere use the child word. -/
def part1068 (t : T.V) (b : Label1068) (k : ℕ) (x : Points1068 T) : Prop :=
  (x.1 = t ∧ first1068 x.2 k = first1068 b k) ∨
    ∃ d : Label1068, ∃ n : ℕ, T.le (T.child t (first1068 d n)) x.1 ∧
      k ≤ n ∧ first1068 d k = first1068 b k

theorem partRoot1068 {t : T.V} {x : Points1068 T} (he : x.1 = t) (b : Label1068) (k : ℕ) :
    part1068 T t b k x ↔ first1068 x.2 k = first1068 b k := by
  refine ⟨?_,fun h ↦ .inl ⟨he,h⟩⟩
  rintro (⟨_,h⟩|⟨d,n,hd,_⟩)
  · exact h
  · rw [he] at hd
    exact ((T.higher _ _).not_ge (T.hmono hd)).elim

theorem partDesc1068 {t : T.V} {x : Points1068 T}
    (d b : Label1068) (n k : ℕ) (h : T.le (T.child t (first1068 d n)) x.1) :
    part1068 T t b k x ↔ k ≤ n ∧ first1068 d k = first1068 b k := by
  refine ⟨?_,fun e ↦ .inr ⟨d,n,h,e⟩⟩
  rintro (⟨he,_⟩|⟨a,m,ha,hm,he⟩)
  · rw [he] at h
    exact ((T.higher _ _).not_ge (T.hmono h)).elim
  · have hw := T.unique h ha
    have hnm : n = m := by simpa only [firstLen1068] using congrArg List.length hw
    subst m
    refine ⟨hm,Eq.trans ?_ he⟩
    exact firstEq1068.mpr fun i hi ↦ firstEq1068.mp hw i (hi.trans_le hm)

theorem partDeep1068 {t : T.V} {x y : Points1068 T}
    (b : Label1068) (k : ℕ) (hx : T.le t x.1) (hne : t ≠ x.1)
    (hxy : T.le x.1 y.1) : part1068 T t b k x ↔ part1068 T t b k y := by
  have hny : t ≠ y.1 := by
    intro he
    have hback : T.le x.1 t := he ▸ hxy
    exact hne (T.eq hx ((T.hmono hx).antisymm (T.hmono hback)))
  constructor
  · rintro (⟨he,_⟩|⟨d,n,hd,e⟩)
    · exact (hne he.symm).elim
    · exact .inr ⟨d,n,T.trans hd hxy,e⟩
  · rintro (⟨he,_⟩|⟨d,n,hd,e⟩)
    · exact (hny he.symm).elim
    · exact .inr ⟨d,n,childDown1068 T _ hx hne hxy hd,e⟩

/-- At most k exceptions are needed. They are the first k neighbors
specified by the label b. -/
def block1068 (t : T.V) (b : Label1068) (k : ℕ) :=
  next1068 T t b '' Set.Iio k

theorem partEdge1068 {t : T.V} {x y : Points1068 T}
    (b : Label1068) (k : ℕ) (hx : T.le t x.1)
    (havoid : y ∉ block1068 T t b k) (h : arrow1068 T x y) :
    part1068 T t b k x ↔ part1068 T t b k y := by
  obtain ⟨n,rfl⟩ := h
  by_cases he : t = x.1
  · subst t
    rw [partRoot1068 T rfl, partDesc1068 T x.2 b n k (nextCone1068 T x.1 x.2 n)]
    refine ⟨fun eq ↦ ⟨?_,eq⟩,fun h ↦ h.2⟩
    by_contra! hn
    apply havoid
    refine ⟨n,hn,?_⟩
    have hw : first1068 b n = first1068 x.2 n :=
      firstEq1068.mpr fun i hi ↦ (firstEq1068.mp eq i (hi.trans hn)).symm
    unfold next1068
    rw [hw,firstEq1068.mp eq n hn]
  · exact partDeep1068 T b k hx he (nextLe1068 T _ _ _)

/-- In an infinitely connected induced graph contained in a cone, at
most one vertex can lie at the base. Distinct infinite labels differ on
some finite prefix, and the partition for that prefix is a finite cut. -/
theorem baseUnique1068 {W : Set (Points1068 T)} (hW : ((graph1068 T).induce W).InfinitelyConnected)
    {x : Points1068 T} (hx : x ∈ W) (hcone : ∀ a ∈ W, T.le x.1 a.1)
    (y : Points1068 T) (hy : y ∈ W) (he : y.1 = x.1) : y = x := by
  refine Prod.ext he (funext fun k ↦ ?_)
  by_contra hne
  let F := block1068 T x.1 x.2 (k+1)
  have hf : F.Finite := (Set.finite_Iio _).image _
  have hn (z : Points1068 T) (hz : z.1 = x.1) : z ∉ F := by
    rintro ⟨n,_,rfl⟩
    exact (nextHt1068 T x.1 x.2 n).ne (congrArg T.ht hz.symm)
  let P := part1068 T x.1 x.2 (k+1)
  have hp : P x := .inl ⟨rfl,rfl⟩
  have hq : ¬ P y := fun h ↦ hne (firstEq1068.mp
    ((partRoot1068 T he x.2 (k+1)).mp h) k (Nat.lt_succ_self _))
  obtain ⟨a,b,ha,hb,haf,hbf,hpa,hpb,hab⟩ :=
    cross1068 _ W hW x y hx hy F hf (hn x rfl) (hn y he) P hp hq
  apply hpb
  rcases adj1068 T hab with h|h
  · exact (partEdge1068 T _ _ (hcone a ha) hbf h).mp hpa
  · exact (partEdge1068 T _ _ (hcone b hb) haf h).mpr hpa

/-- Inside an infinitely connected induced graph, a vertex of minimal
height lies below every other vertex. -/
theorem least1068 {W : Set (Points1068 T)} (hW : ((graph1068 T).induce W).InfinitelyConnected) :
    ∃ x ∈ W, ∀ a ∈ W, T.le x.1 a.1 := by
  let h := fun x : Points1068 T ↦ T.ht x.1
  have hne := (infinite1068 _ W hW).nonempty
  obtain ⟨_,⟨x,hx,rfl⟩,hm⟩ := Ordinal.lt_wf.has_min (h '' W) (hne.image h)
  refine ⟨x,hx,?_⟩
  intro y hy
  by_contra he
  obtain ⟨a,b,_,hb,_,_,ha,hnb,hab⟩ :=
    cross1068 _ W hW x y hx hy ∅ Set.finite_empty (by simp) (by simp)
      (fun a ↦ T.le x.1 a.1) (T.refl _) he
  apply hnb
  rcases comp1068 T hab with h|h'
  · exact T.trans ha h
  · exact T.tree ha h' (not_lt.mp (hm _ ⟨b,hb,rfl⟩))

/-- After deleting the unique base vertex, all remaining points must
lie in one child cone. But the base vertex has only one neighbor in any
fixed child cone. -/
theorem none1068 (W : Set (Points1068 T)) : ¬ ((graph1068 T).induce W).InfinitelyConnected := by
  intro hW
  obtain ⟨x,hx,hcone⟩ := least1068 T hW
  have hup (y : Points1068 T) (hy : y ∈ W) (h : (graph1068 T).Adj x y) :
      ∃ n, y = next1068 T x.1 x.2 n := by
    rcases adj1068 T h with ⟨n,rfl⟩|⟨n,rfl⟩
    · exact ⟨n,rfl⟩
    · exact ((nextHt1068 T _ _ _).not_ge (T.hmono (hcone _ hy))).elim
  obtain ⟨a,b,ha,hb,hne,hxa,hxb⟩ := twoNeighbours1068 _ W hW x hx
  obtain ⟨m,rfl⟩ := hup a ha hxa
  obtain ⟨n,rfl⟩ := hup b hb hxb
  let s := first1068 x.2 m
  let P := fun z : Points1068 T ↦ T.le (T.child x.1 s) z.1
  have hp : P (next1068 T x.1 x.2 m) := nextCone1068 T _ _ m
  have hq : ¬ P (next1068 T x.1 x.2 n) := by
    intro h
    have hw : first1068 x.2 m = first1068 x.2 n :=
      T.unique h (nextCone1068 T _ _ n)
    have hmn : m = n := by simpa only [firstLen1068] using congrArg List.length hw
    exact hne (congrArg (next1068 T x.1 x.2) hmn)
  obtain ⟨u,v,_,hv,_,hvx,hpu,hpv,huv⟩ :=
    cross1068 _ W hW _ _ ha hb {x} (Set.finite_singleton _) hxa.ne.symm hxb.ne.symm P hp hq
  apply hpv
  rcases comp1068 T huv with h|h
  · exact T.trans hpu h
  · have hd : x.1 ≠ v.1 := fun e ↦ hvx (baseUnique1068 T hW hx hcone v hv e.symm)
    exact childDown1068 T s (hcone v hv) hd h hpu

end

/-- The construction excludes all infinitely connected induced
subgraphs, of any cardinality. -/
theorem solution :
    ¬ ∀ (V : Type) (G : SimpleGraph V), G.chromaticCardinal = ℵ_ 1 →
      ∃ s : Set V, s.Countable ∧ InfinitelyConnected (G.induce s) := by
  intro h
  obtain ⟨T⟩ := tree1068
  obtain ⟨s,_,hs⟩ := h (Points1068 T) (graph1068 T) (chromatic1068 T)
  exact none1068 T s hs

end OpenProblemsAttempt
