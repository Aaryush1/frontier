import FormalConjectures.ErdosProblems.«111»

/-!
# Labelled shifts and finite bipartization

A fresh formalization of the per-exponent upper bound of Erdős 111.
This follows the mathematical outline in @chris01-dev (Claude Code),
https://github.com/chris01-dev/erdos-111-conjecture and
https://github.com/lefttosolve2/open-math-agents/pull/10424,
which credits @JaviSoto (PR 2927) for the cardinal levels and top colouring.
See also Tanner Clary's prior formal proof, PALOMAR-2026-11-27-000058.

We use recursive line digraphs. A countable auxiliary tag separates the
projection lemma from Cantor's argument. For the finite estimate we carry
the common colour of the successors as a second function. This proves an
explicit bound: any sample of size n between 1 and s^(k+2) can be made
bipartite by deleting at most n*s edges in the labelled line of tower k.
-/

namespace OpenProblemsAttempt
noncomputable section
open Erdos111 Cardinal SimpleGraph Filter Asymptotics Classical

/-- A directed graph. -/
structure Dig where
  V : Type
  R : V → V → Prop

abbrev Dig.Arc (D : Dig) := {e : D.V × D.V // D.R e.1 e.2}

def line (D : Dig) : Dig where
  V := D.Arc
  R x y := x.val.2 = y.val.1

/-- Iterate line digraphs, applying powerset to the underlying alphabet
at each step to retain a high chromatic number. -/
noncomputable def tower : ℕ → Type → Dig
  | 0, X => ⟨X,Ne⟩
  | n+1, X => line (tower n (Set X))

/-- The number of same-colored incoming neighbors in a finite sample. -/
def load (D : Dig) (S : Finset D.V) (c : D.V → Bool) (y : D.V) :=
  (S.filter fun x => D.R x y ∧ c x = c y).card

def FiniteBound : Prop :=
  ∀ (k : ℕ) (X : Type) (D : Dig), D = tower k X → ∀ (S : Finset D.V) (s : ℕ),
    0 < s → S.card ≤ s^(k+1) →
    ∃ c d : D.V → Bool, (∀ x y, D.R x y → c y = d x) ∧ ∀ y ∈ S, load D S c y ≤ s

def DeleteBound : Prop :=
  ∀ (D : Dig) (G : SimpleGraph D.V), (∀ x y, G.Adj x y → D.R x y ∨ D.R y x) →
    ∀ (n s : ℕ), 0 < n →
    (∀ S : Finset D.V, S.card = n → ∃ c : D.V → Bool, ∀ y ∈ S, load D S c y ≤ s) →
    hG G n ≤ n * s

abbrev I := (ℵ_ 1 : Cardinal.{0}).ord.ToType

/-- A large alphabet partitioned into ω₁ levels.
The data of any countable family of levels and any subset restricted
to those levels can be encoded in one alphabet symbol. -/
def Scaled (X : Type) (level : X → I) : Prop :=
  Nonempty X ∧ #(ℕ × (ℕ → Option I) × X) ≤ #X ∧
  ∀ f : ℕ → Option I, #(Set {x : X // some (level x) ∈ Set.range f}) ≤ #X

def ScaleExists : Prop := ∃ (X : Type) (level : X → I), Scaled X level


section projection

/-- A projection is allowed a countable auxiliary label. Adjacent vertices
with the same auxiliary label must have distinct projections. -/
def Separates (D : Dig) (X : Type) : Prop :=
  ∃ (p : D.V → X) (t : D.V → ℕ), ∀ x y, D.R x y → t x = t y → p x ≠ p y

theorem distinguish {X : Type} [Nonempty X] (s t : Set X) :
    ∃ x, s = t ∨ ¬(x ∈ s ↔ x ∈ t) := by
  by_contra! hn
  exact (hn (Classical.arbitrary X)).1 (Set.ext fun x => (hn x).2)

/-- Record the membership bit of a distinguishing point. Equal tags on two
consecutive arcs force the middle set to lose and gain this point at once
if the two projected points coincide. -/
theorem project_line {X : Type} [Nonempty X] (D : Dig) (h : Separates D (Set X)) :
    Separates (line D) X := by
  obtain ⟨p,t,sep⟩ := h
  choose d hd using (distinguish (X := X))
  let f (e : D.Arc) := d (p e.val.1) (p e.val.2)
  obtain ⟨enc,henc⟩ := Countable.exists_injective_nat (ℕ × ℕ × Bool)
  let tag (e : D.Arc) := enc (t e.val.1,t e.val.2,decide (f e ∈ p e.val.1))
  refine ⟨f,tag,?_⟩
  intro e e' hlink heq he
  have hl : e.val.2 = e'.val.1 := hlink
  obtain ⟨ht,hb⟩ := Prod.mk.inj (henc heq)
  have hs := sep _ _ e.property (ht.trans (congrArg t hl.symm))
  apply (hd _ _).resolve_left hs
  have hv : decide (f e ∈ p e.val.1) = decide (f e' ∈ p e'.val.1) := (Prod.mk.inj hb).2
  have hv' : f e ∈ p e.val.1 ↔ f e' ∈ p e'.val.1 := by simpa using hv
  rw [←he,←hl] at hv'
  exact hv'

theorem tower_project (k : ℕ) (X : Type) [Nonempty X] : Separates (tower k X) X := by
  induction k generalizing X with
  | zero =>
    rw [tower]
    exact ⟨id,fun _ => 0,fun _ _ h _ => h⟩
  | succ k ih =>
    rw [tower]
    exact project_line _ (ih (Set X))

/-- A proper coloring of a line digraph induces a coloring of the base
digraph by sets of outgoing colors. The base case is Cantor's theorem. -/
theorem tower_rigid (k : ℕ) (X : Type) :
    ∀ f : (tower k (Set X)).V → X,
      (∀ x y, (tower k (Set X)).R x y → f x ≠ f y) → False := by
  induction k generalizing X with
  | zero =>
    rw [tower]
    intro f hf
    exact Function.cantor_injective f fun s t he => by_contra fun hn => hf s t hn he
  | succ k ih =>
    rw [tower]
    intro f hf
    let D := tower k (Set (Set X))
    let out (x : D.V) := {a : X | ∃ e : D.Arc, e.val.1 = x ∧ f e = a}
    apply ih (Set X) out
    intro x y hxy he
    let e : D.Arc := ⟨(x,y),hxy⟩
    have hmem : f e ∈ out x := ⟨e,rfl,rfl⟩
    rw [he] at hmem
    obtain ⟨e',hy,hc⟩ := hmem
    exact hf e e' hy.symm hc.symm

end projection


section coding

def colored (D : Dig) (L : D.Arc → I) : SimpleGraph D.Arc where
  Adj e f := ((line D).R e f ∨ (line D).R f e) ∧ L e ≠ L f
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.2 rfl⟩

/-- Remember a label of an outgoing arc of each color, if one exists.
When two ends have the same record, the label of the arc between them
must occur in that record. -/
theorem record (D : Dig) (L : D.Arc → I) (C : (colored D L).Coloring ℕ) :
    ∃ f : D.V → ℕ → Option I, ∀ e : D.Arc, f e.val.1 = f e.val.2 →
      some (L e) ∈ Set.range (f e.val.1) := by
  let out (x : D.V) (i : ℕ) := ∃ e : D.Arc, e.val.1 = x ∧ C e = i
  let f (x : D.V) (i : ℕ) := if h : out x i then some (L h.choose) else none
  refine ⟨f,?_⟩
  intro e he
  have h0 : out e.val.1 (C e) := ⟨e,rfl,rfl⟩
  have h1 : out e.val.2 (C e) := by
    by_contra hn
    have := congrFun he (C e)
    simp [f,h0,hn] at this
  have eq : L e = L h1.choose := by
    by_contra hn
    exact C.valid (show (colored D L).Adj e h1.choose from
      ⟨Or.inl h1.choose_spec.1.symm,hn⟩) h1.choose_spec.2.symm
  refine ⟨C e,?_⟩
  rw [he]
  simp [f,h1,eq]

theorem high_label {X : Type} {level : X → I} (sc : Scaled X level) (k : ℕ) :
    ∃ L : (tower k (Set X)).Arc → I, ∀ _C : (colored _ L).Coloring ℕ, False := by
  let D := tower k (Set X)
  have hv : Nonempty X := sc.1
  obtain ⟨p,t,hsep⟩ := tower_project k (Set X)
  choose d hd using (distinguish (X := X))
  let L (e : D.Arc) := level (d (p e.val.1) (p e.val.2))
  refine ⟨L,fun C => ?_⟩
  obtain ⟨f,hf⟩ := record D L C
  obtain ⟨pack⟩ := (Cardinal.le_def _ _).mp sc.2.1
  let B (w : ℕ → Option I) : Set X := {x | some (level x) ∈ Set.range w}
  have hclip (w : ℕ → Option I) : ∃ code : Set X → X,
      ∀ s t, code s = code t → ∀ a ∈ B w, a ∈ s ↔ a ∈ t := by
    obtain ⟨enc⟩ := (Cardinal.le_def _ _).mp (sc.2.2 w)
    refine ⟨fun s => enc {a : B w | a.val ∈ s},?_⟩
    intro u v he a ha
    exact Set.ext_iff.mp (enc.injective he) ⟨a,ha⟩
  choose code hcode using hclip
  apply tower_rigid k X (fun x => pack (t x, f x, code (f x) (p x)))
  intro x y hxy he
  obtain ⟨ht,h'⟩ := Prod.mk.inj (pack.injective he)
  obtain ⟨hw,hc⟩ := Prod.mk.inj h'
  rw [←hw] at hc
  exact (hd _ _).resolve_left (hsep x y hxy ht) (hcode _ _ _ hc _ (hf ⟨(x,y),hxy⟩ hw))

theorem chromatic_eq {D : Dig} {L : D.Arc → I}
    (h : ∀ _C : (colored D L).Coloring ℕ, False) :
    (colored D L).chromaticCardinal = ℵ_ 1 := by
  let S := {κ : Cardinal | ∃ (K : Type) (_ : #K = κ), Nonempty ((colored D L).Coloring K)}
  have hs : ℵ_ 1 ∈ S := ⟨I,mk_ord_toType _,⟨Coloring.mk L fun {_ _} hh => hh.2⟩⟩
  apply le_antisymm (csInf_le' hs)
  apply le_csInf (show S.Nonempty from ⟨_,hs⟩)
  rintro κ ⟨E,rfl,⟨C⟩⟩
  by_contra! hl
  have he : #E ≤ #ℕ := by rw [mk_nat]; exact lt_aleph_one_iff.mp hl
  obtain ⟨e⟩ := (Cardinal.le_def _ _).mp he
  exact h ((colored D L).recolorOfEmbedding e C)

end coding

section

/-- Use one level of size ℶ_(α+1) at each α below ω₁. The regularity of ω₁
bounds the countably many levels in a profile, leaving room to encode all
their subsets in the next level. -/
theorem scaleExists : ScaleExists := by
  let A (i : I) := (ℶ_ (i.toOrd.val + 1)).ord.ToType
  let X := Σ i : I, A i
  have hi : #I = ℵ_ 1 := mk_ord_toType _
  have hω : (0 : Ordinal.{0}) < (ℵ_ 1).ord := by
    rw [← ord_zero, ord_lt_ord]
    exact aleph0_pos.trans aleph0_lt_aleph_one
  have hs (a : Ordinal.{0}) (ha : a < (ℵ_ 1).ord) : ℶ_ (a+1) ≤ #X := by
    let j : I := Ordinal.ToType.mk ⟨a,ha⟩
    change ℶ_ (a+1) ≤ #(Σ i : I, A i)
    rw [mk_sigma]
    have h := le_sum (fun i : I => #(A i)) j
    simpa only [A, j, Ordinal.ToType.toOrd, OrderIso.symm_apply_apply, mk_ord_toType] using h
  have hX : 𝔠 ≤ #X := by simpa only [zero_add, beth_one] using hs 0 hω
  have h0 := aleph0_le_continuum.trans hX
  refine ⟨X, Sigma.fst, mk_ne_zero_iff.mp (aleph0_pos.trans_le h0).ne', ?_, ?_⟩
  · have hI : #(Option I) ≤ 𝔠 := by
      rw [mk_option, hi, add_eq_left aleph0_lt_aleph_one.le
        (one_le_aleph0.trans aleph0_lt_aleph_one.le)]
      exact aleph_one_le_continuum
    have hf : #(ℕ → Option I) ≤ #X := by
      rw [mk_arrow, lift_id, lift_id, mk_nat]
      exact (power_le_power_right hI).trans (continuum_power_aleph0.le.trans hX)
    simp only [mk_prod, lift_id, mk_nat]
    calc
      _ ≤ ℵ₀ * (#X * #X) := by gcongr
      _ = #X := by rw [mul_eq_self h0, aleph0_mul_eq h0]
  · intro f
    let r (n : ℕ) : Ordinal.{0} := (f n).elim 0 (fun i => i.toOrd.val)
    let b := ⨆ n, r n + 1
    have hb : b < (ℵ_ 1).ord := by
      apply Ordinal.iSup_add_one_lt_of_lt_cof
      · rw [mk_nat, isRegular_aleph_one.cof_ord]
        exact aleph0_lt_aleph_one
      · intro n
        unfold r
        cases f n with
        | none => exact hω
        | some i => exact i.toOrd.property
    have hb1 : 1 ≤ b := by
      apply le_trans _ (Ordinal.le_iSup (fun n => r n + 1) 0)
      exact le_add_self
    have hIb : #I ≤ ℶ_ b := by
      rw [hi]
      exact aleph_one_le_continuum.trans (beth_one.ge.trans (beth_le_beth.mpr hb1))
    let J := {i : I // some i ∈ Set.range f}
    let S := {x : X // some x.1 ∈ Set.range f}
    let e : S → Σ j : J, A j.val := fun x => ⟨⟨x.val.1,x.property⟩, x.val.2⟩
    have he : Function.Injective e := by
      intro x y h
      exact Subtype.ext (congrArg (fun z : Σ j : J, A j.val => (⟨z.1.val,z.2⟩ : X)) h)
    have hJ : #J ≤ ℶ_ b := (mk_subtype_le _).trans hIb
    have hS : #S ≤ ℶ_ b := by
      apply (mk_le_of_injective he).trans
      rw [mk_sigma]
      apply (sum_le_sum _ (fun _ : J => ℶ_ b) ?_).trans
      · rw [sum_const']
        calc
          _ ≤ ℶ_ b * ℶ_ b := by gcongr
          _ = _ := mul_eq_self (aleph0_le_beth b)
      · intro j
        change #((ℶ_ (j.val.toOrd.val + 1)).ord.ToType) ≤ ℶ_ b
        rw [mk_ord_toType, beth_le_beth]
        obtain ⟨n, hn⟩ := j.property
        simpa only [r, hn, Option.elim_some] using Ordinal.le_iSup (fun n => r n + 1) n
    rw [mk_set]
    exact (power_le_power_left (by norm_num) hS).trans ((beth_add_one b).ge.trans (hs b hb))

end

section

/-- In a sample of at most `m * s` arcs there are at most `m` heavy
vertices, where heavy means having more than `s` incoming sample arcs.
Pull the colors of these vertices back along the source map. At all
other vertices use the opposite of the common successor color. -/
private theorem finite_line_step (D : Dig) (s m : ℕ) (hs : 0 < s)
    (ih : ∀ H : Finset D.V, H.card ≤ m →
      ∃ c d : D.V → Bool, (∀ x y, D.R x y → c y = d x) ∧ ∀ y ∈ H, load D H c y ≤ s)
    (S : Finset D.Arc) (hS : S.card ≤ m * s) :
    ∃ c d : (line D).V → Bool, (∀ x y, (line D).R x y → c y = d x) ∧
      ∀ y ∈ S, load (line D) S c y ≤ s := by
  let dst (e : D.Arc) := e.val.2
  let H := (S.image dst).filter fun v => s < (S.filter fun e => dst e = v).card
  have hH : H.card ≤ m := by
    apply Nat.le_of_mul_le_mul_right _ hs
    calc
      _ = ∑ _v ∈ H, s := (Finset.sum_const_nat fun _ _ => rfl).symm
      _ ≤ ∑ v ∈ H, (S.filter fun e => dst e = v).card :=
        Finset.sum_le_sum fun _v hv => (Finset.mem_filter.mp hv).2.le
      _ = (S.filter fun e => dst e ∈ H).card := Finset.sum_card_fiberwise_eq_card_filter S H dst
      _ ≤ S.card := Finset.card_filter_le _ _
      _ ≤ m * s := hS
  obtain ⟨c, d, hcd, hc⟩ := ih H hH
  let F (x : D.V) := if x ∈ H then c x else !(d x)
  refine ⟨fun e : D.Arc => F e.val.1, fun e : D.Arc => F e.val.2,
    fun _ _ he => congrArg F (Eq.symm he), ?_⟩
  intro y _hy
  by_cases hy : y.val.1 ∈ H
  · -- At a heavy vertex every incoming arc of matching color has heavy source.
    apply le_trans _ (hc y.val.1 hy)
    unfold load
    apply Finset.card_le_card_of_injOn (fun e : D.Arc => e.val.1)
    · intro e he
      obtain ⟨_, hey, heq⟩ := Finset.mem_filter.mp he
      change e.val.2 = y.val.1 at hey
      change F e.val.1 = F y.val.1 at heq
      have hrel : D.R e.val.1 y.val.1 := hey ▸ e.property
      by_cases hx : e.val.1 ∈ H
      · exact Finset.mem_filter.mpr ⟨hx, hrel, by simpa [F, hx, hy] using heq⟩
      · simp [F, hx, hy, hcd _ _ hrel] at heq
    · intro e he f hf hef
      have he' : e.val.2 = y.val.1 := (Finset.mem_filter.mp he).2.1
      have hf' : f.val.2 = y.val.1 := (Finset.mem_filter.mp hf).2.1
      exact Subtype.ext (Prod.ext hef (he'.trans hf'.symm))
  · -- Light vertices already have small total indegree.
    have hdeg : (S.filter fun e => dst e = y.val.1).card ≤ s := by
      by_contra! hg
      obtain ⟨e, he⟩ := Finset.card_pos.mp (hs.trans hg)
      obtain ⟨heS, heq⟩ := Finset.mem_filter.mp he
      exact hy (Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨e, heS, heq⟩, hg⟩)
    apply le_trans _ hdeg
    unfold load
    apply Finset.card_le_card
    intro e he
    obtain ⟨heS, hey, _⟩ := Finset.mem_filter.mp he
    exact Finset.mem_filter.mpr ⟨heS, hey⟩

theorem finiteBound : FiniteBound := by
  intro k
  induction k with
  | zero =>
    intro X D _ S s _ hS
    refine ⟨fun _ => false, fun _ => false, fun _ _ _ => rfl, fun _ _ => ?_⟩
    exact (Finset.card_filter_le _ _).trans (by simpa using hS)
  | succ k ih =>
    intro X D hD S s hs hS
    subst D
    rw [pow_succ] at hS
    exact finite_line_step (tower k (Set X)) s (s^(k+1)) hs
      (fun H => ih (Set X) _ rfl H s hs) S hS

end

section

/-- Keep the edges crossing the two color classes. Every other edge can be
charged to the head of a same-colored arc, at most `s` charges per vertex. -/
theorem deleteBound : DeleteBound := by
  intro D G hGdir n s hn hcolor
  unfold hG
  apply csSup_le'
  rintro _ ⟨S, hS, rfl⟩
  have hf : S.Finite := Set.finite_of_ncard_pos (hS.symm ▸ hn)
  let T := hf.toFinset
  have hT : T.card = n := (Set.ncard_eq_toFinset_card S hf).symm.trans hS
  obtain ⟨c, hc⟩ := hcolor T hT
  let A : Set S := {x | c x = true}
  let H := (G.induce S).between A Aᶜ
  let B (y : D.V) : Finset (Sym2 D.V) :=
    (T.filter fun x => D.R x y ∧ c x = c y).image fun x => s(x, y)
  have hB (x y : S) (hxy : D.R x y) (hcol : c x = c y) :
      s(x.val, y.val) ∈ T.biUnion B :=
    Finset.mem_biUnion.mpr ⟨y.val, hf.mem_toFinset.mpr y.property,
      Finset.mem_image.mpr ⟨x.val, Finset.mem_filter.mpr
        ⟨hf.mem_toFinset.mpr x.property, hxy, hcol⟩, rfl⟩⟩
  calc
    bipartiteDistance (G.induce S) ≤ ((G.induce S).edgeSet \ H.edgeSet).ncard :=
      Nat.sInf_le ⟨H, between_le, between_isBipartite disjoint_compl_right, rfl⟩
    _ ≤ (↑(T.biUnion B) : Set (Sym2 D.V)).ncard := by
      refine Set.ncard_le_ncard_of_injOn (Sym2.map Subtype.val) ?_
        (Sym2.map.injective Subtype.val_injective).injOn (Finset.finite_toSet _)
      intro e
      induction e using Sym2.inductionOn with
      | _ x y =>
        rintro ⟨hxy, hnot⟩
        have heq : c x = c y := by
          by_contra hne
          apply hnot
          refine between_adj.mpr ⟨hxy, ?_⟩
          change c x = true ∧ ¬c y = true ∨ ¬c x = true ∧ c y = true
          cases hx : c x <;> cases hy : c y <;> simp [hx, hy] at hne ⊢
        change s(x.val, y.val) ∈ T.biUnion B
        rcases hGdir x y hxy with h | h
        · exact hB x y h heq
        · rw [Sym2.eq_swap]
          exact hB y x h heq.symm
    _ = (T.biUnion B).card := Set.ncard_coe_finset _
    _ ≤ T.card * s := Finset.card_biUnion_le_card_mul T B s fun y hy =>
      Finset.card_image_le.trans (hc y hy)
    _ = n * s := by rw [hT]

end

/-- Given an exponent, choose a sufficiently high tower, then use the
finite-sample estimate with the ceiling of a real power. -/
theorem upper_proof (finite : FiniteBound) (delete : DeleteBound) (scale : ScaleExists) :
    ∀ ε : ℝ, 0 < ε → ∃ (V : Type) (G : SimpleGraph V),
      G.chromaticCardinal = ℵ_ 1 ∧
        (fun n : ℕ => (hG G n : ℝ)) =O[atTop] (fun n : ℕ => (n : ℝ) ^ (1 + ε)) := by
  intro ε hε
  obtain ⟨X,level,sc⟩ := scale
  obtain ⟨k,hk⟩ := exists_nat_gt (1/ε)
  let D := tower k (Set X)
  obtain ⟨L,hL⟩ := high_label sc k
  refine ⟨D.Arc,colored D L,chromatic_eq hL,?_⟩
  apply Asymptotics.IsBigO.of_bound 2
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  let s := ⌈(n:ℝ)^ε⌉₊
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by positivity
  have hp : 1 ≤ (n:ℝ)^ε := Real.one_le_rpow hn' hε.le
  have hs : (n:ℝ)^ε ≤ s := Nat.le_ceil _
  have hs0 : 0 < s := by
    have : 1 ≤ (s:ℝ) := hp.trans hs
    exact_mod_cast this
  have hpow : n ≤ s^(k+1+1) := by
    have hex : 1 ≤ ε*((k+1+1:ℕ):ℝ) := by
      push_cast
      nlinarith [(div_lt_iff₀ hε).mp hk]
    have hh : (n:ℝ) ≤ (s:ℝ)^(k+1+1) := by
      calc
        _ = (n:ℝ)^(1:ℝ) := (Real.rpow_one _).symm
        _ ≤ (n:ℝ)^(ε*((k+1+1:ℕ):ℝ)) := Real.rpow_le_rpow_of_exponent_le hn' hex
        _ = ((n:ℝ)^ε)^(k+1+1) := Real.rpow_mul_natCast hn0.le _ _
        _ ≤ _ := pow_le_pow_left₀ (by positivity) hs _
    exact_mod_cast hh
  have he : hG (colored D L) n ≤ n*s := by
    apply delete (line D) (colored D L) (fun _ _ h => h.1) n s hn
    intro S hS
    obtain ⟨c,_,_,hc⟩ := finite (k+1) X (line D) (by rw [tower]) S s hs0 (hS.trans_le hpow)
    exact ⟨c,hc⟩
  have hs' : (s:ℝ) < (n:ℝ)^ε+1 := Nat.ceil_lt_add_one (by positivity)
  rw [Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (by positivity),Real.rpow_add hn0,
    Real.rpow_one]
  calc
    _ ≤ (n:ℝ)*s := by exact_mod_cast he
    _ ≤ (n:ℝ)*(2*(n:ℝ)^ε) := mul_le_mul_of_nonneg_left (by linarith) hn0.le
    _ = _ := by ring

end
end OpenProblemsAttempt


open Erdos111
open Erdos111.erdos_111
open Erdos111.erdos_111.variants
open Filter Asymptotics Cardinal SimpleGraph Set

namespace OpenProblemsAttempt

theorem solution : ∀ ε : ℝ, 0 < ε → ∃ (V : Type) (G : SimpleGraph V),
      G.chromaticCardinal = ℵ_ 1 ∧
        (fun n : ℕ => (hG G n : ℝ)) =O[atTop] (fun n : ℕ => (n : ℝ) ^ (1 + ε)) := by
  exact upper_proof finiteBound deleteBound scaleExists

end OpenProblemsAttempt
