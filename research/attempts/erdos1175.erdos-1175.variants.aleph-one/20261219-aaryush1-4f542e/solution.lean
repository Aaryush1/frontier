import FormalConjectures.ErdosProblems.«1175»

/-!
# A countable clique in any high-chromatic subgraph of Land's tree graph

The construction is Johan Land's. An earlier Lean proof of Erdős 1175's
aleph-one variant appears in Open Math Agents (see PR 304368).
We work with any infinite alphabet, and prove the existence of an infinite
clique, by iterating a high-chromatic upper neighborhood argument.
-/

namespace OpenProblemsAttempt
noncomputable section
open SimpleGraph Cardinal Classical

universe u

abbrev Height (B : Type u) := (Order.succ (#B)).ord.ToType

structure Node (B : Type u) where
  level : Height B
  label : Set.Iio level ↪ B

variable {B : Type u}

def Pre (x y : Node B) : Prop :=
  ∃ h : x.level < y.level, ∀ i : Set.Iio x.level,
    x.label i = y.label ⟨i.val,i.property.trans h⟩

def land (B : Type u) : SimpleGraph (Node B) where
  Adj x y := Pre x y ∨ Pre y x
  symm := ⟨fun _ _ => Or.symm⟩
  loopless := ⟨fun _ h => h.elim (fun e => e.1.false) (fun e => e.1.false)⟩

theorem Pre.trans {x y z : Node B} (h : Pre x y) (k : Pre y z) : Pre x z :=
  ⟨h.1.trans k.1,fun i => (h.2 i).trans (k.2 _)⟩

theorem Pre.unique {x y z : Node B} (h : Pre x z) (k : Pre y z)
    (he : x.level = y.level) : x = y := by
  rcases x with ⟨a,f⟩
  rcases y with ⟨b,g⟩
  change a = b at he
  subst b
  congr 1
  ext i
  exact (h.2 i).trans (k.2 i).symm

variable [Infinite B]

/-- Read the color of the sequence so far as its next entry. Comparable
nodes must get distinct colors, so all entries remain distinct. -/
theorem land_obstruction (C : (land B).Coloring B) : False := by
  let _ : Inhabited B := ⟨Classical.arbitrary B⟩
  let step (x : Height B) (g : ∀ y, y < x → B) : B :=
    let v (a : Set.Iio x) := g a.val a.property
    if h : Function.Injective v then C ⟨x,⟨v,h⟩⟩ else default
  let F : Height B → B := wellFounded_lt.fix step
  let G (x : Height B) (a : Set.Iio x) := F a.val
  have hF (x : Height B) (h : Function.Injective (G x)) :
      F x = C ⟨x,⟨G x,h⟩⟩ := by
    unfold F
    rw [WellFounded.fix_eq]
    exact dif_pos h
  have sep {x y : Height B} (h : x < y) (hx : Function.Injective (G x))
      (hy : Function.Injective (G y)) : F x ≠ F y := by
    rw [hF x hx,hF y hy]
    exact C.valid (Or.inl ⟨h,fun _ => rfl⟩)
  have all (x : Height B) : Function.Injective (G x) := by
    refine wellFounded_lt.induction (C := fun i : Height B => Function.Injective (G i)) x ?_
    intro i ih
    apply Function.Injective.of_lt_imp_ne
    intro a b hab
    exact sep (show a.val < b.val from hab)
      (ih _ (Set.mem_Iio.mp a.property)) (ih _ (Set.mem_Iio.mp b.property))
  have hinj : Function.Injective F := Function.Injective.of_lt_imp_ne fun x y h =>
    sep h (all x) (all y)
  have hb := mk_le_of_injective hinj
  rw [show #(Height B) = Order.succ (#B) from mk_ord_toType _] at hb
  exact (Order.lt_succ _).not_ge hb

theorem land_number (B : Type u) [Infinite B] :
    (land B).chromaticCardinal = Order.succ (#B) := by
  let S := {κ : Cardinal | ∃ (D : Type u) (_ : #D = κ), Nonempty ((land B).Coloring D)}
  have hs : Order.succ (#B) ∈ S := by
    refine ⟨Height B,mk_ord_toType _,⟨Coloring.mk Node.level ?_⟩⟩
    rintro x y (h|h)
    · exact h.1.ne
    · exact h.1.ne'
  refine le_antisymm (csInf_le' hs) (le_csInf (show S.Nonempty from ⟨_,hs⟩) ?_)
  rintro κ ⟨D,rfl,⟨C⟩⟩
  by_contra! hl
  obtain ⟨f⟩ := (Cardinal.le_def _ _).mp (Order.lt_succ_iff.mp hl)
  exact land_obstruction ((land B).recolorOfEmbedding f C)

section lifting

variable (H : (land B).Subgraph)

def Small (S : Set H.verts) : Prop :=
  ∃ c : H.verts → B, ∀ x ∈ S, ∀ y ∈ S, H.coe.Adj x y → c x ≠ c y

def cone (S : Set H.verts) (x : H.verts) : Set H.verts :=
  {y | y ∈ S ∧ H.coe.Adj x y ∧ Pre x.val y.val}

/-- If each vertex's upper neighbors can be colored, encode a chosen lower
neighbor by its value in the sequence and append that local color. -/
theorem lift_coloring (S : Set H.verts) (hh : ∀ x ∈ S, Small H (cone H S x)) :
    Small H S := by
  choose! c hc using hh
  have hcode : #(Option (B × B)) = #B := by
    rw [mk_option,mk_prod,lift_id,mul_eq_self (aleph0_le_mk B), add_one_eq (aleph0_le_mk B)]
  obtain ⟨pack⟩ := Cardinal.eq.mp hcode
  let P (y : H.verts) := ∃ x ∈ S, H.coe.Adj x y ∧ Pre x.val y.val
  let tag (y : H.verts) : Option (B × B) :=
    if h : P y then
      some (y.val.label ⟨h.choose.val.level,h.choose_spec.2.2.1⟩, c h.choose y)
    else none
  have ordered (x y : H.verts) (hx : x ∈ S) (hy : y ∈ S)
      (hxy : H.coe.Adj x y) (ht : Pre x.val y.val) : tag x ≠ tag y := by
    intro he
    have py : P y := ⟨x,hx,hxy,ht⟩
    by_cases px : P x
    · unfold tag at he
      rw [dif_pos px,dif_pos py] at he
      obtain ⟨ha,hb⟩ := Prod.mk.inj (Option.some.inj he)
      have eq : px.choose = py.choose := by
        apply Subtype.ext
        apply (px.choose_spec.2.2.trans ht).unique py.choose_spec.2.2
        have hs := ht.2 ⟨px.choose.val.level,px.choose_spec.2.2.1⟩
        exact congrArg Subtype.val (y.val.label.injective (hs.symm.trans ha))
      rw [← eq] at hb
      have hpy := py.choose_spec
      rw [← eq] at hpy
      exact hc _ px.choose_spec.1 _ ⟨hx,px.choose_spec.2⟩ _ ⟨hy,hpy.2⟩ hxy hb
    · simp [tag,px,py] at he
  refine ⟨fun t => pack (tag t),?_⟩
  intro x hx y hy hxy he
  rcases H.coe_adj_sub x y hxy with h|h
  · exact ordered x y hx hy hxy h (pack.injective he)
  · exact ordered y x hy hx hxy.symm h (pack.injective he.symm)

/-- A clique indexed by the natural numbers is obtained by repeatedly
restricting to an upper neighborhood of high chromatic cardinal. -/
theorem land_infinite_clique (hh : #B < H.coe.chromaticCardinal) :
    ∃ f : ℕ → H.verts, ∀ i j, i < j → H.coe.Adj (f i) (f j) := by
  let Large := {S : Set H.verts // ¬ Small H S}
  have hlarge : ¬ Small H Set.univ := by
    rintro ⟨f,hf⟩
    let C : H.coe.Coloring B :=
      Coloring.mk f fun {_ _} h => hf _ (Set.mem_univ _) _ (Set.mem_univ _) h
    exact hh.not_ge (csInf_le' (show #B ∈ {κ : Cardinal |
      ∃ (D : Type u) (_ : #D = κ), Nonempty (H.coe.Coloring D)} from ⟨B,rfl,⟨C⟩⟩))
  have hchoice (S : Large) : ∃ x ∈ S.val, ¬ Small H (cone H S.val x) := by
    by_contra! hn
    exact S.property (lift_coloring H S.val hn)
  choose x hx hn using hchoice
  let step (S : Large) : Large := ⟨cone H S.val (x S),hn S⟩
  let seq (n : ℕ) : Large := step^[n] ⟨_,hlarge⟩
  have hstep (n : ℕ) : (seq (n+1)).val = cone H (seq n).val (x (seq n)) := by
    unfold seq
    rw [Function.iterate_succ_apply']
  have hdec : Antitone fun n => (seq n).val := by
    apply antitone_nat_of_succ_le
    intro n
    rw [hstep]
    exact fun _ h => h.1
  refine ⟨fun i => x (seq i),fun i j hij => ?_⟩
  have hmem : x (seq j) ∈ (seq (i+1)).val := hdec (Nat.succ_le_of_lt hij) (hx (seq j))
  rw [hstep] at hmem
  exact hmem.2.1

theorem land_triangle (hh : #B < H.coe.chromaticCardinal) : ¬H.coe.CliqueFree 3 := by
  intro hf
  obtain ⟨f,hf'⟩ := land_infinite_clique H hh
  exact hf {f 0,f 1,f 2} (is3Clique_triple_iff.mpr
    ⟨hf' 0 1 (by decide),hf' 0 2 (by decide),hf' 1 2 (by decide)⟩)

end lifting

theorem disprove1175 : ¬ ∀ (V : Type u) (G : SimpleGraph V),
    G.chromaticCardinal = ℵ_ 1 → ∃ H : G.Subgraph, H.coe.CliqueFree 3 ∧
      H.coe.chromaticCardinal = ℵ_ 1 := by
  let B := ULift.{u} ℕ
  have hb : #B = ℵ₀ := by simp [B]
  have hn := land_number B
  rw [hb,succ_aleph0] at hn
  intro h
  obtain ⟨H,hfree,hcard⟩ := h _ _ hn
  exact land_triangle H (by rw [hb,hcard];exact aleph0_lt_aleph_one) hfree

end
end OpenProblemsAttempt


open Erdos1175
open Erdos1175.erdos_1175
open Erdos1175.erdos_1175.variants
open Cardinal SimpleGraph

namespace OpenProblemsAttempt

theorem solution : ¬ (∀ (V : Type*) (G : SimpleGraph V), G.chromaticCardinal = ℵ_ 1 →
      ∃ (H : G.Subgraph), H.coe.CliqueFree 3 ∧ H.coe.chromaticCardinal = ℵ_ 1) := by
  exact disprove1175

end OpenProblemsAttempt
