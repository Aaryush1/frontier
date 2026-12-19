import FormalConjectures.ErdosProblems.«597»

/-!
# A negative ordinal partition relation with a tree target

We use the nested-interval construction of Howe, Huffman, Kohlmeyer and
Kruer (2026). See also the earlier Lean work in
https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos597.erdos_597.lean.

For every infinite cardinal κ, put α = κ.ord. On α², the red clique
order type is bounded by α, and the blue graph omits a tree with
κ vertices. The same tree works for every proposed red order type > α.
-/

namespace OpenProblemsAttempt
noncomputable section
open Erdos597 Set Cardinal Ordinal SimpleGraph Classical
open scoped Cardinal Ordinal

variable {A : Type}

/-- The tree of finite sequences with one-symbol extension edges. -/
def branching (A : Type) : SimpleGraph (List A) where
  Adj xs ys := (∃ i, xs = i::ys) ∨ (∃ i, ys = i::xs)
  symm := ⟨fun _ _ => Or.symm⟩
  loopless := by
    constructor
    rintro x (⟨i,h⟩|⟨i,h⟩) <;>
      have he := congrArg List.length h <;> simp at he

theorem level_step {x y : List A} (h : (branching A).Adj x y) :
    x.length = y.length + 1 ∨ y.length = x.length + 1 := by
  rcases h with ⟨i,rfl⟩|⟨i,rfl⟩ <;> simp

theorem no_triangle (A : Type) : (branching A).CliqueFree 3 := by
  intro t ht
  obtain ⟨x,y,z,hxy,hxz,hyz,_⟩ := is3Clique_iff.mp ht
  have := level_step hxy
  have := level_step hxz
  have := level_step hyz
  omega

theorem parent {x y : List A} (h : (branching A).Adj x y) (he : y ≠ x.tail) : x = y.tail := by
  rcases h with ⟨i,rfl⟩|⟨i,rfl⟩
  · exact (he rfl).elim
  · rfl

theorem no_biclique (A : Type) : ¬∃ a b : Set (List A), Disjoint a b ∧ a.Infinite ∧
    b.Infinite ∧ ∀ u ∈ a, ∀ v ∈ b, (branching A).Adj u v := by
  rintro ⟨a,b,_,ha,hb,h⟩
  obtain ⟨u,hu⟩ := ha.nonempty
  obtain ⟨v,hv,hvu⟩ := ha.exists_notMem_finset {u}
  obtain ⟨w,hw,hw'⟩ := hb.exists_notMem_finset {u.tail,v.tail}
  simp only [Finset.mem_singleton,Finset.mem_insert,not_or] at hvu hw'
  exact hvu ((parent (h v hv w hw) hw'.2).trans (parent (h u hu w hw) hw'.1).symm)

variable {κ : Cardinal.{0}}

abbrev Coord (κ : Cardinal.{0}) := κ.ord.ToType

/-- Every bounded square has size less than κ, including for singular κ. -/
lemma small_box (hk : ℵ₀ ≤ κ) (i : Coord κ)
    (f : A → Coord κ × Coord κ) (hf : Function.Injective f)
    (hi : ∀ x, (f x).1 ≤ i ∧ (f x).2 ≤ i) : #A < κ := by
  have hcard : #(Coord κ) = κ := mk_ord_toType _
  have ht : #(Set.Iic i) < κ :=
    (mk_Iic_lt i (by rw [hcard];exact (type_toType _).symm) (hcard.symm ▸ hk)).trans_eq hcard
  let g : A → Set.Iic i × Set.Iic i := fun x => (⟨_,(hi x).1⟩,⟨_,(hi x).2⟩)
  have hinj : Function.Injective g := by
    intro x y he
    exact hf (Prod.ext (congrArg (fun z => z.1.val) he) (congrArg (fun z => z.2.val) he))
  apply (mk_le_of_injective hinj).trans_lt
  rw [mk_prod,Cardinal.lift_id]
  exact Cardinal.mul_lt_of_lt hk ht ht

def nests (x y : Coord κ × Coord κ) : Prop :=
  x.1 < y.1 ∧ y.1 < x.2 ∧ y.2 < x.2

def intervals (f : A → Coord κ × Coord κ) : SimpleGraph A where
  Adj x y := nests (f x) (f y) ∨ nests (f y) (f x)
  symm := ⟨fun _ _ => Or.symm⟩
  loopless := ⟨fun _ h => h.elim (fun e => e.1.false) (fun e => e.1.false)⟩

theorem no_blue (hk : ℵ₀ ≤ κ) (f : A → Coord κ × Coord κ) (hf : Function.Injective f) :
    ¬∃ g : List (Coord κ) → A, Function.Injective g ∧
       ∀ a b, (branching _).Adj a b → (intervals f).Adj (g a) (g b) := by
  rintro ⟨g,hg,h⟩
  let p (x : List (Coord κ)) := (f (g x)).1
  obtain ⟨_,⟨v,rfl⟩,hm⟩ := wellFounded_lt.has_min (Set.range p) (Set.range_nonempty p)
  let q (i : Coord κ) := f (g (i::v))
  have hi : Function.Injective q :=
    fun _ _ he => (List.cons.inj (hg (hf he))).1
  have ht : #(Coord κ) < κ := by
    refine small_box hk (f (g v)).2 q hi ?_
    intro i
    rcases h v (i::v) (Or.inr ⟨i,rfl⟩) with h'|h'
    · exact ⟨h'.2.1.le,h'.2.2.le⟩
    · exact (hm _ (Set.mem_range_self _) h'.1).elim
  exact ht.ne (mk_ord_toType _)

theorem no_long_red [LinearOrder A] [WellFoundedLT A] (hk : ℵ₀ ≤ κ)
    (f : A → Coord κ × Coord κ) (hf : Function.Injective f)
    (ho : ∀ x y, x < y → (f x).1 < (f y).1 ∨ (f x).1 = (f y).1 ∧ (f x).2 < (f y).2)
    (s : Set A) (h : (intervals f)ᶜ.IsClique s) : typeLT s ≤ κ.ord := by
  by_contra! hn
  let x : s := Ordinal.enum (LT.lt (α := s)) ⟨_,hn⟩
  have he : typein (LT.lt (α := s)) x = κ.ord := typein_enum _ hn
  have ht : #{y : s // y < x} = κ :=
    (card_typein (r := LT.lt (α := s)) x).symm.trans ((congrArg Ordinal.card he).trans (card_ord κ))
  have hlt : #{y : s // y < x} < κ := by
    let g (y : {z : s // z < x}) := f y.val.val
    apply small_box hk (max (f x).1 (f x).2) g
      ((hf.comp Subtype.val_injective).comp Subtype.val_injective)
    intro t
    let y := t.val
    have hy : y.val < x.val := t.property
    have red : ¬ (intervals f).Adj y.val x.val :=
      (h y.property x.property hy.ne).2
    change (f y).1 ≤ _ ∧ (f y).2 ≤ _
    rcases ho y x hy with hr|⟨hr,ht⟩
    · refine ⟨hr.le.trans (le_max_left _ _),?_⟩
      by_contra! hh
      exact red (Or.inl ⟨hr,(max_lt_iff.mp hh)⟩)
    · exact ⟨hr.le.trans (le_max_left _ _),ht.le.trans (le_max_right _ _)⟩
  exact hlt.ne ht

/-- One tree works simultaneously for all target order types above the
initial ordinal. The proof does not use a regularity hypothesis. -/
theorem negative_relation (hk : ℵ₀ ≤ κ) (β : Ordinal.{0}) (hβ : κ.ord < β) :
    ¬ OrdinalGraphRamsey (κ.ord ^ (2 : ℕ)) β (branching (Coord κ)) := by
  intro h
  let X := (κ.ord ^ (2 : ℕ)).ToType
  let R : Coord κ → Coord κ → Prop := (· < ·)
  obtain ⟨f⟩ : Nonempty ((· < · : X → X → Prop) ≃r Prod.Lex R R) := by
    apply Ordinal.type_eq.mp
    unfold X R Coord
    rw [type_toType,type_prod_lex,type_toType,pow_two]
  rcases h (intervals f)ᶜ (intervals f) isCompl_compl.symm with ⟨s,hs,ht⟩|hb
  · have hm : ∀ x y, x < y → (f x).1 < (f y).1 ∨ (f x).1 = (f y).1 ∧
        (f x).2 < (f y).2 := fun x y hxy => Prod.lex_iff.mp (f.map_rel_iff.mpr hxy)
    exact hβ.not_ge (ht ▸ no_long_red hk f f.injective hm s hs)
  · exact no_blue hk f f.injective hb

theorem disprove597 : ¬ ∀ (W : Type) (G : SimpleGraph W), #W ≤ ℵ_ 1 → G.CliqueFree 4 →
      (¬ ∃ A B : Set W, Disjoint A B ∧ A.Infinite ∧ B.Infinite ∧
        ∀ a ∈ A, ∀ b ∈ B, G.Adj a b) →
      OrdinalGraphRamsey ((ω_ 1) ^ (2 : ℕ)) ((ω_ 1) * ω) G := by
  intro h
  have hcard : #(Coord (ℵ_ 1)) = ℵ_ 1 := mk_ord_toType _
  let _ : Infinite (Coord (ℵ_ 1)) :=
    aleph0_le_mk_iff.mp (hcard.symm ▸ aleph0_lt_aleph_one.le)
  have hle : #(List (Coord (ℵ_ 1))) ≤ ℵ_ 1 := by rw [mk_list_eq_mk,hcard]
  have hβ : (ℵ_ 1 : Cardinal.{0}).ord < (ω_ 1) * ω := by
    rw [ord_aleph]
    simpa using mul_lt_mul_of_pos_left one_lt_omega0 (omega_pos 1)
  have hn := negative_relation aleph0_lt_aleph_one.le _ hβ
  rw [ord_aleph] at hn
  exact hn (h _ _ hle (CliqueFree.mono (by decide) (no_triangle _)) (no_biclique _))

end
end OpenProblemsAttempt


open Erdos597
open Cardinal Ordinal
open scoped Cardinal Ordinal

namespace OpenProblemsAttempt

theorem solution : ¬ (∀ (W : Type) (G : SimpleGraph W), #W ≤ ℵ_ 1 → G.CliqueFree 4 →
      (¬ ∃ A B : Set W, Disjoint A B ∧ A.Infinite ∧ B.Infinite ∧
        ∀ a ∈ A, ∀ b ∈ B, G.Adj a b) →
      OrdinalGraphRamsey ((ω_ 1) ^ (2 : ℕ)) ((ω_ 1) * ω) G) := by
  exact disprove597

end OpenProblemsAttempt
