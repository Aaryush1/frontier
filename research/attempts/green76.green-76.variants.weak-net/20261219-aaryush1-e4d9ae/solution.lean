import FormalConjectures.GreensOpenProblems.«76»

/-!
# Weak rectangle nets by thresholded multiscale packing

This formalization builds on Shira Zerbib, *A linear bound for piercing
axis-parallel rectangles*, https://hexagonmath.org/2612.01301v2, and the
box-certificate idea of W. Rao, T. Eom and M. Kim, arXiv:2610.16703.
Prior formal work includes the integer estimate in Open Math Agents
PRs 266922 and 267013 by @yizhizhangxiu, which report the stronger constant
80. The proof below is an independent formalization with constant 480.

The main intermediate statement is `Rounding` for a family of nonempty boxes
with strict inclusions removed. A sample of a multiset cover leaves a family
with small matching number, as proved by counting certificates of four extrema.
`economize` gives a cheaper multiset cover of the remaining boxes by doubling
integer point weights. Iteration finishes the argument. The finite grid of
extremal coordinates in `netOfRounding` connects it to the stated problem.

The geometric input to `economize` is a bound for the size of an indexed
family in terms of maximum depth and matching number. For this we label
rectangles using the crossing order. In decreasing powers of 16, we assign
each rectangle a single stopping scale and a sign. A rectangle stops if
it witnesses local density or collects a threshold of charges from earlier
scales. The latter test uses a window that shrinks in each successive round.
`Stop.cumulative` controls the sum of the earlier charges, while
`Stop.raise_bound` limits the number of new rectangles stopped by the test.
The chosen scales and signs give weights in discrete intervals. Counting
weighted intersecting pairs controls the energy of these weights, which
yields the desired packing inequality.
-/

open Green76
open scoped Finset

namespace OpenProblemsAttempt

noncomputable section
open Classical

abbrev Pt := ℝ × ℝ

structure Box where
  lo : Pt
  hi : Pt
  ok : lo ≤ hi

def Box.region (B : Box) : Set Pt := Set.Icc B.lo B.hi

theorem Box.low (B : Box) : B.lo ∈ B.region := ⟨le_rfl, B.ok⟩

def Thin (F : Finset Box) : Prop :=
  ∀ R ∈ F, ∀ T ∈ F, R.region ⊆ T.region → T.region ⊆ R.region

def Pack (F : Finset Box) (v : ℕ) : Prop :=
  ∀ S ⊆ F, (S : Set Box).PairwiseDisjoint Box.region → #S ≤ v

def Hit (F : Finset Box) (P : Finset Pt) : Prop :=
  ∀ R ∈ F, ∃ p ∈ P, p ∈ R.region

def Miss (F : Finset Box) (P : Finset Pt) : Finset Box :=
  F.filter fun R => ∀ p ∈ P, p ∉ R.region

def Mass {α : Type} [Fintype α] (x : α → Pt) (S : Set Pt) : ℕ :=
  #{i | x i ∈ S}

def Heavy {α : Type} [Fintype α] (F : Finset Box) (x : α → Pt) (k : ℕ) : Prop :=
  ∀ R ∈ F, k ≤ Mass x R.region

def Rect {α : Type} (x : α → Pt) (b : Finset α) : Set Pt :=
  {p | (∃ i ∈ b, (x i).1 ≤ p.1) ∧ (∃ i ∈ b, p.1 ≤ (x i).1) ∧
       (∃ i ∈ b, (x i).2 ≤ p.2) ∧ (∃ i ∈ b, p.2 ≤ (x i).2)}

theorem mem_Rect {α : Type} {x : α → Pt} {b : Finset α} {i : α}
    (hi : i ∈ b) : x i ∈ Rect x b :=
  ⟨⟨i, hi, le_rfl⟩, ⟨i, hi, le_rfl⟩, ⟨i, hi, le_rfl⟩, ⟨i, hi, le_rfl⟩⟩

def Bundles {α : Type} [Fintype α] (x : α → Pt) (s : ℕ) : Finset (Finset (Finset α)) :=
  (Finset.univ.powersetCard s).filter fun C =>
    (∀ b ∈ C, #b = 4) ∧ (C : Set (Finset α)).PairwiseDisjoint (Rect x)

def BundleBound : Prop :=
  ∀ {α : Type} [Fintype α] (x : α → Pt) (s : ℕ),
    #(Bundles x s) ≤ (Fintype.card α).choose (4 * s) * 3 ^ (4 * s)

def Counting : Prop :=
  ∀ {n k s m : ℕ} (x : Fin n → Pt) (F : Finset Box), 0 < k → 0 < s →
    Heavy F x (8 * k) →
    (∀ y : Fin m → Fin n, ¬ Pack (Miss F (Finset.univ.image (x ∘ y))) (s - 1)) →
    n ^ m * k ^ (4 * s) ≤ (4 * n).choose (4 * s) * 3 ^ (4 * s) * (n - 4*k*s) ^ m

def PackingBound : Prop :=
  ∀ {ι : Type} [Fintype ι] (B : ι → Box) (D v : ℕ),
    (∀ i j, (B i).region ⊆ (B j).region → (B j).region ⊆ (B i).region) →
    (∀ p : Pt, #{i | p ∈ (B i).region} ≤ D) →
    (∀ S : Finset ι, (S : Set ι).PairwiseDisjoint (fun i => (B i).region) → #S ≤ v) →
    Fintype.card ι ≤ 2^26 * D * v

def Economy : Prop :=
  ∀ (F : Finset Box) (v : ℕ), F.Nonempty → Thin F → Pack F v →
    ∃ (n k : ℕ) (x : Fin n → Pt), 0 < k ∧ Heavy F x k ∧ n ≤ 2^27 * v * k

def Rounding : Prop :=
  ∀ (F : Finset Box) (n k : ℕ) (x : Fin n → Pt), 0 < k → Thin F → Heavy F x k →
    ∃ P : Finset Pt, #P * k ≤ 480 * n ∧ Hit F P

def Nets : Prop :=
  ∀ (A : Finset Pt) (k : ℕ), 0 < k →
    ∃ P : Finset Pt, #P * k ≤ 480 * #A ∧ HitsRichRectangles k A P

/-- Fractional profiles used only for the packing estimate. -/
def Touch (R T : Box) : Prop := ∃ p, p ∈ R.region ∧ p ∈ T.region

def PairEnergy {ι : Type} [Fintype ι] (B : ι → Box) (w : ι → ℝ) : ℝ :=
  ∑ i, ∑ j, if Touch (B i) (B j) then w i * w j else 0

def Energy : Prop :=
  ∀ {ι : Type} [Fintype ι] (B : ι → Box) (D : ℕ), 0 < D →
    (∀ i j, (B i).region ⊆ (B j).region → (B j).region ⊆ (B i).region) →
    (∀ p : Pt, #{i | p ∈ (B i).region} ≤ D) →
    ∃ (ρ : Type) (_ : Fintype ρ) (w : ρ → ι → ℝ), Fintype.card ρ ≤ 64 * D ∧
      (∀ r i, 0 ≤ w r i) ∧
      (∑ r, ∑ i, w r i) = Fintype.card ι ∧
      (∑ r, PairEnergy B (w r)) ≤ 100000 * (Fintype.card ι : ℝ)

def drift (e : Bool) (a b : ℕ) : ℤ :=
  if e then 16 * ((b:ℤ) - a) else 16 * ((a:ℤ) - b)

def Oriented (e : Bool) (a b w v : ℕ) : Prop :=
  v ≤ w ∧ 0 ≤ drift e a b ∧ drift e a b ≤ 6*(w:ℤ) ∧
    (v < w → 3*(w:ℤ) ≤ drift e a b)

def PairCost {ι : Type} (B : ι → Box) (l W : ι → ℕ) (e : ι → Bool) (i j : ι) : ℝ :=
  if Touch (B i) (B j) ∧ e i = e j ∧ Oriented (e i) (l i) (l j) (W i) (W j)
  then 1 / (W i : ℝ) else 0

def ProfileBound : Prop :=
  ∀ {ι : Type} [Fintype ι] (B : ι → Box) (l W : ι → ℕ) (e : ι → Bool) (D : ℕ),
    0 < D → (∀ i, l i ≤ D) → (∀ i, 0 < W i) → (∀ i, W i ≤ D) →
    (∀ i j, W i < W j → 16 * W i ≤ W j) →
    (∑ i, ∑ j, PairCost B l W e i j) ≤ 50000 * (Fintype.card ι : ℝ) →
    ∃ (ρ : Type) (_ : Fintype ρ) (w : ρ → ι → ℝ), Fintype.card ρ ≤ 64 * D ∧
      (∀ r i, 0 ≤ w r i) ∧
      (∑ r, ∑ i, w r i) = Fintype.card ι ∧
      (∑ r, PairEnergy B (w r)) ≤ 100000 * (Fintype.card ι : ℝ)

section

namespace BundleCode

variable {α : Type} {x : α → Pt} {C D : Finset (Finset α)}
    {b c : Finset α} {u v : α}

abbrev Valid (x : α → Pt) (C : Finset (Finset α)) : Prop :=
  (∀ b ∈ C, #b = 4) ∧ (C : Set (Finset α)).PairwiseDisjoint (Rect x)

def pool (C : Finset (Finset α)) : Finset α := C.biUnion id

theorem mem_pool : v ∈ pool C ↔ ∃ b ∈ C, v ∈ b := Finset.mem_biUnion

theorem unique (h : Valid x C) (hb : b ∈ C) (hc : c ∈ C) (hvb : v ∈ b)
    (hvc : v ∈ c) : b = c := by
  by_contra hne
  exact Set.disjoint_left.mp (h.2 hb hc hne) (mem_Rect hvb) (mem_Rect hvc)

theorem count_pool (h : Valid x C) : #(pool C) = 4 * #C := by
  have hd : (C : Set (Finset α)).PairwiseDisjoint id := by
    intro b hb c hc hbc
    exact Finset.disjoint_left.mpr fun _ hv hw => hbc (unique h hb hc hv hw)
  rw [pool, Finset.card_biUnion hd]
  calc
    _ = ∑ _b ∈ C, 4 := Finset.sum_congr rfl (fun b hb => h.1 b hb)
    _ = _ := by simp [mul_comm]

variable [Fintype α]

/-- A total sweep order even for points with identical coordinates. -/
def key (x : α → Pt) (v : α) : Lex (ℝ × Fin (Fintype.card α)) :=
  toLex ((x v).1, Fintype.equivFin α v)

theorem key_inj (x : α → Pt) : Function.Injective (key x) := by
  intro u v h
  exact (Fintype.equivFin α).injective (congrArg Prod.snd (toLex.injective h))

theorem x_le (h : key x u ≤ key x v) : (x u).1 ≤ (x v).1 :=
  Prod.Lex.monotone_fst (key x u) (key x v) h

/-- The least label of the unique group containing a point. -/
def first (x : α → Pt) (C : Finset (Finset α)) (v : α) : α :=
  if h : ∃ u, ∃ b ∈ C, v ∈ b ∧ u ∈ b ∧ ∀ i ∈ b, key x u ≤ key x i then
    h.choose
  else v

theorem first_spec (h : Valid x C) (hb : b ∈ C) (hv : v ∈ b) :
    first x C v ∈ b ∧ ∀ i ∈ b, key x (first x C v) ≤ key x i := by
  have hh : ∃ u, ∃ b ∈ C, v ∈ b ∧ u ∈ b ∧ ∀ i ∈ b, key x u ≤ key x i := by
    obtain ⟨w, hw, he⟩ := b.exists_min_image (key x) ⟨v,hv⟩
    exact ⟨w,b,hb,hv,hw,he⟩
  rw [first, dif_pos hh]
  obtain ⟨c,hc,hvc,hmin⟩ := hh.choose_spec
  rwa [unique h hb hc hv hvc]

theorem same_first (h : Valid x C) (hb : b ∈ C) (hu : u ∈ b) (hv : v ∈ b) :
    first x C u = first x C v := by
  have ha := first_spec h hb hu
  have hd := first_spec h hb hv
  exact key_inj x (le_antisymm (ha.2 _ hd.1) (hd.2 _ ha.1))

theorem recover (h : Valid x C) (hb : b ∈ C) (hv : v ∈ b)
    (hu : u ∈ pool C) (he : first x C u = first x C v) : u ∈ b := by
  obtain ⟨c,hc,huc⟩ := mem_pool.mp hu
  have hu' := (first_spec h hc huc).1
  rw [he] at hu'
  rwa [unique h hb hc (first_spec h hb hv).1 hu']

theorem first_lt (h : Valid x C) (hb : b ∈ C) (hv : v ∈ b)
    (hne : first x C v ≠ v) : key x (first x C v) < key x v :=
  lt_of_le_of_ne ((first_spec h hb hv).2 _ hv) (fun he => hne (key_inj _ he))

def tag (x : α → Pt) (C : Finset (Finset α)) (v : α) : Fin 3 :=
  if first x C v = v then 0 else if (x (first x C v)).2 ≤ (x v).2 then 1 else 2

/-- Until the first disagreement, the groups have identical prefixes.
If a group in the second partition is still open, so is its counterpart
in the first partition, by equality of their sizes. -/
theorem future (h : Valid x C) (g : Valid x D) (he : pool C = pool D)
    (hbefore : ∀ i ∈ pool C, key x i < key x v → first x C i = first x D i)
    (hb : b ∈ C) (hu : u ∈ b) (hc : c ∈ D) (huc : u ∈ c) (hv : v ∈ c)
    (hlt : key x u < key x v) :
    ∃ w ∈ b, key x v ≤ key x w := by
  by_contra! bad
  have hsub : b ⊆ c := by
    intro i hi
    have hip := mem_pool.mpr ⟨b,hb,hi⟩
    refine recover g hc huc (he ▸ hip) ?_
    rw [← hbefore i hip (bad i hi), ← hbefore u (mem_pool.mpr ⟨b,hb,hu⟩) hlt]
    exact same_first h hb hi hu
  have e : b = c := Finset.eq_of_subset_of_card_le hsub (by rw [h.1 b hb, g.1 c hc])
  exact (lt_irrefl _) (bad v (e.symm ▸ hv))

theorem obstruction (h : Valid x C) (g : Valid x D) (he : pool C = pool D)
    (hbefore : ∀ i ∈ pool C, key x i < key x v → first x C i = first x D i)
    (hb : b ∈ C) (hv : v ∈ b) (hc : c ∈ D) (hvc : v ∈ c)
    (hdiff : first x C v ≠ first x D v) (hn : first x D v ≠ v)
    (hy : ((x (first x C v)).2 ≤ (x (first x D v)).2 ∧ (x (first x D v)).2 ≤ (x v).2)
       ∨ ((x v).2 ≤ (x (first x D v)).2 ∧ (x (first x D v)).2 ≤ (x (first x C v)).2)) :
    False := by
  let u := first x D v
  have hu : u ∈ c := (first_spec g hc hvc).1
  have hp : u ∈ pool C := by rw [he]; exact mem_pool.mpr ⟨c,hc,hu⟩
  obtain ⟨d,hd,hud⟩ := mem_pool.mp hp
  have hlt : key x u < key x v := first_lt g hc hvc hn
  obtain ⟨w,hw,hwv⟩ := future h g he hbefore hd hud hc hu hvc hlt
  have hne : b ≠ d := by
    intro hbd
    exact hdiff ((same_first h hb hv (hbd.symm ▸ hud)).trans
      ((hbefore u hp hlt).trans (same_first g hc hu hvc)))
  let p : Pt := ((x v).1,(x u).2)
  have hp1 : p ∈ Rect x b := by
    refine ⟨⟨v,hv,le_rfl⟩, ⟨v,hv,le_rfl⟩, ?_⟩
    have ha := (first_spec h hb hv).1
    rcases hy with hh | hh
    · exact ⟨⟨_,ha,hh.1⟩,⟨_,hv,hh.2⟩⟩
    · exact ⟨⟨_,hv,hh.1⟩,⟨_,ha,hh.2⟩⟩
  have hp2 : p ∈ Rect x d :=
    ⟨⟨u,hud,x_le hlt.le⟩,⟨w,hw,x_le hwv⟩,⟨u,hud,le_rfl⟩,⟨u,hud,le_rfl⟩⟩
  exact Set.disjoint_left.mp (h.2 hb hd hne) hp1 hp2

theorem tag_zero : tag x C v = 0 ↔ first x C v = v := by
  unfold tag
  split_ifs <;> simp_all

theorem all_first (h : Valid x C) (g : Valid x D) (he : pool C = pool D)
    (ht : ∀ i ∈ pool C, tag x C i = tag x D i) :
    ∀ i ∈ pool C, first x C i = first x D i := by
  by_contra! bad
  let S := (pool C).filter fun i => first x C i ≠ first x D i
  obtain ⟨v,hv,hmin⟩ := S.exists_min_image (key x) (by simpa [S,Finset.Nonempty] using bad)
  obtain ⟨hvp,hne⟩ := Finset.mem_filter.mp hv
  have ha (i) (hi : i ∈ pool C) (hlt : key x i < key x v) :
      first x C i = first x D i := by
    by_contra hf
    exact hlt.not_ge (hmin i (Finset.mem_filter.mpr ⟨hi,hf⟩))
  have ha' (i) (hi : i ∈ pool D) (hlt : key x i < key x v) :
      first x D i = first x C i := (ha i (he.symm ▸ hi) hlt).symm
  obtain ⟨b,hb,hvb⟩ := mem_pool.mp hvp
  obtain ⟨c,hc,hvc⟩ := mem_pool.mp (he ▸ hvp : v ∈ pool D)
  have ht' := ht v hvp
  have hC : first x C v ≠ v := fun eq =>
    hne (eq.trans (tag_zero.mp (ht'.symm.trans (tag_zero.mpr eq))).symm)
  have hD : first x D v ≠ v := fun eq =>
    hne ((tag_zero.mp (ht'.trans (tag_zero.mpr eq))).trans eq.symm)
  have left := obstruction h g he ha hb hvb hc hvc hne hD
  have right := obstruction g h he.symm ha' hc hvc hb hvb hne.symm hC
  rcases le_total (x (first x C v)).2 (x (first x D v)).2 with hle | hle
  · by_cases hu : (x (first x C v)).2 ≤ (x v).2
    · by_cases hw : (x (first x D v)).2 ≤ (x v).2
      · exact left (.inl ⟨hle,hw⟩)
      · simp [tag,hC,hD,hu,hw] at ht'
    · exact right (.inr ⟨le_of_not_ge hu,hle⟩)
  · by_cases hu : (x (first x D v)).2 ≤ (x v).2
    · by_cases hw : (x (first x C v)).2 ≤ (x v).2
      · exact right (.inl ⟨hle,hw⟩)
      · simp [tag,hC,hD,hu,hw] at ht'
    · exact left (.inr ⟨le_of_not_ge hu,hle⟩)

theorem included (h : Valid x C) (g : Valid x D) (he : pool C = pool D)
    (ht : ∀ i ∈ pool C, tag x C i = tag x D i) : C ⊆ D := by
  have ha := all_first h g he ht
  intro b hb
  obtain ⟨v,hv⟩ := Finset.card_pos.mp (by rw [h.1 b hb]; decide)
  have hvp := mem_pool.mpr ⟨b,hb,hv⟩
  obtain ⟨c,hc,hvc⟩ := mem_pool.mp (he ▸ hvp : v ∈ pool D)
  have hsub : b ⊆ c := by
    intro i hi
    have hp := mem_pool.mpr ⟨b,hb,hi⟩
    refine recover g hc hvc (he ▸ hp) ?_
    rw [← ha i hp, ← ha v hvp]
    exact same_first h hb hi hv
  rwa [Finset.eq_of_subset_of_card_le hsub (by rw [h.1 b hb,g.1 c hc])]

theorem fiber (x : α → Pt) (s : ℕ) (S : Finset α) (hS : #S = 4 * s) :
    #{C ∈ Bundles x s | pool C = S} ≤ 3 ^ (4 * s) := by
  let f (C : Finset (Finset α)) (i : S) := tag x C i.val
  have hi : #{C ∈ Bundles x s | pool C = S} ≤
      #(Finset.univ : Finset (S → Fin 3)) := by
    apply Finset.card_le_card_of_injOn f (fun _ _ => Finset.mem_univ _)
    intro C hc D hd hcd
    obtain ⟨hbc,ec⟩ := Finset.mem_filter.mp hc
    obtain ⟨hbd,ed⟩ := Finset.mem_filter.mp hd
    have h : Valid x C := (Finset.mem_filter.mp hbc).2
    have g : Valid x D := (Finset.mem_filter.mp hbd).2
    have ht (u) (hu : u ∈ S) : tag x C u = tag x D u :=
      congrFun hcd ⟨u,hu⟩
    exact Finset.Subset.antisymm
      (included h g (ec.trans ed.symm) (fun u hu => ht u (ec ▸ hu)))
      (included g h (ed.trans ec.symm) (fun u hu => (ht u (ed ▸ hu)).symm))
  simpa [Fintype.card_fun,hS] using hi

end BundleCode

open BundleCode in
/-- Sweep the labels in order of the first coordinate. Three symbols per
label record a start or the vertical direction in which the start
lies from the current label. The disjoint boxes force unique decoding. -/
theorem encodeBundles : BundleBound := by
  intro α _ x s
  let T := (Finset.univ : Finset α).powersetCard (4 * s)
  have hm (C) (hC : C ∈ Bundles x s) : pool C ∈ T := by
    obtain ⟨hc,h⟩ := Finset.mem_filter.mp hC
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
      (count_pool (x := x) h).trans (congrArg (4 * ·) (Finset.mem_powersetCard.mp hc).2)⟩
  have hu := Finset.card_le_mul_card_image_of_maps_to hm (3 ^ (4 * s))
    (fun S hS => fiber x s S (Finset.mem_powersetCard.mp hS).2)
  simpa [T,Finset.card_powersetCard,mul_comm] using hu

end

section

namespace FourSamples

open Finset

/-- A lower segment containing exactly k indices, with ties broken arbitrarily. -/
theorem lower_segment {α : Type} (z : α → ℝ) (k : ℕ) (A : Finset α) (hk : k ≤ #A) :
    ∃ T ⊆ A, #T = k ∧ ∀ i ∈ T, ∀ j ∈ A, z j < z i → j ∈ T := by
  induction k generalizing A with
  | zero => exact ⟨∅, empty_subset _, rfl, by simp⟩
  | succ k ih =>
    obtain ⟨a,ha,hmin⟩ := A.exists_min_image z (card_pos.mp (by omega))
    obtain ⟨T,hT,hcard,hseg⟩ := ih (A.erase a) (by rw [card_erase_of_mem ha]; omega)
    have haT : a ∉ T := fun h => notMem_erase _ _ (hT h)
    refine ⟨insert a T, insert_subset ha (hT.trans (erase_subset _ _)),
      by rw [card_insert_of_notMem haT, hcard], ?_⟩
    intro i hi j hj hji
    rcases mem_insert.mp hi with h | h
    · exact False.elim ((hmin j hj).not_gt (h ▸ hji))
    by_cases he : j = a
    · exact mem_insert.mpr (.inl he)
    · exact mem_insert.mpr (.inr (hseg i h j (mem_erase.mpr ⟨he,hj⟩) hji))

variable {n k s m : ℕ}

def side (d : Fin 4) (p : Pt) : ℝ :=
  ![p.1,-p.1,p.2,-p.2] d

abbrev Quad (n : ℕ) := Finset (Fin 4 × Fin n)

def copy (x : Fin n → Pt) (i : Fin 4 × Fin n) : Pt := x i.2

def labelled (u : Fin 4 → Fin n) : Quad n := univ.image fun d => (d,u d)

theorem labelled_mem (u : Fin 4 → Fin n) (d : Fin 4) : (d,u d) ∈ labelled u :=
  mem_image.mpr ⟨d,mem_univ _,rfl⟩

theorem labelled_inj : Function.Injective (labelled (n:=n)) := by
  intro u v he
  funext d
  have ht := labelled_mem u d
  rw [he] at ht
  obtain ⟨i, -, hi⟩ := mem_image.mp ht
  obtain ⟨rfl,hi'⟩ := Prod.mk.inj hi
  exact hi'.symm

theorem labelled_card (u : Fin 4 → Fin n) : #(labelled u) = 4 := by
  rw [labelled, card_image_of_injective _ (by exact fun _ _ h => (Prod.mk.inj h).1)]
  simp

theorem box_subset {x : Fin n → Pt} {u : Fin 4 → Fin n} {R : Box}
    (hu : ∀ d, x (u d) ∈ R.region) : Rect (copy x) (labelled u) ⊆ R.region := by
  have inside (p : Fin 4 × Fin n) (hp : p ∈ labelled u) : copy x p ∈ R.region := by
    obtain ⟨d,-,rfl⟩ := mem_image.mp hp
    exact hu d
  rintro p ⟨⟨a,ha,h₁⟩,⟨b,hb,h₂⟩,⟨c,hc,h₃⟩,⟨d,hd,h₄⟩⟩
  exact ⟨⟨(inside a ha).1.1.trans h₁,(inside c hc).1.2.trans h₃⟩,
    h₂.trans (inside b hb).2.1, h₄.trans (inside d hd).2.2⟩

theorem box_contains {x : Fin n → Pt} {p : Pt} {u : Fin 4 → Fin n}
    (h : ∀ d, side d (x (u d)) ≤ side d p) : p ∈ Rect (copy x) (labelled u) := by
  refine ⟨⟨_,labelled_mem u 0,h 0⟩,⟨_,labelled_mem u 1,?_⟩,
    ⟨_,labelled_mem u 2,h 2⟩,⟨_,labelled_mem u 3,?_⟩⟩
  · exact neg_le_neg_iff.mp (show -(x (u 1)).1 ≤ -p.1 from h 1)
  · exact neg_le_neg_iff.mp (show -(x (u 3)).2 ≤ -p.2 from h 3)


abbrev Choice (k : ℕ) := Fin 4 → Fin k

/-- Four roles make the certificate have four labels even when some
of their geometric locations coincide. Each role discards at most k
of the original indices in the box. -/
theorem certificates (x : Fin n → Pt) (R : Box) (h : 8*k ≤ Mass x R.region) :
    ∃ g : Choice k → Quad n, Function.Injective g ∧
      ∀ a, #(g a) = 4 ∧ Rect (copy x) (g a) ⊆ R.region ∧
        4*k ≤ Mass x (Rect (copy x) (g a)) := by
  let A : Finset (Fin n) := {i | x i ∈ R.region}
  change 8*k ≤ #A at h
  have H (d : Fin 4) := lower_segment (fun i => side d (x i)) k A (by omega)
  choose T hT hcard hseg using H
  let e (d : Fin 4) : Fin k ≃ ↥(T d) := (equivFinOfCardEq (hcard d)).symm
  let u (a : Choice k) (d : Fin 4) : Fin n := (e d (a d)).val
  have hu (a : Choice k) (d) : u a d ∈ T d := (e d (a d)).property
  refine ⟨fun a => labelled (u a), ?_, ?_⟩
  · intro a b hab
    have he : u a = u b := labelled_inj hab
    exact funext fun d => (e d).injective (Subtype.ext (congrFun he d))
  intro a
  refine ⟨labelled_card _, box_subset fun d => (mem_filter.mp (hT d (hu a d))).2, ?_⟩
  have hsmall : #(univ.biUnion T) ≤ 4*k := by
    refine card_biUnion_le.trans ?_
    simp [hcard]
  have hbig : 4*k ≤ #(A \ univ.biUnion T) := by
    have hh : #A ≤ #(A \ univ.biUnion T) + #(univ.biUnion T) :=
      card_le_card_sdiff_add_card
    omega
  refine hbig.trans (card_le_card ?_)
  intro i hi
  obtain ⟨hi,he⟩ := mem_sdiff.mp hi
  refine mem_filter.mpr ⟨mem_univ _, box_contains fun d => le_of_not_gt ?_⟩
  intro hbad
  exact he (mem_biUnion.mpr ⟨d,mem_univ _,hseg d _ (hu a d) i hi hbad⟩)

/-- Only bundles in which every group captures at least 4k indices
can be used to witness a missed matching. -/
def rich (x : Fin n → Pt) (s k : ℕ) : Finset (Finset (Quad n)) :=
  (Bundles (copy x) s).filter fun D => ∀ b ∈ D, 4*k ≤ Mass x (Rect (copy x) b)

def occupied (x : Fin n → Pt) (D : Finset (Quad n)) : Finset (Fin n) :=
  D.biUnion fun b => {i | x i ∈ Rect (copy x) b}

def avoids (x : Fin n → Pt) (y : Fin m → Fin n) (D : Finset (Quad n)) : Prop :=
  ∀ j, y j ∉ occupied x D

theorem mem_bundles_iff {α : Type} [Fintype α] {x : α → Pt} {D : Finset (Finset α)} :
    D ∈ Bundles x s ↔ #D = s ∧ (∀ b ∈ D, #b = 4) ∧
      (D : Set (Finset α)).PairwiseDisjoint (Rect x) := by
  simp only [Bundles, mem_filter, mem_powersetCard, subset_univ, true_and]

theorem mem_rich_iff {x : Fin n → Pt} {D : Finset (Quad n)} :
    D ∈ rich x s k ↔ #D = s ∧ (∀ b ∈ D, #b = 4) ∧
      (D : Set (Quad n)).PairwiseDisjoint (Rect (copy x)) ∧
      ∀ b ∈ D, 4*k ≤ Mass x (Rect (copy x) b) := by
  simp only [rich, mem_filter, mem_bundles_iff, and_assoc]

theorem large_union {x : Fin n → Pt} {D : Finset (Quad n)} (hr : D ∈ rich x s k) :
    4*k*s ≤ #(occupied x D) := by
  obtain ⟨hcard,-,hpair,hfull⟩ := mem_rich_iff.mp hr
  unfold occupied
  rw [card_biUnion]
  · calc
      _ = ∑ _b ∈ D, 4*k := by simp [hcard,mul_comm]
      _ ≤ _ := sum_le_sum hfull
  · intro a ha b hb hab
    exact disjoint_left.mpr fun _ hi hj =>
      Set.disjoint_left.mp (hpair ha hb hab) (mem_filter.mp hi).2 (mem_filter.mp hj).2

theorem below {x : Fin n → Pt} {D : Finset (Quad n)} (hr : D ∈ rich x s k) :
    #(univ.bipartiteBelow (avoids (m:=m) x) D) ≤ (n - 4*k*s)^m := by
  let A := univ.bipartiteBelow (avoids (m:=m) x) D
  let U := (occupied x D)ᶜ
  let f : ↥A → Fin m → ↥U :=
    fun y j => ⟨y.val j,mem_compl.mpr ((mem_filter.mp y.property).2 j)⟩
  have hinj : Function.Injective f := fun _ _ he =>
    Subtype.ext (funext fun j => congrArg Subtype.val (congrFun he j))
  have h := Fintype.card_le_of_injective f hinj
  rw [Fintype.card_coe,Fintype.card_fun,Fintype.card_coe,Fintype.card_fin] at h
  have hu : #U ≤ n - 4*k*s := by
    rw [show U = (occupied x D)ᶜ from rfl, card_compl, Fintype.card_fin]
    exact Nat.sub_le_sub_left (large_union hr) _
  exact h.trans (Nat.pow_le_pow_left hu _)

/-- Each missed matching gives k^(4s) distinct incident bundles. Distinct
rectangles can be distinguished by any point of their respective groups. -/
theorem above {x : Fin n → Pt} {F : Finset Box} {y : Fin m → Fin n} (hs : 0 < s)
    (h : Heavy F x (8*k)) (missed : ¬ Pack (Miss F (univ.image (x ∘ y))) (s-1)) :
    k^(4*s) ≤ #((rich x s k).bipartiteAbove (avoids x) y) := by
  unfold Pack at missed
  push Not at missed
  obtain ⟨W,hW,hd,hn⟩ := missed
  obtain ⟨S,hS,hsc⟩ := exists_subset_card_eq (show s ≤ #W by omega)
  have inMiss (R : ↥S) := mem_filter.mp (hW (hS R.property))
  have choices (R : ↥S) := certificates x R.val (h _ (inMiss R).1)
  choose g hg hbox using choices
  have sep {R T : ↥S} (hr : R ≠ T) (a b : Choice k) :
      Disjoint (Rect (copy x) (g R a)) (Rect (copy x) (g T b)) :=
    Disjoint.mono (hbox R a).2.1 (hbox T b).2.1
      (hd (hS R.property) (hS T.property) (fun he => hr (Subtype.ext he)))
  have uniq {R T : ↥S} {a b : Choice k} (he : g R a = g T b) : R = T := by
    by_contra hr
    obtain ⟨i,hi⟩ := card_pos.mp (show 0 < #(g R a) by rw [(hbox R a).1]; decide)
    have hj : i ∈ g T b := he ▸ hi
    exact Set.disjoint_left.mp (sep hr a b) (mem_Rect hi) (mem_Rect hj)
  let build (a : ↥S → Choice k) : Finset (Quad n) := univ.image fun R => g R (a R)
  have hinj : Function.Injective build := by
    intro a b hab
    funext R
    have hm : g R (a R) ∈ build b := hab ▸ mem_image.mpr ⟨R,mem_univ _,rfl⟩
    obtain ⟨T,-,he⟩ := mem_image.mp hm
    obtain rfl := uniq he
    exact hg _ he.symm
  have hbuild (a : ↥S → Choice k) : build a ∈ (rich x s k).bipartiteAbove (avoids x) y := by
    have hb : #(build a) = s := by
      unfold build
      rw [card_image_of_injective _ (fun _ _ he => uniq he),card_univ,Fintype.card_coe,hsc]
    rw [mem_bipartiteAbove, mem_rich_iff]
    refine ⟨⟨hb,?_,?_,?_⟩,?_⟩
    · intro b hb
      obtain ⟨R,-,rfl⟩ := mem_image.mp hb
      exact (hbox R _).1
    · intro b hb c hc hne
      obtain ⟨R,-,rfl⟩ := mem_image.mp hb
      obtain ⟨T,-,rfl⟩ := mem_image.mp hc
      exact sep (R:=R) (T:=T) (fun hrt => hne (by rw [hrt])) _ _
    · intro b hb
      obtain ⟨R,-,rfl⟩ := mem_image.mp hb
      exact (hbox R _).2.2
    · intro j hj
      obtain ⟨b,hb,hi⟩ := mem_biUnion.mp hj
      obtain ⟨R,-,rfl⟩ := mem_image.mp hb
      exact (inMiss R).2 _ (mem_image.mpr ⟨j,mem_univ _,rfl⟩)
        ((hbox R _).2.1 (mem_filter.mp hi).2)
  have hc : #(univ : Finset (↥S → Choice k)) = k^(4*s) := by
    simp [Choice,hsc,pow_mul]
  rw [← hc]
  exact card_le_card_of_injOn build (fun a _ => hbuild a) hinj.injOn

end FourSamples

open FourSamples in
theorem countSamples (hb : BundleBound) : Counting := by
  intro n k s m x F _ hs h hmiss
  have hc : #(Finset.univ : Finset (Fin m → Fin n)) * k^(4*s) ≤
      #(rich x s k) * (n - 4*k*s)^m := by
    exact Finset.card_mul_le_card_mul (avoids x)
      (fun y _ => above hs h (hmiss y)) (fun _ hD => below hD)
  have hu : #(rich x s k) ≤ (4*n).choose (4*s) * 3^(4*s) := by
    unfold rich
    refine (Finset.card_filter_le _ _).trans ?_
    simpa using hb (copy x) s
  rw [Finset.card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin] at hc
  exact hc.trans (Nat.mul_le_mul_right _ hu)


end

section

namespace WeakNetDual

/-- Keep one representative of every incidence pattern. -/
theorem representatives (F : Finset Box) :
    ∃ U : Finset Pt, ∀ p : Pt, ∃ q ∈ U, ∀ R ∈ F, p ∈ R.region → q ∈ R.region := by
  let g (S : Finset Box) := if h : S.Nonempty then S.sup' h Box.lo else (0 : Pt)
  refine ⟨F.powerset.image g,fun p => ?_⟩
  let S := F.filter fun R => p ∈ R.region
  have hs : S ∈ F.powerset := Finset.mem_powerset.mpr (Finset.filter_subset _ _)
  refine ⟨g S, Finset.mem_image_of_mem _ hs, fun R hr h => ?_⟩
  have hr' : R ∈ S := Finset.mem_filter.mpr ⟨hr,h⟩
  have hn : S.Nonempty := ⟨R,hr'⟩
  have le : S.sup' hn Box.lo ≤ p := Finset.sup'_le hn _ (fun T ht => (Finset.mem_filter.mp ht).2.1)
  unfold g
  rw [dif_pos hn]
  exact ⟨Finset.le_sup' _ hr', le.trans h.2⟩

def Cover (F : Finset Box) (c : ℕ) : Prop :=
  ∃ (n k : ℕ) (x : Fin n → Pt), 0 < k ∧ Heavy F x k ∧ n ≤ c * k

variable {ι : Type} [Fintype ι]

def load (x : ι → Pt) (w : ι → ℕ) (R : Box) : ℕ :=
  ∑ i, if x i ∈ R.region then w i else 0

/-- Realize arbitrary integer multiplicities by indexing the repeated points. -/
theorem expand (x : ι → Pt) (w : ι → ℕ) :
    ∃ y : Fin (∑ i, w i) → Pt, ∀ R : Box, Mass y R.region = load x w R := by
  let e : Fin (∑ i, w i) ≃ (Σ i : ι, Fin (w i)) :=
    (Fintype.equivFinOfCardEq (by simp [Fintype.card_sigma])).symm
  refine ⟨fun a => x (e a).1,fun R => ?_⟩
  let f (a : Σ i : ι, Fin (w i)) : ℕ := if x a.1 ∈ R.region then 1 else 0
  rw [Mass, Finset.card_filter]
  change (∑ a, f (e a)) = _
  rw [Equiv.sum_comp, Fintype.sum_sigma]
  unfold load
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : x i ∈ R.region <;> simp [f,h]

theorem light_box {F : Finset Box} {c : ℕ} (hF : F.Nonempty) (hn : ¬ Cover F c)
    (x : ι → Pt) (w : ι → ℕ) (hw : 0 < ∑ i, w i) :
    ∃ R ∈ F, c * load x w R < ∑ i, w i := by
  by_contra! h
  obtain ⟨R,hR,hmin⟩ := Finset.exists_min_image F (load x w) hF
  have hk : 0 < load x w R := by
    by_contra! hk
    have := h R hR
    rw [Nat.eq_zero_of_le_zero hk,mul_zero] at this
    exact hw.not_ge this
  obtain ⟨y,hy⟩ := expand x w
  exact hn ⟨_,_,y,hk,fun T hT => (hmin T hT).trans_eq (hy T).symm,h R hR⟩

def depth {t : ℕ} (B : Fin t → Box) (p : Pt) := #{i | p ∈ (B i).region}

def weight {t : ℕ} (x : ι → Pt) (B : Fin t → Box) (u : ι) : ℕ := 2 ^ depth B (x u)

theorem step {t : ℕ} (x : ι → Pt) (B : Fin t → Box) (R : Box) :
    (∑ u, weight x (Fin.cons R B : Fin (t+1) → Box) u) =
      (∑ u, weight x B u) + load x (weight x B) R := by
  unfold load
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro u _
  unfold weight depth
  rw [Finset.card_filter, Fin.sum_univ_succ, Finset.card_filter]
  by_cases h : x u ∈ R.region
  · simp [h,pow_add,two_mul]
  · simp [h]

/-- Double point weights in an underweight box at each step. -/
theorem growth [Nonempty ι] {F : Finset Box} {c : ℕ}
    (hF : F.Nonempty) (hc : 0 < c) (hn : ¬ Cover F c) (x : ι → Pt) (t : ℕ) :
    ∃ B : Fin t → Box, (∀ i, B i ∈ F) ∧
      (↑(∑ u, weight x B u) : ℝ) ≤ (Fintype.card ι : ℝ) * Real.exp ((t : ℝ) / c) := by
  induction t with
  | zero =>
    refine ⟨Fin.elim0,fun i => Fin.elim0 i, ?_⟩
    simp [weight,depth]
  | succ t ih =>
    obtain ⟨B,hB,hcost⟩ := ih
    have hw : 0 < ∑ u, weight x B u :=
      Finset.sum_pos (fun i _ => by unfold weight; positivity) Finset.univ_nonempty
    obtain ⟨R,hR,hl⟩ := light_box hF hn x (weight x B) hw
    refine ⟨Fin.cons R B, ?_, ?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => simpa
      | succ i => simpa using hB i
    have hc' : (0 : ℝ) < c := by positivity
    have l : (↑(load x (weight x B) R) : ℝ) ≤ ↑(∑ u, weight x B u) / (c : ℝ) := by
      rw [le_div_iff₀ hc',mul_comm]
      exact_mod_cast hl.le
    rw [step,Nat.cast_add]
    calc
      _ ≤ (↑(∑ u, weight x B u) : ℝ) * (1 / (c : ℝ) + 1) := by
        rw [mul_add,mul_one,mul_one_div,add_comm]
        exact add_le_add_left l _
      _ ≤ ((Fintype.card ι : ℝ) * Real.exp ((t : ℝ) / c)) * Real.exp (1 / (c : ℝ)) :=
        mul_le_mul hcost (Real.add_one_le_exp _) (by positivity) (by positivity)
      _ = _ := by rw [mul_assoc,← Real.exp_add,Nat.cast_succ,add_div]

theorem packing_image {F : Finset Box} {v t : ℕ} (hv : Pack F v)
    {B : Fin t → Box} (hB : ∀ i, B i ∈ F) (S : Finset (Fin t))
    (hd : (S : Set (Fin t)).PairwiseDisjoint fun i => (B i).region) : #S ≤ v := by
  have inj : Set.InjOn B (S : Set (Fin t)) := by
    intro i hi j hj eq
    exact Set.pairwiseDisjoint_iff.mp hd hi hj
      ⟨(B i).lo,(B i).low,by rw [← eq]; exact (B i).low⟩
  rw [← Finset.card_image_of_injOn inj]
  apply hv
  · exact Finset.image_subset_iff.mpr fun i _ => hB i
  refine Set.pairwiseDisjoint_iff.mpr ?_
  intro R hR T hT h
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hR
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hT
  exact congrArg B (Set.pairwiseDisjoint_iff.mp hd hi hj h)

end WeakNetDual

open WeakNetDual in
theorem economize (hp : PackingBound) : Economy := by
  intro F v hF ha hv
  have hv' : 0 < v := by
    obtain ⟨R, hR⟩ := hF
    rw [← Nat.succ_le_iff]
    simpa using hv {R} (Finset.singleton_subset_iff.mpr hR) (by simp)
  let c : ℕ := 2^27 * v
  have hc : 0 < c := by unfold c; positivity
  change Cover F c
  by_contra h
  obtain ⟨U,hU⟩ := representatives F
  let x : U → Pt := fun u => u.1
  have : Nonempty U := by
    obtain ⟨q,hq,_⟩ := hU 0
    exact ⟨⟨q,hq⟩⟩
  have gt : (1:ℝ) < 4 / Real.exp 1 := by
    rw [lt_div_iff₀ (by positivity),one_mul]
    linarith [Real.exp_one_lt_d9]
  obtain ⟨r,hr⟩ := pow_unbounded_of_one_lt (Fintype.card U : ℝ) gt
  rw [div_pow,lt_div_iff₀ (by positivity)] at hr
  obtain ⟨B,hB,ht⟩ := growth hF hc h x (c*r)
  have ht' : (↑(∑ u, weight x B u) : ℝ) < 2^(2*r) := by
    refine ht.trans_lt ?_
    have e : ((↑(c*r) : ℝ) / (c : ℝ)) = (r:ℝ)*1 := by
      rw [Nat.cast_mul,mul_one]
      field_simp
    rw [e,Real.exp_nat_mul,pow_mul,show (2:ℝ)^2 = 4 by norm_num]
    exact hr
  obtain ⟨u,_,hum⟩ := Finset.exists_max_image Finset.univ (fun i : U => depth B (x i))
    Finset.univ_nonempty
  have dep (p : Pt) : depth B p ≤ depth B (x u) := by
    obtain ⟨q,hq,h⟩ := hU p
    refine le_trans ?_ (hum ⟨q,hq⟩ (Finset.mem_univ _))
    apply Finset.card_le_card
    intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h _ (hB i) (Finset.mem_filter.mp hi).2⟩
  have size := hp B (depth B (x u)) v (fun i j => ha _ (hB i) _ (hB j))
    dep (packing_image hv hB)
  rw [Fintype.card_fin] at size
  have hd : 2*r ≤ depth B (x u) := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 2^26 * v by positivity)
    calc
      _ = c*r := by unfold c; ring
      _ ≤ _ := size.trans_eq (by ring)
  have hlow : 2^(2*r) ≤ ∑ i, weight x B i := by
    refine le_trans (show 2^(2*r) ≤ weight x B u from
      Nat.pow_le_pow_right (by decide) hd) ?_
    exact Finset.single_le_sum (fun i _ => Nat.zero_le _) (Finset.mem_univ _)
  exact (lt_irrefl _) (ht'.trans_le (by exact_mod_cast hlow))


namespace WeakNetBridge

/-- Bounding boxes of the nonempty point samples are enough to test the net. -/
def bbox (S : Finset Pt) : Box :=
  if h : S.Nonempty then
    ⟨S.inf' h id, S.sup' h id, by
      obtain ⟨p,hp⟩ := h
      exact (Finset.inf'_le id hp).trans (Finset.le_sup' id hp)⟩
  else
    ⟨0, 0, le_rfl⟩

theorem bbox_contains {S : Finset Pt} {p : Pt} (h : p ∈ S) :
    p ∈ (bbox S).region := by
  unfold bbox
  rw [dif_pos (show S.Nonempty from ⟨p,h⟩)]
  exact ⟨Finset.inf'_le id h, Finset.le_sup' id h⟩

theorem bbox_le {S : Finset Pt} {a b : Pt} (hs : S.Nonempty)
    (ht : ∀ p ∈ S, p ∈ Set.Icc a b) : (bbox S).region ⊆ Set.Icc a b := by
  unfold bbox
  rw [dif_pos hs]
  intro p hp
  exact ⟨(Finset.le_inf' hs id (fun x hx => (ht x hx).1)).trans hp.1,
    hp.2.trans (Finset.sup'_le hs id (fun x hx => (ht x hx).2))⟩

/-- Retain just the inclusion-minimal members of a finite family. -/
theorem thin_refinement (G : Finset Box) :
    ∃ F ⊆ G, Thin F ∧ ∀ R ∈ G, ∃ S ∈ F, S.region ⊆ R.region := by
  let small (R : Box) := G.filter fun T => T.region ⊆ R.region
  let F := G.filter fun R => ∀ T ∈ small R, R.region ⊆ T.region
  refine ⟨F, Finset.filter_subset _ _, ?_, ?_⟩
  · intro R hR T hT hRT
    exact (Finset.mem_filter.mp hT).2 R (Finset.mem_filter.mpr
      ⟨(Finset.mem_filter.mp hR).1,hRT⟩)
  intro R hR
  have self : R ∈ small R := Finset.mem_filter.mpr ⟨hR,Set.Subset.rfl⟩
  obtain ⟨S, hS, hm⟩ := Finset.exists_min_image (small R) (fun T => #(small T)) ⟨R,self⟩
  obtain ⟨hs,hsr⟩ := Finset.mem_filter.mp hS
  refine ⟨S,Finset.mem_filter.mpr ⟨hs, ?_⟩, hsr⟩
  intro T hT
  obtain ⟨ht,hts⟩ := Finset.mem_filter.mp hT
  have htr : T ∈ small R := Finset.mem_filter.mpr ⟨ht,hts.trans hsr⟩
  have sub : small T ⊆ small S := by
    intro U hU
    exact Finset.mem_filter.mpr
      ⟨(Finset.mem_filter.mp hU).1, (Finset.mem_filter.mp hU).2.trans hts⟩
  have eq := Finset.eq_of_subset_of_card_le sub (hm T htr)
  have ss : S ∈ small T := eq.symm ▸ (Finset.mem_filter.mpr ⟨hs,Set.Subset.rfl⟩ : S ∈ small S)
  exact (Finset.mem_filter.mp ss).2

end WeakNetBridge

open WeakNetBridge in
theorem netOfRounding (hr : Rounding) : Nets := by
  intro A k hk
  let G := (A.powersetCard k).image bbox
  obtain ⟨F,hFG,thin,refine'⟩ := thin_refinement G
  let e : A ≃ Fin #A := Fintype.equivFinOfCardEq (Fintype.card_coe A)
  let x : Fin #A → Pt := fun i => (e.symm i).1
  have heavy : Heavy F x k := by
    intro R hR
    obtain ⟨S,hS,rfl⟩ := Finset.mem_image.mp (hFG hR)
    obtain ⟨hs,hcard⟩ := Finset.mem_powersetCard.mp hS
    let i (p : S) : Fin #A := e ⟨p.1, hs p.2⟩
    have hi : Function.Injective i := by
      intro p q hpq
      exact Subtype.ext (congrArg (fun a : A => a.1) (e.injective hpq))
    rw [← hcard, ← Fintype.card_coe S, ← Finset.card_univ, ← Finset.card_image_of_injective _ hi]
    apply Finset.card_le_card
    intro j hj
    obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by
      simpa [x,i] using (bbox_contains p.2)⟩
  obtain ⟨P,hP,hit⟩ := hr F _ _ x hk thin heavy
  refine ⟨P,hP,?_⟩
  intro a b h
  obtain ⟨S,hs,he⟩ := Finset.exists_subset_card_eq h
  have sub : S ⊆ A := hs.trans (Finset.filter_subset _ _)
  have member : bbox S ∈ G := Finset.mem_image.mpr
    ⟨S, Finset.mem_powersetCard.mpr ⟨sub,he⟩, rfl⟩
  obtain ⟨T,hT,ht⟩ := refine' _ member
  obtain ⟨p,hp,hpt⟩ := hit T hT
  exact ⟨p,hp,bbox_le (Finset.card_pos.mp (he.symm ▸ hk))
    (fun q hq => (Finset.mem_filter.mp (hs hq)).2) (ht hpt)⟩

end

section

namespace NetBuckets

/-- Assign one slot per offset. The second coordinate is shifted by 5 D to stay nonnegative. -/
def slot {D l w : ℕ} (e : Bool) (hl : l ≤ D) (hw : w ≤ D) (a : Fin w) :
    Bool × Fin (26 * D) :=
  (e, ⟨if e then 5*D + 16*l + (4*w + a.val) else 5*D + 16*l - (4*w + a.val),
    by split <;> omega⟩)

theorem injective {D l w : ℕ} (e : Bool) (hl : l ≤ D) (hw : w ≤ D) :
    Function.Injective (slot e hl hw) := by
  intro a b h
  have h' := congrArg (fun r => r.2.val) h
  cases e <;> simp [slot] at h' <;> exact Fin.ext (by omega)

theorem gap {D l w k v : ℕ} {e f : Bool}
    {hl : l ≤ D} {hw : w ≤ D} {hk : k ≤ D} {hv : v ≤ D}
    {a : Fin w} {b : Fin v} (h : slot e hl hw a = slot f hk hv b) :
    e = f ∧ drift e l k = ((4*w + a.val : ℕ) : ℤ) - ((4*v + b.val : ℕ) : ℤ) := by
  have eq : e = f := congrArg Prod.fst h
  subst f
  have h' := congrArg (fun r => r.2.val) h
  refine ⟨rfl, ?_⟩
  cases e <;> simp [slot] at h' <;> simp [drift] <;> omega

theorem ordered {D l w k v : ℕ} {e f : Bool}
    {hl : l ≤ D} {hw : w ≤ D} {hk : k ≤ D} {hv : v ≤ D}
    {a : Fin w} {b : Fin v} (h : slot e hl hw a = slot f hk hv b)
    (sep₁ : w < v → 16*w ≤ v) (sep₂ : v < w → 16*v ≤ w)
    (dom : 4*v + b.val ≤ 4*w + a.val) :
    e = f ∧ Oriented e l k w v := by
  obtain ⟨he,hd⟩ := gap h
  refine ⟨he, ?_, ?_, ?_, ?_⟩
  · by_contra! hn
    have := sep₁ hn
    omega
  · omega
  · omega
  · intro hn
    have := sep₂ hn
    omega

def batch {D l w : ℕ} (e : Bool) (hl : l ≤ D) (hw : w ≤ D) : Finset (Bool × Fin (26*D)) :=
  Finset.univ.image (slot e hl hw)

theorem direction {D l w k v : ℕ} {e f : Bool}
    {hl : l ≤ D} {hw : w ≤ D} {hk : k ≤ D} {hv : v ≤ D}
    {r : Bool × Fin (26*D)} (h : r ∈ batch e hl hw) (h' : r ∈ batch f hk hv)
    (sep₁ : w < v → 16*w ≤ v) (sep₂ : v < w → 16*v ≤ w) :
    (e = f ∧ Oriented e l k w v) ∨ (f = e ∧ Oriented f k l v w) := by
  obtain ⟨a,_,ha⟩ := Finset.mem_image.mp h
  obtain ⟨b,_,hb⟩ := Finset.mem_image.mp h'
  rcases le_total (4*v+b.val) (4*w+a.val) with hle|hle
  · exact Or.inl (ordered (ha.trans hb.symm) sep₁ sep₂ hle)
  · exact Or.inr (ordered (hb.trans ha.symm) sep₂ sep₁ hle)

def share {D l w : ℕ} (e : Bool) (hl : l ≤ D) (hw : w ≤ D)
    (r : Bool × Fin (26*D)) : ℝ :=
  if r ∈ batch e hl hw then 1 / (w : ℝ) else 0

theorem share_nn {D l w : ℕ} (e : Bool) (hl : l ≤ D) (hw : w ≤ D)
    (r : Bool × Fin (26*D)) : 0 ≤ share e hl hw r := by
  unfold share
  split <;> positivity

theorem share_sum {D l w : ℕ} (e : Bool) (hl : l ≤ D) (hw : w ≤ D) (hp : 0 < w) :
    ∑ r, share e hl hw r = 1 := by
  have card : #(batch e hl hw) = w := by
    rw [batch,Finset.card_image_of_injective _ (injective e hl hw),Finset.card_univ,Fintype.card_fin]
  unfold share
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
    Finset.sum_const, card, nsmul_eq_mul]
  field_simp


theorem cost_nn {ι : Type} (B : ι → Box) (l W : ι → ℕ) (e : ι → Bool) (i j : ι) :
    0 ≤ PairCost B l W e i j := by
  unfold PairCost
  split <;> positivity

theorem product_bound {ι : Type} (B : ι → Box) {l W : ι → ℕ} (e : ι → Bool)
    {D : ℕ} (hl : ∀ i, l i ≤ D) (hw : ∀ i, W i ≤ D)
    (hs : ∀ i j, W i < W j → 16 * W i ≤ W j)
    (i j : ι) (r : Bool × Fin (26*D)) :
    (if Touch (B i) (B j) then share (e i) (hl i) (hw i) r * share (e j) (hl j) (hw j) r else 0) ≤
      PairCost B l W e i j * share (e j) (hl j) (hw j) r +
      PairCost B l W e j i * share (e i) (hl i) (hw i) r := by
  have a := mul_nonneg (cost_nn B l W e i j) (share_nn (e j) (hl j) (hw j) r)
  have b := mul_nonneg (cost_nn B l W e j i) (share_nn (e i) (hl i) (hw i) r)
  by_cases ht : Touch (B i) (B j)
  · rw [if_pos ht]
    by_cases hi : r ∈ batch (e i) (hl i) (hw i)
    · by_cases hj : r ∈ batch (e j) (hl j) (hw j)
      · rcases direction hi hj (hs i j) (hs j i) with hf|hb
        · apply le_add_of_le_of_nonneg _ b
          have value : share (e i) (hl i) (hw i) r = 1 / (W i : ℝ) := if_pos hi
          exact le_of_eq (by rw [value,PairCost,if_pos ⟨ht,hf⟩])
        · have tr : Touch (B j) (B i) := by
            obtain ⟨p,u,v⟩ := ht
            exact ⟨p,v,u⟩
          apply le_add_of_nonneg_of_le a
          have value : share (e j) (hl j) (hw j) r = 1 / (W j : ℝ) := if_pos hj
          exact le_of_eq (by rw [value,PairCost,if_pos ⟨tr,hb⟩,mul_comm])
      · have value : share (e j) (hl j) (hw j) r = 0 := if_neg hj
        refine le_trans ?_ (add_nonneg a b)
        rw [value,mul_zero]
    · have value : share (e i) (hl i) (hw i) r = 0 := if_neg hi
      refine le_trans ?_ (add_nonneg a b)
      rw [value,zero_mul]
  · rw [if_neg ht]
    exact add_nonneg a b

end NetBuckets

open NetBuckets in
theorem profileBound : ProfileBound := by
  intro ι _ B l W e D _ hl hp hw hs hcost
  let ρ := Bool × Fin (26*D)
  let w : ρ → ι → ℝ := fun r i => share (e i) (hl i) (hw i) r
  have hsum (i : ι) : ∑ r, w r i = 1 := share_sum (e i) (hl i) (hw i) (hp i)
  refine ⟨ρ, inferInstance,w, ?_, fun r i => share_nn (e i) (hl i) (hw i) r, ?_, ?_⟩
  · simp [ρ,Fintype.card_prod]
    omega
  · rw [Finset.sum_comm]
    simp [hsum]
  have one (i j : ι) :
      (∑ r, if Touch (B i) (B j) then w r i * w r j else 0) ≤
        PairCost B l W e i j + PairCost B l W e j i := by
    calc
      _ ≤ ∑ r, (PairCost B l W e i j * w r j + PairCost B l W e j i * w r i) :=
        Finset.sum_le_sum fun r _ => product_bound B e hl hw hs i j r
      _ = _ := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hsum, hsum, mul_one, mul_one]
  calc
    (∑ r, PairEnergy B (w r)) = ∑ i, ∑ j, ∑ r, if Touch (B i) (B j) then w r i * w r j else 0 := by
      unfold PairEnergy
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ ≤ ∑ i, ∑ j, (PairCost B l W e i j + PairCost B l W e j i) :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => one i j
    _ ≤ _ := by
      have flip : (∑ i, ∑ j, PairCost B l W e j i) = ∑ i, ∑ j, PairCost B l W e i j :=
        Finset.sum_comm
      simp only [Finset.sum_add_distrib]
      rw [flip]
      linarith

end

section

namespace WeightedPacking

open Finset
variable {ι : Type} [Fintype ι]

def neighbors (B : ι → Box) (i : ι) : Finset ι :=
  univ.filter fun j => Touch (B i) (B j)

theorem sum_eq (B : ι → Box) (w : ι → ℝ) :
    PairEnergy B w = ∑ i, w i * (∑ j ∈ neighbors B i, w j) := by
  apply sum_congr rfl
  intro i _
  rw [mul_sum, neighbors, sum_filter]

theorem nonnegative (B : ι → Box) (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) :
    0 ≤ PairEnergy B w := by
  rw [sum_eq]
  exact sum_nonneg fun i _ => mul_nonneg (hw i) (sum_nonneg fun j _ => hw j)

theorem ne_disjoint (B : ι → Box) (i j : ι) (h : j ∉ neighbors B i) :
    Disjoint (B i).region (B j).region := by
  exact Set.disjoint_left.mpr fun p hi hj =>
    h (mem_filter.mpr ⟨mem_univ _,p,hi,hj⟩)

/-- Only the mass of a neighborhood in the original family is needed.
Deleting a light neighborhood reduces the packing bound by at least one.
If no such neighborhood remains, each surviving label pays for its own mass
in the original pair energy. -/
theorem estimate (B : ι → Box) (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (v : ℕ)
    (S : Finset ι) (cap : ∀ T ⊆ S, (T : Set ι).PairwiseDisjoint
      (fun i => (B i).region) → #T ≤ v) :
    ∑ i ∈ S, w i ≤ 200000 * (v : ℝ) + PairEnergy B w / 200000 := by
  induction v generalizing S with
  | zero =>
    have hS : S = ∅ := by
      refine eq_empty_iff_forall_notMem.mpr ?_
      intro i hi
      have hz := cap {i} (singleton_subset_iff.mpr hi) (by simp)
      simp at hz
    rw [hS, sum_empty, Nat.cast_zero, mul_zero, zero_add]
    exact div_nonneg (nonnegative B w hw) (by norm_num)
  | succ v ih =>
    by_cases light : ∃ i ∈ S, ∑ j ∈ neighbors B i, w j ≤ 200000
    · obtain ⟨i,hi,hlight⟩ := light
      let U := S.filter (fun j => j ∉ neighbors B i)
      have sub : U ⊆ S := filter_subset _ _
      have hdec (T : Finset ι) (ht : T ⊆ U)
          (hd : (T : Set ι).PairwiseDisjoint (fun j => (B j).region)) : #T ≤ v := by
        have hn (j) (hj : j ∈ T) : j ∉ neighbors B i := (mem_filter.mp (ht hj)).2
        have hn' : i ∉ T := by
          intro hit
          exact hn i hit (mem_filter.mpr ⟨mem_univ _, (B i).lo, (B i).low, (B i).low⟩)
        have hdis : ((insert i T : Finset ι) : Set ι).PairwiseDisjoint
            (fun j => (B j).region) := by
          intro a ha b hb hab
          rcases mem_insert.mp ha with rfl | haT <;> rcases mem_insert.mp hb with rfl | hbT
          · exact False.elim (hab rfl)
          · exact ne_disjoint B _ _ (hn b hbT)
          · exact (ne_disjoint B _ _ (hn a haT)).symm
          · exact hd haT hbT hab
        have hsize := cap (insert i T) (insert_subset hi (ht.trans sub)) hdis
        rw [card_insert_of_notMem hn'] at hsize
        exact Nat.le_of_succ_le_succ hsize
      have hsmall : ∑ j ∈ S.filter (fun j => j ∈ neighbors B i), w j ≤ 200000 :=
        le_trans (sum_le_sum_of_subset_of_nonneg
          (fun _ hj => (mem_filter.mp hj).2) (fun j _ _ => hw j)) hlight
      have hrest := ih U hdec
      rw [← sum_filter_add_sum_filter_not S (fun j => j ∈ neighbors B i), Nat.cast_succ]
      change _ + ∑ j ∈ U, w j ≤ _
      linarith only [hsmall,hrest]
    · push Not at light
      apply le_add_of_nonneg_of_le (by positivity)
      rw [le_div_iff₀ (by norm_num : (0:ℝ) < 200000), sum_mul, sum_eq]
      refine (sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left (light i hi).le (hw i))).trans ?_
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _)
        (fun i _ _ => mul_nonneg (hw i) (sum_nonneg fun j _ => hw j))

end WeightedPacking

theorem packFromEnergy (he : Energy) : PackingBound := by
  intro ι _ B D v hthin hdepth hpack
  by_cases hD : 0 < D
  · obtain ⟨ρ,inst,w,hsize,hw,hmass,henergy⟩ := he B D hD hthin hdepth
    have hsum := Finset.sum_le_sum (s := Finset.univ) fun r _ =>
      WeightedPacking.estimate B (w r) (hw r) v Finset.univ (fun S _ => hpack S)
    rw [hmass, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, ← Finset.sum_div] at hsum
    have hs : (Fintype.card ρ : ℝ) ≤ 64 * D := by exact_mod_cast hsize
    have hr : (Fintype.card ι : ℝ) ≤ 25600000 * D * v := by
      linarith only [hsum,henergy,mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg (α := ℝ) v)]
    have hc : Fintype.card ι ≤ 25600000 * D * v := by exact_mod_cast hr
    exact hc.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide)))
  · have hn : IsEmpty ι := ⟨fun i => by
      have hz : 0 < #{j | (B i).lo ∈ (B j).region} :=
        Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (B i).low⟩⟩
      exact hD (hz.trans_le (hdepth _))⟩
    simp

end

section

namespace Sampling

/-- Estimate the number of candidate labels without introducing logarithms. -/
theorem count_lt {n s k : ℕ} (hs : 0 < s) (hn : n < 2^31 * k * s) :
    (4 * n).choose (4 * s) * 3 ^ (4 * s) < (2^35 * k) ^ (4 * s) := by
  have hr : 0 < 4 * s := by omega
  have hs' : 0 < (↑(4 * s) : ℝ) := by positivity
  have hn' : (n : ℝ) < 2^31 * (k : ℝ) * (s : ℝ) := by exact_mod_cast hn
  have hk : (0 : ℝ) < (k : ℝ) := by
    have : 0 < k := by by_contra! h; simp [show k = 0 by omega] at hn
    positivity
  have he : Real.exp (↑(4 * s) : ℝ) ≤ 3 ^ (4 * s : ℕ) := by
    rw [← mul_one (↑(4 * s) : ℝ), Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by positivity) (by linarith [Real.exp_one_lt_d9]) _
  have hm : (↑(4 * n) : ℝ) / ↑(4 * s) * 3 * 3 < 2^35 * (k : ℝ) := by
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_lt_iff₀ hs']
    push_cast
    nlinarith
  have : ((4 * n).choose (4 * s) : ℝ) * 3 ^ (4 * s) < (2^35 * (k : ℝ)) ^ (4 * s) := by
    calc
      _ ≤ ((↑(4*n) : ℝ) ^ (4*s) / ↑(4*s).factorial) * 3 ^ (4*s) :=
        mul_le_mul_of_nonneg_right (Nat.choose_le_pow_div _ _) (by positivity)
      _ = ((↑(4*n) : ℝ) / ↑(4*s)) ^ (4*s) *
          ((↑(4*s) : ℝ) ^ (4*s) / ↑(4*s).factorial) * 3 ^ (4*s) := by
        rw [div_pow]; field_simp
      _ ≤ ((↑(4*n) : ℝ) / ↑(4*s)) ^ (4*s) * 3 ^ (4*s) * 3 ^ (4*s) := by
        gcongr
        exact (Real.pow_div_factorial_le_exp _ hs'.le _).trans he
      _ < _ := by
        rw [← mul_pow, ← mul_pow]
        exact pow_lt_pow_left₀ hm (by positivity) hr.ne'
  exact_mod_cast this

theorem decay {n k m r : ℕ} (hn : 0 < n) (ha : k * r ≤ n) (hm : 29*n ≤ k*m) :
    (n - k*r) ^ m * (2^35) ^ r ≤ n ^ m := by
  have ha' : (k : ℝ) * r ≤ n := by exact_mod_cast ha
  have hm' : 29 * (n : ℝ) ≤ k * (m : ℝ) := by exact_mod_cast hm
  have hn' : 0 < (n : ℝ) := by positivity
  have hb : (n : ℝ) - k*r ≤ n * Real.exp (-((k:ℝ)*r/n)) := by
    have ht := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-((k:ℝ)*r/n))) hn'.le
    refine le_trans (le_of_eq ?_) ht
    field_simp
    ring
  have hh : (2:ℝ)^35 ≤ Real.exp 29 := by
    rw [show (29 : ℝ) = (29 : ℕ) * (1:ℝ) by norm_num, Real.exp_nat_mul]
    calc
      _ ≤ (5/2 : ℝ)^29 := by norm_num
      _ ≤ _ := pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) _
  have hx : Real.exp (-((k:ℝ)*r/n)) ^ m * ((2 : ℝ)^35) ^ r ≤ 1 := by
    calc
      _ ≤ Real.exp (-((k:ℝ)*r/n)) ^ m * Real.exp 29 ^ r := by gcongr
      _ = Real.exp ((m:ℝ)*(-((k:ℝ)*r/n)) + (r:ℝ)*29) := by
        rw [Real.exp_add, Real.exp_nat_mul, Real.exp_nat_mul]
      _ ≤ 1 := by
        rw [Real.exp_le_one_iff]
        field_simp
        nlinarith [mul_le_mul_of_nonneg_right hm' (Nat.cast_nonneg (α := ℝ) r)]
  have hh' : (↑(n - k*r) : ℝ) ^ m * ((2:ℝ)^35)^r ≤ (n:ℝ)^m := by
    rw [Nat.cast_sub ha, Nat.cast_mul]
    calc
      _ ≤ ((n:ℝ) * Real.exp (-((k:ℝ)*r/n)))^m * ((2:ℝ)^35)^r :=
        mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (sub_nonneg.mpr ha') hb _) (by positivity)
      _ ≤ _ := by
        rw [mul_pow, mul_assoc]
        exact mul_le_of_le_one_right (by positivity) hx
  exact_mod_cast hh'

theorem sample {n k : ℕ} (hc : Counting) (hk : 0 < k) (hkn : k ≤ n)
    (F : Finset Box) (x : Fin (8*n) → Pt) (ha : Heavy F x (8*k)) :
    ∃ P : Finset Pt, #P * k ≤ 240 * n ∧ Pack (Miss F P) (n/(2^28*k)) := by
  let m := 240*n/k
  let v := n/(2^28*k)
  let s := v+1
  have hs : 0 < s := Nat.succ_pos v
  have hv : v * (2^28*k) ≤ n := Nat.div_mul_le_self _ _
  have hu : 8*n < 2^31*k*s := by
    have : n < v * (2^28*k) + 2^28*k := Nat.lt_div_mul_add (by positivity)
    unfold s
    nlinarith
  have hq : k*(4*s) ≤ 8*n := by
    unfold s
    nlinarith [Nat.zero_le (v*k)]
  have hw : 29*(8*n) ≤ k*m := by
    have : 240*n < m*k+k := Nat.lt_div_mul_add hk
    nlinarith
  by_contra! hb
  have hmiss (y : Fin m → Fin (8*n)) :
      ¬ Pack (Miss F (Finset.univ.image (x ∘ y))) (s-1) := by
    dsimp [s]
    apply hb
    have hi : #(Finset.univ.image (x ∘ y)) ≤ m :=
      Finset.card_image_le.trans (by simp)
    exact (Nat.mul_le_mul_right k hi).trans (Nat.div_mul_le_self _ _)
  have lower := hc x F hk hs ha hmiss
  have hdec := decay (by omega : 0 < 8*n) hq hw
  have hcnt := count_lt hs hu
  have hd : 0 < (8*n - 4*k*s)^m := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h, mul_zero] at lower
    have hn : 0 < n := by omega
    exact (not_lt.mpr lower) (by positivity)
  have hsub : 4*k*s = k*(4*s) := by ring
  rw [hsub] at lower hd
  have h := lower.trans_lt (Nat.mul_lt_mul_of_pos_right hcnt hd)
  rw [mul_pow (2^35) k] at h
  have h' := Nat.mul_le_mul_right (k^(4*s)) hdec
  exact h.not_ge ((le_of_eq (by ring)).trans h')

end Sampling

end

section

theorem duplicate {F : Finset Box} {n k : ℕ} {x : Fin n → Pt} (h : Heavy F x k) :
    ∃ y : Fin (8*n) → Pt, Heavy F y (8*k) := by
  let e : Fin (8*n) ≃ Fin 8 × Fin n := (Fintype.equivFinOfCardEq (by simp)).symm
  refine ⟨fun i => x (e i).2, fun R hR => ?_⟩
  refine (Nat.mul_le_mul_left 8 (h R hR)).trans ?_
  let g (j : Fin 8 × Fin n) : ℕ := if x j.2 ∈ R.region then 1 else 0
  unfold Mass
  rw [Finset.card_filter, Finset.card_filter]
  change _ ≤ ∑ i, g (e i)
  rw [Equiv.sum_comp, Fintype.sum_prod_type]
  simp [g]

theorem rounding (hc : Counting) (he : Economy) : Rounding := by
  suffices aux : ∀ t : ℕ, ∀ (F : Finset Box) (n k : ℕ) (x : Fin n → Pt),
      480*n/k ≤ t → 0 < k → Thin F → Heavy F x k →
      ∃ P : Finset Pt, #P * k ≤ 480*n ∧ Hit F P by
    exact fun F n k x => aux _ F n k x le_rfl
  intro t
  induction t using Nat.strong_induction_on with
  | h t ih =>
    intro F n k x ht hk thin heavy
    by_cases empty : ¬F.Nonempty
    · exact ⟨∅, by simp, fun R hR => False.elim (empty ⟨R,hR⟩)⟩
    have hkn : k ≤ n := by
      obtain ⟨R,hR⟩ := not_not.mp empty
      exact (heavy R hR).trans ((Finset.card_filter_le _ _).trans (by simp))
    obtain ⟨y,hy⟩ := duplicate heavy
    obtain ⟨P,hP,hPack⟩ := Sampling.sample hc hk hkn F y hy
    by_cases done : ¬(Miss F P).Nonempty
    · refine ⟨P, by omega, fun R hR => ?_⟩
      by_contra! h
      exact done ⟨R, Finset.mem_filter.mpr ⟨hR,h⟩⟩
    have hm : Thin (Miss F P) :=
      fun R hR T hT => thin R (Finset.mem_filter.mp hR).1 T (Finset.mem_filter.mp hT).1
    obtain ⟨n',k',z,hk',hz,hr⟩ := he _ _ (not_not.mp done) hm hPack
    let v := n / (2^28*k)
    have hb : 2^28*v*k ≤ n := by
      rw [mul_comm (2^28) v, mul_assoc]
      exact Nat.div_mul_le_self _ _
    have he' : 480*n'/k' ≤ 480*(2^27*v) :=
      Nat.div_le_of_le_mul (by change n' ≤ 2^27 * v * k' at hr; nlinarith only [hr])
    have hc' : 480*(2^27*v) * k ≤ 240*n := by nlinarith
    have hd' : 480*(2^27*v) < t := by
      refine lt_of_lt_of_le ?_ ht
      apply (Nat.le_div_iff_mul_le hk).mpr
      nlinarith
    obtain ⟨Q,hQ,hit⟩ := ih _ hd' _ _ _ z he' hk' hm hz
    have hv : #Q ≤ 480*(2^27*v) := ((Nat.le_div_iff_mul_le hk').mpr hQ).trans he'
    refine ⟨P ∪ Q, ?_, fun R hR => ?_⟩
    · have hu := Nat.mul_le_mul_right k (Finset.card_union_le P Q)
      rw [add_mul] at hu
      have hq := (Nat.mul_le_mul_right k hv).trans hc'
      omega
    · by_cases hp : ∃ p ∈ P, p ∈ R.region
      · obtain ⟨p,hp,hrp⟩ := hp
        exact ⟨p,Finset.mem_union_left _ hp,hrp⟩
      push Not at hp
      obtain ⟨q,hq,hqr⟩ := hit R (Finset.mem_filter.mpr ⟨hR,hp⟩)
      exact ⟨q,Finset.mem_union_right _ hq,hqr⟩

end

namespace Pierce

open Finset

variable {ι : Type}

/-- A hereditary counting estimate for arbitrary finite test sets. -/
def Few (P : ι → Prop) (b : ℕ) : Prop :=
  ∀ S : Finset ι, (∀ i ∈ S, P i) → #S ≤ b

theorem Few.mono {P Q : ι → Prop} {a b : ℕ}
    (h : Few P a) (hp : ∀ i, Q i → P i) (ha : a ≤ b) : Few Q b :=
  fun S hS => (h S (fun i hi => hp i (hS i hi))).trans ha

theorem Few.join {P Q : ι → Prop} {a b : ℕ} (h : Few P a) (g : Few Q b) :
    Few (fun i => P i ∨ Q i) (a+b) := by
  intro S hS
  have hx : S ⊆ S.filter P ∪ S.filter Q := by
    intro i hi
    simpa only [mem_union, mem_filter, hi, true_and] using hS i hi
  exact (card_le_card hx).trans ((card_union_le _ _).trans (Nat.add_le_add
      (h _ (fun _ hi => (mem_filter.mp hi).2)) (g _ (fun _ hi => (mem_filter.mp hi).2))))

theorem Few.two {P : Bool → ι → Prop} {a : ℕ} (h : ∀ d, Few (P d) a) :
    Few (fun i => ∃ d, P d i) (2*a) := by
  refine ((h false).join (h true)).mono ?_ (by omega)
  rintro i ⟨d,hd⟩
  cases d <;> simp [hd]

theorem Few.none {P : ι → Prop} {b : ℕ} (hn : ∀ i, ¬P i) : Few P b := by
  intro S hS
  have : S = ∅ := eq_empty_iff_forall_notMem.mpr (fun i hi => hn i (hS i hi))
  simp [this]

variable [Fintype ι]

theorem Few.total {P : ι → Prop} {a : ℕ} (h : Few P a) : #{i | P i} ≤ a :=
  h _ (fun _ hi => (mem_filter.mp hi).2)

theorem Few.filter {P : ι → Prop} {a : ℕ} (h : #{i | P i} ≤ a) : Few P a :=
  fun _ hS => (card_le_card (fun i hi => mem_filter.mpr ⟨mem_univ i,hS i hi⟩)).trans h

omit [Fintype ι] in
theorem Few.empty {P : ι → Prop} {a : ℕ} (h : ¬∃ i, P i) : Few P a :=
  Few.none (fun i hi => h ⟨i,hi⟩)

/-- Directions are vertical (true) and horizontal (false). -/
def axis (d : Bool) (p : Pt) : ℝ := if d then p.2 else p.1

def make (d : Bool) (u v : ℝ) : Pt := if d then (v,u) else (u,v)

def proj (d : Bool) (B : Box) : Set ℝ := Set.Icc (axis d B.lo) (axis d B.hi)

theorem valid (d : Bool) (B : Box) : axis d B.lo ≤ axis d B.hi := by
  cases d
  · exact B.ok.1
  · exact B.ok.2

theorem mm {d : Bool} {B : Box} {u v : ℝ} :
    make d u v ∈ B.region ↔ u ∈ proj d B ∧ v ∈ proj (!d) B := by
  cases d <;> simp [make, proj, axis, Box.region, Prod.le_def] <;> tauto

theorem coord {p : Pt} {B : Box} (h : p ∈ B.region) (d : Bool) :
    axis d p ∈ proj d B := by
  cases d
  · exact ⟨h.1.1,h.2.1⟩
  · exact ⟨h.1.2,h.2.2⟩

def tip (d : Bool) (R : Box) (j : Bool) : ℝ :=
  if j then axis d R.hi else axis d R.lo

theorem tip_in (d : Bool) (R : Box) (j : Bool) : tip d R j ∈ proj d R := by
  cases j
  · exact ⟨le_rfl,valid d R⟩
  · exact ⟨valid d R,le_rfl⟩

def wider (d : Bool) (R T : Box) : Prop :=
  axis d R.lo < axis d T.lo ∧ axis d T.hi < axis d R.hi

theorem wider.trans {d : Bool} {R S T : Box}
    (h : wider d R S) (g : wider d S T) : wider d R T :=
  ⟨h.1.trans g.1, g.2.trans h.2⟩

theorem wider.inc {d : Bool} {R T : Box} (h : wider d R T) : proj d T ⊆ proj d R :=
  Set.Icc_subset_Icc h.1.le h.2.le

theorem endpoints {d : Bool} {R T : Box} {z : ℝ} (hr : z ∈ proj d R)
    (ht : z ∈ proj d T) (hn : ¬wider d R T) : ∃ j, tip d R j ∈ proj d T := by
  by_cases h : axis d T.lo ≤ axis d R.lo
  · exact ⟨false,h,hr.1.trans ht.2⟩
  · exact ⟨true,ht.1.trans hr.2, le_of_not_gt (fun e => hn ⟨lt_of_not_ge h,e⟩)⟩

def Spans (d : Bool) (R T : Box) : Prop :=
  wider d R T ∧ ∃ z, z ∈ proj (!d) R ∧ z ∈ proj (!d) T

def Cross (d : Bool) (R T : Box) : Prop :=
  wider d R T ∧ wider (!d) T R

theorem Cross.spans {d : Bool} {R T : Box} (h : Cross d R T) : Spans d R T :=
  ⟨h.1, _, tip_in _ R false, h.2.inc (tip_in _ _ _)⟩

theorem Spans.follow {d : Bool} {R S T : Box}
    (h : Spans d R S) (g : Cross d S T) : Spans d R T := by
  obtain ⟨a,z,b,c⟩ := h
  exact ⟨a.trans g.1,z,b,g.2.inc c⟩

theorem Spans.onTip {d : Bool} {R T : Box}
    (h : Spans d R T) (thin : T.region ⊆ R.region → R.region ⊆ T.region) :
    ∃ j, tip (!d) R j ∈ proj (!d) T := by
  obtain ⟨hw,z,hr,ht⟩ := h
  refine endpoints hr ht (fun e => ?_)
  have hh : T.region ⊆ R.region := by
    intro p hp
    have hm := mm.mpr (And.intro (hw.inc (coord hp d)) (e.inc (coord hp (!d))))
    simpa only [show make d (axis d p) (axis (!d) p) = p from by cases d <;> rfl] using hm
  exact hw.1.not_ge (coord (thin hh R.low) d).1

theorem intersect_spans {R T : Box} {p : Pt} (hr : p ∈ R.region) (ht : p ∈ T.region)
    (ha : ∀ j k, make true (tip true R j) (tip false R k) ∉ T.region) :
    ∃ d, Spans d R T := by
  by_cases h : wider true R T
  · exact ⟨true,h,_,coord hr false,coord ht false⟩
  by_cases g : wider false R T
  · exact ⟨false,g,_,coord hr true,coord ht true⟩
  obtain ⟨j,hj⟩ := endpoints (coord hr true) (coord ht true) h
  obtain ⟨k,hk⟩ := endpoints (coord hr false) (coord ht false) g
  exact False.elim (ha j k (mm.mpr ⟨hj,hk⟩))


def Grid (w : ℕ) : Prop := ∃ m : ℕ, w = 16 ^ m

def Cell (w a t : ℕ) : Prop := w ∣ a ∧ a ≤ t ∧ t < a+w

def Near (w t u : ℕ) : Prop := 2*t ≤ 2*u+w ∧ 2*u ≤ 2*t+w

theorem Near.swap {w t u : ℕ} (h : Near w t u) : Near w u t := ⟨h.2,h.1⟩

theorem Grid.pos {w : ℕ} (h : Grid w) : 0 < w := by
  obtain ⟨m,rfl⟩ := h
  positivity

theorem Grid.comp {v w : ℕ} (h : Grid v) (g : Grid w) : v ∣ w ∨ w ∣ v := by
  obtain ⟨n,rfl⟩ := h
  obtain ⟨m,rfl⟩ := g
  exact (le_total n m).imp (pow_dvd_pow 16) (pow_dvd_pow 16)

theorem Grid.up {w : ℕ} (h : Grid w) : Grid (16*w) := by
  obtain ⟨m,rfl⟩ := h
  exact ⟨m+1,by ring⟩

theorem gap {w a b : ℕ} (ha : w ∣ a) (hb : w ∣ b) (h : a < b) : a+w ≤ b := by
  have : w ≤ b-a := Nat.le_of_dvd (by omega) (Nat.dvd_sub hb ha)
  omega

omit [Fintype ι] in
theorem two_cells {S : Finset ι} {l : ι → ℕ} {w v t : ℕ} (hw : 0 < w) (hv : v ≤ w)
    (hs : ∀ i ∈ S, Near v (l i) t) :
    ∃ a, ∀ i ∈ S, Cell w a (l i) ∨ Cell w (a+w) (l i) := by
  let u := (2*t-v+1)/2
  let a := u/w*w
  have ha : w ∣ a := dvd_mul_left _ _
  have hl : a ≤ u := Nat.div_mul_le_self _ _
  have hu : u < a+w := Nat.lt_div_mul_add hw
  refine ⟨a,fun i hi => ?_⟩
  obtain ⟨hx,hy⟩ := hs i hi
  have hm : u ≤ l i := by dsimp [u]; omega
  have hn : l i ≤ u+w := by dsimp [u]; omega
  by_cases h : l i < a+w
  · exact .inl ⟨ha,hl.trans hm,h⟩
  · exact .inr ⟨dvd_add ha (dvd_refl w), le_of_not_gt h, by omega⟩

omit [Fintype ι] in
theorem few_two_cells {l : ι → ℕ} {w v t k : ℕ} {P : ι → Prop}
    (hw : 0 < w) (hv : v ≤ w) (hn : ∀ i, P i → Near v (l i) t)
    (h : ∀ a, Few (fun i => P i ∧ Cell w a (l i)) k) : Few P (2*k) := by
  intro S hS
  obtain ⟨a,ha⟩ := two_cells hw hv (fun i hi => hn i (hS i hi))
  rw [two_mul]
  exact ((h a).join (h (a+w))) S (fun i hi =>
    (ha i hi).imp (And.intro (hS i hi)) (And.intro (hS i hi)))


section

variable (B : ι → Box)

/-- All predecessors in the vertical inclusion order. -/
def above (i : ι) := univ.filter fun j => wider true (B j) (B i)

theorem above_mem {i j : ι} : j ∈ above B i ↔ wider true (B j) (B i) := by
  simp [above]

theorem above_lt {i j : ι} (h : wider true (B j) (B i)) : #(above B j) < #(above B i) := by
  refine card_lt_card ⟨?_, fun hh => ?_⟩
  · exact fun u hu => (above_mem B).mpr (((above_mem B).mp hu).trans h)
  · have x := (above_mem B).mp (hh ((above_mem B).mpr h))
    exact (lt_irrefl _ x.1)

/-- Count predecessors over x with label below a. -/
def lowSet (l : ι → ℕ) (i : ι) (x : ℝ) (a : ℕ) :=
  (above B i).filter fun j => x ∈ proj false (B j) ∧ l j < a

theorem low_mem {l : ι → ℕ} {i j : ι} {x : ℝ} {a : ℕ} :
    j ∈ lowSet B l i x a ↔
      wider true (B j) (B i) ∧ x ∈ proj false (B j) ∧ l j < a := by
  simp only [lowSet, mem_filter, above_mem]

def Eligible (l : ι → ℕ) (i : ι) (t : ℕ) : Prop :=
  ∃ x ∈ proj false (B i), ∀ w : ℕ, Grid w → ∀ a, Cell w a t → a ≤ #(lowSet B l i x a)

theorem Eligible.bound {l : ι → ℕ} {i : ι} {t : ℕ} (h : Eligible B l i t) :
    t ≤ Fintype.card ι := by
  obtain ⟨_,_,h⟩ := h
  exact (h 1 ⟨0,rfl⟩ t ⟨one_dvd _,le_rfl,by omega⟩).trans (card_le_univ _)

def pool (l : ι → ℕ) (i : ι) :=
  (range (Fintype.card ι + 1)).filter (Eligible B l i)

theorem pool_nonempty (l : ι → ℕ) (i : ι) : (pool B l i).Nonempty :=
  ⟨0, mem_filter.mpr ⟨mem_range.mpr (by omega),_,tip_in false _ false,
    fun _ _ _ h => by have := h.2.1; omega⟩⟩

def best (l : ι → ℕ) (i : ι) := (pool B l i).max' (pool_nonempty B l i)

theorem best_congr (i : ι) {l g : ι → ℕ}
    (he : ∀ j, wider true (B j) (B i) → l j = g j) : best B l i = best B g i := by
  have hlow : ∀ x t, lowSet B l i x t = lowSet B g i x t := by
    intro x t
    ext j
    simp only [low_mem]
    by_cases h : wider true (B j) (B i)
    · rw [he j h]
    · simp only [h,false_and]
  have eq : pool B l i = pool B g i := by
    ext t; simp only [pool, mem_filter, Eligible, hlow]
  unfold best
  congr

noncomputable def label (i : ι) : ℕ :=
  best B (fun j => if _h : wider true (B j) (B i) then label j else 0) i
termination_by #(above B i)
decreasing_by exact above_lt B _h

theorem label_eq (i : ι) : label B i = best B (label B) i := by
  rw [label]
  exact best_congr B i fun j h => dif_pos h

theorem can_label (i : ι) : Eligible B (label B) i (label B i) := by
  rw [label_eq B i]
  exact (mem_filter.mp (max'_mem _ (pool_nonempty B (label B) i))).2

theorem label_ge (i : ι) {t : ℕ} (h : Eligible B (label B) i t) : t ≤ label B i := by
  rw [label_eq B i]
  exact le_max' (pool B (label B) i) t
    (mem_filter.mpr ⟨mem_range.mpr ((h.bound B).trans_lt (Nat.lt_succ_self _)),h⟩)

def wit (i : ι) : ℝ := (can_label B i).choose

theorem wit_in (i : ι) : wit B i ∈ proj false (B i) := (can_label B i).choose_spec.1

theorem wit_low (i : ι) {w a : ℕ} (hw : Grid w) (ha : Cell w a (label B i)) :
    a ≤ #(lowSet B (label B) i (wit B i) a) :=
  (can_label B i).choose_spec.2 _ hw _ ha

theorem label_depth {D : ℕ} (hd : ∀ p : Pt, #{j | p ∈ (B j).region} ≤ D) (i : ι) :
    label B i ≤ D := by
  refine (wit_low B i (w := 1) ⟨0,rfl⟩ ⟨one_dvd _,le_rfl,by omega⟩).trans ?_
  refine (card_le_card ?_).trans (hd (make true (axis true (B i).lo) (wit B i)))
  intro j hj
  obtain ⟨h, hx, _⟩ := (low_mem B).mp hj
  exact mem_filter.mpr ⟨mem_univ _, mm.mpr ⟨h.inc (coord (B i).low true),hx⟩⟩

/-- To pass a coarser cell boundary b, only grid-aligned intermediate counts
need to be checked. All old ancestors of the witness still hold at i. -/
theorem advance {i j : ι} (h : Cross true (B j) (B i)) {w a b : ℕ}
    (hw : Grid w) (ha : Cell w a (label B j)) (hb : w ∣ b) (hab : a < b)
    (step : ∀ c, w ∣ c → a < c → c ≤ b →
      c ≤ #(lowSet B (label B) i (wit B j) c)) : b ≤ label B i := by
  refine label_ge B i ⟨wit B j, h.2.inc (wit_in B j), ?_⟩
  intro v gv c hc
  obtain ⟨hca,hcl,hcu⟩ := hc
  have hcw : w ∣ c := by
    rcases gv.comp hw with e | e
    · have : c = b := le_antisymm hcl (le_of_not_gt
        (fun lt => hcu.not_ge (gap hca (dvd_trans e hb) lt)))
      exact this.symm ▸ hb
    · exact dvd_trans e hca
  by_cases hac : a < c
  · exact step c hcw hac hcl
  have hac' : c ≤ a := le_of_not_gt hac
  have hbj := ha.2.2.trans_le (gap ha.1 hb hab)
  refine (wit_low B j gv ⟨hca,hac'.trans ha.2.1,hbj.trans hcu⟩).trans
      (card_le_card ?_)
  intro k hk
  obtain ⟨h1,h2,h3⟩ := (low_mem B).mp hk
  exact (low_mem B).mpr ⟨h1.trans h.1,h2,h3⟩

theorem label_strict {i j : ι} (h : Cross true (B j) (B i)) :
    label B j < label B i := by
  refine advance B h (w := 1) (a := label B j) (b := label B j + 1)
    ⟨0,rfl⟩ ⟨one_dvd _,le_rfl,by omega⟩ (one_dvd _) (by omega) ?_
  intro c _ hc he
  let S := lowSet B (label B) j (wit B j) (label B j)
  have hj : j ∉ S := fun x => (lt_irrefl _) ((low_mem B).mp x).2.2
  have hh : label B j ≤ #S := wit_low B j (w := 1) ⟨0,rfl⟩ ⟨one_dvd _,le_rfl,by omega⟩
  have sub : insert j S ⊆ lowSet B (label B) i (wit B j) c := by
    intro k hk
    rcases mem_insert.mp hk with rfl | h'
    · exact (low_mem B).mpr ⟨h.1,wit_in B _,hc⟩
    · obtain ⟨hs,hx,ht⟩ := (low_mem B).mp h'
      exact (low_mem B).mpr ⟨hs.trans h.1,hx,ht.trans hc⟩
  refine le_trans ?_ (card_le_card sub)
  rw [card_insert_of_notMem hj]
  omega

theorem at_witness {i j : ι} {w a : ℕ} (h : Cross true (B j) (B i))
    (hw : Grid w) (ha : Cell w a (label B j))
    (ht : label B i < a + 2*w) :
    Few (fun u => wider true (B u) (B i) ∧
      wit B j ∈ proj false (B u) ∧ Cell w a (label B u)) (2*w) := by
  intro S hS
  by_contra! hb
  refine ht.not_ge (advance B h hw ha (dvd_add ha.1 (dvd_mul_left w 2))
    (by have := hw.pos; omega) ?_)
  intro c hcw hc he
  have hmin := gap ha.1 hcw hc
  let L := lowSet B (label B) j (wit B j) a
  have hd : Disjoint L S := by
    refine disjoint_left.mpr (fun u hu hs => ?_)
    exact ((low_mem B).mp hu).2.2.not_ge (hS u hs).2.2.2.1
  have hsub : L ∪ S ⊆ lowSet B (label B) i (wit B j) c := by
    intro u hu
    rcases mem_union.mp hu with hn | hn
    · obtain ⟨h1,h2,h3⟩ := (low_mem B).mp hn
      exact (low_mem B).mpr ⟨h1.trans h.1,h2,h3.trans hc⟩
    · obtain ⟨h1,h2,h3⟩ := hS u hn
      exact (low_mem B).mpr ⟨h1,h2,h3.2.2.trans_le hmin⟩
  refine le_trans ?_ (card_le_card hsub)
  rw [card_union_of_disjoint hd]
  have : a ≤ #L := wit_low B j hw ha
  omega

end

def Dense (B : ι → Box) (A : ι → Prop) (w : ℕ) (i : ι) (p : Pt) : Prop :=
  p ∈ (B i).region ∧ ∃ a, Cell w a (label B i) ∧
    ∀ j : Bool, 10*w ≤ #{u | A u ∧ p ∈ (B u).region ∧
      Cell w a (label B u) ∧ tip true (B i) j ∈ proj true (B u)}

def Local (B : ι → Box) (A : ι → Prop) (w : ℕ) : Prop :=
  ∀ (p : Pt) (t : ℕ),
    Few (fun i => A i ∧ p ∈ (B i).region ∧ Near w (label B i) t) (640*w)

def SurvivorDepth : Prop :=
  ∀ {ι : Type} [Fintype ι] (B : ι → Box) (A U : ι → Prop) (w : ℕ),
    0 < w → (∀ i, U i → A i) → (∀ i, U i → ∀ p, ¬ Dense B A (16*w) i p) → Local B U w

def MarkedBound : Prop :=
  ∀ {ι : Type} [Fintype ι] (B : ι → Box) (A : ι → Prop) (w : ℕ),
    Grid w → Local B A w → ∀ (T : ι),
    Few (fun i => A i ∧ Near w (label B i) (label B T) ∧ Cross true (B i) (B T) ∧
      ∃ p, Dense B A w i p ∧ p.2 ∉ proj true (B T)) (2560*w)

/-- Each rectangle is given a single scale and orientation.
At scale zero it is still awaiting assignment. -/
structure Slot where
  size : ℕ
  sign : Bool
  marked : Bool
  y : ℝ

def active (f : ι → Slot) (w : ℕ) (i : ι) : Prop := (f i).size ≤ w

def Link (B : ι → Box) (d : Bool) (i T : ι) (a : Slot) : Prop :=
  Spans d (B i) (B T) ∧ (d = true → a.marked = true → a.y ∉ proj true (B T))

def NearAt (B : ι → Box) (f : ι → Slot) (w : ℕ) (d : Bool) (T i : ι) : Prop :=
  (f i).size = w ∧ Near w (label B i) (label B T) ∧ Link B d i T (f i) ∧
    (Cross d (B i) (B T) → (f i).sign = d)

/-- In units of one sixteenth, keep an extra margin 4w at the scale w. -/
def Window (w W : ℕ) (z : ℤ) : Prop :=
  3 * (W : ℤ) ≤ z + 4 * w ∧ z ≤ 6 * (W : ℤ) + 4 * w

def Bill (B : ι → Box) (f : ι → Slot) (w : ℕ) (d : Bool) (T i : ι) : Prop :=
  16*w ≤ (f i).size ∧ Link B d i T (f i) ∧
    Window w (f i).size (drift (f i).sign (label B i) (label B T))

def price (f : ι → Slot) (P : ι → Prop) : ℝ :=
  ∑ i, if P i then 1 / ((f i).size : ℝ) else 0

def Separation (f : ι → Slot) : Prop :=
  ∀ i j, (f i).size < (f j).size → 16 * (f i).size ≤ (f j).size

def Charges (B : ι → Box) (f : ι → Slot) : Prop :=
  (∀ i, 0 < (f i).size) ∧ Separation f ∧
  ∀ T, Local B (active f (f T).size) (f T).size ∧
    ∀ d : Bool, Few (NearAt B f (f T).size d T) (7000 * (f T).size) ∧
      price f (Bill B f (f T).size d T) ≤ 14000

def CostBound : Prop :=
  ∀ {ι : Type} [Fintype ι] (B : ι → Box) (f : ι → Slot),
    (∀ i j, (B i).region ⊆ (B j).region → (B j).region ⊆ (B i).region) →
    Charges B f →
    (∑ i, ∑ j, PairCost B (label B) (fun i => (f i).size) (fun i => (f i).sign) i j)
      ≤ 50000 * (Fintype.card ι : ℝ)

section

namespace Marks

omit [Fintype ι] in
theorem common_tip (B : ι → Box) (p : Pt) (j : Bool) (S : Finset ι)
    (hne : S.Nonempty) (hS : ∀ i ∈ S, p ∈ (B i).region) :
    ∃ i ∈ S, ∀ u ∈ S, tip true (B i) j ∈ proj true (B u) := by
  cases j
  · obtain ⟨i, hi, hx⟩ := S.exists_max_image (fun i => axis true (B i).lo) hne
    exact ⟨i, hi, fun u hu =>
      ⟨hx u hu, (coord (hS i hi) true).1.trans (coord (hS u hu) true).2⟩⟩
  · obtain ⟨i, hi, hx⟩ := S.exists_min_image (fun i => axis true (B i).hi) hne
    exact ⟨i, hi, fun u hu =>
      ⟨(coord (hS u hu) true).1.trans (coord (hS i hi) true).2, hx u hu⟩⟩

theorem sparse_side (B : ι → Box) (A : ι → Prop) (v a : ℕ) (p : Pt) (j : Bool) :
    Few (fun i => A i ∧ p ∈ (B i).region ∧ Cell v a (label B i) ∧
      #{u | A u ∧ p ∈ (B u).region ∧ Cell v a (label B u) ∧
      tip true (B i) j ∈ proj true (B u)} < 10*v) (10*v) := by
  intro S hS
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp
  obtain ⟨i,hi,hx⟩ := common_tip B p j S hne (fun u hu => (hS u hu).2.1)
  refine (card_le_card ?_).trans (hS i hi).2.2.2.le
  intro u hu
  obtain ⟨ha,hp,hc,_⟩ := hS u hu
  exact mem_filter.mpr ⟨mem_univ _,ha,hp,hc,hx u hu⟩

end Marks

/-- At most 160w boxes through a point can survive in the parent cell
for each choice of sparse side. The local label window meets two cells. -/
theorem survivorDepth : SurvivorDepth := by
  intro ι _ B A U w hw hsub hd p t
  rw [show 640*w = 2*(2*(10*(16*w))) by omega]
  refine few_two_cells (w := 16*w) (v := w) (t := t) (l := label B)
    (by omega) (by omega) (fun _ hi => hi.2.2) ?_
  intro a
  refine (Few.two (Marks.sparse_side B A (16*w) a p)).mono ?_ le_rfl
  rintro i ⟨⟨hu,hp,_⟩,hc⟩
  by_contra hn
  apply hd i hu p
  exact ⟨hp,a,hc,fun j => le_of_not_gt fun hl => hn ⟨j,hsub i hu,hp,hc,hl⟩⟩

namespace Marks

/-- The cell of a label is unique at every fixed scale. -/
theorem cell_eq {w a b t : ℕ} (ha : Cell w a t) (hb : Cell w b t) : a = b := by
  exact le_antisymm
    (le_of_not_gt (fun h => hb.2.2.not_ge ((gap hb.1 ha.1 h).trans ha.2.1)))
    (le_of_not_gt (fun h => ha.2.2.not_ge ((gap ha.1 hb.1 h).trans hb.2.1)))

omit [Fintype ι] in
theorem far_side {H T : Box} {p : Pt} (hy : p.2 ∉ proj true T) (hc : wider true H T) :
    ∃ j, ∀ U : Box, p ∈ U.region → tip true H j ∈ proj true U → wider true U T := by
  by_cases h : axis true p < axis true T.lo
  · exact ⟨true, fun _ hu he =>
      ⟨(coord hu true).1.trans_lt h, hc.2.trans_le he.2⟩⟩
  · have ht : axis true T.hi < axis true p :=
      lt_of_not_ge fun he => hy ⟨le_of_not_gt h, he⟩
    exact ⟨false, fun _ hu he =>
      ⟨he.1.trans_lt hc.1, ht.trans_le (coord hu true).2⟩⟩

/-- If the marked point is outside the vertical interval of T, following
the opposite side of the marked box gives many projections over p.x. -/
theorem many_over (B : ι → Box) {A : ι → Prop} {w a : ℕ} {i T : ι} {p : Pt}
    (ha : Cell w a (label B i)) (hc : Cross true (B i) (B T))
    (hd : Dense B A w i p) (hy : p.2 ∉ proj true (B T)) :
    10*w ≤ #{u | wider true (B u) (B T) ∧
      axis false p ∈ proj false (B u) ∧ Cell w a (label B u)} := by
  obtain ⟨j,hj⟩ := far_side hy hc.1
  obtain ⟨_,b,hb,hcnt⟩ := hd
  obtain rfl := cell_eq ha hb
  refine (hcnt j).trans (card_le_card ?_)
  intro u hu
  obtain ⟨_,hp,hu',he⟩ := (mem_filter.mp hu).2
  exact mem_filter.mpr ⟨mem_univ _,hj _ hp he,coord hp false,hu'⟩

def crossingCell (B : ι → Box) (T : ι) (w a : ℕ) :=
  univ.filter fun i => Cross true (B i) (B T) ∧ Cell w a (label B i)

theorem crossing_mem (B : ι → Box) {T i : ι} {w a : ℕ} :
    i ∈ crossingCell B T w a ↔ Cross true (B i) (B T) ∧ Cell w a (label B i) := by
  simp only [crossingCell, mem_filter, mem_univ, true_and]

/-- The nearest witnesses to either side of z suffice. A missed projection
would lie strictly inside T, so it contributes a still nearer witness. -/
theorem nearest_few (B : ι → Box) {w a : ℕ} {T l r : ι} {z : ℝ}
    (hw : Grid w) (ht : label B T < a+2*w)
    (hl : l ∈ crossingCell B T w a) (hr : r ∈ crossingCell B T w a)
    (hzl : wit B l ≤ z) (hzr : z ≤ wit B r) :
    Few (fun u => wider true (B u) (B T) ∧
      z ∈ proj false (B u) ∧ Cell w a (label B u)) (4*w) := by
  let E := crossingCell B T w a
  obtain ⟨i,hi,hmax⟩ := (E.filter fun u => wit B u ≤ z).exists_max_image (wit B)
    ⟨l,mem_filter.mpr ⟨hl,hzl⟩⟩
  obtain ⟨j,hj,hmin⟩ := (E.filter fun u => z ≤ wit B u).exists_min_image (wit B)
    ⟨r,mem_filter.mpr ⟨hr,hzr⟩⟩
  obtain ⟨ci,ai⟩ := (crossing_mem B).mp (mem_filter.mp hi).1
  obtain ⟨cj,aj⟩ := (crossing_mem B).mp (mem_filter.mp hj).1
  have hzi := (mem_filter.mp hi).2
  have hzj := (mem_filter.mp hj).2
  refine ((at_witness B ci hw ai ht).join (at_witness B cj hw aj ht)).mono ?_ (by omega)
  rintro u ⟨hu,hz,ha⟩
  by_contra hn
  have hleft : wit B i < axis false (B u).lo :=
    lt_of_not_ge fun he => hn (.inl ⟨hu,⟨he,hzi.trans hz.2⟩,ha⟩)
  have hright : axis false (B u).hi < wit B j :=
    lt_of_not_ge fun he => hn (.inr ⟨hu,⟨hz.1.trans hzj,he⟩,ha⟩)
  have hu' : u ∈ E := (crossing_mem B).mpr
    ⟨⟨hu, ((ci.2.inc (wit_in B i)).1.trans_lt hleft),
      hright.trans_le (cj.2.inc (wit_in B j)).2⟩,ha⟩
  rcases le_total (wit B u) z with h | h
  · exact (hleft.trans_le (wit_in B u).1).not_ge
      (hmax u (mem_filter.mpr ⟨hu',h⟩))
  · exact ((wit_in B u).2.trans_lt hright).not_ge
      (hmin u (mem_filter.mpr ⟨hu',h⟩))

theorem extreme (B : ι → Box) {w a : ℕ} {T l r i : ι} {A : ι → Prop} {p : Pt}
    (hw : Grid w) (hn : Near w (label B i) (label B T))
    (hl : l ∈ crossingCell B T w a) (hr : r ∈ crossingCell B T w a)
    (hli : wit B l ≤ wit B i) (hir : wit B i ≤ wit B r)
    (ha : Cell w a (label B i)) (hc : Cross true (B i) (B T))
    (hd : Dense B A w i p) (hy : p.2 ∉ proj true (B T)) :
    wit B l ∈ proj false (B i) ∨ wit B r ∈ proj false (B i) := by
  by_contra hmiss
  have hz := coord hd.1 false
  have hzl : wit B l ≤ axis false p :=
    le_of_not_gt fun h => hmiss (.inl ⟨hz.1.trans h.le,hli.trans (wit_in B i).2⟩)
  have hzr : axis false p ≤ wit B r :=
    le_of_not_gt fun h => hmiss (.inr ⟨(wit_in B i).1.trans hir,h.le.trans hz.2⟩)
  have ht : label B T < a+2*w := by
    have := hn.2
    have := ha.2.2
    omega
  have hp := hw.pos
  have contra := (many_over B ha hc hd hy).trans
    (nearest_few B hw ht hl hr hzl hzr _ (fun _ hu => (mem_filter.mp hu).2))
  omega

end Marks

/-- Marked crossings whose marks lie outside T concentrate on the two
extreme abscissae of each of at most two cells. -/
theorem markedBound : MarkedBound := by
  intro ι _ B A w hw hlocal T
  rw [show 2560*w = 2*(640*w+640*w) by omega]
  refine few_two_cells (w := w) (v := w) (t := label B T) (l := label B)
    hw.pos le_rfl (fun _ hi => hi.2.1) ?_
  intro a
  let E := Marks.crossingCell B T w a
  by_cases hE : E.Nonempty
  · obtain ⟨l,hl,hmin⟩ := E.exists_min_image (wit B) hE
    obtain ⟨r,hr,hmax⟩ := E.exists_max_image (wit B) hE
    let point (j : ι) := make true (tip true (B T) false) (wit B j)
    let mid := a+w/2
    refine ((hlocal (point l) mid).join (hlocal (point r) mid)).mono ?_ le_rfl
    rintro i ⟨⟨hu,hn,hc,p,hd,hy⟩,ha⟩
    have hi : i ∈ E := (Marks.crossing_mem B).mpr ⟨hc,ha⟩
    have hmid : Near w (label B i) mid := by
      obtain ⟨_,ha₁,ha₂⟩ := ha
      dsimp [Near,mid]
      omega
    have ht := hc.1.inc (tip_in true (B T) false)
    exact (Marks.extreme B hw hn hl hr (hmin i hi) (hmax i hi) ha hc hd hy).imp
      (fun h => ⟨hu,mm.mpr ⟨ht,h⟩,hmid⟩) (fun h => ⟨hu,mm.mpr ⟨ht,h⟩,hmid⟩)
  · refine Few.none ?_
    rintro i ⟨⟨_,_,hc,_⟩,ha⟩
    exact hE ⟨i,(Marks.crossing_mem B).mpr ⟨hc,ha⟩⟩

end

section

/-- Split a nonnegative weight between two possible accounts. -/
theorem costSplit {P Q R : Prop} [Decidable P] [Decidable Q] [Decidable R]
    {x : ℝ} (hx : 0 ≤ x) (h : P → Q ∨ R) :
    (if P then x else 0) ≤ (if Q then x else 0) + (if R then x else 0) := by
  have hq : 0 ≤ (if Q then x else 0) := by split <;> simp [hx]
  have hr : 0 ≤ (if R then x else 0) := by split <;> simp [hx]
  by_cases hp : P
  · rw [if_pos hp]
    rcases h hp with e | e
    · rw [if_pos e]; exact le_add_of_nonneg_right hr
    · rw [if_pos e]; exact le_add_of_nonneg_left hq
  · rw [if_neg hp]; exact add_nonneg hq hr

theorem costPriceSplit (f : ι → Slot) (P Q R : ι → Prop) (h : ∀ i, P i → Q i ∨ R i) :
    price f P ≤ price f Q + price f R := by
  unfold price
  rw [← sum_add_distrib]
  exact sum_le_sum fun i _ => costSplit (by positivity) (h i)

theorem costFew (P : ι → Prop) (g : ι → ℕ) {w k : ℕ} (hw : 0 < w)
    (hg : ∀ i, P i → g i = w) (hs : Few P (k*w)) :
    (∑ i, if P i then 1 / (g i : ℝ) else 0) ≤ (k : ℝ) := by
  rw [← sum_filter]
  calc
    _ = ∑ _i ∈ univ.filter P, 1 / (w : ℝ) := by
      refine sum_congr rfl ?_
      intro i hi
      rw [hg i (mem_filter.mp hi).2]
    _ ≤ (k : ℝ) := by
      rw [sum_const, nsmul_eq_mul, ← mul_div_assoc, mul_one,
        div_le_iff₀ (by exact_mod_cast hw : (0 : ℝ) < w)]
      exact_mod_cast hs.total

/-- Charge the source when the target meets any of its six designated points. -/
def costPoint (B : ι → Box) (f : ι → Slot) (i : ι) (p : Pt) (j : ι) : Prop :=
  active f (f i).size j ∧ p ∈ (B j).region ∧ Near (f i).size (label B j) (label B i)

def costOut (B : ι → Box) (f : ι → Slot) (i j : ι) : Prop :=
  (∃ a b, costPoint B f i (make true (tip true (B i) a) (tip false (B i) b)) j) ∨
  (∃ b, costPoint B f i (make true (f i).y (tip false (B i) b)) j)

theorem costSource (B : ι → Box) (f : ι → Slot) (h : Charges B f) (i : ι) :
    (∑ j, if costOut B f i j then 1 / ((f i).size : ℝ) else 0) ≤ 3840 := by
  have hp : ∀ p, Few (costPoint B f i p) (640*(f i).size) :=
    fun p => (h.2.2 i).1 p (label B i)
  have corners : Few (fun j => ∃ a b,
      costPoint B f i (make true (tip true (B i) a) (tip false (B i) b)) j)
      (2*(2*(640*(f i).size))) :=
    Few.two fun a => Few.two fun b => hp _
  have marks : Few (fun j => ∃ b,
      costPoint B f i (make true (f i).y (tip false (B i) b)) j)
      (2*(640*(f i).size)) := Few.two fun b => hp _
  have count : Few (costOut B f i) (3840*(f i).size) :=
    (corners.join marks).mono (fun _ hj => hj) (by omega)
  exact (costFew _ (fun _ => (f i).size) (h.1 i) (fun _ _ => rfl) count).trans (by norm_num)

/-- Charge the target when a source spans it with a compatible scale and direction. -/
def costIn (B : ι → Box) (f : ι → Slot) (j i : ι) : Prop :=
  (∃ d, NearAt B f (f j).size d j i) ∨ (∃ d, Bill B f (f j).size d j i)

theorem costTarget (B : ι → Box) (f : ι → Slot) (h : Charges B f) (j : ι) :
    price f (costIn B f j) ≤ 42000 := by
  let N := fun d => NearAt B f (f j).size d j
  let L := fun d => Bill B f (f j).size d j
  have hn : Few (fun i => ∃ d, N d i) (14000 * (f j).size) :=
    (Few.two (P := N) fun d => ((h.2.2 j).2 d).1).mono (fun _ h' => h') (by omega)
  have pn : price f (fun i => ∃ d, N d i) ≤ 14000 := by
    refine (costFew _ (fun i => (f i).size) (h.1 j) ?_ hn).trans (by norm_num)
    rintro i ⟨d,hi⟩
    exact hi.1
  have pl : price f (fun i => ∃ d, L d i) ≤ 28000 := by
    refine (costPriceSplit f _ (L false) (L true) ?_).trans ?_
    · rintro i ⟨d,hi⟩
      cases d
      · exact .inl hi
      · exact .inr hi
    exact (add_le_add ((h.2.2 j).2 false).2 ((h.2.2 j).2 true).2).trans (by norm_num)
  exact (costPriceSplit f _ _ _ (fun _ hi => hi)).trans ((add_le_add pn pl).trans (by norm_num))

theorem costSign (B : ι → Box) {i j : ι} {e d : Bool}
    (h : 0 ≤ drift e (label B i) (label B j)) (hc : Cross d (B i) (B j)) : e = d := by
  cases d
  · have lt := label_strict B (i := i) (j := j) ⟨hc.2,hc.1⟩
    cases e
    · rfl
    · simp only [drift, if_true] at h
      omega
  · have lt := label_strict B hc
    cases e
    · simp only [drift, Bool.false_eq_true, if_false] at h
      omega
    · rfl

theorem costNear {e : Bool} {a b w v : ℕ} (h : Oriented e a b w v) : Near w a b := by
  obtain ⟨_,hl,hu,_⟩ := h
  cases e <;> simp [drift] at hl hu <;> unfold Near <;> omega

theorem costRoute (B : ι → Box) (f : ι → Slot)
    (thin : ∀ i j, (B i).region ⊆ (B j).region → (B j).region ⊆ (B i).region)
    (sep : Separation f) (i j : ι)
    (ht : Touch (B i) (B j))
    (ho : Oriented (f i).sign (label B i) (label B j) (f i).size (f j).size) :
    costOut B f i j ∨ costIn B f j i := by
  by_cases h : costOut B f i j
  · exact .inl h
  right
  obtain ⟨p,hi,hj⟩ := ht
  have near := costNear ho
  obtain ⟨d,hd⟩ := intersect_spans hi hj
    (fun a b hm => h (.inl ⟨a,b,ho.1,hm,near.swap⟩))
  have link : Link B d i j (f i) := by
    refine ⟨hd, ?_⟩
    rintro rfl _ hy
    obtain ⟨b,hb⟩ := hd.onTip (thin j i)
    exact h (.inr ⟨b,ho.1,mm.mpr ⟨hy,hb⟩,near.swap⟩)
  rcases ho.1.eq_or_lt with e | lt
  · exact .inl ⟨d,e.symm,e.symm ▸ near,link,costSign B ho.2.1⟩
  · refine .inr ⟨d,sep j i lt,link,?_⟩
    have h₁ := ho.2.2.2 lt
    have h₂ := ho.2.2.1
    unfold Window
    omega

theorem costBound : CostBound := by
  intro ι inst B f thin h
  let F := fun i j => if costOut B f i j then 1 / ((f i).size : ℝ) else 0
  let G := fun i j => if costIn B f j i then 1 / ((f i).size : ℝ) else 0
  calc
    _ ≤ ∑ i, ∑ j, (F i j + G i j) := by
      refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
      unfold PairCost F G
      exact costSplit (by positivity) fun hp => costRoute B f thin h.2.1 i j hp.1 hp.2.2
    _ = (∑ i, ∑ j, F i j) + ∑ j, ∑ i, G i j := by
      simp only [sum_add_distrib]
      rw [sum_comm (f := G)]
    _ ≤ (∑ _i : ι, (3840 : ℝ)) + ∑ _j : ι, (42000 : ℝ) := by
      exact add_le_add (sum_le_sum fun i _ => costSource B f h i)
        (sum_le_sum fun j _ => costTarget B f h j)
    _ ≤ _ := by
      simp only [sum_const, card_univ, nsmul_eq_mul]
      linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card ι)]

end

section

namespace Stop

/-- Each round has a live family. The previous round stored a bound on
proximity at its own scale and a bound on the sum from all earlier rounds. -/
def Settled (B : ι → Box) (f : ι → Slot) (T : ι) : Prop :=
  Local B (active f (f T).size) (f T).size ∧
  ∀ d : Bool, Few (NearAt B f (f T).size d T) (7000 * (f T).size) ∧
    price f (Bill B f (f T).size d T) ≤ 14000

structure Ready (B : ι → Box) (D w : ℕ) (f : ι → Slot) : Prop where
  grid : Grid w
  cap : w ≤ D
  size : ∀ i, (f i).size ≤ D
  gap : ∀ i, (f i).size = 0 ∨ (Grid (f i).size ∧ 16*w ≤ (f i).size)
  settled : ∀ i, 0 < (f i).size → Settled B f i
  density : Local B (active f w) w
  last : ∀ T, active f w T → ∀ d, Few (NearAt B f (16*w) d T) (7000*(16*w))
  prior : ∀ T, active f w T → ∀ d, price f (Bill B f (16*w) d T) ≤ 7000

theorem spaced {v w : ℕ} (hv : Grid v) (hw : Grid w) (lt : v < w) : 16*v ≤ w := by
  obtain ⟨m,rfl⟩ := hv
  obtain ⟨n,rfl⟩ := hw
  have l : m < n := by
    by_contra! h
    exact lt.not_ge (Nat.pow_le_pow_right (by decide) h)
  rw [mul_comm, ← pow_succ]
  exact Nat.pow_le_pow_right (by decide) l

omit [Fintype ι] in
theorem const_sum {P : ι → Prop} (S : Finset ι) {a : ℕ} (ha : #{i ∈ S | P i} ≤ a)
    (x : ℝ) (hx : 0 ≤ x) :
    (∑ i ∈ S, if P i then x else 0) ≤ (a : ℝ) * x := by
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast ha) hx

variable {B : ι → Box} {D w : ℕ} {f : ι → Slot}

theorem fixed_fee {P : ι → Prop} {w : ℕ} (hw : 0 < w)
    (hs : ∀ i, P i → (f i).size = w) (hc : Few P (7000*w)) :
    price f P ≤ 7000 := by
  have hw' : (0 : ℝ) < w := by positivity
  calc
    _ = (∑ i, if P i then (1:ℝ) / w else 0) := by
      apply sum_congr rfl
      intro i _
      split_ifs with h
      · rw [hs i h]
      · rfl
    _ ≤ ↑(7000*w) * ((1 : ℝ) / w) :=
      const_sum _ hc.total _ (by positivity)
    _ = _ := by push_cast; field_simp

/-- An enlarged window used to compare the charges of two crossing boxes.
Crucially it is still narrower than the window in the preceding round. -/
def Broad (B : ι → Box) (f : ι → Slot) (w : ℕ) (d : Bool) (T i : ι) : Prop :=
  16*w ≤ (f i).size ∧ Link B d i T (f i) ∧
    Window (3*w) (f i).size (drift (f i).sign (label B i) (label B T))

theorem bill_broad {T i : ι} {d : Bool} (h : Bill B f w d T i) :
    Broad B f w d T i := by
  obtain ⟨a,b,c⟩ := h
  refine ⟨a,b,?_⟩
  unfold Window at *
  omega

theorem orient {S T : ι} {d e : Bool} (c : Cross d (B S) (B T))
    (h : 0 ≤ drift e (label B S) (label B T)) : e = d := by
  cases d <;> cases e <;> try rfl
  · have := label_strict B (i := S) (j := T) ⟨c.2,c.1⟩
    simp only [drift,if_true] at h
    omega
  · have := label_strict B c
    simp only [drift,Bool.false_eq_true,if_false] at h
    omega

theorem broad_source (r : Ready B D w f) (T i : ι) (d : Bool)
    (h : Broad B f w d T i) :
    NearAt B f (16*w) d T i ∨ Bill B f (16*w) d T i := by
  obtain ⟨hl,link,hw⟩ := h
  have hp := r.grid.pos
  unfold Window at hw
  rcases eq_or_lt_of_le hl with he | ht
  · left
    refine ⟨he.symm,?_,link,fun cr => orient cr ?_⟩
    · unfold Near
      cases hee : (f i).sign <;> simp only [drift,hee,Bool.false_eq_true,if_false,if_true] at hw <;> omega
    · omega
  · right
    have hi : Grid (f i).size := ((r.gap i).resolve_left (by omega)).1
    refine ⟨spaced r.grid.up hi ht,link,?_⟩
    unfold Window
    omega

theorem cumulative {T : ι} (r : Ready B D w f) (hT : active f w T) (d : Bool)
    {P : ι → Prop} (hP : ∀ i, P i → Broad B f w d T i) : price f P ≤ 14000 := by
  have h := fixed_fee (f := f) (w := 16*w) (by have := r.grid.pos; omega)
    (fun i h => h.1) (r.last T hT d)
  calc
    _ ≤ price f (NearAt B f (16*w) d T) + price f (Bill B f (16*w) d T) := by
      unfold price
      rw [← sum_add_distrib]
      refine sum_le_sum (fun i _ => ?_)
      have hh := fun a => broad_source r T i d (hP i a)
      have hpos : (0 : ℝ) ≤ 1 / (↑(f i).size : ℝ) := by positivity
      split_ifs <;> first | linarith | tauto
    _ ≤ _ := by linarith [r.prior T hT d]

theorem inherit_bill {S R T : ι} {d : Bool} (h : Bill B f w d R S)
    (near : Near w (label B R) (label B T)) (cr : Cross d (B R) (B T)) :
    Broad B f w d T S := by
  obtain ⟨hw,⟨sp,cl⟩,win⟩ := h
  refine ⟨hw,⟨sp.follow cr,?_⟩,?_⟩
  · intro hd hm ht
    subst d
    exact cl rfl hm (cr.1.inc ht)
  · unfold Near at near
    unfold Window at *
    cases h : (f S).sign <;> simp only [drift,h,Bool.false_eq_true,if_false,if_true] at * <;> omega

end Stop

end

section

namespace Stop

variable {B : ι → Box} {D w : ℕ} {f : ι → Slot}

theorem two_points (r : Ready B D w f) {T : ι} (p : Bool → Pt) :
    Few (fun R => active f w R ∧ Near w (label B R) (label B T) ∧
      ∃ j, p j ∈ (B R).region) (1280*w) := by
  have hh := Few.two (P := fun j i =>
    active f w i ∧ p j ∈ (B i).region ∧ Near w (label B i) (label B T))
    (fun j => r.density (p j) (label B T))
  refine hh.mono ?_ (by omega)
  rintro i ⟨hl,hn,j,hj⟩
  exact ⟨j,hl,hj,hn⟩

theorem side_bound (r : Ready B D w f) (T : ι) (d : Bool) :
    Few (fun R => active f w R ∧ Near w (label B R) (label B T) ∧
      Spans d (B R) (B T) ∧ ¬Cross d (B R) (B T)) (1280*w) := by
  refine (two_points r (T := T)
    (fun j => make d (axis d (B T).lo) (tip (!d) (B T) j))).mono ?_ le_rfl
  rintro R ⟨hl,hn,⟨hw,z,hr,ht⟩,hno⟩
  obtain ⟨j,hj⟩ := endpoints ht hr (fun e => hno ⟨hw,e⟩)
  exact ⟨hl,hn,j,mm.mpr ⟨hw.inc (coord (B T).low d),hj⟩⟩

def Raise (B : ι → Box) (f : ι → Slot) (w : ℕ) (d : Bool) (T R : ι) : Prop :=
  active f w R ∧ Near w (label B R) (label B T) ∧ Cross d (B R) (B T) ∧
    7000 ≤ price f (Bill B f w d R)

theorem multiplicity (r : Ready B D w f)
    (thin : ∀ i j, (B i).region ⊆ (B j).region → (B j).region ⊆ (B i).region)
    {d : Bool} {T : ι} {S : Finset ι} (hS : ∀ R ∈ S, Raise B f w d T R) (u : ι) :
    #{R ∈ S | Bill B f w d R u} ≤ 1280*w := by
  apply two_points r (T := T) (fun j => make d (axis d (B T).lo) (tip (!d) (B u) j))
  intro R hr
  obtain ⟨h1,h2⟩ := mem_filter.mp hr
  obtain ⟨hl,hn,hc,_⟩ := hS R h1
  obtain ⟨j,hj⟩ := h2.2.1.1.onTip (thin R u)
  exact ⟨hl,hn,j,mm.mpr ⟨hc.1.inc (coord (B T).low d),hj⟩⟩

/-- Only boundedly many boxes crossing a target may be advanced on account
of prior larger-scale sources. Charge this decision back to those sources. -/
theorem raise_bound (r : Ready B D w f)
    (thin : ∀ i j, (B i).region ⊆ (B j).region → (B j).region ⊆ (B i).region)
    {T : ι} (hT : active f w T) (d : Bool) :
    Few (Raise B f w d T) (2560*w) := by
  intro S hS
  have ht := cumulative r hT d (P := Broad B f w d T) (fun _ h => h)
  have le : (#S : ℝ) * 7000 ≤ (↑(1280*w) : ℝ) * 14000 := by
    calc
      _ = ∑ _ ∈ S, (7000 : ℝ) := by simp
      _ ≤ ∑ R ∈ S, price f (Bill B f w d R) :=
        sum_le_sum (fun R hR => (hS R hR).2.2.2)
      _ ≤ (↑(1280*w) : ℝ) * price f (Broad B f w d T) := by
        unfold price
        rw [sum_comm, mul_sum]
        refine sum_le_sum (fun i _ => ?_)
        by_cases hu : Broad B f w d T i
        · rw [if_pos hu]
          exact const_sum S (P := fun R => Bill B f w d R i)
            (multiplicity r thin hS i) _ (by positivity)
        rw [if_neg hu,mul_zero]
        refine le_of_eq (sum_eq_zero (fun R hr => ?_))
        obtain ⟨_,hn,hc,_⟩ := hS R hr
        exact if_neg (fun h => hu (inherit_bill h hn hc))
      _ ≤ _ := mul_le_mul_of_nonneg_left ht (by positivity)
  push_cast at le
  have : (#S : ℝ) ≤ 2560 * (w : ℝ) := by linarith
  exact_mod_cast this

end Stop

end

section

namespace Stop

structure Step (B : ι → Box) (w : ℕ) (f g : ι → Slot) : Prop where
  fixed : ∀ i, 0 < (f i).size → g i = f i
  change : ∀ i, (f i).size = 0 → (g i).size = 0 ∨ (g i).size = w
  kept : ∀ i, (g i).size = 0 → 1 < w ∧
    (∀ p, ¬ Dense B (active f w) w i p) ∧
    (∀ d, price f (Bill B f w d i) ≤ 7000)
  short : ∀ T, active f w T → ∀ d, Few (NearAt B g w d T) (7000*w)

def ChooseStep : Prop :=
  ∀ {ι : Type} [Fintype ι] (B : ι → Box) (D w : ℕ) (f : ι → Slot),
    (∀ i j, (B i).region ⊆ (B j).region → (B j).region ⊆ (B i).region) →
    Ready B D w f → ∃ g, Step B w f g

def Transfer : Prop :=
  ∀ {ι : Type} [Fintype ι] (B : ι → Box) (D w : ℕ) (f g : ι → Slot),
    Ready B D w f → Step B w f g →
      (∀ u, w = 16*u → Ready B D u g) ∧
      (w = 1 → (∀ i, (g i).size ≤ D) ∧ Charges B g)

def Assign : Prop :=
  ∀ {ι : Type} [Fintype ι] (B : ι → Box) (D : ℕ), 0 < D →
    (∀ i j, (B i).region ⊆ (B j).region → (B j).region ⊆ (B i).region) →
    (∀ p : Pt, #{i | p ∈ (B i).region} ≤ D) →
    ∃ f : ι → Slot, (∀ i, (f i).size ≤ D) ∧ Charges B f

end Stop

end

section

namespace Stop

/-- Finalize a dense rectangle with a witness, or use a direction whose
prior charges reach the threshold. The unit scale always stops. -/
theorem chooseSlot {B : ι → Box} {D w : ℕ} {f : ι → Slot}
    (r : Ready B D w f) (i : ι) :
    ∃ a : Slot, (0 < (f i).size → a = f i) ∧
      ((f i).size = 0 → a.size = 0 ∨ a.size = w) ∧
      (a.size = 0 → 1 < w ∧ (∀ p, ¬ Dense B (active f w) w i p) ∧
        ∀ d, price f (Bill B f w d i) ≤ 7000) ∧
      (a.size = w → active f w i ∧
        (w = 1 ∨ (a.sign = true ∧ a.marked = true ∧
           ∃ p, Dense B (active f w) w i p ∧ a.y = p.2) ∨
          7000 ≤ price f (Bill B f w a.sign i))) := by
  have hw := r.grid.pos
  by_cases h0 : (f i).size = 0
  · have old : ∀ a, 0 < (f i).size → a = f i := fun _ h => False.elim (h.ne' h0)
    have ac : active f w i := by unfold active; omega
    have fresh : ∀ a : Slot, a.size = w → a.size = 0 →
        1 < w ∧ (∀ p, ¬ Dense B (active f w) w i p) ∧
        ∀ d, price f (Bill B f w d i) ≤ 7000 :=
      fun _ h h' => False.elim (hw.ne' (h.symm.trans h'))
    by_cases unit : w = 1
    · exact ⟨⟨w,true,false,0⟩, old _, fun _ => Or.inr rfl, fresh _ rfl,
        fun _ => ⟨ac, Or.inl unit⟩⟩
    by_cases dense : ∃ p, Dense B (active f w) w i p
    · obtain ⟨p,hp⟩ := dense
      exact ⟨⟨w,true,true,p.2⟩, old _, fun _ => Or.inr rfl, fresh _ rfl,
        fun _ => ⟨ac, Or.inr (Or.inl ⟨rfl,rfl,p,hp,rfl⟩)⟩⟩
    by_cases high : ∃ d, 7000 ≤ price f (Bill B f w d i)
    · obtain ⟨d,hd⟩ := high
      exact ⟨⟨w,d,false,0⟩, old _, fun _ => Or.inr rfl, fresh _ rfl,
        fun _ => ⟨ac, Or.inr (Or.inr hd)⟩⟩
    exact ⟨f i, old _, fun _ => Or.inl h0, fun _ =>
      ⟨by omega, fun p hp => dense ⟨p,hp⟩, fun d => (lt_of_not_ge (fun h => high ⟨d,h⟩)).le⟩,
      fun h => False.elim (by omega)⟩
  · have large := ((r.gap i).resolve_left h0).2
    exact ⟨f i, fun _ => rfl, fun h => False.elim (h0 h), fun h => False.elim (h0 h),
      fun h => False.elim (by omega)⟩

/-- Bound same-scale sources by partitioning into non-crossing, marked
and raised rectangles. At the unit scale no nearby crossing is possible. -/
theorem chooseStep (hm : MarkedBound) : ChooseStep := by
  intro ι _ B D w f thin r
  choose g hf hc hk hs using chooseSlot r
  refine ⟨g, hf, hc, hk, ?_⟩
  intro T ht d
  have h₁ := side_bound r T d
  have h₂ := hm B (active f w) w r.grid r.density T
  have h₃ := raise_bound r thin ht d
  refine (h₁.join (h₂.join h₃)).mono ?_ (by omega)
  rintro i ⟨hi,hn,hl,hc'⟩
  obtain ⟨ha,hw⟩ := hs i hi
  by_cases cr : Cross d (B i) (B T)
  · right
    have hd := hc' cr
    rcases hw with unit | ⟨sign,marked,p,hp,eq⟩ | high
    · unfold Near at hn
      cases d
      · have := label_strict B (i := i) (j := T) ⟨cr.2,cr.1⟩
        omega
      · have := label_strict B cr
        omega
    · have de : d = true := hd.symm.trans sign
      rw [de] at cr hl
      left
      refine ⟨ha,hn,cr,p,hp,?_⟩
      rw [← eq]
      exact hl.2 rfl marked
    · right
      rw [hd] at high
      exact ⟨ha,hn,cr,high⟩
  · exact Or.inl ⟨ha,hn,hl.1,cr⟩

end Stop

end

section

namespace Stop

variable {B : ι → Box} {D w : ℕ} {f g : ι → Slot}

/-- New assignments use precisely the current scale. -/
theorem Step.postGap (s : Step B w f g) (r : Ready B D w f) (i : ι) :
    (g i).size = 0 ∨ (Grid (g i).size ∧ w ≤ (g i).size) := by
  have hw := r.grid.pos
  rcases r.gap i with hz | ⟨hg,hi⟩
  · rcases s.change i hz with he | he
    · exact .inl he
    · rw [he]; exact .inr ⟨r.grid,le_rfl⟩
  · rw [s.fixed i (by omega)]
    exact .inr ⟨hg,by omega⟩

theorem Step.postCap (s : Step B w f g) (r : Ready B D w f) (i : ι) :
    (g i).size ≤ D := by
  by_cases hz : (f i).size = 0
  · have := s.change i hz
    have := r.cap
    omega
  rw [s.fixed i (Nat.pos_of_ne_zero hz)]
  exact r.size i

theorem Step.wasActive (s : Step B w f g) {u v : ℕ} (hu : u ≤ v) {i : ι}
    (hi : active g u i) : active f v i := by
  unfold active at *
  by_cases hz : (f i).size = 0
  · exact hz.le.trans (Nat.zero_le _)
  rw [s.fixed i (Nat.pos_of_ne_zero hz)] at hi
  exact hi.trans hu

theorem Step.postLocal (s : Step B w f g) {v : ℕ} (hl : Local B (active f v) v) :
    Local B (active g v) v :=
  fun p t => (hl p t).mono (fun _ hi => ⟨s.wasActive le_rfl hi.1,hi.2⟩) le_rfl

/-- The larger-scale bill for any current or earlier target is unchanged.
Each summand is either for a fixed slot, or is zero both before and after. -/
theorem Step.priceEq (s : Step B w f g) {v : ℕ} (hw : 0 < w) (hv : w ≤ v) (T : ι)
    (d : Bool) : price g (Bill B g v d T) = price f (Bill B f v d T) := by
  refine sum_congr rfl ?_
  intro i _
  by_cases hz : (f i).size = 0
  · have := s.change i hz
    have h₁ : ¬Bill B g v d T i := fun hi => by have := hi.1; omega
    have h₂ : ¬Bill B f v d T i := fun hi => by have := hi.1; omega
    rw [if_neg h₁,if_neg h₂]
  unfold Bill
  rw [s.fixed i (Nat.pos_of_ne_zero hz)]

theorem Step.oldNear (s : Step B w f g) {v : ℕ} (hv : w < v) {T i : ι} {d : Bool}
    (hn : NearAt B g v d T i) : NearAt B f v d T i := by
  have hp : 0 < (f i).size := by
    by_contra! h
    have := s.change i (by omega)
    have := hn.1
    omega
  unfold NearAt at hn
  rwa [s.fixed i hp] at hn

/-- A newly assigned target inherits its bounds at the current scale.
Earlier targets keep all estimates, even after adding the new slots. -/
theorem Step.postSettled (s : Step B w f g) (r : Ready B D w f) (T : ι)
    (hp : 0 < (g T).size) : Settled B g T := by
  have hw := r.grid.pos
  unfold Settled
  rcases r.gap T with hz | ⟨_,ht⟩
  · have activeT : active f w T := hz.le.trans (Nat.zero_le _)
    rw [(s.change T hz).resolve_left hp.ne']
    refine ⟨s.postLocal r.density, fun d => ⟨s.short T activeT d, ?_⟩⟩
    rw [s.priceEq hw le_rfl]
    exact cumulative r activeT d (fun _ hi => bill_broad hi)
  · have old := r.settled T (by omega)
    rw [s.fixed T (by omega)]
    refine ⟨s.postLocal old.1, fun d => ⟨?_,?_⟩⟩
    · exact ((old.2 d).1).mono (fun _ hi => s.oldNear (by omega) hi) le_rfl
    · rw [s.priceEq hw (by omega)]
      exact (old.2 d).2

theorem gridDown {u : ℕ} (h : Grid (16*u)) : Grid u := by
  obtain ⟨m,hm⟩ := h
  cases m with
  | zero => rw [pow_zero] at hm; omega
  | succ m =>
    rw [pow_succ'] at hm
    exact ⟨m, Nat.eq_of_mul_eq_mul_left (by decide : 0 < 16) hm⟩

theorem transfer (hs : SurvivorDepth) : Transfer := by
  intro ι inst B D w f g r s
  constructor
  · intro u hu
    subst w
    have gu := gridDown r.grid
    have hu := gu.pos
    have live : ∀ i, active g u i → active f (16*u) i :=
      fun _ hi => s.wasActive (by omega) hi
    have zero : ∀ i, active g u i → (g i).size = 0 := by
      intro i hi
      unfold active at hi
      exact (s.postGap r i).resolve_right fun he => by have := he.2; omega
    refine ⟨gu, by have := r.cap; omega, s.postCap r, s.postGap r, s.postSettled r,
      hs B (active f (16*u)) (active g u) u hu live ?_, ?_, ?_⟩
    · exact fun i hi => (s.kept i (zero i hi)).2.1
    · exact fun i hi => s.short i (live i hi)
    · intro i hi d
      rw [s.priceEq r.grid.pos le_rfl]
      exact (s.kept i (zero i hi)).2.2 d
  · intro hw
    have pos : ∀ i, 0 < (g i).size := by
      intro i
      exact Nat.pos_of_ne_zero fun hz => by have := (s.kept i hz).1; omega
    have grids : ∀ i, Grid (g i).size :=
      fun i => ((s.postGap r i).resolve_left (pos i).ne').1
    exact ⟨s.postCap r, pos, fun i j h => spaced (grids i) (grids j) h,
      fun i => s.postSettled r i (pos i)⟩

end Stop

end

section

namespace Stop

/-- Start at the greatest grid scale below or equal to D. The global
depth bound then implies the first local bound. All slots are empty. -/
theorem initialize_slots (B : ι → Box) {D : ℕ} (hd : 0 < D)
    (depth : ∀ p : Pt, #{i | p ∈ (B i).region} ≤ D) :
    ∃ f, Ready B D (16^Nat.log 16 D) f := by
  let w := 16^Nat.log 16 D
  have hw : Grid w := ⟨_,rfl⟩
  have hp := hw.pos
  have hD : D < 16*w := by
    simpa only [pow_succ', w] using Nat.lt_pow_succ_log_self (b := 16) (by decide) D
  let f : ι → Slot := fun _ => ⟨0,true,false,0⟩
  refine ⟨f,hw,Nat.pow_log_le_self _ hd.ne',fun _ => Nat.zero_le _,fun _ => .inl rfl,
    fun i hi => False.elim ((Nat.lt_irrefl 0) hi),?_,?_,?_⟩
  · intro p t S hS
    refine (card_le_card ?_).trans ((depth p).trans (show D ≤ 640*w by omega))
    exact fun i hi => mem_filter.mpr ⟨mem_univ _,(hS i hi).2.1⟩
  · intro T _ d
    refine Few.none fun i h => ?_
    have : 0 = 16*w := h.1
    omega
  · intro T _ d
    simp [price,f]

/-- Each step either finishes the assignment or reduces the grid exponent. -/
theorem assign (hc : ChooseStep) (ht : Transfer) : Assign := by
  intro ι _ B D hd thin depth
  obtain ⟨f,hf⟩ := initialize_slots B hd depth
  suffices aux : ∀ k (f : ι → Slot), Ready B D (16^k) f →
      ∃ g, (∀ i, (g i).size ≤ D) ∧ Charges B g from aux _ f hf
  intro k
  induction k with
  | zero =>
    intro f r
    obtain ⟨g,hg⟩ := hc B D _ f thin r
    exact ⟨g,(ht B D _ f g r hg).2 (pow_zero _)⟩
  | succ k ih =>
    intro f r
    obtain ⟨g,hg⟩ := hc B D _ f thin r
    exact ih g ((ht B D _ f g r hg).1 _ (pow_succ' _ _))

end Stop

end
end Pierce

theorem rectangleEnergy (ha : Pierce.Stop.Assign) : Energy := by
  intro ι _ B D hd ht hp
  obtain ⟨f, hf, hc⟩ := ha B D hd ht hp
  exact profileBound B (Pierce.label B) (fun i => (f i).size) (fun i => (f i).sign)
    D hd (Pierce.label_depth B hp) hc.1 hf hc.2.1 (Pierce.costBound B f ht hc)

theorem net_bound : Nets := by
  have ha : Pierce.Stop.Assign := Pierce.Stop.assign (Pierce.Stop.chooseStep Pierce.markedBound)
    (Pierce.Stop.transfer Pierce.survivorDepth)
  exact netOfRounding
    (rounding (countSamples encodeBundles) (economize (packFromEnergy (rectangleEnergy ha))))

theorem solution :
    ∃ C : ℝ, ∀ k : ℕ, 0 < k → ∀ A : Finset (ℝ × ℝ),
      ∃ A', #A' ≤ C * #A / k ∧ HitsRichRectangles k A A' := by
  refine ⟨480, fun k hk A => ?_⟩
  obtain ⟨P, hp, h⟩ := net_bound A k hk
  exact ⟨P, (le_div_iff₀ (by exact_mod_cast hk : (0 : ℝ) < k)).mpr
    (by exact_mod_cast hp), h⟩

end
end OpenProblemsAttempt
