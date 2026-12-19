import FormalConjectures.GreensOpenProblems.«85»

/-!
# A recursive grid proof for Carbery's rectangle problem

This is an alternative formalization of Vjekoslav Kovač's finite-field
construction (Nontrivial bounds for Carbery's rectangle problem,
https://hexagonmath.org/2611.01444v1, Section 3). See also the independent
formal verification linked at PALOMAR-2026-12-10-000001.

We vary the characteristic p. A round uses one quadratic extension for each
unoccupied element of the current field. At subsequent steps of the same round
we reserve its whole coset under the projection. Two marker coordinates cost
a factor p² in density, and save a factor p in the area bound. We carry the
orders, forbidden rectangles and available cosets as induction invariants,
with no global indexing of the field tower or its digit blocks.
-/

open MeasureTheory Set

namespace OpenProblemsAttempt

noncomputable section

abbrev size (K : Type) [Fintype K] : ℝ := Fintype.card K

theorem size_pos (K : Type) [Fintype K] [Nonempty K] : 0 < size K := by
  exact_mod_cast Fintype.card_pos

structure Label (K : Type) [Fintype K] where
  loc : K → ℝ
  lo : ∀ x, 0 ≤ loc x
  hi : ∀ x, loc x + 1 ≤ size K
  sep : ∀ x y, x ≠ y → 1 ≤ |loc x - loc y|

variable {K : Type} [Field K] [Fintype K]

def Label.span (L : Label K) (x y : K) : ℝ := |L.loc x - L.loc y| + 1

omit [Field K] in
theorem Label.one_le (L : Label K) (x y : K) : 1 ≤ L.span x y :=
  le_add_of_nonneg_left (abs_nonneg _)

omit [Field K] in
theorem Label.le (L : Label K) (x y : K) : L.span x y ≤ size K := by
  unfold Label.span
  have h := L.lo x
  have h' := L.lo y
  have g := L.hi x
  have g' := L.hi y
  rw [← le_sub_iff_add_le, abs_le]
  constructor <;> linarith

theorem combine_sep {u v w t q : ℝ} (hq : 0 < q)
    (hw : |w-t| + 1 ≤ q) (hu : 1 ≤ |u-v|) :
    1 ≤ |(q*u+w) - (q*v+t)| := by
  have h := mul_le_mul_of_nonneg_left hu hq.le
  rw [← abs_of_pos hq] at h
  rw [← abs_mul, abs_of_pos hq, mul_one] at h
  have h' := abs_add_le ((q*u+w) - (q*v+t)) (-(w-t))
  rw [show (q*u+w) - (q*v+t) + -(w-t) = q*(u-v) by ring, abs_neg] at h'
  linarith

variable {p : ℕ} [Fact p.Prime]

/-- The residual r labels the condition b+d−ac=r at a+c=x. -/
def shadow (M : K → K → Prop) : Finset K := by
  classical
  exact Finset.univ.filter fun t => ∃ x r, M x r ∧ t = x + r

theorem shadow_mem (M : K → K → Prop) (t : K) :
    t ∈ shadow M ↔ ∃ x r, M x r ∧ t = x + r := by
  classical
  simp [shadow]

structure Grid (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [Fintype K] where
  odd : (2 : K) ≠ 0
  major : Label K
  minor : Label K
  tag : K →+ ZMod p
  head : K →+ ZMod p
  near : ∀ x y, head x = head y → (p : ℝ) * major.span x y ≤ size K
  W : Finset K
  mass : (p : ℝ)^2 * W.card = size K
  marks : ∀ w ∈ W, head w = 0 ∧ tag w = 1
  M : K → K → Prop
  base : ∀ x r, M x r → M x 0
  corner : ∀ x y z w r s t u, M x r → M y s → M z t → M w u →
    x + w = y + z → (x-y)*(x-z) = s+t-r-u → x = y ∨ x = z
  narrow : ∀ x y r s t u a b c d, M x r → M x s → M y t → M y u →
    a-b = x-y → c-d = r-s → c-d = t-u →
      (p : ℝ) * major.span a b * minor.span c d ≤ size K

/-- T consists of high coordinates added during a round.
Representatives in R are still free. -/
structure Round (A : Grid p K) where
  T : AddSubgroup K
  R : Finset K
  free : ∀ x ∈ R, ∀ z ∈ shadow A.M, z - x ∉ T
  apart : ∀ x ∈ R, ∀ y ∈ R, x - y ∈ T → x = y
  line : ∀ x y r s z, A.M x r → A.M y s →
    x-y ∈ T → x ≠ y → (x-y)*(z-x) = r-s → z ∈ shadow A.M

theorem nonsq (hn : (2 : K) ≠ 0) :
    ∃ d : K, Fact (∀ r : K, r^2 ≠ d + 0 * r) := by
  have ho : ringChar K ≠ 2 := by
    intro he
    have h := ringChar.Nat.cast_ringChar (R := K)
    rw [he] at h
    exact hn (by simpa using h)
  obtain ⟨d,hd⟩ := FiniteField.exists_nonsquare ho
  exact ⟨d, ⟨fun r h => hd ⟨r, by simpa [pow_two] using h.symm⟩⟩⟩

section Extension

variable {δ : K} [Fact (∀ r : K, r^2 ≠ δ + 0 * r)]

abbrev Ext (δ : K) := QuadraticAlgebra K δ 0

local instance quadFinite (δ : K) : Fintype (Ext δ) :=
  Fintype.ofEquiv (K × K) (QuadraticAlgebra.equivProd δ 0).symm

theorem size_ext (δ : K) : size (Ext δ) = size K * size K := by
  simp [size, Fintype.card_congr (QuadraticAlgebra.equivProd δ 0), Ext]

def realPart (δ : K) : Ext δ →+ K where
  toFun z := z.re
  map_zero' := rfl
  map_add' _ _ := rfl

def imagPart (δ : K) : Ext δ →+ K where
  toFun z := z.im
  map_zero' := rfl
  map_add' _ _ := rfl

omit [Fintype K] in
theorem odd_ext (δ : K) (ho : (2 : K) ≠ 0) : (2 : Ext δ) ≠ 0 := by
  intro he
  have h := congrArg QuadraticAlgebra.re he
  rw [one_add_one_eq_two.symm] at h
  change (1 : K) + 1 = 0 at h
  exact ho (one_add_one_eq_two.symm.trans h)

def joined (L : Label K) (f g : Ext δ → K)
    (inj : ∀ x y, f x = f y → g x = g y → x = y) : Label (Ext δ) where
  loc x := size K * L.loc (f x) + L.loc (g x)
  lo x := add_nonneg (mul_nonneg (size_pos K).le (L.lo _)) (L.lo _)
  hi x := by
    rw [size_ext, add_assoc]
    have h := mul_le_mul_of_nonneg_left (L.hi (f x)) (size_pos K).le
    linarith [L.hi (g x)]
  sep x y h := by
    by_cases e : f x = f y
    · rw [e, add_sub_add_left_eq_sub]
      exact L.sep _ _ fun gxy => h (inj x y e gxy)
    · exact combine_sep (size_pos K) (L.le _ _) (L.sep _ _ e)

def top (δ : K) (L : Label K) : Label (Ext δ) :=
  joined L (·.im) (·.re) (fun _ _ h h' => QuadraticAlgebra.ext h' h)

def bot (δ : K) (L : Label K) : Label (Ext δ) :=
  joined L (·.re) (·.im) (fun _ _ h h' => QuadraticAlgebra.ext h h')

omit [Fact (∀ r : K, r^2 ≠ δ + 0 * r)] in
theorem joined_span (L : Label K) (f g : Ext δ → K) (inj)
    (a b : Ext δ) :
    (joined L f g inj).span a b ≤ size K * L.span (f a) (f b) := by
  change |(size K * L.loc (f a) + L.loc (g a)) - (size K * L.loc (f b) + L.loc (g b))| + 1 ≤ _
  rw [show (size K * L.loc (f a) + L.loc (g a)) - (size K * L.loc (f b) + L.loc (g b)) =
    size K * (L.loc (f a) - L.loc (f b)) + (L.loc (g a) - L.loc (g b)) by ring]
  have h := abs_add_le (size K * (L.loc (f a) - L.loc (f b))) (L.loc (g a) - L.loc (g b))
  rw [abs_mul, abs_of_pos (size_pos K)] at h
  unfold Label.span
  have w := L.le (g a) (g b)
  unfold Label.span at w
  linarith

variable {A : Grid p K}

def Old (A : Grid p K) (x r : Ext δ) : Prop := x.im = 0 ∧ A.M x.re r.re

def Fresh (B : Round A) (i : K) (x r : Ext δ) : Prop :=
  x.re - i ∈ B.T ∧ x.im ∈ A.W ∧ r = 0

def expand (B : Round A) (i : K) (x r : Ext δ) := Old A x r ∨ Fresh B i x r

omit [Fact (∀ r : K, r^2 ≠ δ + 0 * r)] in
theorem classes {B : Round A} {i : K} {x r : Ext δ} (h : expand B i x r) :
    (Old A x r ∧ A.tag x.im = 0) ∨ (Fresh B i x r ∧ A.tag x.im = 1) := by
  rcases h with h|h
  · exact Or.inl ⟨h, by rw [h.1,map_zero]⟩
  · exact Or.inr ⟨h, (A.marks _ h.2.1).2⟩

omit [Fact (∀ r : K, r^2 ≠ δ + 0 * r)] in
theorem constant_head {B : Round A} {i : K} {x r : Ext δ} (h : expand B i x r) :
    A.head x.im = 0 := by
  rcases h with h|h
  · rw [h.1, map_zero]
  · exact (A.marks _ h.2.1).1

theorem earlier (B : Round A) (i : K) (z : Ext δ)
    (hz : z.re ∈ shadow A.M) : z ∈ shadow (expand B i) := by
  obtain ⟨x,r,h,e⟩ := (shadow_mem _ _).mp hz
  exact (shadow_mem _ _).mpr ⟨⟨x,0⟩, ⟨r,z.im⟩, Or.inl ⟨rfl,h⟩,
    QuadraticAlgebra.ext e (zero_add _).symm⟩

omit [Fact (∀ r : K, r^2 ≠ δ + 0 * r)] in
theorem old_line {B : Round A} {x y r s z : Ext δ}
    (hx : Old A x r) (hy : Old A y s)
    (ht : x.re - y.re ∈ B.T) (hne : x ≠ y)
    (he : (x-y)*(z-x) = r-s) :
    z.re ∈ shadow A.M := by
  have h := congrArg QuadraticAlgebra.re he
  have hh : x.re ≠ y.re :=
    fun h' => hne (QuadraticAlgebra.ext h' (hx.1.trans hy.1.symm))
  apply B.line _ _ _ _ _ hx.2 hy.2 ht hh
  simpa [hx.1,hy.1] using h

theorem mixed {B : Round A} {i : K} (hi : i ∈ B.R) {x y z w r s t u : Ext δ}
    (hx : Fresh B i x r) (hy : Fresh B i y s) (hz : Old A z t) (hw : Old A w u)
    (he : x+w=y+z) (he' : (x-y)*(x-z) = s+t-r-u) :
    x = y := by
  by_contra h
  have hdiff : z-w=x-y := by linear_combination -he
  have ht : z.re - w.re ∈ B.T := by
    have e := congrArg QuadraticAlgebra.re hdiff
    simp only [QuadraticAlgebra.re_sub] at e
    rw [e,show x.re-y.re=(x.re-i)-(y.re-i) by ring]
    exact B.T.sub_mem hx.1 hy.1
  have hne : z ≠ w := fun hzw => h (sub_eq_zero.mp (hdiff.symm.trans (sub_eq_zero.mpr hzw)))
  have hnew : (z-w)*(x-z) = t-u := by
    rw [hdiff,he',hx.2.2,hy.2.2]
    ring
  exact B.free i hi _ (old_line (B := B) hz hw ht hne hnew) hx.1

theorem corner_ext (B : Round A) {i : K} (hi : i ∈ B.R) (hp : (2 : ZMod p) ≠ 0)
    (x y z w r s t u : Ext δ)
    (hx : expand B i x r) (hy : expand B i y s)
    (hz : expand B i z t) (hw : expand B i w u)
    (he : x+w=y+z) (he' : (x-y)*(x-z) = s+t-r-u) : x = y ∨ x = z := by
  have ht := congrArg (fun a : Ext δ => A.tag a.im) he
  simp only [QuadraticAlgebra.im_add,map_add] at ht
  have hf : (z-w)*(z-x) = u+r-t-s := by
    rw [show z-w=x-y by linear_combination -he]
    linear_combination -he'
  have hg : (y-x)*(y-w) = r+u-s-t := by
    rw [show y-w=x-z by linear_combination -he]
    linear_combination -he'
  have hp1 : (2 : ZMod p) ≠ 1 := by
    rw [← one_add_one_eq_two]
    intro h
    exact one_ne_zero (add_left_cancel (show (1 : ZMod p) + 1 = 1 + 0 by rw [h,add_zero]))
  rcases classes hx with ⟨hx,tx⟩|⟨hx,tx⟩ <;>
    rcases classes hy with ⟨hy,ty⟩|⟨hy,ty⟩ <;>
    rcases classes hz with ⟨hz,tz⟩|⟨hz,tz⟩ <;>
    rcases classes hw with ⟨hw,tw⟩|⟨hw,tw⟩
  all_goals rw [tx,ty,tz,tw] at ht
  all_goals norm_num [hp,hp.symm,hp1,hp1.symm] at ht
  · have e := congrArg QuadraticAlgebra.re he
    have f := congrArg QuadraticAlgebra.re he'
    simp [hx.1,hy.1,hz.1] at f
    rcases A.corner _ _ _ _ _ _ _ _ hx.2 hy.2 hz.2 hw.2 e f with h|h
    · exact Or.inl (QuadraticAlgebra.ext h (hx.1.trans hy.1.symm))
    · exact Or.inr (QuadraticAlgebra.ext h (hx.1.trans hz.1.symm))
  · have h := mixed hi hz hw hx hy (by linear_combination -he) hf
    exact Or.inl (by linear_combination he + h)
  · have h := mixed hi hy hw hx hz (by linear_combination -he) (by linear_combination hg)
    exact Or.inr (by linear_combination he + h)
  · exact Or.inr (mixed hi hx hz hy hw (by linear_combination he)
      (by linear_combination he'))
  · exact Or.inl (mixed hi hx hy hz hw he he')
  · rw [hx.2.2,hy.2.2,hz.2.2,hw.2.2] at he'
    simpa [mul_eq_zero,sub_eq_zero] using he'

omit [Fact (∀ r : K, r^2 ≠ δ + 0 * r)] in
theorem scaled_near (A : Grid p K) (a b : Ext δ) (h : A.head a.im = A.head b.im) :
    (p : ℝ) * (top δ A.major).span a b ≤ size (Ext δ) := by
  rw [size_ext]
  unfold top
  refine le_trans (mul_le_mul_of_nonneg_left (joined_span _ _ _ _ _ _) (Nat.cast_nonneg _)) ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (A.near _ _ h) (size_pos K).le

omit [Fact (∀ r : K, r^2 ≠ δ + 0 * r)] in
theorem pair_class {B : Round A} {i : K} {x r s : Ext δ}
    (hr : expand B i x r) (hs : expand B i x s) :
    (Old A x r ∧ Old A x s) ∨ r = s := by
  rcases classes hr with ⟨hr,ht⟩|⟨hr,ht⟩ <;> rcases classes hs with ⟨hs,hu⟩|⟨hs,hu⟩
  · exact Or.inl ⟨hr,hs⟩
  · exact (zero_ne_one (ht.symm.trans hu)).elim
  · exact (one_ne_zero (ht.symm.trans hu)).elim
  · exact Or.inr (hr.2.2.trans hs.2.2.symm)

omit [Fact (∀ r : K, r^2 ≠ δ + 0 * r)] in
theorem narrow_ext (B : Round A) (i : K) (x y r s t u a b c d : Ext δ)
    (hr : expand B i x r) (hs : expand B i x s)
    (ht : expand B i y t) (hu : expand B i y u)
    (hab : a-b=x-y) (hc : c-d=r-s) (hd : c-d=t-u) :
    (p : ℝ) * (top δ A.major).span a b * (bot δ A.minor).span c d ≤ size (Ext δ) := by
  have hc0 (h : c = d) :
      (p : ℝ) * (top δ A.major).span a b * (bot δ A.minor).span c d ≤ size (Ext δ) := by
    have he := congrArg (fun z : Ext δ => A.head z.im) hab
    simp only [QuadraticAlgebra.im_sub, map_sub, constant_head hr, constant_head ht,
      sub_self,sub_eq_zero] at he
    subst d
    rw [show (bot δ A.minor).span c c = 1 by simp [Label.span],mul_one]
    exact scaled_near _ _ _ he
  rcases pair_class hr hs with ⟨hr,hs⟩|h
  · rcases pair_class ht hu with ⟨ht,hu⟩|h
    · have he := congrArg QuadraticAlgebra.im hab
      simp only [QuadraticAlgebra.im_sub,hr.1,ht.1,sub_self,sub_eq_zero] at he
      have hw : (top δ A.major).span a b = A.major.span a.re b.re := by
        change |size K * A.major.loc a.im + A.major.loc a.re -
          (size K * A.major.loc b.im + A.major.loc b.re)| + 1 = _
        rw [he,add_sub_add_left_eq_sub]
        rfl
      have hold := A.narrow _ _ _ _ _ _ a.re b.re c.re d.re hr.2 hs.2 ht.2 hu.2
        (congrArg QuadraticAlgebra.re hab) (congrArg QuadraticAlgebra.re hc)
        (congrArg QuadraticAlgebra.re hd)
      rw [hw,size_ext]
      unfold bot
      refine le_trans (mul_le_mul_of_nonneg_left (joined_span _ _ _ _ _ _)
        (mul_nonneg (Nat.cast_nonneg _) (zero_le_one.trans (Label.one_le ..)))) ?_
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left hold (size_pos K).le
    · exact hc0 (sub_eq_zero.mp (hd.trans (sub_eq_zero.mpr h)))
  · exact hc0 (sub_eq_zero.mp (hc.trans (sub_eq_zero.mpr h)))

def strip (δ : K) (U V : Finset K) : Finset (Ext δ) :=
  (U ×ˢ V).map (QuadraticAlgebra.equivProd δ 0).symm.toEmbedding

omit [Fintype K] [Fact (∀ r : K, r^2 ≠ δ + 0 * r)] in
theorem mem_strip (U V : Finset K) (z : Ext δ) :
    z ∈ strip δ U V ↔ z.re ∈ U ∧ z.im ∈ V := by
  classical
  constructor
  · intro hz
    obtain ⟨⟨x,y⟩,h,rfl⟩ := Finset.mem_map.mp hz
    exact Finset.mem_product.mp h
  · intro h
    exact Finset.mem_map.mpr ⟨(z.re,z.im),Finset.mem_product.mpr h,rfl⟩

omit [Fintype K] in
theorem card_strip (δ : K) (U V : Finset K) :
    (strip δ U V).card = U.card * V.card := by
  rw [strip,Finset.card_map,Finset.card_product]

theorem center {x r : K} (hr : A.M x r) : x ∈ shadow A.M :=
  (shadow_mem _ _).mpr ⟨x,0,A.base _ _ hr,(add_zero _).symm⟩

def cells (T : AddSubgroup K) : Finset K := by
  classical
  exact Finset.univ.filter (· ∈ T)

theorem cells_mem {T : AddSubgroup K} {x : K} : x ∈ cells T ↔ x ∈ T := by
  classical
  simp [cells]

def groupFiber (T : AddSubgroup K) (i : K) : Finset K :=
  (cells T).map (Equiv.addRight i).toEmbedding

theorem groupFiber_mem {T : AddSubgroup K} {x i : K} :
    x ∈ groupFiber T i ↔ x-i ∈ T := by
  constructor
  · intro hx
    obtain ⟨y,h,rfl⟩ := Finset.mem_map.mp hx
    change y+i-i ∈ T
    simpa using cells_mem.mp h
  · intro h
    exact Finset.mem_map.mpr ⟨x-i, cells_mem.mpr h, sub_add_cancel x i⟩

def liftGroup (δ : K) (T : AddSubgroup K) : AddSubgroup (Ext δ) :=
  T.comap (realPart δ)

theorem lifted_cells (δ : K) [Fact (∀ r : K, r^2 ≠ δ + 0 * r)] (T : AddSubgroup K) :
    cells (liftGroup δ T) = strip δ (cells T) Finset.univ := by
  ext z
  rw [cells_mem,mem_strip,cells_mem,and_iff_left (Finset.mem_univ _)]
  rfl

def keep (δ : K) (R : Finset K) (i : K) : Finset (Ext δ) := by
  classical
  exact strip δ (R.erase i) {0}

omit [Fintype K] [Fact (∀ r : K, r^2 ≠ δ + 0 * r)] in
theorem keep_mem {R : Finset K} {i : K} {x : Ext δ} :
    x ∈ keep δ R i ↔ x.re ≠ i ∧ x.re ∈ R ∧ x.im = 0 := by
  classical
  rw [keep,mem_strip, Finset.mem_erase,Finset.mem_singleton,and_assoc]

omit [Fintype K] in
theorem keep_card {R : Finset K} {i : K} (hi : i ∈ R) (δ : K) :
    (keep δ R i).card + 1 = R.card := by
  classical
  rw [keep,card_strip,Finset.card_singleton,mul_one,Finset.card_erase_add_one hi]

theorem expand_gain (δ : K) [Fact (∀ r : K, r^2 ≠ δ + 0 * r)] (B : Round A) {i : K} (hi : i ∈ B.R) :
    (shadow A.M).card * Fintype.card K + (cells B.T).card * A.W.card ≤
      (shadow (expand (δ := δ) B i)).card := by
  classical
  have hd : Disjoint (strip δ (shadow A.M) Finset.univ) (strip δ (groupFiber B.T i) A.W) := by
    apply Finset.disjoint_left.mpr
    intro z h g
    exact B.free _ hi _ ((mem_strip _ _ _).mp h).1
      (groupFiber_mem.mp ((mem_strip _ _ _).mp g).1)
  have h : strip δ (shadow A.M) Finset.univ ∪ strip δ (groupFiber B.T i) A.W ⊆
      shadow (expand B i) := by
    intro z hz
    rcases Finset.mem_union.mp hz with h|h
    · exact earlier B i z ((mem_strip _ _ _).mp h).1
    · obtain ⟨h1,h2⟩ := (mem_strip _ _ _).mp h
      exact (shadow_mem _ _).mpr ⟨z,0,Or.inr ⟨groupFiber_mem.mp h1,h2,rfl⟩,(add_zero _).symm⟩
  have h' := Finset.card_le_card h
  rwa [Finset.card_union_of_disjoint hd, card_strip, card_strip,
    Finset.card_univ, groupFiber,Finset.card_map] at h'

theorem expand_line (B : Round A) {i : K} (hi : i ∈ B.R)
    (x y r s z : Ext δ) (hx : expand B i x r) (hy : expand B i y s)
    (ht : x-y ∈ liftGroup δ B.T) (hne : x ≠ y)
    (he : (x-y)*(z-x) = r-s) : z ∈ shadow (expand B i) := by
  change x.re-y.re ∈ B.T at ht
  rcases hx with hx|hx <;> rcases hy with hy|hy
  · exact earlier B i _ (old_line (B := B) hx hy ht hne he)
  · have h := B.T.add_mem ht hy.1
    rw [sub_add_sub_cancel] at h
    exact (B.free _ hi _ (center hx.2) h).elim
  · have h := B.T.sub_mem hx.1 ht
    rw [show (x.re-i)-(x.re-y.re) = y.re-i by ring] at h
    exact (B.free _ hi _ (center hy.2) h).elim
  · rw [hx.2.2,hy.2.2,sub_zero] at he
    have he' := sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr hne))
    rw [he']
    exact (shadow_mem _ _).mpr ⟨x,0,Or.inr ⟨hx.1,hx.2.1,rfl⟩,(add_zero _).symm⟩

theorem expand_free (B : Round A) {i : K} (hi : i ∈ B.R)
    {x z : Ext δ} (hx : x ∈ keep δ B.R i) (hz : z ∈ shadow (expand B i)) :
    z - x ∉ liftGroup δ B.T := by
  intro h
  change z.re - x.re ∈ B.T at h
  obtain ⟨hne,hr,-⟩ := keep_mem.mp hx
  obtain ⟨y,t,hyt,rfl⟩ := (shadow_mem _ _).mp hz
  rcases hyt with hy|hy
  · exact B.free _ hr (y.re+t.re) ((shadow_mem _ _).mpr ⟨y.re,t.re,hy.2,rfl⟩) h
  · rw [hy.2.2,add_zero] at h
    apply hne
    apply B.apart _ hr _ hi
    have he := B.T.sub_mem hy.1 h
    rwa [show (y.re-i)-(y.re-x.re) = x.re-i by ring] at he

def grow (δ : K) [Fact (∀ r : K, r^2 ≠ δ + 0 * r)]
    (B : Round A) {i : K} (hi : i ∈ B.R) (hp : (2 : ZMod p) ≠ 0) :
    Grid p (Ext δ) where
  odd := odd_ext δ A.odd
  major := top δ A.major
  minor := bot δ A.minor
  tag := A.tag.comp (imagPart δ)
  head := A.head.comp (imagPart δ)
  near := scaled_near A
  W := strip δ Finset.univ A.W
  mass := by
    rw [size_ext,card_strip,Finset.card_univ,Nat.cast_mul,mul_left_comm,
      A.mass]
  marks _ h := A.marks _ ((mem_strip _ _ _).mp h).2
  M := expand B i
  base := by
    rintro x r (hx|hx)
    · exact Or.inl ⟨hx.1,A.base _ _ hx.2⟩
    · exact Or.inr ⟨hx.1,hx.2.1,rfl⟩
  corner := corner_ext B hi hp
  narrow := narrow_ext B i

def advance (δ : K) [Fact (∀ r : K, r^2 ≠ δ + 0 * r)]
    (B : Round A) {i : K} (hi : i ∈ B.R) (hp : (2 : ZMod p) ≠ 0) :
    Round (grow δ B hi hp) where
  T := liftGroup δ B.T
  R := keep δ B.R i
  free _ hx _ hz := expand_free B hi hx hz
  apart := by
    intro x hx y hy h
    have h1 := (keep_mem.mp hx).2
    have h2 := (keep_mem.mp hy).2
    exact QuadraticAlgebra.ext (B.apart _ h1.1 _ h2.1 h) (h1.2.trans h2.2.symm)
  line := expand_line B hi

def density (A : Grid p K) : ℝ := (shadow A.M).card / size K

def credit (B : Round A) : ℝ :=
  (cells B.T).card * (B.R.card : ℝ) / ((p : ℝ)^2 * size K)

theorem credit_bound {d q x t r w y : ℝ} (hd : 0 < d) (hq : 0 < q)
    (hw : d^2 * w = q) (hxy : x*q+t*w ≤ y) :
    x / q + t * (r+1) / (d^2 * q) ≤ y / (q*q) + t*q*r / (d^2 * (q*q)) := by
  field_simp
  linear_combination d^2 * hxy - t * hw

theorem advance_bound (δ : K) [Fact (∀ r : K, r^2 ≠ δ + 0 * r)]
    (B : Round A) {i : K} (hi : i ∈ B.R) (hp : (2 : ZMod p) ≠ 0) :
    density A + credit B ≤ density (grow δ B hi hp) + credit (advance δ B hi hp) := by
  have h := expand_gain δ B hi
  have hr : (B.R.card : ℝ) = (keep δ B.R i).card + (1 : ℝ) := by
    exact_mod_cast (keep_card hi δ).symm
  change density A + credit B ≤
    (shadow (expand (δ := δ) B i)).card / size (Ext δ) +
    (cells (liftGroup δ B.T)).card * ((keep δ B.R i).card : ℝ) /
      ((p : ℝ)^2 * size (Ext δ))
  rw [credit,density,hr,size_ext,lifted_cells,card_strip,Finset.card_univ,Nat.cast_mul]
  apply credit_bound (by exact_mod_cast (Fact.out : p.Prime).pos) (size_pos K) A.mass
  unfold size
  exact_mod_cast h

def Dense (p : ℕ) [Fact p.Prime] (d : ℝ) : Prop :=
  ∃ (F : Type) (_ : Field F) (_ : Fintype F) (A : Grid p F), d ≤ density A

theorem Dense.weaken {u v : ℝ} (h : Dense p u) (he : v ≤ u) : Dense p v := by
  obtain ⟨F,f,g,A,hA⟩ := h
  exact ⟨F,f,g,A,he.trans hA⟩

theorem no_slots (B : Round A) (h : B.R.card = 0) :
    Dense p (density A + credit B) := by
  exact ⟨K,inferInstance,inferInstance,A,by simp [credit,h]⟩

theorem fill (hp : (2 : ZMod p) ≠ 0) (n : ℕ) :
    ∀ (F : Type) [Field F] [Fintype F] (G : Grid p F) (B : Round G),
      B.R.card ≤ n → Dense p (density G + credit B) := by
  induction n with
  | zero =>
    intro F _ _ G B h
    exact no_slots B (by omega)
  | succ n ih =>
    intro F _ _ G B h
    by_cases hnone : B.R.card = 0
    · exact no_slots B hnone
    obtain ⟨i,hi⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hnone)
    obtain ⟨d,hd⟩ := nonsq G.odd
    have hk := keep_card hi d
    have hb : (advance d B hi hp).R.card ≤ n := by
      change (keep d B.R i).card ≤ n
      omega
    exact (ih _ _ _ hb).weaken (advance_bound d B hi hp)

def start (A : Grid p K) : Round A := by
  classical
  exact {
    T := ⊥
    R := Finset.univ \ shadow A.M
    free := by
      intro x hx z hz he
      have h : z = x := sub_eq_zero.mp he
      exact (Finset.mem_sdiff.mp hx).2 (h ▸ hz)
    apart := by
      intro x _ y _ h
      exact sub_eq_zero.mp h
    line := by
      intro x y _ _ _ _ _ he h
      exact (h (sub_eq_zero.mp he)).elim
  }

theorem start_bound (A : Grid p K) :
    credit (start A) = (1 - density A) / (p : ℝ)^2 := by
  classical
  have ht : cells ((⊥ : AddSubgroup K)) = {0} := by
    ext x
    simp [cells_mem]
  have hr : ((Finset.univ \ shadow A.M).card : ℝ) + (shadow A.M).card = size K := by
    exact_mod_cast Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (shadow A.M))
  rw [credit,show (start A).T = ⊥ from rfl,ht,Finset.card_singleton,density]
  change (↑(1 : ℕ) : ℝ) * (↑(Finset.univ \ shadow A.M).card : ℝ) / _ = _
  have hq := size_pos K
  have hpp : 0 < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  push_cast
  field_simp
  linarith


def digitLabel (p : ℕ) [Fact p.Prime] : Label (ZMod p) where
  loc x := x.val
  lo _ := Nat.cast_nonneg _
  hi x := by
    rw [size,ZMod.card]
    exact_mod_cast ZMod.val_lt x
  sep x y h := by
    have hn : x.val ≠ y.val := fun e => h (ZMod.val_injective p e)
    rcases lt_or_gt_of_ne hn with hxy|hxy
    · have h1 : (x.val : ℝ) + 1 ≤ y.val := by exact_mod_cast hxy
      exact (show 1 ≤ -((x.val : ℝ) - y.val) by linarith).trans (neg_le_abs _)
    · have h1 : (y.val : ℝ) + 1 ≤ x.val := by exact_mod_cast hxy
      exact (show 1 ≤ (x.val : ℝ) - y.val by linarith).trans (le_abs_self _)

def initial (δ : ZMod p)
    [Fact (∀ r : ZMod p, r^2 ≠ δ + 0 * r)] (hp : (2 : ZMod p) ≠ 0) :
    Grid p (Ext δ) where
  odd := odd_ext _ hp
  major := top δ (digitLabel p)
  minor := bot δ (digitLabel p)
  head := imagPart δ
  tag := realPart δ
  near x y h := by
    change x.im = y.im at h
    have hx : (top δ (digitLabel p)).span x y = (digitLabel p).span x.re y.re := by
      change |size (ZMod p) * (digitLabel p).loc x.im + (digitLabel p).loc x.re -
        (size (ZMod p) * (digitLabel p).loc y.im + (digitLabel p).loc y.re)| + 1 = _
      rw [h,add_sub_add_left_eq_sub]
      rfl
    rw [hx,size_ext,show size (ZMod p) = (p:ℝ) by rw [size,ZMod.card]]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    simpa only [size,ZMod.card] using (digitLabel p).le x.re y.re
  W := {⟨1,0⟩}
  mass := by rw [size_ext,Finset.card_singleton,Nat.cast_one,mul_one,pow_two,size,ZMod.card]
  marks := by
    intro w hw
    rw [Finset.mem_singleton] at hw
    subst w
    exact ⟨rfl,rfl⟩
  M := fun _ _ => False
  base := by simp
  corner := by simp
  narrow := by simp

theorem odd_prime (hp : 2 < p) : (2 : ZMod p) ≠ 0 := by
  intro h
  have hv := congrArg ZMod.val h
  rw [show (2 : ZMod p) = ((2 : ℕ) : ZMod p) by norm_num,
    ZMod.val_natCast_of_lt hp, ZMod.val_zero] at hv
  omega

theorem stages (hp : (2 : ZMod p) ≠ 0) (n : ℕ) :
    Dense p (min (1/2) ((n : ℝ) / (2 * (p : ℝ)^2))) := by
  have hpp : 0 < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  induction n with
  | zero =>
    obtain ⟨d,hd⟩ := nonsq hp
    refine ⟨Ext d,inferInstance,inferInstance,initial d hp,?_⟩
    apply le_trans (min_le_right _ _)
    rw [Nat.cast_zero,zero_div]
    exact div_nonneg (Nat.cast_nonneg _) (size_pos _).le
  | succ n ih =>
    obtain ⟨F,f,g,A,hA⟩ := ih
    by_cases h : 1/2 ≤ density A
    · exact ⟨F,f,g,A,(min_le_left _ _).trans h⟩
    have hn := (min_le_iff.mp hA).resolve_left h
    have hfill := fill hp (start A).R.card F A (start A) le_rfl
    rw [start_bound] at hfill
    refine hfill.weaken ((min_le_right _ _).trans ?_)
    rw [Nat.cast_succ, add_div]
    apply add_le_add hn
    field_simp
    linarith

theorem half (hp : 2 < p) : Dense p (1/2) := by
  have hpp : 0 < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  apply (stages (odd_prime hp) (p^2)).weaken
  rw [Nat.cast_pow]
  exact le_min le_rfl (by field_simp; linarith)

end Extension

/- ### Turning the finite labels into a Euclidean grid -/

def place (A : Grid p K) (v : K × K) :=
  size K * A.major.loc v.1 + A.minor.loc v.2

def slot (A : Grid p K) (v : K × K) : Set ℝ :=
  Ioo (place A v / (size K)^2) ((place A v + 1) / (size K)^2)

variable {A : Grid p K} {v w : K × K} {x y : ℝ}

theorem slot_scaled (h : x ∈ slot A v) :
    place A v < x * (size K)^2 ∧ x * (size K)^2 < place A v + 1 := by
  have hq := pow_pos (size_pos K) 2
  exact ⟨(div_lt_iff₀ hq).mp h.1,(lt_div_iff₀ hq).mp h.2⟩

theorem slot_unit (h : x ∈ slot A v) : x ∈ Icc (0 : ℝ) 1 := by
  have hq := size_pos K
  have h0 : 0 ≤ place A v :=
    add_nonneg (mul_nonneg hq.le (A.major.lo _)) (A.minor.lo _)
  have h1 : place A v + 1 ≤ (size K)^2 := by
    unfold place
    have hh := mul_le_mul_of_nonneg_left (A.major.hi v.1) hq.le
    linarith [A.minor.hi v.2]
  exact ⟨(div_nonneg h0 (sq_nonneg _)).trans h.1.le,
    h.2.le.trans ((div_le_one (pow_pos hq 2)).mpr h1)⟩

theorem slot_unique (h : x ∈ slot A v) (h' : x ∈ slot A w) : v = w := by
  have h0 := slot_scaled h
  have h1 := slot_scaled h'
  have hsmall : |place A v - place A w| < 1 := by
    rw [abs_lt]
    constructor <;> linarith
  by_contra hn
  have hsep : 1 ≤ |place A v - place A w| := by
    by_cases e : v.1 = w.1
    · rw [place,place,e,add_sub_add_left_eq_sub]
      exact A.minor.sep _ _ (fun he => hn (Prod.ext e he))
    · exact combine_sep (size_pos K) (A.minor.le _ _) (A.major.sep _ _ e)
  exact (not_lt_of_ge hsep) hsmall

theorem slot_dist (h : x ∈ slot A v) (h' : y ∈ slot A w) :
    |x-y| * (size K)^2 ≤ |place A v - place A w| + 1 := by
  have h0 := slot_scaled h
  have h1 := slot_scaled h'
  rw [show |x-y| * (size K)^2 = |(x-y) * (size K)^2| by rw [abs_mul,abs_of_nonneg (sq_nonneg (size K))]]
  rw [sub_mul,abs_le]
  constructor
  · linarith [neg_le_abs (place A v - place A w)]
  · linarith [le_abs_self (place A v - place A w)]

theorem slot_major (h : x ∈ slot A v) (h' : y ∈ slot A w) :
    |x-y| ≤ A.major.span v.1 w.1 / size K := by
  have hq := size_pos K
  apply (le_div_iff₀ hq).mpr
  apply le_of_mul_le_mul_right _ hq
  rw [mul_assoc,← pow_two]
  apply (slot_dist h h').trans
  have hd := abs_add_le (size K * (A.major.loc v.1 - A.major.loc w.1))
    (A.minor.loc v.2 - A.minor.loc w.2)
  rw [abs_mul, abs_of_pos hq] at hd
  rw [show place A v - place A w =
    size K * (A.major.loc v.1 - A.major.loc w.1) +
      (A.minor.loc v.2 - A.minor.loc w.2) by unfold place; ring]
  have hm := A.minor.le v.2 w.2
  unfold Label.span at hm ⊢
  linarith

theorem slot_minor (h : x ∈ slot A v) (h' : y ∈ slot A w) (he : v.1 = w.1) :
    |x-y| ≤ A.minor.span v.2 w.2 / (size K)^2 := by
  apply (le_div_iff₀ (pow_pos (size_pos K) 2)).mpr
  have hd := slot_dist h h'
  rw [place,place,he,add_sub_add_left_eq_sub] at hd
  exact hd

def incident (A : Grid p K) (v w : K × K) : Prop :=
  A.M (v.1 + w.1) (v.2 + w.2 - v.1*w.1)

theorem incident_swap {v w : K × K} (h : incident A v w) : incident A w v := by
  unfold incident at *
  rw [add_comm w.1, add_comm w.2, mul_comm w.1]
  exact h

theorem parallel_bound {v v' w w' : K × K} {x x' y y' : ℝ}
    (hv : x ∈ slot A v) (hv' : x' ∈ slot A v')
    (hw : y ∈ slot A w) (hw' : y' ∈ slot A w')
    (h00 : incident A v w) (h01 : incident A v w')
    (h10 : incident A v' w) (h11 : incident A v' w')
    (he : w.1 = w'.1) : |x-x'| * |y-y'| ≤ 1 / ((p : ℝ) * (size K)^2) := by
  have hq := size_pos K
  have hp : 0 < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  unfold incident at h00 h01 h10 h11
  rw [he] at h00 h10
  have hb := A.narrow _ _ _ _ _ _ v.1 v'.1 w.2 w'.2 h00 h01 h10 h11
    (by ring) (by ring) (by ring)
  refine le_trans (mul_le_mul (slot_major hv hv') (slot_minor hw hw' he)
    (abs_nonneg _) ((abs_nonneg _).trans (slot_major hv hv'))) ?_
  field_simp
  linarith

theorem field_bound {v v' w w' : K × K} {x x' y y' : ℝ}
    (hv : x ∈ slot A v) (hv' : x' ∈ slot A v')
    (hw : y ∈ slot A w) (hw' : y' ∈ slot A w')
    (h00 : incident A v w) (h01 : incident A v w')
    (h10 : incident A v' w) (h11 : incident A v' w') :
    |x-x'| * |y-y'| ≤ 1 / ((p : ℝ) * (size K)^2) := by
  have he : v.1 + w.1 = v.1 + w'.1 ∨ v.1 + w.1 = v'.1 + w.1 :=
    A.corner _ _ _ _ _ _ _ _ h00 h01 h10 h11 (by ring) (by ring)
  rcases he with he|he
  · exact parallel_bound hv hv' hw hw' h00 h01 h10 h11 (add_left_cancel he)
  · rw [mul_comm]
    exact parallel_bound hw hw' hv hv' (incident_swap h00) (incident_swap h10)
      (incident_swap h01) (incident_swap h11) (add_right_cancel he)

abbrev Spot (A : Grid p K) :=
  {u : (K × K) × (K × K) // incident A u.1 u.2}

local instance spotFinite (A : Grid p K) : Fintype (Spot A) := by
  classical
  exact Subtype.fintype _

def decode (A : Grid p K) (u : Spot A) : (K × K) × ↥(shadow A.M) :=
  let v := u.val.1
  let w := u.val.2
  (v,⟨v.1 + w.1 + (v.2 + w.2 - v.1*w.1), (shadow_mem _ _).mpr
    ⟨v.1 + w.1,v.2 + w.2 - v.1*w.1,u.property,rfl⟩⟩)

theorem decode_surj (A : Grid p K) : Function.Surjective (decode A) := by
  rintro ⟨⟨a,b⟩,⟨z,hz⟩⟩
  obtain ⟨x,r,hxr,hz'⟩ := (shadow_mem _ _).mp hz
  have h : incident A (a,b) (x-a,r-b+a*(x-a)) := by
    change A.M (a+(x-a)) (b+(r-b+a*(x-a))-a*(x-a))
    rw [show a+(x-a)=x by ring,show b+(r-b+a*(x-a))-a*(x-a)=r by ring]
    exact hxr
  refine ⟨⟨((a,b),(x-a,r-b+a*(x-a))),h⟩, Prod.ext rfl (Subtype.ext ?_)⟩
  change a+(x-a)+(b+(r-b+a*(x-a))-a*(x-a))=z
  rw [hz']
  ring

def tile (A : Grid p K) (u : Spot A) := slot A u.val.1 ×ˢ slot A u.val.2
def region (A : Grid p K) := ⋃ u : Spot A, tile A u

theorem tile_open (u : Spot A) : IsOpen (tile A u) := isOpen_Ioo.prod isOpen_Ioo

theorem region_open (A : Grid p K) : IsOpen (region A) :=
  isOpen_iUnion tile_open

theorem region_unit (A : Grid p K) :
    region A ⊆ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := by
  intro z h
  obtain ⟨u,hu⟩ := mem_iUnion.mp h
  exact ⟨slot_unit hu.1,slot_unit hu.2⟩

theorem tile_disjoint (A : Grid p K) : Pairwise (fun x y => Disjoint (tile A x) (tile A y)) := by
  intro x y h
  apply Set.disjoint_left.mpr
  intro z hx hy
  exact h (Subtype.ext (Prod.ext (slot_unique hx.1 hy.1) (slot_unique hx.2 hy.2)))

theorem slot_len (A : Grid p K) (u : K × K) :
    volume.real (slot A u) = 1 / (size K)^2 := by
  have hq := pow_pos (size_pos K) 2
  rw [slot, Real.volume_real_Ioo_of_le (by
    apply div_le_div_of_nonneg_right _ hq.le
    linarith)]
  ring

theorem tile_area (A : Grid p K) (u : Spot A) :
    volume.real (tile A u) = 1 / (size K)^2 * (1 / (size K)^2) := by
  rw [tile,Measure.volume_eq_prod,measureReal_prod_prod,slot_len,slot_len]

theorem tile_finite (A : Grid p K) (u : Spot A) : volume (tile A u) ≠ ⊤ := by
  rw [tile,Measure.volume_eq_prod,Measure.prod_prod,slot,slot,Real.volume_Ioo,Real.volume_Ioo]
  finiteness

theorem bulk (A : Grid p K) : density A / size K ≤ volume.real (region A) := by
  have hq := size_pos K
  have hsize := Fintype.card_le_of_surjective _ (decode_surj A)
  rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_coe] at hsize
  have hc : size K * size K * ((shadow A.M).card : ℝ) ≤ Fintype.card (Spot A) := by
    unfold size
    exact_mod_cast hsize
  rw [region,measureReal_iUnion_fintype (tile_disjoint A)
    (fun i => (tile_open i).measurableSet) (tile_finite A)]
  simp only [tile_area,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  apply le_trans _ (mul_le_mul_of_nonneg_right hc (by positivity))
  unfold density
  field_simp
  exact le_rfl

theorem region_bound {x x' y y' : ℝ}
    (h00 : (x,y) ∈ region A) (h10 : (x',y) ∈ region A)
    (h11 : (x',y') ∈ region A) (h01 : (x,y') ∈ region A) :
    |x-x'| * |y-y'| ≤ 1 / ((p : ℝ) * (size K)^2) := by
  obtain ⟨⟨⟨v,w⟩,h⟩,hv,hw⟩ := mem_iUnion.mp h00
  obtain ⟨⟨⟨v',b⟩,h'⟩,hv',hb⟩ := mem_iUnion.mp h10
  obtain ⟨⟨⟨a,w'⟩,g⟩,ha,hw'⟩ := mem_iUnion.mp h01
  obtain ⟨⟨⟨c,d⟩,g'⟩,hc,hd⟩ := mem_iUnion.mp h11
  have ha' : a = v := slot_unique ha hv
  have hb' : b = w := slot_unique hb hw
  have hc' : c = v' := slot_unique hc hv'
  have hd' : d = w' := slot_unique hd hw'
  subst a b c d
  exact field_bound hv hv' hw hw' h g h' g'

theorem solution : ¬ (∃ c > 0, ∀ A : Set (ℝ × ℝ),
    IsOpen A →
    A ⊆ Icc 0 1 ×ˢ Icc 0 1 →
    A.Nonempty →
    let α := (volume A).toReal
    ∃ x₁ x₂ y₁ y₂,
      {(x₁, y₁), (x₂, y₁), (x₂, y₂), (x₁, y₂)} ⊆ A ∧
      c * α ^ 2 ≤ |x₁ - x₂| * |y₁ - y₂|) := by
  rintro ⟨c,hc,claim⟩
  obtain ⟨n,hn⟩ := exists_nat_gt (4/c)
  obtain ⟨p,hp,hprime⟩ := Nat.exists_infinite_primes (n+3)
  let _ : Fact p.Prime := ⟨hprime⟩
  obtain ⟨F,f,g,B,hB⟩ := half (p := p) (by omega)
  have hq := size_pos F
  have hmass : 1/2 / size F ≤ volume.real (region B) :=
    (div_le_div_of_nonneg_right hB hq.le).trans (bulk B)
  have hne : (region B).Nonempty := by
    by_contra he
    rw [Set.not_nonempty_iff_eq_empty.mp he,measureReal_empty] at hmass
    exact (not_lt_of_ge hmass) (by positivity)
  obtain ⟨a,b,u,v,hsub,harea⟩ := claim (region B) (region_open B) (region_unit B) hne
  have hbound := region_bound (A := B) (x := a) (x' := b) (y := u) (y' := v)
    (hsub (by simp)) (hsub (by simp)) (hsub (by simp)) (hsub (by simp))
  have hlarge : c * (1/2 / size F)^2 ≤ 1 / ((p : ℝ) * (size F)^2) :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hmass 2) hc.le).trans
      (harea.trans hbound)
  have hp' : 0 < (p : ℝ) := by exact_mod_cast hprime.pos
  have hp'' : 4 < (p : ℝ) * c := (div_lt_iff₀ hc).mp
    (hn.trans_le (by exact_mod_cast (show n ≤ p by omega)))
  field_simp at hlarge
  linarith

end
end OpenProblemsAttempt
