import FranklDimension

/-!
# Frankl's conjecture and the quadratic maximal-column exponent

Author: OpenAI GPT-6, December 2026. Adapted grid methods from the
companion FranklTight development. See README.md for the construction.
No positive conjecture is assumed.
-/

/-
# Decomposing a regular bipartite graph

A square zero-one matrix with every row and column sum equal to k
contains one with any prescribed smaller constant sum.
-/
namespace FranklQuadratic
open Finset

variable {J : Type*} [Fintype J] [DecidableEq J] {k s : ℕ} {R : J → Finset J}

structure Regular (R : J → Finset J) (k : ℕ) : Prop where
  row : ∀ i, #(R i) = k
  col : ∀ j, #{i | j ∈ R i} = k

theorem Regular.hall (hR : Regular R k) (hk : 0 < k) (T : Finset J) :
    #T ≤ #(T.biUnion R) := by
  apply Nat.le_of_mul_le_mul_left _ hk
  have hrow (i : J) (hi : i ∈ T) : #{j ∈ T.biUnion R | j ∈ R i} = k := by
    rw [show (T.biUnion R).filter (· ∈ R i) = R i from by
      ext j
      exact ⟨fun hj => (mem_filter.mp hj).2, fun hj =>
        mem_filter.mpr ⟨mem_biUnion.mpr ⟨i,hi,hj⟩,hj⟩⟩,hR.row]
  calc
    _ = ∑ i ∈ T, #{j ∈ T.biUnion R | j ∈ R i} := by
      rw [sum_congr rfl hrow,sum_const,smul_eq_mul,mul_comm]
    _ = ∑ j ∈ T.biUnion R, #{i ∈ T | j ∈ R i} := by
      simp only [card_filter]
      exact sum_comm
    _ ≤ ∑ _j ∈ T.biUnion R, k := by
      apply sum_le_sum
      intro j _
      rw [← hR.col j]
      exact card_le_card fun _ hi => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2⟩
    _ = _ := by rw [sum_const,smul_eq_mul,mul_comm]

theorem Regular.matching (hR : Regular R k) (hk : 0 < k) :
    ∃ f : J → J, Function.Bijective f ∧ ∀ i, f i ∈ R i := by
  obtain ⟨f,hf,hr⟩ :=
    (all_card_le_biUnion_card_iff_existsInjective' R).mp (hR.hall hk)
  exact ⟨f,⟨hf,Finite.surjective_of_injective hf⟩,hr⟩

theorem Regular.erase (hR : Regular R k) {f : J → J} (hf : Function.Bijective f)
    (hr : ∀ i, f i ∈ R i) : Regular (fun i => (R i).erase (f i)) (k-1) := by
  constructor
  · intro i
    rw [card_erase_of_mem (hr i),hR.row]
  intro j
  obtain ⟨u,rfl⟩ := hf.2 j
  have he : ({i | f u ∈ (R i).erase (f i)} : Finset J) =
      ({i | f u ∈ R i} : Finset J).erase u := by
    ext i
    simp [hf.1.eq_iff,ne_comm]
  rw [he,card_erase_of_mem (show u ∈ ({i | f u ∈ R i} : Finset J) from
    mem_filter.mpr ⟨mem_univ _,hr u⟩),hR.col]

theorem Regular.down (hR : Regular R k) (hs : s ≤ k) :
    ∃ S : J → Finset J, Regular S s ∧ ∀ i, S i ⊆ R i := by
  induction k generalizing R with
  | zero => exact ⟨R,by rwa [Nat.eq_zero_of_le_zero hs],fun _ => Subset.rfl⟩
  | succ k ih =>
    by_cases h : s = k+1
    · exact ⟨R,h.symm ▸ hR,fun _ => Subset.rfl⟩
    obtain ⟨f,hf,hr⟩ := hR.matching (Nat.succ_pos _)
    obtain ⟨S,hS,sub⟩ := ih (hR.erase hf hr) (by omega)
    exact ⟨S,hS,fun i => (sub i).trans (erase_subset _ _)⟩

end FranklQuadratic
#print axioms FranklQuadratic.Regular.down

/-
# Binary direction design

Index the labels and directions by nonzero d-bit vectors. A direction
is marked if the scalar product equals one. Two different labels give
the balanced disagreement pattern of their difference.
-/
namespace FranklQuadratic
open Finset

variable {J : Type*} [Fintype J] [DecidableEq J]

structure Design (R : J → Finset J) (k : ℕ) : Prop extends Regular R k where
  twice : 2*k = Fintype.card J + 1
  dist : ∀ i j : J, i ≠ j → #{v | ¬ (v ∈ R i ↔ v ∈ R j)} = k

theorem Design.inter {R : J → Finset J} {k : ℕ} (h : Design R k)
    {i j : J} (hij : i ≠ j) : 4*#(R i ∩ R j) = Fintype.card J + 1 := by
  have he : ({v | ¬ (v ∈ R i ↔ v ∈ R j)} : Finset J) = (R i ∪ R j) \ (R i ∩ R j) := by
    ext v
    simp only [mem_filter,mem_univ,true_and,mem_sdiff,mem_union,mem_inter]
    tauto
  have hd := h.dist i j hij
  rw [he] at hd
  have hu := card_sdiff_add_card_eq_card
    (show R i ∩ R j ⊆ R i ∪ R j from (inter_subset_left.trans subset_union_left))
  have hc := card_union_add_card_inter (R i) (R j)
  rw [h.row,h.row] at hc
  have hh := h.twice
  omega

abbrev Word (d : ℕ) := Fin d → ZMod 2
abbrev Label (d : ℕ) := {x : Word d // x ≠ 0}

variable {d : ℕ}

lemma word_card (d : ℕ) : Fintype.card (Word d) = 2 ^ d := by
  simp [Word]

lemma label_card (d : ℕ) : Fintype.card (Label d) + 1 = 2 ^ d := by
  unfold Label
  rw [Fintype.card_subtype_compl (fun x : Word d => x = 0),
    Fintype.card_subtype_eq,word_card]
  exact Nat.sub_add_cancel (Nat.one_le_pow _ _ (by norm_num))

def marks (x : Label d) : Finset (Label d) :=
  univ.filter fun y => x.val ⬝ᵥ y.val ≠ 0

@[simp] lemma mem_marks {x y : Label d} : y ∈ marks x ↔ x.val ⬝ᵥ y.val ≠ 0 := by
  simp [marks]

lemma balanced_all (x : Label d) :
    2 * #{y : Word d | x.val ⬝ᵥ y ≠ 0} = 2^d := by
  obtain ⟨i,hi⟩ : ∃ i, x.val i ≠ 0 := by
    by_contra! h
    exact x.property (funext h)
  let t : Word d := Pi.single i 1
  have ht : x.val ⬝ᵥ t ≠ 0 := by simp [t,dotProduct_single,hi]
  have he : ∀ a b : ZMod 2, b ≠ 0 → (a ≠ 0 ↔ ¬ (a+b ≠ 0)) := by decide
  have h : #{y : Word d | x.val ⬝ᵥ y ≠ 0} = #{y : Word d | ¬ (x.val ⬝ᵥ y ≠ 0)} := by
    rw [card_filter,card_filter]
    apply Fintype.sum_equiv (Equiv.addRight t)
    intro y
    simp only [Equiv.coe_addRight,dotProduct_add]
    exact if_congr (he _ _ ht) rfl rfl
  rw [two_mul]
  nth_rw 2 [h]
  rw [card_filter_add_card_filter_not,card_univ,word_card]

lemma balanced (x : Label d) : 2 * #(marks x) = 2^d := by
  let f : Word d → ℕ := fun y => if x.val ⬝ᵥ y ≠ 0 then 1 else 0
  have h : ∑ y : Label d, f y.val = ∑ y : Word d, f y := by
    have hz : f 0 = 0 := by simp [f]
    rw [← sum_subtype (univ.erase (0:Word d)) (p:=fun y => y ≠ 0)
      (by intro y; simp) f]
    simpa only [hz,add_zero] using sum_erase_add univ f (mem_univ 0)
  have he : #(marks x) = #{y : Word d | x.val ⬝ᵥ y ≠ 0} := by
    rw [marks,card_filter,card_filter]
    exact h
  rw [he,balanced_all]

theorem binaryDesign (d : ℕ) (hdp : 0 < d) : Design (marks (d:=d)) (2^d / 2) := by
  have hd (x : Label d) : #(marks x) = 2^d / 2 := by
    have := balanced x
    omega
  constructor
  · constructor
    · exact hd
    intro y
    have he : ({x | y ∈ marks x} : Finset (Label d)) = marks y := by
      ext x
      simp [dotProduct_comm x.val y.val]
    exact he ▸ hd y
  · rw [label_card]
    cases d with
    | zero => omega
    | succ d => rw [pow_succ]; omega
  intro i j hij
  let z : Label d := ⟨i.val-j.val,sub_ne_zero.mpr (fun e => hij (Subtype.ext e))⟩
  have he : ({v | ¬ (v ∈ marks i ↔ v ∈ marks j)} : Finset (Label d)) = marks z := by
    have hx : ∀ a b : ZMod 2, (¬ (a ≠ 0 ↔ b ≠ 0)) ↔ a-b ≠ 0 := by decide
    ext v
    simp only [mem_filter,mem_univ,true_and,mem_marks,z,sub_dotProduct]
    exact hx _ _
  rw [he,hd]

end FranklQuadratic
#print axioms FranklQuadratic.binaryDesign

/-
# Strictly sparse masks with few singly covered coordinates

Use both sides of each binary direction, deleting a matched incidence
on its positive side. The masked columns all miss a majority by one.
Pairs have nearly as many singleton coordinates as each label alone.
For three or more labels, at most three directions can contribute twice.
-/
namespace FranklQuadratic
open Finset

variable {J : Type*} [DecidableEq J]

abbrev active (R : J → Finset J) (f : J → J) (i : J) (q : J × Bool) :=
  if q.2 then q.1 ∈ R i ∧ f i ≠ q.1 else q.1 ∉ R i

def side (R : J → Finset J) (f : J → J) (D : Finset J) (q : J × Bool) :=
  D.filter (fun i => active R f i q)

lemma side_union (R : J → Finset J) (f : J → J) (D E : Finset J) (q : J × Bool) :
    side R f (D ∪ E) q = side R f D q ∪ side R f E q := filter_union _ _ _

lemma side_one (R : J → Finset J) (f : J → J) (i : J) (q : J × Bool) :
    side R f {i} q = if active R f i q then {i} else ∅ := by
  simp [side,filter_singleton]

variable [Fintype J] {R : J → Finset J} {f : J → J} {k : ℕ}

structure Matched (R : J → Finset J) (f : J → J) : Prop where
  bij : Function.Bijective f
  hit : ∀ i, f i ∈ R i

lemma Design.active_count (h : Design R k) (m : Matched R f) (q : J × Bool) :
    2 * #{i | active R f i q} + 1 = Fintype.card J := by
  have ht := h.twice
  rcases q with ⟨v,_|_⟩
  · have hp := card_filter_add_card_filter_not (s:=univ) (fun i => v ∈ R i)
    rw [card_univ,h.col] at hp
    simp only [active,Bool.false_eq_true,↓reduceIte]
    omega
  have he : ({i | active R f i (v,true)} : Finset J) =
      ({i | v ∈ (R i).erase (f i)} : Finset J) := by
    ext i
    simp [active,ne_comm,and_comm]
  rw [he,(h.toRegular.erase m.bij m.hit).col]
  omega

def singles (R : J → Finset J) (f : J → J) (D : Finset J) : ℕ :=
  #{q | #(side R f D q) = 1}

def contribution (R : J → Finset J) (f : J → J) (D : Finset J) (v : J) : ℕ :=
  (if #(side R f D (v,true)) = 1 then 1 else 0) +
  (if #(side R f D (v,false)) = 1 then 1 else 0)

omit [Fintype J] in
lemma Matched.one_contribution (m : Matched R f) (i v : J) :
    contribution R f {i} v = if f i = v then 0 else 1 := by
  by_cases e : f i = v
  · subst v
    simp [contribution,side_one,active,m.hit]
  by_cases h : v ∈ R i <;> simp [contribution,side_one,active,e,h]

lemma singles_sum (R : J → Finset J) (f : J → J) (D : Finset J) :
    singles R f D = ∑ v, contribution R f D v := by
  simp only [singles,card_filter,Fintype.sum_prod_type,Fintype.sum_bool,contribution]

lemma Matched.one_singles (m : Matched R f) (i : J) :
    singles R f {i} = Fintype.card J - 1 := by
  rw [singles_sum]
  have hh (v : J) : contribution R f {i} v = if ¬ f i = v then 1 else 0 := by
    rw [m.one_contribution,ite_not]
  simp only [hh]
  rw [← card_filter]
  have he : ({v | ¬ f i = v} : Finset J) = univ.erase (f i) := by
    ext v
    simp [ne_comm]
  rw [he,card_erase_of_mem (mem_univ _),card_univ]

omit [Fintype J] in
lemma two_contribution (R : J → Finset J) (f : J → J) (i j v : J) (hij : i ≠ j) :
    contribution R f {i,j} v ≤ 2 * (if ¬ (v ∈ R i ↔ v ∈ R j) then 1 else 0) +
      (if f i = v then 1 else 0) + (if f j = v then 1 else 0) := by
  by_cases e : v ∈ R i <;> by_cases a : v ∈ R j <;>
    by_cases b : f i = v <;> by_cases c : f j = v <;>
    simp [contribution,side,active,filter_insert,filter_singleton,e,a,b,c,hij]

lemma Design.two_singles (h : Design R k) (f : J → J) {i j : J} (hij : i ≠ j) :
    singles R f {i,j} ≤ Fintype.card J + 3 := by
  rw [singles_sum]
  refine (sum_le_sum (s:=univ) fun v _ => two_contribution R f i j v hij).trans ?_
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← card_filter,h.dist _ _ hij,
    sum_ite_eq,sum_ite_eq,if_pos (mem_univ _),if_pos (mem_univ _),h.twice]

omit [Fintype J] in
lemma Matched.partition (m : Matched R f) (D : Finset J) (v : J) :
    #(side R f D (v,true)) + #(side R f D (v,false)) +
      #{i ∈ D | f i = v} = #D := by
  simp only [side,card_filter,← sum_add_distrib]
  rw [card_eq_sum_ones D]
  apply sum_congr rfl
  intro i _
  by_cases e : f i = v
  · subst v
    simp [active,m.hit]
  by_cases h : v ∈ R i <;> simp [active,e,h]

omit [Fintype J] in
lemma Matched.large_contribution (m : Matched R f) {D : Finset J} (hd : 3 ≤ #D) (v : J) :
    contribution R f D v ≤ 1 + (if #D = 3 then #{i ∈ D | f i = v} else 0) := by
  have hb : #{i ∈ D | f i = v} ≤ 1 := by
    apply card_le_one.mpr
    intro i hi j hj
    exact m.bij.1 ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm)
  have he := m.partition D v
  unfold contribution
  split_ifs <;> omega

lemma Matched.large_singles (m : Matched R f) {D : Finset J} (hd : 3 ≤ #D) :
    singles R f D ≤ Fintype.card J + 3 := by
  rw [singles_sum]
  refine (sum_le_sum (s:=univ) fun v _ => m.large_contribution hd v).trans ?_
  have he : ∑ v, #{i ∈ D | f i = v} = #D := by
    simpa using sum_fiberwise D f (fun _ => 1 : J → ℕ)
  rw [sum_add_distrib,sum_const,card_univ,smul_eq_mul,mul_one,sum_ite_irrel,he,
    sum_const_zero]
  split <;> omega

theorem Design.mixed_singles (h : Design R k) (m : Matched R f) {D : Finset J}
    (hd : 2 ≤ #D) : singles R f D ≤ Fintype.card J + 3 := by
  by_cases he : #D = 2
  · obtain ⟨i,j,hij,rfl⟩ := card_eq_two.mp he
    exact h.two_singles f hij
  exact m.large_singles (by omega)

end FranklQuadratic
#print axioms FranklQuadratic.Design.mixed_singles

/-
# Families assembled from Cartesian products

Adapted from the companion FranklTight grid and dominance lemmas, by OpenAI GPT-6.
A tag D records which base products occurred in a union. Its coordinates
are separate points of the ground set. This makes all the blocks disjoint.
-/
noncomputable section
namespace FranklQuadratic
open Finset UnionClosed

variable {α J K : Type*} [DecidableEq α] [DecidableEq J] [DecidableEq K] [Fintype K]

abbrev count (A : Finset (Finset α)) (i : α) := #{s ∈ A | i ∈ s}

def Rare (A : Finset (Finset α)) := ∀ i, 2*count A i < #A

def freq (A : Finset (Finset α)) (x : α) : ℝ := (count A x : ℝ) / #A

def volume (s : K → Finset (Finset α)) : ℝ := ∏ i : K, (#(s i) : ℝ)

omit [DecidableEq α] [DecidableEq K] in
lemma volume_pos {s : K → Finset (Finset α)} (h : ∀ i, (s i).Nonempty) :
    0 < volume s := by
  apply prod_pos
  intro i _
  exact_mod_cast card_pos.mpr (h i)

def pack (D : Finset J) (x : K → Finset α) : Finset ((K × α) ⊕ J) :=
  (univ.biUnion (fun i => (x i).image (Prod.mk i))).disjSum D

omit [DecidableEq J] in
@[simp] lemma pack_left (D : Finset J) (x : K → Finset α) (k : K) (a : α) :
    Sum.inl (k,a) ∈ pack D x ↔ a ∈ x k := by simp [pack]

omit [DecidableEq J] in
@[simp] lemma pack_right (D : Finset J) (x : K → Finset α) (j : J) :
    Sum.inr j ∈ pack D x ↔ j ∈ D := by simp [pack]

omit [DecidableEq J] in
lemma pack_inj (D : Finset J) : Function.Injective (pack (α:=α) (K:=K) D) := by
  intro x y e
  funext k
  ext a
  rw [← pack_left D x k a,e,pack_left]

lemma pack_join (D E : Finset J) (x y : K → Finset α) :
    pack D x ∪ pack E y = pack (D ∪ E) (fun i => x i ∪ y i) := by
  ext z
  rcases z with ⟨k,a⟩|j <;> simp

def panel (s : K → Finset (Finset α)) (D : Finset J) : Finset (Finset ((K × α) ⊕ J)) :=
  (Fintype.piFinset s).image (pack D)

lemma panel_card (s : K → Finset (Finset α)) (D : Finset J) :
    (#(panel s D) : ℝ) = volume s := by
  simp [panel,card_image_of_injective _ (pack_inj D),volume]

lemma panel_disjoint (s t : K → Finset (Finset α)) {D E : Finset J} (h : D ≠ E) :
    Disjoint (panel s D) (panel t E) := by
  rw [disjoint_left]
  intro r hr ht
  obtain ⟨x,_,rfl⟩ := mem_image.mp hr
  obtain ⟨y,_,e⟩ := mem_image.mp ht
  exact h (disjSum_inj.mp e.symm).2

lemma panel_tag (s : K → Finset (Finset α)) (D : Finset J) (j : J) :
    (count (panel s D) (.inr j):ℝ) = if j ∈ D then volume s else 0 := by
  rw [count,panel,filter_image]
  split <;> rename_i h <;> simp [h,card_image_of_injective _ (pack_inj D),volume]

lemma pi_match (s : K → Finset (Finset α)) (D : Finset J) (k : K) (a : α) :
    (Fintype.piFinset s).filter (fun x => Sum.inl (k,a) ∈ pack D x) =
      Fintype.piFinset (Function.update s k ((s k).filter (a ∈ ·))) := by
  let r := Function.update s k ((s k).filter (a ∈ ·))
  have hr : (Fintype.piFinset s).filter (fun x => Sum.inl (k,a) ∈ pack D x) =
      Fintype.piFinset r := by
    ext x
    simp only [mem_filter,Fintype.mem_piFinset,pack_left]
    constructor
    · rintro ⟨hx,ha⟩ i
      by_cases e : i = k
      · subst i
        simp [r,hx,ha]
      · simpa [r,e] using hx i
    · intro hx
      have e : x k ∈ s k ∧ a ∈ x k := by simpa [r] using hx k
      refine ⟨fun i => ?_,e.2⟩
      by_cases hi : i = k
      · subst i; exact e.1
      simpa [r,hi] using hx i
  exact hr

private lemma cancel_ratio (x q z : ℝ) (hx : x ≠ 0) : z * q = x * q * (z / x) := by
  field_simp

lemma freq_product (s : K → Finset (Finset α)) (k : K) (a : α)
    (hk : (s k).Nonempty) :
    (#(Fintype.piFinset (Function.update s k ((s k).filter (a ∈ ·)))):ℝ) =
      volume s * freq (s k) a := by
  let r := Function.update s k ((s k).filter (a ∈ ·))
  change (#(Fintype.piFinset r):ℝ) = _
  rw [Fintype.card_piFinset,Nat.cast_prod,volume,freq,
    ← mul_prod_erase univ (fun i => (#(r i):ℝ)) (mem_univ k),
    ← mul_prod_erase univ (fun i => (#(s i):ℝ)) (mem_univ k)]
  have e : ∏ i ∈ univ.erase k, (#(r i):ℝ) = ∏ i ∈ univ.erase k, (#(s i):ℝ) := by
    apply prod_congr rfl
    intro i hi
    simp [r,(mem_erase.mp hi).1]
  rw [e,show r k = (s k).filter (a ∈ ·) by simp [r]]
  have hne : (#(s k):ℝ) ≠ 0 := by exact_mod_cast (card_pos.mpr hk).ne'
  unfold count
  exact cancel_ratio _ _ _ hne

lemma panel_hit (s : K → Finset (Finset α)) (D : Finset J) (k : K) (a : α)
    (hk : (s k).Nonempty) :
    (count (panel s D) (.inl (k,a)):ℝ) = volume s * freq (s k) a := by
  rw [count,panel,filter_image,pi_match,card_image_of_injective _ (pack_inj D)]
  exact freq_product s k a hk

variable [Fintype J]

def grid (B : Finset J → K → Finset (Finset α)) : Finset (Finset ((K × α) ⊕ J)) :=
  univ.biUnion (fun D => panel (B D) D)

def Stable (B : Finset J → K → Finset (Finset α)) : Prop :=
  ∀ D E k, ∀ s ∈ B D k, ∀ t ∈ B E k, s ∪ t ∈ B (D ∪ E) k

lemma grid_uc {B : Finset J → K → Finset (Finset α)} (h : Stable B) :
    IsUnionClosed (grid B) := by
  intro x hx y hy
  obtain ⟨D,_,hd⟩ := mem_biUnion.mp hx
  obtain ⟨E,_,he⟩ := mem_biUnion.mp hy
  obtain ⟨s,hs,rfl⟩ := mem_image.mp hd
  obtain ⟨t,ht,rfl⟩ := mem_image.mp he
  refine mem_biUnion.mpr ⟨D∪E,mem_univ _,mem_image.mpr ⟨fun k => s k ∪ t k,?_,
    (pack_join D E s t).symm⟩⟩
  exact Fintype.mem_piFinset.mpr fun k => h D E k _ (Fintype.mem_piFinset.mp hs k)
    _ (Fintype.mem_piFinset.mp ht k)

lemma grid_card (B : Finset J → K → Finset (Finset α)) :
    (#(grid B):ℝ) = ∑ D, volume (B D) := by
  rw [grid,card_biUnion (fun _ _ _ _ h => panel_disjoint _ _ h), Nat.cast_sum]
  exact sum_congr rfl fun D _ => panel_card _ _

lemma grid_hits (B : Finset J → K → Finset (Finset α)) (z : (K × α) ⊕ J) :
    (count (grid B) z:ℝ) = ∑ D, (count (panel (B D) D) z:ℝ) := by
  rw [count,grid,filter_biUnion,card_biUnion,Nat.cast_sum]
  intro D _ E _ h
  exact (panel_disjoint (B D) (B E) h).mono (filter_subset _ _) (filter_subset _ _)


def others (J : Type*) [Fintype J] [DecidableEq J] : Finset (Finset J) :=
  univ.filter fun D => #D ≠ 1

lemma separate_tags (f : Finset J → ℝ) :
    ∑ D, f D = (∑ j : J, f {j}) + ∑ D ∈ others J, f D := by
  have hs : univ.filter (fun D : Finset J => #D = 1) = univ.image (fun j : J => ({j}:Finset J)) := by
    ext D
    simp [card_eq_one,eq_comm]
  rw [← sum_filter_add_sum_filter_not univ (fun D : Finset J => #D = 1) f,
    hs,sum_image (by intro i _ j _ e; simpa using e)]
  rfl

lemma grid_failure {B : Finset J → K → Finset (Finset α)} {R : ℝ}
    (hj : 3 ≤ Fintype.card J)
    (hR : 0 < R) (hc : ∀ j, volume (B {j}) = R)
    (hs : ∀ j k, (B {j} k).Nonempty)
    (hm : 2 * ∑ D ∈ others J, volume (B D) < R)
    (hf : ∀ k a, 2 * ∑ j : J, freq (B {j} k) a + 1 ≤ (Fintype.card J:ℝ)) :
    ∀ z, 2 * (count (grid B) z:ℝ) < #(grid B) := by
  intro z
  rw [grid_card,grid_hits,separate_tags,separate_tags (fun D => volume (B D))]
  have hb : ∑ D ∈ others J, (count (panel (B D) D) z:ℝ) ≤
      ∑ D ∈ others J, volume (B D) := by
    refine sum_le_sum fun D _ => ?_
    rw [← panel_card (B D) D]
    exact_mod_cast card_le_card (filter_subset _ _)
  have hn : 3 ≤ (Fintype.card J:ℝ) := by exact_mod_cast hj
  simp only [hc,sum_const,card_univ,nsmul_eq_mul]
  rcases z with ⟨⟨i,a⟩⟩|⟨j⟩
  · simp only [fun j => panel_hit (B {j}) {j} i a (hs j i),hc,← mul_sum]
    linarith [mul_le_mul_of_nonneg_left (hf i a) hR.le]
  · simp only [panel_tag] at hb
    simp only [panel_tag,mem_singleton,hc,sum_ite_eq,mem_univ,if_true]
    linarith [mul_le_mul_of_nonneg_right hn hR.le]

end FranklQuadratic
#print axioms FranklQuadratic.grid_failure
end

/-
# An elementary quarter-frequency reduction for strict failures

Square a family and adjoin a point recording the OR of two copies of
one old point. While its rate p lies in (0,1/4], the replacement rate
2p−p² grows by a factor ≥7/4 and remains below a half.
-/
namespace FranklQuadratic
open Finset UnionClosed
universe u
variable {α : Type u} [DecidableEq α] {A : Finset (Finset α)} {x : α}

def joinRow (x : α) (T : Finset α × Finset α) : Finset ((α ⊕ α) ⊕ Unit) :=
  (T.1.disjSum T.2).disjSum (univ.filter fun _ => x ∈ T.1 ∨ x ∈ T.2)

def square (A : Finset (Finset α)) (x : α) := (A ×ˢ A).image (joinRow x)

lemma joinRow_inj (x : α) : Function.Injective (joinRow x) := by
  intro T U h
  have he := disjSum_inj.mp (disjSum_inj.mp h).1
  exact Prod.ext he.1 he.2

lemma square_card (A : Finset (Finset α)) (x : α) : #(square A x) = #A * #A := by
  rw [square,card_image_of_injective _ (joinRow_inj x),card_product]

lemma square_uc (uc : IsUnionClosed A) (x : α) : IsUnionClosed (square A x) := by
  intro X hX Y hY
  obtain ⟨⟨s,t⟩,hst,rfl⟩ := mem_image.mp hX
  obtain ⟨⟨u,v⟩,huv,rfl⟩ := mem_image.mp hY
  obtain ⟨hs,ht⟩ := mem_product.mp hst
  obtain ⟨hu,hv⟩ := mem_product.mp huv
  refine mem_image.mpr ⟨(s ∪ u,t ∪ v),mem_product.mpr ⟨uc _ hs _ hu,uc _ ht _ hv⟩,?_⟩
  ext z
  rcases z with (z|z)|z <;> simp only [joinRow,mem_union,inl_mem_disjSum,
    inr_mem_disjSum,mem_filter,mem_univ,true_and]
  tauto

lemma square_count (A : Finset (Finset α)) (x : α) :
    count (square A x) (.inr ()) + count A x * count A x = 2 * count A x * #A := by
  let U := A.filter (x ∉ ·)
  have hu : count A x + #U = #A := card_filter_add_card_filter_not _
  have h : count (square A x) (.inr ()) + #U * #U = #A * #A := by
    rw [count,square,filter_image,card_image_of_injective _ (joinRow_inj x)]
    have he : (A ×ˢ A).filter (fun T => Sum.inr () ∉ joinRow x T) = U ×ˢ U := by
      ext T
      simp only [U,joinRow,mem_filter,mem_product,inr_mem_disjSum,mem_univ,true_and]
      tauto
    rw [← card_product,← he,card_filter_add_card_filter_not,card_product]
  rw [← hu] at h ⊢
  nlinarith

lemma square_rare (ha : Rare A) (hx : 0 < count A x) (h : 4*count A x ≤ #A) :
    Rare (square A x) := by
  intro z
  rw [square_card]
  have hm : 0 < #A := by omega
  rcases z with (y|y)|⟨⟩
  · rw [count,square,filter_image,card_image_of_injective _ (joinRow_inj x)]
    simp only [joinRow,inl_mem_disjSum]
    rw [filter_product_left (p:=fun T : Finset α => y ∈ T),card_product,← mul_assoc]
    exact Nat.mul_lt_mul_of_pos_right (ha y) hm
  · rw [count,square,filter_image,card_image_of_injective _ (joinRow_inj x)]
    simp only [joinRow,inl_mem_disjSum,inr_mem_disjSum]
    rw [filter_product_right (q:=fun T : Finset α => y ∈ T),card_product,
      mul_comm (#A),← mul_assoc]
    exact Nat.mul_lt_mul_of_pos_right (ha y) hm
  nlinarith [square_count A x,Nat.mul_le_mul_right #A h]

lemma descend (N m c r : ℕ) (hc : 0 < c) (h : 4*c ≤ m) (hn : m ≤ (N+1)*c)
    (he : r+c*c = 2*c*m) : m*m ≤ N*r := by
  have hn3 : 3 ≤ N := by
    by_contra! hlt
    nlinarith
  have h1 : 7*(c*m) ≤ 4*r := by nlinarith
  have h2 : 4*(m*m) ≤ (4*N+4)*(c*m) := by nlinarith [Nat.mul_le_mul_right m hn]
  have h3 : 4*N+4 ≤ 7*N := by omega
  have h4 := h2.trans (Nat.mul_le_mul_right _ h3)
  nlinarith [Nat.mul_le_mul_left N h1]

def QuarterCase : Prop :=
  ∃ (β : Type u) (_ : DecidableEq β) (B : Finset (Finset β)) (y : β),
    IsUnionClosed B ∧ Rare B ∧ #B < 4 * count B y

lemma quarter_aux (N : ℕ) (uc : IsUnionClosed A) (ha : Rare A)
    (hx : 0 < count A x) (hn : #A ≤ N * count A x) : QuarterCase.{u} := by
  induction N generalizing α with
  | zero =>
    have := ha x
    omega
  | succ N ih =>
    by_cases h : #A < 4 * count A x
    · exact ⟨α,inferInstance,A,x,uc,ha,h⟩
    have hs := square_count A x
    have hd := descend N #A _ _ hx (le_of_not_gt h) hn hs
    have hp : 0 < count (square A x) (.inr ()) := by
      by_contra! he
      have : 0 < #A := by omega
      rw [Nat.eq_zero_of_le_zero he,mul_zero] at hd
      exact (Nat.mul_pos this this).not_ge hd
    exact ih (square_uc uc x) (square_rare ha hx (le_of_not_gt h)) hp
      (by rwa [square_card])

theorem quarter [Nonempty α] (uc : IsUnionClosed A) (ne : A ≠ {∅}) (ha : Rare A) :
    QuarterCase.{u} := by
  obtain ⟨i⟩ := ‹Nonempty α›
  have hn : A.Nonempty := card_pos.mp ((Nat.zero_le _).trans_lt (ha i))
  obtain ⟨s,hs,hs'⟩ : ∃ s ∈ A, s ≠ ∅ := by
    by_contra! he
    apply ne
    obtain ⟨s,hs⟩ := hn
    have he' : ∅ ∈ A := he s hs ▸ hs
    ext t
    rw [mem_singleton]
    exact ⟨he t,fun h => h.symm ▸ he'⟩
  obtain ⟨j,hj⟩ := nonempty_iff_ne_empty.mpr hs'
  have hp : 0 < count A j := card_pos.mpr ⟨s,mem_filter.mpr ⟨hs,hj⟩⟩
  exact quarter_aux #A uc ha hp (Nat.le_mul_of_pos_right _ hp)

end FranklQuadratic
#print axioms FranklQuadratic.quarter

/-
# A multiplicity cell with one visible maximal column

The marker is present whenever any private point is. One active label
can independently omit one of its own private points. Two distinct
active labels force the full private set by union.
-/
noncomputable section
namespace FranklQuadratic
open Finset

abbrev Cell (α J Z : Type*) := α ⊕ Option (J × Z)

variable {α J Z : Type*} [DecidableEq α] [DecidableEq J] [DecidableEq Z]
  [Fintype J] [Fintype Z]

def full (α J Z : Type*) [Fintype J] [Fintype Z] [DecidableEq α] [DecidableEq J]
    [DecidableEq Z] : Finset (Cell α J Z) := univ.image Sum.inr

def hole (α : Type*) [DecidableEq α] (w : J × Z) :=
  (full α J Z).erase (.inr (some w))

@[simp] lemma in_full (z : Option (J × Z)) :
    Sum.inr z ∈ full α J Z := by simp [full]

lemma hole_inj : Function.Injective (hole α (J:=J) (Z:=Z)) := by
  intro w z e
  by_contra h
  have hw : Sum.inr (some w) ∈ hole α z := by simp [hole,h]
  rw [← e] at hw
  simp [hole] at hw

lemma hole_ne (w : J × Z) : hole α w ≠ full α J Z := by
  intro e
  have hw := in_full (α:=α) (some w)
  rw [← e] at hw
  simp [hole] at hw

def high (α Z : Type*) [DecidableEq α] [DecidableEq Z] [Fintype Z] (D : Finset J) :
    Finset (Finset (Cell α J Z)) :=
  if D = ∅ then {∅} else insert (full α J Z)
    (((D.filter fun i => D = {i}) ×ˢ (univ : Finset Z)).image (hole α))

lemma high_mem {D : Finset J} {X : Finset (Cell α J Z)} (hd : D ≠ ∅) :
    X ∈ high α Z D ↔ X = full α J Z ∨
      ∃ i z, D = {i} ∧ X = hole α (i,z) := by
  rw [high,if_neg hd,mem_insert]
  apply or_congr_right
  constructor
  · intro h
    obtain ⟨⟨i,z⟩,hm,rfl⟩ := mem_image.mp h
    exact ⟨i,z,(mem_filter.mp (mem_product.mp hm).1).2,rfl⟩
  rintro ⟨i,z,rfl,rfl⟩
  exact mem_image.mpr ⟨(i,z),by simp,rfl⟩

lemma high_card (D : Finset J) :
    #(high α Z D) = if #D = 1 then Fintype.card Z + 1 else 1 := by
  by_cases hd : D = ∅
  · simp [hd,high]
  rw [high,if_neg hd,card_insert_of_notMem,card_image_of_injective _ hole_inj,
    card_product,card_univ]
  · by_cases h : #D = 1
    · obtain ⟨i,rfl⟩ := card_eq_one.mp h
      simp [filter_singleton]
    have he : D.filter (fun i => D = {i}) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      exact fun i hi => h (card_eq_one.mpr ⟨i,(mem_filter.mp hi).2⟩)
    simp [he,h]
  intro h
  obtain ⟨w,_,he⟩ := mem_image.mp h
  exact hole_ne w he

lemma high_ne (D : Finset J) : (high α Z D).Nonempty := by
  rw [← card_pos,high_card]
  split <;> omega

lemma high_sub {D : Finset J} {X : Finset (Cell α J Z)}
    (h : X ∈ high α Z D) : X ⊆ full α J Z := by
  by_cases hd : D = ∅
  · simp [high,hd] at h
    simp [h]
  rcases (high_mem hd).mp h with rfl|⟨i,z,_,rfl⟩
  · exact Subset.rfl
  exact erase_subset _ _

lemma high_marker {D : Finset J} {X : Finset (Cell α J Z)}
    (h : X ∈ high α Z D) {w : Cell α J Z} (hw : w ∈ X) :
    Sum.inr none ∈ X := by
  by_cases hd : D = ∅
  · simp [high,hd] at h
    simp [h] at hw
  rcases (high_mem hd).mp h with rfl|⟨i,z,_,rfl⟩ <;> simp [hole]

lemma hole_union {w z : J × Z} (h : w ≠ z) :
    hole α w ∪ hole α z = full α J Z := by
  apply Subset.antisymm (union_subset (erase_subset _ _) (erase_subset _ _))
  intro a ha
  by_cases e : a = .inr (some w)
  · subst a
    exact mem_union_right _ (mem_erase.mpr ⟨by simp [h],ha⟩)
  exact mem_union_left _ (mem_erase.mpr ⟨e,ha⟩)

lemma high_union {D E : Finset J} {X Y : Finset (Cell α J Z)}
    (h : X ∈ high α Z D) (g : Y ∈ high α Z E) : X ∪ Y ∈ high α Z (D ∪ E) := by
  by_cases hd : D = ∅
  · simp [high,hd] at h
    simpa [h,hd] using g
  by_cases he : E = ∅
  · simp [high,he] at g
    simpa [g,he] using h
  have hh : D ∪ E ≠ ∅ := by simp [hd]
  have hs := high_sub h
  have ht := high_sub g
  rw [high_mem hh]
  rcases (high_mem hd).mp h with rfl|⟨i,a,rfl,rfl⟩
  · exact .inl (union_eq_left.mpr ht)
  rcases (high_mem he).mp g with rfl|⟨j,b,rfl,rfl⟩
  · exact .inl (union_eq_right.mpr hs)
  by_cases e : (i,a) = (j,b)
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    exact .inr ⟨i,a,by simp,by simp⟩
  exact .inl (hole_union e)

lemma freq_le_one {β : Type*} [DecidableEq β] {A : Finset (Finset β)}
    (ha : A.Nonempty) (y : β) : freq A y ≤ 1 := by
  rw [freq,div_le_iff₀ (by exact_mod_cast card_pos.mpr ha : (0:ℝ) < #A),one_mul]
  exact_mod_cast card_le_card (filter_subset _ _)

lemma high_inactive (y : Cell α J Z) : freq (high α Z (∅ : Finset J)) y = 0 := by
  simp [freq,count,high]

end FranklQuadratic
#print axioms FranklQuadratic.high_union
#print axioms FranklQuadratic.high_card
end

/-
# Rounding the subsidy rate

At a point of frequency b/m between a quarter and a half, use a
floor(bt/m)-regular submatrix of the binary design. Every two rows
together have at least t/(8m) more marked directions than one row.
The small rounding error keeps every averaged frequency below a half.
-/
noncomputable section
namespace FranklQuadratic
open Finset UnionClosed

structure Budget (m b t s : ℕ) : Prop where
  quarter : m < 4 * b
  half : 2 * b < m
  large : 10 * m ≤ t
  lo : m * s ≤ b * t
  hi : b * t < m * (s+1)

variable {m b t s k : ℕ}

theorem budget (hq : m < 4*b) (hh : 2*b < m) (ht : 10*m ≤ t) :
    Budget m b t (b*t/m) := by
  refine ⟨hq,hh,ht,Nat.mul_div_le _ _,?_⟩
  have hm : 0 < m := by omega
  exact (Nat.div_lt_iff_lt_mul hm).mp (Nat.lt_succ_self _) |>.trans_eq (mul_comm _ _)

lemma Budget.tiny (h : Budget m b t s) : 3 ≤ t := by
  have := h.half
  have := h.large
  omega

lemma Budget.under (h : Budget m b t s) (hk : 2*k = t+1) : s ≤ k := by
  have hm : 0 < m := (Nat.zero_le _).trans_lt h.half
  apply Nat.le_of_mul_le_mul_left _ hm
  nlinarith [h.lo,Nat.mul_le_mul_right t h.half.le]

lemma Budget.excess (h : Budget m b t s) {n u : ℕ} (hu : 4*u = t+1) (hn : s+s ≤ n+u) :
    8*m*s + t ≤ 8*m*n := by
  have e1 : m*t + t ≤ 4*b*t := by
    have := Nat.mul_le_mul_right t (show m+1 ≤ 4*b from h.quarter)
    linarith
  have e2 := Nat.mul_le_mul_left m hu.le
  nlinarith [h.hi,h.large,Nat.mul_le_mul_left m hn]

lemma Budget.rate (h : Budget m b t s) {u v : ℝ} (hu : u ≤ 1) (hv : 0 ≤ v)
    (hc : 2 * (((m : ℝ) - b)*u + b*v) + 1 ≤ m) :
    2 * (((t : ℝ) - s)*u + s*v) + 1 ≤ t := by
  have hm : 0 < m := (Nat.zero_le _).trans_lt h.half
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have ht : 10 * (m : ℝ) ≤ t := by exact_mod_cast h.large
  have h1 : (m:ℝ)*s ≤ (b:ℝ)*t := by exact_mod_cast h.lo
  have h2 : (b:ℝ)*t < m*((s:ℝ)+1) := by exact_mod_cast h.hi
  have h3 := mul_le_mul_of_nonneg_left (show u-v ≤ 1 by linarith) (sub_nonneg.mpr h1)
  have h4 := mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg (α:=ℝ) t)
  apply le_of_mul_le_mul_left _ hm'
  linarith

variable {J : Type*} [Fintype J] [DecidableEq J]
  {R S : J → Finset J} {D : Finset J}

lemma Budget.mixed (h : Budget m b (Fintype.card J) s) (d : Design R k)
    (r : Regular S s) (sub : ∀ i, S i ⊆ R i) (hd : 2 ≤ #D) :
    8*m*s + Fintype.card J ≤ 8*m*#(D.biUnion S) := by
  obtain ⟨i,hi,j,hj,hij⟩ := one_lt_card.mp hd
  refine h.excess (d.inter hij) ?_
  have hu : S i ∪ S j ⊆ D.biUnion S :=
    union_subset (subset_biUnion_of_mem S hi) (subset_biUnion_of_mem S hj)
  have he : S i ∩ S j ⊆ R i ∩ R j := inter_subset_inter (sub i) (sub j)
  rw [← r.row i,show #(S i) + #(S i) = #(S i) + #(S j) from by rw [r.row,r.row],
    ← card_union_add_card_inter]
  exact Nat.add_le_add (card_le_card hu) (card_le_card he)

lemma sum_binary {ι : Type*} [Fintype ι] (p : ι → Prop) [DecidablePred p]
    (u v : ℝ) :
    (∑ i : ι, if p i then v else u) =
      ((Fintype.card ι:ℝ) - #{i | p i})*u + #{i | p i}*v := by
  calc
    _ = ∑ i : ι, (u + (if p i then (1:ℝ) else 0) * (v-u)) := by
      apply sum_congr rfl
      intro i _
      split <;> ring
    _ = _ := by
      rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,← sum_mul,sum_boole]
      ring

lemma prod_binary {ι : Type*} [Fintype ι] (p : ι → Prop) [DecidablePred p]
    (u v : ℝ) (hu : 0 < u) :
    (∏ i : ι, if p i then v else u) =
      u ^ Fintype.card ι * (v/u) ^ #{i | p i} := by
  calc
    _ = ∏ i : ι, u * (if p i then v/u else 1) := by
      apply prod_congr rfl
      intro i _
      split <;> field_simp
    _ = _ := by
      rw [prod_mul_distrib,prod_const,card_univ,← prod_filter,prod_const]

end FranklQuadratic
#print axioms FranklQuadratic.Budget.mixed
#print axioms FranklQuadratic.Budget.rate
end

/-
# Subsidy cells

Condition an existing strict failure on one point being absent or
present. These two slices are stable under Boolean OR. Their mixture at
the rounded rate has a strict frequency gap in every coordinate.
-/
noncomputable section
namespace FranklQuadratic
open Finset UnionClosed

variable {α J Z : Type*} [DecidableEq α] [DecidableEq J] [DecidableEq Z]
  {A : Finset (Finset α)} {x : α}

structure Base (A : Finset (Finset α)) (x : α) : Prop where
  uc : IsUnionClosed A
  rare : Rare A
  quarter : #A < 4 * count A x

def cut (A : Finset (Finset α)) (x : α) (b : Bool) :=
  if b then A.filter (x ∈ ·) else A.filter (x ∉ ·)

def liftRow (J Z : Type*) [DecidableEq J] [DecidableEq Z] (X : Finset α) :
    Finset (Cell α J Z) := X.image Sum.inl

def subsidy (J Z : Type*) [DecidableEq J] [DecidableEq Z] (A : Finset (Finset α))
    (x : α) (b : Bool) := (cut A x b).image (liftRow J Z)

lemma liftRow_inj : Function.Injective (liftRow J Z (α:=α)) := image_injective Sum.inl_injective

lemma cut_mem {X : Finset α} {b : Bool} :
    X ∈ cut A x b ↔ X ∈ A ∧ (x ∈ X ↔ b = true) := by
  cases b <;> simp [cut]

lemma cut_size (A : Finset (Finset α)) (x : α) :
    #(cut A x false) + count A x = #A := by
  rw [add_comm]
  exact card_filter_add_card_filter_not (fun X => x ∈ X)

lemma Base.both (h : Base A x) :
    0 < count A x ∧ count A x < #(cut A x false) := by
  have := h.quarter
  have := h.rare x
  have := cut_size A x
  omega

lemma subsidy_card (J Z : Type*) [DecidableEq J] [DecidableEq Z] (A : Finset (Finset α))
    (x : α) (b : Bool) : #(subsidy J Z A x b) = #(cut A x b) :=
  card_image_of_injective _ liftRow_inj

lemma Base.subsidy_ne (h : Base A x) (b : Bool) : (subsidy J Z A x b).Nonempty := by
  rw [← card_pos,subsidy_card]
  cases b
  · exact h.both.1.trans h.both.2
  exact h.both.1

lemma subsidy_union (uc : IsUnionClosed A) {b c : Bool} {X Y : Finset (Cell α J Z)}
    (hx : X ∈ subsidy J Z A x b) (hy : Y ∈ subsidy J Z A x c) :
    X ∪ Y ∈ subsidy J Z A x (b || c) := by
  obtain ⟨U,hu,rfl⟩ := mem_image.mp hx
  obtain ⟨V,hv,rfl⟩ := mem_image.mp hy
  obtain ⟨hu,eu⟩ := cut_mem.mp hu
  obtain ⟨hv,ev⟩ := cut_mem.mp hv
  exact mem_image.mpr ⟨U ∪ V,cut_mem.mpr ⟨uc U hu V hv,by simp [eu,ev]⟩,image_union _ _⟩

lemma subsidy_support {X : Finset (Cell α J Z)} {w : Cell α J Z} {b : Bool}
    (h : X ∈ subsidy J Z A x b) (hw : w ∈ X) :
    ∃ y ∈ A.biUnion id, w = Sum.inl y := by
  obtain ⟨U,hu,rfl⟩ := mem_image.mp h
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hw
  exact ⟨y,mem_biUnion.mpr ⟨U,(cut_mem.mp hu).1,hy⟩,rfl⟩

lemma Base.subsidy_hits (h : Base A x) (y : Cell α J Z) :
    2 * (count (subsidy J Z A x false) y + count (subsidy J Z A x true) y) < #A := by
  have hd : Disjoint (subsidy J Z A x false) (subsidy J Z A x true) := by
    apply disjoint_left.mpr
    intro U hu hv
    obtain ⟨W,hw,rfl⟩ := mem_image.mp hu
    obtain ⟨V,hm,he⟩ := mem_image.mp hv
    obtain rfl := liftRow_inj he
    simp [cut_mem] at hw hm
    exact hw.2 hm.2
  have he : subsidy J Z A x false ∪ subsidy J Z A x true = A.image (liftRow J Z) := by
    rw [subsidy,subsidy,← image_union]
    congr 1
    ext X
    simp [cut_mem]
    tauto
  rw [count,count,← card_union_of_disjoint (hd.mono (filter_subset _ _) (filter_subset _ _)),
    ← filter_union,he,filter_image,card_image_of_injective _ liftRow_inj]
  rcases y with y|y
  · simpa [liftRow,count] using h.rare y
  simpa [liftRow] using ((Nat.zero_le _).trans_lt (h.rare x))

lemma Base.subsidy_rate (h : Base A x) (y : Cell α J Z) :
    2 * (((#A:ℝ) - count A x)*freq (subsidy J Z A x false) y +
      count A x * freq (subsidy J Z A x true) y) + 1 ≤ #A := by
  have he (b : Bool) : (#(cut A x b) : ℝ) * freq (subsidy J Z A x b) y =
      count (subsidy J Z A x b) y := by
    rw [freq,← subsidy_card J Z A x b]
    exact mul_div_cancel₀ _ (by exact_mod_cast (card_pos.mpr (h.subsidy_ne b)).ne')
  have hz : (#A:ℝ) - count A x = #(cut A x false) := by
    have hq : (#(cut A x false):ℝ) + count A x = #A := by exact_mod_cast cut_size A x
    linarith
  rw [hz,he false,show count A x = #(cut A x true) by rfl,he true]
  exact_mod_cast h.subsidy_hits y

variable [Fintype J] {S : J → Finset J} {s : ℕ}

def funded (Z : Type*) [DecidableEq Z] (A : Finset (Finset α)) (x : α)
    (S : J → Finset J) (D : Finset J) (v : J) :=
  subsidy J Z A x (decide (v ∈ D.biUnion S))

omit [Fintype J] in
lemma funded_union (uc : IsUnionClosed A) {D E : Finset J} {v : J}
    {X Y : Finset (Cell α J Z)} (hx : X ∈ funded Z A x S D v)
    (hy : Y ∈ funded Z A x S E v) : X ∪ Y ∈ funded Z A x S (D ∪ E) v := by
  unfold funded at *
  have he : decide (v ∈ (D ∪ E).biUnion S) =
      (decide (v ∈ D.biUnion S) || decide (v ∈ E.biUnion S)) := by
    by_cases h : v ∈ D.biUnion S <;> simp [union_biUnion,h]
  rw [he]
  exact subsidy_union uc hx hy

lemma Base.funded_gap (h : Base A x) (r : Regular S s)
    (g : Budget #A (count A x) (Fintype.card J) s) (v : J) (y : Cell α J Z) :
    2 * ∑ i, freq (funded Z A x S {i} v) y + 1 ≤ (Fintype.card J : ℝ) := by
  have he (i : J) : freq (funded Z A x S {i} v) y =
      if v ∈ S i then freq (subsidy J Z A x true) y else freq (subsidy J Z A x false) y := by
    by_cases e : v ∈ S i <;> simp [funded,e]
  simp only [he]
  rw [sum_binary,r.col]
  exact g.rate (freq_le_one (h.subsidy_ne false) y) (by unfold freq; positivity)
    (h.subsidy_rate y)

end FranklQuadratic
#print axioms FranklQuadratic.Base.funded_gap
end

/-
# Singleton and mixed tag volumes

Mixing labels gains at most four high cells. It forces a linear
number of extra small subsidy cells. A fixed replication count makes
this cost large enough to dominate the number of all tags.
-/
noncomputable section
namespace FranklQuadratic
open Finset

def copies (m L : ℕ) := 8*m*L

def weight (t m L u n : ℕ) (a q : ℝ) : ℝ :=
  ((2:ℝ)^t)^u * (a^t*q^n)^(copies m L)

variable {t m L u n s : ℕ} {a q : ℝ}

lemma high_cost (ht : 1 ≤ t) (hu : u ≤ t+3) :
    (4:ℝ)^t * (2^t)^u ≤ 64^t * (2^t)^(t-1) := by
  have he : (4:ℝ)^t * (2^t)^4 = 64^t := by
    rw [← pow_mul,mul_comm t 4,pow_mul,← mul_pow]
    norm_num
  calc
    _ ≤ 4^t * ((2:ℝ)^t)^(4+(t-1)) := by
      have h1 : (1:ℝ) ≤ 2^t := one_le_pow₀ (by norm_num)
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1 (by omega)) (by positivity)
    _ = _ := by rw [pow_add,← mul_assoc,he]

lemma subsidy_cost (ha : 0 ≤ a) (hq : 0 ≤ q) (hq' : q < 1) (hL : 64*q^L ≤ 1)
    (hn : 8*m*s + t ≤ 8*m*n) :
    (64:ℝ)^t * (a^t*q^n)^(copies m L) ≤ (a^t*q^s)^(copies m L) := by
  have he : s*copies m L + L*t ≤ n*copies m L := by
    unfold copies
    linarith [Nat.mul_le_mul_right L hn]
  have hm : (64:ℝ)^t * (q^L)^t ≤ 1 := by
    rw [← mul_pow]
    exact pow_le_one₀ (by positivity) hL
  have hv := pow_le_pow_of_le_one hq hq'.le he
  rw [pow_add,pow_mul q L] at hv
  rw [mul_pow,mul_pow,← pow_mul q n,← pow_mul q s]
  calc
    _ ≤ 64^t * ((a^t)^(copies m L) * (q^(s*copies m L) * (q^L)^t)) := by
      gcongr
    _ = ((a^t)^(copies m L) * q^(s*copies m L)) * (64^t*(q^L)^t) := by ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity) hm

lemma weight_bound (ha : 0 ≤ a) (hq : 0 ≤ q) (hq' : q < 1) (hL : 64*q^L ≤ 1)
    (ht : 1 ≤ t) (hu : u ≤ t+3) (hn : 8*m*s + t ≤ 8*m*n) :
    4^t * weight t m L u n a q ≤ weight t m L (t-1) s a q := by
  unfold weight
  rw [← mul_assoc]
  refine (mul_le_mul_of_nonneg_right (high_cost ht hu) (by positivity)).trans ?_
  rw [mul_comm ((64:ℝ)^t),mul_assoc]
  exact mul_le_mul_of_nonneg_left (subsidy_cost ha hq hq' hL hn) (by positivity)

lemma weight_lower (m L : ℕ) (ha : 1 ≤ a) (hq : 0 ≤ q) (hb : 1 ≤ a*q) (hs : s ≤ t) :
    (2:ℝ)^(t*(t-1)) ≤ weight t m L (t-1) s a q := by
  have h1 : 1 ≤ a^t*q^s := calc
    _ ≤ (a*q)^s := one_le_pow₀ hb
    _ = a^s*q^s := mul_pow _ _ _
    _ ≤ a^t*q^s := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ ha hs) (by positivity)
  rw [weight,pow_mul]
  exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ h1)

variable {J : Type*} [Fintype J] [DecidableEq J]

lemma other_tags {V : Finset J → ℝ} {R : ℝ} (hr : 0 < R)
    (ht : 3 ≤ Fintype.card J)
    (h : ∀ D, #D ≠ 1 → 4^(Fintype.card J) * V D ≤ R) :
    2 * ∑ D ∈ others J, V D < R := by
  let t := Fintype.card J
  have he : #(others J) ≤ 2^t := by
    have hh := card_le_univ (others J)
    simpa [t] using hh
  have h2 : (2:ℝ) < 2^t := by
    have ht' : 3 ≤ t := ht
    exact lt_of_lt_of_le (by norm_num : (2:ℝ) < 2^3)
      (pow_le_pow_right₀ (by norm_num) ht')
  have hs : (4:ℝ)^t * ∑ D ∈ others J, V D ≤ (2:ℝ)^t * R := by
    rw [mul_sum]
    calc
      _ ≤ ∑ _ ∈ others J, R := sum_le_sum fun D hd => h D (mem_filter.mp hd).2
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast he) hr.le
  have hd : (4:ℝ)^t = 2^t * 2^t := by rw [← mul_pow]; norm_num
  rw [hd,mul_assoc] at hs
  have h3 := le_of_mul_le_mul_left hs (by positivity : (0:ℝ)<2^t)
  by_cases h4 : 0 < ∑ D ∈ others J, V D
  · exact (mul_lt_mul_of_pos_right h2 h4).trans_le h3
  linarith

end FranklQuadratic
#print axioms FranklQuadratic.weight_bound
#print axioms FranklQuadratic.other_tags
end

/-
# The product for a fixed design

Each tag is a nonempty subset of labels. Its block is the product of
the high cells on all signed directions and repeated subsidy cells.
-/
noncomputable section
namespace FranklQuadratic
open Finset UnionClosed

abbrev Private (J : Type) [Fintype J] := Fin (2^Fintype.card J - 1)
abbrev Point (α : Type*) (J : Type) [Fintype J] := Cell α J (Private J)
abbrev Slot (J : Type) (m L : ℕ) := (J × Bool) ⊕ (Fin (copies m L) × J)

variable {α : Type*} [DecidableEq α] {J : Type} [Fintype J] [DecidableEq J]
  {A : Finset (Finset α)} {x : α} {R S : J → Finset J} {f : J → J}
  {k s L : ℕ}

def ratio (A : Finset (Finset α)) (x : α) := (count A x:ℝ) / #(cut A x false)

lemma Base.ratio_pos (h : Base A x) : 0 < ratio A x :=
  div_pos (by exact_mod_cast h.both.1) (by exact_mod_cast h.both.1.trans h.both.2)

lemma Base.ratio_lt (h : Base A x) : ratio A x < 1 :=
  (div_lt_one (by exact_mod_cast h.both.1.trans h.both.2 :
    (0:ℝ) < #(cut A x false))).mpr (by exact_mod_cast h.both.2)

lemma Base.choose_L (h : Base A x) : ∃ L : ℕ, 64 * ratio A x ^ L ≤ 1 := by
  obtain ⟨L,hL⟩ := exists_pow_lt_of_lt_one (by norm_num : (0:ℝ) < 1/64) h.ratio_lt
  exact ⟨L,by linarith⟩

structure Scheme (A : Finset (Finset α)) (x : α) (R S : J → Finset J) (f : J → J)
    (k s L : ℕ) : Prop extends Base A x where
  design : Design R k
  matching : Matched R f
  regular : Regular S s
  sub : ∀ i, S i ⊆ R i
  rates : Budget #A (count A x) (Fintype.card J) s
  damp : 64 * ratio A x ^ L ≤ 1

def blocks (A : Finset (Finset α)) (x : α) (R S : J → Finset J) (f : J → J)
    (L : ℕ) (D : Finset J) : Slot J #A L → Finset (Finset (Point α J))
  | .inl q => if D = ∅ then ∅ else high α (Private J) (side R f D q)
  | .inr p => if D = ∅ then ∅ else funded (Private J) A x S D p.2

lemma blocks_stable (uc : IsUnionClosed A) (x : α) (R S : J → Finset J) (f : J → J)
    (L : ℕ) : Stable (blocks A x R S f L) := by
  intro D E l X hx Y hy
  by_cases hd : D = ∅
  · cases l <;> simp [blocks,hd] at hx
  by_cases he : E = ∅
  · cases l <;> simp [blocks,he] at hy
  have hde : D ∪ E ≠ ∅ := by simp [hd]
  cases l <;> simp only [blocks,hd,he,hde,↓reduceIte] at hx hy ⊢
  · rw [side_union]
    exact high_union hx hy
  exact funded_union uc hx hy

lemma Base.blocks_ne (h : Base A x) (R S : J → Finset J) (f : J → J) (L : ℕ)
    (i : J) (l : Slot J #A L) : (blocks A x R S f L {i} l).Nonempty := by
  cases l <;> simp only [blocks,singleton_ne_empty,↓reduceIte]
  · exact high_ne _
  exact h.subsidy_ne _

lemma Base.subsidy_volume (h : Base A x) (S : J → Finset J) (D : Finset J) :
    (∏ v, (#(funded (Private J) A x S D v):ℝ)) =
      (#(cut A x false):ℝ) ^ Fintype.card J * ratio A x ^ #(D.biUnion S) := by
  have he (v : J) : (#(funded (Private J) A x S D v):ℝ) =
      if v ∈ D.biUnion S then (count A x:ℝ) else #(cut A x false) := by
    by_cases e : v ∈ D.biUnion S <;> simp [funded,e,subsidy_card,count,cut]
  simp only [he]
  rw [prod_binary _ _ _ (by exact_mod_cast h.both.1.trans h.both.2)]
  rw [show ({v | v ∈ D.biUnion S} : Finset J) = D.biUnion S from by ext v; simp]
  rfl

lemma high_volume (α : Type*) [DecidableEq α] (R : J → Finset J) (f : J → J)
    (D : Finset J) :
    (∏ q, (#(high α (Private J) (side R f D q)):ℝ)) =
      ((2:ℝ) ^ Fintype.card J) ^ singles R f D := by
  have hp : Fintype.card (Private J) + 1 = 2^Fintype.card J := by
    rw [Fintype.card_fin]
    exact Nat.sub_add_cancel (Nat.one_le_pow _ _ (by norm_num))
  simp only [high_card,hp,Nat.cast_ite,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one]
  rw [← prod_filter,prod_const]
  rfl

lemma Base.volume_eq (h : Base A x) (R S : J → Finset J) (f : J → J) (L : ℕ)
    {D : Finset J} (hd : D ≠ ∅) :
    volume (blocks A x R S f L D) =
      weight (Fintype.card J) #A L (singles R f D) #(D.biUnion S)
        #(cut A x false) (ratio A x) := by
  rw [volume,Fintype.prod_sum_type]
  simp only [blocks,hd,↓reduceIte]
  rw [high_volume,Fintype.prod_prod_type]
  simp only [h.subsidy_volume,prod_const,card_univ,Fintype.card_fin]
  rfl

def mainMass (J : Type) [Fintype J] (A : Finset (Finset α)) (x : α) (s L : ℕ) :=
  weight (Fintype.card J) #A L (Fintype.card J-1) s #(cut A x false) (ratio A x)

lemma Scheme.singleton (e : Scheme A x R S f k s L) (i : J) :
    volume (blocks A x R S f L {i}) = mainMass J A x s L := by
  rw [e.toBase.volume_eq _ _ _ _ (singleton_ne_empty _),e.matching.one_singles,
    singleton_biUnion,e.regular.row]
  rfl

lemma Scheme.mass_lower (e : Scheme A x R S f k s L) :
    (2:ℝ)^(Fintype.card J*(Fintype.card J-1)) ≤ mainMass J A x s L := by
  have ha : (1:ℝ) ≤ #(cut A x false) := by exact_mod_cast e.both.1.trans e.both.2
  have hb : (1:ℝ) ≤ #(cut A x false) * ratio A x := by
    rw [ratio,mul_div_cancel₀ _ (by linarith : (#(cut A x false):ℝ) ≠ 0)]
    exact_mod_cast e.both.1
  have hs := e.rates.under e.design.twice
  have ht := e.design.twice
  exact weight_lower _ _ ha e.ratio_pos.le hb (by omega)

lemma Scheme.mass_pos (e : Scheme A x R S f k s L) : 0 < mainMass J A x s L :=
  lt_of_lt_of_le (by positivity) e.mass_lower

lemma Scheme.negligible (e : Scheme A x R S f k s L) :
    2 * ∑ D ∈ others J, volume (blocks A x R S f L D) < mainMass J A x s L := by
  apply other_tags e.mass_pos e.rates.tiny
  intro D hD
  have ht := e.rates.tiny
  by_cases hd : D = ∅
  · obtain ⟨i⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card J by omega)
    have hv : volume (blocks A x R S f L D) = 0 := by
      apply prod_eq_zero (mem_univ (Sum.inl (i,true) : Slot J #A L))
      simp [blocks,hd]
    rw [hv,mul_zero]
    exact e.mass_pos.le
  have hn : 2 ≤ #D := by have := card_pos.mpr (nonempty_iff_ne_empty.mpr hd); omega
  rw [e.toBase.volume_eq _ _ _ _ hd]
  exact weight_bound (Nat.cast_nonneg _) e.ratio_pos.le e.ratio_lt e.damp
    (by omega) (e.design.mixed_singles e.matching hn) (e.rates.mixed e.design e.regular e.sub hn)

end FranklQuadratic
#print axioms FranklQuadratic.Scheme.negligible
#print axioms FranklQuadratic.Scheme.mass_lower
end

/-
# Mass, rarity and maximal columns of the amplified family

The only possible maximal columns are represented by tag points, one
marker per signed direction, and old support points on each subsidy copy.
-/
noncomputable section
namespace FranklQuadratic
set_option synthInstance.maxSize 512
open Finset UnionClosed
open FranklDimension (Dominates incidence columns maximalColumns)

variable {α : Type*} [DecidableEq α] {J : Type} [Fintype J] [DecidableEq J]
  {A : Finset (Finset α)} {x : α} {R S : J → Finset J} {f : J → J}
  {k s L : ℕ}

lemma maximal_le {H : Finset α} (h : Dominates A H) : #(maximalColumns A) ≤ #H := by
  suffices maximalColumns A ⊆ H.image (incidence A) from (card_le_card this).trans card_image_le
  intro C hC
  obtain ⟨hc,hmax⟩ := mem_filter.mp hC
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hc
  obtain ⟨v,hv,hd⟩ := h u hu
  have he : v ∈ A.biUnion id := by
    obtain ⟨X,hx,hu'⟩ := mem_biUnion.mp hu
    exact mem_biUnion.mpr ⟨X,hx,hd X hx hu'⟩
  refine mem_image.mpr ⟨v,hv,hmax (incidence A v) (mem_image_of_mem _ he) ?_⟩
  intro X hX
  obtain ⟨hx,hu'⟩ := mem_filter.mp hX
  exact mem_filter.mpr ⟨hx,hd X hx hu'⟩

abbrev Ground (α : Type*) (J : Type) [Fintype J] (m L : ℕ) :=
  (Slot J m L × Point α J) ⊕ J

def visible (A : Finset (Finset α)) (J : Type) [Fintype J] [DecidableEq J] (L : ℕ) :
    Finset (Ground α J #A L) :=
  (univ.image Sum.inr ∪
    univ.image (fun q => Sum.inl (Sum.inl q,Sum.inr none))) ∪
  ((univ : Finset (Fin (copies #A L) × J)) ×ˢ A.biUnion id).image
    (fun p => Sum.inl (Sum.inr p.1,Sum.inl p.2))

def scale (A : Finset (Finset α)) (L : ℕ) := 3 + copies #A L * #(A.biUnion id)

lemma visible_card (A : Finset (Finset α)) (J : Type) [Fintype J] [DecidableEq J] (L : ℕ) :
    #(visible A J L) ≤ scale A L * Fintype.card J := by
  unfold visible
  refine (card_union_le _ _).trans ((Nat.add_le_add
    ((card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)) card_image_le).trans ?_)
  simp only [card_product,card_univ,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin,scale]
  exact le_of_eq (by ring)

lemma dominated (A : Finset (Finset α)) (x : α) (R S : J → Finset J) (f : J → J) (L : ℕ) :
    Dominates (grid (blocks A x R S f L)) (visible A J L) := by
  intro w hw
  rcases w with ⟨⟨q|p,y⟩⟩|⟨i⟩
  · refine ⟨.inl (.inl q,.inr none),mem_union_left _
      (mem_union_right _ (mem_image_of_mem _ (mem_univ q))),?_⟩
    intro X hx hy
    obtain ⟨D,_,hd⟩ := mem_biUnion.mp hx
    obtain ⟨T,ht,rfl⟩ := mem_image.mp hd
    rw [pack_left] at hy ⊢
    have hm := Fintype.mem_piFinset.mp ht (.inl q)
    rw [blocks] at hm
    split at hm
    · simp at hm
    exact high_marker hm hy
  · obtain ⟨X,hx,hy⟩ := mem_biUnion.mp hw
    obtain ⟨D,_,hd⟩ := mem_biUnion.mp hx
    obtain ⟨T,ht,rfl⟩ := mem_image.mp hd
    have hm := Fintype.mem_piFinset.mp ht (.inr p)
    rw [blocks] at hm
    split at hm
    · simp at hm
    obtain ⟨a,ha,rfl⟩ := subsidy_support hm ((pack_left _ _ _ _).mp hy)
    exact ⟨_,mem_union_right _ (mem_image_of_mem _
      (show (p,a) ∈ (univ ×ˢ A.biUnion id) from mem_product.mpr ⟨mem_univ _,ha⟩)),
      fun _ _ h => h⟩
  exact ⟨_,mem_union_left _ (mem_union_left _ (mem_image_of_mem _ (mem_univ i))),fun _ _ h => h⟩

lemma Scheme.gap (e : Scheme A x R S f k s L) (l : Slot J #A L) (y : Point α J) :
    2 * ∑ i : J, freq (blocks A x R S f L {i} l) y + 1 ≤ (Fintype.card J:ℝ) := by
  cases l with
  | inl q =>
    have hu : (∑ i : J, freq (blocks A x R S f L {i} (.inl q)) y) ≤
        (#{i | active R f i q} : ℝ) := by
      rw [← sum_boole]
      refine sum_le_sum fun i _ => ?_
      by_cases h : active R f i q
      · rw [if_pos h]
        exact freq_le_one (e.blocks_ne R S f L i _) y
      simp [blocks,side_one,h,high_inactive]
    have hh : 2 * (#{i | active R f i q} : ℝ) + 1 = Fintype.card J := by
      exact_mod_cast e.design.active_count e.matching q
    linarith
  | inr p =>
    simp only [blocks,singleton_ne_empty,↓reduceIte]
    exact e.funded_gap e.regular e.rates p.2 y

lemma Scheme.rare_grid (e : Scheme A x R S f k s L) :
    Rare (grid (blocks A x R S f L)) := by
  intro z
  exact_mod_cast grid_failure e.rates.tiny e.mass_pos e.singleton
    (e.blocks_ne R S f L) e.negligible e.gap z

lemma Scheme.big (e : Scheme A x R S f k s L) :
    2^(Fintype.card J*(Fintype.card J-1)) ≤ #(grid (blocks A x R S f L)) := by
  have ht := e.rates.tiny
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card J by omega)
  have he : panel (blocks A x R S f L {i}) {i} ⊆ grid (blocks A x R S f L) :=
    fun _ h => mem_biUnion.mpr ⟨{i},mem_univ _,h⟩
  have hh := e.mass_lower
  rw [← e.singleton i,← panel_card _ {i}] at hh
  exact (show 2^(Fintype.card J*(Fintype.card J-1)) ≤ #(panel (blocks A x R S f L {i}) {i})
    from by exact_mod_cast hh).trans (card_le_card he)

theorem Scheme.result (e : Scheme A x R S f k s L) :
    ∃ F : Finset (Finset (Ground α J #A L)), IsUnionClosed F ∧ Rare F ∧
      2^(Fintype.card J*(Fintype.card J-1)) ≤ #F ∧
      #(maximalColumns F) ≤ scale A L * Fintype.card J :=
  ⟨_,grid_uc (blocks_stable e.uc x R S f L),e.rare_grid,e.big,
    (maximal_le (dominated A x R S f L)).trans (visible_card A J L)⟩

end FranklQuadratic
#print axioms FranklQuadratic.Scheme.result
end

/-
# The subquadratic maximal-column bound is equivalent to Frankl

All quantification is over arbitrary ground types in a fixed universe.
The integer-power formulation avoids choosing a logarithm convention.
-/
namespace FranklQuadratic
open Finset UnionClosed
open FranklDimension (incidence maximalColumns maximal_bound)
universe u
set_option synthInstance.maxSize 1024

/-- The unrestricted statement of the union-closed sets conjecture. -/
def Frankl : Prop :=
  ∀ (α : Type u) [Nonempty α] [DecidableEq α] (A : Finset (Finset α)),
    A ≠ {∅} → IsUnionClosed A → ∃ i : α, (1 / 2 : ℚ) * #A ≤ #{X ∈ A | i ∈ X}

/-- For strict failures with r distinct maximal columns, log₂ #A = o(r²).
For each k the inequality is only required for all sufficiently large r. -/
def Subquadratic : Prop :=
  ∀ k : ℕ, ∃ N : ℕ, ∀ (α : Type u) [Nonempty α] [DecidableEq α]
    (A : Finset (Finset α)), A ≠ {∅} → IsUnionClosed A → Rare A →
    N ≤ #(maximalColumns A) → #A^k ≤ 2^(#(maximalColumns A)^2)

lemma base_of_failure (h : ¬ Frankl.{u}) : QuarterCase.{u} := by
  unfold Frankl at h
  push Not at h
  obtain ⟨α,hn,hd,A,ne,uc,hl⟩ := h
  apply quarter uc ne
  intro i
  have he : 2 * (count A i:ℚ) < #A := by
    unfold count
    linarith [hl i]
  exact_mod_cast he

lemma many_labels (d : ℕ) : d ≤ Fintype.card (Label d) := by
  have h : d < 2^d := by
    induction d with
    | zero => decide
    | succ d ih => rw [pow_succ]; omega
  have := label_card d
  omega

lemma nontrivial_size {α : Type*} {A : Finset (Finset α)} {t : ℕ} (ht : 3 ≤ t)
    (hs : 2^(t*(t-1)) ≤ #A) : A ≠ {∅} := by
  intro h
  rw [h,card_singleton] at hs
  have hh : 0 < t * (t-1) := Nat.mul_pos (by omega) (by omega)
  exact (one_lt_pow₀ (by decide : 1 < (2:ℕ)) hh.ne').not_ge hs

/-- One strict failure produces other strict failures with unbounded size
and a fixed positive quadratic rate in their maximal-column count. -/
theorem amplification (h : ¬ Frankl.{u}) :
    ∃ C : ℕ, 0 < C ∧ ∀ T : ℕ, ∃ t : ℕ, T+3 ≤ t ∧
    ∃ (β : Type u) (_ : Nonempty β) (_ : DecidableEq β) (F : Finset (Finset β)),
      F ≠ {∅} ∧ IsUnionClosed F ∧ Rare F ∧ 2^(t*(t-1)) ≤ #F ∧
      #(maximalColumns F) ≤ C*t := by
  obtain ⟨α,hd,A,x,uc,ha,hq⟩ := base_of_failure h
  have base : Base A x := ⟨uc,ha,hq⟩
  obtain ⟨L,hL⟩ := base.choose_L
  refine ⟨scale A L,by unfold scale; omega,?_⟩
  intro T
  let d := T+3+10*#A
  let J := Label d
  have ht : d ≤ Fintype.card J := many_labels d
  have ht' : T+3 ≤ Fintype.card J := (Nat.le_add_right _ _).trans ht
  have hj : 10*#A ≤ Fintype.card J := (Nat.le_add_left _ _).trans ht
  have dr := binaryDesign d (by unfold d; omega)
  have hb := budget hq (ha x) hj
  have hk : 0 < 2^d/2 := by
    have he := dr.twice
    omega
  obtain ⟨f,hf,hr⟩ := dr.toRegular.matching hk
  obtain ⟨S,hs,sub⟩ := dr.toRegular.down (hb.under dr.twice)
  have e : Scheme A x marks S f (2^d/2) (count A x * Fintype.card J / #A) L :=
    ⟨base,dr,⟨hf,hr⟩,hs,sub,hb,hL⟩
  obtain ⟨F,hu,hrare,hm,hl⟩ := e.result
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card J by omega)
  exact ⟨Fintype.card J,ht',Ground α J #A L,⟨.inr i⟩,inferInstance,F,
    nontrivial_size (show 3 ≤ Fintype.card J by omega) hm,hu,hrare,hm,hl⟩

lemma exponent_lower {C r t : ℕ} (hc : 0 < C) (ht : 3 ≤ t) (hr : r ≤ C*t) :
    r^2 < t*(t-1)*(2*C^2) := by
  have hh : t < 2*(t-1) := by omega
  have hm := Nat.mul_lt_mul_of_pos_left hh (by omega : 0 < t)
  calc
    _ ≤ (C*t)^2 := Nat.pow_le_pow_left hr _
    _ = t*t * C^2 := by ring
    _ < t*(2*(t-1))*C^2 := Nat.mul_lt_mul_of_pos_right hm (by positivity)
    _ = _ := by ring

/-- The quantitative contrapositive with arbitrarily many maximal columns. -/
theorem quadratic_failures (h : ¬ Frankl.{u}) :
    ∃ k : ℕ, 0 < k ∧ ∀ N : ℕ,
    ∃ (β : Type u) (_ : Nonempty β) (_ : DecidableEq β) (F : Finset (Finset β)),
      F ≠ {∅} ∧ IsUnionClosed F ∧ Rare F ∧ N ≤ #(maximalColumns F) ∧
      2^(#(maximalColumns F)^2) < #F^k := by
  obtain ⟨C,hc,H⟩ := amplification h
  refine ⟨2*C^2,by positivity,?_⟩
  intro N
  obtain ⟨t,ht,β,hn,hd,F,hne,hu,hrare,hm,hl⟩ := H N
  have hupper := maximal_bound hu (fun j => (hrare j).le)
  have hlower := (Nat.pow_le_pow_iff_right (by decide : 1 < (2:ℕ))).mp (hm.trans hupper)
  have hr : N ≤ #(maximalColumns F) := by
    by_contra! hh
    have he : #(maximalColumns F)^2 < t*(t-1) := by
      rw [sq]
      exact Nat.mul_lt_mul_of_lt_of_le (by omega) (by omega) (by omega)
    exact he.not_ge hlower
  refine ⟨β,hn,hd,F,hne,hu,hrare,hr,?_⟩
  have he := exponent_lower hc (by omega) hl
  have hpow := Nat.pow_lt_pow_right (by decide : 1 < (2:ℕ)) he
  rw [pow_mul 2 (t*(t-1))] at hpow
  exact hpow.trans_le (Nat.pow_le_pow_left hm _)

/-- Any uniform little-o improvement on the quadratic exponent for strict
failures proves the unrestricted conjecture in the same universe. -/
theorem frankl_iff_subquadratic : Frankl.{u} ↔ Subquadratic.{u} := by
  constructor
  · intro h k
    refine ⟨0,?_⟩
    intro α hn hd A ne uc ha _
    obtain ⟨i,hi⟩ := h α A ne uc
    have hh : 2 * (count A i:ℚ) < #A := by exact_mod_cast ha i
    unfold count at hh
    linarith
  intro hs
  by_contra h
  obtain ⟨k,_,hk⟩ := quadratic_failures h
  obtain ⟨N,hN⟩ := hs k
  obtain ⟨β,hn,hd,F,hne,hu,hr,hl,hf⟩ := hk N
  exact hf.not_ge (hN β F hne hu hr hl)

end FranklQuadratic
#print axioms FranklQuadratic.amplification
#print axioms FranklQuadratic.quadratic_failures
#print axioms FranklQuadratic.frankl_iff_subquadratic
