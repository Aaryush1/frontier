import FormalConjectures.Wikipedia.UnionClosed

/-!
# Equivalence and equality cases for Frankl's conjecture

OpenAI GPT-6 with subagents, December 2026. The product and trace
argument follows Long Mathematics, "A strict decrease of maximum
frequency and the exact half case", sections 1, 2 and 4, Dec 13, 2026.
https://github.com/long-mathematics/frankl-union-closed-sets/blob/main/tensor/amplification/descent/README.md

Our version uses one blank label, a permutation average, pair counting,
and a Cartesian product with disjoint tags. The final argument works for
arbitrary ambient types, including unused or repeated columns. No result
here implies either conjecture without an additional hypothesis.
-/

namespace FranklPosterior
open Finset UnionClosed
universe u

/-- The uniform statement with exactly the pinned rational threshold. -/
def UniformStatement (n : Type u) [DecidableEq n] : Prop :=
  ∀ (A : Finset (Finset n)), A ≠ {∅} → IsUnionClosed A →
    ∃ i : n, (1/2 : ℚ) * #A ≤ #{x ∈ A | i ∈ x}
end FranklPosterior

/-
# Turning a Frankl counterexample into a tight family of twice odd size

Starting with any strict counterexample, one may first toggle the empty
row if needed to make its size odd. Freely adjoining a binary coordinate
then produces *exactly one* point of half frequency. The family has
cardinality 2 modulo 4 and more than two members. In particular the
unrestricted tightness conjecture implies Frankl's original conjecture.
-/

namespace FranklTight
open Finset UnionClosed FranklPosterior
universe u
variable {α : Type u} [DecidableEq α] {A : Finset (Finset α)}

abbrev count (A : Finset (Finset α)) (i : α) := #{s ∈ A | i ∈ s}

def Rare (A : Finset (Finset α)) := ∀ i, 2*count A i < #A

/-- The frequency of i is exactly half, while every other frequency
is strictly smaller. -/
def UniqueHalf (A : Finset (Finset α)) (i : α) :=
  2*count A i = #A ∧ ∀ j, j ≠ i → 2*count A j < #A

private lemma rare_min [Nonempty α] (hne : A ≠ {∅}) (h : Rare A) : 3 ≤ #A := by
  obtain ⟨i⟩ := ‹Nonempty α›
  have hn : A.Nonempty := card_pos.mp ((Nat.zero_le _).trans_lt (h i))
  obtain ⟨s,hs,hs'⟩ : ∃ s ∈ A, s ≠ ∅ := by
    by_contra! ha
    apply hne
    obtain ⟨s,hs⟩ := hn
    have he : ∅ ∈ A := ha s hs ▸ hs
    ext t
    rw [mem_singleton]
    exact ⟨ha t,fun h' => h'.symm ▸ he⟩
  obtain ⟨j,hj⟩ := nonempty_iff_ne_empty.mpr hs'
  have hp : 0 < count A j := card_pos.mpr ⟨s,mem_filter.mpr ⟨hs,hj⟩⟩
  have := h j
  omega

lemma odd_size [Nonempty α] (hne : A ≠ {∅}) (uc : IsUnionClosed A) (rare : Rare A) :
    ∃ B : Finset (Finset α), IsUnionClosed B ∧ Rare B ∧ 3 ≤ #B ∧ #B%2 = 1 := by
  have hn := rare_min hne rare
  by_cases ho : #A%2 = 1
  · exact ⟨A,uc,rare,hn,ho⟩
  by_cases hem : ∅ ∈ A
  · have he := card_erase_of_mem hem
    refine ⟨A.erase ∅,?_,?_,by omega,by omega⟩
    · intro s hs t ht
      have hs' := mem_erase.mp hs
      have ht' := mem_erase.mp ht
      refine mem_erase.mpr ⟨?_,uc s hs'.2 t ht'.2⟩
      intro e
      apply hs'.1
      exact subset_empty.mp (show s ⊆ ∅ by rw [← e]; exact subset_union_left)
    · intro j
      have hm : count (A.erase ∅) j ≤ count A j :=
        card_le_card (filter_subset_filter _ (erase_subset _ _))
      have := rare j
      omega
  · have he := card_insert_of_notMem hem
    refine ⟨insert ∅ A,?_,?_,by omega,by omega⟩
    · intro s hs t ht
      rcases mem_insert.mp hs with rfl|hs
      · simpa using ht
      rcases mem_insert.mp ht with rfl|ht
      · simpa using (mem_insert_of_mem hs : s ∈ insert ∅ A)
      exact mem_insert_of_mem (uc s hs t ht)
    · intro j
      have hm : count (insert ∅ A) j = count A j := by simp [count,filter_insert]
      have := rare j
      omega

private def lift (s : Finset α) : Finset (Option α) :=
  s.map ⟨some,fun _ _ h => Option.some.inj h⟩

private def flag (s : Finset α) := insert (none : Option α) (lift s)

omit [DecidableEq α] in
@[simp] private lemma mem_lift (s : Finset α) (i : α) : some i ∈ lift s ↔ i ∈ s := by
  rw [lift,mem_map]
  change (∃ x ∈ s, some x = some i) ↔ i ∈ s
  simp

omit [DecidableEq α] in
@[simp] private lemma none_lift (s : Finset α) : none ∉ lift s := by simp [lift]

@[simp] private lemma mem_flag (s : Finset α) (i : α) : some i ∈ flag s ↔ i ∈ s := by
  simp [flag]

@[simp] private lemma none_flag (s : Finset α) : none ∈ flag s := mem_insert_self _ _

omit [DecidableEq α] in
private lemma lift_inj : Function.Injective (lift (α:=α)) := by
  intro s t h
  ext i
  rw [← mem_lift,← mem_lift t,h]

private lemma flag_inj : Function.Injective (flag (α:=α)) := by
  intro s t h
  ext i
  rw [← mem_flag,← mem_flag t,h]

def double (A : Finset (Finset α)) := A.image lift ∪ A.image flag

private lemma disj (A : Finset (Finset α)) : Disjoint (A.image lift) (A.image flag) := by
  rw [disjoint_left]
  intro s hs ht
  obtain ⟨x,_,rfl⟩ := mem_image.mp hs
  obtain ⟨y,_,he⟩ := mem_image.mp ht
  exact none_lift x (he ▸ none_flag y)

lemma double_card (A : Finset (Finset α)) : #(double A) = 2 * #A := by
  rw [double,card_union_of_disjoint (disj _),card_image_of_injective _ lift_inj,
    card_image_of_injective _ flag_inj,two_mul]

lemma double_count (A : Finset (Finset α)) (i : α) : count (double A) (some i) = 2*count A i := by
  unfold count double
  rw [filter_union,filter_image,filter_image]
  simp only [mem_flag,mem_lift]
  exact double_card _

lemma double_none (A : Finset (Finset α)) : count (double A) none = #A := by
  unfold count double
  rw [filter_union,filter_image,filter_image]
  simp [card_image_of_injective _ flag_inj]

lemma double_closed (uc : IsUnionClosed A) : IsUnionClosed (double A) := by
  intro s hs t ht
  rcases mem_union.mp hs with hs|hs <;> rcases mem_union.mp ht with ht|ht <;>
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hs <;> obtain ⟨y,hy,rfl⟩ := mem_image.mp ht
  · refine mem_union.mpr (.inl (mem_image.mpr ⟨_,uc x hx y hy,?_⟩))
    ext i; cases i <;> simp
  all_goals
    refine mem_union.mpr (.inr (mem_image.mpr ⟨_,uc x hx y hy,?_⟩))
    ext i; cases i <;> simp

lemma double_tight (h : Rare A) : UniqueHalf (double A) none := by
  refine ⟨by rw [double_none,double_card],?_⟩
  rintro (_|i) hi
  · contradiction
  rw [double_count,double_card]
  exact Nat.mul_lt_mul_of_pos_left (h i) (by decide)

theorem counterexample_to_unique [Nonempty α] (h : ¬ UniformStatement α) :
    ∃ B : Finset (Finset (Option α)), IsUnionClosed B ∧
      UniqueHalf B none ∧ 2 < #B ∧ #B%4 = 2 := by
  unfold UniformStatement at h
  push Not at h
  obtain ⟨A,hne,uc,hrare⟩ := h
  have rare : Rare A := by
    intro i
    have hh : (2:ℚ)*count A i < #A := by
      unfold count; linarith [hrare i]
    exact_mod_cast hh
  obtain ⟨F,hu,hr,hn,ho⟩ := odd_size hne uc rare
  refine ⟨double F,double_closed hu,double_tight hr,?_,?_⟩ <;> rw [double_card] <;> omega

/-- The exact power-of-two conclusion for families attaining half. -/
def TightStatement (α : Type u) [DecidableEq α] : Prop :=
  ∀ (A : Finset (Finset α)), A ≠ {∅} → A ≠ ∅ → IsUnionClosed A →
    IsGreatest (Set.range fun i => (count A i:ℚ)) ((1/2:ℚ) * #A) → ∃ k : ℕ, #A = 2^k

theorem tight_implies_frankl [Nonempty α] (h : TightStatement (Option α)) :
    UniformStatement α := by
  by_contra hn
  obtain ⟨B,uc,⟨he,hr⟩,hb,hmod⟩ := counterexample_to_unique hn
  have hne : B ≠ {∅} := by intro hz; rw [hz,card_singleton] at hb; omega
  have he' : (2:ℚ) * count B none = #B := by exact_mod_cast he
  have tight : IsGreatest (Set.range fun i => (count B i:ℚ)) ((1/2:ℚ) * #B) := by
    refine ⟨⟨none,by linarith⟩,?_⟩
    rintro _ ⟨i,rfl⟩
    by_cases hi : i = none
    · subst i; linarith
    have hl : (2:ℚ)*count B i < #B := by exact_mod_cast hr i hi
    linarith
  obtain ⟨k,hk⟩ := h B hne (card_pos.mp (by omega)).ne_empty uc tight
  rcases k with _|_|k
  · simp at hk; omega
  · simp at hk; omega
  rw [pow_succ,pow_succ] at hk
  omega

end FranklTight

#print axioms FranklTight.counterexample_to_unique
#print axioms FranklTight.tight_implies_frankl

/-
# Families assembled from Cartesian products

A tag D records which base products occurred in a union. Its coordinates
are separate points of the ground set. This makes all the blocks disjoint.
-/
noncomputable section
namespace FranklTight
open Finset UnionClosed

variable {α J K : Type*} [DecidableEq α] [DecidableEq J] [DecidableEq K] [Fintype K]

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

end FranklTight

end

/-
# Dominant Cartesian products

Take large powers inside each tag. The union-closed family is dominated
in cardinality by the singleton tags, whose marginal frequencies have
a uniform gap. All other tags together cost less than half a singleton.
-/
noncomputable section
namespace FranklTight
open Finset Filter UnionClosed FranklPosterior Topology

variable {α J K : Type*} [Fintype J] [DecidableEq J]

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

lemma negligible {V : Finset J → ℝ} {R : ℝ} (hR : 0 < R)
    (hv : ∀ D, 0 ≤ V D) (h : ∀ D, #D ≠ 1 → V D < R) :
    ∃ N : ℕ, 2 * ∑ D ∈ others J, V D ^ N < R ^ N := by
  have lim : Tendsto (fun n : ℕ => ∑ D ∈ others J, (V D / R)^n) atTop (𝓝 0) := by
    have he : ∑ _D ∈ others J, (0:ℝ) = 0 := sum_const_zero
    rw [← he]
    apply tendsto_finsetSum
    intro D hD
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg (hv D) hR.le)
      ((div_lt_one hR).mpr (h D (mem_filter.mp hD).2))
  obtain ⟨N,hN⟩ := (lim.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))).exists
  refine ⟨N,?_⟩
  change (∑ D ∈ others J, (V D / R)^N) < 1/2 at hN
  simp only [div_pow,← sum_div] at hN
  have hl := (div_lt_iff₀ (pow_pos hR N)).mp hN
  linarith

variable [Fintype K] [DecidableEq α] [DecidableEq K]

def copies (B : Finset J → K → Finset (Finset α)) (N : ℕ) (D : Finset J) (p : Fin N × K) :=
  B D p.2

omit [DecidableEq α] [DecidableEq J] [Fintype J] [DecidableEq K] in
lemma volume_copies (B : Finset J → K → Finset (Finset α)) (N : ℕ) (D : Finset J) :
    volume (copies B N D) = (volume (B D)) ^ N := by
  unfold volume copies
  rw [Fintype.prod_prod_type]
  simp only [prod_const,card_univ,Fintype.card_fin]

omit [Fintype J] [Fintype K] [DecidableEq K] in
lemma Stable.copies {B : Finset J → K → Finset (Finset α)} (h : Stable B) (N : ℕ) :
    Stable (copies B N) := fun D E k => h D E k.2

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

/-- A standalone finite obstruction to the universal half statement. -/
theorem amplify {B : Finset J → K → Finset (Finset α)} {R : ℝ}
    (huc : Stable B) (hj : 3 ≤ Fintype.card J)
    (hR : 0 < R) (hc : ∀ j, volume (B {j}) = R)
    (hs : ∀ j k, (B {j} k).Nonempty)
    (hm : ∀ D, #D ≠ 1 → volume (B D) < R)
    (hf : ∀ k a, 2 * ∑ j : J, freq (B {j} k) a + 1 ≤ (Fintype.card J:ℝ)) :
    ∃ N : ℕ, ¬ UniformStatement (((Fin N × K) × α) ⊕ J) := by
  have hz : ∀ D, 0 ≤ volume (B D) := fun _ => prod_nonneg (fun _ _ => Nat.cast_nonneg _)
  obtain ⟨N,hN⟩ := negligible hR hz hm
  refine ⟨N,?_⟩
  intro F
  have hc' (j : J) : volume (copies B N {j}) = R^N := by rw [volume_copies,hc]
  have hm' : 2 * ∑ D ∈ others J, volume (copies B N D) < R^N := by
    simpa only [volume_copies] using hN
  have gap := grid_failure hj (pow_pos hR N) hc' (fun j k => hs j k.2)
    hm' (fun k => hf k.2)
  have hne : grid (copies B N) ≠ {∅} := by
    obtain ⟨j⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card J by omega)
    have hpos : 0 < (#(panel (copies B N {j}) {j}):ℝ) := by
      rw [panel_card,hc']; positivity
    obtain ⟨r,hr⟩ := card_pos.mp (show 0 < #(panel (copies B N {j}) {j}) by exact_mod_cast hpos)
    have hrg : r ∈ grid (copies B N) := mem_biUnion.mpr ⟨{j},mem_univ _,hr⟩
    obtain ⟨x,_,rfl⟩ := mem_image.mp hr
    intro e
    have hmem := (pack_right ({j}:Finset J) x j).mpr (mem_singleton_self _)
    rw [e,mem_singleton] at hrg
    rw [hrg] at hmem
    simp at hmem
  obtain ⟨z,hz'⟩ := F _ hne (grid_uc (huc.copies N))
  have heq : (#(grid (copies B N)):ℚ) ≤ 2 * count (grid (copies B N)) z := by
    unfold count; linarith
  have he : (#(grid (copies B N)):ℝ) ≤ 2 * count (grid (copies B N)) z := by
    exact_mod_cast heq
  linarith [gap z]

end FranklTight

end

/-
# Singletons and pairs under relabelling

The coordinate set consists of every permutation of the labels.
Count the images of one label and of two distinct labels exactly.
-/
noncomputable section
namespace FranklTight
open Finset Equiv

variable {J : Type*} [Fintype J] [DecidableEq J]

lemma perm_single (f : J → ℝ) (j : J) :
    (Fintype.card J:ℝ) * (∑ p : Perm J, f (p j)) =
      (Fintype.card (Perm J):ℝ) * ∑ i : J, f i := by
  have hs (i : J) : (∑ p : Perm J, f (p j)) = ∑ p : Perm J, f (p i) := by
    refine Fintype.sum_equiv (Equiv.mulRight (Equiv.swap j i)) _ _ fun p => ?_
    simp
  calc
    _ = ∑ i : J, ∑ p : Perm J, f (p i) := by
      simp_rw [← hs]
      simp
    _ = _ := by rw [sum_comm]; simp [Equiv.sum_comp]

def hit (B : Finset J) (i : J) : ℝ := if i ∈ B then 1 else 0

omit [Fintype J] in
lemma hit_nonneg (B : Finset J) (i : J) : 0 ≤ hit B i := by unfold hit; split <;> norm_num

lemma sum_hit (B : Finset J) : ∑ i, hit B i = (#B:ℝ) := by
  simp [hit]

lemma perm_pair (B : Finset J) {j l : J} (h : j ≠ l) :
    (Fintype.card J:ℝ) * (Fintype.card J - (1:ℝ)) *
        (∑ p : Perm J, hit B (p j) * hit B (p l)) =
      (Fintype.card (Perm J):ℝ) * #B * (#B - (1:ℝ)) := by
  let w (i : J) := ∑ p : Perm J, hit B (p j) * hit B (p i)
  let u := ∑ p : Perm J, hit B (p j)
  have hd : w j = u := by
    apply sum_congr rfl
    intro p _
    unfold hit
    split <;> simp
  have hoff (i : J) (hi : i ≠ j) : w i = w l := by
    refine Fintype.sum_equiv (Equiv.mulRight (Equiv.swap i l)) _ _ fun p => ?_
    simp [Equiv.swap_apply_of_ne_of_ne hi.symm h]
  have H : u + ((Fintype.card J:ℝ)-1)*w l = u * #B := by
    calc
      _ = ∑ i : J, (w l + if i = j then u - w l else 0) := by
        rw [sum_add_distrib]
        simp only [sum_const,card_univ,nsmul_eq_mul,sum_ite_eq',mem_univ,if_true]
        ring
      _ = ∑ i : J, w i := by
        refine sum_congr rfl fun i _ => ?_
        by_cases he : i = j
        · simp [he,hd]
        simp [he,hoff i he]
      _ = _ := by
        unfold w u
        rw [sum_comm,sum_mul]
        apply sum_congr rfl
        intro p _
        rw [← mul_sum,Equiv.sum_comp p,sum_hit]
  have hu : (Fintype.card J:ℝ) * u = Fintype.card (Perm J) * (#B:ℝ) := by
    simpa only [sum_hit] using perm_single (hit B) j
  rw [mul_assoc,show (Fintype.card J - (1:ℝ)) * w l = u * #B - u by linarith,
    ← mul_sub_one,← mul_assoc,hu]

end FranklTight

end

/-
# A pair-cover criterion for a counterexample

Use all relabellings of a single cell system. A pair bound independent
of further labels controls products of every order after symmetrizing.
This is a finite specialization of the product and dilution argument
in Long Mathematics, "A strict decrease of maximum frequency and the
exact half case", sections 1–4.
-/
noncomputable section
namespace FranklTight
open Finset Equiv Real FranklPosterior

universe u
variable {α J : Type u} [DecidableEq α] [Fintype J] [DecidableEq J]
variable {ι : Type*} [Fintype ι]

def relabel (C : Finset J → Finset (Finset α)) (D : Finset J) (p : Perm J) :=
  C (D.image p)

omit [DecidableEq α] in
lemma log_panel {C : Finset J → Finset (Finset α)}
    (hc : ∀ D, (C D).Nonempty) (D : Finset J) :
    log (volume (relabel C D)) = ∑ p : Perm J, log (#(C (D.image p))) := by
  unfold volume relabel
  apply Real.log_prod
  intro p _
  exact_mod_cast (card_pos.mpr (hc _)).ne'

omit [DecidableEq α] in
lemma log_one {C : Finset J → Finset (Finset α)}
    (hc : ∀ D, (C D).Nonempty) (j : J) :
    (Fintype.card J:ℝ) * log (volume (relabel C {j})) =
      (Fintype.card (Perm J):ℝ) * ∑ i : J, log (#(C {i})) := by
  rw [log_panel hc]
  simp only [image_singleton]
  exact perm_single (fun i => log (#(C {i}))) j

def cost (W : ι → Finset J) : ℝ := ∑ i, (#(W i):ℝ) * (#(W i) - (1:ℝ))

def pairs (W : ι → Finset J) (j l : J) : ℝ := ∑ i, hit (W i) j * hit (W i) l

lemma pairs_sum (W : ι → Finset J) {j l : J} (h : j ≠ l) :
    (Fintype.card J:ℝ) * (Fintype.card J - (1:ℝ)) *
      (∑ p : Perm J, pairs W (p j) (p l)) =
    (Fintype.card (Perm J):ℝ) * cost W := by
  unfold pairs cost
  rw [sum_comm,mul_sum,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [perm_pair _ h, mul_assoc]

omit [DecidableEq α] in
lemma mixed_estimate {C : Finset J → Finset (Finset α)} {b L : ℝ}
    (hc : ∀ D, (C D).Nonempty) (hj : 3 ≤ Fintype.card J)
    (W : ι → Finset J)
    (bound : ∀ D, ∀ j ∈ D, ∀ l ∈ D, j ≠ l → log (#(C D)) ≤ b + L * pairs W j l)
    {D : Finset J} (hD : 1 < #D) :
    (Fintype.card J:ℝ) * (Fintype.card J - (1:ℝ)) * log (volume (relabel C D)) ≤
    (Fintype.card (Perm J):ℝ) *
      ((Fintype.card J:ℝ) * (Fintype.card J - (1:ℝ)) * b + L * cost W) := by
  obtain ⟨j,l,hj',hl',hne⟩ := one_lt_card_iff.mp hD
  have hJ : 3 ≤ (Fintype.card J:ℝ) := by exact_mod_cast hj
  have hq : log (volume (relabel C D)) ≤ ∑ p : Perm J, (b + L * pairs W (p j) (p l)) := by
    rw [log_panel hc]
    exact sum_le_sum fun p _ => bound _ _ (mem_image_of_mem p hj') _
      (mem_image_of_mem p hl') (p.injective.ne hne)
  rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,← mul_sum] at hq
  have hp := pairs_sum W hne
  apply (mul_le_mul_of_nonneg_left hq
    (mul_nonneg (by positivity) (by linarith : 0 ≤ (Fintype.card J:ℝ)-1))).trans
  linear_combination L * hp

/-- Compare every mixed product, including the single empty tag, to a
single-label product. All integer parameters may depend on the input. -/
theorem cover_failure (frankl : ∀ (β : Type u) [DecidableEq β] [Nonempty β], UniformStatement β)
    (C : Finset J → Finset (Finset α)) (hc : ∀ D, (C D).Nonempty)
    (stable : ∀ D E, ∀ s ∈ C D, ∀ t ∈ C E, s ∪ t ∈ C (D ∪ E))
    (blank : #(C ∅) = 1)
    (hj : 3 ≤ Fintype.card J)
    (hf : ∀ a, 2 * ∑ j : J, freq (C {j}) a + 1 ≤ (Fintype.card J:ℝ))
    (W : ι → Finset J) (b L : ℝ)
    (bound : ∀ D, ∀ j ∈ D, ∀ l ∈ D, j ≠ l → log (#(C D)) ≤ b + L * pairs W j l)
    (loss : (Fintype.card J:ℝ) * (Fintype.card J - (1:ℝ)) * b + L * cost W <
      ((Fintype.card J:ℝ)-1) * ∑ i : J, log (#(C {i}))) :
    False := by
  have hJ : 3 ≤ (Fintype.card J:ℝ) := by exact_mod_cast hj
  have hJ' : 0 < (Fintype.card J:ℝ) := by linarith
  have hP : 0 < (Fintype.card (Perm J):ℝ) := by exact_mod_cast Fintype.card_pos
  have : Nonempty J := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨z⟩ := this
  let V (D : Finset J) := volume (relabel C D)
  have pos (D : Finset J) : 0 < V D := volume_pos (fun _ => hc _)
  have sing (j : J) : V {j} = V {z} := by
    apply Real.log_injOn_pos (pos _) (pos _)
    exact mul_left_cancel₀ hJ'.ne' ((log_one hc j).trans (log_one hc z).symm)
  have hm (D : Finset J) (h : 1 < #D) : V D < V {z} := by
    apply (Real.log_lt_log_iff (pos _) (pos _)).mp
    apply lt_of_mul_lt_mul_left _ (mul_nonneg hJ'.le
      (show 0 ≤ (Fintype.card J:ℝ)-1 by linarith))
    apply (mixed_estimate hc hj W bound h).trans_lt
    apply (mul_lt_mul_of_pos_left loss hP).trans_eq
    rw [mul_left_comm,← log_one hc z]
    unfold V
    ring
  have hzero : V ∅ < V {z} := by
    have ht : 1 < #(univ : Finset J) := by rw [card_univ]; omega
    refine lt_of_le_of_lt ?_ (hm _ ht)
    have e : V ∅ = 1 := by simp [V,volume,relabel,blank]
    rw [e]
    apply one_le_prod
    intro p _
    exact_mod_cast (card_pos.mpr (hc _))
  have st : Stable (relabel C) := by
    intro D E p
    simp only [relabel,image_union]
    exact stable _ _
  have hmx (D : Finset J) (hd : #D ≠ 1) : V D < V {z} := by
    by_cases e : #D = 0
    · rw [card_eq_zero.mp e]; exact hzero
    exact hm D (by omega)
  have hits (p : Perm J) (a : α) :
      2 * ∑ j : J, freq (relabel C {j} p) a + 1 ≤ (Fintype.card J:ℝ) := by
    simp only [relabel,image_singleton]
    rw [Equiv.sum_comp p (fun i => freq (C {i}) a)]
    exact hf a
  obtain ⟨N,hN⟩ := amplify st hj (pos {z}) sing (fun _ _ => hc _) hmx hits
  let _inst : Nonempty (((Fin N × Perm J) × α) ⊕ J) := ⟨Sum.inr z⟩
  exact hN (frankl _)

end FranklTight

end

/-
# Fixed traces and one blank label

A label is a copy of a row, or the distinguished blank. The cell of
a label set consists of the original rows with the trace of its union.
For a label set with no actual rows, use only the empty set.
-/
noncomputable section
namespace FranklTight
open Finset UnionClosed Real

variable {α : Type*} [DecidableEq α] {A : Finset (Finset α)}

def fiber (A : Finset (Finset α)) (S v : Finset α) :=
  A.filter fun x => x ∩ S = v ∩ S

lemma fiber_self {S v : Finset α} (hv : v ∈ A) : v ∈ fiber A S v :=
  mem_filter.mpr ⟨hv,rfl⟩

lemma fiber_same {S s v : Finset α} (h : s ∈ fiber A S v) :
    fiber A S s = fiber A S v := by
  simp only [fiber,(mem_filter.mp h).2]

lemma recenter (A : Finset (Finset α)) (S : Finset α) (a : α) :
    (∑ v ∈ A, freq (fiber A S v) a) = (count A a:ℝ) := by
  let d (v : Finset α) := (#(fiber A S v):ℝ)
  let term (v x : Finset α) : ℝ :=
    if x ∩ S = v ∩ S ∧ a ∈ x then 1 / d v else 0
  have row (v : Finset α) : freq (fiber A S v) a = ∑ x ∈ A, term v x := by
    simp only [term,← sum_filter,sum_const,nsmul_eq_mul, freq, count,
      fiber,filter_filter,d,mul_one_div]
  have col (x : Finset α) (hx : x ∈ A) :
      (∑ v ∈ A, term v x) = if a ∈ x then (1:ℝ) else 0 := by
    by_cases ha : a ∈ x
    · rw [if_pos ha]
      have eq : ∑ v ∈ A, term v x = ∑ v ∈ fiber A S x, 1 / d x := by
        rw [fiber,sum_filter]
        apply sum_congr rfl
        intro v hv
        by_cases e : v ∩ S = x ∩ S
        · have hf := fiber_same (show v ∈ fiber A S x from mem_filter.mpr ⟨hv,e⟩)
          simp [term,e,ha,d,hf]
        simp [term,e,Ne.symm e]
      have hne : (#(fiber A S x):ℝ) ≠ 0 := by
        exact_mod_cast (card_pos.mpr ⟨x,fiber_self hx⟩).ne'
      rw [eq,sum_const,nsmul_eq_mul]
      unfold d
      field_simp
    simp [ha,term]
  simp_rw [row]
  rw [sum_comm]
  calc
    _ = ∑ x ∈ A, if a ∈ x then (1:ℝ) else 0 := sum_congr rfl col
    _ = _ := by simp [count]

abbrev Labels (A : Finset (Finset α)) (k : ℕ) := Option (↥A × Fin k)

def rowOf {A : Finset (Finset α)} {k : ℕ} : Labels A k → Finset α
  | none => ∅
  | some p => p.1.val

def joined {A : Finset (Finset α)} {k : ℕ} (D : Finset (Labels A k)) : Finset α :=
  D.biUnion rowOf

def cell (A : Finset (Finset α)) (S : Finset α) (k : ℕ) (D : Finset (Labels A k)) :=
  if D ⊆ {none} then ({∅} : Finset (Finset α)) else fiber A S (joined D)

variable {k : ℕ}

lemma joined_mem (he : ∅ ∈ A) (uc : IsUnionClosed A) (D : Finset (Labels A k)) :
    joined D ∈ A := by
  induction D using Finset.induction_on with
  | empty => simpa [joined] using he
  | @insert j D _ ih =>
    have h : rowOf j ∈ A := by
      cases j with
      | none => exact he
      | some p => exact p.1.property
    rw [joined,biUnion_insert]
    exact uc _ h _ ih

lemma cell_pos (he : ∅ ∈ A) (uc : IsUnionClosed A) (S : Finset α)
    (D : Finset (Labels A k)) : (cell A S k D).Nonempty := by
  rw [cell]
  split
  · exact singleton_nonempty _
  · exact ⟨_,fiber_self (joined_mem he uc D)⟩

lemma cell_subset (he : ∅ ∈ A) (S : Finset α) (D : Finset (Labels A k)) :
    cell A S k D ⊆ fiber A S (joined D) := by
  rw [cell]
  split
  · rename_i h
    have e : joined D = ∅ := by
      apply subset_empty.mp
      intro x hx
      obtain ⟨j,hj,hx⟩ := mem_biUnion.mp hx
      rw [mem_singleton.mp (h hj)] at hx
      exact hx
    rw [e]
    exact singleton_subset_iff.mpr (fiber_self he)
  exact Subset.rfl

lemma cell_stable (he : ∅ ∈ A) (uc : IsUnionClosed A) (S : Finset α)
    (D E : Finset (Labels A k)) (s : Finset α) (hs : s ∈ cell A S k D)
    (t : Finset α) (ht : t ∈ cell A S k E) : s ∪ t ∈ cell A S k (D∪E) := by
  rw [cell]
  split
  · rename_i h
    rw [cell,if_pos (Subset.trans subset_union_left h),mem_singleton] at hs
    rw [cell,if_pos (Subset.trans subset_union_right h),mem_singleton] at ht
    simp [hs,ht]
  obtain ⟨hs',he'⟩ := mem_filter.mp (cell_subset he S D hs)
  obtain ⟨ht',he''⟩ := mem_filter.mp (cell_subset he S E ht)
  refine mem_filter.mpr ⟨uc _ hs' _ ht',?_⟩
  rw [joined,union_biUnion,union_inter_distrib_right,he',he'',union_inter_distrib_right]
  rfl

omit [DecidableEq α] in
lemma label_card (A : Finset (Finset α)) (k : ℕ) :
    (Fintype.card (Labels A k) : ℝ) = (k:ℝ)*#A+1 := by
  simp [Labels,mul_comm]

lemma cell_sum (A : Finset (Finset α)) (S : Finset α) (k : ℕ)
    (f : Finset (Finset α) → ℝ) (h : f {∅} = 0) :
    (∑ j : Labels A k, f (cell A S k {j})) = (k:ℝ)*∑ v ∈ A, f (fiber A S v) := by
  rw [Fintype.sum_option,Fintype.sum_prod_type]
  simp [cell,joined,rowOf,h,mul_sum,← sum_attach A (fun v => f (fiber A S v))]

end FranklTight

end

/-
# Arithmetic for a finite trace obstruction

The mass h of the larger classes must pay for itself in pair collisions.
Here Q is the sum of squared sizes of the covering events. The terms
of lower degree in k are the exact cost of one blank label.
-/
noncomputable section
namespace FranklTight
open Finset Real

lemma choose_scale {M h Q R b L : ℝ} (hM : 1 ≤ M) (hL : 0 < L) (gap : Q < M*h) :
    ∃ k : ℕ, 3 ≤ k*M+1 ∧
      (k*M+1)*(k*M+1-1)*b + L*(k^2*Q + k*R) <
        (k*M+1-1)*(k*(M*b + h*L)) := by
  have hpos : 0 < L*(M*h-Q) := mul_pos hL (sub_pos.mpr gap)
  obtain ⟨n,hn⟩ := exists_nat_gt ((M*b+L*R)/(L*(M*h-Q)))
  let k := n+2
  have hk : 2 ≤ (k:ℝ) := by exact_mod_cast (show 2 ≤ n+2 by omega)
  have h : M*b + L*R < (k:ℝ)*(L*(M*h-Q)) := by
    apply (div_lt_iff₀ hpos).mp
    exact hn.trans_le (by exact_mod_cast (show n ≤ k by unfold k; omega))
  refine ⟨k,by nlinarith,?_⟩
  linear_combination mul_lt_mul_of_pos_left h (show (0:ℝ) < k by linarith)

variable {α : Type*} [DecidableEq α]

def misses (A : Finset (Finset α)) (i : α) : ℝ := #{v ∈ A | i ∉ v}

def event (A : Finset (Finset α)) (k : ℕ) (S : Finset α)
    (i : ↥S) : Finset (Labels A k) := univ.filter fun j => i.val ∉ rowOf j

lemma event_card (A : Finset (Finset α)) (k : ℕ) (S : Finset α)
    (i : ↥S) : (#(event A k S i):ℝ) = k * misses A i.val + 1 := by
  rw [← sum_hit,Fintype.sum_option,Fintype.sum_prod_type]
  have e : ∑ v : ↥A, (if i.val ∉ v.val then (1:ℝ) else 0) = misses A i.val := by
    rw [show (∑ v : ↥A, if i.val ∉ v.val then (1:ℝ) else 0) =
      ∑ v ∈ A, if i.val ∉ v then (1:ℝ) else 0 from
      sum_attach A (fun v => if i.val ∉ v then (1:ℝ) else 0)]
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]; rfl
  rw [← e]
  have hh (j : Labels A k) : hit (event A k S i) j = if i.val ∉ rowOf j then 1 else 0 := by
    unfold hit event
    simp only [mem_filter,mem_univ,true_and]
  simp_rw [hh]
  simp [rowOf,mul_sum,add_comm]
  apply sum_congr rfl
  intro x _
  by_cases h : i.val ∈ x.val <;> simp [h]

lemma cover_cost (A : Finset (Finset α)) (k : ℕ) (S : Finset α) :
    cost (event A k S) =
      (k:ℝ)^2 * ∑ i ∈ S, (misses A i)^2 + (k:ℝ) * ∑ i ∈ S, misses A i := by
  rw [cost,← sum_attach S (fun i => (misses A i)^2),← sum_attach S (misses A)]
  simp only [attach_eq_univ,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [event_card]
  ring

lemma hit_pair (A : Finset (Finset α)) (k : ℕ) (S : Finset α)
    {D : Finset (Labels A k)} {j l : Labels A k} (hj : j ∈ D) (hl : l ∈ D)
    {i : α} (hi : i ∈ S) (ho : i ∉ joined D) : 1 ≤ pairs (event A k S) j l := by
  have miss (u : Labels A k) (hu : u ∈ D) : i ∉ rowOf u :=
    fun h => ho (mem_biUnion.mpr ⟨u,hu,h⟩)
  let x : ↥S := ⟨i,hi⟩
  have e (u : Labels A k) (hu : u ∈ D) : hit (event A k S x) u = 1 := by
    simp [event,x,hit,miss u hu]
  unfold pairs
  have h := single_le_sum (s:=univ)
    (f:=fun a : ↥S => hit (event A k S a) j * hit (event A k S a) l)
    (fun a _ => mul_nonneg (hit_nonneg _ _) (hit_nonneg _ _)) (mem_univ x)
  rwa [e j hj,e l hl,one_mul] at h

end FranklTight

end

/-
# A necessary trace inequality assuming Frankl

For a family with every frequency at most half, compare the sum of
logarithms of the sizes of the trace fibers with a sum of squares
counting pairs of rows missing the same trace point.
-/
noncomputable section
namespace FranklTight
open Finset UnionClosed Real FranklPosterior
universe u
variable {α : Type u} [DecidableEq α] {A : Finset (Finset α)}

def CeilingHalf (A : Finset (Finset α)) : Prop := ∀ i, 2 * count A i ≤ #A

lemma cell_margin (h : CeilingHalf A) (S : Finset α) (k : ℕ) (a : α) :
    2 * ∑ j : Labels A k, freq (cell A S k {j}) a + 1 ≤ (Fintype.card (Labels A k):ℝ) := by
  rw [cell_sum A S k (fun F => freq F a) (by simp [freq,count]),recenter,label_card]
  have hi : 2 * (count A a:ℝ) ≤ #A := by exact_mod_cast h a
  linarith [mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg (α:=ℝ) k)]

lemma valid_ceil {S : Finset α} {b L : ℝ} (hL : 0 < L)
    (he : ∅ ∈ A) (uc : IsUnionClosed A)
    (h : ∀ v ∈ A, log (#(fiber A S v)) ≤ b ∨
      (log (#(fiber A S v)) ≤ b+L ∧ ∃ i ∈ S, i ∉ v))
    (k : ℕ) (D : Finset (Labels A k)) (j : Labels A k) (hj : j ∈ D)
    (l : Labels A k) (hl : l ∈ D) (hne : j ≠ l) :
    log (#(cell A S k D)) ≤ b + L * pairs (event A k S) j l := by
  have hD : ¬ D ⊆ {none} :=
    fun hsub => hne ((mem_singleton.mp (hsub hj)).trans (mem_singleton.mp (hsub hl)).symm)
  rw [cell,if_neg hD]
  rcases h _ (joined_mem he uc D) with h0 | ⟨h1,i,hi,ho⟩
  · exact h0.trans (le_add_of_nonneg_right (mul_nonneg hL.le
      (sum_nonneg fun _ _ => mul_nonneg (hit_nonneg _ _) (hit_nonneg _ _))))
  have e := hit_pair A k S hj hl hi ho
  exact h1.trans (add_le_add_right (le_mul_of_one_le_right hL.le e) _)

/-- The score of the single-label products cannot exceed the pair score. -/
theorem trace_bound
    (frankl : ∀ (β : Type u) [DecidableEq β] [Nonempty β], UniformStatement β)
    (he : ∅ ∈ A) (uc : IsUnionClosed A) (h : CeilingHalf A)
    (S : Finset α) (b L g : ℝ) (hL : 0 < L)
    (ceil : ∀ v ∈ A, log (#(fiber A S v)) ≤ b ∨
      (log (#(fiber A S v)) ≤ b+L ∧ ∃ i ∈ S, i ∉ v))
    (score : (#A:ℝ)*b + g*L ≤ ∑ v ∈ A, log (#(fiber A S v))) :
    (#A:ℝ) * g ≤ ∑ i ∈ S, (misses A i)^2 := by
  by_contra! gap
  have hA : 1 ≤ (#A:ℝ) := by exact_mod_cast (card_pos.mpr ⟨_,he⟩)
  obtain ⟨k,hk,ineq⟩ := choose_scale (R:=∑ i ∈ S, misses A i) (b:=b) hA hL gap
  have hj : 3 ≤ Fintype.card (Labels A k) := by
    have e : 3 ≤ (Fintype.card (Labels A k):ℝ) := (label_card A k) ▸ hk
    exact_mod_cast e
  refine cover_failure frankl (cell A S k) (cell_pos he uc S) (cell_stable he uc S)
    (by simp [cell]) hj (cell_margin h S k) (event A k S) b L
    (valid_ceil hL he uc ceil k) ?_
  rw [label_card,cover_cost,cell_sum A S k (fun F => log (#F)) (by simp)]
  apply ineq.trans_le
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left score (by positivity)) (by linarith)

/-- A two-level version involving only integer counts of classes. -/
lemma two_levels
    (frankl : ∀ (β : Type u) [DecidableEq β] [Nonempty β], UniformStatement β)
    (he : ∅ ∈ A) (uc : IsUnionClosed A) (h : CeilingHalf A)
    (S : Finset α) (H : Finset (Finset α)) (hs : H ⊆ A)
    (a d : ℕ) (hd : 0 < d) (had : d < a)
    (high : ∀ v ∈ H, #(fiber A S v) = a ∧ ∃ i ∈ S, i ∉ v)
    (low : ∀ v ∈ A, v ∉ H → #(fiber A S v) = d) :
    (#A:ℝ)*#H ≤ ∑ i ∈ S, (misses A i)^2 := by
  let b := log (d:ℝ)
  let L := log (a:ℝ)-b
  have hL : 0 < L := sub_pos.mpr (Real.log_lt_log (by positivity) (by exact_mod_cast had))
  have e : log (a:ℝ) = b+L := by unfold L; ring
  apply trace_bound frankl he uc h S b L #H hL
  · intro v hv
    by_cases hh : v ∈ H
    · right
      obtain ⟨ha,ho⟩ := high _ hh
      exact ⟨by rw [ha,e],ho⟩
    left
    rw [low _ hv hh]
  have ef : A.filter (· ∈ H) = H := by ext v; simp [and_iff_right_iff_imp]; exact fun e => hs e
  have val (v : Finset α) (hv : v ∈ A) :
      log (#(fiber A S v)) = b + (if v ∈ H then L else 0) := by
    split
    · rename_i hh; rw [(high v hh).1,e]
    · rename_i hh; rw [low v hv hh,add_zero]
  rw [sum_congr rfl val,sum_add_distrib,← sum_filter,ef,sum_const,sum_const,
      nsmul_eq_mul,nsmul_eq_mul]

end FranklTight

end

/-
# No used point below half in a tight family, assuming Frankl

In the trace on a single rare coordinate the larger class is the zero
class. In the collision inequality its probability cannot exceed its
own square. This rules out every frequency strictly between zero and half.
-/
namespace FranklTight
open Finset UnionClosed FranklPosterior
universe u
variable {α : Type u} [DecidableEq α] {A : Finset (Finset α)}

def avoid (A : Finset (Finset α)) (i : α) := A.filter (i ∉ ·)

lemma split_row (A : Finset (Finset α)) (i : α) :
    count A i + #(avoid A i) = #A := A.card_filter_add_card_filter_not (i ∈ ·)

lemma fiber_of_mem {v : Finset α} {i : α} (hi : i ∈ v) :
    #(fiber A {i} v) = count A i := by
  unfold fiber count
  congr 1
  ext t
  by_cases h : i ∈ t <;> simp [inter_singleton_of_mem,hi,h]

lemma fiber_of_absent {v : Finset α} {i : α} (hi : i ∉ v) :
    fiber A {i} v = avoid A i := by
  ext t
  by_cases h : i ∈ t <;>
    simp [fiber,avoid,inter_singleton_of_mem,hi,h,inter_singleton_of_notMem]

lemma avoid_closed (uc : IsUnionClosed A) (i : α) : IsUnionClosed (avoid A i) := by
  intro x hx y hy
  obtain ⟨h1,h2⟩ := mem_filter.mp hx
  obtain ⟨h3,h4⟩ := mem_filter.mp hy
  exact mem_filter.mpr ⟨uc _ h1 _ h3,by simp [h2,h4]⟩

lemma regular
    (frankl : ∀ (β : Type u) [DecidableEq β] [Nonempty β], UniformStatement β)
    (he : ∅ ∈ A) (uc : IsUnionClosed A) (h : CeilingHalf A)
    (i : α) (hi : 0 < count A i) : 2 * count A i = #A := by
  have hm := split_row A i
  have hi' := h i
  by_contra! hl
  have hf := two_levels frankl he uc h {i} (avoid A i) (filter_subset _ _)
    #(avoid A i) (count A i) hi (by omega)
    (fun v hv => by
      have h0 : i ∉ v := (mem_filter.mp hv).2
      exact ⟨by rw [fiber_of_absent h0],i,mem_singleton_self _,h0⟩)
    (fun v hv hv' => fiber_of_mem (show i ∈ v by
      by_contra h'; exact hv' (mem_filter.mpr ⟨hv,h'⟩)))
  rw [sum_singleton] at hf
  change (#A:ℝ)*#(avoid A i) ≤ (#(avoid A i):ℝ)^2 at hf
  have hr : (#(avoid A i):ℝ) < #A := by exact_mod_cast (show #(avoid A i) < #A by omega)
  have hp : 0 < (#(avoid A i):ℝ) := by exact_mod_cast (show 0 < #(avoid A i) by omega)
  nlinarith

end FranklTight

/-
# Pair correlations under Frankl

If two balanced columns were negatively correlated, their disagreement
classes would be the two larger classes. The collision cost on the two
points is exactly half the number of ordered pairs, which cannot pay for
a disagreement probability exceeding one half.
-/
namespace FranklTight
open Finset UnionClosed FranklPosterior
universe u
variable {α : Type u} [DecidableEq α] {A : Finset (Finset α)}

lemma trace_two (v x : Finset α) (i j : α) :
    x ∩ {i,j} = v ∩ {i,j} ↔ ((i ∈ x ↔ i ∈ v) ∧ (j ∈ x ↔ j ∈ v)) := by
  constructor
  · intro e
    constructor
    · simpa using (show i ∈ x ∩ {i,j} ↔ i ∈ v ∩ {i,j} by rw [e])
    simpa using (show j ∈ x ∩ {i,j} ↔ j ∈ v ∩ {i,j} by rw [e])
  rintro ⟨hi,hj⟩
  ext a
  by_cases h : a = i
  · subst a; simpa using hi
  by_cases h' : a = j
  · subst a; simpa using hj
  simp [h,h']

def diffRows (A : Finset (Finset α)) (i j : α) :=
  (avoid A i).filter (j ∈ ·) ∪ (avoid A j).filter (i ∈ ·)

lemma diffRows_mem {v : Finset α} {i j : α} :
    v ∈ diffRows A i j ↔ v ∈ A ∧ ((i ∉ v ∧ j ∈ v) ∨ (j ∉ v ∧ i ∈ v)) := by
  simp only [diffRows,avoid,mem_union,mem_filter]
  tauto

lemma diffRows_size (A : Finset (Finset α)) (i j : α) :
    #(diffRows A i j) = count (avoid A i) j + count (avoid A j) i := by
  rw [diffRows,card_union_of_disjoint]
  rw [disjoint_left]
  intro v hv ht
  exact (mem_filter.mp (mem_filter.mp hv).1).2 (mem_filter.mp ht).2

lemma avoid_comm (A : Finset (Finset α)) (i j : α) :
    avoid (avoid A i) j = avoid (avoid A j) i := by
  ext v
  simp only [avoid,mem_filter]
  tauto

lemma freq_split (A : Finset (Finset α)) (i j : α) :
    count (A.filter (i ∈ ·)) j + count (avoid A i) j = count A j := by
  have e := (A.filter (j ∈ ·)).card_filter_add_card_filter_not (i ∈ ·)
  have h (P : Finset α → Prop) [DecidablePred P] :
      (A.filter P).filter (j ∈ ·) = (A.filter (j ∈ ·)).filter P := by
    ext v; simp only [mem_filter]; tauto
  rw [count,count,avoid,h,h]
  exact e

lemma high_diff {v : Finset α} {i j : α}
    (hc : count (avoid A j) i = count (avoid A i) j) (hv : v ∈ diffRows A i j) :
    #(fiber A {i,j} v) = count (avoid A i) j ∧ ∃ a ∈ ({i,j}:Finset α), a ∉ v := by
  rcases (diffRows_mem.mp hv).2 with ⟨hi,hj⟩|⟨hj,hi⟩
  · refine ⟨?_,i,by simp,hi⟩
    unfold count
    congr 1
    ext x
    simp only [fiber,avoid,mem_filter,trace_two,hi,hj]
    tauto
  refine ⟨?_,j,by simp,hj⟩
  rw [← hc]
  unfold count
  congr 1
  ext x
  simp only [fiber,avoid,mem_filter,trace_two,hi,hj]
  tauto

lemma low_diff {v : Finset α} {i j : α}
    (hc : count (A.filter (i ∈ ·)) j = #(avoid (avoid A i) j))
    (hv : v ∈ A) (hn : v ∉ diffRows A i j) :
    #(fiber A {i,j} v) = #(avoid (avoid A i) j) := by
  rw [diffRows_mem] at hn
  by_cases hi : i ∈ v
  · have hj : j ∈ v := by tauto
    rw [← hc]
    unfold count
    congr 1
    ext x
    simp only [fiber,mem_filter,trace_two,hi,hj]
    tauto
  have hj : j ∉ v := by tauto
  congr 1
  ext x
  simp only [fiber,avoid,mem_filter,trace_two,hi,hj]
  tauto

lemma avoid_half
    (frankl : ∀ (β : Type u) [DecidableEq β] [Nonempty β], UniformStatement β)
    (he : ∅ ∈ A) (uc : IsUnionClosed A) (h : CeilingHalf A)
    (i : α) (hi : 0 < count A i) : CeilingHalf (avoid A i) := by
  intro j
  by_contra! bad
  have hne : i ≠ j := by
    intro e
    subst j
    have eh : count (avoid A i) i = 0 := by simp [count,avoid,filter_filter]
    omega
  have h1 := regular frankl he uc h i hi
  have hd := freq_split A i j
  have h2 := regular frankl he uc h j (by omega)
  have si := split_row A i
  have sj := split_row A j
  have qi := split_row (avoid A i) j
  have qj := split_row (avoid A j) i
  rw [avoid_comm A j i] at qj
  have h0 : 0 < #(avoid (avoid A i) j) := card_pos.mpr ⟨∅,by simp [avoid,he]⟩
  have hm := two_levels frankl he uc h {i,j} (diffRows A i j)
    (fun _ hx => (diffRows_mem.mp hx).1) (count (avoid A i) j)
    #(avoid (avoid A i) j) h0 (by omega)
    (fun _ hv => high_diff (by omega) hv) (fun _ hv hn => low_diff (by omega) hv hn)
  have hn : #(avoid A j) = #(avoid A i) := by omega
  have hq : count (avoid A j) i = count (avoid A i) j := by omega
  have ha : #A = 2*#(avoid A i) := by omega
  have hz (x : α) : misses A x = (#(avoid A x):ℝ) := rfl
  rw [diffRows_size,hq,ha,sum_pair hne,hz,hz,hn] at hm
  push_cast at hm
  have b : (#(avoid A i):ℝ) < 2*count (avoid A i) j := by exact_mod_cast bad
  have p : 0 < (#(avoid A i):ℝ) := by exact_mod_cast (show 0 < #(avoid A i) by omega)
  nlinarith

end FranklTight

/-
# Equivalence of the two open Frankl statements

Under the universal half statement, a nonempty tight family contains
the empty row. Any used coordinate splits its size in half. The previous
trace bounds show that the rows avoiding this coordinate again satisfy
the same upper bound on every degree. This gives an induction on rows.

The converse is the doubling construction. No separation assumption and
no finiteness assumption on the ambient type are required.
-/
namespace FranklTight
open Finset UnionClosed FranklPosterior
universe u
variable {α : Type u} [DecidableEq α] {A : Finset (Finset α)}

lemma contains_empty [Nonempty α] (frankl : UniformStatement α)
    (hn : A ≠ ∅) (uc : IsUnionClosed A) (h : CeilingHalf A) : ∅ ∈ A := by
  by_contra he
  have hne : insert ∅ A ≠ {∅} := by
    intro e
    have hc := card_insert_of_notMem he
    rw [e,card_singleton] at hc
    have := card_pos.mpr (nonempty_iff_ne_empty.mpr hn)
    omega
  have hi : IsUnionClosed (insert ∅ A) := by
    intro s hs t ht
    rcases mem_insert.mp hs with rfl|hs
    · simpa using ht
    rcases mem_insert.mp ht with rfl|ht
    · simpa using mem_insert_of_mem (b:=∅) hs
    exact mem_insert_of_mem (uc _ hs _ ht)
  obtain ⟨i,hh⟩ := frankl _ hne hi
  have hm : #(insert ∅ A) ≤ 2 * count (insert ∅ A) i := by
    have e : (#(insert ∅ A):ℚ) ≤ 2 * count (insert ∅ A) i := by unfold count; linarith
    exact_mod_cast e
  have hc : count (insert ∅ A) i = count A i := by simp [count,filter_insert]
  have := h i
  rw [hc,card_insert_of_notMem he] at hm
  omega

lemma pick_used (he : ∅ ∈ A) (hn : A ≠ {∅}) : ∃ i, 0 < count A i := by
  by_contra! h
  apply hn
  ext s
  rw [mem_singleton]
  constructor
  · intro hs
    apply subset_empty.mp
    intro i hi
    exact False.elim ((h i).not_gt (card_pos.mpr ⟨s,mem_filter.mpr ⟨hs,hi⟩⟩))
  rintro rfl
  exact he

lemma power_of_ceiling
    (frankl : ∀ (β : Type u) [DecidableEq β] [Nonempty β], UniformStatement β)
    (he : ∅ ∈ A) (uc : IsUnionClosed A) (h : CeilingHalf A) :
    ∃ k : ℕ, #A = 2^k := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    by_cases ha : A = {∅}
    · exact ⟨0,by simp [ha]⟩
    obtain ⟨i,hi⟩ := pick_used he ha
    have e := regular frankl he uc h i hi
    have hc := split_row A i
    have hs : avoid A i ⊂ A := ssubset_iff_of_subset (filter_subset _ _) |>.mpr (by
      obtain ⟨v,hv⟩ := card_pos.mp hi
      obtain ⟨hv,hi'⟩ := mem_filter.mp hv
      exact ⟨v,hv,fun hx => (mem_filter.mp hx).2 hi'⟩)
    obtain ⟨k,hk⟩ := ih _ hs (by simp [avoid,he]) (avoid_closed uc i)
      (avoid_half frankl he uc h i hi)
    exact ⟨k+1,by rw [pow_succ]; omega⟩

theorem frankl_implies_tight
    (frankl : ∀ (β : Type u) [DecidableEq β] [Nonempty β], UniformStatement β)
    (α : Type u) [DecidableEq α] [Nonempty α] : TightStatement α := by
  intro A _ hn uc ht
  have h : CeilingHalf A := by
    intro i
    have h' : (count A i:ℚ) ≤ (1/2:ℚ)*#A := ht.2 ⟨i,rfl⟩
    have he : 2 * (count A i:ℚ) ≤ #A := by linarith
    exact_mod_cast he
  exact power_of_ceiling frankl (contains_empty (frankl α) hn uc h) uc h

theorem frankl_iff_tight :
    (∀ (α : Type u) [DecidableEq α] [Nonempty α], UniformStatement α) ↔
    (∀ (α : Type u) [DecidableEq α] [Nonempty α], TightStatement α) :=
  ⟨frankl_implies_tight,fun h α _ _ => tight_implies_frankl (h (Option α))⟩

end FranklTight

#print axioms FranklTight.amplify
#print axioms FranklTight.cover_failure
#print axioms FranklTight.trace_bound
#print axioms FranklTight.regular
#print axioms FranklTight.avoid_half
#print axioms FranklTight.frankl_implies_tight
#print axioms FranklTight.frankl_iff_tight

/-
# Isolating incidence classes

For any used i and any distinct column j, at least half of the rows
containing i omit j. The same inequality across a third coordinate
allows any two omissions to be combined. Induction in the zero section
of one column then combines an arbitrary finite list of omissions.
-/
namespace FranklTight
open Finset UnionClosed FranklPosterior
universe u
variable {α : Type u} [DecidableEq α] {A : Finset (Finset α)} {i j k : α}

def Distinguish (A : Finset (Finset α)) (i j : α) :=
  ∃ v ∈ A, i ∈ v ∧ j ∉ v

lemma Distinguish.present (hd : Distinguish A i j) : 0 < count (avoid A j) i := by
  obtain ⟨v,hv,hi,hj⟩ := hd
  exact card_pos.mpr ⟨v,mem_filter.mpr ⟨mem_filter.mpr ⟨hv,hj⟩,hi⟩⟩

lemma inactive (hj : count A j = 0) : avoid A j = A := by
  rw [avoid,filter_eq_self]
  intro v hv hm
  exact (card_pos.mpr (show (A.filter (j ∈ ·)).Nonempty from
    ⟨v,mem_filter.mpr ⟨hv,hm⟩⟩)).ne' hj

variable (frankl : ∀ (β : Type u) [DecidableEq β] [Nonempty β], UniformStatement β)
    (he : ∅ ∈ A) (uc : IsUnionClosed A) (h : CeilingHalf A)
include frankl he uc h

lemma frequent_difference (hd : Distinguish A i j) :
    count A i ≤ 2*count (avoid A j) i := by
  by_cases hj : count A j = 0
  · rw [inactive hj]; omega
  have hp := Nat.pos_of_ne_zero hj
  have hr := regular frankl he uc h j hp
  have e := regular frankl (A:=avoid A j) (by simp [avoid,he])
    (avoid_closed uc j) (avoid_half frankl he uc h j hp) i hd.present
  have := split_row A j
  have := h i
  omega

lemma combine_omissions (hij : Distinguish A i j) (hik : Distinguish A i k) :
    Distinguish (avoid A j) i k := by
  by_cases hj : count A j = 0
  · rwa [inactive hj]
  have e := frequent_difference frankl he uc h hij
  have f := frequent_difference frankl he uc h hik
  have s := freq_split A k i
  by_contra hx
  let B := (avoid A j).filter (i ∈ ·)
  let C := (A.filter (k ∈ ·)).filter (i ∈ ·)
  have sb : B ⊆ C := by
    intro v hv
    obtain ⟨ha,hi⟩ := mem_filter.mp hv
    have hk : k ∈ v := by by_contra hk; exact hx ⟨v,ha,hi,hk⟩
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp ha).1,hk⟩,hi⟩
  obtain ⟨v,hv⟩ := card_pos.mp hij.present
  obtain ⟨w,hw⟩ := card_pos.mp (Nat.pos_of_ne_zero hj)
  have hcv : v ∈ C := sb hv
  obtain ⟨hvk,hvi⟩ := mem_filter.mp hcv
  obtain ⟨ha,hvk'⟩ := mem_filter.mp hvk
  obtain ⟨hb,hwj⟩ := mem_filter.mp hw
  have hs : B ⊂ C := (ssubset_iff_of_subset sb).mpr ⟨v∪w,
    mem_filter.mpr ⟨mem_filter.mpr ⟨uc _ ha _ hb,mem_union.mpr (.inl hvk')⟩,
      mem_union.mpr (.inl hvi)⟩,fun ht =>
      (mem_filter.mp (mem_filter.mp ht).1).2 (mem_union.mpr (.inr hwj))⟩
  have hc : count (avoid A j) i < count (A.filter (k ∈ ·)) i := card_lt_card hs
  omega

lemma isolate (i : α) (hi : 0 < count A i) (S : Finset α)
    (hd : ∀ j ∈ S, Distinguish A i j) :
    ∃ v ∈ A, i ∈ v ∧ ∀ j ∈ S, j ∉ v := by
  induction S using Finset.induction_on generalizing A with
  | empty =>
    obtain ⟨v,hv⟩ := card_pos.mp hi
    exact ⟨v,(mem_filter.mp hv).1,(mem_filter.mp hv).2,by simp⟩
  | @insert j S _ ih =>
    have hj := hd j (mem_insert_self _ _)
    have has : CeilingHalf (avoid A j) := by
      by_cases h' : count A j = 0
      · rwa [inactive h']
      exact avoid_half frankl he uc h j (Nat.pos_of_ne_zero h')
    have ha : ∅ ∈ avoid A j := by simp [avoid,he]
    obtain ⟨v,hv,hi',hv'⟩ := ih ha (avoid_closed uc j) has hj.present
      (fun k hk => combine_omissions frankl he uc h hj (hd k (mem_insert_of_mem hk)))
    exact ⟨v,(mem_filter.mp hv).1,hi',by
      rw [forall_mem_insert]; exact ⟨(mem_filter.mp hv).2,hv'⟩⟩

end FranklTight

/-
# Every subset of the distinct incidence columns occurs

We allow unused elements and identical columns. Under Frankl, if the
largest frequency is at most one half, a nonempty family is exactly
the family of all unions of whole incidence classes. This gives both
the cardinality and the full submatrix part of the equality question.
-/
namespace FranklTight
open Finset UnionClosed FranklPosterior
universe u
variable {α : Type u} [DecidableEq α] {A : Finset (Finset α)} {i j : α}

def col (A : Finset (Finset α)) (i : α) := A.filter (i ∈ ·)
def points (A : Finset (Finset α)) := A.biUnion id
def atom (A : Finset (Finset α)) (i : α) := (points A).filter fun j => col A j = col A i

lemma active_iff : i ∈ points A ↔ 0 < count A i := by
  simp [points, count,Finset.card_pos,Finset.Nonempty]

lemma same_row {s : Finset α} (hs : s ∈ A) (he : col A j = col A i) :
    j ∈ s ↔ i ∈ s := by
  have e : s ∈ col A j ↔ s ∈ col A i := by rw [he]
  simpa [col,hs] using e

lemma row_points {s : Finset α} (hs : s ∈ A) : s ⊆ points A :=
  fun _ h => mem_biUnion.mpr ⟨s,hs,h⟩

lemma distinguish_of_diff (h : CeilingHalf A)
    (hi : 2*count A i = #A) (hne : col A j ≠ col A i) : Distinguish A i j := by
  by_contra hd
  have hs : col A i ⊆ col A j := by
    intro v hv
    obtain ⟨ha,hu⟩ := mem_filter.mp hv
    exact mem_filter.mpr ⟨ha,by by_contra hj; exact hd ⟨_,ha,hu,hj⟩⟩
  apply hne
  apply Eq.symm
  apply eq_of_subset_of_card_le hs
  exact (show count A j ≤ count A i by have := h j; omega)

lemma atom_mem
    (frankl : ∀ (β : Type u) [DecidableEq β] [Nonempty β], UniformStatement β)
    (he : ∅ ∈ A) (uc : IsUnionClosed A) (h : CeilingHalf A) (hi : i ∈ points A) :
    atom A i ∈ A := by
  have hp := active_iff.mp hi
  have hr := regular frankl he uc h i hp
  let S := (points A).filter fun j => col A j ≠ col A i
  obtain ⟨v,hv,hi',hs⟩ := isolate frankl he uc h i hp S
    (fun j hj => distinguish_of_diff h hr (mem_filter.mp hj).2)
  have e : atom A i = v := by
    ext j
    rw [atom,mem_filter]
    constructor
    · exact fun h' => (same_row hv h'.2).mpr hi'
    · intro hj
      exact ⟨row_points hv hj,by
        by_contra hh
        exact hs j (mem_filter.mpr ⟨row_points hv hj,hh⟩) hj⟩
  rwa [e]

lemma join_atoms (he : ∅ ∈ A) (uc : IsUnionClosed A)
    (ha : ∀ i ∈ points A, atom A i ∈ A) (T : Finset α) (hs : T ⊆ points A) :
    T.biUnion (atom A) ∈ A := by
  induction T using Finset.induction_on with
  | empty => simpa using he
  | @insert i T _ ih =>
    rw [biUnion_insert]
    exact uc _ (ha i (hs (mem_insert_self _ _))) _ (ih (Subset.trans (subset_insert _ _) hs))

theorem boolean_family [Nonempty α]
    (frankl : ∀ (β : Type u) [DecidableEq β] [Nonempty β], UniformStatement β)
    (hn : A ≠ ∅) (uc : IsUnionClosed A) (h : CeilingHalf A) :
    A = (points A).powerset.image (fun T => T.biUnion (atom A)) := by
  have he := contains_empty (frankl α) hn uc h
  ext s
  rw [mem_image]
  constructor
  · intro hs
    refine ⟨s,mem_powerset.mpr (row_points hs),?_⟩
    ext j
    rw [mem_biUnion]
    constructor
    · rintro ⟨i,hi,hj⟩
      exact (same_row hs (mem_filter.mp hj).2).mpr hi
    · intro hj
      exact ⟨j,hj,mem_filter.mpr ⟨row_points hs hj,rfl⟩⟩
  · rintro ⟨T,ht,rfl⟩
    exact join_atoms he uc (fun _ hi => atom_mem frankl he uc h hi) T (mem_powerset.mp ht)

/-- For any list R of inequivalent used coordinates, every binary
pattern occurs, expressed by its set T of one-positions. -/
theorem full_trace [Nonempty α]
    (frankl : ∀ (β : Type u) [DecidableEq β] [Nonempty β], UniformStatement β)
    (hn : A ≠ ∅) (uc : IsUnionClosed A) (h : CeilingHalf A)
    (R : Finset α) (hs : R ⊆ points A) (hi : Set.InjOn (col A) R)
    (T : Finset α) (ht : T ⊆ R) : ∃ s ∈ A, s ∩ R = T := by
  have he := contains_empty (frankl α) hn uc h
  refine ⟨T.biUnion (atom A),join_atoms he uc (fun _ hv => atom_mem frankl he uc h hv)
    T (ht.trans hs),?_⟩
  ext j
  rw [mem_inter,mem_biUnion]
  constructor
  · rintro ⟨⟨i,hi',hj⟩,hj'⟩
    have e : j = i := hi hj' (ht hi') (mem_filter.mp hj).2
    rwa [e]
  intro hj
  exact ⟨⟨j,hj,mem_filter.mpr ⟨hs (ht hj),rfl⟩⟩,ht hj⟩

theorem separating_power [Nonempty α]
    (frankl : ∀ (β : Type u) [DecidableEq β] [Nonempty β], UniformStatement β)
    (hn : A ≠ ∅) (uc : IsUnionClosed A) (h : CeilingHalf A)
    (hi : Set.InjOn (col A) (points A)) :
    A = (points A).powerset := by
  ext T
  rw [mem_powerset]
  refine ⟨row_points,fun ht => ?_⟩
  obtain ⟨s,hs,hst⟩ := full_trace frankl hn uc h _ Subset.rfl hi T ht
  rw [inter_eq_left.mpr (row_points hs)] at hst
  rwa [← hst]

end FranklTight

#print axioms FranklTight.isolate
#print axioms FranklTight.boolean_family
#print axioms FranklTight.full_trace
#print axioms FranklTight.separating_power

/-
# The two Frontier statements, written without abbreviations

Each assertion is quantified over all ground types in the given universe.
The assertion on the right is the power-of-two statement. Implications
do not assert either side unconditionally.
-/
namespace FranklTight
open Finset UnionClosed FranklPosterior
universe u

theorem frontier_equivalence :
    (∀ {n : Type u} [DecidableEq n] {A : Finset (Finset n)} [Nonempty n],
      A ≠ {∅} → IsUnionClosed A →
        ∃ i : n, (1 / 2 : ℚ) * #A ≤ #{x ∈ A | i ∈ x}) ↔
    (∀ {n : Type u} [DecidableEq n] {A : Finset (Finset n)} [Nonempty n],
      A ≠ {∅} → A ≠ ∅ → IsUnionClosed A →
      IsGreatest (Set.range fun i : n => (#{x ∈ A | i ∈ x} : ℚ)) ((1 / 2 : ℚ) * #A) →
        ∃ k : ℕ, #A = 2 ^ k) := by
  constructor
  · intro f n _ A _ hn he uc ht
    exact frankl_implies_tight (fun _ _ _ _ h hu => f h hu) n A hn he uc ht
  · intro g n _ A _ hn uc
    exact tight_implies_frankl (fun _ h he hu ht => g h he hu ht) A hn uc

end FranklTight

#print axioms FranklTight.frontier_equivalence
