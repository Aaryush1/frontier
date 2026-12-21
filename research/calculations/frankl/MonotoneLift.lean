import FormalConjectures.Wikipedia.UnionClosed

/-!
# Rounding a tensor power of positive weights to powers of two

A positive exponential moment certifies that every marginal stays below half,
even after rounding the entire product weight down to the nearest power of two.
-/

noncomputable section
namespace FranklPosterior
open Finset Real

variable {R : Type*} [Fintype R] {n : Type*} [DecidableEq n]

def dim (x : ℝ) : ℕ :=
  if h : 1 ≤ x then (exists_nat_pow_near h (by norm_num : (1:ℝ) < 2)).choose else 0

lemma dim_spec {x : ℝ} (hx : 1 ≤ x) : 2 ^ dim x ≤ x ∧ x < 2 ^ (dim x + 1) := by
  rw [dim, dif_pos hx]
  exact (exists_nat_pow_near hx (by norm_num : (1:ℝ) < 2)).choose_spec

lemma dim_le {x y : ℝ} (hx : 1 ≤ x) (h : x ≤ y) : dim x ≤ dim y := by
  have hh := ((dim_spec hx).1.trans h).trans_lt (dim_spec (hx.trans h)).2
  exact Nat.le_of_lt_succ ((pow_lt_pow_iff_right₀ (by norm_num : (1:ℝ) < 2)).mp hh)

@[simp] lemma dim_one : dim 1 = 0 := by
  have h := (dim_spec (x := 1) le_rfl).1
  exact Nat.eq_zero_of_le_zero ((pow_le_pow_iff_right₀ (by norm_num : (1:ℝ) < 2)).mp
    (by simpa only [pow_zero] using h))

def tupleW (w : R → ℝ) {N : ℕ} (x : Fin N → R) : ℝ := ∏ i, w (x i)

def roundW (w : R → ℝ) {N : ℕ} (x : Fin N → R) : ℝ := 2 ^ dim (tupleW w x)

omit [Fintype R] in
lemma tupleW_one (w : R → ℝ) (hw : ∀ x, 1 ≤ w x) {N : ℕ} (x : Fin N → R) :
    1 ≤ tupleW w x := one_le_prod (fun i _ => hw (x i))

lemma tupleW_sum (w : R → ℝ) (N : ℕ) :
    (∑ x : Fin N → R, tupleW w x) = (∑ y, w y)^N := by
  have h := Fintype.prod_sum (fun (_ : Fin N) (x : R) => w x)
  simpa only [tupleW, prod_const, card_univ, Fintype.card_fin] using h.symm

lemma roundW_swap (w : R → ℝ) (f : R → ℝ) {N : ℕ} (i j : Fin N) :
    (∑ x : Fin N → R, roundW w x * f (x i)) =
    ∑ x : Fin N → R, roundW w x * f (x j) := by
  let e : (Fin N → R) ≃ (Fin N → R) := (Equiv.swap i j).arrowCongr (Equiv.refl R)
  apply Fintype.sum_equiv e
  intro x
  have he : tupleW w (e x) = tupleW w x := by
    exact (Equiv.swap i j).symm.prod_comp (fun k => w (x k))
  have he' : e x j = x i := by simp [e]
  rw [roundW, roundW, he, he']

lemma moment_under_half (w : R → ℝ) (hw : ∀ x, 1 ≤ w x) (f : R → ℝ)
    (N : ℕ) (i : Fin N)
    (h : 2 * (∑ y, w y * exp (f y)) ^ N < (∑ y, w y) ^ N) :
    (∑ x : Fin N → R, roundW w x * f (x i)) < 0 := by
  by_contra! hc
  have hs : 0 ≤ ∑ x : Fin N → R, roundW w x * ∑ j, f (x j) := by
    simp only [mul_sum]
    rw [sum_comm]
    apply sum_nonneg
    intro j _
    exact hc.trans_eq (roundW_swap w f i j)
  have hu : (∑ x : Fin N → R, tupleW w x) ≤
      2 * ∑ x : Fin N → R, tupleW (fun y => w y * exp (f y)) x := by
    calc
      _ ≤ 2 * ∑ x : Fin N → R, roundW w x := by
        rw [mul_sum]
        apply sum_le_sum
        intro x _
        have hh := (dim_spec (tupleW_one w hw x)).2.le
        rw [pow_succ, mul_comm] at hh
        exact hh
      _ ≤ 2 * ∑ x : Fin N → R, (roundW w x * ∑ j, f (x j) + roundW w x) := by
        rw [sum_add_distrib]
        linarith
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        apply sum_le_sum
        intro x _
        rw [tupleW, prod_mul_distrib, ← Real.exp_sum]
        have hr : 0 < roundW w x := by unfold roundW; positivity
        calc
          _ = roundW w x * ((∑ j, f (x j)) + 1) := by ring
          _ ≤ roundW w x * exp (∑ j, f (x j)) :=
            mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) hr.le
          _ ≤ _ := mul_le_mul_of_nonneg_right (dim_spec (tupleW_one w hw x)).1 (exp_pos _).le
  rw [tupleW_sum, tupleW_sum] at hu
  exact h.not_ge hu

def hits (row : R → Finset n) (w : R → ℝ) (i : n) : ℝ :=
  ∑ x, if i ∈ row x then w x else 0

omit [DecidableEq n] in
lemma choosePower {M b : ℝ} (hb : 0 < b) (hm : b < M) :
    ∃ N : ℕ, 0 < N ∧ 2 * b ^ N < M ^ N := by
  obtain ⟨N,hN⟩ := pow_unbounded_of_one_lt 2 ((one_lt_div hb).mpr hm)
  rw [div_pow, lt_div_iff₀ (pow_pos hb _)] at hN
  exact ⟨N, Nat.pos_of_ne_zero (by rintro rfl; norm_num at hN), hN⟩

lemma amplify [Nonempty n] (row : R → Finset n) (w : R → ℝ)
    (hw : ∀ x, 1 ≤ w x) (hs : ∀ i, 2 * hits row w i < ∑ x, w x) :
    ∃ N : ℕ, 0 < N ∧ ∀ (j : Fin N) (i : n),
      2 * hits (fun x : Fin N → R => row (x j)) (roundW w) i <
      ∑ x : Fin N → R, roundW w x := by
  let S := insert (Classical.arbitrary n) (univ.biUnion row)
  obtain ⟨i₀,_,hmax⟩ := exists_max_image S (hits row w)
    ⟨Classical.arbitrary n, mem_insert_self ..⟩
  let M := ∑ x, w x
  let b := hits row w i₀
  have hb : 0 ≤ b := by unfold b hits; apply sum_nonneg; intro x _; split <;> linarith [hw x]
  have hM : 2*b < M := hs i₀
  let q := 1 + (M-2*b)/(b+1)
  have hq : 1 < q := by unfold q; exact lt_add_of_pos_right _ (div_pos (by linarith) (by linarith))
  have hq₀ : 0 < q := by linarith
  have hb' : (q+1) * b < M := by
    unfold q
    field_simp
    linarith
  let r := b*q + (M-b)/q
  have hr : 0 < r := add_pos_of_nonneg_of_pos (mul_nonneg hb hq₀.le) (div_pos (by linarith) hq₀)
  have hr' : r < M := by
    unfold r
    field_simp
    nlinarith [mul_pos (sub_pos.mpr hq) (sub_pos.mpr hb')]
  obtain ⟨N,hN,hn⟩ := choosePower hr hr'
  refine ⟨N,hN,?_⟩
  intro j i
  let f (x : R) := if i ∈ row x then log q else -log q
  have he : (∑ y, w y * exp (f y)) =
      hits row w i * q + (M - hits row w i) / q := by
    unfold M hits
    rw [sum_mul, ← sum_sub_distrib, sum_div, ← sum_add_distrib]
    apply sum_congr rfl
    intro x _
    unfold f
    split
    · rw [exp_log hq₀]
      ring
    · rw [exp_neg, exp_log hq₀]
      ring
  have hl : (∑ y, w y * exp (f y)) ≤ r := by
    rw [he]
    unfold r
    have hm : hits row w i ≤ b := by
      by_cases h : i ∈ S
      · exact hmax i h
      suffices he' : hits row w i = 0 by rw [he']; exact hb
      apply sum_eq_zero
      intro x hx
      exact if_neg (fun hh => h (mem_insert_of_mem (mem_biUnion.mpr ⟨x,hx,hh⟩)))
    field_simp
    nlinarith [mul_nonneg (sub_nonneg.mpr hm) (show 0 ≤ q^2-1 by nlinarith)]
  have he' : 0 ≤ ∑ y, w y * exp (f y) :=
    sum_nonneg (fun y _ => mul_nonneg ((zero_le_one).trans (hw y)) (exp_pos _).le)
  have hh := moment_under_half w hw f N j
    ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ he' hl N) (by norm_num : (0:ℝ) ≤ 2)).trans_lt hn)
  have heq : (∑ x : Fin N → R, roundW w x * f (x j)) =
      (2 * hits (fun x : Fin N → R => row (x j)) (roundW w) i -
        ∑ x : Fin N → R, roundW w x) * log q := by
    unfold hits
    rw [mul_sum, ← sum_sub_distrib, sum_mul]
    apply sum_congr rfl
    intro x _
    unfold f
    split <;> ring
  rw [heq] at hh
  exact sub_neg.mp (neg_of_mul_neg_left hh (log_pos hq).le)

end FranklPosterior
/- A lift by nested auxiliary Boolean cubes with a common order of labels. -/
namespace FranklPosterior
open Finset UnionClosed

variable {n : Type*} [DecidableEq n] {A : Finset (Finset n)} {N : ℕ}

def core (x : Fin N → A) : Finset (Fin N × n) := 
  univ.biUnion (fun j => (x j).val.image (Prod.mk j))
def block (d : (Fin N → A) → ℕ) (x : Fin N → A) :=
  (range (d x)).powerset.image (fun t => (core x).disjSum t)
def lift (d : (Fin N → A) → ℕ) := univ.biUnion (block d)

lemma core_inj : Function.Injective (core (A:=A) (N:=N)) := by
  intro x y e
  funext i
  apply Subtype.ext
  ext k
  simpa [core] using (show (i,k) ∈ core x ↔ (i,k) ∈ core y by rw [e])

lemma disjoint_blocks (d : (Fin N → A) → ℕ) :
    (↑(univ : Finset (Fin N → A)) : Set (Fin N → A)).PairwiseDisjoint (block d) := by
  intro x _ y _ h
  change Disjoint (block d x) (block d y)
  rw [Finset.disjoint_left]
  intro z hz hz'
  obtain ⟨s,_,hs⟩ := mem_image.mp hz
  obtain ⟨t,_,ht⟩ := mem_image.mp hz'
  exact h (core_inj (disjSum_inj.mp (hs.trans ht.symm)).1)

lemma block_card (d : (Fin N → A) → ℕ) (x : Fin N → A) :
    (block d x).card = 2 ^ d x := by
  rw [block, card_image_of_injective _ (fun _ _ h => (disjSum_inj.mp h).2),
    card_powerset, card_range]

lemma lift_card (d : (Fin N → A) → ℕ) : (lift d).card = ∑ x, 2 ^ d x := by
  rw [lift, card_biUnion (disjoint_blocks d)]
  exact sum_congr rfl (fun x _ => block_card d x)

lemma filter_card (d : (Fin N → A) → ℕ) (z : (Fin N × n) ⊕ ℕ) :
    ((lift d).filter (z ∈ ·)).card = ∑ x, ((block d x).filter (z ∈ ·)).card := by
  rw [lift,filter_biUnion]
  apply card_biUnion
  intro x hx y hy h
  exact (disjoint_blocks d hx hy h).mono (filter_subset _ _) (filter_subset _ _)

lemma left_count (d : (Fin N → A) → ℕ) (j : Fin N) (i : n) :
    ((lift d).filter (Sum.inl (j,i) ∈ ·)).card =
      ∑ x, if i ∈ (x j).val then 2 ^ d x else 0 := by
  rw [filter_card]
  apply sum_congr rfl
  intro x _
  by_cases h : i ∈ (x j).val
  · rw [if_pos h, ← block_card d x, filter_eq_self.mpr]
    intro z hz
    obtain ⟨t,_,rfl⟩ := mem_image.mp hz
    simp [core,h]
  · rw [if_neg h, card_eq_zero]
    apply eq_empty_of_forall_notMem
    intro z hz
    obtain ⟨hz,hz'⟩ := mem_filter.mp hz
    obtain ⟨t,_,rfl⟩ := mem_image.mp hz
    simp [core,h] at hz'

lemma right_count (d : (Fin N → A) → ℕ) (hzero : ∃ x, d x = 0) (k : ℕ) :
    2 * ((lift d).filter (Sum.inr k ∈ ·)).card < (lift d).card := by
  rw [filter_card, lift_card, mul_sum]
  apply sum_lt_sum
  · intro x _
    let D := (range (d x)).powerset
    have hl : #(D.filter (k ∈ ·)) ≤ #(D.filter (k ∉ ·)) := by
      apply card_le_card_of_injOn (fun t => t.erase k)
      · intro t ht
        have h := mem_filter.mp ht
        exact mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset k t).trans
          (mem_powerset.mp h.1)), notMem_erase k t⟩
      · intro s hs t ht he
        have h := congrArg (insert k) he
        simpa [insert_erase (mem_filter.mp hs).2, insert_erase (mem_filter.mp ht).2] using h
    have h := card_filter_add_card_filter_not (s:=D) (k ∈ ·)
    have he : D.card = 2 ^ d x := by rw [show D = _ from rfl,card_powerset,card_range]
    rw [block, filter_image, card_image_of_injective _ (fun _ _ h => (disjSum_inj.mp h).2)]
    simp only [inr_mem_disjSum]
    change 2 * #(D.filter (k ∈ ·)) ≤ _
    omega
  · obtain ⟨x,hx⟩ := hzero
    refine ⟨x,mem_univ _,?_⟩
    simp [block,hx]

lemma lift_closed (d : (Fin N → A) → ℕ)
    (hm : ∀ x y, (∀ i, (x i).val ⊆ (y i).val) → d x ≤ d y)
    (h : IsUnionClosed A) : IsUnionClosed (lift d) := by
  intro u hu v hv
  obtain ⟨x,_,hx⟩ := mem_biUnion.mp hu
  obtain ⟨y,_,hy⟩ := mem_biUnion.mp hv
  obtain ⟨s,hs,rfl⟩ := mem_image.mp hx
  obtain ⟨t,ht,rfl⟩ := mem_image.mp hy
  let z (i : Fin N) : ↥A := ⟨(x i).val ∪ (y i).val, h _ (x i).property _ (y i).property⟩
  refine mem_biUnion.mpr ⟨z,mem_univ _, mem_image.mpr ⟨s ∪ t, mem_powerset.mpr ?_,?_⟩⟩
  · exact union_subset
      ((mem_powerset.mp hs).trans (range_mono (hm x z (fun _ => subset_union_left))))
      ((mem_powerset.mp ht).trans (range_mono (hm y z (fun _ => subset_union_right))))
  · ext w
    rcases w with ⟨j,i⟩ | k <;> simp [core,z]

lemma lift_not_trivial (d : (Fin N → A) → ℕ) (hN : 0 < N)
    (ht : ∃ x ∈ A, x.Nonempty) : lift d ≠ {∅} := by
  obtain ⟨x,hx,i,hi⟩ := ht
  let r : Fin N → A := fun _ => ⟨x,hx⟩
  have h : (core r).disjSum (∅ : Finset ℕ) ∈ lift d := by
    exact mem_biUnion.mpr ⟨r,mem_univ _,mem_image.mpr ⟨∅,mem_powerset.mpr (empty_subset _),rfl⟩⟩
  have hh : Sum.inl ((⟨0,hN⟩ : Fin N), i) ∈ (core r).disjSum (∅ : Finset ℕ) := by
    simp [core,r,hi]
  intro he
  rw [he, mem_singleton] at h
  simp [h] at hh

end FranklPosterior
namespace FranklPosterior
open Finset UnionClosed
variable {n : Type*} [DecidableEq n] [Nonempty n] {A : Finset (Finset n)}

/-- Any positive inclusion-monotone weighted counterexample gives a uniform counterexample. -/
theorem lift_rare (h : IsUnionClosed A) (ht : ∃ x ∈ A, x.Nonempty)
    (w : A → ℝ) (hw : ∀ x, 0 < w x)
    (hm : ∀ x y : A, x.val ⊆ y.val → w x ≤ w y)
    (hs : ∀ i, 2 * hits (fun x : A => x.val) w i < ∑ x, w x) :
    ∃ (N : ℕ) (B : Finset (Finset ((Fin N × n) ⊕ ℕ))), B ≠ {∅} ∧
      IsUnionClosed B ∧ ∀ i, 2 * ((B.filter (i ∈ ·)).card) < B.card := by
  have hn : (univ : Finset A).Nonempty := by
    obtain ⟨x,hx,_⟩ := ht
    exact ⟨⟨x,hx⟩,mem_univ _⟩
  obtain ⟨a,_,ha⟩ := exists_min_image univ w hn
  let v (x : A) := w x / w a
  have hv (x : A) : 1 ≤ v x := (one_le_div (hw a)).mpr (ha _ (mem_univ x))
  have hv' (i : n) : 2 * hits (fun x : A => x.val) v i < ∑ x, v x := by
    have he : hits (fun x : A => x.val) v i = hits (fun x : A => x.val) w i / w a := by
      unfold hits v
      rw [sum_div]
      exact sum_congr rfl (fun x _ => by split <;> simp)
    rw [he, ← mul_div_assoc]
    unfold v
    rw [← sum_div]
    exact div_lt_div_of_pos_right (hs i) (hw a)
  obtain ⟨N,hN,hx⟩ := amplify (fun x : A => x.val) v hv hv'
  let d (x : Fin N → A) := dim (tupleW v x)
  have hd (x y : Fin N → A) (he : ∀ i, (x i).val ⊆ (y i).val) : d x ≤ d y := by
    apply dim_le (tupleW_one v hv x)
    exact prod_le_prod (fun _ _ => zero_le_one.trans (hv _))
      (fun i _ => div_le_div_of_nonneg_right (hm _ _ (he i)) (hw a).le)
  have hz : ∃ x, d x = 0 := by
    refine ⟨fun _ => a,?_⟩
    simp [d,tupleW,v,(hw a).ne']
  refine ⟨N,lift d,lift_not_trivial d hN ht,lift_closed d hd h,?_⟩
  rintro (⟨j,i⟩|k)
  · rw [left_count,lift_card]
    have he := hx j i
    unfold hits roundW at he
    exact_mod_cast he
  · exact right_count d hz k

end FranklPosterior
#print axioms FranklPosterior.lift_rare
