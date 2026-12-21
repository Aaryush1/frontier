import MaskCost
import YangZhangCore

/-!
# Upper estimates for the labelled posterior coupling

The posterior may condition on auxiliary labels in addition to the union.
Both returns are i.i.d. pairs marginally. Their joint distribution is
symmetric. Apply AM-GM to the counts of non-mask arms in the two returns.
This saves an extra 2a(1-a) log |A| compared to charging the first arm.
-/
open Real Finset FranklEntropy YangZhangCore
namespace FranklMask

variable {n : ℕ}
private abbrev Row (n : ℕ) := Finset (Fin n)

private lemma return_moment (F : Finset (Row n)) (P : Row n → ℝ)
    (hp : IsProbDist F P) (L : LabelRule n) (g : Row n → Row n → ℝ) :
    (∑ p ∈ suppXYG F ×ˢ suppXYG F, resampledDist F P L p * g p.1.1 p.1.2.1) =
      ∑ X ∈ F, ∑ Y ∈ F, (P X * P Y) * g X Y := by
  have hxy := isProbDist_jointXYG F P hp L
  rw [sum_product]
  calc
    _ = ∑ a ∈ suppXYG F, jointXYG P L a * g a.1 a.2.1 := by
      apply sum_congr rfl
      intro a ha
      dsimp only
      rw [← sum_mul]
      exact congrArg (fun v => v * g a.1 a.2.1)
        (condIID2_sum_snd (suppXYG F) (jointXYG P L) mapZG hxy.1 a ha)
    _ = _ := by
      unfold suppXYG jointXYG
      rw [sum_product]
      apply sum_congr rfl
      intro X _
      rw [sum_product]
      apply sum_congr rfl
      intro Y _
      simp only [← sum_mul, ← mul_sum, L.wordProb_sum, mul_one]

private lemma mass_left (F : Finset (Row n)) (P : Row n → ℝ)
    (hp : IsProbDist F P) (L : LabelRule n) (M : Row n) (hm : M ∈ F) :
    (∑ p ∈ suppXYG F ×ˢ suppXYG F, resampledDist F P L p * live M p.1.1) = 1 - P M := by
  rw [return_moment F P hp L (fun x _ => live M x)]
  simp only [← sum_mul, ← mul_sum, hp.2, mul_one, live_mass F P hp hm]

private lemma mass_right (F : Finset (Row n)) (P : Row n → ℝ)
    (hp : IsProbDist F P) (L : LabelRule n) (M : Row n) (hm : M ∈ F) :
    (∑ p ∈ suppXYG F ×ˢ suppXYG F, resampledDist F P L p * live M p.1.2.1) = 1 - P M := by
  rw [return_moment F P hp L (fun _ y => live M y), sum_comm]
  simp only [← sum_mul, hp.2, one_mul, live_mass F P hp hm]

private lemma mass_pair (F : Finset (Row n)) (P : Row n → ℝ)
    (hp : IsProbDist F P) (L : LabelRule n) (M : Row n) (hm : M ∈ F) :
    (∑ p ∈ suppXYG F ×ˢ suppXYG F, resampledDist F P L p *
      (live M p.1.1 * live M p.1.2.1)) = (1 - P M)^2 := by
  rw [return_moment F P hp L (fun x y => live M x * live M y), sq,
    ← live_mass F P hp hm, sum_mul]
  apply sum_congr rfl
  intro x hx
  rw [mul_sum]
  apply sum_congr rfl
  intro y hy
  ring

private lemma second_moment (F : Finset (Row n)) (P : Row n → ℝ)
    (hp : IsProbDist F P) (L : LabelRule n) (M : Row n) (hm : M ∈ F) :
    let K (x : SpaceXYG n) := live M x.1 + live M x.2.1
    (∑ p ∈ suppXYG F ×ˢ suppXYG F, resampledDist F P L p * K p.1 ^ 2) =
      2 * (1 - P M) + 2 * (1 - P M)^2 := by
  intro K
  have hs (x : Row n) : live M x ^ 2 = live M x := by
    unfold live; split <;> norm_num
  have he (x : SpaceXYG n) :
      K x ^ 2 = live M x.1 + live M x.2.1 + live M x.1 * live M x.2.1 * 2 := by
    unfold K
    linarith [hs x.1, hs x.2.1]
  simp only [he, mul_add, sum_add_distrib]
  rw [mass_left F P hp L M hm, mass_right F P hp L M hm]
  simp_rw [← mul_assoc _ _ (2:ℝ)]
  rw [← sum_mul, mass_pair F P hp L M hm]
  ring

private lemma cross_moment (F : Finset (Row n)) (P : Row n → ℝ)
    (hp : IsProbDist F P) (L : LabelRule n) (M : Row n) (hm : M ∈ F) :
    let K (x : SpaceXYG n) := live M x.1 + live M x.2.1
    (∑ p ∈ suppXYG F ×ˢ suppXYG F, resampledDist F P L p * (K p.1 * K p.2)) ≤
      2 * (1 - P M) + 2 * (1 - P M)^2 := by
  intro K
  have h := second_moment F P hp L M hm
  have h' : (∑ p ∈ suppXYG F ×ˢ suppXYG F, resampledDist F P L p * K p.2 ^ 2) =
      2 * (1 - P M) + 2 * (1 - P M)^2 := by
    rw [← h, sum_product, sum_product, sum_comm]
    apply sum_congr rfl
    intro x _
    apply sum_congr rfl
    intro y _
    exact congrArg (fun z => z * K x ^ 2) (condIID2_symm _ _ _ _ _)
  have hw := isProbDist_resampledDist F P hp L
  calc
    _ ≤ ∑ p ∈ suppXYG F ×ˢ suppXYG F, resampledDist F P L p *
        ((K p.1 ^ 2 + K p.2 ^ 2) / 2) := by
      apply sum_le_sum
      intro p hp'
      exact mul_le_mul_of_nonneg_left (by linarith [sq_nonneg (K p.1 - K p.2)]) (hw.1 p hp')
    _ = _ := by
      simp only [← mul_div_assoc, mul_add, ← sum_div, sum_add_distrib]
      rw [h, h']
      ring

theorem posterior_upper_tight (F A : Finset (Row n)) (P : Row n → ℝ)
    (hp : IsProbDist F P) (L : LabelRule n) (M : Row n) (hm : M ∈ F)
    (ht : ∀ x ∈ F, x ⊆ M) (ha : A.Nonempty)
    (hu : ∀ x ∈ F, x ≠ M → ∀ y ∈ F, y ≠ M → x ∪ y ∈ A) :
    let S := suppXYG F ×ˢ suppXYG F
    let μ := resampledDist F P L
    rvEntropy S μ (fun p => p.1.1 ∪ p.2.1) +
    rvEntropy S μ (fun p => p.1.1 ∪ p.2.2.1) +
    rvEntropy S μ (fun p => p.1.2.1 ∪ p.2.1) +
    rvEntropy S μ (fun p => p.1.2.1 ∪ p.2.2.1) +
    3 * rvEntropy S μ (fun p => p.1.1 ∪ p.1.2.1) ≤
      7 * log 2 + (2 * (1 - P M) + 5 * (1 - P M)^2) * log A.card := by
  intro S μ
  have hw := isProbDist_resampledDist F P hp L
  have hsupport {x y : Row n} (hx : x ∈ F) (hy : y ∈ F) : x ∪ y ∈ insert M A := by
    by_cases h : x = M
    · subst x
      rw [union_eq_left.mpr (ht y hy)]
      exact mem_insert_self _ _
    by_cases h' : y = M
    · subst y
      rw [union_eq_right.mpr (ht x hx)]
      exact mem_insert_self _ _
    exact mem_insert_of_mem (hu x hx h y hy h')
  have h1 (p) (hs : p ∈ S) : p.1.1 ∈ F := (mem_product.mp (mem_product.mp hs).1).1
  have h2 (p) (hs : p ∈ S) : p.1.2.1 ∈ F :=
    (mem_product.mp (mem_product.mp (mem_product.mp hs).1).2).1
  have h3 (p) (hs : p ∈ S) : p.2.1 ∈ F := (mem_product.mp (mem_product.mp hs).2).1
  have h4 (p) (hs : p ∈ S) : p.2.2.1 ∈ F :=
    (mem_product.mp (mem_product.mp (mem_product.mp hs).2).2).1
  have cross (X Y : SpaceXYG n × SpaceXYG n → Row n)
      (hx : ∀ p ∈ S, X p ∈ F) (hy : ∀ p ∈ S, Y p ∈ F) :
      rvEntropy S μ (fun p => X p ∪ Y p) ≤ log 2 +
        (∑ p ∈ S, μ p * (live M (X p) * live M (Y p))) * log A.card := by
    exact maskCost A ha M S μ hw _ (fun p hs => hsupport (hx p hs) (hy p hs)) _
      (fun p hs => erase_product (ht _ (hx p hs)) (ht _ (hy p hs)))
  have h11 := cross _ _ h1 h3
  have h12 := cross _ _ h1 h4
  have h21 := cross _ _ h2 h3
  have h22 := cross _ _ h2 h4
  have hz := cross _ _ h1 h2
  rw [mass_pair F P hp L M hm] at hz
  have hc := cross_moment F P hp L M hm
  dsimp only at hc
  simp only [add_mul, mul_add, sum_add_distrib] at hc
  have hnn : 0 ≤ log A.card := log_nonneg (by exact_mod_cast card_pos.mpr ha)
  linarith only [h11, h12, h21, h22, hz, mul_le_mul_of_nonneg_right hc hnn]

end FranklMask

#print axioms FranklMask.posterior_upper_tight
