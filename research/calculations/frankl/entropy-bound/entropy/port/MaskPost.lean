import MaskCost
import YangZhangCore

/-!
# Upper estimates for the labelled posterior coupling

The posterior may condition on auxiliary labels in addition to the union.
The cost argument uses only the first return's joint law. It does not need
the two selected arms to be independent given the union alone.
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

theorem posterior_upper (F A : Finset (Row n)) (P : Row n → ℝ)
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
      7 * log 2 + (4 * (1 - P M) + 3 * (1 - P M)^2) * log A.card := by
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
      (hx : ∀ p ∈ S, X p ∈ F) (hy : ∀ p ∈ S, Y p ∈ F)
      (hmass : (∑ p ∈ S, μ p * live M (X p)) = 1 - P M) :
      rvEntropy S μ (fun p => X p ∪ Y p) ≤ log 2 + (1 - P M) * log A.card := by
    rw [← hmass]
    exact maskCost A ha M S μ hw _ (fun p hs => hsupport (hx p hs) (hy p hs)) _
      (fun p hs => erase_first (ht _ (hx p hs)) (ht _ (hy p hs)))
  have h11 := cross _ _ h1 h3 (mass_left F P hp L M hm)
  have h12 := cross _ _ h1 h4 (mass_left F P hp L M hm)
  have h21 := cross _ _ h2 h3 (mass_right F P hp L M hm)
  have h22 := cross _ _ h2 h4 (mass_right F P hp L M hm)
  have hz : rvEntropy S μ (fun p => p.1.1 ∪ p.1.2.1) ≤
      log 2 + (1 - P M)^2 * log A.card := by
    rw [← mass_pair F P hp L M hm]
    exact maskCost A ha M S μ hw _ (fun p hs => hsupport (h1 p hs) (h2 p hs)) _
      (fun p hs => erase_product (ht _ (h1 p hs)) (ht _ (h2 p hs)))
  linarith only [h11, h12, h21, h22, hz]

end FranklMask
