import PointCost
import YangZhangCore

/-!
# A lower bound for the entropy saving at a given point

For q the probability of omission under P, the independent union misses
the point with probability q². The four cross-unions have total omission
probability at most 2q+2q² by AM-GM on the two returns.
-/
open Real Finset FranklEntropy YangZhangCore
namespace FranklPoint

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
    (hp : IsProbDist F P) (L : LabelRule n) (i : Fin n) :
    (∑ p ∈ suppXYG F ×ˢ suppXYG F, resampledDist F P L p * miss i p.1.1) = 1 - ∑ x ∈ F.filter (i ∈ ·), P x := by
  rw [return_moment F P hp L (fun x _ => miss i x)]
  simp only [← sum_mul, ← mul_sum, hp.2, mul_one, miss_mass F P hp i]

private lemma mass_right (F : Finset (Row n)) (P : Row n → ℝ)
    (hp : IsProbDist F P) (L : LabelRule n) (i : Fin n) :
    (∑ p ∈ suppXYG F ×ˢ suppXYG F, resampledDist F P L p * miss i p.1.2.1) = 1 - ∑ x ∈ F.filter (i ∈ ·), P x := by
  rw [return_moment F P hp L (fun _ y => miss i y), sum_comm]
  simp only [← sum_mul, hp.2, one_mul, miss_mass F P hp i]

private lemma mass_pair (F : Finset (Row n)) (P : Row n → ℝ)
    (hp : IsProbDist F P) (L : LabelRule n) (i : Fin n) :
    (∑ p ∈ suppXYG F ×ˢ suppXYG F, resampledDist F P L p *
      (miss i p.1.1 * miss i p.1.2.1)) = (1 - ∑ x ∈ F.filter (i ∈ ·), P x)^2 := by
  rw [return_moment F P hp L (fun x y => miss i x * miss i y), sq,
    ← miss_mass F P hp i, sum_mul]
  apply sum_congr rfl
  intro x hx
  rw [mul_sum]
  apply sum_congr rfl
  intro y hy
  ring

private lemma second_moment (F : Finset (Row n)) (P : Row n → ℝ)
    (hp : IsProbDist F P) (L : LabelRule n) (i : Fin n) :
    let K (x : SpaceXYG n) := miss i x.1 + miss i x.2.1
    (∑ p ∈ suppXYG F ×ˢ suppXYG F, resampledDist F P L p * K p.1 ^ 2) =
      2 * (1 - ∑ x ∈ F.filter (i ∈ ·), P x) + 2 * (1 - ∑ x ∈ F.filter (i ∈ ·), P x)^2 := by
  intro K
  have hs (x : Row n) : miss i x ^ 2 = miss i x := by
    unfold miss; split <;> norm_num
  have he (x : SpaceXYG n) :
      K x ^ 2 = miss i x.1 + miss i x.2.1 + miss i x.1 * miss i x.2.1 * 2 := by
    unfold K
    linarith [hs x.1, hs x.2.1]
  simp only [he, mul_add, sum_add_distrib]
  rw [mass_left F P hp L i, mass_right F P hp L i]
  simp_rw [← mul_assoc _ _ (2:ℝ)]
  rw [← sum_mul, mass_pair F P hp L i]
  ring

private lemma cross_moment (F : Finset (Row n)) (P : Row n → ℝ)
    (hp : IsProbDist F P) (L : LabelRule n) (i : Fin n) :
    let K (x : SpaceXYG n) := miss i x.1 + miss i x.2.1
    (∑ p ∈ suppXYG F ×ˢ suppXYG F, resampledDist F P L p * (K p.1 * K p.2)) ≤
      2 * (1 - ∑ x ∈ F.filter (i ∈ ·), P x) + 2 * (1 - ∑ x ∈ F.filter (i ∈ ·), P x)^2 := by
  intro K
  have h := second_moment F P hp L i
  have h' : (∑ p ∈ suppXYG F ×ˢ suppXYG F, resampledDist F P L p * K p.2 ^ 2) =
      2 * (1 - ∑ x ∈ F.filter (i ∈ ·), P x) + 2 * (1 - ∑ x ∈ F.filter (i ∈ ·), P x)^2 := by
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


noncomputable def saving (d q : ℝ) : ℝ :=
  (4-2*q-2*q^2)*log (8/5) + 3*(1-q^2)*log (8/3) -
  4*(log (5/4)+(1+d*(8/5-1))/(5/4)-1) -
  3*(log (5/3)+(1+d*(8/3-1))/(5/3)-1)

theorem posterior_upper (F : Finset (Row n)) (P : Row n → ℝ)
    (hp : IsProbDist F P) (L : LabelRule n) (i : Fin n)
    (huc : IsUnionClosed F) (hne : F.Nonempty)
    (d : ℝ) (hd : ((F.filter (i ∈ ·)).card : ℝ) ≤ d * F.card) :
    let S := suppXYG F ×ˢ suppXYG F
    let μ := resampledDist F P L
    rvEntropy S μ (fun p => p.1.1 ∪ p.2.1) +
    rvEntropy S μ (fun p => p.1.1 ∪ p.2.2.1) +
    rvEntropy S μ (fun p => p.1.2.1 ∪ p.2.1) +
    rvEntropy S μ (fun p => p.1.2.1 ∪ p.2.2.1) +
    3 * rvEntropy S μ (fun p => p.1.1 ∪ p.1.2.1) ≤
      7 * log F.card - saving d (1 - ∑ x ∈ F.filter (i ∈ ·), P x) := by
  intro S μ
  have hw := isProbDist_resampledDist F P hp L
  have h1 (p) (hs : p ∈ S) : p.1.1 ∈ F := (mem_product.mp (mem_product.mp hs).1).1
  have h2 (p) (hs : p ∈ S) : p.1.2.1 ∈ F :=
    (mem_product.mp (mem_product.mp (mem_product.mp hs).1).2).1
  have h3 (p) (hs : p ∈ S) : p.2.1 ∈ F := (mem_product.mp (mem_product.mp hs).2).1
  have h4 (p) (hs : p ∈ S) : p.2.2.1 ∈ F :=
    (mem_product.mp (mem_product.mp (mem_product.mp hs).2).2).1
  have cross (X Y : SpaceXYG n × SpaceXYG n → Row n)
      (hx : ∀ p ∈ S, X p ∈ F) (hy : ∀ p ∈ S, Y p ∈ F)
      (t b : ℝ) (ht : 1 ≤ t) (hb : 0 < b) :
      rvEntropy S μ (fun p => X p ∪ Y p) ≤
        log F.card + log b + (1+d*(t-1))/b - 1 -
        (1 - ∑ p ∈ S, μ p * (miss i (X p) * miss i (Y p))) * log t := by
    simp_rw [← miss_union]
    exact point_cost F hne i d hd S μ hw _ (fun p hs => huc _ (hx p hs) _ (hy p hs))
      t b ht hb
  have h11 := cross _ _ h1 h3 (8/5) (5/4) (by norm_num) (by norm_num)
  have h12 := cross _ _ h1 h4 (8/5) (5/4) (by norm_num) (by norm_num)
  have h21 := cross _ _ h2 h3 (8/5) (5/4) (by norm_num) (by norm_num)
  have h22 := cross _ _ h2 h4 (8/5) (5/4) (by norm_num) (by norm_num)
  have hz := cross _ _ h1 h2 (8/3) (5/3) (by norm_num) (by norm_num)
  rw [mass_pair F P hp L i] at hz
  have hc := cross_moment F P hp L i
  dsimp only at hc
  simp only [add_mul, mul_add, sum_add_distrib] at hc
  have hnn : 0 ≤ log (8/5) := log_nonneg (by norm_num)
  unfold saving
  linarith only [h11, h12, h21, h22, hz, mul_le_mul_of_nonneg_right hc hnn]

end FranklPoint
#print axioms FranklPoint.posterior_upper
