import PointPost
import TwoCost

/-!
# Entropy saving from two points

Use the same posterior moment inequality separately at each point, and
the joint normalizer bound for the two tilted Gibbs comparisons.
-/
open Real Finset FranklEntropy YangZhangCore
namespace FranklPoint
variable {n : ℕ}
private abbrev Row (n : ℕ) := Finset (Fin n)

noncomputable def gain (p : ℝ) : ℝ :=
  (6*p-2*p^2)*log (8/5) + 3*(2*p-p^2)*log (8/3)

noncomputable def two_saving (d p : ℝ) : ℝ :=
  gain 0.4005 + gain p - 4*(log (25/16)+cap d p (8/5)/(25/16)-1) -
  3*(log (25/9)+cap d p (8/3)/(25/9)-1)

theorem two_posterior_upper (F : Finset (Row n)) (P : Row n → ℝ)
    (hp : IsProbDist F P) (L : LabelRule n) (i j : Fin n)
    (huc : IsUnionClosed F) (hne : F.Nonempty)
    (d r : ℝ) (hd : TiltBound F i j d r)
    (hi : (∑ x ∈ F.filter (i ∈ ·), P x) = 0.4005)
    (hj : (∑ x ∈ F.filter (j ∈ ·), P x) = r) :
    let S := suppXYG F ×ˢ suppXYG F
    let μ := resampledDist F P L
    rvEntropy S μ (fun p => p.1.1 ∪ p.2.1) +
    rvEntropy S μ (fun p => p.1.1 ∪ p.2.2.1) +
    rvEntropy S μ (fun p => p.1.2.1 ∪ p.2.1) +
    rvEntropy S μ (fun p => p.1.2.1 ∪ p.2.2.1) +
    3 * rvEntropy S μ (fun p => p.1.1 ∪ p.1.2.1) ≤
      7 * log F.card - two_saving d r := by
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
        log F.card + log b + cap d r t/b - 1 -
        (1 - ∑ p ∈ S, μ p * (miss i (X p) * miss i (Y p))) * log t -
        (1 - ∑ p ∈ S, μ p * (miss j (X p) * miss j (Y p))) * log t := by
    simp_rw [← miss_union]
    exact two_cost F hne i j d r hd S μ hw _ (fun p hs => huc _ (hx p hs) _ (hy p hs))
      t b ht hb
  have h11 := cross _ _ h1 h3 (8/5) (25/16) (by norm_num) (by norm_num)
  have h12 := cross _ _ h1 h4 (8/5) (25/16) (by norm_num) (by norm_num)
  have h21 := cross _ _ h2 h3 (8/5) (25/16) (by norm_num) (by norm_num)
  have h22 := cross _ _ h2 h4 (8/5) (25/16) (by norm_num) (by norm_num)
  have hz := cross _ _ h1 h2 (8/3) (25/9) (by norm_num) (by norm_num)
  rw [mass_pair F P hp L i, mass_pair F P hp L j, hi, hj] at hz
  have hc := cross_moment F P hp L i
  have he := cross_moment F P hp L j
  dsimp only at hc he
  rw [hi] at hc
  rw [hj] at he
  simp only [add_mul, mul_add, sum_add_distrib] at hc he
  have hnn : 0 ≤ log (8/5) := log_nonneg (by norm_num)
  unfold two_saving gain
  linarith only [h11, h12, h21, h22, hz, mul_le_mul_of_nonneg_right hc hnn,
    mul_le_mul_of_nonneg_right he hnn]

end FranklPoint
#print axioms FranklPoint.two_posterior_upper
