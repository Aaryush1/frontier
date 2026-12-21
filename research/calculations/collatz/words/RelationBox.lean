import EliminateTop
import Pivot

/-!
# A bound for the weights of a principal relation

An upper bound for each input rate gives an upper bound for *all*
monomials in the relation. Translation over a large box removes
dependence on the degree or number of terms.
-/
noncomputable section
namespace Vocabulary
open MvPolynomial Finset Filter Topology
open scoped Classical

variable {σ ι K : Type} [Fintype σ] [Fintype ι] [LinearOrder σ]
  [Field K] [Algebra ℚ K] {g : Scale K} {φ : Poly σ →ₐ[ℚ] K}
  {w : Place → Weight σ} {u : ι → K} {P : ι → Poly σ} {B : Place → ι → ℝ}

lemma box_limit (s k : ℕ) (X Y : ℝ) (h : ∀ n : ℕ, (n:ℝ)^s * X ≤ ((n:ℝ)+k)^s * Y) :
    X ≤ Y := by
  have ht : Tendsto (fun n : ℕ => (k:ℝ)/(n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hu : Tendsto (fun n : ℕ => (1 + (k:ℝ)/(n:ℝ))^s * Y) atTop (𝓝 Y) := by
    simpa only [add_zero,one_pow,one_mul] using
      (((tendsto_const_nhds (x:=(1:ℝ))).add ht).pow s).mul_const Y
  apply ge_of_tendsto hu
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  apply le_of_mul_le_mul_left _ (pow_pos hp s)
  rw [← mul_assoc,← mul_pow,mul_add,mul_one,mul_div_cancel₀ _ hp.ne']
  exact h n

theorem principal_bound (a : UnitMap g φ w) (p : Principal φ u P)
    (hu : ∀ i, u i ∈ g.ring) (hn : ∀ i, u i ≠ 0)
    (hB : ∀ v i, g.rate v (u i) ≤ B v i) :
    ∃ W : Place → ℝ, (∀ v i d, d ∈ (P i).support → B v i + w v d ≤ W v) ∧
      ∑ v, W v ≤ ∑ v, ∑ i, B v i := by
  choose i d hd hm using fun v => pivot p.1 (B v) (w v)
  let W (v : Place) := B v (i v) + w v (d v)
  refine ⟨W,hm,?_⟩
  have hbox (n : ℕ) :
      (#(inner P n):ℝ) * ∑ v, W v ≤ (#(outer σ n):ℝ) * ∑ v, ∑ j, B v j := by
    let D (v : Place) := keep P n (i v) (d v)
    have hsc := g.bases _ (atom φ u) D
      (fun _ _ _ => g.ring.mul_mem (a.mem _) (hu _))
      (fun v => independent_keep p (hd v) n)
      (fun v => (span_keep p (hd v) n).trans (span_keep p (hd 0) n).symm)
    have hsk : 0 ≤ ∑ v, ∑ z ∈ D v, cell B w v z := by
      apply le_trans hsc
      apply sum_le_sum
      intro v _
      apply sum_le_sum
      intro z _
      rw [atom,g.mul _ _ (a.mem _) _ (hu _) (a.nz _) (hn _),a.rates,add_comm]
      exact add_le_add (hB v _) le_rfl
    change (#(inner P n):ℝ) * ∑ v, (B v (i v) + w v (d v)) ≤ _
    rw [← sum_deleted a B n i d,← sum_world a B n]
    have he : (∑ v, ∑ z ∈ D v, cell B w v z) +
        ∑ v, ∑ z ∈ deleted P n (i v) (d v), cell B w v z =
        ∑ v, ∑ z ∈ world ι σ n, cell B w v z := by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun v _ => sum_keep (hd v).mem _
    exact he ▸ le_add_of_nonneg_left hsk
  have hw : 0 ≤ ∑ v, W v := by
    obtain ⟨j,hj⟩ := p.1
    obtain ⟨e,he⟩ := top_exists (w 0) hj
    have hl : 0 ≤ ∑ v, B v j := (g.total (u j) (hu j) (hn j)).trans
      (sum_le_sum fun v _ => hB v j)
    have hr := sum_le_sum (s:=univ) (fun v _ => hm v j e he.mem)
    rw [sum_add_distrib,a.balance,add_zero] at hr
    exact hl.trans hr
  obtain ⟨k,hk⟩ := inner_large P
  apply box_limit (Fintype.card σ) k
  intro n
  have hs := (mul_le_mul_of_nonneg_right
    (Nat.cast_le (α:=ℝ) |>.mpr (card_le_card (hk n))) hw).trans (hbox (n+k))
  simpa only [card_outer,Nat.cast_pow,Nat.cast_add] using hs

end Vocabulary
