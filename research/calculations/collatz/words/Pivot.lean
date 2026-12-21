import MonomialBox
import Scale

/-!
# Local pivot selection and counting

A maximizing monomial is removed at all shifts allowed by the box.
The monomial weights of those shifts sum to zero across the places.
-/
noncomputable section
namespace Vocabulary
open Finset MvPolynomial
open scoped Classical

variable {σ ι K : Type} [Fintype ι] [Field K] [Algebra ℚ K]
  {φ : Poly σ →ₐ[ℚ] K} {g : Scale K} {w : Place → Weight σ}
  {P : ι → Poly σ} {B : Place → ι → ℝ}

lemma pivot [LinearOrder σ] (hp : ∃ i, P i ≠ 0) (b : ι → ℝ) (W : Weight σ) :
    ∃ i d, TopTerm W (P i) d ∧
      ∀ j e, e ∈ (P j).support → b j + W e ≤ b i + W d := by
  let s := univ.filter fun i => P i ≠ 0
  have hs : s.Nonempty := by
    obtain ⟨i,hi⟩ := hp
    exact ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  have h (i : s) : ∃ d, TopTerm W (P i.val) d :=
    top_exists W (mem_filter.mp i.property).2
  choose d hd using h
  obtain ⟨i,_,hi⟩ := exists_max_image (univ : Finset s) (fun i => b i.val + W (d i))
    (by obtain ⟨j,hj⟩ := hs; exact ⟨⟨j,hj⟩,mem_univ _⟩)
  refine ⟨i.val,d i,hd i,?_⟩
  intro j e he
  have hj : j ∈ s := mem_filter.mpr ⟨mem_univ _,by intro hn; simp [hn] at he⟩
  refine le_trans ?_ (hi ⟨j,hj⟩ (mem_univ _))
  have hl : W e ≤ W (d ⟨j,hj⟩) :=
    Prod.Lex.monotone_fst _ _ ((hd ⟨j,hj⟩).bound e he)
  exact add_le_add le_rfl hl

def cell (B : Place → ι → ℝ) (w : Place → Weight σ) (v : Place) (z : ι × Expn σ) :=
  B v z.1 + w v z.2

lemma sum_world [Fintype σ] (a : UnitMap g φ w) (B : Place → ι → ℝ) (n : ℕ) :
    (∑ v, ∑ z ∈ world ι σ n, cell B w v z) =
      (#(outer σ n) : ℝ) * ∑ v, ∑ i, B v i := by
  unfold world cell
  simp only [sum_product,sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum]
  have h : ∑ v, ∑ x ∈ outer σ n, w v x = 0 := by
    rw [sum_comm]
    simp only [a.balance,sum_const_zero]
  rw [h,mul_zero,add_zero]

lemma sum_deleted [Fintype σ] (a : UnitMap g φ w) (B : Place → ι → ℝ)
    (n : ℕ) (i : Place → ι) (d : Place → Expn σ) :
    (∑ v, ∑ z ∈ deleted P n (i v) (d v), cell B w v z) =
      (#(inner P n) : ℝ) * ∑ v, (B v (i v) + w v (d v)) := by
  have h (v : Place) :
      (∑ z ∈ deleted P n (i v) (d v), cell B w v z) =
        (#(inner P n) : ℝ) * (B v (i v) + w v (d v)) +
        ∑ x ∈ inner P n, w v x := by
    rw [deleted,sum_map]
    change (∑ x ∈ inner P n, (B v (i v) + w v (d v + x))) = _
    simp only [map_add,← add_assoc,sum_add_distrib,sum_const,nsmul_eq_mul]
    ring
  have ht : ∑ v, ∑ x ∈ inner P n, w v x = 0 := by
    rw [sum_comm]
    simp only [a.balance,sum_const_zero]
  simp only [h,sum_add_distrib,← mul_sum,ht,add_zero]

end Vocabulary
