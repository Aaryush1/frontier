import GrowthDefs
import Shape
import UnitFromVariables

/-!
# Grouping shifted powers by equal coefficient germs

A pointwise bound on the number of distinct coefficients passes to
germs by simultaneous separation of finitely many unequal pairs.
Group all nonzero terms by their coefficient germ, collecting equal
coefficients in a polynomial whose support inherits the weight bound.
-/
noncomputable section
namespace Vocabulary
open Finset Filter MvPolynomial
open scoped Classical

def movingPower (a b : ℕ → ℕ) : BoundaryField :=
  ↑(fun n => (2:ℚ)^(a n) * 3^(b n))

namespace SequenceLattice

variable {ι σ : Type} [Fintype ι]

lemma integral_card (c : ι → ℕ → ℤ) {q : ℕ}
    (hq : ∀ n, #(univ.image (fun i => c i n)) ≤ q) :
    #(univ.image (fun i => integral (c i))) ≤ q := by
  have hs : ∀ᶠ n in (hyperfilter ℕ : Filter ℕ),
      ∀ i j, c i n = c j n → integral (c i) = integral (c j) := by
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro j
    by_cases he : integral (c i) = integral (c j)
    · exact Eventually.of_forall fun _ _ => he
    have hn : ¬ (∀ᶠ n in (hyperfilter ℕ : Filter ℕ), c i n = c j n) := by
      intro h
      exact he (Germ.coe_eq.mpr (h.mono fun _ hi => congrArg Int.cast hi))
    exact (not_eventually.mp hn).eventually.mono fun _ h hh => (h hh).elim
  obtain ⟨n,hn⟩ := hs.exists
  let f (z : ℤ) := if h : ∃ i, c i n = z then integral (c h.choose) else 0
  have sub : univ.image (fun i => integral (c i)) ⊆
      (univ.image (fun i => c i n)).image f := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    refine mem_image.mpr ⟨c i n,mem_image.mpr ⟨i,mem_univ _,rfl⟩,?_⟩
    have hi : ∃ j, c j n = c i n := ⟨i,rfl⟩
    rw [show f (c i n) = integral (c hi.choose) from dif_pos hi]
    exact hn _ _ hi.choose_spec
  exact (card_le_card sub).trans (card_image_le.trans (hq n))

def nonzeroValues (x : ι → BoundaryField) := (univ.image x).erase 0

def collect (x : ι → BoundaryField) (P : ι → Poly σ) (j : nonzeroValues x) :=
  ∑ i, if x i = j.val then P i else 0

lemma evaluate_collect (φ : Poly σ →ₐ[ℚ] BoundaryField)
    (x : ι → BoundaryField) (P : ι → Poly σ) :
    evaluate φ (fun j : nonzeroValues x => j.val) (collect x P) =
      ∑ i, φ (P i) * x i := by
  simp only [evaluate,collect,map_sum,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  by_cases hx : x i = 0
  · rw [hx,mul_zero]
    apply sum_eq_zero
    intro j _
    rw [if_neg (Ne.symm (mem_erase.mp j.property).1),map_zero,zero_mul]
  let z : nonzeroValues x := ⟨x i,mem_erase.mpr ⟨hx,mem_image_of_mem _ (mem_univ i)⟩⟩
  rw [sum_eq_single_of_mem z (mem_univ _)]
  · rw [if_pos (show x i = z.val from rfl)]
  intro j _ hj
  rw [if_neg (show x i ≠ j.val from fun he => hj (Subtype.ext he.symm)),map_zero,zero_mul]

lemma shape_collect (x : ι → BoundaryField) (d : ι → Expn σ) (r : ι → ℚ)
    {w : Place → Weight σ} {S : ℝ} (h : ∀ i, w 0 (d i) - w 1 (d i) ≤ S)
    (j : nonzeroValues x) : Shape w S (collect x (fun i => monomial (d i) (r i)) j) := by
  intro m hm
  by_contra hh
  apply mem_support_iff.mp hm
  rw [collect,coeff_sum]
  apply sum_eq_zero
  intro i _
  have hi : d i ≠ m := by
    intro he
    exact hh (he ▸ h i)
  by_cases hx : x i = j.val
  · simp [hx,coeff_monomial,hi]
  simp [hx]

end SequenceLattice

open SequenceLattice

theorem group_power_terms {ι σ : Type} [Fintype ι]
    {g : Scale BoundaryField} {φ : Poly σ →ₐ[ℚ] BoundaryField} {w : Place → Weight σ}
    (U : UnitMap g φ w) (a b : ι → ℕ → ℕ) (c : ι → ℕ → ℤ) {q : ℕ}
    (hq : ∀ n, #(univ.image (fun i => c i n)) ≤ q)
    {e : Expn σ} {d : ι → Expn σ} {r : ι → ℚ} (hr : ∀ i, r i ≠ 0)
    (he : ∀ i, mv φ e * movingPower (a i) (b i) = algebraMap ℚ BoundaryField (r i) * mv φ (d i))
    {T : ℝ} {B : Place → ℝ}
    (hm : ∀ i, movingPower (a i) (b i) ∈ g.ring)
    (ht : ∀ i, g.rate 0 (movingPower (a i) (b i)) - g.rate 1 (movingPower (a i) (b i)) ≤ T)
    (hc : ∀ i, integral (c i) ∈ g.ring)
    (hb : ∀ v i, integral (c i) ≠ 0 → g.rate v (integral (c i)) ≤ B v) :
    ∃ (δ : Type) (_ : Fintype δ) (u : δ → BoundaryField) (F : δ → Poly σ),
      Fintype.card δ ≤ q ∧ (∀ j, u j ≠ 0) ∧ (∀ j, u j ∈ g.ring) ∧
      (∀ v j, g.rate v (u j) ≤ B v) ∧
      (∀ j, Shape w (T + (w 0 e - w 1 e)) (F j)) ∧
      mv φ e * (∑ i, movingPower (a i) (b i) * integral (c i)) = evaluate φ u F := by
  let x := fun i => integral (c i)
  let V := nonzeroValues x
  let u := fun j : V => j.val
  have hu (j : V) : u j ≠ 0 := (mem_erase.mp j.property).1
  have hv (j : V) : ∃ i, integral (c i) = u j := by
    obtain ⟨i,_,hi⟩ := mem_image.mp (mem_erase.mp j.property).2
    exact ⟨i,hi⟩
  refine ⟨V,inferInstance,u,collect x (fun i => monomial (d i) (r i)),?_,hu,?_,?_,?_,?_⟩
  · rw [Fintype.card_coe]
    exact (card_le_card (erase_subset _ _)).trans (integral_card c hq)
  · intro j
    obtain ⟨i,hi⟩ := hv j
    rw [← hi]
    exact hc i
  · intro v j
    obtain ⟨i,hi⟩ := hv j
    rw [← hi]
    exact hb _ _ (hi ▸ hu j)
  · apply shape_collect
    intro i
    rw [U.shift_rates (hm i) (hr i) (he i) 0,U.shift_rates (hm i) (hr i) (he i) 1]
    linarith only [ht i]
  change _ = evaluate φ (fun j : nonzeroValues x => j.val) _
  rw [evaluate_collect,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [← mul_assoc,he,mon_eval,Algebra.smul_def]

end Vocabulary
