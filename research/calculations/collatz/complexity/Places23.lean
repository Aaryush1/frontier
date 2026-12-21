import Powers
import DiophantineApproximation.RationalPlaces
import Mathlib.NumberTheory.NumberField.House

/-!
# Evaluation at the places ∞, 2, 3

We use the product conventions of Ralf Stephan's formalisation of
Evertse's theorem. At 2 the selected product retains only one factor.
The product of all relevant places has the weight used in Adic23.
-/
namespace CollatzPieces
open Finset NumberField IsDedekindDomain
noncomputable section

def p2 : Nat.Primes := ⟨2,by decide⟩
def p3 : Nat.Primes := ⟨3,by decide⟩

abbrev v2 := Rat.finitePlace p2
abbrev v3 := Rat.finitePlace p3

def primePair : Finset (HeightOneSpectrum (𝓞 ℚ)) :=
  open scoped Classical in {v2.maximalIdeal,v3.maximalIdeal}

def selected : Set (AbsoluteValue ℚ ℝ) := {v2.1}

/-- The special case of NumberField.placeProd on the chosen finite set
of two places. -/
def prodQ (T : Set (AbsoluteValue ℚ ℝ)) (g : AbsoluteValue ℚ ℝ → ℝ) : ℝ :=
  (∏ v : InfinitePlace ℚ, T.mulIndicator g v.1 ^ v.mult) *
    ∏ P ∈ primePair, T.mulIndicator g (FinitePlace.mk P).1

lemma two_ne_three : v2 ≠ v3 := by
  intro h
  exact (by decide : p2 ≠ p3) (Rat.finitePlace_injective h)

lemma ideals_ne : v2.maximalIdeal ≠ v3.maximalIdeal := by
  intro h
  apply two_ne_three
  rw [← FinitePlace.mk_maximalIdeal v2,← FinitePlace.mk_maximalIdeal v3]
  exact congrArg FinitePlace.mk h

lemma pair_eval (f : AbsoluteValue ℚ ℝ → ℝ) :
    (∏ P ∈ primePair, f (FinitePlace.mk P).1) = f v2.1 * f v3.1 := by
  classical
  rw [primePair,prod_insert (by simpa using ideals_ne), prod_singleton,
    FinitePlace.mk_maximalIdeal,FinitePlace.mk_maximalIdeal]

lemma selected_eval (f : AbsoluteValue ℚ ℝ → ℝ) : prodQ selected f = f v2.1 := by
  have hi : (default : InfinitePlace ℚ).1 ∉ selected := by
    change (default : InfinitePlace ℚ).1 ≠ v2.1
    rw [Subsingleton.elim (default : InfinitePlace ℚ) Rat.infinitePlace,
      v2, Rat.finitePlace_val]
    exact Rat.infinitePlace_val_ne_padic _
  have h3 : v3.1 ∉ selected := fun e => two_ne_three (Subtype.ext (Eq.symm e))
  have h2 : v2.1 ∈ selected := Set.mem_singleton _
  rw [prodQ,Fintype.prod_unique,pair_eval,Set.mulIndicator_of_notMem hi,
    Set.mulIndicator_of_notMem h3,Set.mulIndicator_of_mem h2,one_pow,mul_one,one_mul]

lemma norm_two (z : ℤ) : v2.1 (z:ℚ) = nu 2 z :=
  Rat.finitePlace_apply p2 _

lemma all_eval (z : ℤ) : prodQ Set.univ (fun v => v (z:ℚ)) = weight z := by
  have hmult : (InfinitePlace.mult (default : InfinitePlace ℚ)) = 1 := by
    have h := InfinitePlace.sum_mult_eq (K := ℚ)
    rwa [Fintype.sum_unique, Module.finrank_self] at h
  have hi : (default : InfinitePlace ℚ).1 (z:ℚ) = z.natAbs := by
    rw [← InfinitePlace.coe_apply, Rat.infinitePlace_apply]
    simp
  have h3 : v3.1 (z:ℚ) = nu 3 z := Rat.finitePlace_apply p3 _
  simp only [prodQ, Set.mulIndicator_univ]
  rw [Fintype.prod_unique, hmult,pow_one,pair_eval (fun v => v (z:ℚ)),hi,norm_two,h3,
    weight,mul_assoc]

/-- Instance of the product estimate needed here. The power p is
chosen after specifying the coefficient desired in the length bound. -/
def PlaceBound (p : ℕ) : Prop :=
  ∀ (ι : Type) [Fintype ι], ∃ C : ℝ, 0 < C ∧ ∀ (x : ι → ℚ), (∀ i, IsIntegral ℤ (x i)) →
    (∀ I : Finset ι, I.Nonempty → ∑ i ∈ I, x i ≠ 0) →
    C * prodQ selected (fun v => ⨆ i, v (x i)) * (⨆ i, house (x i)) ^ (-((p:ℝ)⁻¹)) ≤
      (∏ i, prodQ Set.univ (fun v => v (x i))) * prodQ selected (fun v => v (∑ i, x i))

theorem PlaceBound.integer {p : ℕ} (h : PlaceBound p) : Rational23 p := by
  intro ι _ _
  obtain ⟨c,hc,ha⟩ := h ι
  refine ⟨c,hc,?_⟩
  intro f hv
  have he := ha (fun i => (f i:ℚ)) (fun i => isIntegral_algebraMap (x:=f i)) (by
    intro I hi
    rw [← Int.cast_sum]
    exact_mod_cast hv I hi)
  have hz (z : ℤ) : house (z:ℚ) = (z.natAbs:ℝ) := by simp
  simp only [selected_eval,norm_two,all_eval,hz,← Int.cast_sum] at he
  exact he

end
end CollatzPieces
