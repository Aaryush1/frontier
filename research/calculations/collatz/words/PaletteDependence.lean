import Dependence
import GroupPower

/-!
# Shared coefficient palettes for padded sums

Within one common list of positions, different entries may choose the
same scalar sequence or merely agree on the ultrafilter. Collect them
by equality of their germs before invoking the rank bound.
-/

namespace Vocabulary.SequenceLattice
open Finset Filter
open scoped Classical

variable {ι κ σ : Type} [Fintype ι] [Fintype κ]

lemma row_collect (φ : Poly σ →ₐ[ℚ] BoundaryField)
    (v : ι × κ → BoundaryField) (i : ι) (P : κ → Poly σ) :
    ∃ W : nonzeroValues v → Poly σ,
      (∑ j, φ (P j) * v (i,j)) = evaluate φ (fun z : nonzeroValues v => z.val) W := by
  refine ⟨collect v (fun a => if a.1 = i then P a.2 else 0),?_⟩
  rw [evaluate_collect,Fintype.sum_prod_type,sum_eq_single_of_mem i (mem_univ _)]
  · simp
  intro k _ hk
  simp [hk]

theorem palette_dep {q : ℕ} (φ : Poly σ →ₐ[ℚ] BoundaryField)
    (x : ι → BoundaryField) (c : ι × κ → ℕ → ℤ) (P : ι → κ → Poly σ)
    (hq : ∀ n, #(univ.image (fun a => c a n)) ≤ q) (hcard : q < Fintype.card ι)
    {γ : BoundaryField} (hγ : γ ≠ 0)
    (he : ∀ i, γ * x i = ∑ j, φ (P i j) * integral (c (i,j))) :
    ∃ Q : ι → Poly σ, (∃ i, Q i ≠ 0) ∧ evaluate φ x Q = 0 := by
  let v := fun a => integral (c a)
  let V := nonzeroValues v
  have hv : Fintype.card V < Fintype.card ι := by
    rw [Fintype.card_coe]
    exact ((card_le_card (erase_subset _ _)).trans (integral_card c hq)).trans_lt hcard
  have hex (i : ι) : ∃ (D : Poly σ) (W : V → Poly σ),
      D ≠ 0 ∧ φ D * (γ * x i) = evaluate φ (fun z : V => z.val) W := by
    obtain ⟨W,hW⟩ := row_collect φ v i (P i)
    exact ⟨1,W,one_ne_zero,by rw [map_one,one_mul,he]; exact hW⟩
  obtain ⟨Q,hQ,h⟩ := dep_of_small φ (fun i => γ * x i) (fun z : V => z.val) hv hex
  refine ⟨Q,hQ,?_⟩
  apply (mul_eq_zero.mp (show γ * evaluate φ x Q = 0 from ?_)).resolve_left hγ
  rw [evaluate,mul_sum,← h]
  apply sum_congr rfl
  intro i _
  exact mul_left_comm _ _ _

lemma padded_sum (M t D : ℕ → ℕ) (x : ℕ → ℤ) (a b : κ → ℕ → ℕ) (c : κ → ℕ → ℤ)
    (ht : ∀ n, t n ≤ M n)
    (he : ∀ n, (2:ℤ)^(t n) * D n * x n = ∑ j, (2:ℤ)^(a j n) * 3^(b j n) * c j n) :
    integral (fun n => (2:ℤ)^(M n) * D n) * integral x =
      ∑ j, movingPower (fun n => M n - t n + a j n) (b j) * integral (c j) := by
  let f (j : κ) := fun n => (2:ℚ)^(M n - t n + a j n) * 3^(b j n) * (c j n:ℚ)
  let ρ : (ℕ → ℚ) →+ BoundaryField := Germ.coeAddHom (hyperfilter ℕ : Filter ℕ)
  change _ = ∑ j, ρ (f j)
  rw [← map_sum,integral,integral,← Germ.coe_mul]
  change _ = (↑(∑ j, f j) : BoundaryField)
  apply Germ.coe_eq.mpr
  filter_upwards with n
  rw [Finset.sum_apply]
  have z : (2:ℤ)^(M n) * D n * x n =
      ∑ j, (2:ℤ)^(M n - t n + a j n) * 3^(b j n) * c j n := by
    calc
      _ = 2^(M n - t n) * ((2:ℤ)^(t n) * D n * x n) := by
        rw [← mul_assoc,← mul_assoc,← pow_add,Nat.sub_add_cancel (ht n)]
      _ = _ := by
        rw [he,mul_sum]
        apply sum_congr rfl
        intro j _
        simp only [pow_add,mul_assoc]
  simp only [Pi.mul_apply,f]
  exact_mod_cast z

lemma denominator_ne (M D : ℕ → ℕ) (hD : ∀ n, 0 < D n) :
    integral (fun n => (2:ℤ)^(M n) * D n) ≠ 0 := by
  intro hz
  change (↑(fun n => (((2:ℤ)^(M n)*D n:ℤ):ℚ)) : BoundaryField) = ↑(fun _ : ℕ => (0:ℚ)) at hz
  obtain ⟨n,hn⟩ := (Germ.coe_eq.mp hz).exists
  have := hD n
  exact (show (((2:ℤ)^(M n)*D n:ℤ):ℚ) ≠ 0 by positivity) hn

end Vocabulary.SequenceLattice
