import LatticeBasis

/-!
# Lifting lattice bases with uniform growth bounds

Choose the specified affine combinations pointwise. This leaves their
classes unchanged and supplies bounds on every index.
-/

namespace Vocabulary.SequenceLattice
open Filter Finset

variable {ι : Type} [Fintype ι]

private lemma estimate (a : ι → ℕ → ℕ) (N : ℕ → ℕ) {R : ℕ}
    (hN : ∀ n, 1 ≤ N n) (ha : ∀ i n, a i n ≤ R*N n)
    (d : ℤ) (r : ι → ℤ) (n : ℕ) :
    (d + ∑ i, r i * (a i n : ℤ)).natAbs ≤
      (d.natAbs + ∑ i, (r i).natAbs * R)*N n := by
  rw [add_mul,sum_mul]
  apply (Int.natAbs_add_le _ _).trans
  apply Nat.add_le_add (Nat.le_mul_of_pos_right _ (hN n))
  apply (Int.natAbs_sum_le _ _).trans
  apply sum_le_sum
  intro i _
  rw [Int.natAbs_mul,Int.natAbs_natCast,mul_assoc]
  exact Nat.mul_le_mul_left _ (ha i n)

theorem bounded_basis (a : ι → ℕ → ℕ) (N : ℕ → ℕ) {R : ℕ}
    (hN : ∀ n, 1 ≤ N n) (ha : ∀ i n, a i n ≤ R*N n) :
    ∃ (s : ℕ) (u : Fin s → ℕ → ℤ) (v : ι → Fin s → ℤ) (b : ι → ℤ) (D : ℕ),
      (∀ j n, (u j n).natAbs ≤ D*N n) ∧
      (∀ i, ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), (a i n : ℤ) = b i + ∑ j, v i j * u j n) ∧
      (∀ (r : Fin s → ℤ) (c : ℤ),
        (∀ᶠ n in (hyperfilter ℕ : Filter ℕ), ∑ j, r j * u j n = c) → ∀ j, r j = 0) := by
  obtain ⟨s,u,v,b,w,d,ha',hu,hi⟩ := lattice_basis (fun i n => (a i n : ℤ))
  let u' := fun (j : Fin s) (n : ℕ) => d j + ∑ i, w j i * (a i n : ℤ)
  let K := fun j => (d j).natAbs + ∑ i, (w j i).natAbs * R
  have he : ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), ∀ j, u j n = u' j n :=
    eventually_all.mpr hu
  refine ⟨s,u',v,b,∑ j, K j,?_,?_,?_⟩
  · intro j n
    have hk : K j ≤ ∑ k, K k := single_le_sum (f:=K) (fun _ _ => Nat.zero_le _) (mem_univ j)
    exact (estimate a N hN ha (d j) (w j) n).trans (Nat.mul_le_mul_right _ hk)
  · intro i
    filter_upwards [ha' i,he] with n hn he'
    simpa only [he'] using hn
  intro r c hc
  apply hi r c
  filter_upwards [hc,he] with n hn he'
  simpa only [he'] using hn

end Vocabulary.SequenceLattice
