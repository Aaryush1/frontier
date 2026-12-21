import Alphabet

/-!
# A fixed arity witness to failure of a moving height bound

Obtain an eventual threshold separately for every index cardinality.
A finite sum dominates all these thresholds. This avoids padding by
extra zero coefficients, so the number of allowed coefficient values
remains unchanged.
-/

namespace Vocabulary
open Finset Filter

structure LargeHeight (q H L : ℕ) where
  r : ℕ
  R : ℕ
  N : ℕ → ℕ
  t : ℕ → ℕ
  y : ℕ → ℕ
  a : Fin r → ℕ → ℕ
  b : Fin r → ℕ → ℕ
  c : Fin r → ℕ → ℤ
  long : ∀ n, n+1 ≤ N n
  ht : ∀ n, t n ≤ R*N n
  hab : ∀ i n, a i n + b i n ≤ t n
  hq : ∀ n, #(univ.image (fun i => c i n)) ≤ q
  hc : ∀ i n, (c i n).natAbs ≤ 2^(H*N n)
  he : ∀ n, (∑ i, (2:ℤ)^(a i n) * 3^(b i n) * c i n) = 2^(t n) * (y n:ℤ)
  hy : ∀ n, 2^(L*N n) < y n

variable {q H L : ℕ}

lemma LargeHeight.hN (h : LargeHeight q H L) (n : ℕ) : 1 ≤ h.N n :=
  (Nat.le_add_left 1 n).trans (h.long n)

lemma LargeHeight.tendsto (h : LargeHeight q H L) :
    Tendsto h.N (hyperfilter ℕ : Filter ℕ) atTop := by
  apply tendsto_atTop_mono (f:=id) _ Nat.hyperfilter_le_atTop
  intro n
  exact (Nat.le_succ n).trans (h.long n)

private theorem fixed_no_large (h : LargeHeight q H L → False) (r R : ℕ) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ t ≤ R*n, ∀ (a b : Fin r → ℕ) (c : Fin r → ℤ),
      (∀ i, a i + b i ≤ t) → #(univ.image c) ≤ q → (∀ i, (c i).natAbs ≤ 2^(H*n)) →
      ∀ y : ℕ, (∑ i, (2:ℤ)^(a i) * 3^(b i) * c i) = 2^t * (y:ℤ) →
        y ≤ 2^(L*n) := by
  by_contra! hh
  choose N hN using fun k => hh (k+1)
  choose t ht using fun k => (hN k).2
  choose a b c hc using fun k => (ht k).2
  choose y hy using fun k => (hc k).2.2.2
  exact h {
    r := r
    R := R
    N := N
    t := t
    y := y
    a := fun i k => a k i
    b := fun i k => b k i
    c := fun i k => c k i
    long := fun k => (hN k).1
    ht := fun k => (ht k).1
    hab := fun i k => (hc k).1 i
    hq := fun k => (hc k).2.1
    hc := fun i k => (hc k).2.2.1 i
    he := fun k => (hy k).1
    hy := fun k => (hy k).2
  }

theorem heightLaw_of_no_large (h : ∀ q H : ℕ, ∃ L : ℕ, LargeHeight q H L → False) :
    CollatzAlphabet.HeightLaw := by
  intro q H
  obtain ⟨L,hL⟩ := h q H
  refine ⟨L,?_⟩
  intro r R
  choose K hK using fun k => fixed_no_large hL k R
  refine ⟨∑ k ∈ range (r+1), K k,?_⟩
  intro n hn t ht ι inst hcard a b c hab hq hc y he
  have hcut : K (Fintype.card ι) ≤ n :=
    (single_le_sum (f:=K) (fun _ _ => Nat.zero_le _) (mem_range.mpr (Nat.lt_succ_of_le hcard))).trans hn
  let e := (Fintype.equivFin ι).symm
  have hs : univ.image (fun i => c (e i)) ⊆ univ.image c := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact mem_image_of_mem _ (mem_univ _)
  apply hK (Fintype.card ι) n hcut t ht (fun i => a (e i)) (fun i => b (e i))
    (fun i => c (e i)) (fun i => hab _) ((card_le_card hs).trans hq) (fun i => hc _) y
  exact (Equiv.sum_comp e (fun i => (2:ℤ)^(a i) * 3^(b i) * c i)).trans he

end Vocabulary
