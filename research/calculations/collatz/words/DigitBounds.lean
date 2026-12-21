import TernaryChain
import DigitVisits

/-!
# Sparse-state visit bounds for the two Collatz maps

In any positive simple path of N inputs, let M count states with ternary
digit sum at most r+1, or odd states with binary digit sum at most r+1.
Then M^(r+1) is at most a constant depending only on r times N^r.
The same estimate controls exits from the set of binary-sparse states.
-/

namespace CollatzAlphabet.Digits
open CollatzVisits CollatzConjecture Finset
open scoped Classical
noncomputable section

def ternary (f : ℕ → ℕ) (r x N : ℕ) :=
  (range N).filter fun i => weight 3 (f^[i] x) ≤ r+1

def exits (f : ℕ → ℕ) (r x N : ℕ) :=
  (range N).filter fun i => weight 2 (f^[i] x) ≤ r+1 ∧ r+1 < weight 2 (f^[i+1] x)

def Price (r C D : ℕ) := (2*D)^(r+1)+2^(r+1)*C+C

variable {f : ℕ → ℕ} {r B C m v D x N : ℕ}

lemma pay_cluster (h : v^(r+1) ≤ C*N^r) (hm : m ≤ v+D) (hn : 0 < N) :
    m^(r+1) ≤ Price r C D*N^r := by
  rcases le_total v D with hv|hv
  · apply le_trans (Nat.pow_le_pow_left (show m ≤ 2*D by omega) _)
    exact le_trans (by unfold Price; omega : (2*D)^(r+1) ≤ Price r C D)
      (Nat.le_mul_of_pos_right _ (by positivity))
  apply (Nat.pow_le_pow_left (show m ≤ 2*v by omega) _).trans
  rw [mul_pow]
  apply (Nat.mul_le_mul_left _ h).trans
  rw [← mul_assoc]
  exact Nat.mul_le_mul_right _ (by unfold Price;omega)

lemma exit_subset (he : ∀ z, Even z → 2*f z = z) :
    exits f r x N ⊆ visits f 2 r x N := by
  intro i hi
  obtain ⟨ht,hl,hu⟩ := mem_filter.mp hi
  refine mem_filter.mpr ⟨ht,?_,hl⟩
  intro hh
  rw [Function.iterate_succ_apply',← binary_double (f _),he _ (Nat.even_iff.mpr hh)] at hu
  exact hu.not_ge hl

def VisitBounds (f : ℕ → ℕ) (r C : ℕ) : Prop :=
  ∀ x N, 0 < x → Set.InjOn (fun i : ℕ => f^[i] x) (Set.Iio N) →
    #(ternary f r x N)^(r+1) ≤ C*N^r ∧
    #(visits f 2 r x N)^(r+1) ≤ C*N^r ∧
    #(exits f r x N)^(r+1) ≤ C*N^r

theorem PowerSaving.extend (g : PowerSaving f r C) (h : Backward f)
    (he : ∀ z, Even z → 2*f z = z)
    (hB : ∀ y t : ℕ, 0 < y → weight 3 y ≤ r+1 → weight 3 (2^t*y) ≤ r+1 → t ≤ B) :
    VisitBounds f r (Price r C (B+1)) := by
  intro x N hx hi
  have hbin := (g 2 (.inl rfl) x N hi).trans
    (Nat.mul_le_mul_right _ (show C ≤ Price r C (B+1) by unfold Price; omega))
  refine ⟨?_,hbin,(Nat.pow_le_pow_left (card_le_card (exit_subset he)) _).trans hbin⟩
  by_cases hn : N = 0
  · simp [ternary,hn]
  have sub : ternary f r x N ⊆ visits f 3 r x N ∪ nonunits f (r+1) x N := by
    intro i h'
    obtain ⟨hi',hw⟩ := mem_filter.mp h'
    by_cases hz : 3 ∣ f^[i] x
    · exact mem_union_right _ (mem_filter.mpr ⟨hi',hz,hw⟩)
    exact mem_union_left _ (mem_filter.mpr ⟨hi',fun e => hz (Nat.dvd_of_mod_eq_zero e),hw⟩)
  exact pay_cluster (g 3 (.inr rfl) x N hi) ((card_le_card sub).trans
    ((card_union_le _ _).trans (Nat.add_le_add le_rfl (h.cluster hB hx)))) (Nat.pos_of_ne_zero hn)

theorem digit_bounds (r : ℕ) : ∃ C, VisitBounds T r C ∧ VisitBounds collatzStep r C := by
  obtain ⟨C,ht,ho⟩ := sparse_visits r
  obtain ⟨B,hB⟩ := bounded_doublings (r+1)
  exact ⟨Price r C (B+1),ht.extend backward_shortcut (fun _ => peel_even) hB,
    ho.extend backward_ordinary (fun z he => by
      rw [collatzStep,if_pos he]
      rw [Nat.even_iff] at he
      omega) hB⟩

end
end CollatzAlphabet.Digits
