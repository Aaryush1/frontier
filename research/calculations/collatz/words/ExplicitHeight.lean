import UniformCoding

/-!
# The numerical exponent in the height bound for parsed endpoints

Use the coefficient bounds from UniformCoding and retain the explicit
height exponent from LargeHeight.impossible. Only the threshold length
of the observation is left ineffective.
-/

namespace CollatzAlphabet.Novel
open CollatzVisits Finset Vocabulary
open scoped Classical

def budget (q H : ℕ) := (2*q+2)^2 * (2*H*(q+1)+1) + 1

/-- The fixed-arity contradiction of HeightFailure, specialized to
the explicit budget. -/
private theorem fixed_threshold (q H r R : ℕ) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ t ≤ R*n, ∀ (a b : Fin r → ℕ) (c : Fin r → ℤ),
      (∀ i, a i+b i ≤ t) → #(univ.image c) ≤ 2*q+1 →
      (∀ i, (c i).natAbs ≤ 2^((2*H*(q+1)+1)*n)) →
      ∀ y : ℕ, (∑ i, (2:ℤ)^(a i)*3^(b i)*c i) = 2^t*(y:ℤ) →
        y ≤ 2^(budget q H*n) := by
  by_contra! bad
  choose N hN using fun k ↦ bad (k+1)
  choose t ht using fun k ↦ (hN k).2
  choose a b c hc using fun k ↦ (ht k).2
  choose y hy using fun k ↦ (hc k).2.2.2
  exact LargeHeight.impossible (q:=2*q+1) (H:=2*H*(q+1)+1) {
    r := r, R := R, N := N, t := t, y := y
    a := fun i k ↦ a k i
    b := fun i k ↦ b k i
    c := fun i k ↦ c k i
    long := fun k ↦ (hN k).1
    ht := fun k ↦ (ht k).1
    hab := fun i k ↦ (hc k).1 i
    hq := fun k ↦ (hc k).2.1
    hc := fun i k ↦ (hc k).2.2.1 i
    he := fun k ↦ (hy k).1
    hy := fun k ↦ (hy k).2
  }

theorem endpoint_height (q H r R : ℕ) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ x ≤ 2^n, ∀ (V : Finset Letter) (t s : ℕ),
      #V ≤ q → (∀ v ∈ V, v.1 ≤ H*n) → s ≤ r → Parses (bits x) V 0 t s →
      t ≤ R*n → T^[t] x ≤ 2^(budget q H*n) := by
  choose B hB using fun k ↦ fixed_threshold q H k R
  refine ⟨(∑ k ∈ range (2*r+2), B k)+1,?_⟩
  intro n hn x hx V t s hq hH hs hp ht
  have hn₁ : 0 < n := by omega
  have hc := hp.encode 0 (encoded_zero x V)
  rw [zero_add,zero_add] at hc
  obtain ⟨ι,I,a,b,c,hι,hab,hc,he⟩ := hc
  have hbn : B (Fintype.card ι) ≤ n := by
    have hh : Fintype.card ι ∈ range (2*r+2) := mem_range.mpr (by omega)
    exact (single_le_sum (f:=B) (fun _ _ ↦ Nat.zero_le _) hh).trans (by omega)
  let e := (Fintype.equivFin ι).symm
  have hcard : #(univ.image fun i ↦ c (e i)) ≤ 2*q+1 := by
    apply le_trans _ (palette_card hq x)
    apply card_le_card
    intro z hz
    obtain ⟨i,_,rfl⟩ := mem_image.mp hz
    exact hc _
  have hh (i : Fin (Fintype.card ι)) : (c (e i)).natAbs ≤ 2^((2*H*(q+1)+1)*n) :=
    uniform_palette_bound hn₁ (by simpa using hx : x ≤ 2^(1*n)) hq hH (hc (e i))
  apply (Nat.le_mul_of_pos_left _ (denom_pos V)).trans
  apply hB (Fintype.card ι) n hbn t ht (fun i ↦ a (e i)) (fun i ↦ b (e i))
    (fun i ↦ c (e i)) (fun i ↦ hab _) hcard hh
  rw [Nat.cast_mul]
  exact (Equiv.sum_comp e (fun i ↦ (2:ℤ)^(a i)*3^(b i)*c i)).trans he

end CollatzAlphabet.Novel
