import UniformHeight
import Coding

/-!
# Uniform endpoint bounds when the initial value varies

The dependence on the initial value in the palette is confined to the
single coefficient formed from the common denominator and that value.
When x ≤ 2^(Jn), its cost in the exponential bound is at most J.
-/

namespace CollatzAlphabet
open Finset CollatzVisits
open scoped Classical

lemma uniform_palette_bound {q J H n x : ℕ} {V : Finset Letter} (hn : 0 < n)
    (hx : x ≤ 2^(J*n)) (hq : #V ≤ q) (hH : ∀ v ∈ V, v.1 ≤ H*n)
    {z : ℤ} (hz : z ∈ palette V x) :
    z.natAbs ≤ 2^((2*H*(q+1)+J)*n) := by
  rcases mem_insert.mp hz with rfl|hz
  · rw [Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_natCast]
    apply (Nat.mul_le_mul (denom_bound hq hH) hx).trans
    rw [← pow_add,add_mul]
    apply Nat.pow_le_pow_right (by decide)
    exact Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))) le_rfl
  exact palette_bound hn hq hH (x:=J) (mem_insert_of_mem hz)

theorem uniform_coding : ∀ J q H : ℕ, ∃ q' H' : ℕ, ∀ r : ℕ, ∃ r' : ℕ,
    ∀ n > 0, ∀ x ≤ 2^(J*n), ∀ (V : Finset Letter) (t s : ℕ), #V ≤ q →
    (∀ v ∈ V, v.1 ≤ H*n) → s ≤ r → Parses (bits x) V 0 t s →
    ∃ (ι : Type) (_ : Fintype ι) (a b : ι → ℕ) (c : ι → ℤ) (y : ℕ),
      Fintype.card ι ≤ r' ∧ (∀ i, a i + b i ≤ t) ∧
      #(univ.image c) ≤ q' ∧ (∀ i, (c i).natAbs ≤ 2^(H'*n)) ∧
      (∑ i, (2:ℤ)^(a i) * 3^(b i) * c i) = 2^t * (y:ℤ) ∧ T^[t] x ≤ y := by
  intro J q H
  refine ⟨2*q+1,2*H*(q+1)+J,fun r => ⟨2*r+1,?_⟩⟩
  intro n hn x hx V t s hq hH hs hp
  have hc := hp.encode 0 (encoded_zero x V)
  rw [zero_add,zero_add] at hc
  obtain ⟨ι,F,a,b,c,hN,hab,hc,hf⟩ := hc
  refine ⟨ι,F,a,b,c,denom V * T^[t] x,by omega,hab,?_,?_,?_,?_⟩
  · apply le_trans _ (palette_card hq x)
    apply card_le_card
    intro z hz
    obtain ⟨i,_,rfl⟩ := mem_image.mp hz
    exact hc i
  · exact fun i => uniform_palette_bound hn hx hq hH (hc i)
  · rw [Nat.cast_mul]
    exact hf
  exact Nat.le_mul_of_pos_left _ (denom_pos V)

theorem uniform_height : ∀ J q H : ℕ, ∃ L : ℕ, ∀ r R : ℕ, ∃ n₀ : ℕ,
    ∀ n ≥ n₀, ∀ x ≤ 2^(J*n), ∀ (V : Finset Letter) (t s : ℕ),
      #V ≤ q → (∀ v ∈ V, v.1 ≤ H*n) → s ≤ r → Parses (bits x) V 0 t s →
      t ≤ R*n → T^[t] x ≤ 2^(L*n) := by
  intro J q H
  obtain ⟨q',H',hc⟩ := uniform_coding J q H
  obtain ⟨L,hL⟩ := Vocabulary.height_law q' H'
  refine ⟨L,?_⟩
  intro r R
  obtain ⟨r',hr⟩ := hc r
  obtain ⟨n₀,h₀⟩ := hL r' R
  refine ⟨max n₀ 1,?_⟩
  intro n hn x hx V t s hq hH hs hp ht
  obtain ⟨hn₀,hn₁⟩ := max_le_iff.mp hn
  obtain ⟨ι,I,a,b,c,y,hι,hab,hc',hcoeff,he,hy⟩ := hr n hn₁ x hx V t s hq hH hs hp
  exact hy.trans (h₀ n hn₀ t ht ι hι a b c hab hc' hcoeff y he)

end CollatzAlphabet
