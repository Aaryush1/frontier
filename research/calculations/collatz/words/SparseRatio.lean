import UnitLocal
import DigitPair

/-!
# One sparse state makes the clock-corrected height a Laurent polynomial

The denominator is a single power of 3. Its monomial serves as a common
denominator after passing to the moving-unit coordinates. The power of 2
from the clock guarantees strict 2-adic contraction.
-/

namespace CollatzAlphabet.Digits
open CollatzVisits Vocabulary Vocabulary.DigitOverlap Filter Finset

variable {N X t : ℕ → ℕ} {R J r : ℕ}

lemma ratio_decay (hN : Tendsto N horizon atTop)
    (hn : ∀ n, N n ≤ t n) (ht : ∀ n, t n ≤ R*N n)
    (hp : ∀ n, 0 < T^[t n] (X n)) (hy : ∀ n, T^[t n] (X n) ≤ 2^(J*N n)) :
    speed N 1 (↑(corrected X t)) < 0 := by
  let g := actualScale hN
  have hs : (1:ℝ) ≤ -speed N 1 (↑(ratio t (ticks X t))) := by
    apply ge_of_tendsto (ratio_time hN ht (ticks_le X t))
    filter_upwards [hN.eventually (eventually_gt_atTop 0)] with n h
    exact (one_le_div (by positivity)).mpr (by exact_mod_cast hn n)
  have hb : speed N 1 (state X t) ≤ 0 := by
    simpa [allowance] using state_allowance hN hp hy 1
  have hz := corrected_ne hp
  rw [corrected_eq] at hz
  rw [corrected_eq]
  change g.rate 1 (↑(ratio t (ticks X t)) * state X t) < 0
  rw [g.mul _ _ (moderate_ratio ht (ticks_le X t)) _ (state_moderate hy)
    (left_ne_zero_of_mul hz) (right_ne_zero_of_mul hz)]
  exact add_neg_of_neg_of_nonpos (by change speed N 1 (↑(ratio t (ticks X t))) < 0; linarith only [hs]) hb

theorem sparse_ratio (hN : Tendsto N horizon atTop)
    (hn : ∀ n, 1 ≤ N n) (hl : ∀ n, N n ≤ t n) (ht : ∀ n, t n ≤ R*N n)
    (hp : ∀ n, 0 < T^[t n] (X n)) (hy : ∀ n, T^[t n] (X n) ≤ 2^(J*N n))
    (q : ∀ n, Expansion (T^[t n] (X n)) r)
    {P : Polynomial ℚ} (hc : P.coeff 0 ≠ 0) :
    let y := Polynomial.aeval (↑(corrected X t):BoundaryField) P
    Moderate N y ∧ y ≠ 0 ∧ 0 ≤ speed N 0 y := by
  let g := actualScale hN
  let k := ticks X t
  let A := (↑(corrected X t) : BoundaryField)
  let a := fun (j : Fin r) n => t n+(q n).a j
  let b := fun (j : Fin r) n => 0+(q n).b j
  have hab (j : Fin r) (n : ℕ) : a j n + b j n ≤ (R+J)*N n := by
    have := (q n).width j (hy n)
    have := ht n
    rw [add_mul]
    unfold a b
    omega
  have ha : ∑ j, movingPower (a j) (b j) = movingPower 0 k * A := by
    unfold a b A
    rw [expansion_sum q t (fun _ => 0),movingPower,← Germ.coe_mul]
    apply Germ.coe_eq.mpr
    filter_upwards with n
    simp only [Pi.mul_apply,Pi.zero_apply,pow_zero,mul_one,one_mul,corrected,scaled,k,ticks]
    field_simp
  let c (j : Option (Fin r)) : ℕ → ℕ := j.elim 0 a
  let d (j : Option (Fin r)) : ℕ → ℕ := j.elim k b
  have hbound (j : Option (Fin r)) (n : ℕ) : c j n + d j n ≤ (R+J)*N n := by
    cases j with
    | some i => exact hab i n
    | none =>
      change 0 + ticks X t n ≤ _
      rw [zero_add,add_mul]
      exact (ticks_le X t n).trans ((ht n).trans (Nat.le_add_right _ _))
  obtain ⟨s,φ,w,e,v,z,U,hz,he⟩ := power_unit_map c d N hn hbound g (moderate_power N)
  have hF := shifted_sum φ (a:=a) (b:=b) (e:=e) (d:=fun i => v (some i))
    (r:=fun i => z (some i)) (fun i => he (some i))
  have hZ : mv φ e * movingPower 0 k =
      algebraMap ℚ BoundaryField (z none) * mv φ (v none) := he none
  rw [ha,← mul_assoc,hZ] at hF
  have hu : Laurent φ A := by
    refine ⟨v none,algebraMap ℚ _ (z none)⁻¹ *
      (∑ i, MvPolynomial.monomial (v (some i)) (z (some i))),?_⟩
    rw [map_mul,AlgHom.commutes,hF,← mul_assoc,← mul_assoc,← map_mul,
      inv_mul_cancel₀ (hz _),map_one,one_mul]
  have hm : A ∈ g.ring := corrected_moderate ht hy
  exact ⟨poly_mem hm P,poly_nonneg U hu hm (ratio_decay hN hl ht hp hy) hc 0⟩

end CollatzAlphabet.Digits
