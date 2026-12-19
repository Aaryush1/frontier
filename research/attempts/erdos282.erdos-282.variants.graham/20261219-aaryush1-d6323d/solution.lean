import FormalConjectures.ErdosProblems.«282»
/-!
# Families of counterexamples to Erdős 282, Graham's progression variant

Following the six-step phenomenon of Ilia Pauzner (as credited by Marcus
Buffett in open-math-agents, proofs/Erdos282.erdos_282.variants.graham.lean),
use a finite certificate of admissible residues at every individual step.
We allow any positive common scale D in the denominators and the progression.
-/

open Filter Erdos282
namespace OpenProblemsAttempt

private def poly (m q : ℕ) := 3 * m * q * q + (m-1) * q + if m = 6 then 2 else 0

private lemma reduce (m q b : ℕ) : poly m q % b = poly m (q % b) % b := by
  have h : q ≡ q % b [MOD b] := (Nat.mod_modEq _ _).symm
  exact (((h.mul_left (3*m)).mul h).add (h.mul_left (m-1))).add_right _


set_option maxHeartbeats 1200000

private def ok1 (q : ℕ) := q % 2 = 0 ∧ (q % 5 = 0 ∨ q % 25 = 11 ∨ q % 25 = 14) ∧ (q % 7 = 2 ∨ q % 7 = 5)
private def ok2 (q : ℕ) := q % 2 = 0 ∧ q % 3 = 0 ∧ (q % 25 = 0 ∨ q % 25 = 19) ∧ q % 7 = 6
private def ok3 (q : ℕ) := q % 2 = 0 ∧ (q % 25 = 0 ∨ q % 25 = 20) ∧ q % 7 = 4
private def ok4 (q : ℕ) := q % 2 = 0 ∧ (q % 25 = 0 ∨ q % 25 = 10) ∧ q % 7 = 3
private def ok5 (q : ℕ) := q % 2 = 0 ∧ q % 3 = 0 ∧ (q % 5 = 0 ∨ q % 5 = 1) ∧ q % 7 = 1
private def ok6 (q : ℕ) := q % 2 = 0 ∧ (q % 5 = 0 ∨ q % 5 = 4) ∧ q % 7 = 2

private theorem route1 (q : ℕ) (h : ok1 q) :
    ∃ t, poly 1 q = 2 * t ∧ ok2 t := by
  unfold ok1 at h
  rcases h with ⟨h2, h25, h7⟩
  have hmod4 : poly 1 q % 4 = 0 := by
    rw [reduce 1 q 4]
    have hc : ∀ i : Fin 4, i.val % 2 = 0 → poly 1 i.val % 4 = 0 := by decide
    apply hc ⟨q % 4, Nat.mod_lt _ (by decide)⟩
    change (q % 4) % 2 = 0
    clear * - h2
    omega
  have hmod3 : poly 1 q % 3 = 0 := by
    rw [reduce 1 q 3]
    have hc : ∀ i : Fin 3, poly 1 i.val % 3 = 0 := by decide
    apply hc ⟨q % 3, Nat.mod_lt _ (by decide)⟩
  have hmod25 : (poly 1 q % 25 = 0 ∨ poly 1 q % 25 = 13) := by
    rw [reduce 1 q 25]
    have hc : ∀ i : Fin 25, (i.val % 5 = 0 ∨ i.val % 25 = 11 ∨ i.val % 25 = 14) → (poly 1 i.val % 25 = 0 ∨ poly 1 i.val % 25 = 13) := by decide
    apply hc ⟨q % 25, Nat.mod_lt _ (by decide)⟩
    change ((q % 25) % 5 = 0 ∨ (q % 25) % 25 = 11 ∨ (q % 25) % 25 = 14)
    clear * - h25
    omega
  have hmod7 : poly 1 q % 7 = 5 := by
    rw [reduce 1 q 7]
    have hc : ∀ i : Fin 7, (i.val % 7 = 2 ∨ i.val % 7 = 5) → poly 1 i.val % 7 = 5 := by decide
    apply hc ⟨q % 7, Nat.mod_lt _ (by decide)⟩
    change ((q % 7) % 7 = 2 ∨ (q % 7) % 7 = 5)
    clear * - h7
    omega
  have hd : 2 ∣ poly 1 q := by
    clear * - hmod4
    omega
  obtain ⟨t, ht⟩ := hd
  refine ⟨t, ht, ?_⟩
  unfold ok2
  refine ⟨?_ , ?_ , ?_ , ?_ ⟩
  · clear * - ht hmod4
    omega
  · clear * - ht hmod3
    omega
  · clear * - ht hmod25
    omega
  · clear * - ht hmod7
    omega

private theorem route2 (q : ℕ) (h : ok2 q) :
    ∃ t, poly 2 q = 3 * t ∧ ok3 t := by
  unfold ok2 at h
  rcases h with ⟨h2, h3, h25, h7⟩
  have hmod2 : poly 2 q % 2 = 0 := by
    rw [reduce 2 q 2]
    have hc : ∀ i : Fin 2, i.val % 2 = 0 → poly 2 i.val % 2 = 0 := by decide
    apply hc ⟨q % 2, Nat.mod_lt _ (by decide)⟩
    change (q % 2) % 2 = 0
    clear * - h2
    omega
  have hmod25 : (poly 2 q % 25 = 0 ∨ poly 2 q % 25 = 10) := by
    rw [reduce 2 q 25]
    have hc : ∀ i : Fin 25, (i.val % 25 = 0 ∨ i.val % 25 = 19) → (poly 2 i.val % 25 = 0 ∨ poly 2 i.val % 25 = 10) := by decide
    apply hc ⟨q % 25, Nat.mod_lt _ (by decide)⟩
    change ((q % 25) % 25 = 0 ∨ (q % 25) % 25 = 19)
    clear * - h25
    omega
  have hmod7 : poly 2 q % 7 = 5 := by
    rw [reduce 2 q 7]
    have hc : ∀ i : Fin 7, i.val % 7 = 6 → poly 2 i.val % 7 = 5 := by decide
    apply hc ⟨q % 7, Nat.mod_lt _ (by decide)⟩
    change (q % 7) % 7 = 6
    clear * - h7
    omega
  have hmod3 : poly 2 q % 3 = 0 := by
    rw [reduce 2 q 3]
    have hc : ∀ i : Fin 3, i.val % 3 = 0 → poly 2 i.val % 3 = 0 := by decide
    apply hc ⟨q % 3, Nat.mod_lt _ (by decide)⟩
    change (q % 3) % 3 = 0
    clear * - h3
    omega
  have hd : 3 ∣ poly 2 q := by
    clear * - hmod3
    omega
  obtain ⟨t, ht⟩ := hd
  refine ⟨t, ht, ?_⟩
  unfold ok3
  refine ⟨?_ , ?_ , ?_ ⟩
  · clear * - ht hmod2
    omega
  · clear * - ht hmod25
    omega
  · clear * - ht hmod7
    omega

private theorem route3 (q : ℕ) (h : ok3 q) :
    ∃ t, poly 3 q = 4 * t ∧ ok4 t := by
  unfold ok3 at h
  rcases h with ⟨h2, h25, h7⟩
  have hmod8 : poly 3 q % 8 = 0 := by
    rw [reduce 3 q 8]
    have hc : ∀ i : Fin 8, i.val % 2 = 0 → poly 3 i.val % 8 = 0 := by decide
    apply hc ⟨q % 8, Nat.mod_lt _ (by decide)⟩
    change (q % 8) % 2 = 0
    clear * - h2
    omega
  have hmod25 : (poly 3 q % 25 = 0 ∨ poly 3 q % 25 = 15) := by
    rw [reduce 3 q 25]
    have hc : ∀ i : Fin 25, (i.val % 25 = 0 ∨ i.val % 25 = 20) → (poly 3 i.val % 25 = 0 ∨ poly 3 i.val % 25 = 15) := by decide
    apply hc ⟨q % 25, Nat.mod_lt _ (by decide)⟩
    change ((q % 25) % 25 = 0 ∨ (q % 25) % 25 = 20)
    clear * - h25
    omega
  have hmod7 : poly 3 q % 7 = 5 := by
    rw [reduce 3 q 7]
    have hc : ∀ i : Fin 7, i.val % 7 = 4 → poly 3 i.val % 7 = 5 := by decide
    apply hc ⟨q % 7, Nat.mod_lt _ (by decide)⟩
    change (q % 7) % 7 = 4
    clear * - h7
    omega
  have hd : 4 ∣ poly 3 q := by
    clear * - hmod8
    omega
  obtain ⟨t, ht⟩ := hd
  refine ⟨t, ht, ?_⟩
  unfold ok4
  refine ⟨?_ , ?_ , ?_ ⟩
  · clear * - ht hmod8
    omega
  · clear * - ht hmod25
    omega
  · clear * - ht hmod7
    omega

private theorem route4 (q : ℕ) (h : ok4 q) :
    ∃ t, poly 4 q = 5 * t ∧ ok5 t := by
  unfold ok4 at h
  rcases h with ⟨h2, h25, h7⟩
  have hmod2 : poly 4 q % 2 = 0 := by
    rw [reduce 4 q 2]
    have hc : ∀ i : Fin 2, i.val % 2 = 0 → poly 4 i.val % 2 = 0 := by decide
    apply hc ⟨q % 2, Nat.mod_lt _ (by decide)⟩
    change (q % 2) % 2 = 0
    clear * - h2
    omega
  have hmod3 : poly 4 q % 3 = 0 := by
    rw [reduce 4 q 3]
    have hc : ∀ i : Fin 3, poly 4 i.val % 3 = 0 := by decide
    apply hc ⟨q % 3, Nat.mod_lt _ (by decide)⟩
  have hmod25 : (poly 4 q % 25 = 0 ∨ poly 4 q % 25 = 5) := by
    rw [reduce 4 q 25]
    have hc : ∀ i : Fin 25, (i.val % 25 = 0 ∨ i.val % 25 = 10) → (poly 4 i.val % 25 = 0 ∨ poly 4 i.val % 25 = 5) := by decide
    apply hc ⟨q % 25, Nat.mod_lt _ (by decide)⟩
    change ((q % 25) % 25 = 0 ∨ (q % 25) % 25 = 10)
    clear * - h25
    omega
  have hmod7 : poly 4 q % 7 = 5 := by
    rw [reduce 4 q 7]
    have hc : ∀ i : Fin 7, i.val % 7 = 3 → poly 4 i.val % 7 = 5 := by decide
    apply hc ⟨q % 7, Nat.mod_lt _ (by decide)⟩
    change (q % 7) % 7 = 3
    clear * - h7
    omega
  have hd : 5 ∣ poly 4 q := by
    clear * - hmod25
    omega
  obtain ⟨t, ht⟩ := hd
  refine ⟨t, ht, ?_⟩
  unfold ok5
  refine ⟨?_ , ?_ , ?_ , ?_ ⟩
  · clear * - ht hmod2
    omega
  · clear * - ht hmod3
    omega
  · clear * - ht hmod25
    omega
  · clear * - ht hmod7
    omega

private theorem route5 (q : ℕ) (h : ok5 q) :
    ∃ t, poly 5 q = 6 * t ∧ ok6 t := by
  unfold ok5 at h
  rcases h with ⟨h2, h3, h5, h7⟩
  have hmod4 : poly 5 q % 4 = 0 := by
    rw [reduce 5 q 4]
    have hc : ∀ i : Fin 4, i.val % 2 = 0 → poly 5 i.val % 4 = 0 := by decide
    apply hc ⟨q % 4, Nat.mod_lt _ (by decide)⟩
    change (q % 4) % 2 = 0
    clear * - h2
    omega
  have hmod5 : (poly 5 q % 5 = 0 ∨ poly 5 q % 5 = 4) := by
    rw [reduce 5 q 5]
    have hc : ∀ i : Fin 5, (i.val % 5 = 0 ∨ i.val % 5 = 1) → (poly 5 i.val % 5 = 0 ∨ poly 5 i.val % 5 = 4) := by decide
    apply hc ⟨q % 5, Nat.mod_lt _ (by decide)⟩
    change ((q % 5) % 5 = 0 ∨ (q % 5) % 5 = 1)
    clear * - h5
    omega
  have hmod7 : poly 5 q % 7 = 5 := by
    rw [reduce 5 q 7]
    have hc : ∀ i : Fin 7, i.val % 7 = 1 → poly 5 i.val % 7 = 5 := by decide
    apply hc ⟨q % 7, Nat.mod_lt _ (by decide)⟩
    change (q % 7) % 7 = 1
    clear * - h7
    omega
  have hmod3 : poly 5 q % 3 = 0 := by
    rw [reduce 5 q 3]
    have hc : ∀ i : Fin 3, i.val % 3 = 0 → poly 5 i.val % 3 = 0 := by decide
    apply hc ⟨q % 3, Nat.mod_lt _ (by decide)⟩
    change (q % 3) % 3 = 0
    clear * - h3
    omega
  have hd : 6 ∣ poly 5 q := by
    clear * - hmod4 hmod3
    omega
  obtain ⟨t, ht⟩ := hd
  refine ⟨t, ht, ?_⟩
  unfold ok6
  refine ⟨?_ , ?_ , ?_ ⟩
  · clear * - ht hmod4
    omega
  · clear * - ht hmod5
    omega
  · clear * - ht hmod7
    omega

private theorem route6 (q : ℕ) (h : ok6 q) :
    ∃ t, poly 6 q = 7 * t ∧ ok1 t := by
  unfold ok6 at h
  rcases h with ⟨h2, h5, h7⟩
  have hmod2 : poly 6 q % 2 = 0 := by
    rw [reduce 6 q 2]
    have hc : ∀ i : Fin 2, i.val % 2 = 0 → poly 6 i.val % 2 = 0 := by decide
    apply hc ⟨q % 2, Nat.mod_lt _ (by decide)⟩
    change (q % 2) % 2 = 0
    clear * - h2
    omega
  have hmod25 : (poly 6 q % 25 = 0 ∨ poly 6 q % 25 = 2 ∨ poly 6 q % 25 = 5 ∨ poly 6 q % 25 = 10 ∨ poly 6 q % 25 = 15 ∨ poly 6 q % 25 = 20) := by
    rw [reduce 6 q 25]
    have hc : ∀ i : Fin 25, (i.val % 5 = 0 ∨ i.val % 5 = 4) → (poly 6 i.val % 25 = 0 ∨ poly 6 i.val % 25 = 2 ∨ poly 6 i.val % 25 = 5 ∨ poly 6 i.val % 25 = 10 ∨ poly 6 i.val % 25 = 15 ∨ poly 6 i.val % 25 = 20) := by decide
    apply hc ⟨q % 25, Nat.mod_lt _ (by decide)⟩
    change ((q % 25) % 5 = 0 ∨ (q % 25) % 5 = 4)
    clear * - h5
    omega
  have hmod49 : poly 6 q % 49 = 35 := by
    rw [reduce 6 q 49]
    have hc : ∀ i : Fin 49, i.val % 7 = 2 → poly 6 i.val % 49 = 35 := by decide
    apply hc ⟨q % 49, Nat.mod_lt _ (by decide)⟩
    change (q % 49) % 7 = 2
    clear * - h7
    omega
  have hd : 7 ∣ poly 6 q := by
    clear * - hmod49
    omega
  obtain ⟨t, ht⟩ := hd
  refine ⟨t, ht, ?_⟩
  unfold ok1
  refine ⟨?_ , ?_ , ?_ ⟩
  · clear * - ht hmod2
    omega
  · clear * - ht hmod25
    omega
  · clear * - ht hmod49
    omega

private def value (D m q : ℕ) : ℚ := m / ((D : ℚ) * (3 * m * q - 1))

private lemma inc {m q t : ℕ} (hm : 1 ≤ m) (hq : 1 ≤ q)
    (ht : poly m q = (m+1)*t) : q < t := by
  have hu : (m+1)*q < (3*m*q)*q := by
    apply Nat.mul_lt_mul_of_pos_right _ hq
    nlinarith
  have hh : (m+1)*q < (m+1)*t := by
    rw [← ht]
    unfold poly
    omega
  exact lt_of_mul_lt_mul_left' hh

private lemma denom {m q : ℕ} (hm : 1 ≤ m) (hq : 1 ≤ q) :
    (0 : ℚ) < 3 * m * q - 1 := by
  have a : (1 : ℚ) ≤ m := by exact_mod_cast hm
  have b : (1 : ℚ) ≤ q := by exact_mod_cast hq
  nlinarith

private lemma next_value {D m q u t : ℕ} (hD : 0 < D) (hm : 1 ≤ m) (hq : 1 ≤ q)
    (hu : 1 ≤ u) (he : u * ((3*m*q-1)*(3*q+1)) + (m+1) = (m+1)*(3*u*t))
    (hlt : q < t) :
    value D m q - 1 / (↑(D * (3*q+1) : ℕ) : ℚ) = value D u t := by
  have hd : (0 : ℚ) < D := by exact_mod_cast hD
  have h1 := denom hm hq
  have h2 := denom hu (hq.trans hlt.le)
  have hdq : (0 : ℚ) < 3 * q + 1 := by positivity
  have ha : 1 ≤ 3*m*q := by nlinarith
  have h : (u : ℚ) * ((3*m*q-1)*(3*q+1)) + (m+1) = (m+1)*(3*u*t) := by
    have hh := congrArg (Nat.cast : ℕ → ℚ) he
    push_cast [Nat.cast_sub ha] at hh
    exact hh
  unfold value
  push_cast
  generalize hα : ((3:ℚ) * m * q - 1) = a at h1 ⊢
  generalize hβ : ((3:ℚ) * u * t - 1) = b at h2 ⊢
  field_simp
  rw [← hα, ← hβ]
  linear_combination -h

private def available (A : Set ℕ) (D q : ℕ) : Prop :=
  (∀ n ∈ A, n ≡ D [MOD 3*D]) ∧ ∀ n, n ≡ D [MOD 3*D] → D*(3*q+1) ≤ n → n ∈ A

private theorem pick {D m q : ℕ} {A : Set ℕ} (hD : 0 < D) (hm : 1 ≤ m) (hq : 1 ≤ q)
    (hA : available A D q) :
    sInf {n : ℕ | n ∈ A ∧ 1 / value D m q ≤ n} = D*(3*q+1) := by
  have hd : (0 : ℚ) < D := by exact_mod_cast hD
  have hp : (0 : ℚ) < m := by exact_mod_cast hm
  have h1 := denom hm hq
  have hv : 0 < value D m q := div_pos hp (mul_pos hd h1)
  have hc : D * (3*q+1) ≡ D [MOD 3*D] := by
    rw [show D * (3*q+1) = D + (3*D)*q by ring]
    simp [Nat.ModEq]
  apply IsLeast.csInf_eq
  constructor
  · refine ⟨hA.2 _ hc le_rfl, ?_⟩
    rw [div_le_iff₀ hv]
    unfold value
    push_cast
    rw [← mul_div_assoc, le_div_iff₀ (mul_pos hd h1)]
    nlinarith
  · intro n hn
    by_contra! hf
    have hh := ((hA.1 n hn.1).trans hc.symm).add_le_of_lt hf
    have : (n : ℚ) + 3*D ≤ D * (3*q+1) := by exact_mod_cast hh
    have hv' := (div_le_iff₀ hv).mp hn.2
    unfold value at hv'
    rw [← mul_div_assoc, le_div_iff₀ (mul_pos hd h1)] at hv'
    have h' : (1 : ℚ) ≤ m := by exact_mod_cast hm
    nlinarith [mul_le_mul_of_nonneg_right this hp.le]

private def admitted (m q : ℕ) :=
  (m = 1 ∧ ok1 q) ∨
  (m = 2 ∧ ok2 q) ∨
  (m = 3 ∧ ok3 q) ∨
  (m = 4 ∧ ok4 q) ∨
  (m = 5 ∧ ok5 q) ∨
  (m = 6 ∧ ok6 q)

private lemma advance {m q : ℕ} (hq : 1 ≤ q) (h : admitted m q) :
    ∃ u t, 1 ≤ u ∧ q < t ∧ admitted u t ∧
      u * ((3*m*q-1)*(3*q+1)) + (m+1) = (m+1)*(3*u*t) := by
  rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩
  · obtain ⟨t, ht, h'⟩ := route1 q h
    refine ⟨2, t, by decide, inc (m := 1) (by decide) hq ht, ?_, ?_⟩
    · unfold admitted
      exact .inr (.inl ⟨rfl, h'⟩)
    · have ha : 1 ≤ 3 * 1 * q := by omega
      norm_num [poly] at ht
      zify [ha] at ht ⊢
      linear_combination 6 * ht
  · obtain ⟨t, ht, h'⟩ := route2 q h
    refine ⟨3, t, by decide, inc (m := 2) (by decide) hq ht, ?_, ?_⟩
    · unfold admitted
      exact .inr (.inr (.inl ⟨rfl, h'⟩))
    · have ha : 1 ≤ 3 * 2 * q := by omega
      norm_num [poly] at ht
      zify [ha] at ht ⊢
      linear_combination 9 * ht
  · obtain ⟨t, ht, h'⟩ := route3 q h
    refine ⟨4, t, by decide, inc (m := 3) (by decide) hq ht, ?_, ?_⟩
    · unfold admitted
      exact .inr (.inr (.inr (.inl ⟨rfl, h'⟩)))
    · have ha : 1 ≤ 3 * 3 * q := by omega
      norm_num [poly] at ht
      zify [ha] at ht ⊢
      linear_combination 12 * ht
  · obtain ⟨t, ht, h'⟩ := route4 q h
    refine ⟨5, t, by decide, inc (m := 4) (by decide) hq ht, ?_, ?_⟩
    · unfold admitted
      exact .inr (.inr (.inr (.inr (.inl ⟨rfl, h'⟩))))
    · have ha : 1 ≤ 3 * 4 * q := by omega
      norm_num [poly] at ht
      zify [ha] at ht ⊢
      linear_combination 15 * ht
  · obtain ⟨t, ht, h'⟩ := route5 q h
    refine ⟨6, t, by decide, inc (m := 5) (by decide) hq ht, ?_, ?_⟩
    · unfold admitted
      exact .inr (.inr (.inr (.inr (.inr (⟨rfl, h'⟩)))))
    · have ha : 1 ≤ 3 * 5 * q := by omega
      norm_num [poly] at ht
      zify [ha] at ht ⊢
      linear_combination 18 * ht
  · obtain ⟨t, ht, h'⟩ := route6 q h
    refine ⟨1, t, by decide, inc (m := 6) (by decide) hq ht, ?_, ?_⟩
    · unfold admitted
      exact .inl ⟨rfl, h'⟩
    · have ha : 1 ≤ 3 * 6 * q := by omega
      norm_num [poly] at ht
      zify [ha] at ht ⊢
      linear_combination 3 * ht


private theorem always_pos {D m q : ℕ} {A : Set ℕ}
    (hD : 0 < D) (hm : 1 ≤ m) (hq : 1 ≤ q) (h : admitted m q)
    (hA : available A D q) (s : ℕ) :
    0 < greedyUnitFractionRem A (value D m q) s := by
  induction s generalizing A m q with
  | zero =>
    have hv : 0 < value D m q := div_pos (by positivity) (mul_pos (by positivity) (denom hm hq))
    obtain ⟨u,t,hu,ht,_,he⟩ := advance hq h
    rw [greedyUnitFractionRem, if_neg hv.not_ge]
    simp only [pick hD hm hq hA, next_value hD hm hq hu he ht]
    exact div_pos (by positivity) (mul_pos (by positivity) (denom hu (hq.trans ht.le)))
  | succ s ih =>
    have hv : 0 < value D m q := div_pos (by positivity) (mul_pos (by positivity) (denom hm hq))
    obtain ⟨u,t,hu,ht,h',he⟩ := advance hq h
    rw [greedyUnitFractionRem, if_neg hv.not_ge]
    simp only [pick hD hm hq hA, next_value hD hm hq hu he ht]
    apply ih hu (hq.trans ht.le) h'
    have hb : D*(3*q+1) < D*(3*t+1) := Nat.mul_lt_mul_of_pos_left (by omega) hD
    exact ⟨fun n hn ↦ hA.1 n hn.1, fun n hn hx ↦
      ⟨hA.2 n hn (hb.le.trans hx), (hb.trans_le hx).ne'⟩⟩

/-- A family of counterexamples, including all scales D and all starting
parameters q = 30 + 70 j. Every finite remainder is strictly positive. -/
theorem family (D q : ℕ) (hD : 0 < D) (hq : 1 ≤ q)
    (h2 : q % 2 = 0) (h5 : q % 5 = 0 ∨ q % 25 = 11 ∨ q % 25 = 14)
    (h7 : q % 7 = 2 ∨ q % 7 = 5) :
    let x : ℚ := 1 / (↑(D * (3*q-1) : ℕ) : ℚ)
    x ∈ Set.Ioo (0:ℚ) 1 ∧
      (x.den / x.den.gcd (D.gcd (3*D))).gcd (3*D / D.gcd (3*D)) = 1 ∧
      ∀ s, 0 < greedyUnitFractionRem {n | n ≡ D [MOD 3*D]} x s := by
  dsimp only
  have hN : 1 < D * (3*q-1) := by
    have : 2 ≤ 3*q-1 := by omega
    nlinarith
  have hN' : (1:ℚ) < ↑(D * (3*q-1) : ℕ) := by exact_mod_cast hN
  refine ⟨⟨one_div_pos.mpr (by linarith), (div_lt_one (by linarith)).mpr hN'⟩, ?_, ?_⟩
  · have hd : (1 / (↑(D * (3*q-1) : ℕ) : ℚ)).den = D * (3*q-1) := by
      rw [one_div, Rat.den_inv_of_ne_zero (by linarith)]
      rw [Rat.num_natCast]
      exact Int.natAbs_natCast _
    have ht : D.gcd (3*D) = D := Nat.gcd_eq_left (by simp)
    have hu : (D*(3*q-1)).gcd D = D := Nat.gcd_eq_right (by simp)
    rw [hd, ht, hu, Nat.mul_div_cancel_left _ hD, Nat.mul_div_cancel _ hD, Nat.gcd_comm]
    exact (Nat.prime_three.coprime_iff_not_dvd.mpr (by omega)).gcd_eq_one
  · have hx : 1 / (↑(D * (3*q-1) : ℕ) : ℚ) = value D 1 q := by
      simp [value, Nat.cast_sub (show 1 ≤ 3*q by omega)]
    rw [hx]
    exact always_pos hD le_rfl hq (.inl ⟨rfl, h2, h5, h7⟩)
      ⟨fun _ hn ↦ hn, fun _ hn _ ↦ hn⟩

theorem solution : ¬ (∀ x : ℚ, x ∈ Set.Ioo 0 1 → ∀ a d : ℕ, 1 < d →
      (x.den / x.den.gcd (a.gcd d)).gcd (d / a.gcd d) = 1 →
      greedyUnitFractionRem { n | n ≡ a [MOD d] } x =ᶠ[atTop] 0) := by
  intro h
  obtain ⟨hx,hg,hp⟩ := family 1 30 (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨s,hs⟩ := (h _ hx 1 (3*1) (by decide) hg).exists
  exact (hp s).ne' hs

end OpenProblemsAttempt

