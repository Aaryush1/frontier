import FormalConjectures.ErdosProblems.«1066»

/-!
# A dimension-dependent counterexample for Erdős 1066

For q = 2^(2k+1) we construct 4q² points in 3q dimensions, with all
distances at least one and strictly separated sets of size at most
2 + √(2q). The construction includes both signs on each line.

Formal Conjectures now records the earlier negative answer under
PALOMAR-2026-12-08-000001. This development uses the Kerdock construction
and the extra group coordinate from the method attributed to cjchaffin
with Codex (lefttosolve2/open-math-agents PR 3754). The mathematical
descriptions of PRs 174479 by sturdy4days and 122003 by Cameron-Lyons
guided the reconstruction. The Lean code was written afresh.
-/

open Erdos1066 Finset
open scoped EuclideanGeometry
namespace OpenProblemsAttempt
noncomputable section
abbrev Z1066 := ZMod 2
def sign1066 (z : Z1066) : ℝ := if z = 0 then 1 else -1

/-- On the odd degree extension the absolute trace preserves squares and sends 1 to 1. -/
lemma trace1066 {F : Type} [Field F] [Algebra (ZMod 2) F] [FiniteDimensional (ZMod 2) F]
    (k : ℕ) (hr : Module.finrank (ZMod 2) F = 2*k+1) :
    ∃ R : F →+ Z1066, R 1 = 1 ∧ ∀ x, R (x ^ 2) = R x := by
  refine ⟨(Algebra.trace (ZMod 2) F).toAddMonoidHom, ?_, ?_⟩
  · change Algebra.trace (ZMod 2) F 1 = 1
    let _ : Module.Free (ZMod 2) F := Module.Free.of_divisionRing _ _
    have h := Algebra.trace_algebraMap (R := ZMod 2) (S := F) (1 : ZMod 2)
    rw [map_one, hr, nsmul_eq_mul] at h
    rw [h]
    push_cast
    simp [CharTwo.two_eq_zero]
  · intro x
    change Algebra.trace (ZMod 2) F (x ^ 2) = Algebra.trace (ZMod 2) F x
    simpa only [FiniteField.coe_frobeniusAlgEquivOfAlgebraic, ZMod.card] using
      Algebra.trace_eq_of_algEquiv (FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod 2) F) x

section BinaryForms
variable {F : Type} [Field F] [CharP F 2]

lemma binary1066 : ∀ u : Z1066, u = 0 ∨ u = 1 := by decide

omit [CharP F 2] in
lemma separation1066 (R : F →+ Z1066) (h1 : R 1 = 1)
    (a : F) (ha : ∀ y, R (a*y) = 0) : a = 0 := by
  by_contra ne
  have h := ha a⁻¹
  rw [mul_inv_cancel₀ ne, h1] at h
  exact one_ne_zero h

/-- Alternating forms on the additive group of the field times a two-point group. -/
def form1066 (R : F →+ Z1066) (a : F) (p q : F × Z1066) : Z1066 :=
  R (a ^ 2 * p.1 * q.1) + (R (a * p.1) + p.2) * R (a * q.1) + q.2 * R (a * p.1)

omit [CharP F 2] in
lemma form_add1066 (R : F →+ Z1066) (a : F) (p q s : F × Z1066) :
    form1066 R a (p+q) s = form1066 R a p s + form1066 R a q s := by
  simp only [form1066, Prod.fst_add, Prod.snd_add, mul_add, add_mul, map_add]
  ring

omit [CharP F 2] in
lemma form_symm1066 (R : F →+ Z1066) (a : F) (p q : F × Z1066) :
    form1066 R a p q = form1066 R a q p := by
  unfold form1066
  rw [mul_right_comm (a^2)]
  ring

omit [CharP F 2] in
lemma form_diag1066 (R : F →+ Z1066) (hsq : ∀ x, R (x ^ 2) = R x)
    (a : F) (p : F × Z1066) : form1066 R a p p = 0 := by
  unfold form1066
  rw [show a ^ 2 * p.1 * p.1 = (a * p.1)^2 by ring, hsq, add_mul,
    ← pow_two, show R (a * p.1) ^ 2 = R (a * p.1) by
      rcases binary1066 (R (a * p.1)) with h|h <;> simp [h]]
  rw [← add_assoc, CharTwo.add_self_eq_zero, zero_add, CharTwo.add_self_eq_zero]

/-- Every nonzero difference has a test vector separating the two forms. -/
lemma form_sep1066 (R : F →+ Z1066) (h1 : R 1 = 1)
    (a b : F) (hne : a ≠ b) (p : F × Z1066) (hp : p ≠ 0) :
    ∃ z, form1066 R a p z + form1066 R b p z = 1 := by
  by_contra! no
  have H (z : F × Z1066) : form1066 R a p z + form1066 R b p z = 0 :=
    (binary1066 _).resolve_right (no z)
  have hab : R (a * p.1) = R (b * p.1) := by
    have h := H (0,1)
    simpa [form1066, CharTwo.add_eq_zero] using h
  have hc : a+b ≠ 0 := mt CharTwo.add_eq_zero.mp hne
  have hh (y : F) : R ((a+b)^2 * p.1 * y) + (R (a*p.1) + p.2) * R ((a+b)*y) = 0 := by
    have h := H (y,0)
    simp only [form1066, zero_mul, add_zero, ← hab] at h
    rw [CharTwo.add_sq, add_mul, add_mul, map_add, add_mul a b, map_add, mul_add, add_add_add_comm]
    exact h
  rcases binary1066 (R (a*p.1) + p.2) with h|h
  · have hx : p.1 = 0 := by
      have e := separation1066 R h1 ((a+b)^2 * p.1) (fun y => by simpa [h] using hh y)
      exact (mul_eq_zero.mp e).resolve_left (pow_ne_zero _ hc)
    have ht : p.2 = 0 := by simpa [hx] using h
    exact hp (Prod.ext hx ht)
  · have e : (a+b)^2 * p.1 + (a+b) = 0 := by
      apply separation1066 R h1
      intro y
      rw [add_mul, map_add]
      simpa only [h, one_mul] using hh y
    have ex : (a+b)*p.1 = 1 := by
      apply mul_left_cancel₀ hc
      simpa only [pow_two, mul_assoc, mul_one] using CharTwo.add_eq_zero.mp e
    have eq : R ((a+b)*p.1) = 0 := by rw [add_mul, map_add, CharTwo.add_eq_zero, hab]
    rw [ex, h1] at eq
    exact one_ne_zero eq

def freq1066 (R : F →+ Z1066) (s p : F × Z1066) : Z1066 := R (s.1*p.1) + s.2*p.2

omit [CharP F 2] in
lemma freq_add1066 (R : F →+ Z1066) (s p q : F × Z1066) :
    freq1066 R s (p+q) = freq1066 R s p + freq1066 R s q := by
  simp only [freq1066, Prod.fst_add, Prod.snd_add, mul_add, map_add]
  ring

lemma freq_sep1066 (R : F →+ Z1066) (h1 : R 1 = 1)
    (s t : F × Z1066) (hne : s ≠ t) : ∃ z, freq1066 R s z + freq1066 R t z = 1 := by
  by_contra! no
  have H (z : F × Z1066) : freq1066 R s z + freq1066 R t z = 0 :=
    (binary1066 _).resolve_right (no z)
  apply hne
  apply Prod.ext
  · rw [← CharTwo.add_eq_zero]
    apply separation1066 R h1
    intro y
    rw [add_mul, map_add]
    simpa only [freq1066, mul_zero, add_zero] using H (y,0)
  · simpa [freq1066, CharTwo.add_eq_zero] using H (0,1)

end BinaryForms
/-- Any alternating biadditive form on a finite elementary abelian 2-group
has a quadratic refinement. Extend a partial refinement by one coset at a time. -/
theorem polar1066 {V : Type} [AddCommGroup V] [Finite V]
    (h2 : ∀ x : V, x + x = 0) (B : V → V → Z1066)
    (ha : ∀ x y z, B (x + y) z = B x z + B y z)
    (hs : ∀ x y, B x y = B y x) (hd : ∀ x, B x x = 0) :
    ∃ Q : V → Z1066, ∀ x y, Q (x + y) = Q x + Q y + B x y := by
  classical
  let _ := Fintype.ofFinite V
  have hb (x y z : V) : B x (y + z) = B x y + B x z := by
    rw [hs, ha, hs y, hs z]
  let good (S : Finset V) : Prop := 0 ∈ S ∧ ∃ Q : V → Z1066,
    ∀ x ∈ S, ∀ y ∈ S, x + y ∈ S ∧ Q (x + y) = Q x + Q y + B x y
  have h0 : good {0} := by
    refine ⟨mem_singleton_self _, fun _ => 0, ?_⟩
    simp [hd]
  obtain ⟨S, hS, hmax⟩ := (univ.filter good).exists_max_image Finset.card
    ⟨{0}, mem_filter.mpr ⟨mem_univ _, h0⟩⟩
  obtain ⟨hz, Q, hQ⟩ := (mem_filter.mp hS).2
  suffices hall : ∀ x : V, x ∈ S from ⟨Q, fun x y => (hQ x (hall x) y (hall y)).2⟩
  intro a
  by_contra haS
  let T := S ∪ S.image (· + a)
  have inc : S ⊆ T := fun _ hx => mem_union.mpr (.inl hx)
  have shift {x : V} (hx : x ∈ S) : x + a ∈ T :=
    mem_union.mpr (.inr (mem_image_of_mem _ hx))
  have alt {x : V} (hx : x ∈ T) : x ∈ S ∨ ∃ u ∈ S, u + a = x :=
    (mem_union.mp hx).imp_right mem_image.mp
  have grow : S ⊂ T :=
    ⟨inc, fun h => haS (h (by simpa using shift hz))⟩
  -- Prescribe value zero at the new generator a.
  let P (x : V) := if x ∈ S then Q x else Q (x + a) + B (x + a) a
  have base {x : V} (hx : x ∈ S) : P x = Q x := if_pos hx
  have shifted {x : V} (hx : x ∈ S) : P (x + a) = Q x + B x a := by
    have hxa : x + a ∉ S := fun h => haS (by
      simpa [← add_assoc, h2] using (hQ x hx (x + a) h).1)
    simp [P, hxa, add_assoc, h2]
  apply (not_le_of_gt (card_lt_card grow)) (hmax T _)
  refine mem_filter.mpr ⟨mem_univ _, inc hz, P, ?_⟩
  intro x hx y hy
  rcases alt hx with hu | ⟨u, hu, rfl⟩ <;> rcases alt hy with hv | ⟨v, hv, rfl⟩
  · obtain ⟨h, e⟩ := hQ x hu y hv
    exact ⟨inc h, by rw [base h, base hu, base hv, e]⟩
  · obtain ⟨h, e⟩ := hQ x hu v hv
    rw [← add_assoc]
    exact ⟨shift h, by rw [shifted h, base hu, shifted hv, e, ha, hb]; ac_rfl⟩
  · obtain ⟨h, e⟩ := hQ u hu y hv
    rw [add_right_comm u a y]
    exact ⟨shift h, by rw [shifted h, shifted hu, base hv, e, ha, ha, hs a y]; ac_rfl⟩
  · obtain ⟨h, e⟩ := hQ u hu v hv
    rw [add_add_add_comm u a v a, h2, add_zero]
    refine ⟨inc h, ?_⟩
    rw [base h, shifted hu, shifted hv, e, ha, hb, hb, hd, add_zero, hs a v]
    symm
    calc
      _ = Q u + Q v + B u v + (B u a + B u a) + (B v a + B v a) := by ac_rfl
      _ = _ := by rw [CharTwo.add_self_eq_zero, CharTwo.add_self_eq_zero, add_zero, add_zero]

theorem sign_add1066 (x y : Z1066) :
    sign1066 (x + y) = sign1066 x * sign1066 y := by
  have dich : ∀ t : Z1066, t = 0 ∨ t = 1 := by decide
  rcases dich x with rfl | rfl <;> rcases dich y with rfl | rfl <;>
    simp [sign1066, CharTwo.add_self_eq_zero]

/-- Translating by a point that reverses every sign forces cancellation. -/
theorem cancel1066 {V : Type} [AddCommGroup V] [Fintype V] (f : V → Z1066)
    (z : V) (h : ∀ x, f (x + z) = f x + 1) :
    (∑ x, sign1066 (f x)) = 0 := by
  have flip : (∑ x, -sign1066 (f x)) = ∑ x, sign1066 (f x) := by
    refine Fintype.sum_equiv (Equiv.addRight z) _ _ ?_
    intro x
    change -sign1066 (f x) = sign1066 (f (x + z))
    rw [h, sign_add1066]
    simp [sign1066]
  rw [Finset.sum_neg_distrib] at flip
  linarith

/-- Grouping a square by difference leaves only its diagonal when all
nonzero differences admit a sign-reversing translation. -/
theorem walsh1066 {V : Type} [AddCommGroup V] [Fintype V] (f : V → Z1066)
    (h : ∀ d : V, d ≠ 0 → ∃ z : V, ∀ x,
      f (x + z + d) + f (x + z) = f (x + d) + f x + 1) :
    (∑ x, sign1066 (f x)) ^ 2 = (Fintype.card V : ℝ) := by
  calc
    (∑ x, sign1066 (f x)) ^ 2 =
        ∑ x, ∑ d, sign1066 (f (x + d) + f x) := by
      rw [sq, Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro x _
      rw [Finset.sum_mul]
      symm
      refine Fintype.sum_equiv (Equiv.addLeft x) _ _ ?_
      intro d
      exact sign_add1066 _ _
    _ = ∑ d, ∑ x, sign1066 (f (x + d) + f x) := Finset.sum_comm
    _ = ∑ x, sign1066 (f (x + 0) + f x) := by
      refine Fintype.sum_eq_single 0 ?_
      intro d hd
      obtain ⟨z, hz⟩ := h d hd
      exact cancel1066 (fun x ↦ f (x + d) + f x) z hz
    _ = (Fintype.card V : ℝ) := by
      simp [CharTwo.add_self_eq_zero, sign1066]

section Phases
variable {F : Type} [Field F] [CharP F 2] [Fintype F]

abbrev Sites1066 (F : Type) := F × Z1066
abbrev Labels1066 (F : Type) := F × Sites1066 F

omit [Field F] [CharP F 2] in
lemma coords1066 : (Fintype.card (Sites1066 F) : ℝ) = 2 * (Fintype.card F : ℝ) := by
  rw [Fintype.card_prod, ZMod.card, mul_comm]
  norm_cast

lemma refinement1066 (R : F →+ Z1066) (hsq : ∀ x, R (x^2) = R x) :
    ∃ Q : F → Sites1066 F → Z1066, ∀ a x y,
      Q a (x+y) = Q a x + Q a y + form1066 R a x y := by
  have h2 (x : Sites1066 F) : x + x = 0 :=
    Prod.ext (CharTwo.add_self_eq_zero _) (CharTwo.add_self_eq_zero _)
  exact Classical.axiomOfChoice fun a =>
    polar1066 h2 (form1066 R a) (form_add1066 R a)
      (form_symm1066 R a) (form_diag1066 R hsq a)

variable (R : F →+ Z1066) (Q : F → Sites1066 F → Z1066)
    (h1 : R 1 = 1)
    (hQ : ∀ a x y, Q a (x+y) = Q a x + Q a y + form1066 R a x y)

def phase1066 (i : Labels1066 F) (x : Sites1066 F) : Z1066 :=
  Q i.1 x + freq1066 R i.2 x

include h1 in
lemma same_group1066 (a : F) (s t : Sites1066 F) (hst : s ≠ t) :
    (∑ x, sign1066 (phase1066 R Q (a,s) x) * sign1066 (phase1066 R Q (a,t) x)) = 0 := by
  have same (x : Sites1066 F) : phase1066 R Q (a,s) x + phase1066 R Q (a,t) x =
      freq1066 R s x + freq1066 R t x := by
    simp only [phase1066, add_add_add_comm (Q a x) _ (Q a x), CharTwo.add_self_eq_zero, zero_add]
  simp_rw [← sign_add1066, same]
  obtain ⟨z, hz⟩ := freq_sep1066 R h1 s t hst
  refine cancel1066 (fun x => freq1066 R s x + freq1066 R t x) z ?_
  intro x
  rw [freq_add1066, freq_add1066, add_add_add_comm, hz]

omit [CharP F 2] [Fintype F] in
include hQ in
lemma shift_phase1066 (i : Labels1066 F) (d x : Sites1066 F) :
    phase1066 R Q i (x+d) + phase1066 R Q i x =
      phase1066 R Q i d + form1066 R i.1 x d := by
  unfold phase1066
  rw [hQ, freq_add1066]
  calc
    _ = (Q i.1 x + Q i.1 x) + (freq1066 R i.2 x + freq1066 R i.2 x) +
        (Q i.1 d + freq1066 R i.2 d + form1066 R i.1 x d) := by ring
    _ = _ := by rw [CharTwo.add_self_eq_zero, CharTwo.add_self_eq_zero, add_zero, zero_add]

include h1 hQ in
lemma cross_group1066 (i k : Labels1066 F) (hik : i.1 ≠ k.1) :
    (∑ x, sign1066 (phase1066 R Q i x) * sign1066 (phase1066 R Q k x)) ^ 2 =
      2 * (Fintype.card F : ℝ) := by
  simp_rw [← sign_add1066]
  rw [← coords1066]
  apply walsh1066 (fun x => phase1066 R Q i x + phase1066 R Q k x)
  intro d hd
  obtain ⟨z, hz⟩ := form_sep1066 R h1 _ _ hik d hd
  refine ⟨z, fun x => ?_⟩
  rw [form_symm1066 R _ d z, form_symm1066 R _ d z] at hz
  rw [add_add_add_comm, shift_phase1066 R Q hQ, shift_phase1066 R Q hQ,
    add_add_add_comm (phase1066 R Q i (x + d)), shift_phase1066 R Q hQ,
    shift_phase1066 R Q hQ, form_add1066, form_add1066, ← hz]
  ring

end Phases
/-- The sum of all entries of the Gram matrix is nonnegative. For a set of
strictly separated points its off-diagonal entries are at most `-√(2*q)`. -/
private theorem gramBound1066 {I J : Type} [Fintype J]
    (v : I → J → ℝ) (q : ℝ) (hq : 0 < q)
    (hn : ∀ i, (∑ j, v i j * v i j) = 2*q + √(2*q))
    (s : Finset I)
    (h : ∀ i ∈ s, ∀ k ∈ s, i ≠ k → (∑ j, v i j * v k j) ≤ -√(2*q)) :
    (s.card : ℝ) ≤ 2 + √(2*q) := by
  classical
  have hsum : (0 : ℝ) ≤ ∑ i ∈ s, ∑ k ∈ s, ∑ j, v i j * v k j := by
    have he : (∑ j, (∑ i ∈ s, v i j)^2) = ∑ i ∈ s, ∑ k ∈ s, ∑ j, v i j * v k j := by
      simp_rw [sq, sum_mul, mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro i _
      rw [sum_comm]
    rw [← he]
    exact sum_nonneg fun _ _ ↦ sq_nonneg _
  have hbound : 0 ≤ (s.card : ℝ) * (2*q + 2*√(2*q) - s.card*√(2*q)) := by
    refine hsum.trans ?_
    rw [← nsmul_eq_mul, ← sum_const]
    apply sum_le_sum
    intro i hi
    calc
      _ ≤ ∑ k ∈ s, ((if k = i then 2*q + 2*√(2*q) else 0) - √(2*q)) := by
        apply sum_le_sum
        intro k hk
        by_cases hik : k = i
        · subst k
          rw [if_pos rfl, hn]
          linarith
        · rw [if_neg hik, zero_sub]
          exact h i hi k hk (Ne.symm hik)
      _ = _ := by simp [sum_sub_distrib, hi]
  have ht : 0 < √(2*q) := by positivity
  by_cases hs : 0 < (s.card : ℝ)
  · have hr := nonneg_of_mul_nonneg_right hbound hs
    apply le_of_mul_le_mul_right _ ht
    nlinarith [Real.sq_sqrt (show 0 ≤ 2*q by positivity)]
  · linarith

/-- Reindex the coordinates and divide each by the distance between points
whose inner product is `√(2*q)`. -/
private def point1066 {I J : Type} [Fintype J]
    (v : I → J → ℝ) (q : ℝ) (i : I) : EuclideanSpace ℝ (Fin (Fintype.card J)) :=
  WithLp.toLp 2 fun j ↦ v i ((Fintype.equivFin J).symm j) / √(4*q)

private theorem dist1066 {I J : Type} [Fintype J]
    (v : I → J → ℝ) (q : ℝ) (hq : 0 < q)
    (hn : ∀ i, (∑ j, v i j * v i j) = 2*q + √(2*q)) (i k : I) :
    dist (point1066 v q i) (point1066 v q k) ^ 2 * (4*q) =
      4*q + 2*√(2*q) - 2*(∑ j, v i j * v k j) := by
  let e := (Fintype.equivFin J).symm
  rw [EuclideanSpace.dist_sq_eq, sum_mul]
  calc
    _ = ∑ j, (v i j - v k j) ^ 2 := by
      refine Eq.trans ?_ (Equiv.sum_comp e (fun j ↦ (v i j - v k j) ^ 2))
      apply sum_congr rfl
      intro j _
      rw [Real.dist_eq, sq_abs]
      change (v i (e j) / √(4*q) - v k (e j) / √(4*q)) ^ 2 * (4*q) = _
      rw [← sub_div, div_pow, Real.sq_sqrt (by positivity), div_mul_cancel₀ _ (by positivity)]
    _ = ∑ j, (v i j * v i j + v k j * v k j - 2 * (v i j * v k j)) := by
      apply sum_congr rfl
      intro j _
      ring
    _ = _ := by rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, hn, hn]; ring

/-- A two-sided gap in the inner products bounds the size of every subset
with distances strictly above the minimum. -/
theorem packing1066 {I J : Type} [Fintype I] [Fintype J]
    (v : I → J → ℝ) (q : ℝ) (hq : 0 < q)
    (hn : ∀ i, (∑ j, v i j * v i j) = 2*q + √(2*q))
    (hp : ∀ i k, i ≠ k → (∑ j, v i j * v k j) = √(2*q) ∨
      (∑ j, v i j * v k j) ≤ -√(2*q)) :
    (gDim (Fintype.card J) (Fintype.card I) : ℝ) ≤ 2 + √(2*q) := by
  classical
  let p := point1066 v q
  have hd (i k : I) : dist (p i) (p k) ^ 2 * (4*q) =
      4*q + 2*√(2*q) - 2*(∑ j, v i j * v k j) := dist1066 v q hq hn i k
  have h4 : 0 < 4*q := by positivity
  have hsep (i k : I) (hik : i ≠ k) : 1 ≤ dist (p i) (p k) := by
    apply le_of_sq_le_sq _ dist_nonneg
    apply le_of_mul_le_mul_right _ h4
    rw [hd]
    rcases hp i k hik with h | h <;> linarith [Real.sqrt_nonneg (2*q)]
  have hinj : Function.Injective p := by
    intro i k e
    by_contra h
    have hs := hsep i k h
    rw [e, dist_self] at hs
    exact one_pos.not_ge hs
  have hcard : (univ.image p).card = Fintype.card I := by
    rw [card_image_of_injective _ hinj, card_univ]
  have hpair : (univ.image p : Set (EuclideanSpace ℝ (Fin (Fintype.card J)))).Pairwise (fun x y ↦ 1 ≤ dist x y) := by
    rw [coe_image]
    rintro _ ⟨i, _, rfl⟩ _ ⟨k, _, rfl⟩ h
    exact hsep i k (fun e ↦ h (congrArg p e))
  refine le_trans ?_ (Nat.floor_le (by positivity))
  apply Nat.cast_le.mpr
  unfold gDim
  refine csSup_le ⟨0, ?_⟩ ?_
  · intro X _ _
    exact ⟨∅, empty_subset _, Nat.zero_le _, by simp⟩
  intro m hm
  obtain ⟨Y, hY, hmY, hstrict⟩ := hm (univ.image p) hcard hpair
  obtain ⟨s, rfl⟩ := subset_univ_image_iff.mp hY
  rw [card_image_of_injective _ hinj] at hmY
  refine hmY.trans (Nat.le_floor (gramBound1066 v q hq hn s ?_))
  intro i hi k hk hik
  have hgt : 1 < dist (p i) (p k) :=
    hstrict (mem_image_of_mem p hi) (mem_image_of_mem p hk) (hinj.ne hik)
  rcases hp i k hik with h | h
  · have hsq : (1 : ℝ)^2 < dist (p i) (p k)^2 := by nlinarith
    have hlt := mul_lt_mul_of_pos_right hsq h4
    rw [hd] at hlt
    linarith
  · exact h

/-- Augment a family of equiangular lines by including the other point on
each line. Opposite points on one line have inner product even smaller
than the negative off-diagonal value. -/
lemma antipodal1066 {I J : Type} [Fintype I] [Fintype J]
    (v : I → J → ℝ) (q : ℝ) (hq : 0 < q)
    (hn : ∀ i, (∑ j, v i j * v i j) = 2*q + √(2*q))
    (hp : ∀ i k, i ≠ k → (∑ j, v i j * v k j)^2 = 2*q) :
    (gDim (Fintype.card J) (Fintype.card (Bool × I)) : ℝ) ≤ 2 + √(2*q) := by
  let w : Bool × I → J → ℝ := fun i j => if i.1 then -v i.2 j else v i.2 j
  have hn' (i : Bool × I) : (∑ j, w i j * w i j) = 2*q + √(2*q) := by
    rcases i with ⟨b,i⟩
    cases b <;> simpa [w] using hn i
  apply packing1066 w q hq hn'
  rintro ⟨b,i⟩ ⟨c,k⟩ hne
  by_cases h : i = k
  · subst k
    right
    have hlt : -(2*q + √(2*q)) ≤ -√(2*q) := by linarith
    cases b <;> cases c <;> simp_all only [ne_eq, Prod.mk.injEq, and_true, not_true_eq_false]
    all_goals simpa [w, sum_neg_distrib, hn] using hlt
  · have esq : (∑ j, w (b,i) j * w (c,k) j)^2 = (√(2*q))^2 := by
      rw [Real.sq_sqrt (by positivity)]
      cases b <;> cases c <;> simp [w, neg_mul, mul_neg, sum_neg_distrib, hp i k h]
    exact (sq_eq_sq_iff_eq_or_eq_neg.mp esq).imp_right Eq.le

/-- The field gives q groups of 2q signs. The added group coordinates
make the within-group inner product equal the positive cross-group one. -/
lemma family1066 {F : Type} [Field F] [CharP F 2] [Fintype F]
    (R : F →+ Z1066) (h1 : R 1 = 1) (hsq : ∀ x, R (x^2) = R x) :
    (gDim (3*Fintype.card F) (4*(Fintype.card F)^2) : ℝ) ≤
      2 + √(2*(Fintype.card F : ℝ)) := by
  classical
  obtain ⟨Q, hQ⟩ := refinement1066 R hsq
  let q : ℝ := Fintype.card F
  have hq : 0 < q := Nat.cast_pos.mpr (Fintype.card_pos (α := F))
  let v : Labels1066 F → (Sites1066 F ⊕ F) → ℝ :=
    fun i => Sum.elim (fun x => sign1066 (phase1066 R Q i x))
      (fun a => if a = i.1 then √(√(2*q)) else 0)
  have dot (i k : Labels1066 F) : (∑ j, v i j * v k j) =
      (∑ x, sign1066 (phase1066 R Q i x) * sign1066 (phase1066 R Q k x)) +
        (if i.1 = k.1 then √(2*q) else 0) := by
    rw [Fintype.sum_sum_type]
    congr 1
    rw [Fintype.sum_eq_single i.1]
    · by_cases e : i.1 = k.1
      · simp only [v, Sum.elim_inr, e, ite_true, ← sq, Real.sq_sqrt (Real.sqrt_nonneg _)]
      · simp [v, e]
    · intro a ha
      simp [v, ha]
  have hn (i : Labels1066 F) : (∑ j, v i j * v i j) = 2*q + √(2*q) := by
    have hs (x : Z1066) : sign1066 x * sign1066 x = 1 := by
      rw [← sign_add1066, CharTwo.add_self_eq_zero]
      simp [sign1066]
    rw [dot]
    simp only [hs, ite_true, sum_const, card_univ, nsmul_eq_mul, mul_one, coords1066]
    <;> rfl
  have hp (i k : Labels1066 F) (hne : i ≠ k) : (∑ j, v i j * v k j)^2 = 2*q := by
    rw [dot]
    by_cases e : i.1 = k.1
    · rw [if_pos e]
      rcases i with ⟨a,s⟩
      rcases k with ⟨b,t⟩
      change a = b at e
      subst b
      have hst : s ≠ t := by intro h; subst t; exact hne rfl
      rw [same_group1066 R Q h1 a s t hst, zero_add, Real.sq_sqrt (by positivity)]
    · rw [if_neg e, add_zero]
      exact cross_group1066 R Q h1 hQ i k e
  have h := antipodal1066 v q hq hn hp
  have dj : Fintype.card (Sites1066 F ⊕ F) = 3*Fintype.card F := by
    simp only [Fintype.card_sum, Sites1066, Fintype.card_prod, Z1066, ZMod.card]
    ring
  have ni : Fintype.card (Bool × Labels1066 F) = 4*(Fintype.card F)^2 := by
    simp only [Fintype.card_prod, Fintype.card_bool, Labels1066, Sites1066, Z1066, ZMod.card]
    ring
  rw [dj, ni] at h
  exact h

/-- Quantitative family of contact graphs with both signs of every vector. -/
theorem bound1066 (k : ℕ) :
    (gDim (3*2^(2*k+1)) (4*(2^(2*k+1))^2) : ℝ) ≤ 2 + 2*(2:ℝ)^k := by
  let _ : Fintype (GaloisField 2 (2*k+1)) := Fintype.ofFinite _
  have hn : 2*k+1 ≠ 0 := by omega
  obtain ⟨R, h1, hsq⟩ := trace1066 k (GaloisField.finrank 2 hn)
  have h := family1066 R h1 hsq
  have hc : Fintype.card (GaloisField 2 (2*k+1)) = 2^(2*k+1) :=
    (Nat.card_eq_fintype_card.symm).trans (GaloisField.card 2 _ hn)
  rw [hc] at h
  refine h.trans ?_
  push_cast
  rw [show (2:ℝ)*2^(2*k+1) = (2*2^k)^2 by
    rw [pow_succ, Nat.mul_comm 2, pow_mul]; ring, Real.sqrt_sq (by positivity)]

theorem solution : ¬ (∃ c > (0 : ℝ), ∀ d n : ℕ, 1 ≤ d → c * n / d ≤ (gDim d n : ℝ)) := by
  rintro ⟨c, hc, h⟩
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (3/c) (show (1:ℝ) < 2 by norm_num)
  have hpos : 1 ≤ 3*2^(2*k+1) := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hbound := (h _ _ hpos).trans (bound1066 k)
  push_cast at hbound
  have hq : 0 < (2:ℝ)^(2*k+1) := by positivity
  have hh : 4*c*2^(2*k+1) ≤ (2 + 2*(2:ℝ)^k)*3 := by
    apply le_of_mul_le_mul_right _ hq
    linarith only [(div_le_iff₀ (by positivity : 0 < (3:ℝ)*2^(2*k+1))).mp hbound]
  rw [show (2:ℝ)^(2*k+1) = 2*(2^k)^2 by
    rw [pow_succ, Nat.mul_comm 2, pow_mul]; ring] at hh
  have h1 : (1:ℝ) ≤ 2^k := one_le_pow₀ (by norm_num)
  nlinarith only [hh, h1,
    mul_lt_mul_of_pos_right ((div_lt_iff₀ hc).mp hk) (by positivity : (0 : ℝ) < 2^k)]

end
end OpenProblemsAttempt
