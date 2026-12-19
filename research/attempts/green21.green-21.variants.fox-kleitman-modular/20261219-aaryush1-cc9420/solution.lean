import FormalConjectures.GreensOpenProblems.«21»

/-!
# Eight variables suffice in the modular Fox–Kleitman problem

For each r the proof gives a prime p and a row over F_p with no nonempty
vanishing subsum, forcing a monochromatic solution on the nonzero residues
in every r-colouring. The row has two copies of each of the two pairs

    (a − 1, −a),   (b − 1, −b).

This is an adaptation to prime fields of Lynn Hughes' method for disproving
Rado's boundedness conjecture with 32 variables,
https://github.com/LynnAnalytics/Green21-Palomar.
In particular the use of generic dilations, spectral detection with box
kernels, compression and a fixed point for the weights is due to Hughes.
The formalization here is independent.

Two copies per pair suffice. In the error estimate for a missing detection
we only need a small factor on one side of a Cauchy–Schwarz bound. We
allow detection at either a·t or (a−1)·t, and similarly for b. For the
compression step in the prime field case, generic a,b in a characteristic
zero ultraproduct suffice. If U spans the heavy frequencies, an element
whose first B+1 multiples by powers of a stay in U must vanish, by counting
independent multiples by products of powers of a and b. Taking these B+1
multiples modulo U therefore gives an injective linear map.

An elementary cubical covering lemma supplies the fixed point. The small
number of generators makes the volume loss in a Bohr set only polynomial
in the scale, beating the exponential decay forced by spectral detection.
-/

open Green21
open Green21.green_21
open Green21.green_21.variants
open Finset

namespace OpenProblemsAttempt

open Finset Filter
open scoped BigOperators ComplexConjugate Topology Classical

namespace FK
noncomputable section

/-- A sum of at most D letters from S with free signs. -/
def Short {G : Type} [AddCommGroup G] (D : ℕ) (S : G → Prop) (z : G) : Prop :=
  ∃ w : Fin D → G, (∀ i, w i = 0 ∨ S (w i) ∨ S (-w i)) ∧ ∑ i, w i = z

/-- Each listed letter may be used at most once, allowing either sign. -/
def cloud {G : Type} [AddCommGroup G] [Fintype G] {M : ℕ} (u : Fin M → G) : Finset G :=
  univ.filter (fun z ↦ ∃ w : Fin M → G, (∀ i, w i = 0 ∨ w i = u i ∨ w i = -u i) ∧
    ∑ i, w i = z)

def radius (M : ℕ) : ℕ := (128 * M ^ 2 + 1) * M

variable {p : ℕ} [Fact p.Prime]
local notation "V" => ZMod p

def volume (a b : V) (K : V → ℝ) : ℝ :=
  ∑ t, K ((a - 1) * t) ^ 2 * K ((b - 1) * t) ^ 2

structure Kernel (a b : V) (R : ℕ) (S : V → Prop) (H : Finset V) (J K : V → ℝ) : Prop where
  nonneg : ∀ v, 0 ≤ K v
  lower : ∀ v, 0 ≤ J v
  support : ∀ v, K v ≠ 0 → Short R S v
  shift : ∀ v, ∀ w ∈ H, J v ≤ K (v - w)
  pos : 0 < volume a b J
  scale : volume a b K ≤ 2 * volume a b J
  gram : ∀ x y : V, (∑ t : V, K ((a - 1) * t - x) ^ 2 * K ((b - 1) * t - y) ^ 2)
    ≤ volume a b K

def pair (a t : V) (K : V → ℝ) (F : V → ℂ) : ℂ :=
  ∑ v, (K v : ℂ) * F ((a - 1) * t - v) * conj (F (a * t - v))

/-- Either coefficient of the pair may be used to obtain spectral mass. -/
def hits (δ : ℝ) (R : ℕ) (S : V → Prop) (F : V → ℂ) (a t : V) : Prop :=
  ∃ y : V, (y = a * t ∨ y = (a - 1) * t) ∧
    δ < ∑ z ∈ univ.filter (fun z ↦ Short R S (y - z)), ‖F z‖ ^ 2

def cutoff (γ : ℝ) := γ ^ 4 / 512

end
end FK

namespace FK
noncomputable section

namespace Short
variable {G H : Type} [AddCommGroup G] [AddCommGroup H] {S : G → Prop} {T : H → Prop}
    {x y : G} {D L : ℕ}

theorem zero : Short D S 0 := ⟨0, fun _ ↦ Or.inl rfl, by simp⟩

theorem one (hx : S x) : Short 1 S x :=
  ⟨fun _ ↦ x, fun _ ↦ Or.inr (Or.inl hx), by simp⟩

theorem neg (hx : Short D S x) : Short D S (-x) := by
  obtain ⟨u, hu, rfl⟩ := hx
  refine ⟨fun i ↦ -(u i), fun i ↦ ?_, by simp⟩
  rcases hu i with hz | h | h
  · exact Or.inl (neg_eq_zero.mpr hz)
  · exact Or.inr (Or.inr (by simpa using h))
  · exact Or.inr (Or.inl h)

theorem add (hx : Short D S x) (hy : Short L S y) : Short (D + L) S (x + y) := by
  obtain ⟨u, hu, rfl⟩ := hx
  obtain ⟨v, hv, rfl⟩ := hy
  refine ⟨Fin.append u v, ?_, ?_⟩
  · intro i
    refine Fin.addCases ?_ ?_ i
    · intro j
      simpa using hu j
    · intro j
      simpa using hv j
  · simp [Fin.sum_univ_add]

theorem widen (hx : Short D S x) (h : D ≤ L) : Short L S x := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  simpa only [add_zero] using hx.add (zero (D := k))

theorem mono {S' : G → Prop} (hx : Short D S x) (h : ∀ z, S z → S' z) : Short D S' x := by
  obtain ⟨u, hu, hs⟩ := hx
  exact ⟨u, fun i ↦ (hu i).imp_right fun hh ↦ hh.imp (h _) (h _), hs⟩

theorem map (hx : Short D S x) (f : G →+ H) (h : ∀ z, S z → T (f z)) :
    Short D T (f x) := by
  obtain ⟨u, hu, rfl⟩ := hx
  refine ⟨fun i ↦ f (u i), ?_, (map_sum ..).symm⟩
  intro i
  rcases hu i with hz | hs | hs
  · exact Or.inl (by simp [hz])
  · exact Or.inr (Or.inl (h _ hs))
  · exact Or.inr (Or.inr (by rw [← map_neg]; exact h _ hs))

theorem sum {u : Fin D → G} (h : ∀ i, Short L S (u i)) : Short (D * L) S (∑ i, u i) := by
  choose w hw he using h
  let f := fun ij : Fin D × Fin L ↦ w ij.1 ij.2
  refine ⟨fun i ↦ f (finProdFinEquiv.symm i), fun i ↦ hw _ _, ?_⟩
  rw [Equiv.sum_comp, Fintype.sum_prod_type]
  simp [f, he]

theorem bind (hx : Short D S x) (f : G →+ H)
    (h : ∀ z, S z → Short L T (f z)) : Short (D * L) T (f x) := by
  obtain ⟨u, hu, rfl⟩ := hx
  rw [map_sum]
  apply sum
  intro i
  rcases hu i with hz | hs | hs
  · rw [hz, map_zero]
    exact zero
  · exact h _ hs
  · simpa using (h _ hs).neg

end Short
end
end FK

namespace FK
noncomputable section
open Module
variable {F : Type} [Field F] {N B R : ℕ}

def alphabet (u : Fin N → F) (z : Fin B → F) (x : F) : Prop :=
  (∃ i, u i = x) ∨ (∃ k, z k = x)

def powers (a : F) (u : Fin N → F) (z : Fin B → F) (m : ℕ) (x : F) : Prop :=
  (∃ i, u i = x) ∨ ∃ j : ℕ, j < m ∧ ∃ k, a ^ j * z k = x

def covers (R : ℕ) (a : F) (u : Fin N → F) (z : Fin B → F) : Prop :=
  ∀ i, Short R (alphabet u z) (a * u i)

lemma iterate_cover {a : F} {u : Fin N → F} {z : Fin B → F}
    (hr : 0 < R) (ha : covers R a u z) (m : ℕ) (i : Fin N) :
    Short (R ^ m) (powers a u z m) (a ^ m * u i) := by
  induction m with
  | zero =>
    rw [pow_zero R, pow_zero a, one_mul]
    exact Short.one (Or.inl ⟨i, rfl⟩)
  | succ m ih =>
    rw [pow_succ R, pow_succ' a, mul_assoc]
    apply ih.bind (AddMonoidHom.mulLeft a)
    rintro x (⟨j, rfl⟩ | ⟨d, hd, k, rfl⟩)
    · apply (ha j).mono
      rintro x (h | ⟨k, rfl⟩)
      · exact Or.inl h
      · exact Or.inr ⟨0, by omega, k, by simp⟩
    · apply Short.widen _ hr
      exact Short.one (Or.inr ⟨d + 1, by omega, k, by simp [pow_succ', mul_assoc]⟩)

variable [CharZero F]

theorem subspace_pow {a : F} {u : Fin N → F} {z : Fin B → F}
    (hr : 0 < R) (ha : covers R a u z) (m : ℕ)
    {V : Submodule ℚ F} (hu : ∀ i, u i ∈ V)
    (hz : ∀ j : ℕ, j < m → ∀ k, a ^ j * z k ∈ V)
    {y : F} (hy : y ∈ Submodule.span ℚ (Set.range u)) : a ^ m * y ∈ V := by
  let g : F →ₗ[ℚ] F := LinearMap.mulLeft ℚ (a ^ m)
  suffices Submodule.span ℚ (Set.range u) ≤ V.comap g from this hy
  rw [Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  change a ^ m * u i ∈ V
  obtain ⟨w, hw, hsum⟩ := iterate_cover hr ha m i
  rw [← hsum]
  have hp : ∀ x, powers a u z m x → x ∈ V := by
    rintro _ (⟨i, rfl⟩ | ⟨j, hj, k, rfl⟩)
    · exact hu i
    · exact hz j hj k
  apply V.sum_mem
  intro j _
  rcases hw j with h | h | h
  · rw [h]
    exact V.zero_mem
  · exact hp _ h
  · simpa using V.neg_mem (hp _ h)

/-- All nonzero vectors generate a rectangular set of independent monomials. -/
def free (a b : F) : Prop :=
  ∀ r s : ℕ, LinearIndependent ℚ (fun ij : Fin r × Fin s ↦ a ^ ij.1.val * b ^ ij.2.val)

lemma no_chain {a b : F} {u : Fin N → F} {z : Fin B → F} (hab : free a b)
    (hr : 0 < R) (hb : covers R b u z) {x : F}
    (hx : ∀ i : Fin (B + 1), a ^ i.val * x ∈ Submodule.span ℚ (Set.range u)) : x = 0 := by
  by_contra hne
  let g : F →ₗ[ℚ] F := LinearMap.mulRight ℚ x
  have hg : g.ker = ⊥ := LinearMap.ker_eq_bot.mpr fun _ _ h ↦ mul_right_cancel₀ hne h
  let v := fun ij : Fin (B + 1) × Fin (N + 1) ↦ (a ^ ij.1.val * b ^ ij.2.val) * x
  have hv : LinearIndependent ℚ v := (hab (B + 1) (N + 1)).map' g hg
  let ar : Fin N ⊕ (Fin (N + 1) × Fin B) → F :=
    Sum.elim u (fun jk ↦ b ^ jk.1.val * z jk.2)
  let V := Submodule.span ℚ (Set.range ar)
  have hu : ∀ i, u i ∈ V := fun i ↦ Submodule.subset_span ⟨Sum.inl i, rfl⟩
  have hsv : Submodule.span ℚ (Set.range v) ≤ V := by
    rw [Submodule.span_le]
    rintro _ ⟨⟨i, j⟩, rfl⟩
    change (a ^ i.val * b ^ j.val) * x ∈ V
    rw [mul_comm (a ^ i.val), mul_assoc]
    refine subspace_pow hr hb j.val hu ?_ (hx i)
    intro k hk l
    exact Submodule.subset_span ⟨Sum.inr (⟨k, lt_trans hk j.isLt⟩, l), rfl⟩
  have hdim : finrank ℚ V ≤ Fintype.card (Fin N ⊕ (Fin (N + 1) × Fin B)) :=
    finrank_range_le_card ar
  let _ : Module.Finite ℚ V := Module.Finite.span_of_finite ℚ (Set.finite_range ar)
  have h := (Submodule.finrank_mono hsv).trans hdim
  rw [finrank_span_eq_card hv] at h
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_sum] at h
  nlinarith

def nGen (B : ℕ) := (B + 1) * ((B + 1) * B)
def spanRad (B R : ℕ) := (B + 1) * R ^ B

theorem compress {a b : F} {u : Fin N → F} {z : Fin B → F} (hab : free a b)
    (hr : 0 < R) (ha : covers R a u z) (hb : covers R b u z) :
    ∃ v : Fin (nGen B) → F, ∀ i, Short (spanRad B R) (Set.range v) (u i) := by
  let U := Submodule.span ℚ (Set.range u)
  let A := Fin (B + 1)
  let Q := F ⧸ U
  let e : F →ₗ[ℚ] (A → Q) :=
    LinearMap.pi fun i : A ↦ U.mkQ.comp (LinearMap.mulLeft ℚ (a ^ i.val))
  have he : e.ker = ⊥ := by
    apply LinearMap.ker_eq_bot'.mpr
    intro x hx
    apply no_chain hab hr hb
    intro i
    exact (Submodule.Quotient.mk_eq_zero U).mp (congrFun hx i)
  obtain ⟨L, hL⟩ := LinearMap.exists_leftInverse_of_injective e he
  let w := fun t : A × A × Fin B ↦
    L (Pi.single t.1 (U.mkQ (a ^ t.2.1.val * z t.2.2)))
  let E : A × A × Fin B ≃ Fin (nGen B) :=
    (Equiv.prodCongr (Equiv.refl A) finProdFinEquiv).trans finProdFinEquiv
  let v := w ∘ E.symm
  refine ⟨v, fun i ↦ ?_⟩
  let f := fun j : A ↦ L.comp ((LinearMap.single ℚ (fun _ : A ↦ Q) j).comp U.mkQ)
  have hv : ∀ j : A, Short (R ^ B) (Set.range v) (f j (a ^ j.val * u i)) := by
    intro j
    apply Short.widen _ (Nat.pow_le_pow_right hr (Nat.le_of_lt_succ j.isLt))
    rw [← mul_one (R ^ j.val)]
    apply (iterate_cover hr ha j.val i).bind (f j).toAddMonoidHom
    rintro t (⟨l, rfl⟩ | ⟨k, hk, t, rfl⟩)
    · have hm : U.mkQ (u l) = 0 :=
        (Submodule.Quotient.mk_eq_zero U).mpr (Submodule.subset_span ⟨l, rfl⟩)
      simp only [f, LinearMap.toAddMonoidHom_coe, LinearMap.comp_apply, hm, map_zero]
      exact Short.zero
    · apply Short.one
      refine ⟨E (j, ⟨k, lt_trans hk j.isLt⟩, t), ?_⟩
      simp [v, w, f]
      rfl
  have h := Short.sum hv
  have heq : (∑ j : A, f j (a ^ j.val * u i)) = u i := by
    change (∑ j : A, L (Pi.single j ((e (u i)) j))) = u i
    rw [← map_sum, LinearMap.sum_single_apply]
    exact DFunLike.congr_fun hL (u i)
  rw [heq] at h
  exact h
end
end FK

namespace FK
noncomputable section
open MvPolynomial
open scoped nonZeroDivisors

lemma poly_free {F : Type} [Field F] [CharZero F] {x : Fin 2 → F}
    (hx : AlgebraicIndependent ℤ x) : free (x 0) (x 1) := by
  intro r s
  let t := fun ij : Fin r × Fin s ↦ (Finsupp.single (0 : Fin 2) ij.1.val +
    Finsupp.single 1 ij.2.val : Fin 2 →₀ ℕ)
  have ht : Function.Injective t := by
    intro i j h
    have h0 := DFunLike.congr_fun h 0
    have h1 := DFunLike.congr_fun h 1
    exact Prod.ext (Fin.ext (by simpa [t] using h0)) (Fin.ext (by simpa [t] using h1))
  have hi := (basisMonomials (Fin 2) ℤ).linearIndependent.comp t ht
  have hj := hi.map' (aeval x).toLinearMap
    (LinearMap.ker_eq_bot.mpr hx)
  have hk := hj.localization ℚ (nonZeroDivisors ℤ)
  convert! hk using 1
  funext i
  simp only [Function.comp_apply, AlgHom.toLinearMap_apply]
  rw [show (basisMonomials (Fin 2) ℤ) (t i) = monomial (t i) 1 from rfl,
      show monomial (t i) (1 : ℤ) = (X 0) ^ i.1.val * (X 1) ^ i.2.val by
        rw [X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul, one_mul],
      map_mul, map_pow, map_pow, aeval_X, aeval_X]
end
end FK

namespace FK
noncomputable section

namespace UP
variable {I : Type} (U : Ultrafilter I) (A : I → Type) [∀ i, Field (A i)]

def zeroIdeal : Ideal (∀ i, A i) where
  carrier := {x | ∀ᶠ i in U, x i = 0}
  add_mem' := by
    intro x y hx hy
    filter_upwards [hx, hy] with i hi hj
    simp [hi, hj]
  zero_mem' := Eventually.of_forall fun _ ↦ rfl
  smul_mem' := by
    intro x y hy
    filter_upwards [hy] with i hi
    simp [hi]

instance : (zeroIdeal U A).IsMaximal := by
  apply Ideal.isMaximal_iff.mpr
  constructor
  · intro h
    obtain ⟨i, hi⟩ := (show ∀ᶠ i in U, (1 : A i) = 0 from h).exists
    exact one_ne_zero hi
  intro J x hIJ hx hxJ
  have hxn : ∀ᶠ i in U, x i ≠ 0 :=
    (Ultrafilter.eventually_or.mp (show ∀ᶠ i in U, x i = 0 ∨ x i ≠ 0 from
      Eventually.of_forall fun _ ↦ em _)).resolve_left hx
  have hz : 1 - x⁻¹ * x ∈ zeroIdeal U A := by
    filter_upwards [hxn] with i hi
    simp [hi]
  simpa using J.add_mem (hIJ hz) (J.mul_mem_left x⁻¹ hxJ)

abbrev E := (∀ i, A i) ⧸ zeroIdeal U A
abbrev lift := Ideal.Quotient.mk (zeroIdeal U A)
instance fieldE : Field (E U A) := Ideal.Quotient.field _

lemma mk_eq {x y : ∀ i, A i} :
    lift U A x = lift U A y ↔
    ∀ᶠ i in U, x i = y i := by
  rw [Ideal.Quotient.eq]
  change (∀ᶠ i in U, x i - y i = 0) ↔ _
  exact eventually_congr (Eventually.of_forall fun _ ↦ sub_eq_zero)

end UP
end
end FK

namespace FK.UP
noncomputable section
variable {I : Type} (U : Ultrafilter I) (A : I → Type) [∀ i, Field (A i)]

lemma short {D : ℕ} (T : E U A → Prop) (S : ∀ i, A i → Prop)
    (hS : ∀ z : ∀ i, A i, T (lift U A z) ↔ ∀ᶠ i in U, S i (z i))
    (z : ∀ i, A i) :
    Short D T (lift U A z) ↔ ∀ᶠ i in U, Short D (S i) (z i) := by
  have hm (w : Fin D → ∀ i, A i) :
      ((∀ j, lift U A (w j) = 0 ∨ T (lift U A (w j)) ∨ T (-lift U A (w j))) ∧
         ∑ j, lift U A (w j) = lift U A z) ↔
      ∀ᶠ i in U, ((∀ j, w j i = 0 ∨ S i (w j i) ∨ S i (-w j i)) ∧
         ∑ j, w j i = z i) := by
    rw [eventually_and, eventually_all, ← map_sum, mk_eq]
    apply and_congr
    · apply forall_congr'
      intro j
      rw [← map_zero (lift U A), mk_eq, ← map_neg, hS, hS,
        Ultrafilter.eventually_or, Ultrafilter.eventually_or]
      rfl
    · simp only [Finset.sum_apply]
  constructor
  · rintro ⟨g, hg, he⟩
    choose w hw using fun j ↦ Ideal.Quotient.mk_surjective (g j)
    have h : ∀ j, lift U A (w j) = g j := hw
    filter_upwards [(hm w).mp (by simp only [h]; exact ⟨hg, he⟩)] with i hi
    exact ⟨fun j ↦ w j i, hi⟩
  intro h
  have hw : ∀ i, ∃ w : Fin D → A i, ¬ Short D (S i) (z i) ∨
      (∀ j, w j = 0 ∨ S i (w j) ∨ S i (-w j)) ∧ ∑ j, w j = z i := by
    intro i
    by_cases hs : Short D (S i) (z i)
    · obtain ⟨w, hw, he⟩ := hs
      exact ⟨w, Or.inr ⟨hw, he⟩⟩
    · exact ⟨0, Or.inl hs⟩
  choose w hw using hw
  exact ⟨fun j ↦ lift U A (fun i ↦ w i j), (hm (fun j i ↦ w i j)).mpr
    (h.mono fun i hi ↦ (hw i).resolve_left (not_not.mpr hi))⟩

lemma mem_range {N : ℕ} (u : ∀ i, Fin N → A i) (z : ∀ i, A i) :
    Set.range (fun j ↦ lift U A (fun i ↦ u i j)) (lift U A z) ↔
      ∀ᶠ i in U, Set.range (u i) (z i) := by
  change (∃ j, _ = _) ↔ ∀ᶠ i in U, ∃ j, u i j = z i
  rw [Ultrafilter.eventually_exists_iff]
  exact exists_congr fun j ↦ mk_eq U A

lemma cover {N B R : ℕ} (u : ∀ i, Fin N → A i) (z : ∀ i, Fin B → A i) (x : ∀ i, A i)
    (h : ∀ᶠ i in U, covers R (x i) (u i) (z i)) :
    covers R (lift U A x) (fun j ↦ lift U A (fun i ↦ u i j))
      (fun j ↦ lift U A (fun i ↦ z i j)) := by
  intro j
  rw [← map_mul]
  apply (short U A _ (fun i ↦ alphabet (u i) (z i)) _ _).mpr
  · exact h.mono (fun i hi ↦ hi j)
  · intro y
    rw [show (∀ᶠ i in U, alphabet (u i) (z i) (y i)) ↔
      (∀ᶠ i in U, Set.range (u i) (y i)) ∨ ∀ᶠ i in U, Set.range (z i) (y i) from
        Ultrafilter.eventually_or, ← mem_range U A u, ← mem_range U A z]
    rfl

end
end FK.UP

namespace FK.UP
noncomputable section
variable {I : Type} (U : Ultrafilter I) (A : I → Type) [∀ i, Field (A i)]

lemma allseq {β : I → Type} [∀ i, Nonempty (β i)] {P : ∀ i, β i → Prop}
    (h : ∀ x : ∀ i, β i, ∀ᶠ i in U, P i (x i)) : ∀ᶠ i in U, ∀ y, P i y := by
  have hix : ∀ i, ∃ x, ¬ P i x ∨ ∀ y, P i y := by
    intro i
    by_cases hi : ∀ y, P i y
    · exact ⟨Classical.arbitrary _, Or.inr hi⟩
    push Not at hi
    obtain ⟨x, hx⟩ := hi
    exact ⟨x, Or.inl hx⟩
  choose x hx using hix
  exact (h x).mono fun i hi ↦ (hx i).resolve_left (not_not.mpr hi)

def compressible {V : Type} [Field V] (B N R : ℕ) (a b : V) : Prop :=
  ∀ u : Fin N → V, ∀ z : Fin B → V,
    covers R a u z ∧ covers R b u z →
    ∃ v : Fin (nGen B) → V, ∀ j, Short (spanRad B R) (Set.range v) (u j)

lemma eventual_compression [CharZero (E U A)] {B N R : ℕ} (hr : 0 < R)
    (a b : ∀ i, A i) (hab : free (lift U A a) (lift U A b)) :
    ∀ᶠ i in U, compressible B N R (a i) (b i) := by
  unfold compressible
  apply allseq U
  intro u
  apply allseq U
  intro z
  let P := fun i ↦ covers R (a i) (u i) (z i) ∧ covers R (b i) (u i) (z i)
  have he : ∀ᶠ i in U, P i ∨ ¬ P i := Eventually.of_forall fun _ ↦ em _
  rcases Ultrafilter.eventually_or.mp he with hh | hh
  · obtain ⟨v, hv⟩ := compress hab hr (cover U A u z a (hh.mono fun _ h ↦ h.1))
      (cover U A u z b (hh.mono fun _ h ↦ h.2))
    choose w hw using fun j ↦ Ideal.Quotient.mk_surjective (v j)
    have hw' : (fun j ↦ lift U A (w j)) = v := funext hw
    have hs : ∀ᶠ i in U, ∀ j, Short (spanRad B R) (Set.range (fun k ↦ w k i)) (u i j) := by
      rw [eventually_all]
      intro j
      apply (short U A _ _ (mem_range U A (fun i k ↦ w k i)) _).mp
      rw [hw']
      exact hv j
    exact hs.mono fun i hi _ ↦ ⟨_, hi⟩
  · exact hh.mono fun _ h hp ↦ (h hp).elim

end
end FK.UP

namespace FK
noncomputable section
open MvPolynomial

def coeff {T : Type} [Ring T] (a b : T) : Fin 8 → T :=
  ![a - 1, -a, a - 1, -a, b - 1, -b, b - 1, -b]

def safe {T : Type} [Ring T] (a b : T) : Prop :=
  ∀ I : Finset (Fin 8), ∑ i ∈ I, coeff a b i = 0 → I = ∅

namespace Generic
abbrev Pol := MvPolynomial (Fin 2) ℤ
abbrev Ix := ℕ × Finset {f : Pol // f ≠ 0}

lemma enough (i : Ix) :
    ∃ p : ℕ, p.Prime ∧ i.1 < p ∧ ∃ x : Fin 2 → ℤ,
      ∀ f ∈ i.2, ((eval x f.val : ℤ) : ZMod p) ≠ 0 := by
  let P := ∏ f ∈ i.2, f.val
  have hp : P ≠ 0 := Finset.prod_ne_zero_iff.mpr fun f _ ↦ f.property
  obtain ⟨x, hx⟩ : ∃ x, eval x P ≠ 0 := by
    by_contra! hh
    exact hp (MvPolynomial.funext fun y ↦ by simp [hh y])
  obtain ⟨p, hbig, hprime⟩ := Nat.exists_infinite_primes (i.1 + (eval x P).natAbs + 1)
  let _ : Fact p.Prime := ⟨hprime⟩
  refine ⟨p, hprime, by omega, x, ?_⟩
  have hnp : ((eval x P : ℤ) : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
    intro he
    have hi := Int.natAbs_le_of_dvd_ne_zero he hx
    omega
  unfold P at hnp
  rw [map_prod, Int.cast_prod, Finset.prod_ne_zero_iff] at hnp
  exact hnp

def p (i : Ix) := (enough i).choose
instance (i : Ix) : Fact (p i).Prime := ⟨(enough i).choose_spec.1⟩
def x (i : Ix) : Fin 2 → ℤ := (enough i).choose_spec.2.2.choose
abbrev A (i : Ix) := ZMod (p i)
def coord (j : Fin 2) (i : Ix) : A i := (x i j : ℤ)
abbrev U : Ultrafilter Ix := Ultrafilter.of atTop

lemma large (N : ℕ) : ∀ᶠ i in U, N < p i := by
  have h : ∀ᶠ i : Ix in atTop, N < p i := by
    filter_upwards [eventually_ge_atTop (N, (∅ : Finset {f : Pol // f ≠ 0}))] with i hi
    exact lt_of_le_of_lt hi.1 (enough i).choose_spec.2.1
  exact h.filter_mono (Ultrafilter.of_le atTop)

lemma avoid {f : Pol} (hf : f ≠ 0) : ∀ᶠ i in U, ((eval (x i) f : ℤ) : A i) ≠ 0 := by
  apply Filter.Eventually.filter_mono (Ultrafilter.of_le atTop)
  let g := (⟨f, hf⟩ : {f : Pol // f ≠ 0})
  filter_upwards [eventually_ge_atTop ((0, {g}) : Ix)] with i hi
  exact (enough i).choose_spec.2.2.choose_spec g (Finset.singleton_subset_iff.mp hi.2)

abbrev F := UP.E U A
abbrev L := UP.lift U A

instance charF : CharZero F where
  cast_injective := by
    intro n m eq
    have hh : ∀ᶠ i in U, (n : A i) = (m : A i) :=
      (UP.mk_eq U A (x := n) (y := m)).mp (by simpa using eq)
    obtain ⟨i, hi, hn, hm⟩ := (hh.and ((large n).and (large m))).exists
    have hv := congrArg ZMod.val hi
    simpa only [ZMod.val_natCast_of_lt hn, ZMod.val_natCast_of_lt hm] using hv

lemma independent : AlgebraicIndependent ℤ (fun j ↦ L (coord j)) := by
  have hp (f : Pol) : aeval (fun j ↦ L (coord j)) f =
      L (fun i ↦ ((eval (x i) f : ℤ) : A i)) := by
    induction f using MvPolynomial.induction_on with
    | C n =>
      rw [aeval_C, show (fun i ↦ ((eval (x i) (C n) : ℤ) : A i)) = (n : ∀ i, A i)
        from funext fun i ↦ by simp]
      exact (map_intCast L n).symm
    | add f g hf hg =>
      rw [map_add, hf, hg, ← map_add]
      exact congrArg L (funext fun _ ↦ by simp)
    | mul_X f j hf =>
      rw [map_mul, hf, aeval_X, ← map_mul]
      exact congrArg L (funext fun _ ↦ by simp [coord])
  apply algebraicIndependent_iff.mpr
  intro f hf
  rw [hp, ← map_zero L] at hf
  by_contra hne
  obtain ⟨i, hi, hi'⟩ := ((UP.mk_eq U A).mp hf |>.and (avoid hne)).exists
  exact hi' hi

lemma safe_polynomial {I : Finset (Fin 8)} (hi : I ≠ ∅) :
    (∑ j ∈ I, coeff (X 0) (X 1) j : Pol) ≠ 0 := by
  intro he
  have h0 := congrArg (eval (fun _ : Fin 2 ↦ (0 : ℤ))) he
  have h1 := congrArg (eval (fun _ : Fin 2 ↦ (1 : ℤ))) he
  rw [map_sum, map_zero] at h0 h1
  have h : ∑ j ∈ I, (-1 : ℤ) = 0 := by
    have h01 := congrArg₂ (· + ·) h0 h1
    rw [← Finset.sum_add_distrib, zero_add] at h01
    refine Eq.trans (Finset.sum_congr rfl (fun j _ ↦ ?_)) h01
    fin_cases j <;> simp [coeff]
  simp [hi] at h

lemma safe_eventually : ∀ᶠ i in U, safe (coord 0 i) (coord 1 i) := by
  unfold safe
  rw [eventually_all]
  intro I
  by_cases hi : I = ∅
  · exact Eventually.of_forall fun _ _ ↦ hi
  filter_upwards [avoid (safe_polynomial hi)] with i hh he
  rw [map_sum, Int.cast_sum] at hh
  exfalso
  apply hh
  refine Eq.trans (Finset.sum_congr rfl ?_) he
  intro j _
  fin_cases j <;> simp [coeff, coord]

end Generic
end
end FK

namespace FK
noncomputable section
open Generic

set_option maxHeartbeats 1600000 in
lemma chooseField (N B R L : ℕ) (hr : 0 < R) :
    ∃ q : ℕ, ∃ _ : Fact q.Prime, L < q ∧ ∃ a b : ZMod q, safe a b ∧
      UP.compressible B N R a b := by
  have hh : free (Generic.L (coord 0)) (Generic.L (coord 1)) :=
    poly_free (F := Generic.F) (x := fun j ↦ Generic.L (coord j)) independent
  have hc := UP.eventual_compression (B := B) (N := N) U A hr (coord 0) (coord 1)
    hh
  obtain ⟨i, hi, hs, hL⟩ := (hc.and (safe_eventually.and (large L))).exists
  exact ⟨p i, inferInstance, hL, coord 0 i, coord 1 i, hs, hi⟩

lemma safe.a_ne_one {T : Type} [Ring T] {a b : T} (hs : safe a b) : a ≠ 1 := by
  rintro rfl
  simpa using hs {0} (by simp [coeff])

end
end FK

namespace FK
noncomputable section
variable {p : ℕ} [Fact p.Prime]
local notation "V" => ZMod p
local notation "ψ" => (ZMod.stdAddChar (N := p))

def ft (f : V → ℂ) (t : V) : ℂ := ∑ x, f x * ψ (t * x)

lemma orth (b : V) :
    ∑ x, ψ (x * b) = if b = 0 then (p : ℂ) else 0 := by
  simpa only [ZMod.card, Nat.cast_ite, Nat.cast_zero] using AddChar.sum_mulShift b (ZMod.isPrimitive_stdAddChar p)

lemma parseval (f g : V → ℂ) :
    ∑ t, ft f t * conj (ft g t) = (p : ℂ) * ∑ x, f x * conj (g x) := by
  simp only [ft, map_sum, map_mul, ← AddChar.map_neg_eq_conj, Finset.sum_mul_sum]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.sum_comm]
  have h (y : V) : ∑ t : V, f x * ψ (t*x) * (conj (g y) * ψ (-(t*y))) =
      if x = y then (p : ℂ) * (f x * conj (g y)) else 0 := by
    have he (t : V) : f x * ψ (t*x) * (conj (g y) * ψ (-(t*y))) =
        f x * conj (g y) * ψ (t * (x - y)) := by
      rw [mul_sub, sub_eq_add_neg, AddChar.map_add_eq_mul]
      ring
    simp_rw [he, ← Finset.mul_sum, orth, sub_eq_zero]
    split_ifs <;> ring
  simp_rw [h]
  simp

lemma ft_norm (f : V → ℂ) :
    ∑ t, ‖ft f t‖ ^ 2 = (p : ℝ) * ∑ x, ‖f x‖ ^ 2 := by
  apply Complex.ofReal_injective
  push_cast
  simpa only [Complex.mul_conj'] using parseval f f

def loss (t x : V) : ℝ := 1 - (ψ (t * x)).re

lemma loss_nn (t x : V) : 0 ≤ loss t x :=
  sub_nonneg.mpr ((le_abs_self _).trans ((Complex.abs_re_le_norm _).trans ((AddChar.norm_apply ψ) _).le))

lemma loss_le (t x : V) : loss t x ≤ 2 := by
  have h := (Complex.abs_re_le_norm (ψ (t * x))).trans ((AddChar.norm_apply ψ) _).le
  unfold loss
  linarith [neg_le_abs (ψ (t*x)).re]

lemma loss_eq (t x : V) : ‖(1 : ℂ) - ψ (t * x)‖ ^ 2 = 2 * loss t x := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_sub, Complex.normSq_eq_norm_sq,
    Complex.normSq_eq_norm_sq, norm_one, (AddChar.norm_apply ψ), one_mul, Complex.conj_re]
  unfold loss
  ring

lemma shifted (t : V) (f : V → ℂ) :
    ∑ z, ‖ft f z - ft f (z + t)‖ ^ 2 = (p : ℝ) *
      ∑ x, ‖f x‖ ^ 2 * (2 * loss t x) := by
  let g := fun x ↦ f x * (1 - ψ (t * x))
  have he (z : V) : ft f z - ft f (z + t) = ft g z := by
    unfold ft g
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [add_mul, AddChar.map_add_eq_mul]
    ring
  simp_rw [he, ft_norm, g, norm_mul, mul_pow, loss_eq]

end
end FK

namespace FK
noncomputable section
variable {p : ℕ} [Fact p.Prime]
local notation "V" => ZMod p
local notation "ψ" => (ZMod.stdAddChar (N := p))

def avoids (a b : V) (f : V → ℂ) :=
  ∀ y : Fin 8 → V, (∀ i, f (y i) ≠ 0) → ∑ i, coeff a b i * y i ≠ 0

def atom (a : V) (x : V × V × V) : V := (a - 1) * x.2.1 - a * x.2.2

def amplitude (K : V → ℝ) (f : V → ℂ) (x : V × V × V) :=
  (K x.1 : ℂ) * f x.2.1 * conj (f x.2.2) * ψ (x.1 * (x.2.2 - x.2.1))

lemma expand_pair (a t : V) (K : V → ℝ) (f : V → ℂ) :
    pair a t K (ft f) = ∑ x, amplitude K f x * ψ (t * atom a x) := by
  unfold pair ft
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [map_sum, Finset.mul_sum _ _ (K v : ℂ), Finset.sum_mul_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
  simp only [amplitude, atom, map_mul, ← AddChar.map_neg_eq_conj]
  rw [mul_assoc ((K v : ℂ) * f x * conj (f y)), ← AddChar.map_add_eq_mul]
  have he : v * (y - x) + t * ((a - 1) * x - a * y) =
      ((a - 1) * t - v) * x + -((a * t - v) * y) := by ring
  rw [he, AddChar.map_add_eq_mul]
  ring

lemma amplitude_nonzero {K : V → ℝ} {f : V → ℂ} {x : V × V × V}
    (h : amplitude K f x ≠ 0) : f x.2.1 ≠ 0 ∧ f x.2.2 ≠ 0 := by
  constructor <;> intro he <;> apply h <;> simp [amplitude, he]

lemma avoids.zero {a b : V} {f : V → ℂ} (h : avoids a b f) (K : V → ℝ) :
    ∑ t, pair a t K (ft f) ^ 2 * pair b t K (ft f) ^ 2 = 0 := by
  let g := fun x ↦ amplitude K f x
  have aux (x y z w : V × V × V) :
      ∑ t, g x * ψ (t * atom a x) * (g y * ψ (t * atom a y)) *
        (g z * ψ (t * atom b z) * (g w * ψ (t * atom b w))) = 0 := by
    let c := g x * g y * (g z * g w)
    let u := atom a x + atom a y + atom b z + atom b w
    have he (t : V) : g x * ψ (t * atom a x) * (g y * ψ (t * atom a y)) *
        (g z * ψ (t * atom b z) * (g w * ψ (t * atom b w))) = c * ψ (t * u) := by
      simp only [u, c, mul_add, AddChar.map_add_eq_mul]
      ring
    simp_rw [he, ← Finset.mul_sum, orth]
    by_cases hc : c = 0
    · rw [hc, zero_mul]
    have hu : u ≠ 0 := by
      have hxy := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hc).1)
      have hzw := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hc).2)
      have hx := amplitude_nonzero hxy.1
      have hy := amplitude_nonzero hxy.2
      have hz := amplitude_nonzero hzw.1
      have hw := amplitude_nonzero hzw.2
      let Y := ![x.2.1,x.2.2,y.2.1,y.2.2,z.2.1,z.2.2,w.2.1,w.2.2]
      have hy0 : ∀ i, f (Y i) ≠ 0 := by
        intro i
        fin_cases i <;> simp [Y, hx, hy, hz, hw]
      have hsum : ∑ i, coeff a b i * Y i = u := by
        rw [Fin.sum_univ_eight]
        simp [coeff, Y, u, atom]
        ring
      exact hsum ▸ h Y hy0
    rw [if_neg hu, mul_zero]
  simp_rw [expand_pair, pow_two, Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun x _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun y _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun z _ ↦ ?_
  rw [Finset.sum_comm]
  exact Finset.sum_eq_zero fun w _ ↦ aux x z y w

end
end FK

namespace FK
noncomputable section
open scoped Classical
variable {p : ℕ} [Fact p.Prime]
local notation "V" => ZMod p
local notation "ψ" => (ZMod.stdAddChar (N := p))

def scale (L : ℕ) := 1 / (4 * (L : ℝ) ^ 2)
def length (L : ℕ) := L ^ 3

def phase (P : V → ℝ) (x : V) := ∑ t, P t * loss t x
def weight (P : V → ℝ) (L : ℕ) (x : V) := (1 - scale L * phase P x) ^ length L
def mass (w : V → ℝ) := ∑ x, w x ^ 2

def heavy (N : ℕ) (P : V → ℝ) (t : V) := 1 < (N : ℝ) * P t

def factor (L N : ℕ) (P : V → ℝ) (x t : V) :=
  (1 - scale L) + scale L * (if heavy N P t then (ψ (t * x)).re else 0)

def avg (L N : ℕ) (P : V → ℝ) (x : V) := ∑ t, P t * factor L N P x t

def truncWeight (L N : ℕ) (P : V → ℝ) (x : V) := (avg L N P x) ^ length L

lemma scale_pos {L : ℕ} (hL : 0 < L) : 0 < scale L := by unfold scale; positivity

lemma scale_le {L : ℕ} (hL : 0 < L) : scale L ≤ 1/4 := by
  have h : 1 ≤ (L : ℝ) := by exact_mod_cast hL
  unfold scale
  gcongr
  nlinarith

lemma phase_nonneg {P : V → ℝ} (hp : P ∈ stdSimplex ℝ V) (x : V) :
    0 ≤ phase P x := Finset.sum_nonneg fun t _ ↦ mul_nonneg (hp.1 t) (loss_nn _ _)

lemma phase_le {P : V → ℝ} (hp : P ∈ stdSimplex ℝ V) (x : V) :
    phase P x ≤ 2 := calc
  _ ≤ ∑ t, P t * 2 := Finset.sum_le_sum fun t _ ↦ mul_le_mul_of_nonneg_left (loss_le _ _) (hp.1 t)
  _ = _ := by rw [← Finset.sum_mul, hp.2, one_mul]

lemma phase_factor {L : ℕ} (hL : 0 < L) {P : V → ℝ} (hp : P ∈ stdSimplex ℝ V) (x : V) :
    1 / 2 ≤ 1 - scale L * phase P x ∧ 1 - scale L * phase P x ≤ 1 := by
  have hs := scale_pos hL
  have h := mul_le_mul (scale_le hL) (phase_le hp x) (phase_nonneg hp x)
    (by norm_num : (0 : ℝ) ≤ 1 / 4)
  constructor <;> nlinarith [mul_nonneg hs.le (phase_nonneg hp x)]

lemma weight_lower {L : ℕ} (hL : 0 < L) {P : V → ℝ} (hp : P ∈ stdSimplex ℝ V) :
    (p : ℝ) * (1 / 2 : ℝ) ^ (2 * length L) ≤ mass (weight P L) := by
  have h : (p : ℝ) = ∑ _ : V, (1 : ℝ) := by simp [ZMod.card]
  rw [h, Finset.sum_mul, Nat.mul_comm 2, pow_mul]
  refine Finset.sum_le_sum fun x _ ↦ ?_
  rw [one_mul]
  unfold weight
  gcongr
  exact (phase_factor hL hp x).1

lemma weight_zero (P : V → ℝ) (L : ℕ) : weight P L 0 = 1 := by
  simp [weight, phase, loss, AddChar.map_zero_eq_one]

lemma mass_positive (P : V → ℝ) (L : ℕ) : 0 < mass (weight P L) := by
  refine lt_of_lt_of_le ?_ (Finset.single_le_sum (f := fun x ↦ (weight P L x)^2)
    (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ 0))
  simp [weight_zero]

lemma factor_diff {L : ℕ} (hL : 0 < L) (N : ℕ) (P : V → ℝ) (x t : V) :
    |factor L N P x t - (1 - scale L)| ≤ scale L := by
  rw [factor, add_sub_cancel_left, abs_mul, abs_of_pos (scale_pos hL)]
  split_ifs
  · exact mul_le_of_le_one_right (scale_pos hL).le
      ((Complex.abs_re_le_norm _).trans (AddChar.norm_apply _ _).le)
  · simpa using (scale_pos hL).le

lemma factor_bounds {L : ℕ} (hL : 0 < L) (N : ℕ) (P : V → ℝ) (x t : V) :
    1 / 2 ≤ factor L N P x t ∧ factor L N P x t ≤ 1 := by
  obtain ⟨ha, hb⟩ := abs_le.mp (factor_diff hL N P x t)
  constructor <;> linarith [scale_le hL]

lemma avg_bounds {L : ℕ} (hL : 0 < L) (N : ℕ) {P : V → ℝ}
    (hp : P ∈ stdSimplex ℝ V) (x : V) :
    1 / 2 ≤ avg L N P x ∧ avg L N P x ≤ 1 := by
  unfold avg
  constructor
  · calc
      _ = ∑ t, P t * (1 / 2) := by rw [← Finset.sum_mul, hp.2, one_mul]
      _ ≤ _ := Finset.sum_le_sum fun t _ ↦
        mul_le_mul_of_nonneg_left (factor_bounds hL N P x t).1 (hp.1 t)
  · calc
      _ ≤ ∑ t, P t := Finset.sum_le_sum fun t _ ↦
        mul_le_of_le_one_right (hp.1 t) (factor_bounds hL N P x t).2
      _ = _ := hp.2

lemma gap_pow {x y : ℝ} (hx : 1/2 ≤ x) (hx' : x ≤ 1) (hy : 1/2 ≤ y) (hy' : y ≤ 1)
    (n : ℕ) : |x ^ n - y ^ n| ≤ n * |x - y| := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_succ, show x ^ n * x - y ^ n * y =
      (x ^ n - y ^ n) * x + y ^ n * (x - y) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (show 0 ≤ x by linarith),
      abs_of_nonneg (pow_nonneg (show 0 ≤ y by linarith) _), Nat.cast_succ, add_mul, one_mul]
    exact add_le_add ((mul_le_of_le_one_right (abs_nonneg _) hx').trans ih)
      (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ (by linarith) hy'))
end
end FK

namespace FK
noncomputable section
variable {p : ℕ} [Fact p.Prime]
local notation "V" => ZMod p
local notation "ψ" => (ZMod.stdAddChar (N := p))

def light (N : ℕ) (P : V → ℝ) (t : V) : ℂ := if heavy N P t then 0 else P t

lemma split_avg (L N : ℕ) (P : V → ℝ) (hp : P ∈ stdSimplex ℝ V) (x : V) :
    1 - scale L * phase P x - avg L N P x = scale L * (ft (light N P) x).re := by
  have hv : 1 - scale L * phase P x - avg L N P x =
      ∑ t, (P t - scale L * (P t * loss t x) - P t * factor L N P x t) := by
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, hp.2, phase, avg]
  rw [hv, ft, Complex.re_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  unfold loss factor light
  rw [mul_comm x]
  split_ifs <;> simp [Complex.mul_re] <;> ring

lemma light_small {P : V → ℝ} (hp : P ∈ stdSimplex ℝ V) {N : ℕ} (hN : 0 < N) :
    ∑ t, ‖light N P t‖ ^ 2 ≤ (N : ℝ)⁻¹ := by
  calc
    _ ≤ ∑ t, P t * (N : ℝ)⁻¹ := ?_
    _ = _ := by rw [← Finset.sum_mul, hp.2, one_mul]
  refine Finset.sum_le_sum fun t _ ↦ ?_
  unfold light
  split_ifs with h
  · simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    exact mul_nonneg (hp.1 t) (by positivity)
  rw [Complex.norm_of_nonneg (hp.1 t), pow_two]
  apply mul_le_mul_of_nonneg_left _ (hp.1 t)
  rw [← one_div]
  apply (le_div_iff₀ (by positivity : (0 : ℝ) < N)).mpr
  rw [mul_comm]
  exact le_of_not_gt h

lemma approx_light {P : V → ℝ} (hp : P ∈ stdSimplex ℝ V) {L N : ℕ}
    (hL : 0 < L) (hN : 0 < N)
    (hN' : (length L : ℝ) ^ 2 * (N : ℝ)⁻¹ ≤ (1 / 2 : ℝ) ^ (2 * length L) / L) :
    ∑ x, (weight P L x - truncWeight L N P x) ^ 2 ≤ mass (weight P L) / L := by
  calc
    _ ≤ ∑ x, (length L : ℝ) ^ 2 * ‖ft (light N P) x‖ ^ 2 := by
      apply Finset.sum_le_sum
      intro x _
      obtain ⟨h1, h2⟩ := phase_factor hL hp x
      obtain ⟨h3, h4⟩ := avg_bounds hL N hp x
      rw [← sq_abs, ← mul_pow]
      apply pow_le_pow_left₀ (by positivity)
      refine (gap_pow h1 h2 h3 h4 _).trans ?_
      gcongr
      rw [split_avg L N P hp, abs_mul, abs_of_pos (scale_pos hL)]
      exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith [scale_le hL])).trans
        (Complex.abs_re_le_norm _)
    _ = (p : ℝ) * ((length L : ℝ) ^ 2 * ∑ t, ‖light N P t‖ ^ 2) := by
      rw [← Finset.mul_sum, ft_norm]; ring
    _ ≤ (p : ℝ) * ((1 / 2) ^ (2 * length L) / L) :=
      mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_left (light_small hp hN) (sq_nonneg _)).trans hN') (by positivity)
    _ ≤ _ := by rw [← mul_div_assoc]; gcongr; exact weight_lower hL hp
end
end FK

namespace FK
noncomputable section
variable {p : ℕ} [Fact p.Prime]
local notation "V" => ZMod p

def prodProb {M : ℕ} (P : V → ℝ) (u : Fin M → V) := ∏ i, P (u i)
def prodWeight (L N : ℕ) (P : V → ℝ) (u : Fin (length L) → V) (x : V) :=
  ∏ i, factor L N P x (u i)

lemma expectation {M : ℕ} (P f : V → ℝ) :
    ∑ u : Fin M → V, prodProb P u * (∏ i, f (u i)) = (∑ t, P t * f t) ^ M := by
  simpa [prodProb, Finset.prod_mul_distrib] using
    (Fintype.prod_sum (κ := fun _ : Fin M ↦ V) (fun _ t ↦ P t * f t)).symm

lemma prob_norm {M : ℕ} {P : V → ℝ} (hp : P ∈ stdSimplex ℝ V) :
    ∑ u : Fin M → V, prodProb P u = 1 := by
  simpa [hp.2] using expectation (M := M) P fun _ ↦ 1

lemma variance_factor {P : V → ℝ} (hp : P ∈ stdSimplex ℝ V) {L : ℕ} (hL : 0 < L)
    (N : ℕ) (x : V) :
    (1 - 4 * scale L ^ 2) * (∑ t, P t * (factor L N P x t) ^ 2) ≤ avg L N P x ^ 2 := by
  let d := scale L
  let f := factor L N P x
  let A := ∑ t, P t * f t ^ 2
  have he : ∑ t, P t * (f t - (1 - d)) ^ 2 ≤ d ^ 2 := calc
    _ ≤ ∑ t, P t * d ^ 2 := by
      refine Finset.sum_le_sum fun t _ ↦ mul_le_mul_of_nonneg_left ?_ (hp.1 t)
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (factor_diff hL N P x t) _
    _ = _ := by rw [← Finset.sum_mul, hp.2, one_mul]
  have hvar : A - 2 * (1 - d) * avg L N P x + (1 - d) ^ 2 ≤ d ^ 2 := by
    have hex (t : V) : P t * (f t - (1 - d)) ^ 2 =
        P t * f t ^ 2 - 2 * (1 - d) * (P t * f t) + P t * (1 - d) ^ 2 := by ring
    simp_rw [hex] at he
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul, hp.2, one_mul] at he
    exact he
  have ha : 1/4 ≤ A := by
    calc
      _ = ∑ t, P t * (1 / 4) := by rw [← Finset.sum_mul, hp.2, one_mul]
      _ ≤ _ := by
        refine Finset.sum_le_sum fun t _ ↦ mul_le_mul_of_nonneg_left ?_ (hp.1 t)
        have h : 1 / 2 ≤ f t := (factor_bounds hL N P x t).1
        nlinarith
  change (1 - 4 * d ^ 2) * A ≤ _
  nlinarith [sq_nonneg (avg L N P x - (1 - d)), mul_le_mul_of_nonneg_right ha (sq_nonneg d)]

lemma variance_pow {P : V → ℝ} (hp : P ∈ stdSimplex ℝ V) {L : ℕ} (hL : 0 < L)
    (N : ℕ) (x : V) :
    (∑ t, P t * (factor L N P x t) ^ 2) ^ length L - truncWeight L N P x ^ 2 ≤
      truncWeight L N P x ^ 2 / L := by
  let A := ∑ t, P t * factor L N P x t ^ 2
  have ha : 0 ≤ A := Finset.sum_nonneg fun t _ ↦ mul_nonneg (hp.1 t) (sq_nonneg _)
  have hs : 4 * scale L ^ 2 ≤ 1 := by nlinarith [scale_pos hL, scale_le hL]
  have hi : (1 - 4 * scale L ^ 2) ^ length L * A ^ length L ≤
      truncWeight L N P x ^ 2 := by
    rw [← mul_pow, truncWeight, ← pow_mul, Nat.mul_comm (length L), pow_mul]
    exact pow_le_pow_left₀ (mul_nonneg (sub_nonneg.mpr hs) ha) (variance_factor hp hL N x) _
  have hj : 1 - 1/(4 * (L : ℝ)) ≤ (1 - 4 * scale L ^ 2) ^ length L := by
    have h : (length L : ℝ) * (4 * scale L ^ 2) = 1/(4*(L:ℝ)) := by
      unfold scale length
      push_cast
      field_simp
    rw [← h, sub_eq_add_neg, sub_eq_add_neg, ← mul_neg]
    exact one_add_mul_le_pow (by linarith) _
  have hk := (mul_le_mul_of_nonneg_right hj (pow_nonneg ha (length L))).trans hi
  have hl : 1 ≤ (L:ℝ) := by exact_mod_cast hL
  change A ^ length L - _ ≤ _
  rw [le_div_iff₀ (by positivity)]
  field_simp at hk
  nlinarith [sq_nonneg (truncWeight L N P x), mul_le_mul_of_nonneg_right hl
    (sq_nonneg (truncWeight L N P x))]
end
end FK

namespace FK
noncomputable section
variable {p : ℕ} [Fact p.Prime]
local notation "V" => ZMod p

lemma expected_error {P : V → ℝ} (hp : P ∈ stdSimplex ℝ V) {L : ℕ} (hL : 0 < L)
    (N : ℕ) (x : V) :
    (∑ u, prodProb P u * (truncWeight L N P x - prodWeight L N P u x) ^ 2) ≤
      truncWeight L N P x ^ 2 / L := by
  let z := truncWeight L N P x
  let g := fun u ↦ prodWeight L N P u x
  have hsum : ∑ u, prodProb P u * g u = z := expectation P (factor L N P x)
  have hsq : ∑ u, prodProb P u * (g u) ^ 2 =
      (∑ t, P t * factor L N P x t ^ 2) ^ length L := by
    simpa only [g, prodWeight, ← Finset.prod_pow] using
      expectation (M := length L) P (fun t ↦ factor L N P x t ^ 2)
  have he (u : Fin (length L) → V) : prodProb P u * (z - g u) ^ 2 =
      prodProb P u * z ^ 2 - 2 * z * (prodProb P u * g u) + prodProb P u * g u ^ 2 := by ring
  change (∑ u, prodProb P u * (z - g u) ^ 2) ≤ z ^ 2 / L
  simp_rw [he]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
    ← Finset.mul_sum, hsum, hsq, prob_norm hp]
  have h : _ - z ^ 2 ≤ z ^ 2 / L := variance_pow hp hL N x
  linarith

lemma sample_error {P : V → ℝ} (hp : P ∈ stdSimplex ℝ V) {L N : ℕ}
    (hL : 0 < L) (hN : 0 < N)
    (hN' : (length L : ℝ) ^ 2 * (N : ℝ)⁻¹ ≤ (1 / 2 : ℝ) ^ (2 * length L) / L) :
    ∃ u, ∑ x, (weight P L x - prodWeight L N P u x) ^ 2 ≤ 10 * mass (weight P L) / L := by
  let w := weight P L
  let z := truncWeight L N P
  let g := prodWeight L N P
  let E := fun u ↦ ∑ x, (z x - g u x) ^ 2
  have hExp : ∑ u, prodProb P u * E u ≤ mass z / L := by
    unfold E mass
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm, Finset.sum_div]
    exact Finset.sum_le_sum fun x _ ↦ expected_error hp hL N x
  obtain ⟨u, hu⟩ : ∃ u, E u ≤ mass z / L := by
    obtain ⟨u, _, hu⟩ := Finset.exists_min_image Finset.univ E Finset.univ_nonempty
    refine ⟨u, le_trans ?_ hExp⟩
    calc
      _ = ∑ v : Fin (length L) → V, prodProb P v * E u := by
        rw [← Finset.sum_mul, prob_norm hp, one_mul]
      _ ≤ _ := Finset.sum_le_sum fun v hv ↦ mul_le_mul_of_nonneg_left (hu _ hv)
        (Finset.prod_nonneg fun _ _ ↦ hp.1 _)
  have hLr : 1 ≤ (L : ℝ) := by exact_mod_cast hL
  have hm : 0 ≤ mass w := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hd : ∑ x, (w x - z x) ^ 2 ≤ mass w / L := approx_light hp hL hN hN'
  have hd' : (∑ x, (w x - z x) ^ 2) ≤ mass w :=
    hd.trans (div_le_self hm hLr)
  have hz : mass z ≤ 4 * mass w := calc
    _ ≤ ∑ x, (2 * (w x - z x) ^ 2 + 2 * w x ^ 2) := by
      refine Finset.sum_le_sum fun x _ ↦ ?_
      nlinarith [sq_nonneg (2 * w x - z x)]
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      change _ + 2 * mass w ≤ _
      linarith
  refine ⟨u, ?_⟩
  calc
    _ ≤ ∑ x, (2 * (w x - z x) ^ 2 + 2 * (z x - g u x) ^ 2) := by
      refine Finset.sum_le_sum fun x _ ↦ ?_
      change (w x - g u x) ^ 2 ≤ _
      nlinarith [sq_nonneg (w x - 2 * z x + g u x)]
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      change _ + 2 * E u ≤ 10 * mass w / L
      have hu' := hu.trans (div_le_div_of_nonneg_right hz (by positivity))
      field_simp at hd hu' ⊢
      linarith
end
end FK

namespace FK
noncomputable section
variable {p : ℕ} [Fact p.Prime]
local notation "V" => ZMod p
local notation "ψ" => (ZMod.stdAddChar (N := p))

def trim (N : ℕ) (P : V → ℝ) (t : V) := if heavy N P t then t else 0

def signs (t : V) : Fin 3 → V := ![0, t, -t]

def spec (L N : ℕ) (P : V → ℝ) (t : V) : Fin 3 → ℂ :=
  let d : ℂ := if heavy N P t then (scale L : ℂ) / 2 else 0
  ![1 - scale L, d, d]

lemma expand_factor (L N : ℕ) (P : V → ℝ) (x t : V) :
    (factor L N P x t : ℂ) = ∑ j, spec L N P t j * ψ (x * signs (trim N P t) j) := by
  rw [Fin.sum_univ_three]
  by_cases ht : heavy N P t
  · simp only [factor, trim, if_pos ht, Complex.ofReal_add, Complex.ofReal_sub,
      Complex.ofReal_mul, Complex.ofReal_one]
    have he0 : spec L N P t 0 = 1 - (scale L : ℂ) := by simp [spec]
    have he1 : spec L N P t 1 = (scale L : ℂ)/2 := by simp [spec, ht]
    have he2 : spec L N P t 2 = (scale L : ℂ)/2 := by simp [spec, ht]
    rw [he0, he1, he2, show signs t 0 = 0 from rfl, show signs t 1 = t from rfl,
      show signs t 2 = -t from rfl, mul_zero, AddChar.map_zero_eq_one, mul_neg,
      AddChar.map_neg_eq_conj, mul_comm x t]
    have he := Complex.add_conj (ψ (t*x))
    push_cast at he
    linear_combination -(scale L : ℂ) / 2 * he
  · simp [spec, signs, factor, trim, ht, AddChar.map_zero_eq_one]

lemma char_sum {ι : Type} (s : Finset ι) (f : ι → V) :
    ψ (∑ i ∈ s, f i) = ∏ i ∈ s, ψ (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [AddChar.map_zero_eq_one]
  | insert a s h ih => rw [Finset.sum_insert h, Finset.prod_insert h, AddChar.map_add_eq_mul, ih]

lemma expand_prod (L N : ℕ) (P : V → ℝ) (u : Fin (length L) → V) (x : V) :
    (prodWeight L N P u x : ℂ) =
      ∑ s : Fin (length L) → Fin 3,
        (∏ i, spec L N P (u i) (s i)) * ψ (x * ∑ i, signs (trim N P (u i)) (s i)) := by
  simp_rw [prodWeight, Complex.ofReal_prod, expand_factor]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Finset.prod_mul_distrib, Finset.mul_sum, char_sum]

lemma cloud_support (L N : ℕ) (P : V → ℝ) (u : Fin (length L) → V) (t : V)
    (ht : t ∉ cloud (fun i ↦ trim N P (u i))) :
    ft (fun x ↦ (prodWeight L N P u x : ℂ)) t = 0 := by
  simp_rw [ft, expand_prod, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun s _ ↦ ?_
  let c := fun i ↦ signs (trim N P (u i)) (s i)
  have h : (∑ i, c i) + t ≠ 0 := by
    intro he
    apply ht
    simp only [cloud, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun i ↦ -c i, ?_, by rw [Finset.sum_neg_distrib, eq_neg_of_add_eq_zero_left he, neg_neg]⟩
    intro i
    have hsign (a : V) (j : Fin 3) : -signs a j = 0 ∨ -signs a j = a ∨ -signs a j = -a := by
      fin_cases j <;> simp [signs]
    exact hsign _ (s i)
  let d := ∏ i, spec L N P (u i) (s i)
  change (∑ x, d * ψ (x * ∑ i, c i) * ψ (t * x)) = 0
  simp_rw [mul_assoc, ← AddChar.map_add_eq_mul, mul_comm t, ← mul_add, ← Finset.mul_sum,
    orth, if_neg h, mul_zero]

end
end FK

namespace FK
noncomputable section
variable {p : ℕ} [Fact p.Prime] {r : ℕ}
local notation "V" => ZMod p

def normalizer (w : V → ℝ) := Real.sqrt ((p : ℝ) * mass w)
def amp (w : V → ℝ) (x : V) : ℂ := w x / (normalizer w : ℂ)
def cutFun (C : V → Prop) (f : V → ℂ) (x : V) := if C x then f x else 0
def cls (τ : V → Fin r) (i : Fin r) (x : V) := x ≠ 0 ∧ τ x = i
def energy (w : V → ℝ) (t : V) := ∑ z, ‖ft (amp w) z - ft (amp w) (z + t)‖ ^ 2

lemma norm_amp {w : V → ℝ} (hw : 0 < mass w) (x : V) :
    ‖amp w x‖ ^ 2 = (w x) ^ 2 / ((p : ℝ) * mass w) := by
  unfold amp normalizer
  rw [norm_div, div_pow, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, sq_abs, sq_abs, Real.sq_sqrt (by positivity)]

lemma ft_amp {w : V → ℝ} (hw : 0 < mass w) :
    ∑ t, ‖ft (amp w) t‖ ^ 2 = 1 := by
  rw [ft_norm]
  simp_rw [norm_amp hw, ← Finset.sum_div]
  change (p : ℝ) * (mass w / _) = _
  have hp : (0:ℝ) < p := by exact_mod_cast (Fact.out : Nat.Prime p).pos
  field_simp

omit [Fact p.Prime] in
lemma cut_le (C : V → Prop) (f : V → ℂ) (x : V) :
    ‖cutFun C f x‖ ^ 2 ≤ ‖f x‖ ^ 2 := by
  unfold cutFun
  split_ifs <;> simp

lemma cls_norm {w : V → ℝ} (hw : 0 < mass w) (C : V → Prop) :
    ∑ t, ‖ft (cutFun C (amp w)) t‖ ^ 2 ≤ 1 := by
  rw [← ft_amp hw, ft_norm, ft_norm]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ ↦ cut_le C _ x) (by positivity)

lemma cls_energy (w : V → ℝ) (t : V) (C : V → Prop) :
    (∑ z, ‖ft (cutFun C (amp w)) z - ft (cutFun C (amp w)) (z + t)‖ ^ 2) ≤ energy w t := by
  unfold energy
  rw [shifted, shifted]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_right (cut_le C _ x)
    (mul_nonneg (by norm_num) (loss_nn _ _))

lemma cls_total {w : V → ℝ} (hw : 0 < mass w) (hw0 : w 0 = 1) (τ : V → Fin r) :
    (∑ i, ∑ t, ‖ft (cutFun (cls τ i) (amp w)) t‖ ^ 2) = 1 - 1 / mass w := by
  simp_rw [ft_norm, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  have hf (x : V) : ∑ i, ‖cutFun (cls τ i) (amp w) x‖ ^ 2 =
      ‖amp w x‖ ^ 2 - (if x = 0 then ‖amp w 0‖ ^ 2 else 0) := by
    by_cases hx : x = 0
    · simp [hx, cutFun, cls]
    rw [Finset.sum_eq_single (τ x)]
    · simp [hx, cutFun, cls]
    · intro j _ hj
      simp [cutFun, cls, Ne.symm hj]
    · simp
  simp_rw [hf, Finset.sum_sub_distrib]
  rw [mul_sub, ← ft_norm, ft_amp hw]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true, norm_amp hw, hw0, one_pow]
  have hp : (0:ℝ) < p := by exact_mod_cast (Fact.out : Nat.Prime p).pos
  field_simp

lemma large_class {w : V → ℝ} (hw : 2 ≤ mass w) (hw0 : w 0 = 1) (τ : V → Fin r)
    {α : ℝ} (hα : r * α < (1:ℝ) / 2) :
    ∃ i, α ≤ ∑ t, ‖ft (cutFun (cls τ i) (amp w)) t‖ ^ 2 := by
  by_contra! hh
  have hwp : 0 < mass w := by linarith
  have ht : (∑ i, ∑ t, ‖ft (cutFun (cls τ i) (amp w)) t‖ ^ 2) ≤ ∑ _ : Fin r, α :=
    Finset.sum_le_sum fun i _ ↦ (hh i).le
  rw [cls_total hwp hw0 τ, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at ht
  have h := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) hw
  linarith

end
end FK

namespace FK
noncomputable section
variable {p : ℕ} [Fact p.Prime]
local notation "V" => ZMod p

lemma cut_inner (C : V → Prop) (f : V → ℂ) :
    ((∑ t, ‖ft (cutFun C f) t‖ ^ 2 : ℝ) : ℂ) =
    ∑ t, ft (cutFun C f) t * conj (ft f t) := by
  rw [ft_norm, parseval]
  push_cast
  congr 1
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  unfold cutFun
  split_ifs <;> simp [Complex.mul_conj']

lemma lower_proj (C : V → Prop) (f : V → ℂ) (h : ∑ t, ‖ft f t‖ ^ 2 = 1)
    (H : Finset V) {α : ℝ} (hα : 0 < α) (hC : α ≤ ∑ t, ‖ft (cutFun C f) t‖ ^ 2)
    (hsmall : ∑ t ∈ Hᶜ, ‖ft f t‖ ^ 2 ≤ (α / 2) ^ 2) :
    (α / 2) ^ 2 ≤ ∑ t ∈ H, ‖ft (cutFun C f) t‖ ^ 2 := by
  let F := ft (cutFun C f)
  let A := ft f
  have ht : ∑ t, ‖F t‖ ^ 2 ≤ 1 := by
    rw [← h]
    unfold F
    rw [ft_norm, ft_norm]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ ↦ cut_le C _ x) (by positivity)
  have hs (s : Finset V) : ∑ t ∈ s, ‖F t‖ ^ 2 ≤ 1 :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s)
      (fun _ _ _ ↦ sq_nonneg _)).trans ht
  have hg (s : Finset V) : ∑ t ∈ s, ‖A t‖ ^ 2 ≤ 1 :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s)
      (fun _ _ _ ↦ sq_nonneg _)).trans h.le
  have hcross : α ≤ ∑ t, ‖F t‖ * ‖A t‖ := calc
    _ ≤ (∑ t, ‖F t‖ ^ 2) := hC
    _ = ‖∑ t, F t * conj (A t)‖ := by
      unfold F A
      rw [← cut_inner, Complex.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    _ ≤ _ := by simpa [norm_mul] using norm_sum_le univ (fun t ↦ F t * conj (A t))
  rw [← Finset.sum_add_sum_compl H] at hcross
  have low := Finset.sum_mul_sq_le_sq_mul_sq H (fun t ↦ ‖F t‖) (fun t ↦ ‖A t‖)
  have high := Finset.sum_mul_sq_le_sq_mul_sq Hᶜ (fun t ↦ ‖F t‖) (fun t ↦ ‖A t‖)
  have hhigh : (∑ t ∈ Hᶜ, ‖F t‖ * ‖A t‖) ^ 2 ≤ (α/2)^2 :=
    high.trans ((mul_le_of_le_one_left (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (hs _)).trans
      hsmall)
  have hlow : (∑ t ∈ H, ‖F t‖ * ‖A t‖) ^ 2 ≤ ∑ t ∈ H, ‖F t‖ ^ 2 :=
    low.trans (mul_le_of_le_one_right (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (hg _))
  exact le_trans (pow_le_pow_left₀ (by positivity)
    (show α/2 ≤ ∑ t ∈ H, ‖F t‖ * ‖A t‖ by nlinarith) 2) hlow

lemma small_tail {w v : V → ℝ} (hw : 0 < mass w) {s : ℝ}
    (hd : ∑ x, (w x - v x) ^ 2 ≤ s * mass w)
    (H : Finset V) (hh : ∀ t ∉ H, ft (fun x ↦ (v x : ℂ)) t = 0) :
    ∑ t ∈ Hᶜ, ‖ft (amp w) t‖ ^ 2 ≤ s := by
  let g := fun x ↦ ((w x : ℂ) - v x) / normalizer w
  have he (t : V) (ht : t ∈ Hᶜ) : ft (amp w) t = ft g t := by
    have hx := hh t (Finset.mem_compl.mp ht)
    unfold ft amp g at *
    simp_rw [div_mul_eq_mul_div, ← Finset.sum_div, sub_mul, Finset.sum_sub_distrib]
    rw [hx, sub_zero]
  have hp : (0:ℝ) < p := by exact_mod_cast (Fact.out : Nat.Prime p).pos
  have hn (x : V) : ‖g x‖ ^ 2 = (w x - v x) ^ 2 / ((p : ℝ) * mass w) := by
    unfold g normalizer
    rw [norm_div, div_pow, ← Complex.ofReal_sub, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, Real.sq_sqrt (by positivity)]
  calc
    _ = ∑ t ∈ Hᶜ, ‖ft g t‖ ^ 2 := Finset.sum_congr rfl fun t ht ↦ by rw [he t ht]
    _ ≤ ∑ t, ‖ft g t‖ ^ 2 := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun _ _ _ ↦ sq_nonneg _)
    _ ≤ _ := by
      rw [ft_norm]
      simp_rw [hn, ← Finset.sum_div]
      field_simp
      simpa only [mul_comm s] using hd

end
end FK

namespace FK
noncomputable section
variable {p : ℕ} [Fact p.Prime]
local notation "V" => ZMod p

/-
The box kernel comes from Lynn Hughes' method for Rado's conjecture
(https://github.com/LynnAnalytics/Green21-Palomar). For the modular argument
we realize the two squared factors as a Gram matrix on a fourfold product.
-/
namespace Boxes

variable {I : Type} [Fintype I]

def corr (f : I → V) (t : V) : ℝ :=
  #{ij : I × I | f ij.1 - f ij.2 = t}

lemma nn (f : I → V) (t : V) : 0 ≤ corr f t := by
  unfold corr
  positivity

lemma count (f : I → V) (t : V) :
    corr f t = ∑ i, ∑ j, if f i - f j = t then (1 : ℝ) else 0 := by
  unfold corr
  rw [← Finset.sum_boole, Fintype.sum_prod_type]

def wt (f : I → V) (v : V) : ℝ := ∑ i, if f i = v then 1 else 0

lemma dot (f : I → V) (x y : V) :
    (∑ z : V, wt f (z + x) * wt f (z + y)) = corr f (x - y) := by
  simp_rw [wt, Finset.sum_mul_sum]
  rw [Finset.sum_comm, count]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp_rw [← sub_eq_iff_eq_add, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ _)]
  congr 1
  exact propext (by constructor <;> intro h <;> linear_combination -h)

def tensor {A B : Type} (f : A → ℝ) (g : B → ℝ) (z : A × B) := f z.1 * g z.2

lemma dot_tensor {A B : Type} [Fintype A] [Fintype B] (f g : A → ℝ) (u v : B → ℝ) :
    ∑ z, tensor f u z * tensor g v z = (∑ i, f i * g i) * (∑ j, u j * v j) := by
  rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by unfold tensor; ring

def vec (f : I → V) (x y : V) : (V × V) × (V × V) → ℝ :=
  let X := fun z ↦ wt f (z + x)
  let Y := fun z ↦ wt f (z + y)
  tensor (tensor X X) (tensor Y Y)

lemma dot_vec (f : I → V) (s t x y : V) :
    ∑ z, vec f s t z * vec f x y z = corr f (s - x) ^ 2 * corr f (t - y) ^ 2 := by
  simp only [vec, dot_tensor, dot, pow_two]

lemma peak {A B : Type} [Fintype A] [Fintype B] (f g : A → B → ℝ)
    (h : ∀ i j, ∑ z, f i z * f j z = ∑ z, g i z * g j z) :
    ∑ i, ∑ j, ∑ z, f i z * g j z ≤ ∑ i, ∑ j, ∑ z, f i z * f j z := by
  have hsum (u v : A → B → ℝ) :
      ∑ z, (∑ i, u i z) * (∑ j, v j z) = ∑ i, ∑ j, ∑ z, u i z * v j z := by
    simp_rw [Finset.sum_mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  have he : ∑ z, (∑ i, f i z) * (∑ j, f j z) = ∑ z, (∑ i, g i z) * (∑ j, g j z) := by
    rw [hsum, hsum]
    simp_rw [h]
  rw [← hsum, ← hsum]
  refine le_of_mul_le_mul_left ?_ (by norm_num : (0 : ℝ) < 2)
  rw [Finset.mul_sum, two_mul (∑ z, (∑ i, f i z) * (∑ j, f j z))]
  nth_rw 2 [he]
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun z _ ↦ by nlinarith [sq_nonneg ((∑ i, f i z) - ∑ i, g i z)]

lemma gram (a b : V) (f : I → V) (x y : V) :
    (∑ t, corr f ((a - 1) * t - x) ^ 2 * corr f ((b - 1) * t - y) ^ 2)
      ≤ volume a b (corr f) := by
  let F := fun t : V ↦ vec f ((a - 1) * t) ((b - 1) * t)
  let G := fun t : V ↦ vec f ((a - 1) * t + x) ((b - 1) * t + y)
  have hh : ∀ s t, ∑ z, F s z * F t z = ∑ z, G s z * G t z := by
    intro s t
    simp only [F, G, dot_vec, add_sub_add_right_eq_sub]
  have he := peak F G hh
  simp only [F, G, dot_vec, ← sub_sub, ← mul_sub] at he
  have hsum (w : V → ℝ) : ∑ s, ∑ t, w (s - t) = (Fintype.card V : ℝ) * ∑ t, w t := by
    have hi (s : V) : ∑ t, w (s - t) = ∑ t, w t := Equiv.sum_comp (Equiv.subLeft s) w
    simp_rw [hi]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  apply le_of_mul_le_mul_left _ (show 0 < (Fintype.card V : ℝ) by positivity)
  unfold volume
  rw [← hsum, ← hsum]
  exact he

lemma total (f : I → V) :
    ∑ w, corr f w = (Fintype.card I : ℝ) ^ 2 := by
  simp_rw [count]
  rw [Finset.sum_comm]
  have he (i : I) : ∑ w, ∑ j, (if f i - f j = w then (1 : ℝ) else 0) =
      Fintype.card I := by
    rw [Finset.sum_comm]
    simp
  simp_rw [he]
  simp [pow_two]

lemma volume_upper (a b : V) (ha : a ≠ 1) (f : I → V) :
    volume a b (corr f) ≤ (Fintype.card I : ℝ) ^ 8 := by
  let C := (Fintype.card I : ℝ) ^ 2
  have hc (z : V) : corr f z ≤ C := by
    exact (Finset.single_le_sum (fun w _ ↦ nn f w) (mem_univ z)).trans_eq (total f)
  have hp : ∑ t, corr f ((a - 1) * t) = C :=
    (Equiv.sum_comp (Equiv.mulLeft₀ (a - 1) (sub_ne_zero.mpr ha)) (corr f)).trans (total f)
  calc
    volume a b (corr f) ≤ ∑ t, corr f ((a - 1) * t) * C * C * C := by
      apply Finset.sum_le_sum
      intro t _
      have hq := nn f ((a - 1) * t)
      have hr := nn f ((b - 1) * t)
      rw [pow_two, pow_two, ← mul_assoc]
      gcongr <;> exact hc _
    _ = (Fintype.card I : ℝ) ^ 8 := by
      rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul, hp]
      unfold C
      ring

lemma volume_lower [Nonempty I] (a b : V) (f : I → V) :
    1 ≤ volume a b (corr f) := by
  have hc : 1 ≤ corr f 0 := by
    unfold corr
    let i := Classical.arbitrary I
    exact_mod_cast Finset.one_le_card.mpr ⟨(i, i), mem_filter.mpr ⟨mem_univ _, sub_self _⟩⟩
  refine le_trans ?_ (Finset.single_le_sum (s := univ)
    (f := fun t ↦ corr f ((a - 1) * t) ^ 2 * corr f ((b - 1) * t) ^ 2)
    (fun _ _ ↦ by positivity) (mem_univ (0 : V)))
  simp only [mul_zero]
  exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hc) (one_le_pow₀ hc)

lemma good_scale {M : ℕ} (hM : 0 < M) (v : ℕ → ℝ) (lo : 1 ≤ v 0)
    (hi : ∀ N, v N ≤ ((N + 1 : ℕ) : ℝ) ^ (M * 8)) :
    ∃ N < 128 * M ^ 2, v (N + 1) ≤ 2 * v N := by
  let D := 128 * M ^ 2
  have hbase : D + 1 ≤ 2 ^ (8 + 2 * M) := by
    rw [pow_add, Nat.mul_comm 2 M, pow_mul]
    have hle := Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := M)).le 2
    unfold D
    have hm : 1 ≤ M ^ 2 := Nat.one_le_pow _ _ hM
    omega
  have hlt : (D + 1) ^ (M * 8) < 2 ^ D := calc
    _ ≤ (2 ^ (8 + 2 * M)) ^ (M * 8) := Nat.pow_le_pow_left hbase _
    _ < 2 ^ D := by
      rw [← pow_mul]
      apply Nat.pow_lt_pow_right (by decide)
      unfold D
      nlinarith
  by_contra! h
  have hlow (n : ℕ) (hn : n ≤ D) : (2 : ℝ) ^ n ≤ v n := by
    induction n with
    | zero => simpa using lo
    | succ n ih =>
      rw [pow_succ']
      exact (mul_le_mul_of_nonneg_left (ih (Nat.le_of_succ_le hn))
        (by norm_num : (0 : ℝ) ≤ 2)).trans (h n hn).le
  exact (not_lt_of_ge ((hlow D le_rfl).trans (hi D))) (by exact_mod_cast hlt)

variable {M N : ℕ}

abbrev Box (M N : ℕ) := Fin M → Fin (N + 1)

def word (u : Fin M → V) (N : ℕ) (i : Box M N) : V :=
  ∑ k, ((i k).val : V) * u k

lemma piece (S : V → Prop) (u : V) (hu : u = 0 ∨ S u) (i j : Fin (N + 1)) :
    Short N S ((i.val : V) * u - (j.val : V) * u) := by
  have part (r s : Fin (N + 1)) (h : s ≤ r) :
      Short N S ((r.val : V) * u - (s.val : V) * u) := by
    have hle : s.val ≤ r.val := h
    rw [← sub_mul, ← Nat.cast_sub hle]
    apply Short.widen _ (show r.val - s.val ≤ N by omega)
    refine ⟨fun _ ↦ u, fun _ ↦ hu.imp_right Or.inl, ?_⟩
    simp [nsmul_eq_mul]
  rcases le_total j i with h | h
  · exact part i j h
  · simpa using (part j i h).neg

lemma support (S : V → Prop) (u : Fin M → V) (hu : ∀ i, u i = 0 ∨ S (u i))
    (hN : N ≤ 128 * M ^ 2 + 1) (v : V) (hv : corr (word u N) v ≠ 0) :
    Short (radius M) S v := by
  have hc : 0 < #{ij : Box M N × Box M N | word u N ij.1 - word u N ij.2 = v} := by
    unfold corr at hv
    exact Nat.pos_of_ne_zero (by exact_mod_cast hv)
  obtain ⟨⟨i,j⟩, hi⟩ := Finset.card_pos.mp hc
  obtain ⟨_, rfl⟩ := Finset.mem_filter.mp hi
  unfold word
  rw [← Finset.sum_sub_distrib, radius, Nat.mul_comm]
  apply Short.widen _ (Nat.mul_le_mul_left M hN)
  exact Short.sum (fun k ↦ piece S (u k) (hu k) (i k) (j k))

def bump (d : Fin M → Fin 2) (i : Box M N) : Box M (N + 1) :=
  fun k ↦ ⟨(i k).val + (d k).val, by omega⟩

lemma bump_inj (d : Fin M → Fin 2) : Function.Injective (bump (N := N) d) := by
  intro i j h
  funext k
  exact Fin.ext (Nat.add_right_cancel (congrArg Fin.val (congrFun h k)))

lemma bump_word (u : Fin M → V) (d : Fin M → Fin 2) (i : Box M N) :
    word u (N + 1) (bump d i) = word u N i + ∑ k, ((d k).val : V) * u k := by
  simp [word, bump, add_mul, Finset.sum_add_distrib]

lemma shift (u : Fin M → V) (N : ℕ) (v w : V) (hw : w ∈ cloud u) :
    corr (word u N) v ≤ corr (word u (N + 1)) (v - w) := by
  simp only [cloud, mem_filter, mem_univ, true_and] at hw
  obtain ⟨c, hc, rfl⟩ := hw
  have choose_shift (k : Fin M) : ∃ l r : Fin 2,
      (l.val : V) * u k - (r.val : V) * u k = -(c k) := by
    rcases hc k with h | h | h
    · exact ⟨0, 0, by simp [h]⟩
    · exact ⟨0, 1, by simp [h]⟩
    · exact ⟨1, 0, by simp [h]⟩
  choose l r hlr using choose_shift
  unfold corr
  apply Nat.cast_le.mpr
  apply Finset.card_le_card_of_injOn (fun ij ↦ (bump l ij.1, bump r ij.2))
  · rintro ⟨i,j⟩ hij
    have hij' : word u N i - word u N j = v := (Finset.mem_filter.mp hij).2
    refine Finset.mem_filter.mpr ⟨mem_univ _, ?_⟩
    change word u (N + 1) (bump l i) - word u (N + 1) (bump r j) = _
    rw [bump_word, bump_word, add_sub_add_comm, hij', ← Finset.sum_sub_distrib]
    simp_rw [hlr, Finset.sum_neg_distrib, sub_eq_add_neg]
  · intro x _ y _ he
    exact Prod.ext (bump_inj l (congrArg Prod.fst he)) (bump_inj r (congrArg Prod.snd he))

end Boxes

open Boxes in
theorem kernel_exists (a b : V) (ha : a ≠ 1) {M : ℕ} (hM : 0 < M) (S : V → Prop)
    (u : Fin M → V) (hu : ∀ i, u i = 0 ∨ S (u i)) :
    ∃ J K : V → ℝ, Kernel a b (radius M) S (cloud u) J K := by
  let v := fun n ↦ volume a b (corr (word u n))
  have hi (N : ℕ) : v N ≤ ((N + 1 : ℕ) : ℝ) ^ (M * 8) := by
    refine (volume_upper a b ha (word u N)).trans_eq ?_
    rw [show Fintype.card (Box M N) = (N + 1) ^ M by simp [Box],
      Nat.cast_pow, pow_mul]
  obtain ⟨N, hN, hscale⟩ := good_scale hM v (volume_lower a b (word u 0)) hi
  exact ⟨corr (word u N), corr (word u (N + 1)),
    nn _, nn _, support S u hu (Nat.succ_le_succ hN.le), shift u N,
    lt_of_lt_of_le zero_lt_one (volume_lower a b _), hscale, gram a b _⟩

end
end FK

namespace FK
noncomputable section

/-- Greedily remove one heavy translate. Every other heavy translate either
meets it, or keeps its entire mass for the next round. -/
theorem pack {p B R : ℕ} [Fact p.Prime] {δ : ℝ} (hδ : 0 < δ)
    (S : ZMod p → Prop) (f : ZMod p → ℝ) (hf : ∀ y, 0 ≤ f y)
    (hs : ∑ y, f y < (B : ℝ) * δ) :
    ∃ u : Fin B → ZMod p, ∀ y : ZMod p,
      δ < ∑ z ∈ univ.filter (fun z ↦ Short R S (y - z)), f z →
      ∃ i, Short (R + R) S (y - u i) := by
  let N := fun y : ZMod p ↦ univ.filter (fun z ↦ Short R S (y - z))
  change ∃ u : Fin B → ZMod p, ∀ y, δ < ∑ z ∈ N y, f z → ∃ i, Short (R + R) S (y - u i)
  induction B generalizing f with
  | zero =>
    rw [Nat.cast_zero, zero_mul] at hs
    exact (hs.not_ge (sum_nonneg fun y _ ↦ hf y)).elim
  | succ B ih =>
    by_cases hh : ∃ y, δ < ∑ z ∈ N y, f z
    · obtain ⟨x, hx⟩ := hh
      let g := fun z ↦ if z ∈ N x then 0 else f z
      have hg (z) : 0 ≤ g z := by
        unfold g
        split
        · exact le_rfl
        · exact hf z
      have hsplit : (∑ z, g z) + ∑ z ∈ N x, f z = ∑ z, f z := by
        have hN : ∑ z ∈ N x, f z = ∑ z, if z ∈ N x then f z else 0 := by
          rw [← Finset.sum_filter]
          simp
        rw [hN, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun z _ ↦ ?_
        unfold g
        split <;> simp
      have hsum : ∑ z, g z < (B : ℝ) * δ := by
        rw [Nat.cast_succ, add_mul, one_mul] at hs
        linarith [hδ]
      obtain ⟨u, hu⟩ := ih g hg hsum
      refine ⟨Fin.cons x u, fun y hy ↦ ?_⟩
      by_cases h : ∃ z ∈ N y, z ∈ N x
      · obtain ⟨z, hzy, hzx⟩ := h
        have h₁ : Short R S (y - z) := (mem_filter.mp hzy).2
        have h₂ : Short R S (x - z) := (mem_filter.mp hzx).2
        refine ⟨0, ?_⟩
        rw [Fin.cons_zero, show y - x = y - z + -(x - z) by abel]
        exact h₁.add h₂.neg
      · have he : ∑ z ∈ N y, g z = ∑ z ∈ N y, f z := by
          refine sum_congr rfl fun z hz ↦ ?_
          exact if_neg (fun hzx ↦ h ⟨z, hz, hzx⟩)
        obtain ⟨i, hi⟩ := hu y (he.symm ▸ hy)
        exact ⟨i.succ, by simpa using hi⟩
    · exact ⟨0, fun y hy ↦ (hh ⟨y, hy⟩).elim⟩

end
end FK

namespace FK
noncomputable section
variable {p : ℕ} [Fact p.Prime]
local notation "V" => ZMod p

/-
Spectral detection, inspired by the weighted Fourier argument in Lynn Hughes'
work on Rado's conjecture. To use just two copies per pair, we compare the
pair with the first factor's weighted square mass. Failure of both alternative
translate tests bounds the pair and this mass simultaneously.
-/
namespace Spectrum

def M (K : V → ℝ) (F : V → ℂ) (x : V) : ℝ :=
  ∑ z, K (x - z) ^ 2 * ‖F z‖ ^ 2

def P (K : V → ℝ) (F : V → ℂ) (x : V) : ℝ :=
  ∑ z, K (x - z) * ‖F z‖ ^ 2

def W (K : V → ℝ) (F : V → ℂ) (x : V) (D : V → ℂ) : ℂ :=
  ∑ z, (K (x - z) : ℂ) * F z * conj (D z)

lemma M_nonneg (K : V → ℝ) (F : V → ℂ) (x : V) : 0 ≤ M K F x := by
  unfold M
  positivity

lemma W_self (K : V → ℝ) (F : V → ℂ) (x : V) : W K F x F = (P K F x : ℂ) := by
  simp only [W, P, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_pow,
    mul_assoc, Complex.mul_conj']

lemma W_pair (j t : V) (K : V → ℝ) (F : V → ℂ) :
    pair j t K F = W K F ((j - 1) * t) (fun z ↦ F (z + t)) := by
  unfold pair W
  rw [← Equiv.sum_comp (Equiv.subLeft ((j - 1) * t))]
  apply sum_congr rfl
  intro z _
  simp only [Equiv.subLeft_apply, sub_sub_cancel]
  rw [show j * t - ((j - 1) * t - z) = z + t by ring]

lemma W_diff (K : V → ℝ) (F : V → ℂ) (x : V) (D : V → ℂ) :
    (P K F x : ℂ) - W K F x D = W K F x (fun z ↦ F z - D z) := by
  rw [← W_self]
  simp only [W, map_sub, mul_sub, sum_sub_distrib]
lemma W_bound (K : V → ℝ) (F : V → ℂ) (x : V) (D : V → ℂ) :
    ‖W K F x D‖ ^ 2 ≤ M K F x * ∑ z, ‖D z‖ ^ 2 := by
  have h := norm_sum_le univ (fun z ↦ (K (x - z) : ℂ) * F z * conj (D z))
  apply le_trans (pow_le_pow_left₀ (norm_nonneg _) h 2)
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_conj]
  simpa only [M, mul_pow, sq_abs] using
    sum_mul_sq_le_sq_mul_sq univ (fun z ↦ |K (x - z)| * ‖F z‖) (fun z ↦ ‖D z‖)

lemma W_local {K : V → ℝ} {R : ℕ} {S : V → Prop} (F : V → ℂ) (x t : V)
    (hs : ∀ v, K v ≠ 0 → Short R S v) :
    ‖W K F x (fun z ↦ F (z + t))‖ ^ 2 ≤
      M K F x * ∑ z ∈ univ.filter (fun z ↦ Short R S (x + t - z)), ‖F z‖ ^ 2 := by
  let D := fun z ↦ if Short R S (x - z) then F (z + t) else 0
  have hd : W K F x (fun z ↦ F (z + t)) = W K F x D := by
    apply sum_congr rfl
    intro z _
    by_cases h : K (x - z) = 0
    · simp [h]
    · simp [D, hs _ h]
  have he : ∑ z, ‖D z‖ ^ 2 =
      ∑ z ∈ univ.filter (fun z ↦ Short R S (x + t - z)), ‖F z‖ ^ 2 := by
    rw [sum_filter, ← Equiv.sum_comp (Equiv.addRight t)
      (fun z ↦ if Short R S (x + t - z) then ‖F z‖ ^ 2 else 0)]
    apply sum_congr rfl
    intro z _
    change ‖D z‖ ^ 2 = if Short R S (x + t - (z + t)) then ‖F (z + t)‖ ^ 2 else 0
    rw [add_sub_add_right_eq_sub]
    by_cases hz : Short R S (x - z) <;> simp [D, hz]
  rw [hd, ← he]
  exact W_bound K F x D

lemma basic (j t : V) (K : V → ℝ) (F : V → ℂ) (hF : (∑ z, ‖F z‖ ^ 2) ≤ 1) :
    ‖(P K F ((j - 1) * t) : ℂ)‖ ^ 2 ≤ M K F ((j - 1) * t) ∧
    ‖pair j t K F‖ ^ 2 ≤ M K F ((j - 1) * t) := by
  rw [← W_self, W_pair]
  have ht : ∑ z : V, ‖F (z + t)‖ ^ 2 ≤ 1 :=
    (Equiv.sum_comp (Equiv.addRight t) (fun z ↦ ‖F z‖ ^ 2)).le.trans hF
  exact ⟨(W_bound _ _ _ _).trans (mul_le_of_le_one_right (M_nonneg ..) hF),
         (W_bound _ _ _ _).trans (mul_le_of_le_one_right (M_nonneg ..) ht)⟩

lemma miss {K : V → ℝ} {R : ℕ} {S : V → Prop} (F : V → ℂ) (j t : V)
    (hs : ∀ v, K v ≠ 0 → Short R S v) {δ : ℝ} (h : ¬hits δ R S F j t) :
    ‖(P K F ((j - 1) * t) : ℂ)‖ ^ 2 ≤ M K F ((j - 1) * t) * δ ∧
    ‖pair j t K F‖ ^ 2 ≤ M K F ((j - 1) * t) * δ := by
  rw [← W_self, W_pair]
  have h0 := W_local F ((j - 1) * t) 0 hs
  simp only [add_zero] at h0
  have h1 := W_local F ((j - 1) * t) t hs
  rw [show (j - 1) * t + t = j * t by ring] at h1
  exact ⟨h0.trans (mul_le_mul_of_nonneg_left
      (not_lt.mp fun ht ↦ h ⟨_, Or.inr rfl, ht⟩) (M_nonneg ..)),
    h1.trans (mul_le_mul_of_nonneg_left
      (not_lt.mp fun ht ↦ h ⟨_, Or.inl rfl, ht⟩) (M_nonneg ..))⟩
lemma compare_one {x y : ℂ} {u δ : ℝ} (hu : 0 ≤ u) (hd : 0 ≤ δ)
    (hx : ‖x‖ ^ 2 ≤ u) (hy : ‖y‖ ^ 2 ≤ u) (he : ‖x - y‖ ^ 2 ≤ u * δ ^ 2) :
    ‖x ^ 2 - y ^ 2‖ ≤ 2 * δ * u := by
  rw [sq_sub_sq, norm_mul]
  have hp : ‖x + y‖ ^ 2 ≤ 4 * u := by
    apply le_trans (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le x y) 2)
    nlinarith [sq_nonneg (‖x‖ - ‖y‖)]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow]
  exact (mul_le_mul hp he (sq_nonneg _) (by positivity)).trans_eq (by ring)

lemma close (K : V → ℝ) (F : V → ℂ) (hF : (∑ z, ‖F z‖ ^ 2) ≤ 1)
    {δ : ℝ} (hd : 0 ≤ δ) (t : V) (he : (∑ z : V, ‖F z - F (z + t)‖ ^ 2) ≤ δ ^ 2)
    (j : V) : ‖(P K F ((j - 1) * t) : ℂ) ^ 2 - (pair j t K F) ^ 2‖ ≤
      2 * δ * M K F ((j - 1) * t) := by
  obtain ⟨h1, h2⟩ := basic j t K F hF
  apply compare_one (M_nonneg ..) hd h1 h2
  rw [W_pair, W_diff]
  exact (W_bound _ _ _ _).trans (mul_le_mul_of_nonneg_left he (M_nonneg ..))

lemma compare_two {x y z w : ℂ} {u v δ : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hd : 0 ≤ δ)
    (ha : ‖x‖ ^ 2 ≤ u ∧ ‖y‖ ^ 2 ≤ u) (hb : ‖z‖ ^ 2 ≤ v ∧ ‖w‖ ^ 2 ≤ v)
    (he : (‖x ^ 2 - y ^ 2‖ ≤ 2 * δ * u ∧ ‖z ^ 2 - w ^ 2‖ ≤ 2 * δ * v) ∨
      (‖x‖ ^ 2 ≤ u * δ ∧ ‖y‖ ^ 2 ≤ u * δ) ∨
      (‖z‖ ^ 2 ≤ v * δ ∧ ‖w‖ ^ 2 ≤ v * δ)) :
    ‖x ^ 2 * z ^ 2 - y ^ 2 * w ^ 2‖ ≤ 4 * δ * (u * v) := by
  rcases he with hc | hc | hc
  · rw [show x ^ 2 * z ^ 2 - y ^ 2 * w ^ 2 =
        (x ^ 2 - y ^ 2) * z ^ 2 + y ^ 2 * (z ^ 2 - w ^ 2) by ring]
    apply le_trans (norm_add_le _ _)
    rw [norm_mul, norm_mul, norm_pow z, norm_pow y]
    exact (add_le_add
      (mul_le_mul hc.1 hb.1 (sq_nonneg _) (by positivity))
      (mul_le_mul ha.2 hc.2 (norm_nonneg _) hu)).trans_eq (by ring)
  · apply le_trans (norm_sub_le _ _)
    simp only [norm_mul, norm_pow]
    refine (add_le_add
      (mul_le_mul hc.1 hb.1 (sq_nonneg _) (by positivity))
      (mul_le_mul hc.2 hb.2 (sq_nonneg _) (by positivity))).trans ?_
    nlinarith [show 0 ≤ δ * (u * v) by positivity]
  · apply le_trans (norm_sub_le _ _)
    simp only [norm_mul, norm_pow]
    refine (add_le_add
      (mul_le_mul ha.1 hc.1 (sq_nonneg _) hu)
      (mul_le_mul ha.2 hc.2 (sq_nonneg _) hu)).trans ?_
    nlinarith [show 0 ≤ δ * (u * v) by positivity]

lemma local_compare {a b : V} {R : ℕ} {S : V → Prop} {K : V → ℝ} (F : V → ℂ)
    (hs : ∀ v, K v ≠ 0 → Short R S v) (hF : (∑ z, ‖F z‖ ^ 2) ≤ 1) {δ : ℝ}
    (hd : 0 ≤ δ) (t : V)
    (hn : ¬ (δ ^ 2 < ∑ z : V, ‖F z - F (z + t)‖ ^ 2 ∧
      hits δ R S F a t ∧ hits δ R S F b t)) :
    ‖(P K F ((a - 1) * t) : ℂ) ^ 2 * (P K F ((b - 1) * t) : ℂ) ^ 2 -
      (pair a t K F) ^ 2 * (pair b t K F) ^ 2‖ ≤
        4 * δ * (M K F ((a - 1) * t) * M K F ((b - 1) * t)) := by
  apply compare_two (M_nonneg ..) (M_nonneg ..) hd (basic a t K F hF) (basic b t K F hF)
  by_cases he : (∑ z : V, ‖F z - F (z + t)‖ ^ 2) ≤ δ ^ 2
  · exact Or.inl ⟨close K F hF hd t he a, close K F hF hd t he b⟩
  right
  by_cases ha : hits δ R S F a t
  · exact Or.inr (miss F b t hs (fun hb ↦ hn ⟨lt_of_not_ge he, ha, hb⟩))
  exact Or.inl (miss F a t hs ha)

lemma gram_bound {a b : V} {R : ℕ} {S : V → Prop} {H : Finset V} {J K : V → ℝ}
    (ker : Kernel a b R S H J K) (F : V → ℂ) (hF : (∑ z, ‖F z‖ ^ 2) ≤ 1) :
    ∑ t, M K F ((a - 1) * t) * M K F ((b - 1) * t) ≤ volume a b K := by
  have hv : 0 ≤ volume a b K := by unfold volume; positivity
  calc
    _ ≤ ∑ x, ∑ y, volume a b K * ‖F x‖ ^ 2 * ‖F y‖ ^ 2 := by
      simp_rw [M, sum_mul_sum]
      rw [sum_comm]
      apply sum_le_sum
      intro x _
      rw [sum_comm]
      apply sum_le_sum
      intro y _
      refine le_trans ?_ (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (ker.gram x y) (sq_nonneg ‖F x‖)) (sq_nonneg ‖F y‖))
      simp only [sum_mul]
      exact le_of_eq (sum_congr rfl (fun _ _ ↦ by ring))
    _ = volume a b K * (∑ x, ‖F x‖ ^ 2) * ∑ y, ‖F y‖ ^ 2 := by
      simp_rw [← mul_sum]
      rw [← sum_mul, ← mul_sum]
    _ ≤ volume a b K :=
      (mul_le_of_le_one_right (by positivity) hF).trans (mul_le_of_le_one_right hv hF)

lemma core {a b : V} {R : ℕ} {S : V → Prop} {H : Finset V} {J K : V → ℝ}
    (ker : Kernel a b R S H J K) (F : V → ℂ) {γ : ℝ}
    (hH : γ ≤ ∑ z ∈ H, ‖F z‖ ^ 2) (x : V) :
    γ * J x ≤ P K F x := by
  calc
    _ ≤ (∑ z ∈ H, ‖F z‖ ^ 2) * J x := mul_le_mul_of_nonneg_right hH (ker.lower x)
    _ ≤ ∑ z ∈ H, K (x - z) * ‖F z‖ ^ 2 := by
      rw [sum_mul]
      exact sum_le_sum fun z hz ↦ by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right (ker.shift x z hz) (sq_nonneg _)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun z _ _ ↦
      mul_nonneg (ker.nonneg _) (sq_nonneg _)

lemma core_total {a b : V} {R : ℕ} {S : V → Prop} {H : Finset V} {J K : V → ℝ}
    (ker : Kernel a b R S H J K) (F : V → ℂ)
    {γ : ℝ} (hγ : 0 < γ) (hH : γ ≤ ∑ z ∈ H, ‖F z‖ ^ 2) :
    γ ^ 4 * volume a b J ≤
      ∑ t, P K F ((a - 1) * t) ^ 2 * P K F ((b - 1) * t) ^ 2 := by
  have he (x : V) : (γ * J x) ^ 2 ≤ P K F x ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg hγ.le (ker.lower x)) (core ker F hH x) 2
  unfold volume
  rw [mul_sum]
  apply sum_le_sum
  intro t _
  refine le_trans ?_ (mul_le_mul (he ((a - 1) * t)) (he ((b - 1) * t))
    (sq_nonneg _) (sq_nonneg _))
  exact le_of_eq (by ring)

end Spectrum
open Spectrum in
theorem detection {a b : V} {R : ℕ} {S : V → Prop} {H : Finset V} {J K : V → ℝ}
    (ker : Kernel a b R S H J K) {γ : ℝ} (hγ : 0 < γ) (_h1 : γ ≤ 1)
    (F : V → ℂ) (hF : (∑ z, ‖F z‖ ^ 2) ≤ 1)
    (hH : γ ≤ ∑ z ∈ H, ‖F z‖ ^ 2)
    (hz : (∑ t : V, (pair a t K F) ^ 2 * (pair b t K F) ^ 2) = 0) :
    ∃ t : V, (cutoff γ) ^ 2 < ∑ z : V, ‖F z - F (z + t)‖ ^ 2 ∧
      hits (cutoff γ) R S F a t ∧ hits (cutoff γ) R S F b t := by
  by_contra hn
  have hd : 0 ≤ cutoff γ := by unfold cutoff; positivity
  have hu : (∑ t, P K F ((a - 1) * t) ^ 2 * P K F ((b - 1) * t) ^ 2) ≤
      4 * cutoff γ * volume a b K := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (gram_bound ker F hF) (by positivity
      : 0 ≤ 4 * cutoff γ))
    rw [mul_sum (a := 4 * cutoff γ)]
    refine le_trans (le_abs_self _) ?_
    rw [← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_sum]
    simp only [Complex.ofReal_mul, Complex.ofReal_pow]
    rw [← sub_zero (∑ t : V, (P K F ((a - 1) * t) : ℂ) ^ 2 *
      (P K F ((b - 1) * t) : ℂ) ^ 2), ← hz, ← sum_sub_distrib]
    apply le_trans (norm_sum_le _ _)
    exact sum_le_sum fun t _ ↦ local_compare F ker.support hF hd t
      (fun h ↦ hn ⟨t, h⟩)
  have hbad := (core_total ker F hγ hH).trans (hu.trans
    (mul_le_mul_of_nonneg_left ker.scale (by positivity)))
  unfold cutoff at hbad
  have hv : 0 < γ ^ 4 * volume a b J := mul_pos (pow_pos hγ _) ker.pos
  nlinarith

end
end FK

namespace FK
noncomputable section

namespace Bohr
def bucket (N : ℕ) (x : ℝ) (h : |x| ≤ 1) : Fin (8 * N + 1) := by
  refine ⟨⌊(x + 1) * (4 * N)⌋₊, Nat.lt_succ_of_le ?_⟩
  have hx := (abs_le.mp h).2
  apply le_trans (Nat.floor_mono (show (x + 1) * (4 * (N : ℝ)) ≤ ((8 * N : ℕ) : ℝ) by
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) N]))
  exact (Nat.floor_natCast _).le

lemma bucket_close {N : ℕ} {x y : ℝ} {hx : |x| ≤ 1} {hy : |y| ≤ 1}
    (he : bucket N x hx = bucket N y hy) : |x - y| * N ≤ 1 / 4 := by
  have hq := congrArg Fin.val he
  change ⌊(x + 1) * (4 * N)⌋₊ = ⌊(y + 1) * (4 * N)⌋₊ at hq
  have hx' := Nat.floor_le (mul_nonneg (show 0 ≤ x+1 by linarith [(abs_le.mp hx).1])
    (show (0 : ℝ) ≤ 4 * N by positivity))
  have hy' := Nat.floor_le (mul_nonneg (show 0 ≤ y+1 by linarith [(abs_le.mp hy).1])
    (show (0 : ℝ) ≤ 4 * N by positivity))
  have hx'' := Nat.lt_floor_add_one ((x + 1) * (4 * N))
  have hy'' := Nat.lt_floor_add_one ((y + 1) * (4 * N))
  rw [hq] at hx' hx''
  rw [← abs_of_nonneg (Nat.cast_nonneg (α := ℝ) N), ← abs_mul]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

variable {p : ℕ} [Fact p.Prime]

def mark (N : ℕ) (z : ZMod p) : Fin (8 * N + 1) × Fin (8 * N + 1) :=
  let w := ZMod.stdAddChar z
  have hw : ‖w‖ = 1 := AddChar.norm_apply _ _
  (bucket N w.re ((Complex.abs_re_le_norm _).trans_eq hw),
   bucket N w.im ((Complex.abs_im_le_norm _).trans_eq hw))

lemma unit_diff (x y : ZMod p) :
    ‖(1 : ℂ) - ZMod.stdAddChar (x - y)‖ = ‖ZMod.stdAddChar x - ZMod.stdAddChar y‖ := by
  rw [← mul_one ‖(1 : ℂ) - ZMod.stdAddChar (x - y)‖,
    ← AddChar.norm_apply ZMod.stdAddChar y, ← norm_mul, sub_mul, one_mul, ← AddChar.map_add_eq_mul,
    sub_add_cancel, norm_sub_rev]

lemma norm_neg_char (x : ZMod p) :
    ‖(1 : ℂ) - ZMod.stdAddChar (-x)‖ = ‖(1 : ℂ) - ZMod.stdAddChar x‖ := by
  simpa only [zero_sub, AddChar.map_zero_eq_one] using unit_diff (0 : ZMod p) x

lemma mark_close {N : ℕ} (hn : 0 < N) {x y : ZMod p} (he : mark N x = mark N y) :
    ‖(1 : ℂ) - ZMod.stdAddChar (x - y)‖ ≤ 1 / N := by
  rw [unit_diff, le_div_iff₀ (by positivity : (0 : ℝ) < N)]
  refine le_trans (mul_le_mul_of_nonneg_right (Complex.norm_le_abs_re_add_abs_im _)
    (by positivity)) ?_
  have hr' (z : ZMod p) := (Complex.abs_re_le_norm (ZMod.stdAddChar z)).trans_eq
    (AddChar.norm_apply _ _)
  have hi' (z : ZMod p) := (Complex.abs_im_le_norm (ZMod.stdAddChar z)).trans_eq
    (AddChar.norm_apply _ _)
  have hr := bucket_close (hx := hr' x) (hy := hr' y) (congrArg Prod.fst he)
  have hi := bucket_close (hx := hi' x) (hy := hi' y) (congrArg Prod.snd he)
  rw [Complex.sub_re, Complex.sub_im, add_mul]
  linarith

lemma sum_char {ι : Type} (w : ι → ZMod p) (s : Finset ι) :
    ‖(1 : ℂ) - ZMod.stdAddChar (∑ i ∈ s, w i)‖ ≤
      ∑ i ∈ s, ‖(1 : ℂ) - ZMod.stdAddChar (w i)‖ := by
  induction s using Finset.induction_on with
  | empty => simp [AddChar.map_zero_eq_one]
  | @insert i s hi ih =>
    rw [sum_insert hi, sum_insert hi]
    refine le_trans (norm_sub_le_norm_sub_add_norm_sub _ (ZMod.stdAddChar (w i)) _) ?_
    have hd (z w : ℂ) : z - z * w = z * (1 - w) := by ring
    rw [AddChar.map_add_eq_mul, hd, norm_mul, AddChar.norm_apply, one_mul]
    exact add_le_add (le_refl _) ih

lemma many {ι α : Type} [Fintype ι] [Fintype α] [Nonempty ι] [Nonempty α]
    (f : ι → α) : ∃ x : ι, (Fintype.card ι : ℝ) ≤
      (#{y | f y = f x} : ℝ) * Fintype.card α := by
  let r := (Fintype.card ι : ℝ) / Fintype.card α
  have hi : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
  have ha : 0 < (Fintype.card α : ℝ) := by exact_mod_cast Fintype.card_pos
  obtain ⟨a, ha'⟩ := Fintype.exists_le_card_fiber_of_nsmul_le_card f (b := r)
    (by rw [nsmul_eq_mul, mul_comm, div_mul_cancel₀ _ ha.ne'])
  have hc : 0 < (#{y | f y = a} : ℝ) := lt_of_lt_of_le (div_pos hi ha) ha'
  have hne : 0 < #{y | f y = a} := by exact_mod_cast hc
  obtain ⟨x, hx⟩ := Finset.card_pos.mp hne
  refine ⟨x, ?_⟩
  rw [(mem_filter.mp hx).2]
  exact (div_le_iff₀ ha).mp ha'

end Bohr

/-- Simultaneous control of characters generated by short signed sums.
We partition the real and imaginary parts separately, then take a translate
of a largest fibre of the resulting finite colouring. -/
theorem bohr {p M R T : ℕ} [Fact p.Prime] (hT : 0 < T) (u : Fin M → ZMod p) :
    ∃ X : Finset (ZMod p),
      (p : ℝ) ≤ #X * ((8 * ((R + 1) * T) + 1 : ℕ) : ℝ) ^ (2 * M) ∧
      ∀ x ∈ X, ∀ z, Short R (Set.range u) z →
        ‖(1 : ℂ) - ZMod.stdAddChar (z * x)‖ ≤ 1 / (T : ℝ) := by
  let N := (R + 1) * T
  have hn : 0 < N := Nat.mul_pos (by omega) hT
  let f := fun (x : ZMod p) (i : Fin M) ↦ Bohr.mark N (u i * x)
  obtain ⟨x₀, hc⟩ := Bohr.many f
  let Y := univ.filter (fun y ↦ f y = f x₀)
  refine ⟨Y.image (fun y ↦ y - x₀), ?_, ?_⟩
  · rw [card_image_of_injective _ (fun _ _ he ↦ sub_left_inj.mp he)]
    simpa only [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, ZMod.card,
      Nat.cast_pow, Nat.cast_mul, pow_mul, sq, Y, N] using hc
  intro x hx z hz
  obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
  have he := (mem_filter.mp hy).2
  have hb (i : Fin M) :
      ‖(1 : ℂ) - ZMod.stdAddChar (u i * (y - x₀))‖ ≤ 1 / (N : ℝ) := by
    rw [mul_sub]
    exact Bohr.mark_close hn (congrFun he i)
  obtain ⟨w, hw, rfl⟩ := hz
  rw [sum_mul]
  refine le_trans (Bohr.sum_char (fun i ↦ w i * (y - x₀)) univ) ?_
  refine le_trans (b := ∑ _ : Fin R, 1 / (N : ℝ)) ?_ ?_
  · apply sum_le_sum
    intro i _
    rcases hw i with h | ⟨j, h⟩ | ⟨j, h⟩
    · simp [h, AddChar.map_zero_eq_one]
    · rw [← h]
      exact hb j
    · rw [← Bohr.norm_neg_char, ← neg_mul, ← h]
      exact hb j
  · rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_div_assoc,
        mul_one, div_le_div_iff₀ (by positivity : (0 : ℝ) < N) (by positivity)]
    unfold N
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) T]
end
end FK

namespace FK
noncomputable section

/-
An elementary cubical covering lemma. Work on a periodic grid, with values
in the field of two elements. A face is specified by its bottom corner
and the set of coordinates in which it varies. The coboundary sums its
codimension-one faces. A corrected sign change is the ordinary sign change
plus the indicator of an edge crossing the seam of the torus. Products of
these corrected changes differ from the seam indicator by a coboundary.
Summing over the grid gives 1, so one cube exhibits every sign change.

This is a discrete Poincaré–Miranda argument with the cubical cup product.
-/

namespace Torus

abbrev Bit := ZMod 2
abbrev Grid (ι : Type) (n : ℕ) := ι → ZMod n
abbrev Form (ι : Type) (n : ℕ) := Grid ι n → Finset ι → Bit

variable {ι : Type} {n : ℕ}

def step (i : ι) : Grid ι n := Pi.single i 1

def d (w : Form ι n) : Form ι n := fun x S ↦
  ∑ i ∈ S, (w (x + step i) (S.erase i) + w x (S.erase i))

lemma twice (w : Form ι n) (x : Grid ι n) (S : Finset ι) : d (d w) x S = 0 := by
  let F := fun ij : ι × ι ↦
    let s := (S.erase ij.1).erase ij.2
    if ij.2 = ij.1 then (0 : Bit) else
      (w (x + step ij.1 + step ij.2) s + w (x + step ij.1) s) +
      (w (x + step ij.2) s + w x s)
  have heq : d (d w) x S = ∑ ij ∈ S ×ˢ S, F ij := by
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    unfold d
    rw [← Finset.sum_add_distrib, ← Finset.sum_erase (a := i) S
      (f := fun j ↦ F (i, j)) (by simp [F])]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    simp [F, (Finset.mem_erase.mp hj).1]
  rw [heq]
  refine Finset.sum_involution (fun ij _ ↦ ij.swap) ?_ ?_ ?_ ?_
  · rintro ⟨i, j⟩ _
    have h : F (i, j) = F (j, i) := by
      by_cases h : i = j
      · subst i; rfl
      simp only [F, if_neg h, if_neg (Ne.symm h)]
      rw [Finset.erase_right_comm (a := i), add_right_comm x (step i)]
      ring
    change F (i, j) + F (j, i) = 0
    rw [h, CharTwo.add_self_eq_zero]
  · rintro ⟨i, j⟩ _ hn he
    obtain rfl : j = i := congrArg Prod.fst he
    exact hn (by simp [F])
  · rintro ⟨i, j⟩ h
    simpa [and_comm] using h
  · intros; rfl

lemma vanishes [Fintype ι] [NeZero n] (w : Form ι n) (S : Finset ι) :
    ∑ x, d w x S = 0 := by
  unfold d
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [Finset.sum_add_distrib]
  have h : ∑ x, w (x + step i) (S.erase i) = ∑ x, w x (S.erase i) :=
    Equiv.sum_comp (Equiv.addRight (step i)) (fun y ↦ w y (S.erase i))
  rw [h, CharTwo.add_self_eq_zero]

def seam (i : ι) (w : Form ι n) : Form ι n := fun x S ↦
  if i ∈ S ∧ x i = -1 then w (x + step i) (S.erase i) else 0

lemma d_seam (i : ι) (w : Form ι n) (x : Grid ι n) (S : Finset ι) :
    d (seam i w) x S = seam i (d w) x S := by
  have hi : ∀ j, j ≠ i → (x + step j : Grid ι n) i = x i := fun j hj ↦ by
    simp [step, Pi.single_eq_of_ne (Ne.symm hj)]
  unfold d seam
  rw [← Finset.sum_erase (a := i) S (by simp)]
  by_cases h : i ∈ S ∧ x i = -1
  · rw [if_pos h]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hji := (Finset.mem_erase.mp hj).1
    have hj' : i ∈ S.erase j := Finset.mem_erase.mpr ⟨Ne.symm hji, h.1⟩
    simp only [hi j hji, if_pos (And.intro hj' h.2)]
    rw [Finset.erase_right_comm, add_right_comm]
  rw [if_neg h]
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  have hj' : ¬(i ∈ S.erase j ∧ x i = -1) :=
    fun ht ↦ h ⟨(Finset.mem_erase.mp ht.1).2, ht.2⟩
  rw [hi j (Finset.mem_erase.mp hj).1, if_neg hj', if_neg hj', add_zero]

def top (T : Finset ι) : Form ι n := fun x S ↦
  if S = T ∧ ∀ i ∈ T, x i = -1 then 1 else 0

lemma top_closed (T : Finset ι) (x : Grid ι n) (S : Finset ι) :
    d (top T) x S = 0 := by
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  by_cases he : S.erase i = T
  · subst T
    have hh : (∀ j ∈ S.erase i, (x + step i : Grid ι n) j = -1) ↔ (∀ j ∈ S.erase i, x j = -1) := by
      refine forall_congr' fun j ↦ forall_congr' fun hj ↦ ?_
      simp [step, Pi.single_eq_of_ne (Finset.mem_erase.mp hj).1]
    simp only [top, hh, CharTwo.add_self_eq_zero]
  simp [top, he]

lemma seam_top {i : ι} {T : Finset ι} (hi : i ∉ T) (x : Grid ι n) (S : Finset ι) :
    seam i (top T) x S = top (insert i T) x S := by
  unfold seam top
  by_cases hs : S = insert i T
  · subst S
    have hh : (∀ j ∈ T, (x + step i : Grid ι n) j = -1) ↔ (∀ j ∈ T, x j = -1) := by
      refine forall_congr' fun j ↦ forall_congr' fun hj ↦ ?_
      have hji : j ≠ i := fun eq ↦ hi (eq ▸ hj)
      simp [step, Pi.single_eq_of_ne hji]
    simp only [Finset.erase_insert hi, hh, ite_and]
    simp [ite_and]
  rw [if_neg (by tauto : ¬ (S = insert i T ∧ ∀ j ∈ insert i T, x j = -1))]
  split_ifs with h h'
  · exact (hs (by rw [← h'.1, Finset.insert_erase h.1])).elim
  all_goals rfl

def dif (f : Grid ι n → Bit) (i : ι) (x : Grid ι n) (j : ι) : Bit :=
  f (x + step j) + f x + if j = i ∧ x i = -1 then 1 else 0

def grow (f : Grid ι n → Bit) (i : ι) (T : Finset ι) (w : Form ι n) : Form ι n :=
  fun x S ↦ seam i w x S + f x * (top T x S + d w x S)

lemma extend {i : ι} {T : Finset ι} (hi : i ∉ T) (f : Grid ι n → Bit)
    (w : Form ι n) (x : Grid ι n) (S : Finset ι) :
    top (insert i T) x S + d (grow f i T w) x S =
    ∑ j ∈ S, dif f i x j * (top T (x + step j) (S.erase j) +
      d w (x + step j) (S.erase j)) := by
  let h : Form ι n := fun y U ↦ top T y U + d w y U
  let p : Form ι n := fun y U ↦ f y * h y U
  have hclosed : d h x S = 0 := by
    rw [show d h x S = d (top T) x S + d (d w) x S by
      unfold d h
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ add_add_add_comm ..,
      top_closed, twice, add_zero]
  have hseam : seam i h x S = top (insert i T) x S + d (seam i w) x S := by
    rw [← seam_top hi, d_seam]
    simp only [seam, h]
    split <;> simp
  have hplus : d (grow f i T w) x S = d (seam i w) x S + d p x S := by
    unfold d
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ add_add_add_comm .. 
  have hprod :
      d p x S = ∑ j ∈ S, (f (x + step j) + f x) * h (x + step j) (S.erase j) := by
    calc
      d p x S = d p x S + f x * d h x S := by simp [hclosed]
      _ = _ := by
        unfold d
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        unfold p
        rw [mul_add (f x) (h (x + step j) (S.erase j)), add_mul (f (x + step j)) (f x),
          add_add_add_comm, CharTwo.add_self_eq_zero, add_zero]
  have hsum : seam i h x S = ∑ j ∈ S,
      (if j = i ∧ x i = -1 then 1 else 0) * h (x + step j) (S.erase j) := by
    simp only [ite_and, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', seam]
  rw [hplus, ← add_assoc, ← hseam, hprod, hsum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [add_comm, ← add_mul]
  rfl

def edge (x : Grid ι n) (S : Finset ι) (z : Grid ι n) (j : ι) : Prop :=
  j ∈ S ∧ z j = x j ∧ ∀ k, z k = x k ∨ k ∈ S ∧ z k = x k + 1

lemma edge_up {x z : Grid ι n} {S : Finset ι} {i j : ι} (hi : i ∈ S)
    (h : edge (x + step i) (S.erase i) z j) : edge x S z j := by
  obtain ⟨hj, hej, hz⟩ := h
  refine ⟨(Finset.mem_erase.mp hj).2, ?_, fun k ↦ ?_⟩
  · simpa [step, Pi.single_eq_of_ne (Finset.mem_erase.mp hj).1] using hej
  rcases hz k with he | ⟨hk, he⟩
  · by_cases hk : k = i
    · subst k
      exact Or.inr ⟨hi, by simpa [step] using he⟩
    exact Or.inl (by simpa [step, Pi.single_eq_of_ne hk] using he)
  · exact Or.inr ⟨(Finset.mem_erase.mp hk).2,
      by simpa [step, Pi.single_eq_of_ne (Finset.mem_erase.mp hk).1] using he⟩

lemma witness (f : ι → Grid ι n → Bit) (T : Finset ι) :
    ∃ w : Form ι n, ∀ x S, top T x S + d w x S ≠ 0 →
      ∀ i ∈ T, ∃ z j, edge x S z j ∧ dif (f i) i z j ≠ 0 := by
  induction T using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert i T hi ih =>
    obtain ⟨w, hw⟩ := ih
    refine ⟨grow (f i) i T w, ?_⟩
    intro x S hx k hk
    rw [extend hi] at hx
    obtain ⟨j, hj, hj'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
    obtain ⟨hchange, hprev⟩ := mul_ne_zero_iff.mp hj'
    rcases Finset.mem_insert.mp hk with rfl | hk
    · exact ⟨x, j, ⟨hj, rfl, fun _ ↦ Or.inl rfl⟩, hchange⟩
    obtain ⟨z, l, he, hd⟩ := hw _ _ hprev k hk
    exact ⟨z, l, edge_up hj he, hd⟩

lemma changes [Fintype ι] [NeZero n] (f : ι → Grid ι n → Bit) :
    ∃ x, ∀ i, ∃ z j, edge x univ z j ∧ dif (f i) i z j ≠ 0 := by
  obtain ⟨w, hw⟩ := witness f univ
  have hs : ∑ x : Grid ι n, (top univ x univ + d w x univ) = 1 := by
    rw [Finset.sum_add_distrib, vanishes, add_zero]
    rw [Finset.sum_eq_single (fun _ ↦ (-1 : ZMod n))]
    · simp [top]
    · intro x _ hx
      exact if_neg fun h ↦ hx (funext fun j ↦ h.2 j (mem_univ _))
    · simp
  obtain ⟨x, _, hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero (ne_zero_of_eq_one hs)
  exact ⟨x, fun i ↦ hw _ _ hx i (mem_univ _)⟩

def adjacent (x y : Grid ι n) : Prop := ∀ i, y i = x i ∨ y i = x i + 1

lemma crossing [Fintype ι] [NeZero n] (f : ι → Grid ι n → Bit)
    (h0 : ∀ i y, y i = 0 → f i y = 0)
    (h1 : ∀ i y, y i = -1 → f i y = 1) :
    ∃ x : Grid ι n, (∀ i, x i ≠ -1) ∧ ∀ i, ∃ y z,
      adjacent x y ∧ adjacent x z ∧ f i y ≠ f i z := by
  obtain ⟨x, hx⟩ := changes f
  have hlast (i : ι) : x i ≠ -1 := by
    intro ht
    obtain ⟨z, j, hz, hd⟩ := hx i
    apply hd
    unfold dif
    by_cases hj : j = i
    · subst j
      have he := hz.2.1.trans ht
      have hw : (z + step i : Grid ι n) i = 0 := by simp [step, he]
      rw [h0 i _ hw, h1 i _ he, if_pos ⟨rfl, he⟩, zero_add, CharTwo.add_self_eq_zero]
    have hstep : (z + step j : Grid ι n) i = z i := by
      simp [step, Pi.single_eq_of_ne (Ne.symm hj)]
    rw [if_neg (fun h ↦ hj h.1), add_zero]
    rcases hz.2.2 i with he | ⟨_, he⟩
    · rw [h1 i _ (hstep.trans (he.trans ht)), h1 i _ (he.trans ht), CharTwo.add_self_eq_zero]
    · have he' : z i = 0 := by rw [he, ht, neg_add_cancel]
      rw [h0 i _ (hstep.trans he'), h0 i _ he', zero_add]
  refine ⟨x, hlast, fun i ↦ ?_⟩
  obtain ⟨z, j, hz, hd⟩ := hx i
  have he : adjacent x z := fun k ↦ (hz.2.2 k).imp_right And.right
  refine ⟨z, z + step j, he, ?_, ?_⟩
  · intro k
    by_cases h : k = j
    · subst k
      exact Or.inr (by simp [step, hz.2.1])
    simpa [step, Pi.single_eq_of_ne h] using he k
  · intro eq
    have hn : ¬ (j = i ∧ z i = -1) := by
      rintro ⟨rfl, hh⟩
      exact hlast j (hz.2.1.symm.trans hh)
    apply hd
    rw [dif, if_neg hn, eq, CharTwo.add_self_eq_zero, add_zero]


def scale (N : ℕ) (x : Grid ι (N + 2)) : ι → ℝ := fun i ↦ (x i).val / (N + 1 : ℝ)

lemma in_cube {N : ℕ} (x : Grid ι (N + 2)) :
    scale N x ∈ Set.Icc (0 : ι → ℝ) 1 := by
  constructor
  · intro i
    change 0 ≤ (x i).val / (N + 1 : ℝ)
    positivity
  · intro i
    change (x i).val / (N + 1 : ℝ) ≤ 1
    rw [div_le_iff₀ (by positivity), one_mul]
    exact_mod_cast Nat.le_of_lt_succ (ZMod.val_lt (x i))

variable [Fintype ι]

lemma small {N : ℕ} {x y : Grid ι (N + 2)} (hl : ∀ i, x i ≠ -1)
    (hxy : adjacent x y) :
    scale N x ≤ scale N y ∧ dist (scale N y) (scale N x) ≤ 1 / (N + 1 : ℝ) := by
  have h (i : ι) : scale N y i = scale N x i ∨
      scale N y i = scale N x i + 1 / (N + 1 : ℝ) := by
    unfold scale
    rcases hxy i with he|he
    · exact Or.inl (congrArg (fun a : ZMod (N + 2) ↦ (a.val : ℝ) / (N + 1)) he)
    right
    have he' : (x i).val ≠ N + 1 :=
      fun hh ↦ hl i (ZMod.val_injective _ (hh.trans (ZMod.val_neg_one (N + 1)).symm))
    have hv : (1 : ZMod (N + 2)).val = 1 := ZMod.val_one'' (by omega)
    have hlim := ZMod.val_lt (x i)
    rw [he, ZMod.val_add_of_lt (by omega), hv, Nat.cast_add, Nat.cast_one, add_div]
  have hp : 0 < 1 / (N + 1 : ℝ) := by positivity
  constructor
  · intro i
    rcases h i with hi|hi <;> linarith
  rw [dist_pi_le_iff hp.le]
  intro i
  rw [Real.dist_eq, abs_le]
  rcases h i with hi|hi <;> constructor <;> linarith

/-- Simultaneous change yields a point of the relevant faces of the cover.
For each label, a zero means either that the corresponding coordinate is
zero or that the cover set contains a small ball at the grid vertex.
A one is forced at the opposite boundary. -/
lemma cube_cover (D : (ι → ℝ) → ι → Prop) (ho : ∀ i, IsOpen {x | D x i})
    (hc : ∀ x ∈ Set.Icc (0 : ι → ℝ) 1, ∃ i, D x i) :
    ∃ x ∈ Set.Icc (0 : ι → ℝ) 1, 1 / 2 ≤ ∑ i, x i ∧ ∀ i, 0 < x i → D x i := by
  obtain ⟨δ, hδ, hcov⟩ := lebesgue_number_lemma_of_metric
    (isCompact_Icc (a := (0 : ι → ℝ)) (b := 1)) ho
    (fun x hx ↦ Set.mem_iUnion.mpr (hc x hx))
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt (lt_min (half_pos hδ) (by norm_num : (0 : ℝ) < 1 / 2))
  obtain ⟨hNδ, hN2⟩ := lt_min_iff.mp hN
  let useful := fun (i : ι) (z : Grid ι (N + 2)) ↦
    Metric.ball (scale N z) (δ / 2) ⊆ {x | D x i}
  let f := fun (i : ι) (z : Grid ι (N + 2)) ↦
    if z i = -1 then (1 : Bit) else if z i = 0 ∨ useful i z then 0 else 1
  have hz : ∀ i z, z i = 0 → f i z = 0 := by
    intro i z hi
    have hn : z i ≠ -1 := by
      intro he
      have he' := congrArg ZMod.val (hi.symm.trans he)
      simp [ZMod.val_neg_one] at he'
    unfold f
    rw [if_neg hn, if_pos (Or.inl hi)]
  have ho' : ∀ i z, z i = -1 → f i z = 1 := fun i z hi ↦ by simp [f, hi]
  obtain ⟨x, hl, hchange⟩ := crossing f hz ho'
  obtain ⟨i, hi⟩ := hcov (scale N x) (in_cube x)
  have hlarge : ∃ z, adjacent x z ∧ z i = -1 := by
    have hgood : ∀ z, adjacent x z → z i ≠ -1 → f i z = 0 := by
      intro z hz hlast
      have hball : useful i z := by
        intro y hy
        apply hi
        have hdist := lt_of_le_of_lt (small hl hz).2 hNδ
        exact Metric.mem_ball.mpr (lt_of_le_of_lt (dist_triangle _ (scale N z) _)
          (by linarith [Metric.mem_ball.mp hy]))
      simp [f, hlast, hball]
    obtain ⟨y, z, hy, hz', hne⟩ := hchange i
    by_cases h1 : y i = -1
    · exact ⟨y, hy, h1⟩
    by_cases h2 : z i = -1
    · exact ⟨z, hz', h2⟩
    exact (hne ((hgood y hy h1).trans (hgood z hz' h2).symm)).elim
  refine ⟨scale N x, in_cube x, ?_, ?_⟩
  · obtain ⟨z, hz', hzi⟩ := hlarge
    have hzip : scale N z i = 1 := by
      simp [scale, hzi, ZMod.val_neg_one]
      positivity
    have hs : dist (scale N z i) (scale N x i) ≤ 1 / (N + 1 : ℝ) :=
      (dist_pi_le_iff (by positivity)).mp (small hl hz').2 i
    rw [Real.dist_eq, hzip, abs_le] at hs
    refine le_trans ?_ (Finset.single_le_sum (f := scale N x) (fun j _ ↦ (in_cube x).1 j)
      (Finset.mem_univ i))
    linarith
  intro j hj
  have hbad : ∀ z, adjacent x z → ¬ D (scale N x) j → f j z = 1 := by
    intro z hz' hnot
    have hnz : z j ≠ 0 := by
      have hpos := lt_of_lt_of_le hj ((small hl hz').1 j)
      intro he
      simp [scale, he] at hpos
    have hmiss : ¬ useful j z := by
      intro h
      apply hnot
      apply h
      rw [Metric.mem_ball, dist_comm]
      exact lt_of_le_of_lt (small hl hz').2 hNδ
    simp [f, hnz, hmiss]
  by_contra hnot
  obtain ⟨y, z, hy, hz', hne⟩ := hchange j
  exact hne ((hbad y hy hnot).trans (hbad z hz' hnot).symm)

end Torus

theorem pick {ι : Type} [Fintype ι] [Nonempty ι] (D : (ι → ℝ) → ι → Prop)
    (ho : ∀ i, IsOpen {x | D x i})
    (hc : ∀ x ∈ stdSimplex ℝ ι, ∃ i, D x i) :
    ∃ x ∈ stdSimplex ℝ ι, ∀ i, 0 < x i → D x i := by
  let s := fun x : ι → ℝ ↦ ∑ i, x i
  let p := fun (x : ι → ℝ) (i : ι) ↦ x i / max (1 / 2) (s x)
  have hs : Continuous s := by unfold s; fun_prop
  have hp : Continuous p := by
    unfold p
    have hpos : ∀ x, max (1 / 2) (s x) ≠ 0 :=
      fun x ↦ ne_of_gt (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) (le_max_left _ _))
    fun_prop (disch := exact hpos _)
  have hm (x : ι → ℝ) (hx : x ∈ Set.Icc (0 : ι → ℝ) 1) (h : 1 / 2 ≤ s x) :
      p x ∈ stdSimplex ℝ ι := by
    have hpos : 0 < s x := by linarith
    constructor
    · intro i
      exact div_nonneg (hx.1 i) (le_trans hpos.le (le_max_right _ _))
    · unfold p
      rw [← Finset.sum_div, max_eq_right h]
      exact div_self hpos.ne'
  let U := fun x i ↦ s x < 1 / 2 ∨ D (p x) i
  have hu : ∀ i, IsOpen {x | U x i} :=
    fun i ↦ (isOpen_lt hs continuous_const).union ((ho i).preimage hp)
  have hc' : ∀ x ∈ Set.Icc (0 : ι → ℝ) 1, ∃ i, U x i := by
    intro x hx
    rcases lt_or_ge (s x) (1 / 2) with h | h
    · exact ⟨Classical.arbitrary ι, Or.inl h⟩
    obtain ⟨i, hi⟩ := hc (p x) (hm x hx h)
    exact ⟨i, Or.inr hi⟩
  obtain ⟨x, hx, h, hd⟩ := Torus.cube_cover U hu hc'
  refine ⟨p x, hm x hx h, fun i hi ↦ ?_⟩
  have hpos : 0 < x i := by
    by_contra! hneg
    have hzero := le_antisymm hneg (hx.1 i)
    simp [p, hzero] at hi
  exact (hd i hpos).resolve_left (not_lt.mpr h)

end
end FK

namespace FK
noncomputable section
variable {p : ℕ} [Fact p.Prime] {r : ℕ}
local notation "V" => ZMod p

def signal (τ : V → Fin r) (L : ℕ) (P : V → ℝ) (i : Fin r) :=
  ft (cutFun (cls τ i) (amp (weight P L)))

def flagged (a b : V) (τ : V → Fin r) (L N : ℕ) (δ : ℝ) (P : V → ℝ) (t : V) : Prop :=
  δ ^ 2 < energy (weight P L) t ∧
  ∃ i, hits δ (radius (length L)) (heavy N P) (signal τ L P i) a t ∧
       hits δ (radius (length L)) (heavy N P) (signal τ L P i) b t

lemma continuousWeight (L : ℕ) (x : V) : Continuous (fun P : V → ℝ ↦ weight P L x) := by
  unfold weight phase
  fun_prop

lemma continuousAmp (L : ℕ) (x : V) : Continuous (fun P : V → ℝ ↦ amp (weight P L) x) := by
  have hw := continuousWeight (p := p) L
  have hn : Continuous (fun P : V → ℝ ↦ normalizer (weight P L)) := by
    unfold normalizer mass
    fun_prop
  unfold amp
  apply Continuous.div (by fun_prop) (by fun_prop)
  intro P
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : Nat.Prime p).pos
  have h : 0 < normalizer (weight P L) := Real.sqrt_pos.mpr (mul_pos hp (mass_positive P L))
  exact Complex.ofReal_ne_zero.mpr h.ne'

lemma continuousEnergy (L : ℕ) (t : V) :
    Continuous (fun P : V → ℝ ↦ energy (weight P L) t) := by
  have hf (s : V) : Continuous (fun P : V → ℝ ↦ ft (amp (weight P L)) s) := by
    unfold ft
    exact continuous_finsetSum _ fun x _ ↦ (continuousAmp L x).mul continuous_const
  unfold energy
  exact continuous_finsetSum _ fun z _ ↦ ((hf z).sub (hf _)).norm.pow _

lemma continuousSignal (τ : V → Fin r) (L : ℕ) (i : Fin r) (t : V) :
    Continuous (fun P : V → ℝ ↦ signal τ L P i t) := by
  unfold signal ft
  apply continuous_finsetSum
  intro x _
  apply Continuous.mul _ continuous_const
  by_cases hx : cls τ i x
  · simpa only [cutFun, if_pos hx] using continuousAmp L x
  · simp only [cutFun, if_neg hx]
    exact continuous_const

lemma stable_hits {P : V → ℝ} {L N R : ℕ} {τ : V → Fin r} {i : Fin r}
    {δ : ℝ} {a t : V} (h : hits δ R (heavy N P) (signal τ L P i) a t) :
    ∀ᶠ Q in 𝓝 P, hits δ R (heavy N Q) (signal τ L Q i) a t := by
  have hs : ∀ᶠ Q in 𝓝 P, ∀ x, heavy N P x → heavy N Q x := by
    rw [eventually_all]
    intro x
    by_cases hx : heavy N P x
    · have hc : Continuous (fun Q : V → ℝ ↦ (N : ℝ) * Q x) := by fun_prop
      exact (hc.continuousAt.eventually (lt_mem_nhds hx)).mono fun _ h _ ↦ h
    · exact Eventually.of_forall fun _ h ↦ (hx h).elim
  obtain ⟨y, hy, hm⟩ := h
  let T := fun Q ↦ Finset.univ.filter (fun z ↦ Short R (heavy N Q) (y - z))
  have hc : Continuous (fun Q ↦ ∑ z ∈ T P, ‖signal τ L Q i z‖ ^ 2) :=
    continuous_finsetSum _ fun z _ ↦ (continuousSignal τ L i z).norm.pow _
  filter_upwards [hs, hc.continuousAt.eventually (lt_mem_nhds hm)] with Q hQ hh
  refine ⟨y, hy, lt_of_lt_of_le hh ?_⟩
  apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ ↦ sq_nonneg _)
  intro z hz
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hz).2.mono hQ⟩

lemma flagged_open (a b : V) (τ : V → Fin r) (L N : ℕ) (δ : ℝ) (t : V) :
    IsOpen {P | flagged a b τ L N δ P t} := by
  rw [isOpen_iff_mem_nhds]
  rintro P ⟨he, i, ha, hb⟩
  filter_upwards [(continuousEnergy L t).continuousAt.eventually (lt_mem_nhds he),
    stable_hits ha, stable_hits hb] with Q hQ ha' hb'
  exact ⟨hQ, i, ha', hb'⟩
end
end FK

namespace FK
noncomputable section
variable {p : ℕ} [Fact p.Prime] {r : ℕ}
local notation "V" => ZMod p

def avoidsAll (a b : V) (τ : V → Fin r) :=
  ∀ i, ∀ y : Fin 8 → V, (∀ j, cls τ i (y j)) → ∑ j, coeff a b j * y j ≠ 0

lemma avoidsClass {a b : V} {τ : V → Fin r} (h : avoidsAll a b τ)
    (i : Fin r) (f : V → ℂ) : avoids a b (cutFun (cls τ i) f) := by
  intro y hy
  apply h i y
  intro j
  by_contra hn
  exact hy j (if_neg hn)

lemma flags_cover {a b : V} {τ : V → Fin r} (ha : a ≠ 1) (h : avoidsAll a b τ)
    {L N : ℕ} (hL : 0 < L) (hN : 0 < N)
    (hN' : (length L : ℝ) ^ 2 * (N : ℝ)⁻¹ ≤ (1 / 2 : ℝ) ^ (2 * length L) / L)
    (hp : 2 ≤ (p : ℝ) * (1 / 2 : ℝ) ^ (2 * length L))
    {α : ℝ} (hα : 0 < α) (hα' : α ≤ 1) (hr : (r : ℝ) * α < 1/2)
    (hL' : 10 / (L : ℝ) ≤ (α/2)^2)
    (P : V → ℝ) (hP : P ∈ stdSimplex ℝ V) :
    ∃ t, flagged a b τ L N (cutoff ((α/2)^2)) P t := by
  let w := weight P L
  have hw : 0 < mass w := mass_positive _ _
  obtain ⟨i, hi⟩ := large_class (hp.trans (weight_lower hL hP)) (weight_zero _ _) τ hr
  obtain ⟨u, hu⟩ := sample_error hP hL hN hN'
  let v := fun i ↦ trim N P (u i)
  have hv (j) : v j = 0 ∨ heavy N P (v j) := by
    unfold v trim
    split_ifs with ht
    · exact Or.inr ht
    · exact Or.inl rfl
  obtain ⟨J, K, hK⟩ := kernel_exists a b ha (pow_pos hL 3) (heavy N P) v hv
  have hu' : ∑ x, (w x - prodWeight L N P u x) ^ 2 ≤ (α / 2) ^ 2 * mass w :=
    hu.trans (by rw [mul_div_right_comm]; exact mul_le_mul_of_nonneg_right hL' hw.le)
  have hh := small_tail hw hu' (cloud v) (cloud_support L N P u)
  have hmass := lower_proj (cls τ i) (amp w) (ft_amp hw) _ hα hi hh
  have hc : (α / 2) ^ 2 ≤ 1 := by nlinarith
  obtain ⟨t, ht, h1, h2⟩ := detection hK (by positivity) hc _ (cls_norm hw (cls τ i))
    hmass ((avoidsClass h i (amp w)).zero K)
  exact ⟨t, ht.trans_le (cls_energy w t (cls τ i)), i, h1, h2⟩

lemma fixed_flags {a b : V} {τ : V → Fin r} (ha : a ≠ 1) (h : avoidsAll a b τ)
    {L N : ℕ} (hL : 0 < L) (hN : 0 < N)
    (hN' : (length L : ℝ) ^ 2 * (N : ℝ)⁻¹ ≤ (1 / 2 : ℝ) ^ (2 * length L) / L)
    (hp : 2 ≤ (p : ℝ) * (1 / 2 : ℝ) ^ (2 * length L))
    {α : ℝ} (hα : 0 < α) (hα' : α ≤ 1) (hr : (r : ℝ) * α < 1/2)
    (hL' : 10 / (L : ℝ) ≤ (α/2)^2) :
    ∃ P ∈ stdSimplex ℝ V, ∀ t, 0 < P t → flagged a b τ L N (cutoff ((α/2)^2)) P t :=
  pick _ (flagged_open a b τ L N _) (flags_cover ha h hL hN hN' hp hα hα' hr hL')

end
end FK

namespace FK
noncomputable section
variable {p : ℕ} [Fact p.Prime] {r L N B R : ℕ}
local notation "V" => ZMod p

def compactRad (L : ℕ) := radius (length L) + radius (length L) + 2
def finalRad (B L : ℕ) := compactRad L * spanRad B (compactRad L)
def finalSize (B : ℕ) := 2 * (nGen B + B)

lemma safe.a_ne_zero {T : Type} [Ring T] {a b : T} (hs : safe a b) : a ≠ 0 := by
  rintro rfl
  simpa using hs {1} (by simp [coeff])

lemma heavy_list {P : V → ℝ} (hP : P ∈ stdSimplex ℝ V) (N : ℕ) :
    ∃ u : Fin N → V, (∀ i, u i = 0 ∨ heavy N P (u i)) ∧
      ∀ t, heavy N P t → ∃ i, u i = t := by
  let H := Finset.univ.filter (heavy N P)
  have hn : (#H : ℝ) ≤ N := calc
    _ = ∑ _ ∈ H, (1 : ℝ) := by simp
    _ ≤ ∑ t ∈ H, (N : ℝ) * P t := Finset.sum_le_sum fun t ht ↦
      le_of_lt (Finset.mem_filter.mp ht).2
    _ ≤ ∑ t, (N : ℝ) * P t := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      fun t _ _ ↦ mul_nonneg (by positivity) (hP.1 t)
    _ = _ := by rw [← Finset.mul_sum, hP.2, mul_one]
  have hcard : #H ≤ N := by exact_mod_cast hn
  let f := H.equivFin
  let u : Fin N → V := fun i ↦ if h : i.val < #H then (f.symm ⟨i.val, h⟩).val else 0
  refine ⟨u, ?_, ?_⟩
  · intro i
    unfold u
    split_ifs with hi
    · exact Or.inr (Finset.mem_filter.mp (f.symm ⟨i.val, hi⟩).property).2
    · exact Or.inl rfl
  · intro t ht
    let x : H := ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩⟩
    refine ⟨Fin.castLE hcard (f x), ?_⟩
    unfold u
    rw [dif_pos (by simpa using (f x).isLt)]
    exact congrArg Subtype.val (f.symm_apply_apply x)

def close (R : ℕ) (u : Fin N → V) (z : Fin B → V) (a t : V) : Prop :=
  Short R (alphabet u z) (a * t) ∨ Short R (alphabet u z) ((a - 1) * t)

lemma offsets (τ : V → Fin r) (L N : ℕ) {P : V → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hB : (r : ℝ) < (B : ℝ) * δ) (u : Fin N → V)
    (hu : ∀ t, heavy N P t → ∃ i, u i = t) :
    ∃ z : Fin B → V, ∀ a t i, hits δ (radius (length L)) (heavy N P) (signal τ L P i) a t →
      close (radius (length L) + radius (length L) + 1) u z a t := by
  let f := fun y ↦ ∑ i, ‖signal τ L P i y‖ ^ 2
  have hf (y) : 0 ≤ f y := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hs : ∑ y, f y < B * δ := by
    unfold f
    rw [Finset.sum_comm]
    refine lt_of_le_of_lt ?_ hB
    calc
      _ ≤ ∑ _ : Fin r, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦
        cls_norm (mass_positive _ _) (cls τ i)
      _ = _ := by simp
  obtain ⟨z, hz⟩ := pack (R := radius (length L)) hδ (heavy N P) f hf hs
  refine ⟨z, ?_⟩
  rintro a t i ⟨y, hy, he⟩
  obtain ⟨k, hk⟩ := hz y (he.trans_le (Finset.sum_le_sum fun y _ ↦
    Finset.single_le_sum (f := fun j ↦ ‖signal τ L P j y‖ ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)))
  have hh := hk.mono (S' := alphabet u z) (fun t ht ↦ Or.inl (hu t ht))
  have hh' := hh.add (Short.one (x := z k) (Or.inr ⟨k, rfl⟩))
  rw [sub_add_cancel] at hh'
  rcases hy with rfl | rfl
  · exact Or.inl hh'
  · exact Or.inr hh'

lemma covers_of_close {a : V} {u : Fin N → V} {z : Fin B → V}
    (h : ∀ i, u i = 0 ∨ close R u z a (u i)) :
    covers (R + 1) a u z := by
  intro i
  rcases h i with h0 | h | h
  · rw [h0, mul_zero]
    exact Short.zero
  · exact h.widen (by omega)
  · have hh := h.add (Short.one (x := u i) (Or.inl ⟨i, rfl⟩))
    rwa [sub_mul, one_mul, sub_add_cancel] at hh

lemma extend {a : V} (ha : a ≠ 0) (ha1 : a ≠ 1) (hR : 0 < R)
    (u : Fin N → V) (z : Fin B → V)
    (hv : ∃ v : Fin (nGen B) → V, ∀ i, Short (spanRad B R) (Set.range v) (u i)) :
    ∃ w : Fin (finalSize B) → V, ∀ t, close R u z a t →
      Short (R * spanRad B R) (Set.range w) t := by
  obtain ⟨v, hv⟩ := hv
  let I := Fin (nGen B) ⊕ Fin B
  let J := Bool × I
  let c := fun b : Bool ↦ if b then a else a - 1
  let g := Sum.elim v z
  let E : J ≃ Fin (finalSize B) := Fintype.equivFinOfCardEq (by simp [J, I, finalSize])
  let w := fun j ↦ (c (E.symm j).1)⁻¹ * g (E.symm j).2
  refine ⟨w, ?_⟩
  intro t ht
  obtain ⟨b, hb⟩ : ∃ b, Short R (alphabet u z) (c b * t) := by
    rcases ht with h | h
    · exact ⟨true, h⟩
    · exact ⟨false, h⟩
  let F := AddMonoidHom.mulLeft (c b)⁻¹
  have hh : ∀ x, Set.range g x → Set.range w (F x) := by
    rintro x ⟨i, rfl⟩
    exact ⟨E (b, i), by simp [w, F]⟩
  have hletter : ∀ x, alphabet u z x → Short (spanRad B R) (Set.range w) (F x) := by
    rintro x (⟨i, rfl⟩ | ⟨k, rfl⟩)
    · exact (hv i).map F (fun y hy ↦ by
        obtain ⟨j, rfl⟩ := hy
        exact hh _ ⟨Sum.inl j, rfl⟩)
    · exact (Short.one (hh _ ⟨Sum.inr k, rfl⟩)).widen (by
        unfold spanRad
        exact Nat.one_le_iff_ne_zero.mpr (by positivity))
  have hc : c b ≠ 0 := by unfold c; split <;> simp [ha, ha1, sub_eq_zero]
  have he : F (c b * t) = t := inv_mul_cancel_left₀ hc _
  exact he ▸ hb.bind F hletter

end
end FK

namespace FK
noncomputable section
variable {p : ℕ} [Fact p.Prime] {r L N B : ℕ}
local notation "V" => ZMod p

theorem small_support {P : V → ℝ} (hp : P ∈ stdSimplex ℝ V)
    {a b : V} (hs : safe a b) (hc : UP.compressible B N (compactRad L) a b)
    {δ : ℝ} (hδ : 0 < δ) (hB : (r : ℝ) < (B : ℝ) * δ) (τ : V → Fin r)
    (h : ∀ t, 0 < P t → flagged a b τ L N δ P t) :
    ∃ w : Fin (finalSize B) → V, ∀ t, 0 < P t → Short (finalRad B L) (Set.range w) t := by
  obtain ⟨u, hu, hu'⟩ := heavy_list hp N
  obtain ⟨z, hz⟩ := offsets τ L N hδ hB u hu'
  let R := radius (length L) + radius (length L) + 1
  have hd (t) (ht : 0 < P t) : close R u z a t ∧ close R u z b t := by
    obtain ⟨_, i, hi, hj⟩ := h t ht
    exact ⟨hz _ _ _ hi, hz _ _ _ hj⟩
  have hx (i) : u i = 0 ∨ close R u z a (u i) ∧ close R u z b (u i) := by
    rcases hu i with hi | hi
    · exact Or.inl hi
    · apply Or.inr
      apply hd
      unfold heavy at hi
      exact pos_of_mul_pos_right (lt_trans zero_lt_one hi) (by positivity)
  have ha := covers_of_close (fun i ↦ (hx i).imp_right And.left)
  have hb := covers_of_close (fun i ↦ (hx i).imp_right And.right)
  obtain ⟨w, hw⟩ := extend hs.a_ne_zero hs.a_ne_one (by unfold compactRad; omega) u z
    (hc u z ⟨ha, hb⟩)
  refine ⟨w, fun t ht ↦ hw t ?_⟩
  rcases (hd t ht).1 with ht | ht
  · exact Or.inl (ht.widen (by unfold R compactRad; omega))
  · exact Or.inr (ht.widen (by unfold R compactRad; omega))
end
end FK

namespace FK
noncomputable section
variable {p : ℕ} [Fact p.Prime] {L T : ℕ}
local notation "V" => ZMod p

lemma energy_mass {w : V → ℝ} (hw : 0 < mass w) (t : V) :
    energy w t * mass w = ∑ x, w x ^ 2 * (2 * loss t x) := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  rw [energy, shifted, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [norm_amp hw]
  field_simp

lemma avg_energy {P : V → ℝ} (hP : P ∈ stdSimplex ℝ V) {e : ℝ}
    (h : ∀ t, 0 < P t → e ≤ energy (weight P L) t) :
    e * mass (weight P L) ≤ ∑ x, (weight P L x)^2 * (2 * phase P x) := by
  have hw := mass_positive P L
  calc
    _ = ∑ t, P t * (e * mass (weight P L)) := by rw [← Finset.sum_mul, hP.2, one_mul]
    _ ≤ ∑ t, P t * (energy (weight P L) t * mass (weight P L)) := by
      refine Finset.sum_le_sum fun t _ ↦ ?_
      rcases (hP.1 t).eq_or_lt with ht | ht
      · rw [← ht, zero_mul, zero_mul]
      · gcongr
        exact h t ht
    _ = _ := by
      simp_rw [energy_mass hw, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [phase, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      ring

lemma exp_bound {P : V → ℝ} (hP : P ∈ stdSimplex ℝ V)
    (hL : 0 < L) (x : V) {e : ℝ} (he : 0 < e) :
    (weight P L x)^2 * (2 * phase P x) ≤
      e / 2 * (weight P L x)^2 + 4 * Real.exp (-(e/16 * L)) := by
  by_cases small : phase P x ≤ e/4
  · apply le_add_of_le_of_nonneg _ (by positivity)
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  have hLr : 0 < (L : ℝ) := by exact_mod_cast hL
  obtain ⟨ha, hb⟩ := phase_factor hL hP x
  have hn : 0 ≤ 1 - scale L * phase P x := by linarith
  have h0 : 0 ≤ weight P L x := pow_nonneg hn _
  have h1 : weight P L x ≤ 1 := pow_le_one₀ hn hb
  have h2 : weight P L x ≤ Real.exp (-(e/16 * L)) := calc
    _ ≤ Real.exp (-(scale L * phase P x)) ^ length L := by
      apply pow_le_pow_left₀ hn
      linarith [Real.add_one_le_exp (-(scale L * phase P x))]
    _ ≤ _ := by
      rw [← Real.exp_nat_mul, Real.exp_le_exp]
      have heq : (length L : ℝ) * scale L = (L : ℝ) / 4 := by
        unfold length scale
        push_cast
        field_simp
      rw [mul_neg, ← mul_assoc, heq]
      nlinarith
  apply le_add_of_nonneg_of_le (by positivity)
  rw [mul_comm 4]
  exact mul_le_mul ((show (weight P L x)^2 ≤ weight P L x by nlinarith).trans h2)
    (by linarith [phase_le hP x]) (mul_nonneg (by norm_num) (phase_nonneg hP x))
    (Real.exp_pos _).le

lemma mass_bound {P : V → ℝ} (hP : P ∈ stdSimplex ℝ V) (hL : 0 < L)
    {e : ℝ} (he : 0 < e) (h : ∀ t, 0 < P t → e ≤ energy (weight P L) t) :
    e * mass (weight P L) ≤ 8 * (p : ℝ) * Real.exp (-(e/16 * L)) := by
  have hh := (avg_energy hP h).trans
    (Finset.sum_le_sum fun x _ ↦ exp_bound hP hL x he)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, ZMod.card,
    nsmul_eq_mul] at hh
  unfold mass at *
  linarith

lemma near_zero {P : V → ℝ} (hP : P ∈ stdSimplex ℝ V) (hL : 0 < L)
    (x : V) (hx : ∀ t, 0 < P t → ‖(1 : ℂ) - ZMod.stdAddChar (t * x)‖ ≤ 1/(length L : ℝ)) :
    1/2 ≤ weight P L x := by
  have ht : (0 : ℝ) < length L := by unfold length; positivity
  have h : phase P x ≤ 1 / (length L : ℝ) := calc
    _ ≤ ∑ t, P t * (1 / (length L : ℝ)) := by
      refine Finset.sum_le_sum fun t _ ↦ ?_
      rcases (hP.1 t).eq_or_lt with hh | hh
      · rw [← hh, zero_mul, zero_mul]
      · apply mul_le_mul_of_nonneg_left _ hh.le
        have h' := (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans (hx t hh))
        simpa only [loss, Complex.sub_re, Complex.one_re] using h'
    _ = _ := by rw [← Finset.sum_mul, hP.2, one_mul]
  have hh := mul_le_mul_of_nonneg_left h (scale_pos hL).le
  rw [← mul_div_assoc, mul_one, le_div_iff₀ ht] at hh
  have hp := (phase_factor hL hP x).1
  unfold weight
  rw [sub_eq_add_neg]
  refine le_trans ?_ (one_add_mul_le_pow (by linarith : -2 ≤ -(scale L * phase P x)) _)
  linarith [scale_le hL]
end
end FK

namespace FK
noncomputable section
variable {p : ℕ} [Fact p.Prime] {B L : ℕ}
local notation "V" => ZMod p

def denom (B L : ℕ) :=
  (8 * ((finalRad B L + 1) * length L) + 1) ^ (2 * finalSize B)

lemma mass_place {P : V → ℝ} (hP : P ∈ stdSimplex ℝ V) (hL : 0 < L)
    (u : Fin (finalSize B) → V) (hu : ∀ t, 0 < P t → Short (finalRad B L) (Set.range u) t) :
    (p : ℝ) ≤ 4 * mass (weight P L) * denom B L := by
  obtain ⟨X, hX, hx⟩ := bohr (T := length L) (R := finalRad B L) (pow_pos hL 3) u
  have hx' : (#X : ℝ) ≤ 4 * mass (weight P L) := calc
    _ = ∑ _x ∈ X, (1 : ℝ) := by simp
    _ ≤ ∑ x ∈ X, 4 * weight P L x ^ 2 := by
      refine Finset.sum_le_sum fun x h ↦ ?_
      have := near_zero hP hL x (fun t ht ↦ hx x h t (hu t ht))
      nlinarith
    _ ≤ _ := by
      unfold mass
      rw [Finset.mul_sum]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun x _ _ ↦ by positivity
  unfold denom
  rw [Nat.cast_pow]
  exact hX.trans (mul_le_mul_of_nonneg_right hx' (by positivity))

end
end FK

namespace FK
noncomputable section

def Slow (f : ℕ → ℕ) : Prop :=
  ∀ c : ℝ, 0 < c → Tendsto (fun n : ℕ ↦ (f n : ℝ) * Real.exp (-(c * n))) atTop (𝓝 0)

lemma slow_const (k : ℕ) : Slow (fun _ ↦ k) := by
  intro c hc
  have h := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 0).comp
    (tendsto_natCast_atTop_atTop.const_mul_atTop hc)
  simpa [Function.comp_def] using h.const_mul (k : ℝ)

lemma slow_id : Slow (fun n ↦ n) := by
  intro c hc
  have h := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
    (tendsto_natCast_atTop_atTop.const_mul_atTop hc)
  simpa [Function.comp_def, ← mul_assoc, hc.ne'] using h.const_mul c⁻¹

lemma Slow.add {f g : ℕ → ℕ} (hf : Slow f) (hg : Slow g) : Slow (fun n ↦ f n + g n) := by
  intro c hc
  simpa [add_mul] using (hf c hc).add (hg c hc)

lemma Slow.mul {f g : ℕ → ℕ} (hf : Slow f) (hg : Slow g) : Slow (fun n ↦ f n * g n) := by
  intro c hc
  have h := (hf (c/2) (by positivity)).mul (hg (c/2) (by positivity))
  rw [mul_zero] at h
  refine h.congr fun n ↦ ?_
  dsimp
  rw [mul_mul_mul_comm, ← Real.exp_add, Nat.cast_mul]
  congr 2
  ring

lemma Slow.pow {f : ℕ → ℕ} (hf : Slow f) (k : ℕ) : Slow (fun n ↦ f n ^ k) := by
  induction k with
  | zero => simpa only [pow_zero] using slow_const 1
  | succ k ih =>
    simp only [pow_succ]
    exact ih.mul hf

lemma slow_denom (B : ℕ) : Slow (denom B) := by
  have ht : Slow length := slow_id.pow 3
  have hr : Slow (fun L ↦ radius (length L)) :=
    (((slow_const 128).mul (ht.pow 2)).add (slow_const 1)).mul ht
  have hc : Slow compactRad := (hr.add hr).add (slow_const 2)
  have hf : Slow (finalRad B) := hc.mul ((slow_const (B + 1)).mul (hc.pow B))
  exact (((slow_const 8).mul ((hf.add (slow_const 1)).mul ht)).add
    (slow_const 1)).pow (2 * finalSize B)

lemma choose_L (B : ℕ) {e γ : ℝ} (he : 0 < e) (hg : 0 < γ) :
    ∃ L : ℕ, 0 < L ∧ 10 / (L : ℝ) ≤ γ ∧
      32 * (denom B L : ℝ) * Real.exp (-(e/16 * L)) < e := by
  have h := (slow_denom B (e/16) (by positivity)).const_mul 32
  rw [mul_zero] at h
  have h' : Tendsto (fun n : ℕ ↦ 10 / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  obtain ⟨L, hL, h₁, h₂⟩ := ((eventually_gt_atTop (0 : ℕ)).and
    ((h'.eventually (gt_mem_nhds hg)).and (h.eventually (gt_mem_nhds he)))).exists
  exact ⟨L, hL, h₁.le, by simpa only [mul_assoc] using h₂⟩

lemma choose_N {L : ℕ} (hL : 0 < L) :
    ∃ N : ℕ, 0 < N ∧ (length L : ℝ) ^ 2 * (N : ℝ)⁻¹ ≤
        (1 / 2 : ℝ) ^ (2 * length L) / L := by
  have h : Tendsto (fun n : ℕ ↦ (length L : ℝ) ^ 2 / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  obtain ⟨N, hN, h₁⟩ := ((eventually_gt_atTop (0 : ℕ)).and
    (h.eventually (gt_mem_nhds (show (0:ℝ) < (1 / 2 : ℝ) ^ (2 * length L) / L by positivity)))).exists
  exact ⟨N, hN, by simpa only [div_eq_mul_inv] using h₁.le⟩
end
end FK

namespace FK
noncomputable section

lemma impossible {r L B N p : ℕ} [Fact p.Prime] {α : ℝ} (hα : 0 < α) (hα' : α ≤ 1)
    (hr : (r : ℝ) * α < 1/2) (hB : (r : ℝ) < B * cutoff ((α/2)^2))
    (hL : 0 < L) (hL' : 10 / (L : ℝ) ≤ (α/2)^2)
    (hlt : 32 * (denom B L : ℝ) * Real.exp (-(cutoff ((α/2)^2)^2 / 16 * L))
      < cutoff ((α/2)^2)^2)
    (hN : 0 < N)
    (hN' : (length L : ℝ) ^ 2 * (N : ℝ)⁻¹ ≤ (1 / 2 : ℝ) ^ (2 * length L) / L)
    (hp : 2 ≤ (p : ℝ) * (1 / 2 : ℝ) ^ (2 * length L))
    {a b : ZMod p} (hs : safe a b) (hc : UP.compressible B N (compactRad L) a b)
    (τ : ZMod p → Fin r) : ¬ avoidsAll a b τ := by
  intro h
  let δ := cutoff ((α/2)^2)
  have hd : 0 < δ := by unfold δ cutoff; positivity
  obtain ⟨P, hP, hh⟩ := fixed_flags hs.a_ne_one h hL hN hN' hp hα hα' hr hL'
  obtain ⟨u, hu⟩ := small_support hP hs hc hd hB τ hh
  have h₁ := mass_place hP hL u hu
  have h₂ := mass_bound hP hL (pow_pos hd 2) (fun t ht ↦ (hh t ht).1.le)
  apply hlt.not_ge
  apply le_of_mul_le_mul_right _ (mass_positive P L)
  calc
    _ ≤ _ := h₂
    _ ≤ 8 * (4 * mass (weight P L) * denom B L) *
        Real.exp (-(δ^2/16 * L)) := by gcongr
    _ = _ := by unfold δ; ring

lemma resistant (r : ℕ) :
    ∃ p : ℕ, ∃ _ : Fact p.Prime, ∃ a b : ZMod p, safe a b ∧
      ∀ τ : ZMod p → Fin r, ¬ avoidsAll a b τ := by
  let α := 1 / (2 * ((r : ℝ) + 1))
  have hα : 0 < α := by unfold α; positivity
  have hα' : α ≤ 1 := by
    unfold α
    rw [div_le_iff₀ (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) r]
  have hr : (r : ℝ) * α < 1/2 := by
    unfold α
    rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
    linarith
  let δ := cutoff ((α/2)^2)
  have hd : 0 < δ := by unfold δ cutoff; positivity
  obtain ⟨B, hB⟩ := exists_nat_gt ((r : ℝ) / δ)
  obtain ⟨L, hL, hL', hlt⟩ := choose_L B (pow_pos hd 2) (show 0 < (α / 2)^2 by positivity)
  obtain ⟨N, hN, hN'⟩ := choose_N hL
  obtain ⟨K, hK⟩ := exists_nat_gt (2 / (1 / 2 : ℝ) ^ (2 * length L))
  obtain ⟨p, hpp, hK', a, b, hs, hc⟩ := chooseField N B (compactRad L) K
    (by unfold compactRad; omega)
  have hp : 2 ≤ (p : ℝ) * (1 / 2 : ℝ) ^ (2 * length L) :=
    ((div_lt_iff₀ (by positivity)).mp (hK.trans (by exact_mod_cast hK'))).le
  exact ⟨p, hpp, a, b, hs, impossible hα hα' hr ((div_lt_iff₀ hd).mp hB) hL hL'
    hlt hN hN' hp hs hc⟩

lemma no_coloring (r : ℕ) :
    ∃ p : ℕ, p.Prime ∧ ∃ z : Fin 8 → ℤ,
      (∀ I : Finset (Fin 8), (p : ℤ) ∣ ∑ i ∈ I, z i → I = ∅) ∧
      ¬ ∃ col : (ZMod p)ˣ → Fin r, ∀ x : Fin 8 → (ZMod p)ˣ,
        (∀ i j, col (x i) = col (x j)) → ∑ i, (z i : ZMod p) * (x i : ZMod p) ≠ 0 := by
  obtain ⟨p, hp, a, b, hs, h⟩ := resistant (r + 1)
  let z := fun i ↦ ((coeff a b i).val : ℤ)
  have hz (i) : (z i : ZMod p) = coeff a b i := by simp [z]
  refine ⟨p, hp.out, z, ?_, ?_⟩
  · intro I hI
    apply hs I
    have hi := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hI
    simpa only [Int.cast_sum, hz] using hi
  rintro ⟨col, hc⟩
  let τ : ZMod p → Fin (r + 1) := fun x ↦
    if hx : x = 0 then 0 else (col (Units.mk0 x hx)).castSucc
  apply h τ
  intro i y hy
  let x : Fin 8 → (ZMod p)ˣ := fun j ↦ Units.mk0 (y j) (hy j).1
  have he (j) : (col (x j)).castSucc = i := by
    simpa only [τ, dif_neg (hy j).1, x] using (hy j).2
  have hcol := hc x fun j k ↦ Fin.castSucc_injective _ ((he j).trans (he k).symm)
  simpa only [hz, x, Units.val_mk0] using hcol
end
end FK

theorem solution : ¬ (∃ f : ℕ → ℕ,
    ∀ (k p : ℕ), 0 < k → p.Prime → ∀ a : Fin k → ℤ,
      (∀ I : Finset (Fin k), (p : ℤ) ∣ ∑ i ∈ I, a i → I = ∅) →
      ∃ col : (ZMod p)ˣ → Fin (f k), ∀ x : Fin k → (ZMod p)ˣ,
        (∀ i j, col (x i) = col (x j)) → ∑ i, (a i : ZMod p) * (x i : ZMod p) ≠ 0) := by
  rintro ⟨f, hf⟩
  obtain ⟨p, hp, z, hz, h⟩ := FK.no_coloring (f 8)
  exact h (hf 8 p (by decide) hp z hz)

end OpenProblemsAttempt
