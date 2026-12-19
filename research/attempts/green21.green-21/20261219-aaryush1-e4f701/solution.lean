import FormalConjectures.GreensOpenProblems.«21»

/-!
# Twelve variables suffice to refute Rado's boundedness conjecture

The theorem FK.unbounded_12 gives, for every M, an integer row of length
twelve with no nonempty zero subsum and minColours greater than M.

This proof adapts the method of Lynn Hughes, who gave a 32-variable
counterexample at https://github.com/LynnAnalytics/Green21-Palomar.
The underlying ideas of generic dilations, localization to a short interval,
box kernels, a fixed point for the frequency weights, and compression at
different scales are due to Hughes. We use the one-sided spectral detection
and linear compression from our proof of the modular Fox–Kleitman variant.
The present formalization is independent of Hughes' Lean source.

Let H = a^a for a large integer a, and c = (H^H)!. Use two copies of
each pair (j−c, −j), for

    j = 1+c²,   ca,   cH.

The first pair serves two purposes. Its residue 1 modulo c deals with
rational frequencies. Its very large size deals with archimedean errors.
After compression with a and H, these errors are at most H^O(1)/n and
one division by c makes them negligible at resolution 1/n. This is why
three pairs of coefficients suffice. To use only two copies of each pair,
we accept a detection at either j·t or (j−c)·t. The only changes to the
first observation are then between 1+c² and 1+c(c−1), and both work.

Work modulo m = 256 c² n with n much larger than any fixed power of c.
On the central interval, signed lifting turns any hypothetical avoiding
colouring into a colouring avoiding solutions modulo m. A high power of
a normalized short geometric progression localizes the weights there.
Its exact Fourier support bounds the second moment of the contributions
from the light frequencies. Independent sampling produces a short list.
The box kernels are correlations of a box extended by an interval.
Partitioning that interval gives uniform volume control by a Gram matrix
estimate, without any invertibility assumption on the coefficients.

A cubical covering lemma provides a distribution supported on detections.
Compression reduces its support to short sums on boundedly many generators,
up to error 1/n on the circle. A Bohr set lower bound then contradicts
the exponential concentration estimate from the detections.
-/

open Green21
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

def mark {m : ℕ} (R : ℕ) (z : ZMod m) := ∃ k : ℤ, |k| ≤ R ∧ (k : ZMod m) = z

def coeff {T : Type} [Ring T] (a b d c : T) : Fin 12 → T :=
  ![a - c, -a, a - c, -a, b - c, -b, b - c, -b, d - c, -d, d - c, -d]

def fact (H : ℕ) : ℕ := (H ^ H).factorial
def modQ (H : ℕ) := 256 * fact H * fact H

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
variable {p : ℕ} [NeZero p]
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
variable {m : ℕ} [NeZero m]
local notation "V" => ZMod m

def wide {T : ℕ} (u : Fin T → V) (Q : ℕ) :=
  univ.filter (fun z ↦ ∃ y ∈ cloud u, mark Q (z - y))

def alphabet (S : V → Prop) (Q : ℕ) := fun z ↦ S z ∨ mark Q z

def pair (a c t : V) (K : V → ℝ) (F : V → ℂ) : ℂ :=
  ∑ v, (K v : ℂ) * F ((a - c) * t - v) * conj (F (a * t - v))

def hits (δ : ℝ) (R : ℕ) (S : V → Prop) (F : V → ℂ) (a c t : V) : Prop :=
  ∃ y : V, (y = a * t ∨ y = (a - c) * t) ∧
    δ < ∑ z ∈ univ.filter (fun z ↦ Short R S (y - z)), ‖F z‖ ^ 2

def cutoff (γ : ℝ) := γ ^ 6 / 512

def avoids (a b d c : V) (f : V → ℂ) :=
  ∀ y : Fin 12 → V, (∀ i, f (y i) ≠ 0) → ∑ i, coeff a b d c i * y i ≠ 0

def cls {r : ℕ} (τ : V → Fin r) (i : Fin r) (n : ℕ) (x : V) :=
  x ≠ 0 ∧ τ x = i ∧ mark n x

def avoidsAll {r : ℕ} (a b d c : V) (τ : V → Fin r) (n : ℕ) :=
  ∀ i, ∀ y : Fin 12 → V, (∀ j, cls τ i n (y j)) → ∑ j, coeff a b d c j * y j ≠ 0

def spanQ (T q : ℕ) := 16 * T * q

structure Smooth (n q T : ℕ) (φ : V → ℝ) : Prop where
  nn : ∀ x, 0 ≤ φ x
  le : ∀ x, φ x ≤ 1
  zero : φ 0 = 1
  center : ∀ x, mark (n / (1024 * T)) x → 1/2 ≤ φ x
  total : ∑ x, φ x ^ 2 ≤ (n : ℝ)
  tail : ∑ x, (if mark n x then (0 : ℝ) else φ x)^2 ≤ (n : ℝ) * (1 / 16 : ℝ) ^ (2*T)
  support : ∀ t, ft (fun x ↦ (φ x : ℂ)) t ≠ 0 → mark (spanQ T q) t

end
end FK

namespace FK.Arc
noncomputable section
open Hyperreal

def ints : Subring ℝ* where
  carrier := {x | ∃ f : ℕ → ℤ, ofSeq (fun i ↦ (f i : ℝ)) = x}
  zero_mem' := ⟨fun _ ↦ 0, by simp; rfl⟩
  one_mem' := ⟨fun _ ↦ 1, by simp; rfl⟩
  add_mem' := by
    rintro x y ⟨f, rfl⟩ ⟨g, rfl⟩
    exact ⟨fun i ↦ f i + g i, by simp; rfl⟩
  mul_mem' := by
    rintro x y ⟨f, rfl⟩ ⟨g, rfl⟩
    exact ⟨fun i ↦ f i * g i, by simp; rfl⟩
  neg_mem' := by
    rintro x ⟨f, rfl⟩
    exact ⟨fun i ↦ -(f i), by simp; rfl⟩

lemma star_eq {f g : ℕ → ℝ} :
    ofSeq f = ofSeq g ↔ ∀ᶠ i in hyperfilter ℕ, f i = g i := Germ.coe_eq

lemma ints_ge_one {x : ℝ*} (hx : x ∈ ints) (hne : x ≠ 0) : 1 ≤ |x| := by
  obtain ⟨f, rfl⟩ := hx
  have hh : ∀ᶠ i in hyperfilter ℕ, (f i : ℝ) ≠ 0 :=
    Ultrafilter.eventually_not.mpr ((star_eq (f := fun i ↦ (f i : ℝ)) (g := fun _ ↦ 0)).not.mp hne)
  change ofSeq (fun _ ↦ 1) ≤ ofSeq (fun i ↦ |(f i : ℝ)|)
  refine ofSeq_le_ofSeq.mpr ?_
  filter_upwards [hh] with i hi
  have hfi : f i ≠ 0 := by exact_mod_cast hi
  exact_mod_cast (show (1 : ℤ) ≤ |f i| from Int.add_one_le_iff.mpr (abs_pos.mpr hfi))

structure Huge (b : ℝ*) : Prop where
  grow : ∀ k : ℕ, k < b

def Above (a b : ℝ*) := ∀ d : ℕ, a ^ d < b
def Poly (b x : ℝ*) := ∃ d : ℕ, |x| ≤ b ^ d
def Clears (b c : ℝ*) := ∀ d ∈ ints, d ≠ 0 → Poly b d → c / d ∈ ints
def RatDen (b x : ℝ*) := ∃ d ∈ ints, d ≠ 0 ∧ Poly b d ∧ d * x ∈ ints
def Tiny (b n x : ℝ*) := Poly b (n * x)

variable {a b c n x y : ℝ*}

lemma Huge.one (hb : Huge b) : 1 < b := by simpa using hb.grow 1
lemma Huge.two (hb : Huge b) : 2 < b := by simpa using hb.grow 2
lemma Huge.pos (hb : Huge b) : 0 < b := zero_lt_one.trans hb.one
lemma Huge.above (hb : Huge b) (h : Above b c) : Huge c :=
  ⟨fun d ↦ (hb.grow d).trans (by simpa using h 1)⟩

lemma Poly.of_le (h : |x| ≤ 1) : Poly b x := ⟨0, by simpa using h⟩
lemma Poly.zero (b : ℝ*) : Poly b 0 := of_le (by simp)
lemma Poly.one (b : ℝ*) : Poly b 1 := of_le (by simp)
lemma Poly.self (hb : Huge b) : Poly b b := ⟨1, by simp [abs_of_pos hb.pos]⟩
lemma Poly.of_std (hb : Huge b) (r : ℝ) : Poly b r := by
  obtain ⟨k, hk⟩ := exists_nat_gt |r|
  refine ⟨1, ?_⟩
  rw [pow_one, ← Hyperreal.coe_abs]
  apply le_trans _ (hb.grow k).le
  change coeRingHom |r| ≤ _
  rw [← map_natCast coeRingHom]
  exact Hyperreal.coe_le_coe.mpr hk.le

lemma Poly.neg (h : Poly b x) : Poly b (-x) := by simpa [Poly] using h
lemma Poly.add (h : Poly b x) (k : Poly b y) (hb : Huge b) : Poly b (x + y) := by
  obtain ⟨i,hi⟩ := h
  obtain ⟨j,hj⟩ := k
  refine ⟨max i j + 1, (abs_add_le x y).trans ?_⟩
  have hx := hi.trans (pow_le_pow_right₀ hb.one.le (le_max_left i j))
  have hy := hj.trans (pow_le_pow_right₀ hb.one.le (le_max_right i j))
  rw [pow_succ]
  nlinarith [mul_le_mul_of_nonneg_left hb.two.le (pow_nonneg hb.pos.le (max i j))]

lemma Poly.mul (h : Poly b x) (k : Poly b y) : Poly b (x * y) := by
  obtain ⟨i,hi⟩ := h
  obtain ⟨j,hj⟩ := k
  exact ⟨i+j, by rw [abs_mul, pow_add]; exact mul_le_mul hi hj (abs_nonneg _) ((abs_nonneg _).trans hi)⟩

lemma Poly.up (h : Poly b x) (hc : Above b c) : Poly c x := by
  obtain ⟨i,hi⟩ := h
  exact ⟨1, by simpa using (hi.trans (hc i).le)⟩

lemma Poly.lt (h : Poly b x) (hc : Above b c) : |x| < c := by
  obtain ⟨i,hi⟩ := h
  exact hi.trans_lt (hc i)

lemma RatDen.of_int (h : x ∈ ints) : RatDen b x :=
  ⟨1, ints.one_mem, one_ne_zero, Poly.one _, by simpa using h⟩
lemma RatDen.neg (h : RatDen b x) : RatDen b (-x) := by
  obtain ⟨d,hd,hn,hp,hx⟩ := h
  exact ⟨d,hd,hn,hp,by rw [mul_neg]; exact ints.neg_mem hx⟩

lemma RatDen.add (h : RatDen b x) (k : RatDen b y) : RatDen b (x+y) := by
  obtain ⟨d,hd,hn,hp,hx⟩ := h
  obtain ⟨e,he,hm,hq,hy⟩ := k
  exact ⟨d*e, ints.mul_mem hd he, mul_ne_zero hn hm, hp.mul hq,
    by convert ints.add_mem (ints.mul_mem he hx) (ints.mul_mem hd hy) using 1; ring⟩

lemma RatDen.mul (h : RatDen b x) (k : RatDen b y) : RatDen b (x*y) := by
  obtain ⟨d,hd,hn,hp,hx⟩ := h
  obtain ⟨e,he,hm,hq,hy⟩ := k
  exact ⟨d*e, ints.mul_mem hd he, mul_ne_zero hn hm, hp.mul hq,
    by rw [mul_mul_mul_comm]; exact ints.mul_mem hx hy⟩

lemma RatDen.up (h : RatDen b x) (hc : Above b c) : RatDen c x := by
  obtain ⟨d,hd,hn,hp,hx⟩ := h
  exact ⟨d,hd,hn,hp.up hc,hx⟩

lemma RatDen.clear (h : RatDen b x) (hc : Clears b c) : c * x ∈ ints := by
  obtain ⟨d,hd,hn,hp,hx⟩ := h
  convert ints.mul_mem (hc d hd hn hp) hx using 1
  field_simp

lemma RatDen.inv (h : RatDen b x) (hp : Poly b x) : RatDen b x⁻¹ ∧ Poly b x⁻¹ := by
  by_cases hz : x = 0
  · rw [hz, inv_zero]
    exact ⟨RatDen.of_int ints.zero_mem, Poly.zero _⟩
  obtain ⟨d,hd,hn,hq,hx⟩ := h
  refine ⟨⟨d*x, hx, mul_ne_zero hn hz, hq.mul hp, by rwa [mul_inv_cancel_right₀ hz]⟩, ?_⟩
  obtain ⟨i,hi⟩ := hq
  refine ⟨i, le_trans ?_ hi⟩
  rw [abs_inv, inv_le_iff_one_le_mul₀ (abs_pos.mpr hz), ← abs_mul]
  exact ints_ge_one hx (mul_ne_zero hn hz)

def field (hb : Huge b) : Subfield ℝ* where
  carrier := {x | RatDen b x ∧ Poly b x}
  zero_mem' := ⟨RatDen.of_int ints.zero_mem, Poly.zero _⟩
  one_mem' := ⟨RatDen.of_int ints.one_mem, Poly.one _⟩
  add_mem' := fun hx hy ↦ ⟨hx.1.add hy.1, hx.2.add hy.2 hb⟩
  neg_mem' := fun hx ↦ ⟨hx.1.neg, hx.2.neg⟩
  mul_mem' := fun hx hy ↦ ⟨hx.1.mul hy.1, hx.2.mul hy.2⟩
  inv_mem' := fun _ hx ↦ hx.1.inv hx.2

def rational (hb : Huge b) : Submodule (field hb) ℝ* where
  carrier := {x | RatDen b x}
  zero_mem' := RatDen.of_int ints.zero_mem
  add_mem' := fun hx hy ↦ RatDen.add hx hy
  smul_mem' := fun y _ hx ↦ RatDen.mul y.property.1 hx

def tiny (hb : Huge b) (n : ℝ*) : Submodule (field hb) ℝ* where
  carrier := {x | Tiny b n x}
  zero_mem' := by change Poly b (n*0); rw [mul_zero]; exact Poly.zero _
  add_mem' := by
    intro x y hx hy
    change Poly b (n*(x+y))
    rw [mul_add]
    exact Poly.add hx hy hb
  smul_mem' := by
    intro y x hx
    change Poly b (n*((y:ℝ*)*x))
    rw [mul_left_comm]
    exact y.property.2.mul hx

lemma separate (hb : Huge b) (hn : Above b n) :
    Disjoint (rational hb) (tiny hb n) := by
  rw [Submodule.disjoint_def]
  intro x hx he
  obtain ⟨d,hd,hn',hp,hx⟩ := hx
  have h : Poly b (n * (d * x)) := by
    rw [mul_left_comm]
    exact hp.mul he
  by_contra hz
  have hg := ints_ge_one hx (mul_ne_zero hn' hz)
  have h0 : 0 < n := (hb.above hn).pos
  have ha := h.lt hn
  rw [abs_mul, abs_of_pos h0] at ha
  exact (not_lt_of_ge (le_mul_of_one_le_right h0.le hg)) ha
end
end FK.Arc

namespace FK.Arc
noncomputable section
variable {b c n x y : ℝ*}

structure Split (b n : ℝ*) (P : ℝ* →ₗ[ℚ] ℝ*) : Prop where
  near : ∀ x, RatDen b x → P x = x
  far : ∀ x, Tiny b n x → P x = 0
  act : ∀ a, a ∈ ints → Poly b a → ∀ x, P (a * x) = a * P x

lemma split_exists (hb : Huge b) (hn : Above b n) : ∃ P, Split b n P := by
  obtain ⟨W, hW⟩ := Submodule.exists_isCompl (rational hb ⊔ tiny hb n)
  have hh := (separate hb hn).isCompl_sup_right_of_isCompl_sup_left hW
  let P := (rational hb).projection (tiny hb n ⊔ W) hh
  refine ⟨P.restrictScalars ℚ, ?_, ?_, ?_⟩
  · exact fun _ hx ↦ Submodule.projection_apply_of_mem_left hh hx
  · exact fun _ hx ↦ Submodule.projection_apply_of_mem_right hh (Submodule.mem_sup_left hx)

  · intro a ha hp x
    let t : field hb := ⟨a, RatDen.of_int ha, hp⟩
    exact map_smul P t x

structure High (b n : ℝ*) (J : ℝ* →ₗ[ℚ] ℝ*) : Prop where
  decomp : ∀ x, ∃ r e, RatDen b r ∧ Tiny b n e ∧ x = J x + r + e
  deny : ∀ x, RatDen b x → J x = 0
  drop : ∀ x, Tiny b n x → J x = 0
  act : ∀ a, a ∈ ints → Poly b a → ∀ x, J (a * x) = a * J x

lemma high_exists (hb : Huge b) (n : ℝ*) : ∃ J, High b n J := by
  let U := rational hb ⊔ tiny hb n
  obtain ⟨W, hW⟩ := Submodule.exists_isCompl U
  let J := W.projection U hW.symm
  refine ⟨J.restrictScalars ℚ, ?_, ?_, ?_, ?_⟩
  · intro x
    have h := Submodule.sub_projection_mem hW.symm x
    obtain ⟨r, hr, e, he, eq⟩ := Submodule.mem_sup.mp h
    refine ⟨r, e, hr, he, ?_⟩
    change x = J x + r + e
    change r + e = x - J x at eq
    linear_combination -eq
  · exact fun _ hx ↦ Submodule.projection_apply_of_mem_right hW.symm (Submodule.mem_sup_left hx)
  · exact fun _ hx ↦ Submodule.projection_apply_of_mem_right hW.symm (Submodule.mem_sup_right hx)
  · intro a ha hp x
    let t : field hb := ⟨a, RatDen.of_int ha, hp⟩
    exact map_smul J t x

end
end FK.Arc

namespace FK.Arc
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
end FK.Arc

namespace FK.Arc
noncomputable section
variable {v a b : ℝ*}

lemma powers_indep {n : ℕ} (ha : Huge a) (hb : Above a b)
    (f : Fin n → ℝ*) (hf : ∀ i, f i ∈ field ha)
    (hs : ∑ i, f i * b ^ i.val = 0) : ∀ i, f i = 0 := by
  classical
  by_contra! hh
  let S := univ.filter (fun i ↦ f i ≠ 0)
  have hS : S.Nonempty := by obtain ⟨i, hi⟩ := hh; exact ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩
  let j := S.max' hS
  have hj : f j ≠ 0 := (mem_filter.mp (max'_mem S hS)).2
  have hlarge := ha.above hb
  have h0 := hlarge.pos
  have h1 := hlarge.one
  have hmem (i) : |f i| ∈ field ha := by
    rcases le_total 0 (f i) with h | h
    · rw [abs_of_nonneg h]; exact hf i
    · rw [abs_of_nonpos h]
      exact (field ha).neg_mem (hf i)
  have hratio : (∑ i ∈ univ.erase j, |f i|) / |f j| ∈ field ha :=
    (field ha).div_mem ((field ha).sum_mem fun i _ ↦ hmem i) (hmem j)
  have hu : (∑ i ∈ univ.erase j, |f i|) < b * |f j| :=
    (div_lt_iff₀ (abs_pos.mpr hj)).mp (lt_of_le_of_lt (le_abs_self _) (Poly.lt hratio.2 hb))
  have he := (sum_erase_add univ (fun i ↦ f i * b ^ i.val) (mem_univ j)).trans hs
  have ha' := eq_neg_of_add_eq_zero_left he
  apply (mul_lt_mul_of_pos_right hu (pow_pos h0 j.val)).not_ge
  calc
    _ = b * |∑ i ∈ univ.erase j, f i * b ^ i.val| := by
      rw [ha', abs_neg, abs_mul, abs_of_pos (pow_pos h0 _), mul_assoc]
    _ ≤ b * ∑ i ∈ univ.erase j, |f i * b ^ i.val| :=
      mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) h0.le
    _ ≤ _ := by
      rw [Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_le_sum
      intro i hi
      by_cases hz : f i = 0
      · simp [hz]
      have hil : i < j := lt_of_le_of_ne (le_max' S i (mem_filter.mpr ⟨mem_univ _,hz⟩))
        (mem_erase.mp hi).1
      rw [abs_mul, abs_of_pos (pow_pos h0 _), mul_left_comm, ← pow_succ']
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1.le hil) (abs_nonneg _)

lemma indep (hv : Huge v) (hva : Above v a) (hai : a ∈ ints) (hab : Above a b) :
    free a b := by
  intro r s
  have ha := hv.above hva
  have ha' : a ∈ field ha := ⟨RatDen.of_int hai, Poly.self ha⟩
  rw [Fintype.linearIndependent_iff]
  intro c hs ij
  let f (j : Fin s) := ∑ i : Fin r, (c (i,j) : ℝ*) * a ^ i.val
  have hf (j) : f j ∈ field ha :=
    (field ha).sum_mem fun i _ ↦ (field ha).mul_mem (SubfieldClass.ratCast_mem (field ha) _)
      ((field ha).pow_mem ha' _)
  have hsum : ∑ j, f j * b ^ j.val = 0 := by
    simp only [Rat.smul_def, Fintype.sum_prod_type] at hs
    simp only [f, Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
    exact hs
  have hz := powers_indep ha hab f hf hsum ij.2
  have := powers_indep hv hva (fun i : Fin r ↦ (c (i,ij.2) : ℝ*))
    (fun _ ↦ SubfieldClass.ratCast_mem (field hv) _) hz ij.1
  simpa using this
end
end FK.Arc

namespace FK.Arc
noncomputable section
variable {b c n : ℝ*} {P J : ℝ* →ₗ[ℚ] ℝ*}

lemma Tiny.up {x : ℝ*} (h : Tiny b n x) (hbc : Above b c) : Tiny c n x :=
  Poly.up h hbc

def mainOp (P : ℝ* →ₗ[ℚ] ℝ*) (c s : ℝ*) :=
  c • P + (c / (1 + c * (c - s))) • (LinearMap.id - P)

def shiftOp (P : ℝ* →ₗ[ℚ] ℝ*) (c s : ℝ*) := (-(c * (c - s))) • P

lemma recover (hb : Huge b) (hbc : Above b c) (hclear : Clears b c) (hi : c ∈ ints)
    (hP : Split c n P) (hJ : High b n J) {s : ℝ*} (hs : s = 0 ∨ s = 1)
    {x z : ℝ*} (hint : (1 + c * (c - s)) * z - c * x ∈ ints) :
    ∃ r ∈ ints, |n * (z - (mainOp P c s (J x) + shiftOp P c s (J z)) - r)| ≤ 1/2 := by
  let D := 1 + c * (c - s)
  let k := D * z - c * x
  have hc := hb.above hbc
  have hd : 0 < D := by unfold D;rcases hs with h|h <;> rw [h] <;> nlinarith [hc.two]
  have hs' : s ∈ ints ∧ Poly c s := by
    rcases hs with rfl|rfl
    · exact ⟨ints.zero_mem, Poly.zero _⟩
    · exact ⟨ints.one_mem, Poly.one _⟩
  have cp := Poly.self hc
  have di : D ∈ ints := ints.add_mem ints.one_mem (ints.mul_mem hi (ints.sub_mem hi hs'.1))
  have dp : Poly c D := (Poly.one _).add (cp.mul (by rw [sub_eq_add_neg]; exact cp.add hs'.2.neg hc)) hc
  have hpk : P k = k := hP.near _ (RatDen.of_int hint)
  have hp : D * P z - c * P x = k := by
    simpa only [show P k = P (D * z - c * x) from rfl, map_sub, hP.act D di dp,
      hP.act c hi cp] using hpk
  obtain ⟨r,e,hr,he,hx⟩ := hJ.decomp x
  obtain ⟨t,u,ht,hu,hz⟩ := hJ.decomp z
  have hpz : P z = P (J z) + t := by
    calc
      _ = P (J z + t + u) := congrArg P hz
      _ = _ := by rw [map_add, map_add, hP.near _ (ht.up hbc), hP.far _ (hu.up hbc), add_zero]
  have hpx : P x = P (J x) + r := by
    calc
      _ = P (J x + r + e) := congrArg P hx
      _ = _ := by rw [map_add, map_add, hP.near _ (hr.up hbc), hP.far _ (he.up hbc), add_zero]
  refine ⟨k + c * r - (c - s) * (c * t), ints.sub_mem (ints.add_mem hint (hr.clear hclear))
    (ints.mul_mem (ints.sub_mem hi hs'.1) (ht.clear hclear)), ?_⟩
  have eq : z - (mainOp P c s (J x) + shiftOp P c s (J z)) -
      (k + c * r - (c - s) * (c * t)) = c * e / D := by
    simp only [mainOp, shiftOp, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sub_apply,
      LinearMap.id_apply, smul_eq_mul]
    change z - (c * P (J x) + c / D * (J x - P (J x)) + -(c * (c - s)) * P (J z)) - _ = _
    have hk : D*z - c*x = k := rfl
    have dEq : c * (c - s) = D - 1 := by unfold D; ring
    rw [show (c-s)*(c*t) = c*(c-s)*t by ring, dEq]
    rw [hpz,hpx] at hp
    field_simp
    linear_combination hk + c * hx + (D-1) * hp
  rw [eq, ← mul_div_assoc, mul_left_comm, abs_div, abs_mul, abs_of_pos hc.pos,
    abs_of_pos hd, div_le_iff₀ hd]
  have hsmall : |n * e| * 4 < c := by
    rw [← abs_of_pos (show (0 : ℝ*) < 4 by norm_num), ← abs_mul]
    exact (Poly.mul he (by simpa using Poly.of_std hb 4)).lt hbc
  unfold D
  rcases hs with h|h <;> rw [h] <;> nlinarith [hc.two]
end
end FK.Arc

namespace FK.Arc
noncomputable section
open Hyperreal
abbrev U := hyperfilter ℕ
abbrev Seq (m : ℕ → ℕ) := ∀ i, ZMod (m i)
abbrev N (f : ℕ → ℕ) := ofSeq (fun i ↦ (f i : ℝ))
abbrev Z (f : ℕ → ℤ) := ofSeq (fun i ↦ (f i : ℝ))

lemma Z_mem (f : ℕ → ℤ) : Z f ∈ ints := ⟨f, rfl⟩
lemma N_mem (f : ℕ → ℕ) : N f ∈ ints := ⟨fun i ↦ f i, by simp [N]⟩

lemma N_pos (m : ℕ → ℕ) [∀ i, NeZero (m i)] : 0 < N m := by
  apply (ofSeq_lt_ofSeq (f := fun _ ↦ 0)).mpr
  exact Eventually.of_forall fun i ↦ Nat.cast_pos.mpr (NeZero.pos _)

variable {m : ℕ → ℕ} [∀ i, NeZero (m i)]
def val (x : Seq m) := fun i ↦ ((x i).val : ℤ)
def ang (x : Seq m) := Z (val x) / N m
def scaleBy (a : ℕ → ℤ) (x : Seq m) : Seq m := fun i ↦ (a i : ZMod (m i)) * x i

lemma cast_val (x : Seq m) (i : ℕ) : (val x i : ZMod (m i)) = x i := by simp [val]

lemma ang_eq {x y : Seq m} (h : ∀ᶠ i in U, x i = y i) : ang x = ang y := by
  have hv : Z (val x) = Z (val y) := star_eq.mpr (h.mono fun i hi ↦ by simp [val, hi])
  rw [ang,ang,hv]

lemma ang_lift (x : Seq m) (f : ℕ → ℤ) (h : ∀ i, (f i : ZMod (m i)) = x i) :
    ang x - Z f / N m ∈ ints := by
  have hd (i : ℕ) : (m i : ℤ) ∣ val x i - f i := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp only [Int.cast_sub, cast_val, h, sub_self]
  choose k hk using hd
  have he : Z (val x) - Z f = N m * Z k := by
    change ofSeq (fun i ↦ (val x i : ℝ) - f i) = ofSeq (fun i ↦ (m i : ℝ) * k i)
    exact star_eq.mpr (Eventually.of_forall fun i ↦ by exact_mod_cast hk i)
  rw [ang, ← sub_div, he, mul_div_cancel_left₀ _ (N_pos m).ne']
  exact Z_mem k

lemma ang_add (x y : Seq m) : ang (x+y) - (ang x + ang y) ∈ ints := by
  have h := ang_lift (x+y) (fun i ↦ val x i + val y i) (fun i ↦ by simp [cast_val])
  have he : Z (fun i ↦ val x i + val y i) = Z (val x) + Z (val y) := by
    simp [Z];rfl
  rw [he, add_div] at h
  exact h

lemma ang_scale (a : ℕ → ℤ) (x : Seq m) :
    ang (scaleBy a x) - Z a * ang x ∈ ints := by
  have h := ang_lift (scaleBy a x) (fun i ↦ a i * val x i) (fun i ↦ by simp [cast_val,scaleBy])
  have he : Z (fun i ↦ a i * val x i) = Z a * Z (val x) := by simp [Z];rfl
  rw [he, mul_div_assoc] at h
  exact h

lemma ang_zero : ang (0 : Seq m) = 0 := by
  have hv : Z (val (0 : Seq m)) = 0 := by simp [Z,val];rfl
  rw [ang,hv,zero_div]

def shrink {b n : ℝ*} {J : ℝ* →ₗ[ℚ] ℝ*} (hJ : High b n J) : Seq m →+ ℝ* where
  toFun x := J (ang x)
  map_zero' := by rw [ang_zero,map_zero]
  map_add' x y := by
    have h := hJ.deny _ (RatDen.of_int (ang_add x y))
    rwa [map_sub, map_add, sub_eq_zero] at h

lemma shrink_eq {b n : ℝ*} {J : ℝ* →ₗ[ℚ] ℝ*} (hJ : High b n J)
    {x y : Seq m} (h : ∀ᶠ i in U, x i = y i) :
    shrink hJ x = shrink hJ y := congrArg J (ang_eq h)

lemma shrink_scale {b n : ℝ*} {J : ℝ* →ₗ[ℚ] ℝ*} (hJ : High b n J)
    {a : ℕ → ℤ} (ha : Poly b (Z a)) (x : Seq m) :
    shrink hJ (scaleBy a x) = Z a * shrink hJ x := by
  have h := hJ.deny _ (RatDen.of_int (ang_scale a x))
  rwa [map_sub, hJ.act _ (Z_mem a) ha, sub_eq_zero] at h
end
end FK.Arc

namespace FK.Arc
noncomputable section
open Hyperreal
variable {m q n : ℕ → ℕ} [∀ i, NeZero (m i)] [∀ i, NeZero (q i)]
    [∀ i, NeZero (n i)] {A B R L : ℕ}

lemma nat_hyper (a : ℕ) : ofSeq (fun _ ↦ (a : ℝ)) = (a : ℝ*) :=
  map_natCast Hyperreal.coeRingHom _

lemma scale_eq (hm : ∀ i, m i = q i * n i) : N m = N q * N n := by
  change ofSeq (fun i ↦ (m i : ℝ)) = ofSeq (fun i ↦ (q i : ℝ) * n i)
  exact star_eq.mpr (Eventually.of_forall fun i ↦ by exact_mod_cast hm i)

lemma shrink_mark {b : ℝ*} {J : ℝ* →ₗ[ℚ] ℝ*} (hb : Huge b) (hJ : High b (N n) J)
    (hm : ∀ i, m i = q i * n i) (x : Seq m)
    (h : ∀ᶠ i in U, mark (A * q i) (x i)) : shrink hJ x = 0 := by
  have hs (i : ℕ) : ∃ k : ℤ, (k : ZMod (m i)) = x i ∧
      (mark (A * q i) (x i) → |k| ≤ ↑(A * q i)) := by
    by_cases hi : mark (A * q i) (x i)
    · obtain ⟨k,hk,hx⟩ := hi
      exact ⟨k,hx,fun _ ↦ hk⟩
    · exact ⟨val x i,cast_val _ _,fun hh ↦ (hi hh).elim⟩
  choose f hf hf' using hs
  have hp : |Z f| ≤ A * N q := by
    rw [← nat_hyper]
    change ofSeq (fun i ↦ |(f i : ℝ)|) ≤ ofSeq (fun i ↦ (A : ℝ) * q i)
    exact ofSeq_le_ofSeq.mpr (h.mono fun i hi ↦ by exact_mod_cast hf' i hi)
  have he : Tiny b (N n) (Z f / N m) := by
    unfold Tiny
    rw [scale_eq hm, show N n * (Z f / (N q * N n)) = Z f / N q by
      have hn := N_pos n; have hq := N_pos q; field_simp]
    refine ⟨1, ?_⟩
    rw [abs_div, abs_of_pos (N_pos _), pow_one]
    exact ((div_le_iff₀ (N_pos _)).mpr hp).trans (hb.grow A).le
  have hh := hJ.deny _ (RatDen.of_int (ang_lift x f hf))
  rw [map_sub, hJ.drop _ he, sub_zero] at hh
  exact hh

def letters {p : ℕ} (u : Fin L → ZMod p) (w : Fin B → ZMod p) (Q : ℕ) :=
  fun x ↦ alphabet u w x ∨ mark Q x

lemma shrink_letters {b : ℝ*} {J : ℝ* →ₗ[ℚ] ℝ*} (hb : Huge b) (hJ : High b (N n) J)
    (hm : ∀ i, m i = q i * n i) (u : ∀ i, Fin L → ZMod (m i))
    (w : ∀ i, Fin B → ZMod (m i)) (x : Seq m)
    (h : ∀ᶠ i in U, letters (u i) (w i) (A * q i) (x i)) :
    shrink hJ x = 0 ∨ alphabet (fun j ↦ shrink hJ (fun i ↦ u i j))
      (fun j ↦ shrink hJ (fun i ↦ w i j)) (shrink hJ x) := by
  simp only [letters,alphabet,Ultrafilter.eventually_or,Ultrafilter.eventually_exists_iff] at h
  rcases h with (⟨j,hj⟩|⟨j,hj⟩)|hh
  · exact Or.inr (Or.inl ⟨j,shrink_eq hJ hj⟩)
  · exact Or.inr (Or.inr ⟨j,shrink_eq hJ hj⟩)
  · exact Or.inl (shrink_mark hb hJ hm x hh)

lemma eventual_witness {β : ℕ → Type} [∀ i, Nonempty (β i)] {P : ∀ i, β i → Prop}
    (h : ∀ᶠ i in U, ∃ x, P i x) : ∃ v : ∀ i, β i, ∀ᶠ i in U, P i (v i) := by
  have h' (i : ℕ) : ∃ y, (∃ x, P i x) → P i y := by
    by_cases hi : ∃ x, P i x
    · exact ⟨hi.choose, fun _ ↦ hi.choose_spec⟩
    · exact ⟨Classical.arbitrary _, fun hx ↦ (hi hx).elim⟩
  choose v hv using h'
  exact ⟨v, h.mono hv⟩

lemma shrink_short {b : ℝ*} {J : ℝ* →ₗ[ℚ] ℝ*} (hb : Huge b) (hJ : High b (N n) J)
    (hm : ∀ i, m i = q i * n i) (u : ∀ i, Fin L → ZMod (m i))
    (w : ∀ i, Fin B → ZMod (m i)) (x : Seq m)
    (h : ∀ᶠ i in U, Short R (letters (u i) (w i) (A * q i)) (x i)) :
    Short R (alphabet (fun j ↦ shrink hJ (fun i ↦ u i j))
      (fun j ↦ shrink hJ (fun i ↦ w i j))) (shrink hJ x) := by
  unfold Short at h
  obtain ⟨v,hv⟩ := eventual_witness h
  rw [eventually_and,eventually_all] at hv
  let y := fun j ↦ (fun i ↦ v i j : Seq m)
  refine ⟨fun j ↦ shrink hJ (y j), fun j ↦ ?_, ?_⟩
  · have hj := hv.1 j
    rw [Ultrafilter.eventually_or,Ultrafilter.eventually_or] at hj
    rcases hj with h0|h1|h2
    · exact Or.inl ((shrink_eq hJ (x := y j) (y := 0) h0).trans (map_zero _))
    · exact (shrink_letters hb hJ hm u w (y j) h1).imp_right Or.inl
    · have hh := shrink_letters hb hJ hm u w (-(y j)) h2
      rw [map_neg, neg_eq_zero] at hh
      exact hh.imp_right Or.inr
  · rw [← map_sum]
    apply shrink_eq hJ
    simpa only [Finset.sum_apply, y] using hv.2
end
end FK.Arc

namespace FK.Arc
noncomputable section
open Hyperreal
variable {m q n : ℕ → ℕ} [∀ i, NeZero (m i)] [∀ i, NeZero (q i)]
    [∀ i, NeZero (n i)] {D B : ℕ}

def Rounds (x : ℝ*) (y : Seq m) :=
  ∃ r ∈ ints, ∃ k : ℕ, |N m * (x - ang y - r)| ≤ k

lemma round (m : ℕ → ℕ) [∀ i, NeZero (m i)] (x : ℝ*) : ∃ y : Seq m, Rounds x y := by
  obtain ⟨f,hf⟩ := ofSeq_surjective (N m * x)
  let g := fun i ↦ ⌊f i⌋
  let y : Seq m := fun i ↦ (g i : ZMod (m i))
  refine ⟨y, -(ang y - Z g / N m), ints.neg_mem (ang_lift y g fun _ ↦ rfl), 1, ?_⟩
  rw [show N m * (x - ang y - -(ang y - Z g / N m)) = N m * x - Z g by
    have h := N_pos m;field_simp;ring, ← hf, Nat.cast_one]
  change ofSeq (fun i ↦ |f i - (g i : ℝ)|) ≤ ofSeq (fun _ ↦ 1)
  exact ofSeq_le_ofSeq.mpr (Eventually.of_forall fun i ↦ by
    rw [abs_of_nonneg (sub_nonneg.mpr (Int.floor_le _))]
    exact (sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one _)).le)

lemma Rounds.zero : Rounds 0 (0 : Seq m) :=
  ⟨0,ints.zero_mem,0,by simp [ang_zero]⟩

lemma Rounds.add {x z : ℝ*} {y w : Seq m} (h : Rounds x y) (g : Rounds z w) :
    Rounds (x+z) (y+w) := by
  obtain ⟨r, hr, i, hi⟩ := h
  obtain ⟨s, hs, j, hj⟩ := g
  refine ⟨r+s-(ang (y+w)-(ang y+ang w)), ints.sub_mem (ints.add_mem hr hs)
    (ang_add y w), i+j, ?_⟩
  rw [show x+z-ang (y+w)-(r+s-(ang (y+w)-(ang y+ang w))) =
      (x-ang y-r) + (z-ang w-s) by ring, mul_add, Nat.cast_add]
  exact (abs_add_le _ _).trans (add_le_add hi hj)

lemma Rounds.neg {x : ℝ*} {y : Seq m} (h : Rounds x y) : Rounds (-x) (-y) := by
  obtain ⟨r, hr, i, hi⟩ := h
  have hh := ang_add y (-y)
  rw [add_neg_cancel,ang_zero,zero_sub] at hh
  refine ⟨-r + -(ang y + ang (-y)), ints.add_mem (ints.neg_mem hr) hh, i, ?_⟩
  rwa [show -x-ang (-y)-(-r + -(ang y + ang (-y))) = -(x-ang y-r) by ring, mul_neg, abs_neg]

lemma round_short {ι : Type} {v : ι → ℝ*} {w : ι → Seq m}
    (h : ∀ j, Rounds (v j) (w j)) {x : ℝ*} (hx : Short D (Set.range v) x) :
    ∃ y : Seq m, Rounds x y ∧ ∀ i, Short D (Set.range (fun j ↦ w j i)) (y i) := by
  obtain ⟨u, hu, rfl⟩ := hx
  have ha (j) : ∃ y : Seq m, Rounds (u j) y ∧ ∀ i,
      y i = 0 ∨ (∃ l, w l i = y i) ∨ (∃ l, w l i = -y i) := by
    rcases hu j with hz|⟨l,hl⟩|⟨l,hl⟩
    · rw [hz]
      exact ⟨0,Rounds.zero,fun _ ↦ Or.inl rfl⟩
    · rw [← hl]
      exact ⟨w l,h l,fun _ ↦ Or.inr (Or.inl ⟨l,rfl⟩)⟩
    · have hh : u j = -(v l) := by rw [hl, neg_neg]
      rw [hh]
      exact ⟨-(w l),(h l).neg,fun _ ↦ Or.inr (Or.inr ⟨l,by simp⟩)⟩
  choose y hy hy' using ha
  refine ⟨∑ j, y j, ?_, fun i ↦ ⟨fun j ↦ y j i, fun j ↦ hy' j i, by simp⟩⟩
  generalize (univ : Finset (Fin D)) = s
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty]; exact Rounds.zero
  | insert j s hj ih => rw [sum_insert hj, sum_insert hj]; exact (hy j).add ih

lemma back (hm : ∀ i, m i = q i * n i) (hq : Huge (N q)) {x : ℝ*} {y z : Seq m}
    (hr : Rounds x y) {r : ℝ*} (hi : r ∈ ints) (h : |N n * (ang z - x - r)| ≤ 1/2) :
    ∀ᶠ i in U, mark (q i) (z i - y i) := by
  obtain ⟨s,hs,k,hk⟩ := hr
  obtain ⟨f,hf⟩ := ints.add_mem hi hs
  have h₁ : |N m * (ang z - x - r)| ≤ N q / 2 := by
    rw [scale_eq hm, mul_assoc, abs_mul, abs_of_pos (N_pos _)]
    exact (mul_le_mul_of_nonneg_left h (N_pos _).le).trans_eq (by ring)
  have h₂ : |Z (val z) - Z (val y) - N m * Z f| ≤ N q := by
    rw [show Z f = r+s from hf, show Z (val z) - Z (val y) - N m * (r+s) =
      N m * (ang z - x - r) + N m * (x - ang y - s) by
      have hp := N_pos m; unfold ang; field_simp;ring]
    apply (abs_add_le _ _).trans
    exact (add_le_add h₁ hk).trans (by have hk2 := hq.grow (2*k); push_cast at hk2; linarith)
  change ofSeq (fun i ↦ |(val z i : ℝ) - val y i - m i * (f i : ℝ)|) ≤
    ofSeq (fun i ↦ (q i : ℝ)) at h₂
  filter_upwards [ofSeq_le_ofSeq.mp h₂] with i h'
  refine ⟨val z i - val y i - (m i : ℤ) * f i, by exact_mod_cast h', ?_⟩
  simp [cast_val]

end
end FK.Arc

namespace FK.Arc
noncomputable section
variable {B L R : ℕ}

abbrev Ix (B : ℕ) := Bool × Bool × Bool × (Fin (nGen B) ⊕ Fin B)
def reach (B R : ℕ) := R * spanRad B R + R * spanRad B R

def bit (s : Bool) {F : Type} [Zero F] [One F] : F := if s then 1 else 0

def generators (P : ℝ* →ₗ[ℚ] ℝ*) (a c : ℝ*) (v : Fin (nGen B) → ℝ*)
    (w : Fin B → ℝ*) : Ix B → ℝ* := fun ⟨s,o,t,k⟩ ↦
  let x := Sum.elim v w k
  if o then mainOp P c (bit s) x else shiftOp P c (bit s) ((a - bit t)⁻¹ * x)

lemma expand_letters (u : Fin L → ℝ*) (w : Fin B → ℝ*) (v : Fin (nGen B) → ℝ*)
    (hR : 0 < R) (hv : ∀ j, Short (spanRad B R) (Set.range v) (u j))
    {x : ℝ*} (hx : Short R (alphabet u w) x) :
    Short (R * spanRad B R) (Set.range (Sum.elim v w)) x := by
  refine hx.bind (AddMonoidHom.id ℝ*) ?_
  rintro x (⟨j,rfl⟩|⟨j,rfl⟩)
  · exact (hv j).mono (fun _ ⟨k,h⟩ ↦ ⟨Sum.inl k,h⟩)
  · apply Short.widen _ (show 1 ≤ spanRad B R by unfold spanRad; exact Nat.succ_le_of_lt (by positivity))
    exact Short.one ⟨Sum.inr j,rfl⟩

lemma composed {P J : ℝ* →ₗ[ℚ] ℝ*} {a b c n : ℝ*}
    (ha : Huge a) (hb : Huge b) (hbc : Above b c) (hclear : Clears b c) (hi : c ∈ ints)
    (hP : Split c n P) (hJ : High b n J)
    (u : Fin L → ℝ*) (w : Fin B → ℝ*) (v : Fin (nGen B) → ℝ*)
    (hR : 0 < R) (hv : ∀ j, Short (spanRad B R) (Set.range v) (u j))
    {x z : ℝ*} {s t : Bool} (hint : (1 + c * (c - bit s)) * z - c * x ∈ ints)
    (hx : Short R (alphabet u w) (J x))
    (hz : Short R (alphabet u w) ((a - bit t) * J z)) :
    ∃ f, Short (reach B R) (Set.range (generators P a c v w)) f ∧
      ∃ r ∈ ints, |n * (z - f - r)| ≤ 1/2 := by
  have hs : (bit s : ℝ*) = 0 ∨ (bit s : ℝ*) = 1 := by cases s <;> simp [bit]
  have hne : a - (bit t : ℝ*) ≠ 0 := by
    cases t <;> simp [bit,ha.pos.ne',sub_ne_zero.mpr ha.one.ne']
  refine ⟨_, ?_, recover hb hbc hclear hi hP hJ hs hint⟩
  apply Short.add
  · apply (expand_letters u w v hR hv hx).map (mainOp P c (bit s)).toAddMonoidHom
    rintro _ ⟨k,rfl⟩
    exact ⟨(s,true,t,k),rfl⟩
  · let op := (shiftOp P c (bit s)).toAddMonoidHom.comp (AddMonoidHom.mulLeft (a - bit t)⁻¹)
    have hop : op ((a - bit t) * J z) = shiftOp P c (bit s) (J z) := by
      simp [op, hne]
    rw [← hop]
    apply (expand_letters u w v hR hv hz).map op
    rintro _ ⟨k,rfl⟩
    exact ⟨(s,false,t,k),rfl⟩

def compatible {m : ℕ} (a b : ℕ) (R Q : ℕ) (u : Fin L → ZMod m) (w : Fin B → ZMod m) :=
  ∀ j, Short R (letters u w Q) ((a : ZMod m)*u j) ∧
    Short R (letters u w Q) ((b : ZMod m)*u j)

def recorded {m : ℕ} (a c : ℕ) (R Q : ℕ) (u : Fin L → ZMod m) (w : Fin B → ZMod m)
    (z : ZMod m) :=
  (∃ t : Bool, Short R (letters u w Q) (((a : ZMod m) - bit t)*z)) ∧
  ∃ s : Bool, ∃ x, Short R (letters u w Q) x ∧
    (1 + (c : ZMod m)*(c-bit s))*z = c*x

def small {m : ℕ} (v : Ix B → ZMod m) (R q : ℕ) (z : ZMod m) :=
  ∃ y, Short (reach B R) (Set.range v) y ∧ mark q (z-y)

def compressible (B L R A q m a b c : ℕ) :=
  ∀ u : Fin L → ZMod m, ∀ w : Fin B → ZMod m, compatible a b R (A*q) u w →
    ∃ v : Ix B → ZMod m, ∀ z, recorded a c R (A*q) u w z → small v R q z
end
end FK.Arc

namespace FK.Arc
noncomputable section
open Hyperreal
lemma allseq {β : ℕ → Type} [∀ i, Nonempty (β i)] {P : ∀ i, β i → Prop}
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

variable {m q n a b c : ℕ → ℕ} [∀ i, NeZero (m i)] [∀ i, NeZero (q i)]
    [∀ i, NeZero (n i)] {A B R L : ℕ}

lemma shrink_multiple {J : ℝ* →ₗ[ℚ] ℝ*} (hb : Huge (N b)) (hJ : High (N b) (N n) J)
    (hm : ∀ i, m i = q i * n i) (u : ∀ i, Fin L → ZMod (m i))
    (w : ∀ i, Fin B → ZMod (m i)) (z : Seq m) (ha : Poly (N b) (N a)) (t : Bool)
    (h : ∀ᶠ i in U, Short R (letters (u i) (w i) (A * q i))
      (((a i : ZMod (m i)) - bit t) * z i)) :
    Short R (alphabet (fun j ↦ shrink hJ (fun i ↦ u i j))
      (fun j ↦ shrink hJ (fun i ↦ w i j))) ((N a - bit t) * shrink hJ z) := by
  let g := fun i ↦ (a i : ℤ) - bit t
  have hg : Z g = N a - bit t := by cases t <;> simp [g,bit,Z,N] <;> rfl
  have hp : Poly (N b) (Z g) := by
    rw [hg]
    cases t
    · simpa [bit] using ha
    · simp only [bit, if_true, sub_eq_add_neg]
      exact ha.add (Poly.one _).neg hb
  rw [← hg, ← shrink_scale hJ hp]
  apply shrink_short (A := A) hb hJ hm u w (scaleBy g z)
  exact h.mono fun i hi ↦ by cases t <;> simpa [scaleBy, g, bit] using hi

lemma orbit {s : Bool} (z x : Seq m)
    (h : ∀ᶠ i in U, (1 + (c i : ZMod (m i))*(c i-bit s))*z i = c i*x i) :
    (1 + N c * (N c - bit s)) * ang z - N c * ang x ∈ ints := by
  let f := fun i ↦ (c i : ℤ)
  let g := fun i ↦ (1 : ℤ) + f i * (f i - bit s)
  have hf : Z f = N c := by simp [Z, f, N]
  have hg : Z g = 1 + N c * (N c - bit s) := by
    cases s <;> simp [g, f, bit, Z, N] <;> rfl
  have hh : ang (scaleBy g z) = ang (scaleBy f x) :=
    ang_eq (h.mono fun i hi ↦ by cases s <;> simpa [g, f, scaleBy, bit] using hi)
  have h' := ints.sub_mem (ang_scale f x) (ang_scale g z)
  rw [hh, hg, hf] at h'
  convert h' using 1
  ring

lemma eventual_cover (hm : ∀ i, m i = q i * n i) (hq : Huge (N q))
    (ha : Huge (N a)) (hab : Above (N a) (N b)) (hfree : free (N a) (N b))
    (hbc : Above (N b) (N c)) (hn : Above (N c) (N n)) (hclr : Clears (N b) (N c))
    (hR : 0 < R) :
    ∀ᶠ i in U, compressible B L R A (q i) (m i) (a i) (b i) (c i) := by
  have hb := ha.above hab
  have hc := hb.above hbc
  have hpa := (Poly.self ha).up hab
  obtain ⟨J,hJ⟩ := high_exists hb (N n)
  obtain ⟨P,hP⟩ := split_exists hc hn
  unfold compressible
  apply allseq
  intro u
  apply allseq
  intro w
  let U' := fun j ↦ shrink hJ (m := m) (fun i ↦ u i j)
  let W := fun j ↦ shrink hJ (m := m) (fun i ↦ w i j)
  let pred := fun i ↦ compatible (a i) (b i) R (A*q i) (u i) (w i)
  by_cases he : ∀ᶠ i in U, pred i
  · have h₁ : covers R (N a) U' W := by
      intro j
      simpa only [bit, Bool.false_eq_true, if_false, sub_zero] using
        shrink_multiple hb hJ hm u w (fun i ↦ u i j) hpa false
          (R := R) (A := A) (he.mono fun i hi ↦ by simpa [bit] using (hi j).1)
    have h₂ : covers R (N b) U' W := by
      intro j
      simpa only [bit, Bool.false_eq_true, if_false, sub_zero] using
        shrink_multiple hb hJ hm u w (fun i ↦ u i j) (Poly.self hb) false
          (R := R) (A := A) (he.mono fun i hi ↦ by simpa [bit] using (hi j).2)
    obtain ⟨v,hv⟩ := compress hfree hR h₁ h₂
    let G := generators P (N a) (N c) v W
    choose r hr using fun j ↦ round m (G j)
    have ht : ∀ᶠ i in U, ∀ z, recorded (a i) (c i) R (A*q i) (u i) (w i) z →
        small (fun j ↦ r j i) R (q i) z := by
      apply allseq
      intro z
      let recd := fun i ↦ recorded (a i) (c i) R (A*q i) (u i) (w i) (z i)
      by_cases hrec : ∀ᶠ i in U, recd i
      · unfold recd recorded at hrec
        rw [eventually_and, Ultrafilter.eventually_exists_iff, Ultrafilter.eventually_exists_iff] at hrec
        obtain ⟨⟨t, ht⟩, s, hs⟩ := hrec
        obtain ⟨x,hx⟩ := eventual_witness hs
        rw [eventually_and] at hx
        have hX : Short R (alphabet U' W) (J (ang x)) := shrink_short hb hJ hm u w x hx.1
        have hZ := shrink_multiple hb hJ hm u w z hpa t ht
        obtain ⟨f,hf,k,hk,hk'⟩ := composed ha hb hbc hclr (N_mem _) hP hJ
          U' W v hR hv (orbit z x hx.2) hX hZ
        obtain ⟨y,hy,hy'⟩ := round_short hr hf
        exact (back hm hq hy hk hk').mono fun i hi _ ↦ ⟨y i,hy' i,hi⟩
      · exact (Ultrafilter.eventually_not.mpr hrec).mono fun _ h1 h2 ↦ (h1 h2).elim
    exact ht.mono fun i hi _ ↦ ⟨_,hi⟩
  · exact (Ultrafilter.eventually_not.mpr he).mono fun _ h₁ h₂ ↦ (h₁ h₂).elim

end
end FK.Arc

namespace FK.Arc
noncomputable section
open Hyperreal
variable {f : ℕ → ℕ}

lemma large_nat (f : ℕ → ℕ) (k : ℕ) :
    k < N f ↔ ∀ᶠ i in U, k < f i := by
  rw [← nat_hyper, N, ofSeq_lt_ofSeq]
  simp

lemma bound_nat (f : ℕ → ℕ) (k : ℕ) :
    (N f)^k = ofSeq (fun i ↦ (f i : ℝ)^k) := by
  induction k with
  | zero => simp;rfl
  | succ k ih => simp only [pow_succ, ih];rfl

lemma jump (hf : Huge (N f)) : Above (N f) (N (fun i ↦ f i ^ f i)) := by
  intro d
  rw [bound_nat, N, ofSeq_lt_ofSeq]
  filter_upwards [(large_nat f d).mp (hf.grow d), (large_nat f 1).mp (hf.grow 1)] with i hi hj
  exact_mod_cast Nat.pow_lt_pow_right hj hi

lemma fact_above (hf : Huge (N f)) : Above (N f) (N (fun i ↦ fact (f i))) := by
  intro d
  refine (jump hf d).trans_le (ofSeq_le_ofSeq.mpr (Eventually.of_forall fun i ↦ ?_))
  exact_mod_cast Nat.self_le_factorial _

lemma clears_fact (hf : Huge (N f)) : Clears (N f) (N (fun i ↦ fact (f i))) := by
  rintro x ⟨g,rfl⟩ hx hp
  obtain ⟨k,hk⟩ := hp
  rw [bound_nat] at hk
  change ofSeq (fun i ↦ |(g i : ℝ)|) ≤ ofSeq (fun i ↦ (f i : ℝ)^k) at hk
  have hn : ∀ᶠ i in U, (g i : ℝ) ≠ 0 :=
    Ultrafilter.eventually_not.mpr ((star_eq (f := fun i ↦ (g i : ℝ))
      (g := fun _ ↦ 0)).not.mp hx)
  have hdiv : ∀ᶠ i in U, g i ∣ (fact (f i) : ℤ) := by
    filter_upwards [hn,ofSeq_le_ofSeq.mp hk,(large_nat f k).mp (hf.grow k)] with i hi hm hl
    rw [← Int.natAbs_dvd, Int.natCast_dvd_natCast]
    apply Nat.dvd_factorial
    · have : g i ≠ 0 := by exact_mod_cast hi
      exact Int.natAbs_pos.mpr this
    · apply le_trans _ (Nat.pow_le_pow_right (show 0 < f i by omega) hl.le)
      rw [← Int.ofNat_le, Int.natCast_natAbs]
      exact_mod_cast hm
  let y := fun i ↦ (fact (f i) : ℤ) / g i
  refine ⟨y, (eq_div_iff hx).mpr ?_⟩
  change ofSeq (fun i ↦ (y i : ℝ)*(g i : ℝ)) = ofSeq (fun i ↦ (fact (f i) : ℝ))
  exact star_eq.mpr (hdiv.mono fun i hi ↦ by exact_mod_cast Int.ediv_mul_cancel hi)

lemma modQ_huge (hf : Huge (N f)) : Huge (N (fun i ↦ modQ (f i))) := by
  have hc := hf.above (fact_above hf)
  constructor
  intro d
  rw [large_nat]
  filter_upwards [(large_nat _ _).mp (hc.grow d)] with i hi
  exact hi.trans_le (Nat.le_mul_of_pos_left _ (Nat.mul_pos (by decide : 0 < 256) (show 0 < fact (f i) from Nat.factorial_pos _)))

lemma linearly_free {A D : ℕ} (ha : 10 ≤ A) (hb : 4*A ≤ D) :
    ∀ k u v : ℤ, |k| ≤ 6 → |u| ≤ 2 → |v| ≤ 2 →
      k + u * (A : ℤ) + v * (D : ℤ) = 0 → k = 0 ∧ u = 0 ∧ v = 0 := by
  intro k u v hk hu hv h
  rw [abs_le] at hk hu hv
  rcases hu with ⟨hu,hU⟩
  rcases hv with ⟨hv,hV⟩
  interval_cases u <;> interval_cases v <;> omega

end
end FK.Arc

namespace FK.Arc
noncomputable section

theorem choose_row_sizes (B L R A K : ℕ) (hR : 0 < R) :
    ∃ H a n : ℕ, H = a^a ∧ 10 ≤ H ∧ a ≤ 2*H ∧ 256 ≤ modQ H ∧ K < n ∧
      (∀ k u v : ℤ, |k| ≤ 6 → |u| ≤ 2 → |v| ≤ 2 →
        k + u * (a : ℤ) + v * (H : ℤ) = 0 → k = 0 ∧ u = 0 ∧ v = 0) ∧
      compressible B L R A (modQ H) (modQ H * n) a H (fact H) := by
  let g := fun i : ℕ ↦ i+10
  let f := fun i ↦ g i ^ g i
  let h := fun i ↦ f i ^ f i
  let c := fun i ↦ fact (h i)
  let q := fun i ↦ modQ (h i)
  let n := fun i ↦ c i ^ c i
  let m := fun i ↦ q i * n i
  have hg : Huge (N g) := by
    constructor
    intro k
    rw [large_nat]
    exact ((eventually_gt_atTop k).filter_mono Nat.hyperfilter_le_atTop).mono fun i hi ↦
      by unfold g; omega
  have hf : Huge (N f) := hg.above (jump hg)
  have hh : Huge (N h) := hf.above (jump hf)
  have hc : Huge (N c) := hh.above (fact_above hh)
  have hq : Huge (N q) := modQ_huge hh
  have hn : Huge (N n) := hc.above (jump hc)
  have cp (i) : 0 < c i := Nat.factorial_pos _
  let _ : ∀ i, NeZero (n i) := fun i ↦ ⟨(pow_pos (cp i) _).ne'⟩
  let _ : ∀ i, NeZero (q i) := fun i ↦ ⟨(show 0 < 256 * c i * c i from
    Nat.mul_pos (Nat.mul_pos (by decide) (cp i)) (cp i)).ne'⟩
  let _ : ∀ i, NeZero (m i) := fun i ↦ ⟨Nat.mul_ne_zero (NeZero.ne _) (NeZero.ne _)⟩
  have hfc := indep hg (jump hg) (N_mem f) (jump hf)
  have hev := eventual_cover (m := m) (B := B) (L := L) (A := A) (n := n)
    (fun _ ↦ rfl) hq hf (jump hf) hfc (fact_above hh) (jump hc) (clears_fact hh) hR
  obtain ⟨i,hi,hf',hq',hn'⟩ := (hev.and (((large_nat _ _).mp (hf.grow 10)).and
    (((large_nat _ _).mp (hq.grow 256)).and ((large_nat _ _).mp (hn.grow K))))).exists
  have hbig : 4 * f i ≤ h i := calc
    _ ≤ f i ^ 2 := by nlinarith
    _ ≤ h i := Nat.pow_le_pow_right (by omega : 0 < f i) (by omega)
  exact ⟨h i, f i, n i, rfl, by omega, by omega, hq'.le, hn', linearly_free hf'.le hbig, hi⟩

end
end FK.Arc

namespace FK
noncomputable section
open scoped Classical
variable {p : ℕ} [NeZero p] (Q : ℕ)
local notation "V" => ZMod p
local notation "ψ" => (ZMod.stdAddChar (N := p))

def scale (L : ℕ) := 1 / (4 * (L : ℝ) ^ 2)
def length (L : ℕ) := L ^ 3

def phase (P : V → ℝ) (x : V) := ∑ t, P t * loss t x
def weight (P : V → ℝ) (L : ℕ) (x : V) := (1 - scale L * phase P x) ^ length L
def mass (w : V → ℝ) := ∑ x, w x ^ 2

def heavy (N : ℕ) (P : V → ℝ) (t : V) := 1 < (N : ℝ) * ∑ u ∈ univ.filter (fun u ↦ mark Q (t-u)), P u

def factor (L N : ℕ) (P : V → ℝ) (x t : V) :=
  (1 - scale L) + scale L * (if heavy Q N P t then (ψ (t * x)).re else 0)

def avg (L N : ℕ) (P : V → ℝ) (x : V) := ∑ t, P t * factor Q L N P x t

def truncWeight (L N : ℕ) (P : V → ℝ) (x : V) := (avg Q L N P x) ^ length L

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

lemma weight_zero (P : V → ℝ) (L : ℕ) : weight P L 0 = 1 := by
  simp [weight, phase, loss, AddChar.map_zero_eq_one]

lemma factor_diff {L : ℕ} (hL : 0 < L) (N : ℕ) (P : V → ℝ) (x t : V) :
    |factor Q L N P x t - (1 - scale L)| ≤ scale L := by
  rw [factor, add_sub_cancel_left, abs_mul, abs_of_pos (scale_pos hL)]
  split_ifs
  · exact mul_le_of_le_one_right (scale_pos hL).le
      ((Complex.abs_re_le_norm _).trans (AddChar.norm_apply _ _).le)
  · simpa using (scale_pos hL).le

lemma factor_bounds {L : ℕ} (hL : 0 < L) (N : ℕ) (P : V → ℝ) (x t : V) :
    1 / 2 ≤ factor Q L N P x t ∧ factor Q L N P x t ≤ 1 := by
  obtain ⟨ha, hb⟩ := abs_le.mp (factor_diff Q hL N P x t)
  constructor <;> linarith [scale_le hL]

lemma avg_bounds {L : ℕ} (hL : 0 < L) (N : ℕ) {P : V → ℝ}
    (hp : P ∈ stdSimplex ℝ V) (x : V) :
    1 / 2 ≤ avg Q L N P x ∧ avg Q L N P x ≤ 1 := by
  unfold avg
  constructor
  · calc
      _ = ∑ t, P t * (1 / 2) := by rw [← Finset.sum_mul, hp.2, one_mul]
      _ ≤ _ := Finset.sum_le_sum fun t _ ↦
        mul_le_mul_of_nonneg_left (factor_bounds Q hL N P x t).1 (hp.1 t)
  · calc
      _ ≤ ∑ t, P t := Finset.sum_le_sum fun t _ ↦
        mul_le_of_le_one_right (hp.1 t) (factor_bounds Q hL N P x t).2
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
variable {p : ℕ} [NeZero p] (Q : ℕ)
local notation "V" => ZMod p
local notation "ψ" => (ZMod.stdAddChar (N := p))

def light (N : ℕ) (P : V → ℝ) (t : V) : ℂ := if heavy Q N P t then 0 else P t

lemma split_avg (L N : ℕ) (P : V → ℝ) (hp : P ∈ stdSimplex ℝ V) (x : V) :
    1 - scale L * phase P x - avg Q L N P x = scale L * (ft (light Q N P) x).re := by
  have hv : 1 - scale L * phase P x - avg Q L N P x =
      ∑ t, (P t - scale L * (P t * loss t x) - P t * factor Q L N P x t) := by
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, hp.2, phase, avg]
  rw [hv, ft, Complex.re_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  unfold loss factor light
  rw [mul_comm x]
  split_ifs <;> simp [Complex.mul_re] <;> ring

end
end FK

namespace FK
noncomputable section
variable {p : ℕ} [NeZero p] (Q : ℕ)
local notation "V" => ZMod p

def prodProb {M : ℕ} (P : V → ℝ) (u : Fin M → V) := ∏ i, P (u i)
def prodWeight (L N : ℕ) (P : V → ℝ) (u : Fin (length L) → V) (x : V) :=
  ∏ i, factor Q L N P x (u i)

lemma expectation {M : ℕ} (P f : V → ℝ) :
    ∑ u : Fin M → V, prodProb P u * (∏ i, f (u i)) = (∑ t, P t * f t) ^ M := by
  simpa [prodProb, Finset.prod_mul_distrib] using
    (Fintype.prod_sum (κ := fun _ : Fin M ↦ V) (fun _ t ↦ P t * f t)).symm

lemma prob_norm {M : ℕ} {P : V → ℝ} (hp : P ∈ stdSimplex ℝ V) :
    ∑ u : Fin M → V, prodProb P u = 1 := by
  simpa [hp.2] using expectation (M := M) P fun _ ↦ 1

lemma variance_factor {P : V → ℝ} (hp : P ∈ stdSimplex ℝ V) {L : ℕ} (hL : 0 < L)
    (N : ℕ) (x : V) :
    (1 - 4 * scale L ^ 2) * (∑ t, P t * (factor Q L N P x t) ^ 2) ≤ avg Q L N P x ^ 2 := by
  let d := scale L
  let f := factor Q L N P x
  let A := ∑ t, P t * f t ^ 2
  have he : ∑ t, P t * (f t - (1 - d)) ^ 2 ≤ d ^ 2 := calc
    _ ≤ ∑ t, P t * d ^ 2 := by
      refine Finset.sum_le_sum fun t _ ↦ mul_le_mul_of_nonneg_left ?_ (hp.1 t)
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (factor_diff Q hL N P x t) _
    _ = _ := by rw [← Finset.sum_mul, hp.2, one_mul]
  have hvar : A - 2 * (1 - d) * avg Q L N P x + (1 - d) ^ 2 ≤ d ^ 2 := by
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
        have h : 1 / 2 ≤ f t := (factor_bounds Q hL N P x t).1
        nlinarith
  change (1 - 4 * d ^ 2) * A ≤ _
  nlinarith [sq_nonneg (avg Q L N P x - (1 - d)), mul_le_mul_of_nonneg_right ha (sq_nonneg d)]

lemma variance_pow {P : V → ℝ} (hp : P ∈ stdSimplex ℝ V) {L : ℕ} (hL : 0 < L)
    (N : ℕ) (x : V) :
    (∑ t, P t * (factor Q L N P x t) ^ 2) ^ length L - truncWeight Q L N P x ^ 2 ≤
      truncWeight Q L N P x ^ 2 / L := by
  let A := ∑ t, P t * factor Q L N P x t ^ 2
  have ha : 0 ≤ A := Finset.sum_nonneg fun t _ ↦ mul_nonneg (hp.1 t) (sq_nonneg _)
  have hs : 4 * scale L ^ 2 ≤ 1 := by nlinarith [scale_pos hL, scale_le hL]
  have hi : (1 - 4 * scale L ^ 2) ^ length L * A ^ length L ≤
      truncWeight Q L N P x ^ 2 := by
    rw [← mul_pow, truncWeight, ← pow_mul, Nat.mul_comm (length L), pow_mul]
    exact pow_le_pow_left₀ (mul_nonneg (sub_nonneg.mpr hs) ha) (variance_factor Q hp hL N x) _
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
  nlinarith [sq_nonneg (truncWeight Q L N P x), mul_le_mul_of_nonneg_right hl
    (sq_nonneg (truncWeight Q L N P x))]
end
end FK

namespace FK
noncomputable section
variable {p : ℕ} [NeZero p] (Q : ℕ)
local notation "V" => ZMod p

lemma expected_error {P : V → ℝ} (hp : P ∈ stdSimplex ℝ V) {L : ℕ} (hL : 0 < L)
    (N : ℕ) (x : V) :
    (∑ u, prodProb P u * (truncWeight Q L N P x - prodWeight Q L N P u x) ^ 2) ≤
      truncWeight Q L N P x ^ 2 / L := by
  let z := truncWeight Q L N P x
  let g := fun u ↦ prodWeight Q L N P u x
  have hsum : ∑ u, prodProb P u * g u = z := expectation P (factor Q L N P x)
  have hsq : ∑ u, prodProb P u * (g u) ^ 2 =
      (∑ t, P t * factor Q L N P x t ^ 2) ^ length L := by
    simpa only [g, prodWeight, ← Finset.prod_pow] using
      expectation (M := length L) P (fun t ↦ factor Q L N P x t ^ 2)
  have he (u : Fin (length L) → V) : prodProb P u * (z - g u) ^ 2 =
      prodProb P u * z ^ 2 - 2 * z * (prodProb P u * g u) + prodProb P u * g u ^ 2 := by ring
  change (∑ u, prodProb P u * (z - g u) ^ 2) ≤ z ^ 2 / L
  simp_rw [he]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
    ← Finset.mul_sum, hsum, hsq, prob_norm hp]
  have h : _ - z ^ 2 ≤ z ^ 2 / L := variance_pow Q hp hL N x
  linarith

end
end FK

namespace FK
noncomputable section
variable {p : ℕ} [NeZero p] {N Q n : ℕ}
local notation "V" => ZMod p
local notation "ψ" => (ZMod.stdAddChar (N := p))

lemma weighted_parseval (φ : V → ℝ) (f : V → ℂ) :
    ((∑ x, φ x ^ 2 * ‖ft f x‖ ^ 2 : ℝ) : ℂ) =
    ∑ t, ∑ s, f t * conj (f s) * ft (fun x ↦ (φ x : ℂ)^2) (t-s) := by
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_pow, ← Complex.mul_conj',
    ft, map_sum, map_mul, ← AddChar.map_neg_eq_conj, Finset.sum_mul_sum]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  apply Finset.sum_congr rfl
  intro x _
  rw [sub_mul, mul_comm x t, mul_comm x s, sub_eq_add_neg, AddChar.map_add_eq_mul]
  ring

lemma light_small {P : V → ℝ} (hp : P ∈ stdSimplex ℝ V) (hN : 0 < N)
    {φ : V → ℝ} (ht : ∑ x, φ x ^ 2 ≤ (n : ℝ))
    (hs : ∀ t, ft (fun x ↦ (φ x : ℂ)^2) t ≠ 0 → mark Q t) :
    ∑ x, φ x ^ 2 * ‖ft (light Q N P) x‖ ^ 2 ≤ (n : ℝ) * (N : ℝ)⁻¹ := by
  let F := ft (fun x ↦ (φ x : ℂ)^2)
  let f := light Q N P
  have hF (u) : ‖F u‖ ≤ (n : ℝ) := by
    refine le_trans (norm_sum_le _ _) (le_trans ?_ ht)
    simp only [norm_mul, norm_pow, AddChar.norm_apply, Complex.norm_real, Real.norm_eq_abs,
      sq_abs, mul_one, le_refl]
  have hf (u) : ‖f u‖ ≤ P u := by
    unfold f light
    split_ifs
    · rw [norm_zero];exact hp.1 u
    · exact (Complex.norm_of_nonneg (hp.1 u)).le
  have hpair (t s) : ‖f t * conj (f s) * F (t-s)‖ ≤
      (P t * (n : ℝ)) * (if mark Q (t-s) then P s else 0) := by
    split_ifs with h
    · rw [norm_mul, norm_mul, RCLike.norm_conj, mul_right_comm (P t)]
      exact mul_le_mul (mul_le_mul (hf t) (hf s) (norm_nonneg _) (hp.1 t)) (hF _)
        (norm_nonneg _) (mul_nonneg (hp.1 t) (hp.1 s))
    · have hh : F (t-s) = 0 := Classical.byContradiction fun hz ↦ h (hs _ hz)
      simp [hh]
  have hrow (t) : ‖∑ s, f t * conj (f s) * F (t-s)‖ ≤ P t * (n : ℝ) * (N : ℝ)⁻¹ := by
    by_cases h : heavy Q N P t
    · simp only [f, light, if_pos h, zero_mul, Finset.sum_const_zero, norm_zero]
      exact mul_nonneg (mul_nonneg (hp.1 t) (by positivity)) (by positivity)
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun s _ ↦ hpair t s)).trans ?_)
    rw [← Finset.mul_sum, ← Finset.sum_filter]
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (hp.1 t) (by positivity))
    rw [← one_div, le_div_iff₀ (by positivity : (0:ℝ)<N), mul_comm]
    exact le_of_not_gt h
  calc
    _ = ‖∑ t, ∑ s, f t * conj (f s) * F (t-s)‖ := by
      unfold F
      rw [← weighted_parseval, Complex.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity)]
    _ ≤ ∑ t, P t * (n : ℝ) * (N : ℝ)⁻¹ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun t _ ↦ hrow t)
    _ = _ := by rw [← Finset.sum_mul, ← Finset.sum_mul, hp.2, one_mul]
end
end FK

namespace FK
noncomputable section
variable {p : ℕ} [NeZero p] (Q : ℕ)
local notation "V" => ZMod p
local notation "ψ" => (ZMod.stdAddChar (N := p))

def trim (N : ℕ) (P : V → ℝ) (t : V) := if heavy Q N P t then t else 0

def signs (t : V) : Fin 3 → V := ![0, t, -t]

def spec (L N : ℕ) (P : V → ℝ) (t : V) : Fin 3 → ℂ :=
  let d : ℂ := if heavy Q N P t then (scale L : ℂ) / 2 else 0
  ![1 - scale L, d, d]

lemma expand_factor (L N : ℕ) (P : V → ℝ) (x t : V) :
    (factor Q L N P x t : ℂ) = ∑ j, spec Q L N P t j * ψ (x * signs (trim Q N P t) j) := by
  rw [Fin.sum_univ_three]
  by_cases ht : heavy Q N P t
  · simp only [factor, trim, if_pos ht, Complex.ofReal_add, Complex.ofReal_sub,
      Complex.ofReal_mul, Complex.ofReal_one]
    have he0 : spec Q L N P t 0 = 1 - (scale L : ℂ) := by simp [spec]
    have he1 : spec Q L N P t 1 = (scale L : ℂ)/2 := by simp [spec, ht]
    have he2 : spec Q L N P t 2 = (scale L : ℂ)/2 := by simp [spec, ht]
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
    (prodWeight Q L N P u x : ℂ) =
      ∑ s : Fin (length L) → Fin 3,
        (∏ i, spec Q L N P (u i) (s i)) * ψ (x * ∑ i, signs (trim Q N P (u i)) (s i)) := by
  simp_rw [prodWeight, Complex.ofReal_prod, expand_factor]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Finset.prod_mul_distrib, Finset.mul_sum, char_sum]

end
end FK

namespace FK
noncomputable section
variable {p : ℕ} [NeZero p] {N Q n L : ℕ}
local notation "V" => ZMod p

def baseline (L : ℕ) := (1/2 : ℝ) ^ (2*length L) / (4096*length L)
def wt (φ P : V → ℝ) (L : ℕ) := fun x ↦ φ x * weight P L x

lemma approx_light {P : V → ℝ} (hp : P ∈ stdSimplex ℝ V) (hL : 0 < L)
    (hN : 0 < N) (hN' : (length L : ℝ)^2 * (N : ℝ)⁻¹ ≤ baseline L / L)
    {φ : V → ℝ} (ht : ∑ x, φ x ^ 2 ≤ (n : ℝ))
    (hs : ∀ t, ft (fun x ↦ (φ x : ℂ)^2) t ≠ 0 → mark Q t)
    (hlo : (n : ℝ) * baseline L ≤ mass (wt φ P L)) :
    ∑ x, (wt φ P L x - φ x * truncWeight Q L N P x)^2 ≤ mass (wt φ P L) / L := by
  calc
    _ ≤ ∑ x, (length L : ℝ)^2 * (φ x ^ 2 * ‖ft (light Q N P) x‖ ^ 2) := by
      apply Finset.sum_le_sum
      intro x _
      rw [wt, ← mul_sub, mul_pow, mul_left_comm ((length L : ℝ)^2)]
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      obtain ⟨h1, h2⟩ := phase_factor hL hp x
      obtain ⟨h3, h4⟩ := avg_bounds Q hL N hp x
      rw [← sq_abs, ← mul_pow]
      apply pow_le_pow_left₀ (by positivity)
      refine (gap_pow h1 h2 h3 h4 _).trans ?_
      gcongr
      rw [split_avg Q L N P hp, abs_mul, abs_of_pos (scale_pos hL)]
      exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith [scale_le hL])).trans
        (Complex.abs_re_le_norm _)
    _ ≤ (length L : ℝ)^2 * ((n : ℝ) * (N : ℝ)⁻¹) := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (light_small hp hN ht hs) (sq_nonneg _)
    _ ≤ _ := by
      rw [mul_left_comm ((length L : ℝ)^2)]
      apply (mul_le_mul_of_nonneg_left hN' (Nat.cast_nonneg n)).trans
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right hlo (by positivity)
end
end FK

namespace FK
noncomputable section
variable {p : ℕ} [NeZero p] {N Q n L : ℕ}
local notation "V" => ZMod p

lemma sample_error {P : V → ℝ} (hp : P ∈ stdSimplex ℝ V) (hL : 0 < L)
    (hN : 0 < N) (hN' : (length L : ℝ)^2 * (N : ℝ)⁻¹ ≤ baseline L / L)
    {φ : V → ℝ} (ht : ∑ x, φ x ^ 2 ≤ (n : ℝ))
    (hs : ∀ t, ft (fun x ↦ (φ x : ℂ)^2) t ≠ 0 → mark Q t)
    (hlo : (n : ℝ) * baseline L ≤ mass (wt φ P L)) :
    ∃ u, ∑ x, (wt φ P L x - φ x * prodWeight Q L N P u x)^2 ≤
        10 * mass (wt φ P L) / L := by
  let w := wt φ P L
  let z := fun x ↦ φ x * truncWeight Q L N P x
  let g := fun u x ↦ φ x * prodWeight Q L N P u x
  let E := fun u ↦ ∑ x, (z x - g u x) ^ 2
  have hExp : ∑ u, prodProb P u * E u ≤ mass z / L := by
    unfold E mass
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm, Finset.sum_div]
    refine Finset.sum_le_sum fun x _ ↦ ?_
    simp only [z, g, ← mul_sub, mul_pow, mul_left_comm (prodProb P _), ← Finset.mul_sum]
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (expected_error Q hp hL N x) (sq_nonneg _)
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
  have hd : ∑ x, (w x - z x) ^ 2 ≤ mass w / L := approx_light hp hL hN hN' ht hs hlo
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
variable {p : ℕ} [NeZero p] {Q D : ℕ}
local notation "V" => ZMod p
local notation "ψ" => (ZMod.stdAddChar (N := p))

lemma cloud_support (L N : ℕ) (P : V → ℝ) (u : Fin (length L) → V)
    {φ : V → ℝ} (hh : ∀ t, ft (fun x ↦ (φ x : ℂ)) t ≠ 0 → mark D t)
    (t : V) (ht : t ∉ wide (fun i ↦ trim Q N P (u i)) D) :
    ft (fun x ↦ ((φ x * prodWeight Q L N P u x : ℝ) : ℂ)) t = 0 := by
  simp_rw [ft, Complex.ofReal_mul, expand_prod, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun s _ ↦ ?_
  let c := fun i ↦ signs (trim Q N P (u i)) (s i)
  have hy : -(∑ i, c i) ∈ cloud (fun i ↦ trim Q N P (u i)) := by
    simp only [cloud, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun i ↦ -c i, ?_, by rw [Finset.sum_neg_distrib]⟩
    intro i
    have hsign (a : V) (j : Fin 3) : -signs a j = 0 ∨ -signs a j = a ∨ -signs a j = -a := by
      fin_cases j <;> simp [signs]
    exact hsign _ (s i)
  let d := ∏ i, spec Q L N P (u i) (s i)
  have hz : ft (fun x ↦ (φ x : ℂ)) (t + ∑ i, c i) = 0 := by
    by_contra h
    exact ht (mem_filter.mpr ⟨mem_univ _, _, hy, by simpa using hh _ h⟩)
  simp_rw [← Finset.mul_sum]
  change (∑ x, (φ x : ℂ) * (d * ψ (x * ∑ i, c i)) * ψ (t * x)) = 0
  refine Eq.trans ?_ (show d * ft (fun x ↦ (φ x : ℂ)) (t + ∑ i, c i) = 0 by rw [hz, mul_zero])
  rw [ft, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [add_mul, AddChar.map_add_eq_mul, mul_comm x]
  ring
end
end FK

namespace FK
noncomputable section
variable {p : ℕ} [NeZero p] {r : ℕ}
local notation "V" => ZMod p

def normalizer (w : V → ℝ) := Real.sqrt ((p : ℝ) * mass w)
def amp (w : V → ℝ) (x : V) : ℂ := w x / (normalizer w : ℂ)
def cutFun (C : V → Prop) (f : V → ℂ) (x : V) := if C x then f x else 0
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
  have hp : (0:ℝ) < p := by exact_mod_cast (NeZero.pos p)
  field_simp

omit [NeZero p] in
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

end
end FK

namespace FK
noncomputable section
variable {p : ℕ} [NeZero p]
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
  have hp : (0:ℝ) < p := by exact_mod_cast (NeZero.pos p)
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
open Real
namespace Cut
variable {m : ℕ} [NeZero m]
local notation "ψ" => (ZMod.stdAddChar (N := m))

lemma phase_formula (j : ℤ) :
    ‖(1 : ℂ) - ψ (j : ZMod m)‖ = 2 * |Real.sin (π * j / m)| := by
  have he : (2 * (π : ℂ) * Complex.I * j / m) =
      Complex.I * ((2 * π * j / m : ℝ) : ℂ) := by push_cast; ring
  rw [norm_sub_rev, ZMod.stdAddChar_coe, he, Complex.norm_exp_I_mul_ofReal_sub_one,
    Real.norm_eq_abs, abs_mul, abs_of_pos (show (0:ℝ) < 2 by norm_num),
    show (2 * π * j / m : ℝ) / 2 = π * j / m by ring]

lemma phase_lower (j : ℤ) (h : 2 * |j| ≤ m) :
    4 * |(j : ℝ)| / m ≤ ‖(1 : ℂ) - ψ (j : ZMod m)‖ := by
  have hm : (0 : ℝ) < m := by exact_mod_cast NeZero.pos m
  have hj : 2 * |(j : ℝ)| ≤ m := by exact_mod_cast h
  have h₁ : |π * j / m| ≤ π / 2 := by
    rw [abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos hm, div_le_iff₀ hm]
    nlinarith [mul_le_mul_of_nonneg_left hj Real.pi_pos.le]
  rw [phase_formula]
  calc
    _ = 2 * (2 / π * |π * j / m|) := by
      rw [abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos hm]
      field_simp
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.mul_abs_le_abs_sin h₁) (by norm_num)
end Cut

lemma phase_small {m : ℕ} [NeZero m] (j : ℤ) :
    ‖(1 : ℂ) - ZMod.stdAddChar (j : ZMod m)‖ ≤ 8 * |(j : ℝ)| / m := by
  have hm : (0 : ℝ) < m := by exact_mod_cast NeZero.pos m
  rw [Cut.phase_formula]
  apply (mul_le_mul_of_nonneg_left Real.abs_sin_le_abs (by norm_num : (0 : ℝ) ≤ 2)).trans
  rw [abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos hm, ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ hm.le
  nlinarith [mul_le_mul_of_nonneg_right Real.pi_le_four (abs_nonneg (j : ℝ))]

namespace Cut
variable {m q n T : ℕ} [NeZero m]
local notation "V" => ZMod m
local notation "ψ" => (ZMod.stdAddChar (N := m))

def dir (B : ℕ) (x : V) := (∑ j ∈ range B, ψ (j * x)) / (B : ℂ)

lemma norm_dir (B : ℕ) (x : V) :
    ‖dir B x‖ = ‖∑ j ∈ range B, ψ (j * x)‖ / (B : ℝ) := by simp [dir]

lemma dir_le (B : ℕ) (x : V) : ‖dir B x‖ ≤ 1 := by
  rw [norm_dir]
  rcases Nat.eq_zero_or_pos B with h | h
  · simp [h]
  rw [div_le_iff₀ (by positivity)]
  exact (norm_sum_le _ _).trans (by simp [AddChar.norm_apply])

lemma dir_zero {B : ℕ} (hB : 0 < B) : dir B (0 : V) = 1 := by
  simp only [dir, mul_zero, AddChar.map_zero_eq_one, sum_const, card_range, nsmul_eq_mul,
    mul_one, div_self (Nat.cast_ne_zero.mpr hB.ne' : (B : ℂ) ≠ 0)]

lemma dir_far (hm : m = q * n) (hq : 0 < q) (x : V) (hx : ¬mark n x) :
    ‖dir (16*q) x‖ ≤ 1 / 16 := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast NeZero.pos m
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hmn : (m : ℝ) = q * (n : ℝ) := by exact_mod_cast hm
  have bound : 2 * |x.valMinAbs| ≤ m := by
    have hv := x.valMinAbs_mem_Ioc
    rcases le_total 0 x.valMinAbs with h | h
    · rw [abs_of_nonneg h]
      linarith [hv.2]
    · rw [abs_of_nonpos h]
      linarith [hv.1]
  have hx' : (n : ℝ) ≤ |(x.valMinAbs : ℝ)| := by
    have h : ¬ |x.valMinAbs| ≤ n := fun h ↦ hx ⟨_,h,x.coe_valMinAbs⟩
    exact_mod_cast (lt_of_not_ge h).le
  have hu : (2 : ℝ) ≤ q * ‖1 - ψ x‖ := calc
    _ ≤ (q : ℝ) * (4 * |(x.valMinAbs : ℝ)| / m) := by
      rw [← mul_div_assoc, le_div_iff₀ hm']
      nlinarith [mul_le_mul_of_nonneg_left hx' hq'.le]
    _ ≤ _ := by
      have hh := phase_lower (m := m) _ bound
      rw [ZMod.coe_valMinAbs] at hh
      exact mul_le_mul_of_nonneg_left hh hq'.le
  have hg : (∑ i ∈ range (16*q), ψ (i*x)) * (1 - ψ x) = 1 - ψ x ^ (16*q) := by
    simpa only [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul] using geom_sum_mul_neg (ψ x) (16*q)
  have ht : ‖∑ i ∈ range (16*q), ψ (i*x)‖ * ‖1 - ψ x‖ ≤ 2 := by
    rw [← norm_mul, hg]
    exact (norm_sub_le _ _).trans (by simp [norm_pow, AddChar.norm_apply];norm_num)
  have hh : 0 < ‖1 - ψ x‖ := pos_of_mul_pos_right (by linarith : 0 < (q:ℝ) * ‖1 - ψ x‖) hq'.le
  have hw := le_of_mul_le_mul_right (ht.trans hu) hh
  rw [norm_dir]
  push_cast
  rw [div_le_iff₀ (by positivity)]
  linarith
end Cut
end
end FK

namespace FK.Cut
noncomputable section
variable {m q n T : ℕ} [NeZero m]
local notation "V" => ZMod m
local notation "ψ" => (ZMod.stdAddChar (N := m))

lemma phase_center (hm : m = q*n) (hT : 0 < T)
    {k : ℤ} (hk : |k| ≤ ↑(n / (1024*T))) {j : ℕ} (hj : j < 16*q) :
    1 - 1 / (4 * (T : ℝ)) ≤ (ψ (j * (k : V))).re := by
  have hT' : (0 : ℝ) < T := by exact_mod_cast hT
  have hm' : (0 : ℝ) < m := by exact_mod_cast NeZero.pos m
  have hmn : (m : ℝ) = q * (n : ℝ) := by exact_mod_cast hm
  have hj' : (j : ℝ) ≤ 16 * q := by exact_mod_cast hj.le
  have hk' : (1024 : ℝ) * T * |(k : ℝ)| ≤ n := by
    have h : (1024 * (T : ℤ)) * |k| ≤ n := calc
      _ ≤ (1024 * (T : ℤ)) * ↑(n / (1024*T)) := mul_le_mul_of_nonneg_left hk (by positivity)
      _ ≤ _ := by exact_mod_cast Nat.mul_div_le n (1024*T)
    exact_mod_cast h
  have hp := phase_small (m := m) ((j : ℤ) * k)
  push_cast at hp
  rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)] at hp
  have hh : 8 * ((j : ℝ) * |(k : ℝ)|) / m ≤ 1 / (4 * (T : ℝ)) := by
    rw [div_le_div_iff₀ hm' (by positivity), one_mul, hmn]
    calc
      _ ≤ 8 * (16 * (q : ℝ) * |(k : ℝ)|) * (4 * T) := by gcongr
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hk' (Nat.cast_nonneg (α := ℝ) q)]
  have he := (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans (hp.trans hh))
  rw [Complex.sub_re, Complex.one_re] at he
  linarith

lemma dir_center (hm : m = q*n) (hq : 0 < q) (hT : 0 < T)
    (x : V) (hx : mark (n/(1024*T)) x) :
    1/2 ≤ ‖dir (16*q) x‖ ^ (2*T) := by
  obtain ⟨k, hk, rfl⟩ := hx
  have hh : 1 - 1 / (4 * (T : ℝ)) ≤ ‖dir (16*q) (k : V)‖ := by
    apply le_trans _ ((le_abs_self _).trans (Complex.abs_re_le_norm _))
    rw [dir, Complex.div_natCast_re, Complex.re_sum, le_div_iff₀ (by positivity), mul_comm]
    simpa only [sum_const, card_range, nsmul_eq_mul] using
      (Finset.sum_le_sum (s := range (16*q))
        (fun j hj ↦ phase_center hm hT hk (mem_range.mp hj)))
  have ht : 1 ≤ (T : ℝ) := by exact_mod_cast hT
  have hb : 0 ≤ 1 - 1 / (4 * (T : ℝ)) := by
    rw [sub_nonneg, div_le_iff₀ (by positivity)]
    linarith
  apply le_trans _ (pow_le_pow_left₀ hb hh _)
  rw [sub_eq_add_neg]
  apply le_trans _ (one_add_mul_le_pow (by linarith : -2 ≤ -(1/(4*(T:ℝ)))) (2*T))
  push_cast
  exact le_of_eq (by field_simp;ring)
end
end FK.Cut

namespace FK.Cut
noncomputable section
variable {m B T : ℕ} [NeZero m]
local notation "V" => ZMod m
local notation "ψ" => (ZMod.stdAddChar (N := m))

lemma ratio (B : ℕ) (x : V) :
    ((‖dir B x‖ ^ 2 : ℝ) : ℂ) =
      (∑ j ∈ range B, ∑ k ∈ range B, ψ (((j : V) - k) * x)) / B ^ 2 := by
  rw [Complex.ofReal_pow, ← Complex.mul_conj', dir, map_div₀, map_natCast, div_mul_div_comm,
    map_sum, Finset.sum_mul_sum, ← sq]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  rw [sub_mul, sub_eq_add_neg, AddChar.map_add_eq_mul, AddChar.map_neg_eq_conj]

lemma extend (f : V → ℂ) (B : ℕ) (t : V) :
    ft (fun x ↦ f x * (‖dir B x‖ ^ 2 : ℝ)) t =
      (∑ j ∈ range B, ∑ k ∈ range B, ft f (t + (j - k))) / B ^ 2 := by
  simp only [ft,ratio,← mul_div_assoc,div_mul_eq_mul_div, ← Finset.sum_div]
  congr 1
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
  rw [add_mul,AddChar.map_add_eq_mul]
  ring

lemma ft_one (t : V) : ft (fun _ : V ↦ 1) t = if t = 0 then (m : ℂ) else 0 := by
  simpa only [ft,one_mul,mul_comm t] using orth t

lemma support (B T : ℕ) (t : V) (h : ft (fun x : V ↦ ((‖dir B x‖ ^ (2*T) : ℝ) : ℂ)) t ≠ 0) :
    mark (T*B) t := by
  induction T generalizing t with
  | zero =>
    simp only [Nat.mul_zero,pow_zero,Complex.ofReal_one,ft_one] at h
    have ht : t = 0 := by by_contra h₀;exact h (if_neg h₀)
    exact ⟨0,by simp, by simp [ht]⟩
  | succ T ih =>
    simp only [Nat.mul_succ,pow_add,Complex.ofReal_mul,extend] at h
    obtain ⟨j,hj,hj'⟩ := Finset.exists_ne_zero_of_sum_ne_zero (div_ne_zero_iff.mp h).1
    obtain ⟨k,hk,hk'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hj'
    obtain ⟨s,hs,he⟩ := ih _ hk'
    refine ⟨s - ((j:ℤ) - k),?_,?_⟩
    · have ht : |(j:ℤ) - k| ≤ B := by
        rw [abs_le]
        have hj₀ := mem_range.mp hj
        have hk₀ := mem_range.mp hk
        omega
      rw [Nat.succ_mul,Nat.cast_add]
      exact (abs_sub _ _).trans (add_le_add hs ht)
    · push_cast
      rw [he]
      ring

lemma dir_l2 {B : ℕ} (hB : 0 < B) (hBm : B ≤ m) :
    ∑ x : V, ‖dir B x‖ ^ 2 = (m : ℝ) / B := by
  have he := extend (fun _ : V ↦ 1) B 0
  simp only [ft_one,zero_add,one_mul] at he
  have hh (j : ℕ) (hj : j ∈ range B) :
      (∑ k ∈ range B, if (j:V) - k = 0 then (m:ℂ) else 0) = m := by
    rw [Finset.sum_eq_single_of_mem j hj]
    · simp
    intro k hk hkj
    refine if_neg (sub_ne_zero.mpr fun h ↦ hkj ?_)
    have hv := congrArg ZMod.val h
    simpa only [ZMod.val_natCast_of_lt (lt_of_lt_of_le (mem_range.mp hj) hBm),
      ZMod.val_natCast_of_lt (lt_of_lt_of_le (mem_range.mp hk) hBm)] using hv.symm
  rw [Finset.sum_congr rfl hh,Finset.sum_const,card_range,nsmul_eq_mul] at he
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum,Complex.ofReal_div,Complex.ofReal_natCast,Complex.ofReal_natCast]
  have hb : (B : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hB.ne'
  simpa only [ft,zero_mul,AddChar.map_zero_eq_one,mul_one,
    show (B : ℂ) * m / B ^ 2 = m / (B : ℂ) by field_simp] using he
end
end FK.Cut

namespace FK
noncomputable section
open Cut in
theorem smooth {m q n T : ℕ} [NeZero m] (hm : m = q * n) (hq : 256 ≤ q)
    (hn : 1024 * T ≤ n) (hT : 0 < T) :
    ∃ φ : ZMod m → ℝ, Smooth n q T φ ∧
      ∀ t, ft (fun x ↦ ((φ x)^2 : ℂ)) t ≠ 0 → mark (2 * spanQ T q) t := by
  have hq' : 0 < q := by omega
  have hB : 0 < 16*q := by omega
  have hb : 16*q ≤ m := by rw [hm,mul_comm q]; exact Nat.mul_le_mul_right _ (by omega)
  let φ : ZMod m → ℝ := fun x ↦ ‖dir (16*q) x‖ ^ (2*T)
  have hu : ∑ x : ZMod m, ‖dir (16*q) x‖^2 ≤ n := by
    rw [dir_l2 hB hb,div_le_iff₀ (by positivity),hm]
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) q,Nat.cast_nonneg (α := ℝ) n]
  have hl (x : ZMod m) : φ x ≤ ‖dir (16*q) x‖^2 :=
    pow_le_pow_of_le_one (norm_nonneg _) (dir_le _ _) (by omega)
  have ht (x : ZMod m) : 0 ≤ φ x := by unfold φ; positivity
  have hh (x : ZMod m) : φ x ≤ 1 := pow_le_one₀ (norm_nonneg _) (dir_le _ _)
  refine ⟨φ,⟨ht,hh,?_,dir_center hm hq' hT,?_,?_,?_⟩,?_⟩
  · simp [φ,dir_zero hB]
  · exact le_trans (Finset.sum_le_sum fun x _ ↦
      (sq_le (ht x) (hh x)).trans (hl x)) hu
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right hu
      (by positivity : (0:ℝ) ≤ (1/16 : ℝ)^(2*T)))
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun x _ ↦ ?_
    split_ifs with hx
    · simp only [zero_pow (by decide : 2 ≠ 0)];positivity
    · rw [sq (φ x)]
      exact mul_le_mul (hl x) (pow_le_pow_left₀ (norm_nonneg _) (dir_far hm hq' x hx) _)
        (ht x) (sq_nonneg _)
  · intro t h
    simpa only [spanQ,show T*(16*q) = 16*T*q by ring] using support (16*q) T t h
  · intro t h
    have hf : (fun x ↦ ((φ x)^2 : ℂ)) =
        (fun x : ZMod m ↦ ((‖dir (16*q) x‖^(2*(2*T)) : ℝ) : ℂ)) := by
      funext x
      rw [show 2*(2*T) = (2*T)*2 by ring, pow_mul _ (2*T)]
      simp only [φ,Complex.ofReal_pow]
    rw [hf] at h
    rw [spanQ, show 2*(16*T*q) = (2*T)*(16*q) by ring]
    exact support _ _ t h
end
end FK

namespace FK.Row
noncomputable section

def colourings {k : ℕ} (a : Fin k → ℤ) := {r : ℕ | ∃ col : ℕ → Fin r,
    ∀ x : Fin k → ℕ, (∀ i, 0 < x i) → (∀ i j, col (x i) = col (x j)) →
      ∑ i, a i * x i ≠ 0}

/-- Colour by the first nonzero base-p digit. The positions of minimal
valuation in a monochromatic solution would give a vanishing subsum. -/
lemma finite_colouring {k : ℕ} [NeZero k] (a : Fin k → ℤ)
    (ha : ¬ Green21.RadoCondition a) : (colourings a).Nonempty := by
  let b := fun I : Finset (Fin k) ↦ (∑ i ∈ I, a i).natAbs
  obtain ⟨p, hbig, hp⟩ := Nat.exists_infinite_primes (univ.sup b + 1)
  let _ : Fact p.Prime := ⟨hp⟩
  have hex (n : ℕ) : ∃ e u : ℕ, 0 < n → ¬ p ∣ u ∧ n = p ^ e * u := by
    by_cases hn : 0 < n
    · obtain ⟨e,u,h⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn.ne' p hp.ne_one
      exact ⟨e,u,fun _ ↦ h⟩
    · exact ⟨0,0,fun h ↦ (hn h).elim⟩
  choose e u hu using hex
  let col := fun n ↦ (⟨(u n : ZMod p).val, ZMod.val_lt _⟩ : Fin p)
  refine ⟨p,col,?_⟩
  intro x hx heq he
  obtain ⟨j,_,hj⟩ := univ.exists_min_image (fun i ↦ e (x i)) univ_nonempty
  let v := e (x j)
  let I := univ.filter (fun i ↦ e (x i) = v)
  have hI : I.Nonempty := ⟨j,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  let y := fun i ↦ (p : ℤ) ^ (e (x i) - v) * (u (x i) : ℤ)
  have hxy (i) : (x i : ℤ) = (p : ℤ) ^ v * y i := by
    unfold y
    rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le (hj i (mem_univ _))]
    exact_mod_cast (hu _ (hx i)).2
  have hy : ∑ i, a i * y i = 0 := by
    apply mul_left_cancel₀ (pow_ne_zero v (by exact_mod_cast hp.ne_zero : (p : ℤ) ≠ 0))
    rw [mul_zero, ← he, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hxy, mul_left_comm]
  have hz (i) : (y i : ZMod p) = if e (x i) = v then (u (x j) : ZMod p) else 0 := by
    unfold y
    push_cast
    split_ifs with h
    · rw [h,Nat.sub_self,pow_zero,one_mul]
      exact ZMod.val_injective p (congrArg Fin.val (heq i j))
    · have hn : e (x i) - v ≠ 0 := Nat.sub_ne_zero_of_lt
        (lt_of_le_of_ne (hj i (mem_univ _)) (Ne.symm h))
      rw [ZMod.natCast_self, zero_pow hn, zero_mul]
  have hs : ((∑ i ∈ I, a i : ℤ) : ZMod p) = 0 := by
    apply mul_right_cancel₀ (show (u (x j) : ZMod p) ≠ 0 from
      (ZMod.natCast_eq_zero_iff _ _).not.mpr (hu _ (hx j)).1)
    rw [zero_mul,Int.cast_sum,Finset.sum_mul]
    have hcast := congrArg (fun z : ℤ ↦ (z : ZMod p)) hy
    simpa only [Int.cast_sum, Int.cast_mul, Int.cast_zero, hz, mul_ite, mul_zero,
      Finset.sum_mul, I, Finset.sum_filter] using hcast
  have hdiv := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hs
  have hb := Finset.le_sup (f := b) (mem_univ I)
  exact ha ⟨I,hI,Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hdiv
    (show b I < p from Nat.lt_of_le_of_lt hb hbig)⟩

lemma colour_bound {k r : ℕ} [NeZero k] (a : Fin k → ℤ)
    (ha : ¬ Green21.RadoCondition a) (h : Green21.minColours a ≤ r) :
    r ∈ colourings a := by
  have hmin : Green21.minColours a ∈ colourings a := Nat.sInf_mem (finite_colouring a ha)
  obtain ⟨col,hc⟩ := hmin
  exact ⟨fun n ↦ Fin.castLE h (col n),
    fun x hx hh ↦ hc x hx (fun i j ↦ Fin.castLE_injective h (hh i j))⟩

end
end FK.Row

namespace FK.Row
noncomputable section

def row (c A D : ℤ) := coeff (1+c*c) (c*A) (c*D) c

def independent (A D : ℤ) :=
  ∀ k u v : ℤ, |k| ≤ 6 → |u| ≤ 2 → |v| ≤ 2 →
    k + u*A + v*D = 0 → k = 0 ∧ u = 0 ∧ v = 0

lemma multiplicities {c A D : ℤ} (hc : 10 ≤ c) (hfree : independent A D)
    {x y z u v w : ℤ} (hx : 0 ≤ x ∧ x ≤ 2) (hy : 0 ≤ y ∧ y ≤ 2)
    (hz : 0 ≤ z ∧ z ≤ 2) (hu : 0 ≤ u ∧ u ≤ 2)
    (hv : 0 ≤ v ∧ v ≤ 2) (hw : 0 ≤ w ∧ w ≤ 2)
    (he : (x-y)*(1+c*c) + c*(-(x+z+v)+(z-u)*A+(v-w)*D) = 0) :
    x+y+z+u+v+w = 0 := by
  have hdiv : c ∣ x-y := by
    refine ⟨-((x-y)*c+(-(x+z+v)+(z-u)*A+(v-w)*D)), ?_⟩
    linear_combination he
  have hxy := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hdiv (by omega)
  rw [hxy,zero_mul,zero_add] at he
  have h := (mul_eq_zero.mp he).resolve_left (by omega)
  obtain ⟨hk,hl,hm⟩ := hfree _ _ _ (by rw [abs_le]; omega) (by rw [abs_le]; omega)
    (by rw [abs_le]; omega) h
  omega

lemma no_rado {c A D : ℤ} (hc : 10 ≤ c) (hfree : independent A D) :
    ¬ Green21.RadoCondition (row c A D) := by
  rintro ⟨I,hi,he⟩
  let f := fun i : Fin 12 ↦ if i ∈ I then (1 : ℤ) else 0
  have h (i j : Fin 12) : 0 ≤ f i + f j ∧ f i + f j ≤ 2 := by
    unfold f
    split_ifs <;> norm_num
  have hh : ∑ i, f i * row c A D i = 0 := by
    simpa [f, ite_mul, ← Finset.sum_filter] using he
  have h0 := multiplicities hc hfree (h 0 2) (h 1 3) (h 4 6) (h 5 7) (h 8 10) (h 9 11)
  have ha : ∑ i, f i = 0 := by
    simp only [Fin.sum_univ_ofNat]
    apply Eq.trans _ (h0 ?_)
    · ring
    · simp only [Fin.sum_univ_ofNat] at hh
      change f 0 * (1+c*c-c) + f 1 * (-(1+c*c)) + f 2 * (1+c*c-c) + f 3 * (-(1+c*c)) +
        f 4 * (c*A-c) + f 5 * (-(c*A)) + f 6 * (c*A-c) + f 7 * (-(c*A)) +
        f 8 * (c*D-c) + f 9 * (-(c*D)) + f 10 * (c*D-c) + f 11 * (-(c*D)) = 0 at hh
      linear_combination hh
  have hpos : 0 < ∑ i, f i := by
    simpa [f, ← Finset.sum_filter] using (show (0 : ℤ) < I.card by exact_mod_cast hi.card_pos)
  exact hpos.ne' ha

lemma row_cast {m : ℕ} (c A D : ℤ) (i : Fin 12) : (row c A D i : ZMod m) =
    coeff (1 + (c:ZMod m) * c) (c * (A:ZMod m)) (c * (D:ZMod m)) c i := by
  fin_cases i <;> norm_num [row,coeff]

lemma row_bound {c A D : ℤ} (hc : 10 ≤ c) (ha : 0 ≤ A ∧ A ≤ 2*c)
    (hd : 0 ≤ D ∧ D ≤ 2*c) (i : Fin 12) : |row c A D i| ≤ 4*c*c := by
  have hp : 0 ≤ c := by omega
  have hcc : 1+c ≤ c*c := by nlinarith
  have ha₀ := mul_nonneg hp ha.1
  have hd₀ := mul_nonneg hp hd.1
  have ha' : c*A ≤ 2*c*c := by nlinarith [mul_le_mul_of_nonneg_left ha.2 hp]
  have hd' : c*D ≤ 2*c*c := by nlinarith [mul_le_mul_of_nonneg_left hd.2 hp]
  fin_cases i <;> rw [abs_le] <;> norm_num [row, coeff] <;> constructor <;> linarith

end
end FK.Row

namespace FK
noncomputable section
namespace Row

lemma no_wrap {m n H : ℕ} [NeZero m] (hm : m = modQ H * n)
    {a x : Fin 12 → ℤ} (ha : ∀ i, |a i| ≤ 4*(fact H : ℤ)*fact H)
    (hx : ∀ i, |x i| ≤ (n:ℤ))
    (hs : ∑ i, (a i : ZMod m)*(x i : ZMod m) = 0) : ∑ i, a i*x i = 0 := by
  have hd : (m:ℤ) ∣ ∑ i, a i*x i :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by simpa only [Int.cast_sum,Int.cast_mul] using hs)
  have hm' : (m:ℤ) = 256*(fact H:ℤ)*fact H*n := by
    exact_mod_cast (show m = 256 * fact H * fact H * n from hm)
  have hb : |∑ i, a i*x i| < (m : ℤ) := calc
    _ ≤ ∑ i, |a i*x i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin 12, 4*(fact H:ℤ)*fact H*n := by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul]
      exact mul_le_mul (ha i) (hx i) (abs_nonneg _) (by positivity)
    _ < _ := by
      simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
      have hp : (0 : ℤ) < m := by exact_mod_cast (NeZero.pos m)
      norm_num
      linarith
  apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd
  rw [← Int.ofNat_lt, Int.natCast_natAbs, Int.natCast_natAbs,abs_of_nonneg (Int.natCast_nonneg m)]
  exact hb

def side (z : ℤ) : Fin 2 := if z < 0 then 0 else 1
def sign (s : Fin 2) : ℤ := if s = 0 then -1 else 1

lemma unsigned (z : ℤ) : (z.natAbs : ℤ) = sign (side z) * z := by
  rw [Int.natCast_natAbs]
  by_cases hz : z < 0
  · simp [sign, side, hz, abs_of_neg hz]
  · simp [sign, side, hz, abs_of_nonneg (not_lt.mp hz)]

variable {m n : ℕ}

def rep (n : ℕ) (x : ZMod m) := if h : mark n x then h.choose else (0:ℤ)

lemma rep_spec {x : ZMod m} (hx : mark n x) : |rep n x| ≤ n ∧ (rep n x : ZMod m) = x := by
  rw [rep,dif_pos hx]
  exact hx.choose_spec

end Row

end
end FK

namespace FK
noncomputable section
open Row in
/-- Lift to the short interval and retain the sign as in Lynn Hughes'
argument for the 32-variable integer equation. -/
theorem lift_row (B : ℕ)
    {H A D n m : ℕ} [NeZero m] (hm : m = modQ H * n)
    (hH : 10 ≤ H) (hA : A ≤ 2*H) (hD : D ≤ 2*H)
    (hfree : ∀ k u v : ℤ, |k| ≤ 6 → |u| ≤ 2 → |v| ≤ 2 →
        k + u * (A : ℤ) + v * (D : ℤ) = 0 → k = 0 ∧ u = 0 ∧ v = 0)
    (hB : Green21.minColours (row (fact H) A D) ≤ B) :
    ∃ τ : ZMod m → Fin (2 * B + 1), avoidsAll
      (1 + (fact H : ZMod m) * (fact H : ZMod m)) ((fact H : ZMod m) * (A : ZMod m))
      ((fact H : ZMod m) * (D : ZMod m)) (fact H : ZMod m) τ n := by
  have hH' : H ≤ fact H := (Nat.le_self_pow (by omega : H ≠ 0) H).trans (Nat.self_le_factorial _)
  have hc : 10 ≤ (fact H : ℤ) := by exact_mod_cast (hH.trans hH')
  let a := row (fact H) A D
  have ha : ¬ Green21.RadoCondition a := no_rado hc hfree
  have hb : ∀ i, |a i| ≤ 4*(fact H : ℤ)*fact H :=
    row_bound hc (by omega) (by omega)
  obtain ⟨col,hcol⟩ := colour_bound a ha hB
  let code (x : ZMod m) := (side (rep n x), col (rep n x).natAbs)
  let τ := fun x : ZMod m ↦ (finProdFinEquiv (code x)).castSucc
  refine ⟨τ,?_⟩
  intro i y hy hs
  let z := fun j ↦ rep n (y j)
  have hz (j) : |z j| ≤ n ∧ (z j : ZMod m) = y j := rep_spec (hy j).2.2
  have hpos (j) : 0 < (z j).natAbs := by
    apply Int.natAbs_pos.mpr
    intro he
    exact (hy j).1 (by rw [← (hz j).2, he, Int.cast_zero])
  have heq (j k) : code (y j) = code (y k) := by
    apply finProdFinEquiv.injective
    exact Fin.castSucc_injective _ (((hy j).2.1).trans (hy k).2.1.symm)
  have hc' : ∑ j, (a j : ZMod m)*(z j : ZMod m) = 0 := by
    refine Eq.trans (Finset.sum_congr rfl fun j _ ↦ ?_) hs
    rw [(hz j).2]
    simp only [a,row_cast,Int.cast_natCast]
  have ht := no_wrap hm hb (fun j ↦ (hz j).1) hc'
  apply hcol (fun j ↦ (z j).natAbs) hpos (fun j k ↦ congrArg Prod.snd (heq j k))
  rw [← mul_zero (sign (side (z 0))), ← ht, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hside : side (z j) = side (z 0) := congrArg Prod.fst (heq j 0)
  rw [unsigned, hside, mul_left_comm]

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

variable {p : ℕ} [NeZero p]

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

lemma shifted_small {m n q T : ℕ} [NeZero m] (hm : m = q*n) (hT : 0 < T)
    {x y z : ZMod m} (hx : mark (n / (1024*T)) x) (hz : mark q (z-y))
    (hy : ‖(1 : ℂ) - ZMod.stdAddChar (y*x)‖ ≤ 1/(2*T : ℝ)) :
    ‖(1 : ℂ) - ZMod.stdAddChar (z*x)‖ ≤ 1/(T : ℝ) := by
  obtain ⟨u,hu,rfl⟩ := hx
  obtain ⟨v,hv,hv'⟩ := hz
  have hvb : |(v : ℝ)| ≤ q := by exact_mod_cast hv
  have hub : |(u : ℝ)| * (1024*T) ≤ n := by
    have hu' : u.natAbs ≤ n/(1024*T) := by
      rwa [← Int.ofNat_le, Int.natCast_natAbs]
    have hi : (u.natAbs : ℝ) * (1024*T) ≤ n := by
      exact_mod_cast (Nat.le_div_iff_mul_le (by positivity)).mp hu'
    rw [← Int.cast_natCast (R := ℝ) u.natAbs, Int.natCast_natAbs, Int.cast_abs] at hi
    exact hi
  apply (norm_sub_le_norm_sub_add_norm_sub _ (ZMod.stdAddChar (y * (u : ZMod m))) _).trans
  rw [norm_sub_rev (ZMod.stdAddChar (y*(u : ZMod m))), ← Bohr.unit_diff, ← sub_mul, ← hv',
    ← Int.cast_mul]
  have hh : 8 * |((v*u : ℤ) : ℝ)| / m ≤ 1 / (2*T : ℝ) := by
    have hm' : 0 < (m : ℝ) := by exact_mod_cast NeZero.pos m
    rw [Int.cast_mul, abs_mul, div_le_div_iff₀ hm' (by positivity), one_mul, hm, Nat.cast_mul]
    have huq := mul_le_mul hvb hub (by positivity) (by positivity)
    nlinarith [Nat.cast_nonneg (α := ℝ) q, Nat.cast_nonneg (α := ℝ) n,
      mul_nonneg (Nat.cast_nonneg (α := ℝ) q) (Nat.cast_nonneg (α := ℝ) n)]
  apply (add_le_add hy ((phase_small _).trans hh)).trans
  exact le_of_eq (by ring)

theorem bohr {p n q R T : ℕ} [NeZero p] {ι : Type} [Fintype ι]
    (hm : p = q*n) (hq : 256 ≤ q) (hn : 0 < n) (hT : 0 < T) (u : ι → ZMod p) :
    ∃ X : Finset (ZMod p),
      (n : ℝ) ≤ 1024*T * (#X * ((8 * ((R + 1) * (2*T)) + 1 : ℕ) : ℝ) ^ (2 * Fintype.card ι)) ∧
      ∀ x ∈ X, mark (n / (1024*T)) x ∧
        ∀ z y, Short R (Set.range u) y → mark q (z-y) →
          ‖(1 : ℂ) - ZMod.stdAddChar (z*x)‖ ≤ 1/(T : ℝ) := by
  let N := (R + 1) * (2*T)
  let M := n/(1024*T) + 1
  have hm' : M ≤ p := by
    have h := Nat.div_le_self n (1024*T)
    unfold M
    rw [hm]
    nlinarith
  have hpos : 0 < N := by unfold N; positivity
  let g := fun i : Fin M ↦ (i.val : ZMod p)
  have hg : Function.Injective g := by
    intro i j h
    have h' := congrArg ZMod.val h
    apply Fin.ext
    simpa only [g,ZMod.val_natCast, Nat.mod_eq_of_lt (i.isLt.trans_le hm'),
      Nat.mod_eq_of_lt (j.isLt.trans_le hm')] using (show (g i).val = (g j).val from h')
  let f := fun (x : Fin M) (i : ι) ↦ Bohr.mark N (u i * g x)
  obtain ⟨x₀, hc⟩ := Bohr.many f
  let Y := univ.filter (fun y ↦ f y = f x₀)
  refine ⟨Y.image (fun y ↦ g y - g x₀), ?_, ?_⟩
  · have hM : n ≤ 1024*T*M := by
      unfold M
      rw [Nat.mul_add, Nat.mul_one]
      have hh := Nat.mod_add_div n (1024*T)
      have hj := Nat.mod_lt n (show 0 < 1024*T by positivity)
      omega
    rw [card_image_of_injective _ (fun _ _ he ↦ hg (sub_left_inj.mp he))]
    apply le_trans (b := (1024:ℝ)*T*M) (by exact_mod_cast hM)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    simpa only [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin,
      Nat.cast_pow, Nat.cast_mul, pow_mul, sq, Y, N] using hc
  intro x hx
  obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
  have hx' : mark (n/(1024*T)) (g y - g x₀) := by
    refine ⟨(y.val : ℤ) - x₀.val, ?_, by simp [g]⟩
    have hy := y.isLt
    have hx := x₀.isLt
    unfold M at hy hx
    rw [abs_le]
    omega
  refine ⟨hx', fun z t ht hz ↦ shifted_small hm hT hx' hz ?_⟩
  have he := (mem_filter.mp hy).2
  have hb (i : ι) :
      ‖(1 : ℂ) - ZMod.stdAddChar (u i * (g y - g x₀))‖ ≤ 1 / (N : ℝ) := by
    rw [mul_sub]
    exact Bohr.mark_close hpos (congrFun he i)
  obtain ⟨w, hw, rfl⟩ := ht
  rw [sum_mul]
  refine le_trans (Bohr.sum_char (fun i ↦ w i * (g y - g x₀)) univ) ?_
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
variable {p : ℕ} [NeZero p] {L q n : ℕ}
local notation "V" => ZMod p

lemma mass_positive {φ : V → ℝ} (hφ : φ 0 = 1) (P : V → ℝ) (L : ℕ) :
    0 < mass (wt φ P L) := by
  refine lt_of_lt_of_le ?_ (Finset.single_le_sum (f := fun x ↦ (wt φ P L x)^2)
    (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ 0))
  simp [wt, hφ, weight_zero]

lemma baseline_pos (hL : 0 < L) : 0 < baseline L := by
  unfold baseline length
  positivity

lemma weight_lower (hm : p = q*n) (hq : 256 ≤ q) (hn : 0 < n)
    (hL : 0 < L) {P : V → ℝ} (hp : P ∈ stdSimplex ℝ V) {φ : V → ℝ}
    (hφ : Smooth n q (length L) φ) : (n : ℝ) * baseline L ≤ mass (wt φ P L) := by
  obtain ⟨X,hX,hx⟩ := bohr (R := 0) (T := length L) hm hq hn (pow_pos hL 3)
    (0 : Fin 0 → V)
  simp only [Fintype.card_fin, mul_zero, pow_zero, mul_one] at hX
  have ht : 0 < (length L : ℝ) := by unfold length; positivity
  calc
    _ ≤ (1024*(length L : ℝ)*#X) * baseline L :=
      mul_le_mul_of_nonneg_right hX (baseline_pos hL).le
    _ = ∑ _x ∈ X, (1/2 * (1/2 : ℝ)^length L)^2 := by
      rw [sum_const, nsmul_eq_mul, baseline, Nat.mul_comm 2 (length L), pow_mul]
      field_simp
      ring
    _ ≤ ∑ x ∈ X, wt φ P L x ^ 2 := by
      apply Finset.sum_le_sum
      intro x hx'
      have h := hφ.center x (hx x hx').1
      have h' := (phase_factor hL hp x).1
      unfold wt weight
      gcongr
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun x _ _ ↦ sq_nonneg _

lemma tiny_tail {T : ℕ} (hT : 4 ≤ T) :
    (1/16 : ℝ)^(2*T) ≤ (1/2 : ℝ)^(2*T) / (4096*T) / 4 := by
  have hh : 4096 * (T:ℝ) * 4 ≤ 64^T := by
    induction T, hT using Nat.le_induction with
    | base => norm_num
    | succ i hi ih =>
      have h : (4 : ℝ) ≤ i := by exact_mod_cast hi
      rw [Nat.cast_succ, pow_succ]
      linarith
  rw [div_div] 
  calc
    _ = (1/2:ℝ)^(2*T) / 64^T := by
      rw [pow_mul, pow_mul, ← div_pow]
      norm_num
    _ ≤ _ := by gcongr

lemma tail_bound {φ P : V → ℝ} (hφ : Smooth n q (length L) φ)
    (hp : P ∈ stdSimplex ℝ V) (hL : 0 < L) (hL' : 4 ≤ length L) :
    (∑ x, (if mark n x then (0:ℝ) else wt φ P L x)^2) ≤ (n : ℝ) * baseline L / 4 := by
  refine le_trans ?_ (hφ.tail.trans ?_)
  · apply Finset.sum_le_sum
    intro x _
    split_ifs
    · exact le_rfl
    have hh := phase_factor hL hp x
    have hw : weight P L x ≤ 1 := pow_le_one₀ (by linarith [hh.1]) hh.2
    have hw' : 0 ≤ weight P L x := pow_nonneg (by linarith [hh.1]) _
    rw [wt, mul_pow]
    exact mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ hw' hw)
  · rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (tiny_tail hL') (by positivity)

end
end FK

namespace FK
noncomputable section
variable {p : ℕ} [NeZero p] {r n : ℕ}
local notation "V" => ZMod p

lemma cls_total {w : V → ℝ} (hw : 0 < mass w) (hw0 : w 0 = 1) (τ : V → Fin r) (n : ℕ) :
    (∑ i, ∑ t, ‖ft (cutFun (cls τ i n) (amp w)) t‖ ^ 2) =
      1 - (1 + ∑ x, (if mark n x then (0:ℝ) else w x)^2) / mass w := by
  simp_rw [ft_norm, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  have hf (x : V) : ∑ i, ‖cutFun (cls τ i n) (amp w) x‖ ^ 2 =
      ‖amp w x‖ ^ 2 - ((if x = 0 then ‖amp w 0‖ ^ 2 else 0) +
        (if mark n x then (0:ℝ) else w x)^2 / (p * mass w)) := by
    by_cases hx : x = 0
    · have hz : mark n (0 : V) := ⟨0,by simp,by simp⟩
      simp [hx,hz,cutFun,cls]
    rw [Finset.sum_eq_single (τ x)]
    · by_cases h : mark n x <;> simp [hx, h, cutFun, cls, norm_amp hw]
    · intro j _ hj
      simp [cutFun, cls, Ne.symm hj]
    · simp
  simp_rw [hf, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_div]
  rw [mul_sub, ← ft_norm, ft_amp hw]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true, norm_amp hw, hw0, one_pow]
  have hp : (0:ℝ) < p := by exact_mod_cast NeZero.pos p
  field_simp

lemma large_class {w : V → ℝ} (hw : 4 ≤ mass w) (hw0 : w 0 = 1) (τ : V → Fin r)
    (ht : (∑ x, (if mark n x then (0:ℝ) else w x)^2) ≤ mass w / 4)
    {α : ℝ} (hα : r * α < (1:ℝ) / 2) :
    ∃ i, α ≤ ∑ t, ‖ft (cutFun (cls τ i n) (amp w)) t‖ ^ 2 := by
  by_contra! hh
  have hwp : 0 < mass w := by linarith
  have hs : (∑ i, ∑ t, ‖ft (cutFun (cls τ i n) (amp w)) t‖ ^ 2) ≤ ∑ _ : Fin r, α :=
    Finset.sum_le_sum fun i _ ↦ (hh i).le
  rw [cls_total hwp hw0 τ, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at hs
  have h : (1 + ∑ x, (if mark n x then (0:ℝ) else w x)^2) / mass w ≤ 1 / 2 :=
    (div_le_iff₀ hwp).mpr (by linarith)
  linarith
end
end FK

namespace FK
noncomputable section

/-- Greedily remove one heavy translate. Every other heavy translate either
meets it, or keeps its entire mass for the next round. -/
theorem pack {p B R : ℕ} [NeZero p] {δ : ℝ} (hδ : 0 < δ)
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
variable {p : ℕ} [NeZero p] {N Q : ℕ}
local notation "V" => ZMod p

lemma heavy_list {P : V → ℝ} (hP : P ∈ stdSimplex ℝ V) (hN : 0 < N) (Q : ℕ) :
    ∃ u : Fin (N+1) → V, (∀ i, u i = 0 ∨ 0 < P (u i)) ∧
      ∀ t, heavy Q N P t → ∃ i, Short 5 (mark Q) (t-u i) := by
  let δ := (1:ℝ) / N
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  have h : ∑ x, P x < ((N+1 : ℕ):ℝ) * δ := by
    rw [hP.2, Nat.cast_add, Nat.cast_one]
    unfold δ
    field_simp
    linarith
  obtain ⟨w, hw⟩ := pack (R := 1) (by unfold δ; positivity) (mark Q) P hP.1 h
  let near := fun i z ↦ 0 < P z ∧ Short 3 (mark Q) (w i - z)
  have rep (i) : ∃ z, (z = 0 ∨ 0 < P z) ∧ ((∃ x, near i x) → near i z) := by
    by_cases hh : ∃ x, near i x
    · obtain ⟨x,hx⟩ := hh
      exact ⟨x, Or.inr hx.1, fun _ ↦ hx⟩
    · exact ⟨0, Or.inl rfl, fun he ↦ (hh he).elim⟩
  choose u hu hu' using rep
  refine ⟨u,hu,fun t ht ↦ ?_⟩
  have ha : δ < ∑ z ∈ univ.filter (fun z ↦ mark Q (t-z)), P z := by
    rw [show δ = 1 / (N:ℝ) from rfl, div_lt_iff₀ hn, mul_comm]
    exact ht
  obtain ⟨i,hi⟩ := hw t (ha.trans_le
    (Finset.sum_le_sum_of_subset_of_nonneg (fun z hz ↦ mem_filter.mpr
      ⟨mem_univ _, Short.one (mem_filter.mp hz).2⟩) fun z _ _ ↦ hP.1 z))
  obtain ⟨x,hx,hx'⟩ : ∃ x ∈ univ.filter (fun z ↦ mark Q (t-z)), 0 < P x := by
    by_contra! hh
    exact (lt_trans (show 0 < δ by unfold δ; positivity) ha).not_ge (Finset.sum_nonpos hh)
  have he : near i x := by
    refine ⟨hx',?_⟩
    rw [show w i - x = -(t-w i) + (t-x) by abel]
    exact hi.neg.add (Short.one (mem_filter.mp hx).2)
  refine ⟨i,?_⟩
  rw [show t - u i = t - w i + (w i - u i) by abel]
  exact hi.add (hu' i ⟨x,he⟩).2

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
variable {p : ℕ} [NeZero p]
local notation "V" => ZMod p

def radius (M : ℕ) := 1024 * (M+1)^3

def volume (a b d c : V) (K : V → ℝ) : ℝ :=
  ∑ t, K ((a - c) * t) ^ 2 * K ((b - c) * t) ^ 2 * K ((d - c) * t) ^ 2

def Peak (a b d c : V) (K : V → ℝ) : Prop :=
  ∀ x y z : V, (∑ t, K ((a - c) * t - x) ^ 2 * K ((b - c) * t - y) ^ 2 *
    K ((d - c) * t - z) ^ 2) ≤ volume a b d c K

structure Kernel (a b d c : V) (R : ℕ) (S : V → Prop) (H : Finset V) (J K : V → ℝ) : Prop where
  nonneg : ∀ v, 0 ≤ K v
  lower : ∀ v, 0 ≤ J v
  support : ∀ v, K v ≠ 0 → Short R S v
  shift : ∀ v, ∀ w ∈ H, J v ≤ K (v - w)
  pos : 0 < volume a b d c J
  scale : volume a b d c K ≤ 2 * volume a b d c J
  gram : Peak a b d c K

/-
The box kernel is inspired by Lynn Hughes' proof of the failure of Rado's
boundedness conjecture (https://github.com/LynnAnalytics/Green21-Palomar).
For three pairs with two copies each, the comparison is a Gram matrix
inequality on a sixfold product. Decomposing a larger box into translates
of the initial interval gives a uniform scale bound even in groups with
zero divisors.
-/
namespace Boxes

variable {I : Type} [Fintype I]

def corr (f : I → V) (t : V) : ℝ :=
  #{ij : I × I | f ij.1 - f ij.2 = t}

omit [NeZero p] in
lemma nn (f : I → V) (t : V) : 0 ≤ corr f t := by
  unfold corr
  positivity

omit [NeZero p] in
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

def vec (f : I → V) (x y z : V) : ((V × V) × (V × V)) × (V × V) → ℝ :=
  let X := fun v ↦ wt f (v + x)
  let Y := fun v ↦ wt f (v + y)
  let Z := fun v ↦ wt f (v + z)
  tensor (tensor (tensor X X) (tensor Y Y)) (tensor Z Z)

lemma dot_vec (f : I → V) (s t r x y w : V) :
    ∑ z, vec f s t r z * vec f x y w z =
      corr f (s - x) ^ 2 * corr f (t - y) ^ 2 * corr f (r - w) ^ 2 := by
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

lemma gram (a b d c : V) (f : I → V) : Peak a b d c (corr f) := by
  intro x y w
  let F := fun t : V ↦ vec f ((a - c) * t) ((b - c) * t) ((d - c) * t)
  let G := fun t : V ↦ vec f ((a - c) * t + x) ((b - c) * t + y) ((d - c) * t + w)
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

lemma triple (f g h : I → ℝ) :
    (∑ i, f i) * (∑ i, g i) * (∑ i, h i) =
      ∑ z : (I × I) × I, f z.1.1 * g z.1.2 * h z.2 := by
  simp only [Fintype.sum_prod_type, ← Finset.mul_sum, ← Finset.sum_mul]

lemma majorant {a b d c : V} {K : V → ℝ} (hg : Peak a b d c K)
    (v : I → V) (w : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (G : V → ℝ) (hn : ∀ x, 0 ≤ G x) (h : ∀ x, G x ≤ ∑ i, K (x - v i)^2 * w i) :
    (∑ t, G ((a - c) * t) * G ((b - c) * t) * G ((d - c) * t)) ≤
       volume a b d c K * (∑ i, w i)^3 := by
  let A := fun x ↦ ∑ i, K (x - v i)^2 * w i
  have ha (x) : 0 ≤ A x := (hn x).trans (h x)
  calc
    _ ≤ ∑ t, A ((a - c) * t) * A ((b - c) * t) * A ((d - c) * t) := by
      refine sum_le_sum fun t _ ↦ mul_le_mul ?_ (h _) (hn _) (mul_nonneg (ha _) (ha _))
      exact mul_le_mul (h _) (h _) (hn _) (ha _)
    _ ≤ _ := by
      simp only [A, pow_succ, pow_zero, one_mul, triple]
      rw [Finset.sum_comm, Finset.mul_sum]
      refine sum_le_sum fun i _ ↦ ?_
      have hd := mul_le_mul_of_nonneg_right (hg (v i.1.1) (v i.1.2) (v i.2))
        (mul_nonneg (mul_nonneg (hw i.1.1) (hw i.1.2)) (hw i.2))
      refine le_trans ?_ hd
      rw [Finset.sum_mul]
      refine le_of_eq (sum_congr rfl fun t _ ↦ ?_)
      ring

lemma volume_lower [Nonempty I] (a b d c : V) (f : I → V) :
    1 ≤ volume a b d c (corr f) := by
  have hc : 1 ≤ corr f 0 := by
    unfold corr
    let i := Classical.arbitrary I
    exact_mod_cast Finset.one_le_card.mpr ⟨(i, i), mem_filter.mpr ⟨mem_univ _, sub_self _⟩⟩
  refine le_trans ?_ (Finset.single_le_sum (s := univ)
    (f := fun t ↦ corr f ((a - c) * t) ^ 2 * corr f ((b - c) * t) ^ 2 *
      corr f ((d - c) * t) ^ 2)
    (fun _ _ ↦ by positivity) (mem_univ (0 : V)))
  simp only [mul_zero]
  exact one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hc) (one_le_pow₀ hc)) (one_le_pow₀ hc)

def layer {J : Type} (s : J → V) (f : I → V) (x : J × I) := s x.1 + f x.2

omit [NeZero p] in
lemma expand {J : Type} [Fintype J] (s : J → V) (f : I → V) (x : V) :
    corr (layer s f) x = ∑ ij : J × J, corr f (x - (s ij.1 - s ij.2)) := by
  simp only [count, Fintype.sum_prod_type, layer]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ ↦ sum_congr rfl fun k _ ↦ sum_congr rfl fun l _ ↦ ?_
  congr 1
  exact propext (by constructor <;> intro h <;> linear_combination h)

lemma volume_upper {J : Type} [Fintype J] (a b d c : V) (s : J → V) (f : I → V) :
    volume a b d c (corr (layer s f)) ≤ volume a b d c (corr f) * (Fintype.card J : ℝ)^12 := by
  let D := (Fintype.card (J × J) : ℝ)
  have h (x : V) : corr (layer s f) x ^ 2 ≤
      ∑ ij : J × J, corr f (x - (s ij.1 - s ij.2))^2 * D := by
    rw [expand, ← Finset.sum_mul, mul_comm]
    exact sq_sum_le_card_mul_sum_sq
  refine le_trans (majorant (gram a b d c f) (fun ij : J × J ↦ s ij.1 - s ij.2)
    (fun _ ↦ D) (fun _ ↦ by unfold D; positivity)
    (fun x ↦ corr (layer s f) x ^ 2) (fun _ ↦ sq_nonneg _) h) ?_
  simp only [D, Finset.sum_const, card_univ, nsmul_eq_mul, Fintype.card_prod, Nat.cast_mul]
  exact le_of_eq (by ring)

end Boxes
end
end FK

namespace FK
noncomputable section
variable {p : ℕ} [NeZero p]
local notation "V" => ZMod p

namespace Boxes

lemma good_scale {M : ℕ} (hM : 0 < M) (v : ℕ → ℝ) (lo : 0 < v 0)
    (hi : ∀ N, v N ≤ v 0 * ((N + 1 : ℕ) : ℝ) ^ (M * 12)) :
    ∃ N < 256 * M ^ 2, v (N + 1) ≤ 2 * v N := by
  let D := 256 * M ^ 2
  have hbase : D + 1 ≤ 2 ^ (9 + 2 * M) := by
    rw [pow_add, Nat.mul_comm 2 M, pow_mul]
    have hle := Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := M)).le 2
    unfold D
    have hm : 1 ≤ M ^ 2 := Nat.one_le_pow _ _ hM
    omega
  have hlt : (D + 1) ^ (M * 12) < 2 ^ D := calc
    _ ≤ (2 ^ (9 + 2 * M)) ^ (M * 12) := Nat.pow_le_pow_left hbase _
    _ < 2 ^ D := by
      rw [← pow_mul]
      apply Nat.pow_lt_pow_right (by decide)
      unfold D
      nlinarith
  by_contra! h
  have hlow (n : ℕ) (hn : n ≤ D) : v 0 * (2 : ℝ) ^ n ≤ v n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', mul_left_comm]
      exact (mul_le_mul_of_nonneg_left (ih (Nat.le_of_succ_le hn))
        (by norm_num : (0 : ℝ) ≤ 2)).trans (h n hn).le
  exact (not_lt_of_ge ((hlow D le_rfl).trans (hi D)))
    (mul_lt_mul_of_pos_left (by exact_mod_cast hlt) lo)

variable {M N Q : ℕ}

abbrev Box (M N : ℕ) := Fin M → Fin (N + 1)
abbrev Block (M N : ℕ) := Box M N × Fin (N + 1)
abbrev Cell (M N Q : ℕ) := Block M N × Fin Q

def word (u : Fin M → V) (N : ℕ) (i : Box M N) : V :=
  ∑ k, ((i k).val : V) * u k

def center (u : Fin M → V) (N Q : ℕ) (i : Block M N) : V :=
  word u N i.1 + (i.2.val : V) * (Q : V)

def tile (u : Fin M → V) (N Q : ℕ) : Cell M N Q → V :=
  layer (center u N Q) (fun k : Fin Q ↦ k.val)

lemma growth (a b d c : V) (u : Fin M → V) (N Q : ℕ) :
    volume a b d c (corr (tile u N Q)) ≤
      volume a b d c (corr (tile u 0 Q)) * ((N + 1 : ℕ) : ℝ) ^ ((M + 1) * 12) := by
  have he : corr (tile u 0 Q) = corr (fun k : Fin Q ↦ (k.val : V)) := by
    funext x
    rw [tile, expand]
    have hc (i : Block M 0) : center u 0 Q i = 0 := by simp [center, word]
    simp only [hc, sub_self, sub_zero, Finset.sum_const, card_univ, nsmul_eq_mul]
    simp [Block, Box]
  rw [he, pow_mul]
  refine (volume_upper a b d c (center u N Q) (fun k : Fin Q ↦ (k.val : V))).trans_eq ?_
  rw [show Fintype.card (Block M N) = (N + 1) ^ (M + 1) by simp [Block, Box, pow_succ],
    Nat.cast_pow]

omit [NeZero p] in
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

omit [NeZero p] in
lemma support (Q : ℕ) (S : V → Prop) (u : Fin M → V) (hu : ∀ i, u i = 0 ∨ S (u i))
    (hN : N ≤ 256 * (M+1)^2) (v : V) (hv : corr (tile u N Q) v ≠ 0) :
    Short (radius M) (alphabet S Q) v := by
  have hc : 0 < #{ij : Cell M N Q × Cell M N Q | tile u N Q ij.1 - tile u N Q ij.2 = v} := by
    unfold corr at hv
    exact Nat.pos_of_ne_zero (by exact_mod_cast hv)
  obtain ⟨⟨⟨⟨i, r⟩, k⟩, ⟨⟨j, s⟩, l⟩⟩, hi⟩ := Finset.card_pos.mp hc
  obtain ⟨_, rfl⟩ := Finset.mem_filter.mp hi
  have hu' (t) : u t = 0 ∨ alphabet S Q (u t) := (hu t).imp_right Or.inl
  have hs : Short (M * N) (alphabet S Q) (word u N i - word u N j) := by
    rw [word, word, ← Finset.sum_sub_distrib]
    exact Short.sum fun t ↦ piece _ _ (hu' t) (i t) (j t)
  have hq : alphabet S Q (Q : V) := Or.inr ⟨Q, by simp, by simp⟩
  have hk : alphabet S Q ((k.val : V) - (l.val : V)) := by
    refine Or.inr ⟨(k.val : ℤ) - (l.val : ℤ), ?_, by simp⟩
    rw [abs_le]
    constructor <;> omega
  change Short _ _ (word u N i + (r.val : V) * (Q : V) + (k.val : V) -
      (word u N j + (s.val : V) * (Q : V) + (l.val : V)))
  rw [add_sub_add_comm, add_sub_add_comm]
  apply Short.widen ((hs.add (piece _ _ (Or.inr hq) r s)).add (Short.one hk))
  unfold radius
  have h := Nat.mul_le_mul_left (M+1) hN
  nlinarith

end Boxes
end
end FK

namespace FK
noncomputable section
variable {p : ℕ} [NeZero p]
local notation "V" => ZMod p
namespace Boxes
variable {M N Q : ℕ}

def bump (d : Fin M → Fin 2) (i : Box M N) : Box M (N + 1) :=
  fun k ↦ ⟨(i k).val + (d k).val, by omega⟩

lemma bump_inj (d : Fin M → Fin 2) : Function.Injective (bump (N := N) d) := by
  intro i j h
  funext k
  exact Fin.ext (Nat.add_right_cancel (congrArg Fin.val (congrFun h k)))

omit [NeZero p] in
lemma bump_word (u : Fin M → V) (d : Fin M → Fin 2) (i : Box M N) :
    word u (N + 1) (bump d i) = word u N i + ∑ k, ((d k).val : V) * u k := by
  simp [word, bump, add_mul, Finset.sum_add_distrib]

def slide (a : Fin (Q+1)) (x : Fin (N+1) × Fin Q) : Fin (N+2) × Fin Q :=
  finProdFinEquiv.symm ⟨(finProdFinEquiv x).val + a.val, by
    have hb : (N+2)*Q = (N+1)*Q + Q := Nat.succ_mul _ _
    rw [hb]
    have hh := (finProdFinEquiv x).isLt
    omega⟩

lemma slide_idx (a : Fin (Q+1)) (x : Fin (N+1) × Fin Q) :
    (finProdFinEquiv (slide a x)).val = (finProdFinEquiv x).val + a.val := by
  rw [slide, Equiv.apply_symm_apply]

lemma slide_inj (a : Fin (Q+1)) : Function.Injective (slide (N := N) a) := by
  intro x y h
  have he := slide_idx a x
  rw [h, slide_idx] at he
  exact finProdFinEquiv.injective (Fin.ext (Nat.add_right_cancel he.symm))

def moveCell (d : Fin M → Fin 2) (a : Fin (Q+1)) (x : Cell M N Q) : Cell M (N+1) Q :=
  let y := slide a (x.1.2, x.2)
  ((bump d x.1.1, y.1), y.2)

lemma moveCell_inj (d : Fin M → Fin 2) (a : Fin (Q+1)) :
    Function.Injective (moveCell (N := N) d a) := by
  intro x y h
  have h1 : bump d x.1.1 = bump d y.1.1 := congrArg (fun z ↦ z.1.1) h
  have h2 : slide a (x.1.2, x.2) = slide a (y.1.2, y.2) :=
    congrArg (fun z : Cell M (N+1) Q ↦ (z.1.2, z.2)) h
  have he := slide_inj a h2
  have h3 := congrArg Prod.snd he
  exact Prod.ext (Prod.ext (bump_inj d h1) (congrArg Prod.fst he)) h3

omit [NeZero p] in
lemma tile_move (u : Fin M → V) (d : Fin M → Fin 2) (a : Fin (Q+1)) (x : Cell M N Q) :
    tile u (N+1) Q (moveCell d a x) =
      tile u N Q x + (∑ k, ((d k).val : V) * u k) + a.val := by
  let y := slide a (x.1.2, x.2)
  have he : y.2.val + Q * y.1.val = x.2.val + Q * x.1.2.val + a.val :=
    slide_idx a (x.1.2, x.2)
  have hev : (y.2.val : V) + (Q : V) * y.1.val = (x.2.val : V) + (Q : V) * x.1.2.val + a.val :=
    by simpa only [Nat.cast_add, Nat.cast_mul] using congrArg (Nat.cast : ℕ → V) he
  change word u (N+1) (bump d x.1.1) + (y.1.val : V) * Q + y.2.val =
    word u N x.1.1 + (x.1.2.val : V) * Q + x.2.val + _ + _
  rw [bump_word]
  linear_combination hev

lemma shift (u : Fin M → V) (N : ℕ) (v w : V) (hw : w ∈ wide u Q) :
    corr (tile u N Q) v ≤ corr (tile u (N + 1) Q) (v - w) := by
  obtain ⟨z, hz, e, he, hw'⟩ := (mem_filter.mp hw).2
  simp only [cloud, mem_filter, mem_univ, true_and] at hz
  obtain ⟨c, hc, hcz⟩ := hz
  have choose_shift (k : Fin M) : ∃ l r : Fin 2,
      (l.val : V) * u k - (r.val : V) * u k = -(c k) := by
    rcases hc k with h | h | h
    · exact ⟨0, 0, by simp [h]⟩
    · exact ⟨0, 1, by simp [h]⟩
    · exact ⟨1, 0, by simp [h]⟩
  choose l r hlr using choose_shift
  rw [abs_le] at he
  let a : Fin (Q+1) := ⟨(-e).toNat, by omega⟩
  let b : Fin (Q+1) := ⟨e.toNat, by omega⟩
  have hab : (a.val : V) - b.val = -(e : V) := by
    have h' : (a.val : ℤ) - b.val = -e := by simp only [a,b]; omega
    simpa only [Int.cast_sub, Int.cast_neg, Int.cast_natCast] using congrArg (Int.cast : ℤ → V) h'
  unfold corr
  apply Nat.cast_le.mpr
  apply Finset.card_le_card_of_injOn (fun ij ↦ (moveCell l a ij.1, moveCell r b ij.2))
  · rintro ⟨i,j⟩ hij
    have hij' : tile u N Q i - tile u N Q j = v := (Finset.mem_filter.mp hij).2
    refine Finset.mem_filter.mpr ⟨mem_univ _, ?_⟩
    change tile u (N+1) Q (moveCell l a i) - tile u (N+1) Q (moveCell r b j) = _
    rw [tile_move, tile_move, add_sub_add_comm, add_sub_add_comm, hij', hab,
      ← Finset.sum_sub_distrib]
    simp_rw [hlr, Finset.sum_neg_distrib, hcz, hw']
    ring
  · intro x _ y _ h
    exact Prod.ext (moveCell_inj l a (congrArg Prod.fst h))
      (moveCell_inj r b (congrArg Prod.snd h))

end Boxes

open Boxes in
theorem kernel_exists (a b d c : V) {M Q : ℕ} (hQ : 0 < Q)
    (S : V → Prop) (u : Fin M → V) (hu : ∀ i, u i = 0 ∨ S (u i)) :
    ∃ J K : V → ℝ, Kernel a b d c (radius M) (alphabet S Q) (wide u Q) J K := by
  let _ : NeZero Q := ⟨hQ.ne'⟩
  let v := fun n ↦ volume a b d c (corr (tile u n Q))
  have hv (N) : 0 < v N := zero_lt_one.trans_le (volume_lower a b d c _)
  obtain ⟨N, hN, hscale⟩ := good_scale (Nat.succ_pos M) v (hv 0)
    (fun n ↦ growth a b d c u n Q)
  exact ⟨corr (tile u N Q), corr (tile u (N + 1) Q),
    nn _, nn _, support Q S u hu (Nat.succ_le_of_lt hN), shift u N,
    hv N, hscale, gram a b d c _⟩
end
end FK

namespace FK
noncomputable section
variable {p : ℕ} [NeZero p]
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

lemma W_pair (j c t : V) (K : V → ℝ) (F : V → ℂ) :
    pair j c t K F = W K F ((j - c) * t) (fun z ↦ F (z + c*t)) := by
  unfold pair W
  rw [← Equiv.sum_comp (Equiv.subLeft ((j - c) * t))]
  apply sum_congr rfl
  intro z _
  simp only [Equiv.subLeft_apply, sub_sub_cancel]
  rw [show j * t - ((j - c) * t - z) = z + c*t by ring]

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

lemma basic (j c t : V) (K : V → ℝ) (F : V → ℂ) (hF : (∑ z, ‖F z‖ ^ 2) ≤ 1) :
    ‖(P K F ((j - c) * t) : ℂ)‖ ^ 2 ≤ M K F ((j - c) * t) ∧
    ‖pair j c t K F‖ ^ 2 ≤ M K F ((j - c) * t) := by
  rw [← W_self, W_pair]
  have ht : ∑ z : V, ‖F (z + c*t)‖ ^ 2 ≤ 1 :=
    (Equiv.sum_comp (Equiv.addRight (c*t)) (fun z ↦ ‖F z‖ ^ 2)).le.trans hF
  exact ⟨(W_bound _ _ _ _).trans (mul_le_of_le_one_right (M_nonneg ..) hF),
         (W_bound _ _ _ _).trans (mul_le_of_le_one_right (M_nonneg ..) ht)⟩

lemma miss {K : V → ℝ} {R : ℕ} {S : V → Prop} (F : V → ℂ) (j c t : V)
    (hs : ∀ v, K v ≠ 0 → Short R S v) {δ : ℝ} (h : ¬hits δ R S F j c t) :
    ‖(P K F ((j - c) * t) : ℂ)‖ ^ 2 ≤ M K F ((j - c) * t) * δ ∧
    ‖pair j c t K F‖ ^ 2 ≤ M K F ((j - c) * t) * δ := by
  rw [← W_self, W_pair]
  have h0 := W_local F ((j - c) * t) 0 hs
  simp only [add_zero] at h0
  have h1 := W_local F ((j - c) * t) (c*t) hs
  rw [show (j - c) * t + c*t = j * t by ring] at h1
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
    {δ : ℝ} (hd : 0 ≤ δ) (c t : V) (he : (∑ z : V, ‖F z - F (z + c*t)‖ ^ 2) ≤ δ ^ 2)
    (j : V) : ‖(P K F ((j - c) * t) : ℂ) ^ 2 - (pair j c t K F) ^ 2‖ ≤
      2 * δ * M K F ((j - c) * t) := by
  obtain ⟨h1, h2⟩ := basic j c t K F hF
  apply compare_one (M_nonneg ..) hd h1 h2
  rw [W_pair, W_diff]
  exact (W_bound _ _ _ _).trans (mul_le_mul_of_nonneg_left he (M_nonneg ..))

end Spectrum
end
end FK

namespace FK.Spectrum
noncomputable section
variable {p : ℕ} [NeZero p]
local notation "V" => ZMod p

lemma triple_small {a b d x y z δ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ d)
    (hx : a ≤ x) (hy : b ≤ y) (hz : d ≤ z) (hδ : 0 ≤ δ)
    (h : a ≤ x * δ ∨ b ≤ y * δ ∨ d ≤ z * δ) :
    a * b * d ≤ δ * (x * y * z) := by
  have h1 := ha.trans hx
  have h2 := hb.trans hy
  rcases h with h|h|h
  · exact (mul_le_mul (mul_le_mul h hy hb (by positivity)) hz hd
      (by positivity)).trans_eq (by ring)
  · exact (mul_le_mul (mul_le_mul hx h hb h1) hz hd (by positivity)).trans_eq (by ring)
  · exact (mul_le_mul (mul_le_mul hx hy hb h1) h hd (by positivity)).trans_eq (by ring)

lemma compare_three {x y z r s t : ℂ} {a b d δ : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ d) (hδ : 0 ≤ δ)
    (h1 : ‖x‖ ^ 2 ≤ a ∧ ‖r‖ ^ 2 ≤ a)
    (h2 : ‖y‖ ^ 2 ≤ b ∧ ‖s‖ ^ 2 ≤ b)
    (h3 : ‖z‖ ^ 2 ≤ d ∧ ‖t‖ ^ 2 ≤ d)
    (he : (‖x ^ 2 - r ^ 2‖ ≤ 2 * δ * a ∧ ‖y ^ 2 - s ^ 2‖ ≤ 2 * δ * b ∧
            ‖z ^ 2 - t ^ 2‖ ≤ 2 * δ * d) ∨
      (‖x‖ ^ 2 ≤ a * δ ∧ ‖r‖ ^ 2 ≤ a * δ) ∨
      (‖y‖ ^ 2 ≤ b * δ ∧ ‖s‖ ^ 2 ≤ b * δ) ∨
      (‖z‖ ^ 2 ≤ d * δ ∧ ‖t‖ ^ 2 ≤ d * δ)) :
    ‖x ^ 2 * y ^ 2 * z ^ 2 - r ^ 2 * s ^ 2 * t ^ 2‖ ≤ 6 * δ * (a * b * d) := by
  rcases he with h | h
  · rw [show x ^ 2 * y ^ 2 * z ^ 2 - r ^ 2 * s ^ 2 * t ^ 2 =
        ((x ^ 2 - r ^ 2) * y ^ 2 * z ^ 2 + r ^ 2 * (y ^ 2 - s ^ 2) * z ^ 2) +
          r ^ 2 * s ^ 2 * (z ^ 2 - t ^ 2) by ring]
    refine (norm_add_le _ _).trans ?_
    refine (add_le_add_left (norm_add_le _ _) _).trans ?_
    simp only [norm_mul, norm_pow]
    refine (add_le_add (add_le_add
      (mul_le_mul (mul_le_mul h.1 h2.1 (sq_nonneg _) (by positivity)) h3.1
        (sq_nonneg _) (by positivity))
      (mul_le_mul (mul_le_mul h1.2 h.2.1 (norm_nonneg _) ha) h3.1
        (sq_nonneg _) (by positivity)))
      (mul_le_mul (mul_le_mul h1.2 h2.2 (sq_nonneg _) ha) h.2.2
        (norm_nonneg _) (by positivity))).trans_eq ?_
    ring
  · refine (norm_sub_le _ _).trans ?_
    simp only [norm_mul, norm_pow]
    refine (add_le_add
      (triple_small (sq_nonneg _) (sq_nonneg _) (sq_nonneg _) h1.1 h2.1 h3.1 hδ
        (h.imp And.left (fun hh ↦ hh.imp And.left And.left)))
      (triple_small (sq_nonneg _) (sq_nonneg _) (sq_nonneg _) h1.2 h2.2 h3.2 hδ
        (h.imp And.right (fun hh ↦ hh.imp And.right And.right)))).trans ?_
    nlinarith [show 0 ≤ δ * (a * b * d) by positivity]

lemma local_compare {a b d c : V} {R : ℕ} {S : V → Prop} {K : V → ℝ} (F : V → ℂ)
    (hs : ∀ v, K v ≠ 0 → Short R S v) (hF : (∑ z, ‖F z‖ ^ 2) ≤ 1) {δ : ℝ}
    (hd : 0 ≤ δ) (t : V)
    (hn : ¬ (δ ^ 2 < ∑ z : V, ‖F z - F (z + c*t)‖ ^ 2 ∧
      hits δ R S F a c t ∧ hits δ R S F b c t ∧ hits δ R S F d c t)) :
    ‖(P K F ((a - c) * t) : ℂ) ^ 2 * (P K F ((b - c) * t) : ℂ) ^ 2 *
      (P K F ((d - c) * t) : ℂ) ^ 2 -
      (pair a c t K F) ^ 2 * (pair b c t K F) ^ 2 * (pair d c t K F) ^ 2‖ ≤
        6 * δ * (M K F ((a - c) * t) * M K F ((b - c) * t) * M K F ((d - c) * t)) := by
  apply compare_three (M_nonneg ..) (M_nonneg ..) (M_nonneg ..) hd (basic a c t K F hF)
    (basic b c t K F hF) (basic d c t K F hF)
  by_cases he : (∑ z : V, ‖F z - F (z + c*t)‖ ^ 2) ≤ δ ^ 2
  · exact Or.inl ⟨close K F hF hd c t he a, close K F hF hd c t he b,
      close K F hF hd c t he d⟩
  right
  by_cases ha : hits δ R S F a c t
  · right
    by_cases hb : hits δ R S F b c t
    · exact Or.inr (miss F d c t hs (fun hg ↦ hn ⟨lt_of_not_ge he, ha, hb, hg⟩))
    · exact Or.inl (miss F b c t hs hb)
  exact Or.inl (miss F a c t hs ha)

end
end FK.Spectrum

namespace FK
noncomputable section
variable {p : ℕ} [NeZero p]
local notation "V" => ZMod p
namespace Spectrum

lemma gram_bound {a b d c : V} {R : ℕ} {S : V → Prop} {H : Finset V} {J K : V → ℝ}
    (ker : Kernel a b d c R S H J K) (F : V → ℂ) (hF : (∑ z, ‖F z‖ ^ 2) ≤ 1) :
    ∑ t, M K F ((a - c) * t) * M K F ((b - c) * t) * M K F ((d - c) * t) ≤
      volume a b d c K := by
  have hv : 0 ≤ volume a b d c K := by unfold volume; positivity
  refine (Boxes.majorant ker.gram (fun x ↦ x) (fun x ↦ ‖F x‖ ^ 2)
    (fun _ ↦ sq_nonneg _) (M K F) (M_nonneg K F) (fun _ ↦ le_rfl)).trans ?_
  exact mul_le_of_le_one_right hv (pow_le_one₀ (by positivity) hF)

lemma core {a b d c : V} {R : ℕ} {S : V → Prop} {H : Finset V} {J K : V → ℝ}
    (ker : Kernel a b d c R S H J K) (F : V → ℂ) {γ : ℝ}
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

lemma core_total {a b d c : V} {R : ℕ} {S : V → Prop} {H : Finset V} {J K : V → ℝ}
    (ker : Kernel a b d c R S H J K) (F : V → ℂ)
    {γ : ℝ} (hγ : 0 < γ) (hH : γ ≤ ∑ z ∈ H, ‖F z‖ ^ 2) :
    γ ^ 6 * volume a b d c J ≤
      ∑ t, P K F ((a - c) * t) ^ 2 * P K F ((b - c) * t) ^ 2 * P K F ((d - c) * t) ^ 2 := by
  have he (x : V) : (γ * J x) ^ 2 ≤ P K F x ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg hγ.le (ker.lower x)) (core ker F hH x) 2
  unfold volume
  rw [mul_sum]
  apply sum_le_sum
  intro t _
  refine le_trans ?_ (mul_le_mul (mul_le_mul (he ((a - c) * t)) (he ((b - c) * t))
    (sq_nonneg _) (sq_nonneg _)) (he ((d - c) * t)) (sq_nonneg _) (by positivity))
  exact le_of_eq (by ring)

end Spectrum
open Spectrum in
theorem detection {m M Q : ℕ} [NeZero m] (a b d c : ZMod m)
    (hM : 0 < M) (hQ : 0 < Q) (S : ZMod m → Prop) (u : Fin M → ZMod m)
    (hu : ∀ i, u i = 0 ∨ S (u i))
    {γ : ℝ} (hγ : 0 < γ) (F : ZMod m → ℂ) (hF : (∑ z, ‖F z‖ ^ 2) ≤ 1)
    (hH : γ ≤ ∑ z ∈ wide u Q, ‖F z‖ ^ 2)
    (hz : ∀ K : ZMod m → ℝ,
        (∑ t, (pair a c t K F) ^ 2 * (pair b c t K F) ^ 2 * (pair d c t K F) ^ 2) = 0) :
    ∃ t : ZMod m, (cutoff γ) ^ 2 < ∑ z : ZMod m, ‖F z - F (z + c*t)‖ ^ 2 ∧
      hits (cutoff γ) (radius M) (alphabet S Q) F a c t ∧
      hits (cutoff γ) (radius M) (alphabet S Q) F b c t ∧
      hits (cutoff γ) (radius M) (alphabet S Q) F d c t := by
  obtain ⟨J, K, ker⟩ := kernel_exists a b d c hQ S u hu
  by_contra hn
  have hd : 0 ≤ cutoff γ := by unfold cutoff; positivity
  have hbound : (∑ t, P K F ((a - c) * t) ^ 2 * P K F ((b - c) * t) ^ 2 *
      P K F ((d - c) * t) ^ 2) ≤ 6 * cutoff γ * volume a b d c K := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (gram_bound ker F hF) (by positivity
      : 0 ≤ 6 * cutoff γ))
    rw [mul_sum (a := 6 * cutoff γ)]
    refine le_trans (le_abs_self _) ?_
    rw [← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_sum]
    simp only [Complex.ofReal_mul, Complex.ofReal_pow]
    rw [← sub_zero (∑ t : ZMod m, (P K F ((a - c) * t) : ℂ) ^ 2 *
      (P K F ((b - c) * t) : ℂ) ^ 2 * (P K F ((d - c) * t) : ℂ) ^ 2),
      ← hz K, ← sum_sub_distrib]
    apply le_trans (norm_sum_le _ _)
    exact sum_le_sum fun t _ ↦ local_compare F ker.support hF hd t
      (fun h ↦ hn ⟨t, h⟩)
  have hbad := (core_total ker F hγ hH).trans (hbound.trans
    (mul_le_mul_of_nonneg_left ker.scale (by positivity)))
  unfold cutoff at hbad
  have hv : 0 < γ ^ 6 * volume a b d c J := mul_pos (pow_pos hγ _) ker.pos
  nlinarith
end
end FK

namespace FK
noncomputable section
variable {m : ℕ} [NeZero m]
local notation "V" => ZMod m
local notation "ψ" => (ZMod.stdAddChar (N := m))

namespace Triple

def atom (a c : V) (x : V × V × V) : V := (a - c) * x.2.1 - a * x.2.2

def amplitude (K : V → ℝ) (f : V → ℂ) (x : V × V × V) :=
  (K x.1 : ℂ) * f x.2.1 * conj (f x.2.2) * ψ (x.1 * (x.2.2 - x.2.1))

lemma expand_pair (a c t : V) (K : V → ℝ) (f : V → ℂ) :
    pair a c t K (ft f) = ∑ x, amplitude K f x * ψ (t * atom a c x) := by
  unfold pair ft
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [map_sum, Finset.mul_sum _ _ (K v : ℂ), Finset.sum_mul_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
  simp only [amplitude, atom, map_mul, ← AddChar.map_neg_eq_conj]
  rw [mul_assoc ((K v : ℂ) * f x * conj (f y)), ← AddChar.map_add_eq_mul]
  have he : v * (y - x) + t * ((a - c) * x - a * y) =
      ((a - c) * t - v) * x + -((a * t - v) * y) := by ring
  rw [he, AddChar.map_add_eq_mul]
  ring

lemma amplitude_nonzero {K : V → ℝ} {f : V → ℂ} {x : V × V × V}
    (h : amplitude K f x ≠ 0) : f x.2.1 ≠ 0 ∧ f x.2.2 ≠ 0 := by
  constructor <;> intro he <;> apply h <;> simp [amplitude, he]

omit [NeZero m] in
lemma sum_twelve (f : Fin 12 → V) :
    ∑ i, f i = (f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7) +
      (f 8 + f 9 + f 10 + f 11) := by
  rw [Fin.sum_univ_add (a := 8) (b := 4), Fin.sum_univ_eight, Fin.sum_univ_four]
  rfl

lemma join {α β : Type} [Fintype α] [Fintype β] (f : α → ℂ) (g : β → ℂ) :
    (∑ x, f x) * (∑ y, g y) = ∑ z : α × β, f z.1 * g z.2 := by
  rw [Finset.sum_mul_sum, Fintype.sum_prod_type]

lemma vanish {a b d c : V} {f : V → ℂ} (h : avoids a b d c f)
    (K : V → ℝ) (x y z w u v : V × V × V) :
    ∑ t, (amplitude K f x * ψ (t * atom a c x) * (amplitude K f y * ψ (t * atom a c y)) *
      (amplitude K f z * ψ (t * atom b c z) * (amplitude K f w * ψ (t * atom b c w)))) *
        (amplitude K f u * ψ (t * atom d c u) * (amplitude K f v * ψ (t * atom d c v))) = 0 := by
  let g := amplitude K f
  let C := (g x * g y * (g z * g w)) * (g u * g v)
  let R := atom a c x + atom a c y + atom b c z + atom b c w + atom d c u + atom d c v
  have he (t : V) : (g x * ψ (t * atom a c x) * (g y * ψ (t * atom a c y)) *
      (g z * ψ (t * atom b c z) * (g w * ψ (t * atom b c w)))) *
        (g u * ψ (t * atom d c u) * (g v * ψ (t * atom d c v))) = C * ψ (t * R) := by
    simp only [R, C, mul_add, AddChar.map_add_eq_mul]
    ac_rfl
  unfold g at he
  simp_rw [he, ← Finset.mul_sum, orth]
  by_cases hc : C = 0
  · rw [hc, zero_mul]
  have hr : R ≠ 0 := by
    simp only [C, mul_ne_zero_iff] at hc
    have hx := amplitude_nonzero hc.1.1.1
    have hy := amplitude_nonzero hc.1.1.2
    have hz := amplitude_nonzero hc.1.2.1
    have hw := amplitude_nonzero hc.1.2.2
    have hu := amplitude_nonzero hc.2.1
    have hv := amplitude_nonzero hc.2.2
    let Y := ![x.2.1,x.2.2,y.2.1,y.2.2,z.2.1,z.2.2,w.2.1,w.2.2,u.2.1,u.2.2,v.2.1,v.2.2]
    have hy0 : ∀ i, f (Y i) ≠ 0 := by
      intro i
      fin_cases i <;> simp [Y, hx, hy, hz, hw, hu, hv]
    have hsum : ∑ i, coeff a b d c i * Y i = R := by
      rw [sum_twelve]
      simp [coeff, Y, R, atom]
      ring
    exact hsum ▸ h Y hy0
  rw [if_neg hr, mul_zero]

end Triple

open Triple in
theorem avoids.zero {a b d c : V} {f : V → ℂ} (h : avoids a b d c f) (K : V → ℝ) :
    (∑ t, (pair a c t K (ft f)) ^ 2 * (pair b c t K (ft f)) ^ 2 * (pair d c t K (ft f)) ^ 2) = 0 := by
  simp only [expand_pair, pow_two, Triple.join]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun X _ ↦ ?_
  exact vanish h K X.1.1.1 X.1.1.2 X.1.2.1 X.1.2.2 X.2.1 X.2.2

end
end FK

namespace FK
noncomputable section
variable {p : ℕ} [NeZero p] {r : ℕ}
local notation "V" => ZMod p

def signal (φ : V → ℝ) (τ : V → Fin r) (n L : ℕ) (P : V → ℝ) (i : Fin r) :=
  ft (cutFun (cls τ i n) (amp (wt φ P L)))

def specSet (Q N : ℕ) (P : V → ℝ) : V → Prop := alphabet (heavy (2*Q) N P) Q

def flagged (a b d c : V) (φ : V → ℝ) (τ : V → Fin r)
    (n L N Q : ℕ) (δ : ℝ) (P : V → ℝ) (z : V) : Prop :=
  δ ^ 2 < energy (wt φ P L) z ∧
  ∃ i t, c*t = z ∧
      hits δ (radius (length L)) (specSet Q N P) (signal φ τ n L P i) a c t ∧
      hits δ (radius (length L)) (specSet Q N P) (signal φ τ n L P i) b c t ∧
      hits δ (radius (length L)) (specSet Q N P) (signal φ τ n L P i) d c t

variable {φ : ZMod p → ℝ} (hφ : φ 0 = 1)

lemma continuousWeight (L : ℕ) (x : V) : Continuous (fun P : V → ℝ ↦ wt φ P L x) := by
  unfold wt weight phase
  fun_prop

include hφ

lemma continuousAmp (L : ℕ) (x : V) : Continuous (fun P : V → ℝ ↦ amp (wt φ P L) x) := by
  have hw := continuousWeight (φ := φ) L
  have hn : Continuous (fun P : V → ℝ ↦ normalizer (wt φ P L)) := by
    unfold normalizer mass
    fun_prop
  unfold amp
  apply Continuous.div (by fun_prop) (by fun_prop)
  intro P
  have hp : (0 : ℝ) < p := by exact_mod_cast NeZero.pos p
  have h : 0 < normalizer (wt φ P L) := Real.sqrt_pos.mpr (mul_pos hp (mass_positive hφ P L))
  exact Complex.ofReal_ne_zero.mpr h.ne'

lemma continuousEnergy (L : ℕ) (t : V) :
    Continuous (fun P : V → ℝ ↦ energy (wt φ P L) t) := by
  have hf (s : V) : Continuous (fun P : V → ℝ ↦ ft (amp (wt φ P L)) s) := by
    unfold ft
    exact continuous_finsetSum _ fun x _ ↦ (continuousAmp hφ L x).mul continuous_const
  unfold energy
  exact continuous_finsetSum _ fun z _ ↦ ((hf z).sub (hf _)).norm.pow _

lemma continuousSignal (τ : V → Fin r) (n L : ℕ) (i : Fin r) (t : V) :
    Continuous (fun P : V → ℝ ↦ signal φ τ n L P i t) := by
  unfold signal ft
  apply continuous_finsetSum
  intro x _
  apply Continuous.mul _ continuous_const
  by_cases hx : cls τ i n x
  · simpa only [cutFun, if_pos hx] using continuousAmp hφ L x
  · simp only [cutFun, if_neg hx]
    exact continuous_const

lemma stable_hits {P : V → ℝ} {n L N R Q : ℕ} {τ : V → Fin r} {i : Fin r}
    {δ : ℝ} {a c t : V} (h : hits δ R (specSet Q N P) (signal φ τ n L P i) a c t) :
    ∀ᶠ W in 𝓝 P, hits δ R (specSet Q N W) (signal φ τ n L W i) a c t := by
  have hs : ∀ᶠ W in 𝓝 P, ∀ x, specSet Q N P x → specSet Q N W x := by
    rw [eventually_all]
    intro x
    by_cases hx : heavy (2*Q) N P x
    · have hc : Continuous (fun W : V → ℝ ↦
          (N : ℝ) * ∑ u ∈ univ.filter (fun u ↦ mark (2*Q) (x-u)), W u) := by fun_prop
      exact (hc.continuousAt.eventually (lt_mem_nhds hx)).mono fun _ h _ ↦ Or.inl h
    · exact Eventually.of_forall fun _ h ↦ Or.inr (Or.resolve_left h hx)
  obtain ⟨y, hy, hm⟩ := h
  let T := fun W ↦ Finset.univ.filter (fun z ↦ Short R (specSet Q N W) (y - z))
  have hc : Continuous (fun W ↦ ∑ z ∈ T P, ‖signal φ τ n L W i z‖ ^ 2) :=
    continuous_finsetSum _ fun z _ ↦ (continuousSignal hφ τ n L i z).norm.pow _
  filter_upwards [hs, hc.continuousAt.eventually (lt_mem_nhds hm)] with W hW hh
  refine ⟨y, hy, lt_of_lt_of_le hh ?_⟩
  apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ ↦ sq_nonneg _)
  intro z hz
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hz).2.mono hW⟩

lemma flagged_open (a b d c : V) (τ : V → Fin r) (n L N Q : ℕ) (δ : ℝ) (z : V) :
    IsOpen {P | flagged a b d c φ τ n L N Q δ P z} := by
  rw [isOpen_iff_mem_nhds]
  rintro P ⟨he, i, t, ht, ha, hb, hd⟩
  filter_upwards [(continuousEnergy hφ L z).continuousAt.eventually (lt_mem_nhds he),
    stable_hits hφ ha, stable_hits hφ hb, stable_hits hφ hd] with W hW ha' hb' hd'
  exact ⟨hW, i, t, ht, ha', hb', hd'⟩
end
end FK

namespace FK
noncomputable section
variable {p : ℕ} [NeZero p] {n q L N r : ℕ}
local notation "V" => ZMod p

lemma avoidsClass {a b d c : V} {τ : V → Fin r} (h : avoidsAll a b d c τ n)
    (i : Fin r) (f : V → ℂ) : avoids a b d c (cutFun (cls τ i n) f) := by
  intro y hy
  apply h i y
  intro j
  by_contra hn
  exact hy j (if_neg hn)

lemma flags_cover {a b d c : V} {τ : V → Fin r} (h : avoidsAll a b d c τ n)
    {φ : V → ℝ} (hφ : Smooth n q (length L) φ)
    (hs : ∀ t, ft (fun x ↦ (φ x : ℂ)^2) t ≠ 0 → mark (2*spanQ (length L) q) t)
    (hm : p = q*n) (hq : 256 ≤ q) (hn : 0 < n)
    (hL : 0 < L) (hL₀ : 4 ≤ length L) (hN : 0 < N)
    (hN' : (length L : ℝ) ^ 2 * (N : ℝ)⁻¹ ≤ baseline L / L)
    (hn' : 4 ≤ (n : ℝ) * baseline L)
    {α : ℝ} (hα : 0 < α) (hr : (r : ℝ) * α < 1/2)
    (hL' : 10 / (L : ℝ) ≤ (α/2)^2)
    (P : V → ℝ) (hP : P ∈ stdSimplex ℝ V) :
    ∃ z, flagged a b d c φ τ n L N (spanQ (length L) q) (cutoff ((α/2)^2)) P z := by
  let Q := spanQ (length L) q
  let w := wt φ P L
  have hw : 0 < mass w := mass_positive hφ.zero _ _
  have hlo := weight_lower hm hq hn hL hP hφ
  have tail := (tail_bound hφ hP hL hL₀).trans (div_le_div_of_nonneg_right hlo
    (by norm_num : (0:ℝ) ≤ 4))
  obtain ⟨i,hi⟩ := large_class (hn'.trans hlo) (by simp [wt,hφ.zero,weight_zero]) τ tail hr
  obtain ⟨u, hu⟩ := sample_error hP hL hN hN' hφ.total hs hlo
  let v := fun i ↦ trim (2*Q) N P (u i)
  have hv (j) : v j = 0 ∨ heavy (2*Q) N P (v j) := by
    unfold v trim
    split_ifs with ht
    · exact Or.inr ht
    · exact Or.inl rfl
  have hQ : 0 < Q := by
    have hq' : 0 < q := by omega
    unfold Q spanQ length
    positivity
  have hu' : ∑ x, (w x - φ x * prodWeight (2*Q) L N P u x) ^ 2 ≤ (α / 2) ^ 2 * mass w :=
    hu.trans (by rw [mul_div_right_comm]; exact mul_le_mul_of_nonneg_right hL' hw.le)
  have hh := small_tail hw (v := fun x ↦ φ x * prodWeight (2*Q) L N P u x)
    hu' (wide v Q) (cloud_support L N P u hφ.support)
  have hmass := lower_proj (cls τ i n) (amp w) (ft_amp hw) _ hα hi hh
  obtain ⟨t, ht, h1, h2, h3⟩ := detection a b d c (pow_pos hL 3) hQ (heavy (2*Q) N P) v
    hv (by positivity) _ (cls_norm hw (cls τ i n)) hmass ((avoidsClass h i (amp w)).zero)
  exact ⟨c*t, ht.trans_le (cls_energy w (c*t) (cls τ i n)), i, t, rfl, h1, h2, h3⟩
end
end FK

namespace FK
noncomputable section
variable {p : ℕ} [NeZero p] {n r N Q L B R : ℕ}
local notation "V" => ZMod p

def shortRad (L : ℕ) := (radius (length L) + radius (length L))*6 + 1
def compactRad (L : ℕ) := shortRad L + 1

def seen (Q R : ℕ) (u : Fin (N+1) → V) (z : Fin B → V) (a c t : V) : Prop :=
  ∃ s : Bool, Short R (Arc.letters u z (2*Q)) ((a - Arc.bit s * c)*t)

lemma offsets (τ : V → Fin r) (n L : ℕ) {φ : V → ℝ} (hφ : φ 0 = 1)
    {P : V → ℝ} {δ : ℝ} (hδ : 0 < δ) (hB : (r : ℝ) < (B : ℝ) * δ)
    (u : Fin (N+1) → V) (hu : ∀ t, heavy (2*Q) N P t → ∃ i, Short 5 (mark (2*Q)) (t-u i)) :
    ∃ z : Fin B → V, ∀ a c t i,
      hits δ (radius (length L)) (specSet Q N P) (signal φ τ n L P i) a c t →
      seen Q (shortRad L) u z a c t := by
  let f := fun y ↦ ∑ i, ‖signal φ τ n L P i y‖ ^ 2
  have hf (y) : 0 ≤ f y := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hs : ∑ y, f y < B * δ := by
    unfold f
    rw [Finset.sum_comm]
    refine lt_of_le_of_lt ?_ hB
    calc
      _ ≤ ∑ _ : Fin r, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦
        cls_norm (mass_positive hφ _ _) (cls τ i n)
      _ = _ := by simp
  obtain ⟨z, hz⟩ := pack (R := radius (length L)) hδ (specSet Q N P) f hf hs
  refine ⟨z, ?_⟩
  rintro a c t i ⟨y, hy, he⟩
  obtain ⟨k, hk⟩ := hz y (he.trans_le (Finset.sum_le_sum fun y _ ↦
    Finset.single_le_sum (f := fun j ↦ ‖signal φ τ n L P j y‖ ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)))
  have hs' (x) (hx : specSet Q N P x) : Short 6 (Arc.letters u z (2*Q)) x := by
    rcases hx with hh|⟨j,hj,he⟩
    · obtain ⟨j,hj⟩ := hu x hh
      have hj' := hj.mono (S' := Arc.letters u z (2*Q)) (fun _ h ↦ Or.inr h)
      have hj'' := hj'.add (Short.one (x := u j) (Or.inl (Or.inl ⟨j,rfl⟩)))
      rwa [sub_add_cancel] at hj''
    · exact (Short.one (S := Arc.letters u z (2*Q)) (x := x)
        (Or.inr ⟨j,hj.trans (by omega),he⟩)).widen (by decide)
  have h := hk.bind (AddMonoidHom.id V) hs'
  change Short _ _ (y - z k) at h
  have h' := h.add (Short.one (x := z k) (Or.inl (Or.inr ⟨k, rfl⟩)))
  rw [sub_add_cancel] at h'
  rcases hy with rfl | rfl
  · exact ⟨false, by simpa [Arc.bit,shortRad] using h'⟩
  · exact ⟨true, by simpa [Arc.bit,shortRad] using h'⟩

lemma compatible_mul {u : Fin (N+1) → V} {w : Fin B → V} {c t : V} (j : Fin (N+1))
    {a : ℕ} (hs : seen Q R u w (c * (a : V)) c t) (he : c*t = u j) :
    Short (R+1) (Arc.letters u w (2*Q)) ((a : V)*u j) := by
  obtain ⟨s,h⟩ := hs
  rw [show (c * (a : V) - Arc.bit s * c)*t = ((a : V)-Arc.bit s)*(c*t) by ring, he] at h
  cases s
  · simpa [Arc.bit] using h.widen (show R ≤ R+1 by omega)
  · have hh := h.add (Short.one (x := u j) (Or.inl (Or.inl ⟨j,rfl⟩)))
    simpa [Arc.bit, sub_mul] using hh

lemma small_support {q a b c : ℕ} (hN : 0 < N)
    {P : V → ℝ} (hp : P ∈ stdSimplex ℝ V) {φ : V → ℝ} (hφ : φ 0 = 1)
    (hc : Arc.compressible B (N+1) (compactRad L) (2 * (16 * length L)) q p a b c)
    {δ : ℝ} (hδ : 0 < δ) (hB : (r : ℝ) < (B : ℝ) * δ) (τ : V → Fin r)
    (h : ∀ x, 0 < P x → flagged (1 + (c:V)*(c:V)) ((c:V)*(a:V)) ((c:V)*(b:V)) (c:V)
      φ τ n L N (spanQ (length L) q) δ P x) :
    ∃ v : Arc.Ix B → V, ∀ x, 0 < P x → Arc.small v (compactRad L) q x := by
  let D := spanQ (length L) q
  obtain ⟨u, hu, hu'⟩ := heavy_list hp hN (2*D)
  obtain ⟨w, hw⟩ := offsets τ n L hφ hδ hB u hu'
  have h₁ : Arc.compatible a b (compactRad L) (2*D) u w := by
    intro j
    rcases hu j with hz|hz
    · rw [hz, mul_zero, mul_zero]
      exact ⟨Short.zero,Short.zero⟩
    obtain ⟨_, i, t, he, _, h₁, h₂⟩ := h _ hz
    exact ⟨compatible_mul j (hw _ _ _ i h₁) he, compatible_mul j (hw _ _ _ i h₂) he⟩
  unfold Arc.compressible at hc
  rw [mul_assoc 2 (16 * length L) q] at hc
  obtain ⟨v, hv⟩ := hc u w h₁
  refine ⟨v,fun x hx ↦ hv x ?_⟩
  obtain ⟨_, i, t, he, h₀, h₁, _⟩ := h _ hx
  obtain ⟨s, hs⟩ := hw _ _ _ i h₀
  obtain ⟨s',hs'⟩ := hw _ _ _ i h₁
  rw [show ((c:V) * (a:V) - Arc.bit s' * (c:V))*t = ((a:V)-Arc.bit s')*((c:V)*t) by ring, he] at hs'
  have hle : shortRad L ≤ compactRad L := Nat.le_succ _
  refine ⟨⟨s',hs'.widen hle⟩,s,_,hs.widen hle,?_⟩
  rw [← he]
  ring
end
end FK

namespace FK
noncomputable section
variable {p : ℕ} [NeZero p] {L T : ℕ}
local notation "V" => ZMod p

lemma energy_mass {w : V → ℝ} (hw : 0 < mass w) (t : V) :
    energy w t * mass w = ∑ x, w x ^ 2 * (2 * loss t x) := by
  have hp : (0 : ℝ) < p := by exact_mod_cast NeZero.pos p
  rw [energy, shifted, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [norm_amp hw]
  field_simp

lemma avg_energy {w : V → ℝ} (hw : 0 < mass w) {P : V → ℝ} (hP : P ∈ stdSimplex ℝ V) {e : ℝ}
    (h : ∀ t, 0 < P t → e ≤ energy w t) :
    e * mass w ≤ ∑ x, (w x)^2 * (2 * phase P x) := by
  calc
    _ = ∑ t, P t * (e * mass w) := by rw [← Finset.sum_mul, hP.2, one_mul]
    _ ≤ ∑ t, P t * (energy w t * mass w) := by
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
    {φ : V → ℝ} {n q : ℕ} (hφ : Smooth n q (length L) φ)
    {e : ℝ} (he : 0 < e) (h : ∀ t, 0 < P t → e ≤ energy (wt φ P L) t) :
    e * mass (wt φ P L) ≤ 8 * (n : ℝ) * Real.exp (-(e/16 * L)) := by
  let X := 4 * Real.exp (-(e/16 * L))
  have hh (x) : (wt φ P L x)^2 * (2 * phase P x) ≤
      e / 2 * (wt φ P L x)^2 + φ x ^ 2 * X := by
    unfold X wt
    rw [mul_pow, mul_assoc (φ x ^ 2), mul_left_comm (e/2) (φ x^2), ← mul_add]
    exact mul_le_mul_of_nonneg_left (exp_bound hP hL x he) (sq_nonneg (φ x))
  have h1 := (avg_energy (mass_positive hφ.zero P L) hP h).trans
    (Finset.sum_le_sum fun x _ ↦ hh x)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul] at h1
  have h2 := mul_le_mul_of_nonneg_right hφ.total (show 0 ≤ X by unfold X; positivity)
  unfold mass X at *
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
variable {p : ℕ} [NeZero p] {B L q n : ℕ}
local notation "V" => ZMod p

def denom (B L : ℕ) := 1024 * length L *
  (8 * ((Arc.reach B (compactRad L) + 1) * (2*length L)) + 1) ^ (2 * Fintype.card (Arc.Ix B))

lemma mass_place {P : V → ℝ} (hP : P ∈ stdSimplex ℝ V) (hL : 0 < L)
    (hm : p = q*n) (hq : 256 ≤ q) (hn : 0 < n)
    {φ : V → ℝ} (hφ : Smooth n q (length L) φ)
    (u : Arc.Ix B → V) (hu : ∀ t, 0 < P t → Arc.small u (compactRad L) q t) :
    (n : ℝ) ≤ 16 * mass (wt φ P L) * denom B L := by
  obtain ⟨X,hX,hx⟩ := bohr (R := Arc.reach B (compactRad L)) (T := length L)
    hm hq hn (pow_pos hL 3) u
  have hx' : (#X : ℝ) ≤ 16 * mass (wt φ P L) := calc
    _ = ∑ _x ∈ X, (1 : ℝ) := by simp
    _ ≤ ∑ x ∈ X, 16 * wt φ P L x ^ 2 := by
      refine Finset.sum_le_sum fun x h ↦ ?_
      have h1 := hφ.center x (hx x h).1
      have h2 := near_zero hP hL x (fun t ht ↦ by
        obtain ⟨y,hy,hz⟩ := hu t ht
        exact (hx x h).2 t y hy hz)
      have h3 : 1/4 ≤ wt φ P L x := by unfold wt; nlinarith
      nlinarith
    _ ≤ _ := by
      unfold mass
      rw [Finset.mul_sum]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun x _ _ ↦ by positivity
  unfold denom
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat, mul_left_comm
    (16 * mass (wt φ P L)) (1024 * (length L : ℝ))]
  apply hX.trans
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hx' (by positivity)) (by positivity)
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
    (slow_const 1024).mul ((ht.add (slow_const 1)).pow 3)
  have hc : Slow compactRad := (((hr.add hr).mul (slow_const 6)).add
    (slow_const 1)).add (slow_const 1)
  have hs := hc.mul ((slow_const (B+1)).mul (hc.pow B))
  have hf : Slow (fun L ↦ Arc.reach B (compactRad L)) := hs.add hs
  exact ((slow_const 1024).mul ht).mul ((((slow_const 8).mul
    ((hf.add (slow_const 1)).mul ((slow_const 2).mul ht))).add
      (slow_const 1)).pow (2 * Fintype.card (Arc.Ix B)))

lemma choose_L (B : ℕ) {e γ : ℝ} (he : 0 < e) (hg : 0 < γ) :
    ∃ L : ℕ, 3 < L ∧ 10 / (L : ℝ) ≤ γ ∧
      128 * (denom B L : ℝ) * Real.exp (-(e/16 * L)) < e := by
  have h := (slow_denom B (e/16) (by positivity)).const_mul 128
  rw [mul_zero] at h
  have h' : Tendsto (fun n : ℕ ↦ 10 / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  obtain ⟨L, hL, h₁, h₂⟩ := ((eventually_gt_atTop (3 : ℕ)).and
    ((h'.eventually (gt_mem_nhds hg)).and (h.eventually (gt_mem_nhds he)))).exists
  exact ⟨L, hL, h₁.le, by simpa only [mul_assoc] using h₂⟩

lemma choose_N {L : ℕ} (hL : 0 < L) :
    ∃ N : ℕ, 0 < N ∧ (length L : ℝ) ^ 2 * (N : ℝ)⁻¹ ≤
        baseline L / L := by
  have h : Tendsto (fun n : ℕ ↦ (length L : ℝ) ^ 2 / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  obtain ⟨N, hN, h₁⟩ := ((eventually_gt_atTop (0 : ℕ)).and
    (h.eventually (gt_mem_nhds (show (0:ℝ) < baseline L / L by exact div_pos (baseline_pos hL) (by positivity))))).exists
  exact ⟨N, hN, by simpa only [div_eq_mul_inv] using h₁.le⟩
end
end FK

namespace FK
noncomputable section

lemma impossible {r L B N p q n : ℕ} [NeZero p] {α : ℝ} (hα : 0 < α)
    (hr : (r : ℝ) * α < 1/2) (hB : (r : ℝ) < B * cutoff ((α/2)^2))
    (hL : 0 < L) (hL₀ : 4 ≤ length L) (hL' : 10 / (L : ℝ) ≤ (α/2)^2)
    (hlt : 128 * (denom B L : ℝ) * Real.exp (-(cutoff ((α/2)^2)^2 / 16 * L))
      < cutoff ((α/2)^2)^2)
    (hN : 0 < N)
    (hN' : (length L : ℝ)^2 * (N : ℝ)⁻¹ ≤ baseline L / L)
    (hm : p = q*n) (hq : 256 ≤ q) (hn : 0 < n) (hn₀ : 1024 * length L ≤ n)
    (hn' : 4 ≤ (n : ℝ) * baseline L)
    {a b c : ℕ} (hc : Arc.compressible B (N+1) (compactRad L) (2 * (16 * length L)) q p a b c)
    (τ : ZMod p → Fin r) : ¬ avoidsAll (1 + (c : ZMod p)*(c : ZMod p))
      ((c : ZMod p)*(a : ZMod p)) ((c : ZMod p)*(b : ZMod p)) (c : ZMod p) τ n := by
  intro h
  let δ := cutoff ((α/2)^2)
  have hd : 0 < δ := by unfold δ cutoff; positivity
  obtain ⟨φ,hφ,hs⟩ := smooth hm hq hn₀ (pow_pos hL 3)
  have hcov := flags_cover h hφ hs hm hq hn hL hL₀ hN hN' hn' hα hr hL'
  obtain ⟨P,hP,hh⟩ := pick _ (flagged_open hφ.zero _ _ _ _ τ n L N _ δ) hcov
  obtain ⟨u, hu⟩ := small_support hN hP hφ.zero hc hd hB τ hh
  have h₁ := mass_place hP hL hm hq hn hφ u hu
  have h₂ := mass_bound hP hL hφ (pow_pos hd 2) (fun t ht ↦ (hh t ht).1.le)
  apply hlt.not_ge
  apply le_of_mul_le_mul_right _ (mass_positive hφ.zero P L)
  calc
    _ ≤ _ := h₂
    _ ≤ 8 * (16 * mass (wt φ P L) * denom B L) *
        Real.exp (-(δ^2/16 * L)) := by gcongr
    _ = _ := by unfold δ; ring

theorem unbounded_12 (M : ℕ) :
    ∃ H a : ℕ, H = a^a ∧ ¬ Green21.RadoCondition (Row.row (fact H) a H) ∧
      M < Green21.minColours (Row.row (fact H) a H) := by
  let r := 2*M+1
  let α := 1 / (2 * ((r : ℝ) + 1))
  have hα : 0 < α := by unfold α; positivity
  have hr : (r : ℝ) * α < 1/2 := by
    unfold α
    rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
    linarith
  let δ := cutoff ((α/2)^2)
  have hd : 0 < δ := by unfold δ cutoff; positivity
  obtain ⟨B, hB⟩ := exists_nat_gt ((r : ℝ) / δ)
  obtain ⟨L, hL₀, hL', hlt⟩ := choose_L B (pow_pos hd 2) (show 0 < (α / 2)^2 by positivity)
  have hL : 0 < L := by omega
  have ht : 4 ≤ length L := (show 4 ≤ L from hL₀).trans (Nat.le_self_pow (by decide : 3 ≠ 0) L)
  obtain ⟨N, hN, hN'⟩ := choose_N hL
  obtain ⟨K, hK⟩ := exists_nat_gt (4 / baseline L)
  obtain ⟨H,a,n,hHa,hH,ha,hq,hn,hfree,hc⟩ := Arc.choose_row_sizes B (N+1) (compactRad L)
    (2*(16*length L)) (K + 1024*length L) (by unfold compactRad; omega)
  have hkn : K < n := by omega
  have hn' : 4 ≤ (n : ℝ)*baseline L :=
    ((div_lt_iff₀ (baseline_pos hL)).mp (hK.trans (by exact_mod_cast hkn))).le
  have hH' : H ≤ fact H :=
    (Nat.le_self_pow (by omega : H ≠ 0) H).trans (Nat.self_le_factorial _)
  refine ⟨H, a, hHa, Row.no_rado (by exact_mod_cast hH.trans hH') hfree, ?_⟩
  by_contra! h
  have hn₀ : 0 < n := by omega
  have hq₀ : 0 < modQ H := by omega
  let _ : NeZero (modQ H * n) := ⟨(Nat.mul_pos hq₀ hn₀).ne'⟩
  obtain ⟨τ,hτ⟩ := lift_row M (n := n) (D := H) rfl hH ha (by omega) hfree h
  exact impossible hα hr ((div_lt_iff₀ hd).mp hB) hL ht hL' hlt hN hN' rfl hq hn₀
    (by omega) hn' hc τ hτ

end
end FK

theorem solution : ¬ (∃ B : ℕ → ℕ, ∀ (k : ℕ) (a : Fin k → ℤ),
    ¬ RadoCondition a → minColours a ≤ B k) := by
  rintro ⟨B, hB⟩
  obtain ⟨H,a,_,hr,hm⟩ := FK.unbounded_12 (B 12)
  exact hm.not_ge (hB 12 _ hr)

end OpenProblemsAttempt
