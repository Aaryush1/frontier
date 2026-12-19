import FormalConjectures.GreensOpenProblems.«84»

/-!
# A quadratic-tower proof of Green 84 (ultraflat mod)

Use the degree-three case of N. M. Katz, "An estimate for character sums",
J. Amer. Math. Soc. 2 (1989), 197–200. The same construction and an earlier
Lean proof of the variant via polynomial Euler products are due to
@cybergenesis621, https://github.com/lefttosolve2/open-math-agents/pull/5158.
See also https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-03-000058.

Here the character sum estimate is proved using just a tower of quadratic
extensions, elementary counting and the Stepanov method. Work inside an
algebraic closure of the binary field. With Q a power of 2, take θ of degree
three over F_Q. Let f be a nontrivial multiplicative character of F_(Q^3),
extended by zero. Put

  S(Q) = ∑_x f(θ+x),     T(Q) = ∑_{a,b} f(θ²+aθ+b),

summing over F_Q. On passing to Q², lift f by the relative norm.
Counting the split, repeated and nonsplit monic quadratics gives

  S(Q²) + S(Q)² = 2 T(Q).

The additive autocorrelation of f gives |T(Q)| ≤ Q via the second moment
of its sums on translates of the plane spanned by 1 and θ. Consequently
u(Q) = |S(Q)| / √Q satisfies u(Q²) ≥ u(Q)² − 2. Any value larger than 2
would grow without bound under iteration.

To rule this out, fix the initial field of size p and write d = p³ − 1.
On the tower Q = p^(2^k), the norm is the power r = (Q³ − 1)/d. Its
three base-Q digits turn each fibre on θ + F_Q into a polynomial level
set with three linear factors. The Stepanov argument bounds each fibre
by Q/d + O_d(√Q). Since the original character sums to zero, these upper
bounds alone imply u(Q) = O_d(1). This proves the bound 2√p. The final
section uses the cyclic multiplicative group to obtain the required sets.
-/

open Green84
open Green84.green_84
open Green84.green_84.variants
open Filter
open scoped ExponentialSum Finset Topology

namespace OpenProblemsAttempt

namespace Flat
noncomputable section
open Polynomial
open scoped Classical

abbrev K := AlgebraicClosure (ZMod 2)

def R (n : ℕ) : Subfield K :=
  (iterateFrobenius K 2 n).eqLocusField (RingHom.id K)

lemma mem_R {x : K} {n : ℕ} : x ∈ R n ↔ x ^ (2 ^ n) = x := Iff.rfl

def E (n : ℕ) : Finset K := (X ^ (2 ^ n) - X : K[X]).roots.toFinset

lemma mem_E {x : K} {n : ℕ} (hn : 0 < n) : x ∈ E n ↔ x ^ (2 ^ n) = x := by
  have hs : (X ^ (2 ^ n) - X : K[X]).Separable :=
    galois_poly_separable 2 _ (dvd_pow (dvd_refl 2) hn.ne')
  simp [E, mem_roots hs.ne_zero, sub_eq_zero]

lemma card_E {n : ℕ} (hn : 0 < n) : #(E n) = 2 ^ n := by
  have hs : (X ^ (2 ^ n) - X : K[X]).Separable :=
    galois_poly_separable 2 _ (dvd_pow (dvd_refl 2) hn.ne')
  rw [E, Multiset.toFinset_card_of_nodup (nodup_roots hs),
      (IsAlgClosed.splits _).natDegree_eq_card_roots.symm,
      natDegree_sub_eq_left_of_natDegree_lt (by simpa using one_lt_pow₀ (a := 2) (by decide : 1 < (2 : ℕ)) hn.ne'), natDegree_X_pow]

end
end Flat
namespace Flat
noncomputable section
open scoped Classical

lemma EofR {n : ℕ} (hn : 0 < n) {x : K} : x ∈ E n ↔ x ∈ R n :=
  (mem_E hn).trans mem_R.symm

lemma eMul {n : ℕ} (hn : 0 < n) {x y : K} (hx : x ∈ E n) (hy : y ∈ E n) :
    x * y ∈ E n :=
  (EofR hn).mpr ((R n).mul_mem ((EofR hn).mp hx) ((EofR hn).mp hy))

lemma eSub {n : ℕ} (hn : 0 < n) {x y : K} (hx : x ∈ E n) (hy : y ∈ E n) :
    x - y ∈ E n :=
  (EofR hn).mpr ((R n).sub_mem ((EofR hn).mp hx) ((EofR hn).mp hy))

lemma eAdd {n : ℕ} (hn : 0 < n) {x y : K} (hx : x ∈ E n) (hy : y ∈ E n) :
    x + y ∈ E n :=
  (EofR hn).mpr ((R n).add_mem ((EofR hn).mp hx) ((EofR hn).mp hy))

lemma ePow {n : ℕ} (hn : 0 < n) {x : K} (hx : x ∈ E n) (m : ℕ) :
    x ^ m ∈ E n :=
  (EofR hn).mpr ((R n).pow_mem ((EofR hn).mp hx) _)

lemma eInv {n : ℕ} (hn : 0 < n) {x : K} (hx : x ∈ E n) :
    x⁻¹ ∈ E n :=
  (EofR hn).mpr ((R n).inv_mem ((EofR hn).mp hx))

lemma ezero {n : ℕ} (hn : 0 < n) : (0 : K) ∈ E n :=
  (EofR hn).mpr (R n).zero_mem

lemma eone {n : ℕ} (hn : 0 < n) : (1 : K) ∈ E n :=
  (EofR hn).mpr (R n).one_mem

lemma double {n : ℕ} (hn : 0 < n) {x : K} (hx : x ∈ E n) :
    x ∈ E (2 * n) := by
  have h : x ^ (2 ^ n) = x := (mem_E hn).mp hx
  rw [mem_E (by omega), two_mul, pow_add, pow_mul, h, h]

lemma cube {n : ℕ} (hn : 0 < n) {x : K} (hx : x ∈ E n) :
    x ∈ E (3 * n) := by
  have h : x ^ (2 ^ n) = x := (mem_E hn).mp hx
  rw [mem_E (by omega), show 3 * n = n + n + n by omega, pow_add, pow_add,
    pow_mul, pow_mul, h, h, h]

lemma conjugate {n : ℕ} (hn : 0 < n) {x : K} (hx : x ∈ E (3 * n)) :
    x ^ ((2 ^ n) ^ 3 : ℕ) = x := by
  rw [← pow_mul, Nat.mul_comm n, ← mem_E (by omega)]
  exact hx

lemma notDouble {n : ℕ} (hn : 0 < n) {x : K} (hx : x ∈ E (3 * n)) (h : x ∉ E n) :
    x ∉ E (2 * n) := by
  intro hh
  have h2 := (mem_E (by omega : 0 < 2 * n)).mp hh
  have h3 := (mem_E (by omega : 0 < 3 * n)).mp hx
  rw [show 3 * n = 2 * n + n by omega, pow_add, pow_mul, h2] at h3
  exact h ((mem_E hn).mpr h3)

end
end Flat

namespace Flat
noncomputable section
open scoped Classical ComplexConjugate

structure Good (n : ℕ) (f : K → ℂ) : Prop where
  zero : f 0 = 0
  norm : ∀ z ∈ E (3 * n), z ≠ 0 → ‖f z‖ = 1
  mul : ∀ x ∈ E (3 * n), ∀ y ∈ E (3 * n), f (x * y) = f x * f y
  nontriv : ∃ z ∈ E (3 * n), z ≠ 0 ∧ f z ≠ 1

lemma sumPerm {α β : Type*} [DecidableEq α] [AddCommMonoid β] {s : Finset α}
    (g : α → α) (f : α → β) (hg : ∀ x ∈ s, g x ∈ s) (hi : Set.InjOn g ↑s) :
    ∑ x ∈ s, f (g x) = ∑ x ∈ s, f x := by
  have he : s.image g = s := Finset.eq_of_subset_of_card_le
    (Finset.image_subset_iff.mpr hg) (Finset.card_image_of_injOn hi).ge
  rw [← Finset.sum_image hi, he]

lemma Good.one {n : ℕ} (hn : 0 < n) {f : K → ℂ} (hf : Good n f) : f 1 = 1 := by
  have he := hf.mul 1 (eone (by omega : 0 < 3 * n)) 1 (eone (by omega))
  have hz := hf.norm 1 (eone (by omega : 0 < 3 * n)) one_ne_zero
  rw [one_mul] at he
  have hne : f 1 ≠ 0 := norm_ne_zero_iff.mp (hz ▸ one_ne_zero)
  exact mul_left_cancel₀ hne (by rw [← he, mul_one])

lemma Good.sum {n : ℕ} (hn : 0 < n) {f : K → ℂ} (hf : Good n f) :
    ∑ z ∈ E (3 * n), f z = 0 := by
  obtain ⟨a, ha, ha0, ha1⟩ := hf.nontriv
  have ee : f a * ∑ z ∈ E (3 * n), f z = ∑ z ∈ E (3 * n), f z := by
    rw [Finset.mul_sum]
    refine (Finset.sum_congr rfl (fun z hz ↦ (hf.mul _ ha _ hz).symm)).trans ?_
    exact sumPerm (fun z ↦ a * z) f (fun _ hz ↦ eMul (by omega) ha hz)
      (fun _ _ _ _ eq ↦ mul_left_cancel₀ ha0 eq)
  by_contra hne
  exact ha1 ((mul_eq_right₀ hne).mp ee)

lemma Good.corr {n : ℕ} (hn : 0 < n) {f : K → ℂ} (hf : Good n f)
    {x y : K} (hx : x ∈ E (3 * n)) (hy : y ∈ E (3 * n)) :
    (∑ z ∈ E (3 * n), f (z + x) * conj (f (z + y))) =
      (if x = y then (#(E (3 * n)) : ℂ) else 0) - 1 := by
  have hp : 0 < 3 * n := by omega
  have hg := eSub hp hx hy
  let g := fun z : K ↦ 1 + (x - y) * z⁻¹
  have hc : (∑ z ∈ E (3 * n), f (g z)) =
      (if x = y then (#(E (3 * n)) : ℂ) else 0) := by
    split_ifs with he
    · simp [g, he, hf.one hn]
    · refine (sumPerm g f (fun z hz ↦ eAdd hp (eone hp) (eMul hp hg (eInv hp hz))) ?_).trans
        (hf.sum hn)
      intro u _ v _ h
      exact inv_injective (mul_left_cancel₀ (sub_ne_zero.mpr he) (add_left_cancel h))
  rw [← hc, ← sumPerm (fun z ↦ z + y)
    (fun z ↦ f (g z)) (s := E (3 * n)) (fun _ hz ↦ eAdd hp hz hy)
    (fun _ _ _ _ h ↦ add_right_cancel h)]
  have hj : (∑ z ∈ E (3 * n), if z = -y then (1 : ℂ) else 0) = 1 := by
    have hm : -y ∈ E (3 * n) := by simpa using eSub hp (ezero hp) hy
    simp [hm]
  rw [← hj, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun z hz ↦ ?_)
  by_cases h : z = -y
  · simp [h, hf.zero, g, hf.one hn]
  have hz0 : z + y ≠ 0 := fun eq ↦ h (eq_neg_of_add_eq_zero_left eq)
  have hzy := eAdd hp hz hy
  have h1 : g (z + y) * (z + y) = z + x := by
    unfold g
    rw [add_mul, mul_assoc, inv_mul_cancel₀ hz0]
    ring
  have hgm := eAdd hp (eone hp) (eMul hp hg (eInv hp hzy))
  rw [if_neg h, sub_zero, ← h1, hf.mul _ hgm _ hzy, mul_assoc, Complex.mul_conj',
    hf.norm _ hzy hz0, Complex.ofReal_one, one_pow, mul_one]

lemma Good.moment {n : ℕ} (hn : 0 < n) {f : K → ℂ} (hf : Good n f)
    {H : Finset K} (hH : H ⊆ E (3 * n)) :
    ∑ z ∈ E (3 * n), ‖∑ v ∈ H, f (z + v)‖ ^ 2 =
      (#H : ℝ) * ((#(E (3 * n)) : ℝ) - #H) := by
  apply Complex.ofReal_injective
  push_cast
  simp_rw [← Complex.mul_conj', map_sum, Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  refine Eq.trans (b := ∑ _ ∈ H, ((#(E (3 * n)) : ℂ) - #H)) ?_ (by simp [mul_sub])
  refine Finset.sum_congr rfl (fun x hx ↦ ?_)
  rw [Finset.sum_comm]
  refine Eq.trans (b := ∑ y ∈ H, ((if x = y then (#(E (3 * n)) : ℂ) else 0) - 1))
    (Finset.sum_congr rfl (fun y hy ↦ hf.corr hn (hH hx) (hH hy))) ?_
  rw [Finset.sum_sub_distrib]
  simp [hx]
end
end Flat

namespace Flat
noncomputable section
open scoped Classical

lemma quadratic_indep {n : ℕ} (hn : 0 < n) {θ : K} (hθ : θ ∈ E (3 * n))
    (h : θ ∉ E n) {a b c : K} (ha : a ∈ E n) (hb : b ∈ E n) (hc : c ∈ E n)
    (he : a * θ ^ 2 + b * θ + c = 0) : a = 0 ∧ b = 0 ∧ c = 0 := by
  let F := iterateFrobenius K 2 n
  have h1 : F θ ≠ θ := fun eq ↦ h ((mem_E hn).mpr eq)
  have h2 : F (F θ) ≠ θ := by
    intro eq
    apply notDouble hn hθ h
    rw [mem_E (by omega), two_mul, pow_add, pow_mul]
    exact eq
  have hfa : F a = a := (mem_E hn).mp ha
  have hfb : F b = b := (mem_E hn).mp hb
  have hfc : F c = c := (mem_E hn).mp hc
  have hfe := congrArg F he
  simp only [map_add, map_mul, map_pow, map_zero, hfa, hfb, hfc] at hfe
  have hlin : a * (F θ + θ) + b = 0 := by
    apply (mul_eq_zero.mp (show (F θ - θ) * (a * (F θ + θ) + b) = 0 by
      linear_combination hfe - he)).resolve_left (sub_ne_zero.mpr h1)
  have hfl := congrArg F hlin
  simp only [map_add, map_mul, map_zero, hfa, hfb] at hfl
  have ha0 : a = 0 := by
    apply (mul_eq_zero.mp (show a * (F (F θ) - θ) = 0 by
      linear_combination hfl - hlin)).resolve_right (sub_ne_zero.mpr h2)
  simp only [ha0, zero_mul, zero_add] at hlin he
  exact ⟨ha0, hlin, by simpa [hlin] using he⟩

def plane (n : ℕ) (θ : K) : Finset K :=
  (E n ×ˢ E n).image fun w ↦ w.1 * θ + w.2

lemma mem_plane {n : ℕ} {θ z : K} :
    z ∈ plane n θ ↔ ∃ a ∈ E n, ∃ b ∈ E n, a * θ + b = z := by
  simp [plane, Finset.mem_product, and_assoc]

lemma pair_inj {n : ℕ} (hn : 0 < n) {θ : K} (hθ : θ ∈ E (3 * n)) (h : θ ∉ E n) :
    Set.InjOn (fun w : K × K ↦ w.1 * θ + w.2) ↑(E n ×ˢ E n) := by
  rintro ⟨a, b⟩ hab ⟨c, d⟩ hcd he
  obtain ⟨ha, hb⟩ := Finset.mem_product.mp hab
  obtain ⟨hc, hd⟩ := Finset.mem_product.mp hcd
  change a * θ + b = c * θ + d at he
  obtain ⟨_, hac, hbd⟩ := quadratic_indep hn hθ h (ezero hn) (eSub hn ha hc) (eSub hn hb hd)
    (by dsimp; linear_combination he)
  exact Prod.ext (sub_eq_zero.mp hac) (sub_eq_zero.mp hbd)

lemma planeSubset {n : ℕ} (hn : 0 < n) {θ : K} (hθ : θ ∈ E (3 * n)) :
    plane n θ ⊆ E (3 * n) := by
  intro z hz
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_plane.mp hz
  exact eAdd (by omega) (eMul (by omega) (cube hn ha) hθ) (cube hn hb)

lemma planeAct {n : ℕ} (hn : 0 < n) {θ a x y : K} (ha : a ∈ E n)
    (hx : x ∈ plane n θ) (hy : y ∈ plane n θ) :
    a * x - y ∈ plane n θ := by
  obtain ⟨r, hr, s, hs, rfl⟩ := mem_plane.mp hx
  obtain ⟨t, ht, u, hu, rfl⟩ := mem_plane.mp hy
  exact mem_plane.mpr ⟨_, eSub hn (eMul hn ha hr) ht, _, eSub hn (eMul hn ha hs) hu, by ring⟩

lemma planeNorm {n : ℕ} (hn : 0 < n) {θ : K} (hθ : θ ∈ E (3 * n)) {f : K → ℂ} (hf : Good n f)
    {a x : K} (ha : a ∈ E n) (ha0 : a ≠ 0) (hx : x ∈ plane n θ) :
    ‖∑ z ∈ plane n θ, f (a * θ ^ 2 + x + z)‖ =
    ‖∑ z ∈ plane n θ, f (θ ^ 2 + z)‖ := by
  rw [← sumPerm (fun z ↦ a * z - x) (fun z ↦ f (a * θ ^ 2 + x + z))
    (s := plane n θ) (fun _ hz ↦ planeAct hn ha hz hx)
    (fun _ _ _ _ he ↦ mul_left_cancel₀ ha0 (sub_left_inj.mp he))]
  have hp : 0 < 3 * n := by omega
  have he : (∑ z ∈ plane n θ, f (a * θ ^ 2 + x + (a * z - x))) =
      f a * ∑ z ∈ plane n θ, f (θ ^ 2 + z) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun z hz ↦ ?_)
    rw [← hf.mul _ (cube hn ha) _ (eAdd hp (ePow hp hθ _) (planeSubset hn hθ hz))]
    congr 1
    ring
  rw [he, norm_mul, hf.norm _ (cube hn ha) ha0, one_mul]

lemma planeInj {n : ℕ} (hn : 0 < n) {θ : K} (hθ : θ ∈ E (3 * n)) (h : θ ∉ E n) :
    Set.InjOn (fun w : K × K ↦ w.1 * θ ^ 2 + w.2)
      ↑((E n).erase 0 ×ˢ plane n θ) := by
  rintro ⟨a, x⟩ hax ⟨b, y⟩ hby he
  change a * θ ^ 2 + x = b * θ ^ 2 + y at he
  have ha : a ∈ E n := Finset.mem_of_mem_erase (Finset.mem_product.mp hax).1
  have hb : b ∈ E n := Finset.mem_of_mem_erase (Finset.mem_product.mp hby).1
  have hx : x ∈ plane n θ := (Finset.mem_product.mp hax).2
  have hy : y ∈ plane n θ := (Finset.mem_product.mp hby).2
  obtain ⟨r, hr, s, hs, rfl⟩ := mem_plane.mp hx
  obtain ⟨t, ht, u, hu, rfl⟩ := mem_plane.mp hy
  have hab := (quadratic_indep hn hθ h (eSub hn ha hb) (eSub hn hr ht) (eSub hn hs hu)
    (by linear_combination he)).1
  obtain rfl := sub_eq_zero.mp hab
  exact Prod.ext rfl (add_left_cancel he)

theorem plane_bound {n : ℕ} (hn : 0 < n) {θ : K} (hθ : θ ∈ E (3 * n)) (h : θ ∉ E n)
    {f : K → ℂ} (hf : Good n f) :
    ‖∑ a ∈ E n, ∑ b ∈ E n, f (θ ^ 2 + a * θ + b)‖ ≤ 2 ^ n := by
  let H := plane n θ
  let c := ‖∑ v ∈ H, f (θ ^ 2 + v)‖
  let D := (E n).erase 0 ×ˢ H
  let g := fun w : K × K ↦ w.1 * θ ^ 2 + w.2
  have hc : ‖∑ a ∈ E n, ∑ b ∈ E n, f (θ ^ 2 + a * θ + b)‖ = c := by
    unfold c H plane
    rw [Finset.sum_image (pair_inj hn hθ h), Finset.sum_product]
    simp [add_assoc]
  rw [hc]
  have hsub : D.image g ⊆ E (3 * n) := by
    rw [Finset.image_subset_iff]
    intro w hw
    obtain ⟨ha, hx⟩ := Finset.mem_product.mp hw
    exact eAdd (by omega) (eMul (by omega)
      (cube hn (Finset.mem_of_mem_erase ha)) (ePow (by omega) hθ _)) (planeSubset hn hθ hx)
  have hi : (#D : ℝ) * c ^ 2 ≤ (#H : ℝ) * ((#(E (3 * n)) : ℝ) - #H) := by
    rw [← hf.moment hn (planeSubset hn hθ)]
    refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hsub (by intros; positivity))
    rw [Finset.sum_image (planeInj hn hθ h), ← nsmul_eq_mul, ← Finset.sum_const]
    refine le_of_eq (Finset.sum_congr rfl fun w hw ↦ ?_)
    obtain ⟨ha, hx⟩ := Finset.mem_product.mp hw
    obtain ⟨ha0, ha⟩ := Finset.mem_erase.mp ha
    exact congrArg (fun t : ℝ ↦ t ^ 2) (planeNorm hn hθ hf ha ha0 hx).symm
  have hp : 1 < (2 : ℕ) ^ n := one_lt_pow₀ (by decide) hn.ne'
  have hpc : 1 < (2 : ℝ) ^ n := by exact_mod_cast hp
  have hH : #H = 2 ^ n * 2 ^ n := by
    unfold H plane
    rw [Finset.card_image_of_injOn (pair_inj hn hθ h), Finset.card_product, card_E hn]
  rw [show D = _ ×ˢ _ from rfl, Finset.card_product, Finset.card_erase_of_mem (ezero hn),
    card_E hn, hH, card_E (show 0 < 3 * n by omega), Nat.mul_comm 3, pow_mul,
    Nat.cast_mul, Nat.cast_sub hp.le] at hi
  push_cast at hi
  have hs : c ^ 2 ≤ ((2 : ℝ) ^ n) ^ 2 := by
    apply le_of_mul_le_mul_left _ (show 0 < (2 ^ n - 1 : ℝ) * (2 ^ n * 2 ^ n) from
      mul_pos (sub_pos.mpr hpc) (by positivity))
    exact hi.trans_eq (by ring)
  nlinarith

end
end Flat

namespace Flat
noncomputable section
open scoped Classical

lemma unitE {n : ℕ} (hn : 0 < n) {z : K} (hz : z ≠ 0) :
    z ∈ E n ↔ z ^ (2 ^ n - 1) = 1 := by
  rw [mem_E hn]
  constructor
  · intro he
    apply mul_right_cancel₀ hz
    rw [one_mul, ← pow_succ, Nat.sub_add_cancel (show 1 ≤ 2 ^ n from Nat.one_le_pow _ _ (by decide))]
    exact he
  · intro he
    calc
      z ^ (2 ^ n) = z ^ (2 ^ n - 1) * z := by
        rw [← pow_succ, Nat.sub_add_cancel (show 1 ≤ 2 ^ n from Nat.one_le_pow _ _ (by decide))]
      _ = z := by rw [he, one_mul]

lemma pushRoot {m n r : ℕ} (hm : 0 < m) (hn : 0 < n)
    (he : r * (2 ^ (3 * m) - 1) + 1 = 2 ^ (3 * n)) {z : K} (hz : z ∈ E (3 * n)) :
    z ^ r ∈ E (3 * m) := by
  by_cases hz0 : z = 0
  · obtain hr | hr := Nat.eq_zero_or_pos r
    · simpa [hr] using eone (show 0 < 3 * m by omega)
    · simpa [hz0, zero_pow hr.ne'] using ezero (show 0 < 3 * m by omega)
  rw [unitE (by omega) (pow_ne_zero _ hz0), ← pow_mul, show r * (2 ^ (3 * m) - 1) =
    2 ^ (3 * n) - 1 by omega, ← unitE (by omega) hz0]
  exact hz

lemma Good.lift {m n r : ℕ} (hm : 0 < m) (hn : 0 < n) (hr : 0 < r)
    (he : r * (2 ^ (3 * m) - 1) + 1 = 2 ^ (3 * n)) {f : K → ℂ} (hf : Good m f) :
    Good n (fun z ↦ f (z ^ r)) := by
  refine ⟨by simpa [zero_pow hr.ne'] using hf.zero,
    fun z hz hz0 ↦ hf.norm _ (pushRoot hm hn he hz) (pow_ne_zero _ hz0),
    fun x hx y hy ↦ ?_, ?_⟩
  · rw [mul_pow]
    exact hf.mul _ (pushRoot hm hn he hx) _ (pushRoot hm hn he hy)
  obtain ⟨z, hz, hz0, hfz⟩ := hf.nontriv
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq z hr
  have hw0 : w ≠ 0 := fun ew ↦ hz0 (by rw [← hw, ew, zero_pow hr.ne'])
  refine ⟨w, ?_, hw0, hw.symm ▸ hfz⟩
  rw [unitE (by omega) hw0, ← he, Nat.add_sub_cancel, pow_mul, hw, ← unitE (by omega) hz0]
  exact hz

def scaled (n r : ℕ) (θ : K) (f : K → ℂ) :=
  ‖∑ x ∈ E n, f ((θ + x) ^ r)‖ / Real.sqrt (2 ^ n)

lemma nextPower {m n r : ℕ}
    (he : r * (2 ^ (3 * m) - 1) + 1 = 2 ^ (3 * n)) :
    (((2 ^ n) ^ 3 + 1) * r) * (2 ^ (3 * m) - 1) + 1 = 2 ^ (3 * (2 * n)) := by
  rw [show 3 * (2 * n) = 3 * n * 2 by ring, pow_mul (2 : ℕ) (3 * n) 2, ← pow_mul (2 : ℕ) n 3, Nat.mul_comm n 3, ← he]
  ring

end
end Flat

namespace Flat
noncomputable section
open scoped Classical

/- Two maps to the coefficient plane of monic quadratics. The first
takes conjugate roots and the second takes ordered rational roots. -/
private def pairCoeff (w : K × K) : K × K := (w.1 + w.2, w.1 * w.2)

private def conjCoeff (n : ℕ) (x : K) : K × K :=
  pairCoeff (x, x ^ (2 ^ n))

private lemma pairCoeff_eq {x y : K × K} (h : pairCoeff x = pairCoeff y) :
    x = y ∨ x = y.swap := by
  obtain ⟨a, b⟩ := x
  obtain ⟨c, d⟩ := y
  change (a + b, a * b) = (c + d, c * d) at h
  obtain ⟨hs, hp⟩ := Prod.mk.inj h
  have hh : (a - c) * (a - d) = 0 := by linear_combination a * hs - hp
  rcases mul_eq_zero.mp hh with he | he
  · have hac := sub_eq_zero.mp he
    subst c
    exact Or.inl (Prod.ext rfl (add_left_cancel hs))
  · have had := sub_eq_zero.mp he
    subst d
    rw [add_comm c] at hs
    exact Or.inr (Prod.ext rfl (add_left_cancel hs))

private lemma common_fiber {n : ℕ} (hn : 0 < n) {x : K} {z : K × K}
    (hz : z ∈ E n ×ˢ E n) (h : conjCoeff n x = pairCoeff z) :
    z = (x, x) := by
  have he : pairCoeff (x, x ^ (2 ^ n)) = pairCoeff z := h
  obtain ⟨ha, hb⟩ := Finset.mem_product.mp hz
  rcases pairCoeff_eq he with he | he
  · have hx : x ∈ E n := (show x = z.1 from congrArg Prod.fst he).symm ▸ ha
    rw [(mem_E hn).mp hx] at he
    exact he.symm
  · have hx : x ∈ E n := (show x = z.2 from congrArg Prod.fst he).symm ▸ hb
    rw [(mem_E hn).mp hx] at he
    exact (by simpa using congrArg Prod.swap he.symm)

private lemma fiber_upper (n : ℕ) (hn : 0 < n) (w : K × K) :
    #{x ∈ E (2 * n) | conjCoeff n x = w} +
      #{z ∈ E n ×ˢ E n | pairCoeff z = w} ≤ 2 := by
  let C := {x ∈ E (2 * n) | conjCoeff n x = w}
  let D := {z ∈ E n ×ˢ E n | pairCoeff z = w}
  change #C + #D ≤ 2
  have hboth : ∀ x ∈ C, ∀ z ∈ D, z = (x, x) := by
    intro x hx z hz
    obtain ⟨hz, he⟩ := Finset.mem_filter.mp hz
    exact common_fiber hn hz (((Finset.mem_filter.mp hx).2).trans he.symm)
  by_cases hC : C.Nonempty
  · obtain ⟨x, hx⟩ := hC
    by_cases hD : D.Nonempty
    · obtain ⟨z, hz⟩ := hD
      have h1 : #C ≤ 1 := Finset.card_le_one.mpr fun u hu v hv ↦
        congrArg Prod.fst ((hboth u hu z hz).symm.trans (hboth v hv z hz))
      have h2 : #D ≤ 1 := Finset.card_le_one.mpr fun u hu v hv ↦
        (hboth x hx u hu).trans (hboth x hx v hv).symm
      omega
    rw [Finset.not_nonempty_iff_eq_empty.mp hD, Finset.card_empty, add_zero]
    have hsub : C ⊆ {x, x ^ (2 ^ n)} := by
      intro y hy
      have he : pairCoeff (y, y ^ (2 ^ n)) = pairCoeff (x, x ^ (2 ^ n)) :=
        ((Finset.mem_filter.mp hy).2).trans (Finset.mem_filter.mp hx).2.symm
      rw [Finset.mem_insert, Finset.mem_singleton]
      rcases pairCoeff_eq he with he | he
      · exact Or.inl (congrArg Prod.fst he)
      · exact Or.inr (congrArg Prod.fst he)
    exact (Finset.card_le_card hsub).trans Finset.card_le_two
  rw [Finset.not_nonempty_iff_eq_empty.mp hC, Finset.card_empty, zero_add]
  by_cases hD : D.Nonempty
  · obtain ⟨z, hz⟩ := hD
    have hsub : D ⊆ {z, z.swap} := by
      intro y hy
      rw [Finset.mem_insert, Finset.mem_singleton]
      exact pairCoeff_eq (((Finset.mem_filter.mp hy).2).trans (Finset.mem_filter.mp hz).2.symm)
    exact (Finset.card_le_card hsub).trans Finset.card_le_two
  simp [Finset.not_nonempty_iff_eq_empty.mp hD]

/-- Counting inputs gives equality in every fiber, including repeated roots. -/
private lemma double_sum {α β γ : Type*} [DecidableEq γ] {X : Finset α} {Y : Finset β}
    {W : Finset γ} {u : α → γ} {v : β → γ}
    (hu : ∀ i ∈ X, u i ∈ W) (hv : ∀ j ∈ Y, v j ∈ W)
    (hcard : #X + #Y = #W * 2)
    (hle : ∀ w ∈ W, #{i ∈ X | u i = w} + #{j ∈ Y | v j = w} ≤ 2) (F : γ → ℂ) :
    (∑ i ∈ X, F (u i)) + (∑ j ∈ Y, F (v j)) = 2 * ∑ w ∈ W, F w := by
  have heq : ∀ w ∈ W, #{i ∈ X | u i = w} + #{j ∈ Y | v j = w} = 2 := by
    intro w hw
    by_contra hne
    have hlt := Finset.sum_lt_sum hle ⟨w, hw, lt_of_le_of_ne (hle w hw) hne⟩
    rw [Finset.sum_add_distrib, ← Finset.card_eq_sum_card_fiberwise hu,
      ← Finset.card_eq_sum_card_fiberwise hv, Finset.sum_const, smul_eq_mul, hcard] at hlt
    exact lt_irrefl _ hlt
  rw [← Finset.sum_fiberwise_of_maps_to' hu F, ← Finset.sum_fiberwise_of_maps_to' hv F,
    ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun w hw ↦ ?_
  rw [Finset.sum_const, Finset.sum_const, ← add_smul, heq w hw]
  simp [two_mul]

private lemma conjugate_pair {n : ℕ} (hn : 0 < n) {x : K} (hx : x ∈ E (2 * n)) :
    (x ^ (2 ^ n)) ^ (2 ^ n) = x := by
  rw [← pow_mul, ← pow_add, ← two_mul, ← mem_E (by omega)]
  exact hx

theorem count_quadratics (n : ℕ) (hn : 0 < n)
    (θ : K) (ht : θ ^ ((2 ^ n) ^ 3 : ℕ) = θ) (f : K → ℂ) :
    (∑ y ∈ E (2 * n), f ((θ + y) ^ ((2 ^ n) ^ 3 + 1 : ℕ))) +
      (∑ x ∈ E n, ∑ y ∈ E n, f ((θ + x) * (θ + y))) =
    2 * ∑ a ∈ E n, ∑ b ∈ E n, f (θ ^ 2 + a * θ + b) := by
  let F := fun w : K × K ↦ f (θ ^ 2 + w.1 * θ + w.2)
  have hc : ∀ x ∈ E (2 * n), conjCoeff n x ∈ E n ×ˢ E n := by
    intro x hx
    rw [Finset.mem_product]
    let φ := iterateFrobenius K 2 n
    have hφ : φ (φ x) = x := conjugate_pair hn hx
    constructor
    · apply (mem_E hn).mpr
      change φ (x + φ x) = x + φ x
      rw [map_add, hφ, add_comm]
    · apply (mem_E hn).mpr
      change φ (x * φ x) = x * φ x
      rw [map_mul, hφ, mul_comm]
  have hp : ∀ z ∈ E n ×ˢ E n, pairCoeff z ∈ E n ×ˢ E n := by
    intro z hz
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp hz
    exact Finset.mem_product.mpr ⟨eAdd hn ha hb, eMul hn ha hb⟩
  have hsize : #(E (2 * n)) + #(E n ×ˢ E n) = #(E n ×ˢ E n) * 2 := by
    rw [Finset.card_product, card_E hn, card_E (by omega), two_mul n, pow_add, mul_two]
  have hh := double_sum hc hp hsize (fun w _ ↦ fiber_upper n hn w) F
  rw [Finset.sum_product, Finset.sum_product] at hh
  refine Eq.trans ?_ hh
  congr 1
  · refine Finset.sum_congr rfl fun x hx ↦ ?_
    have he : (θ + x) ^ ((2 ^ n) ^ 3 : ℕ) = θ ^ ((2 ^ n) ^ 3 : ℕ) + x ^ ((2 ^ n) ^ 3 : ℕ) := by
      rw [← pow_mul]
      exact map_add (iterateFrobenius K 2 (n * 3)) θ x
    have hx3 : x ^ ((2 ^ n) ^ 3 : ℕ) = x ^ (2 ^ n) := by
      rw [show (2 ^ n) ^ 3 = (2 ^ n) * (2 ^ n) * (2 ^ n) by ring,
        pow_mul, pow_mul, conjugate_pair hn hx]
    rw [pow_succ, he, ht, hx3]
    dsimp [F, conjCoeff, pairCoeff]
    congr 1
    ring
  · refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
    dsimp [F, pairCoeff]
    congr 1
    ring

end
end Flat

namespace Flat
noncomputable section
open scoped Classical

lemma scaled_increase {m n r : ℕ} (hm : 0 < m) (hn : 0 < n) (hr : 0 < r)
    (he : r * (2 ^ (3 * m) - 1) + 1 = 2 ^ (3 * n)) {f : K → ℂ} (hf : Good m f)
    {θ : K} (hθ : θ ∈ E (3 * n)) (h : θ ∉ E n) :
    scaled n r θ f ^ 2 ≤ 2 + scaled (2 * n) (((2 ^ n) ^ 3 + 1) * r) θ f := by
  let g := fun z ↦ f (z ^ r)
  let S := ∑ x ∈ E n, g (θ + x)
  let S' := ∑ y ∈ E (2 * n), f ((θ + y) ^ ((((2 ^ n) ^ 3 + 1) * r) : ℕ))
  let T := ∑ a ∈ E n, ∑ b ∈ E n, g (θ ^ 2 + a * θ + b)
  have hg : Good n g := hf.lift hm hn hr he
  have hT : ‖T‖ ≤ 2 ^ n := plane_bound hn hθ h hg
  have hS : S' + S ^ 2 = 2 * T := by
    refine Eq.trans ?_ (count_quadratics n hn θ (conjugate hn hθ) g)
    congr 1
    · unfold S' g
      exact Finset.sum_congr rfl fun y _ ↦ by rw [pow_mul (θ + y) _ r]
    · unfold S
      rw [pow_two, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun x hx ↦ Finset.sum_congr rfl fun y hy ↦ ?_
      exact (hg.mul _ (eAdd (by omega) hθ (cube hn hx)) _
        (eAdd (by omega) hθ (cube hn hy))).symm
  have hnorm : ‖S‖ ^ 2 ≤ 2 * (2 : ℝ) ^ n + ‖S'‖ := calc
    _ = ‖2 * T - S'‖ := by rw [← hS, add_sub_cancel_left, norm_pow]
    _ ≤ ‖2 * T‖ + ‖S'‖ := norm_sub_le _ _
    _ ≤ _ := by rw [norm_mul, Complex.norm_ofNat]; gcongr
  change (‖S‖ / Real.sqrt (2 ^ n)) ^ 2 ≤ 2 + ‖S'‖ / Real.sqrt (2 ^ (2 * n))
  rw [div_pow, Real.sq_sqrt (by positivity), Nat.mul_comm 2 n, pow_mul,
    Real.sqrt_sq (by positivity)]
  field_simp
  linarith

end
end Flat

namespace Flat
noncomputable section
open Polynomial
open scoped Classical

/-! ### The auxiliary polynomial for a cubic character fiber

We use the Stepanov method, following the idea of the earlier Lean proof by
@cybergenesis621 (open-math-agents #5158). In this implementation a degree budget
for normalized Hasse derivatives is propagated from linear factors by multiplication.
-/

namespace Stepanov

/-- On the fiber, every normalized Hasse derivative agrees with a polynomial of
controlled degree, up to a common, order-independent weight. -/
def Budget (s : Finset K) (R : K[X]) (m : ℕ) (F : K[X]) (w : K → K) (l : ℕ) : Prop :=
  ∀ r < m, ∃ Q : K[X], Q.natDegree ≤ l + 3 * r ∧
    ∀ z ∈ s, R.eval z ^ r * (hasseDeriv r F).eval z = w z * Q.eval z

variable {s : Finset K} {R : K[X]} {m : ℕ}

theorem Budget.mul {P Q : K[X]} {v w : K → K} {i j : ℕ}
    (hp : Budget s R m P v i) (hq : Budget s R m Q w j) :
    Budget s R m (P * Q) (fun z ↦ v z * w z) (i + j) := by
  choose! U hu eu using hp
  choose! V hv ev using hq
  intro r hr
  refine ⟨∑ ij ∈ Finset.HasAntidiagonal.antidiagonal r, U ij.1 * V ij.2, ?_, ?_⟩
  · refine natDegree_sum_le_of_forall_le _ _ fun ab hab ↦ natDegree_mul_le.trans ?_
    have h := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
    have h1 := hu ab.1 (by omega)
    have h2 := hv ab.2 (by omega)
    omega
  intro z hz
  rw [hasseDeriv_mul, eval_finsetSum, eval_finsetSum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ab hab ↦ ?_
  have h := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
  rw [eval_mul, eval_mul, ← h, pow_add]
  linear_combination
    R.eval z ^ ab.2 * (hasseDeriv ab.2 Q).eval z * eu ab.1 (by omega) z hz +
    v z * (U ab.1).eval z * ev ab.2 (by omega) z hz

theorem Budget.pow {P : K[X]} {v : K → K} {i : ℕ} (hp : Budget s R m P v i) (k : ℕ) :
    Budget s R m (P ^ k) (fun z ↦ v z ^ k) (k * i) := by
  induction k with
  | zero =>
    intro r hr
    rcases r with _ | r
    · exact ⟨1, by simp, by simp⟩
    · exact ⟨0, by simp, by simp [hasseDeriv_apply_one _ (Nat.succ_pos r)]⟩
  | succ k ih =>
    simp only [pow_succ, Nat.succ_mul]
    exact ih.mul hp

theorem Budget.factor (P Q : K[X]) (he : R = P * Q) (hp : P.natDegree ≤ 1)
    (hq : Q.natDegree ≤ 2) :
    Budget s R m P (fun z ↦ P.eval z) 0 := by
  intro r hr
  rcases r with _ | _ | k
  · exact ⟨1, by simp, by simp⟩
  · refine ⟨Q * hasseDeriv 1 P, natDegree_mul_le.trans ?_, ?_⟩
    · have := natDegree_hasseDeriv_le P 1
      omega
    · intro z hz
      simp only [he, Nat.zero_add, pow_one, eval_mul, mul_assoc]
  · refine ⟨0, by simp, ?_⟩
    simp [hasseDeriv_eq_zero_of_lt_natDegree P _ (show P.natDegree < k + 2 by omega)]

theorem Budget.linear (hR : R.natDegree ≤ 3) : Budget s R m X (fun _ ↦ 1) 1 := by
  intro r hr
  refine ⟨R ^ r * hasseDeriv r X, natDegree_mul_le.trans ?_, ?_⟩
  · have hh := natDegree_hasseDeriv_le (X : K[X]) r
    rw [natDegree_X] at hh
    have := natDegree_pow_le_of_le r hR
    omega
  · simp [eval_mul, eval_pow]

theorem Budget.frobenius {n : ℕ} (hm : m < 2 ^ n) (a : K)
    (hs : ∀ z ∈ s, z ^ (2 ^ n) = z + a) :
    Budget s R m (X ^ (2 ^ n)) (fun _ ↦ 1) 1 := by
  intro r hr
  by_cases hr0 : r = 0
  · refine ⟨X + C a, by simp, ?_⟩
    intro z hz
    simp [hr0, hs z hz]
  have hd : 2 ∣ (2 ^ n).choose r :=
    Nat.Prime.dvd_choose_pow Nat.prime_two hr0 (hr.trans hm).ne
  have h0 := (CharP.cast_eq_zero_iff K 2 _).mpr hd
  have hh : hasseDeriv r (X ^ (2 ^ n) : K[X]) = 0 := by
    rw [← one_mul (X ^ (2 ^ n) : K[X]), ← C_1, C_mul_X_pow_eq_monomial,
      hasseDeriv_monomial, h0, zero_mul, map_zero]
  exact ⟨0, by simp, by simp [hh]⟩

/-- Coefficients of the auxiliary polynomial have three independent indices. -/
abbrev Ix (L J d : ℕ) := Fin L × Fin J × Fin d

variable {L J d : ℕ}

def order (q A : ℕ) (x : Ix L J d) : ℕ :=
  x.1.val + q * x.2.1.val + A * x.2.2.val

lemma order_inj (q A h : ℕ) (_hd : 1 ≤ d) (hsep : d * (L + 1) < q)
    (hdig : A * d + 1 = h * q) : Function.Injective (order (L := L) (J := J) (d := d) q A) := by
  let digit := fun x : Ix L J d ↦ d * (x.1.val + 1) - x.2.2.val
  have bounds (x : Ix L J d) :
      d * x.1.val < digit x ∧ digit x ≤ d * (x.1.val + 1) ∧ digit x < q := by
    have hq := Nat.mul_le_mul_left d (Nat.add_le_add_right x.1.isLt.le 1)
    have he : d * (x.1.val + 1) = d * x.1.val + d := by ring
    unfold digit
    omega
  have mod_eq (x : Ix L J d) : d * (order q A x + 1) % q = digit x := by
    have he : d * (order q A x + 1) = digit x + q * (d * x.2.1.val + h * x.2.2.val) := by
      have hk : x.2.2.val ≤ d * (x.1.val + 1) := by rw [mul_add, mul_one]; omega
      refine Nat.add_right_cancel (show _ + x.2.2.val = _ + x.2.2.val from ?_)
      unfold digit order
      rw [add_right_comm (_ - _) _ x.2.2.val, Nat.sub_add_cancel hk]
      linear_combination x.2.2.val * hdig
    rw [he, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (bounds x).2.2]
  intro x y he
  have hdigit := (mod_eq x).symm.trans ((congrArg (fun n : ℕ ↦ d * (n + 1) % q) he).trans (mod_eq y))
  have hle (u v : Ix L J d) (eq : digit u = digit v) : u.1.val ≤ v.1.val := by
    by_contra! hu
    have h1 := Nat.mul_le_mul_left d (show v.1.val + 1 ≤ u.1.val by omega)
    have h2 := (bounds u).1
    have h3 := (bounds v).2.1
    omega
  have hi := le_antisymm (hle x y hdigit) (hle y x hdigit.symm)
  have hk : x.2.2.val = y.2.2.val := by
    unfold digit at hdigit
    rw [hi, mul_add, mul_one] at hdigit
    omega
  have hj : x.2.1.val = y.2.1.val := by
    unfold order at he
    rw [hi, hk] at he
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < q) (by omega)
  exact Prod.ext (Fin.ext hi) (Prod.ext (Fin.ext hj) (Fin.ext hk))

def term (q A B D : ℕ) (a b : K) (x : Ix L J d) : K[X] :=
  X ^ x.1.val * (X ^ q) ^ x.2.1.val *
    (X ^ A * (X + C a) ^ B * (X + C b) ^ D) ^ x.2.2.val

lemma term_coeff (q A B D : ℕ) (a b : K) (x : Ix L J d) (u : ℕ) :
    (term q A B D a b x).coeff u =
      if order q A x ≤ u then
        (((X + C a) ^ B * (X + C b) ^ D) ^ x.2.2.val).coeff (u - order q A x)
      else 0 := by
  rw [← coeff_X_pow_mul']
  unfold term order
  rw [pow_add, pow_add, pow_mul, pow_mul, mul_assoc (X ^ A), mul_pow (X ^ A)]
  congr 1
  ring

lemma term_ne {q A h : ℕ} (hd : 1 ≤ d) (hsep : d * (L + 1) < q)
    (hdig : A * d + 1 = h * q) (B D : ℕ) {a b : K} (ha : a ≠ 0) (hb : b ≠ 0)
    (c : Ix L J d → K) (hc : ∃ x, c x ≠ 0) :
    ∑ x, c x • term q A B D a b x ≠ 0 := by
  have hs : (Finset.univ.filter fun x ↦ c x ≠ 0).Nonempty := by
    obtain ⟨x, hx⟩ := hc
    exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩⟩
  obtain ⟨x, hx, hxle⟩ := Finset.exists_min_image _ (order q A) hs
  have hcx := (Finset.mem_filter.mp hx).2
  intro he
  have hd0 := congrArg (fun p : K[X] ↦ p.coeff (order q A x)) he
  simp only [finsetSum_coeff, coeff_smul, coeff_zero] at hd0
  rw [Finset.sum_eq_single x] at hd0
  · rw [term_coeff, if_pos le_rfl, Nat.sub_self, coeff_zero_eq_eval_zero] at hd0
    simp [smul_eq_mul, hcx, ha, hb, eval_pow, eval_mul] at hd0
  · intro y _ hne
    by_cases hy : c y = 0
    · rw [hy, zero_smul]
    have hyne : order q A y ≠ order q A x := fun eq ↦ hne (order_inj q A h hd hsep hdig eq)
    have hylt := lt_of_le_of_ne (hxle y (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩)) hyne.symm
    rw [term_coeff, if_neg hylt.not_ge, smul_zero]
  · simp

lemma term_degree (q A B D : ℕ) (hA : A < q) (hB : B < q) (hD : D < q)
    (a b : K) (x : Ix L J d) :
    (term q A B D a b x).natDegree ≤ L + (J + 3 * d) * q := by
  have hbase : (X ^ A * (X + C a) ^ B * (X + C b) ^ D).natDegree ≤ 3 * q := by
    refine natDegree_mul_le.trans
      ((Nat.add_le_add (natDegree_mul_le.trans
        (Nat.add_le_add (le_of_eq (natDegree_X_pow (R := K) A)) natDegree_pow_le))
        natDegree_pow_le).trans ?_)
    rw [natDegree_X_add_C, natDegree_X_add_C]
    omega
  unfold term
  refine natDegree_mul_le.trans
    ((Nat.add_le_add (natDegree_mul_le.trans (Nat.add_le_add
        (le_of_eq (natDegree_X_pow _)) natDegree_pow_le))
      (natDegree_pow_le_of_le _ hbase)).trans ?_)
  rw [natDegree_X_pow]
  have h1 := Nat.mul_le_mul_right q x.2.1.isLt.le
  have h2 := Nat.mul_le_mul_right (3 * q) x.2.2.isLt.le
  rw [show (J + 3 * d) * q = J * q + d * (3 * q) by ring]
  omega

def scale (a b : K) : K[X] := X * (X + C a) * (X + C b)

lemma term_budget {n : ℕ} (hm : m < 2 ^ n)
    (A B D : ℕ) (a b t : K) (x : Ix L J d)
    (hs : ∀ z ∈ s, z ^ (2 ^ n) = z + a ∧ z ^ A * (z + a) ^ B * (z + b) ^ D = t) :
    ∀ r : Fin m, ∃ Q : K[X], Q.natDegree < L + J + 3 * m ∧
      ∀ z ∈ s, (scale a b).eval z ^ r.val * (hasseDeriv r.val (term (2 ^ n) A B D a b x)).eval z
        = Q.eval z := by
  have hR : (scale a b).natDegree ≤ 3 := by
    unfold scale
    exact natDegree_mul_le.trans ((Nat.add_le_add natDegree_mul_le le_rfl).trans (by simp))
  have h0 : Budget s (scale a b) m X (fun z ↦ z) 0 := by
    simpa only [eval_X] using Budget.factor (s := s) (R := scale a b) (m := m)
      X ((X + C a) * (X + C b)) (by simp [scale, mul_assoc]) (by simp)
        (natDegree_mul_le.trans (by simp))
  have scalar (c : K) : (fun z : K ↦ (X + C c).eval z) = (fun z ↦ z + c) := by
    funext z
    simp
  have h1 : Budget s (scale a b) m (X + C a) (fun z ↦ z + a) 0 := by
    rw [← scalar a]
    exact Budget.factor (s := s) (R := scale a b) (m := m)
      (X + C a) (X * (X + C b)) (by unfold scale; ring) (by simp)
        (natDegree_mul_le.trans (by simp))
  have h2 : Budget s (scale a b) m (X + C b) (fun z ↦ z + b) 0 := by
    rw [← scalar b]
    exact Budget.factor (s := s) (R := scale a b) (m := m)
      (X + C b) (X * (X + C a)) (by unfold scale; ring) (by simp)
        (natDegree_mul_le.trans (by simp))
  have h3 := (((h0.pow A).mul (h1.pow B)).mul (h2.pow D)).pow x.2.2.val
  have h4 := ((Budget.linear (s := s) (m := m) hR).pow x.1.val).mul
    ((Budget.frobenius hm a (fun z hz ↦ (hs z hz).1)).pow x.2.1.val)
  intro r
  obtain ⟨Q, hq, he⟩ := h4.mul h3 r.val r.isLt
  refine ⟨t ^ x.2.2.val • Q, (natDegree_smul_le _ _).trans_lt ?_, ?_⟩
  · simp only [Nat.mul_one, Nat.mul_zero, Nat.add_zero] at hq
    omega
  · intro z hz
    unfold term
    simpa only [one_pow, one_mul, (hs z hz).2, eval_smul, smul_eq_mul] using he z hz

lemma dependent {ι : Type} [Fintype ι] {M N : ℕ}
    (P : ι → Fin M → K[X]) (hp : ∀ i r, (P i r).natDegree < N)
    (hdim : M * N < Fintype.card ι) :
    ∃ c : ι → K, (∀ r, ∑ i, c i • P i r = 0) ∧ ∃ i, c i ≠ 0 := by
  let v := fun (i : ι) (u : Fin M × Fin N) ↦ (P i u.1).coeff u.2.val
  have hl : ¬LinearIndependent K v := by
    intro he
    have hle := he.fintype_card_le_finrank
    rw [Module.finrank_pi, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at hle
    exact hdim.not_ge hle
  obtain ⟨c, he, hc⟩ := Fintype.not_linearIndependent_iff.mp hl
  refine ⟨c, fun r ↦ ?_, hc⟩
  ext k
  rw [finsetSum_coeff, coeff_zero]
  by_cases hk : k < N
  · have h := congrFun he (r, ⟨k, hk⟩)
    simpa only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, v, coeff_smul] using h
  · exact Finset.sum_eq_zero fun i _ ↦ coeff_eq_zero_of_natDegree_lt
      (lt_of_le_of_lt (natDegree_smul_le _ _) (lt_of_lt_of_le (hp i r) (not_lt.mp hk)))

lemma root_bound {P : K[X]} (hP : P ≠ 0)
    (hm : ∀ z ∈ s, ∀ r < m, (hasseDeriv r P).eval z = 0) :
    m * #s ≤ P.natDegree := by
  have hmult (z : K) (hz : z ∈ s) : m ≤ P.roots.count z := by
    rw [count_roots, le_rootMultiplicity_iff hP]
    have hdiv : (X : K[X]) ^ m ∣ taylor z P := by
      rw [X_pow_dvd_iff]
      intro r hr
      rw [taylor_coeff]
      exact hm z hz r hr
    obtain ⟨G, he⟩ := hdiv
    refine ⟨G.comp (X - C z), ?_⟩
    have h := congrArg (fun F : K[X] ↦ F.comp (X - C z)) he
    simpa only [taylor_apply, comp_assoc, add_comp, X_comp, C_comp, sub_add_cancel, comp_X,
      mul_comp, X_pow_comp] using h
  calc
    m * #s = ∑ _ ∈ s, m := by simp [mul_comm]
    _ ≤ ∑ z ∈ s, P.roots.count z := Finset.sum_le_sum hmult
    _ ≤ ∑ z ∈ s ∪ P.roots.toFinset, P.roots.count z :=
      Finset.sum_le_sum_of_subset (Finset.subset_union_left)
    _ = P.roots.card := Multiset.sum_count_eq_card
      (fun z hz ↦ Finset.mem_union_right _ (Multiset.mem_toFinset.mpr hz))
    _ ≤ P.natDegree := card_roots' _

end Stepanov

open Stepanov in
/-- A Stepanov bound parameterized by the number of polynomial variables and
the desired multiplicity at each point. -/
theorem stepanov (n d L J m : ℕ) (_hn : 0 < n) (hd : 1 ≤ d) (hm : m < 2 ^ n)
    (hsep : d * (L + 1) < 2 ^ n)
    (hdim : m * (L + J + 3 * m) < L * J * d)
    (a b : K) (ha : a ≠ 0) (hb : b ≠ 0)
    (A B D : ℕ) (hA : A < 2 ^ n) (hB : B < 2 ^ n) (hD : D < 2 ^ n)
    (h : ℕ) (hdig : A * d + 1 = h * (2 ^ n))
    (t : K) (s : Finset K)
    (hs : ∀ z ∈ s, z ≠ 0 ∧ z + a ≠ 0 ∧ z + b ≠ 0 ∧
        z ^ (2 ^ n) = z + a ∧ z ^ A * (z + a) ^ B * (z + b) ^ D = t) :
    m * #s ≤ L + (J + 3 * d) * (2 ^ n) := by
  have hp : ∀ (x : Ix L J d) (r : Fin m), ∃ Q : K[X],
      Q.natDegree < L + J + 3 * m ∧
      ∀ z ∈ s, (scale a b).eval z ^ r.val *
        (hasseDeriv r.val (term (2 ^ n) A B D a b x)).eval z = Q.eval z :=
    fun x ↦ term_budget hm A B D a b t x fun z hz ↦ (hs z hz).2.2.2
  choose P hdeg hvalue using hp
  have hcard : m * (L + J + 3 * m) < Fintype.card (Ix L J d) := by
    simpa [Ix, mul_assoc] using hdim
  obtain ⟨c, hc, hne⟩ := dependent P hdeg hcard
  let G := ∑ x, c x • term (2 ^ n) A B D a b x
  have hG : G ≠ 0 := term_ne hd hsep hdig B D ha hb c hne
  have hGM : ∀ z ∈ s, ∀ r < m, (hasseDeriv r G).eval z = 0 := by
    intro z hz r hr
    obtain ⟨hz0, hza, hzb, _⟩ := hs z hz
    have hscale : (scale a b).eval z ≠ 0 := by
      simpa [scale] using mul_ne_zero (mul_ne_zero hz0 hza) hzb
    apply mul_left_cancel₀ (pow_ne_zero r hscale)
    rw [mul_zero]
    let u : Fin m := ⟨r, hr⟩
    calc
      _ = eval z (∑ x, c x • P x u) := by
        unfold G
        rw [map_sum, eval_finsetSum, eval_finsetSum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [map_smul, eval_smul, eval_smul, ← hvalue x u z hz]
        simp only [u, smul_eq_mul]
        ring
      _ = 0 := by rw [hc, eval_zero]
  exact (root_bound hG hGM).trans
    (natDegree_sum_le_of_forall_le _ _ fun x _ ↦ (natDegree_smul_le _ _).trans
      (term_degree _ _ _ _ hA hB hD _ _ x))

end
end Flat

namespace Flat
noncomputable section
open scoped Classical

lemma step_bound (d : ℕ) (hd : 1 ≤ d) :
    ∃ C N : ℕ, ∀ n : ℕ, 0 < n → N ≤ 2 ^ n →
      ∀ a b : K, a ≠ 0 → b ≠ 0 → ∀ A B D : ℕ, A < 2 ^ n → B < 2 ^ n → D < 2 ^ n →
      ∀ h : ℕ, A * d + 1 = h * (2 ^ n) →
      ∀ t : K, ∀ s : Finset K, (∀ z ∈ s, z ≠ 0 ∧ z + a ≠ 0 ∧ z + b ≠ 0 ∧
        z ^ (2 ^ n) = z + a ∧ z ^ A * (z + a) ^ B * (z + b) ^ D = t) →
      d * #s ≤ 2 ^ n + C * Nat.sqrt (2 ^ n) := by
  let k := 16 * d
  refine ⟨(2 + 3 * d) * (8 * k), k * k, ?_⟩
  intro n hn hN a b ha hb A B D hA hB hD h hdig t s hs
  let q := 2 ^ n
  let r := Nat.sqrt q
  let u := r / k
  let L := (3 * d + 4) * u ^ 2
  have hk : 0 < k := by unfold k; omega
  have hr : k ≤ r := Nat.le_sqrt.mpr hN
  have hu : 0 < u := Nat.div_pos hr hk
  have hu2 : 1 ≤ u ^ 2 := Nat.one_le_pow _ _ hu
  have hkr : k * u ≤ r := Nat.mul_div_le _ _
  have hru : r < k * (u + 1) := by
    simpa [u, mul_comm] using Nat.lt_mul_div_succ r hk
  have hsep : d * (L + 1) < q := calc
    d * (L + 1) ≤ d * ((3 * d + 5) * u ^ 2) := Nat.mul_le_mul_left _ (by
      unfold L; nlinarith)
    _ = (d * (3 * d + 5)) * u ^ 2 := by ring
    _ < k ^ 2 * u ^ 2 := Nat.mul_lt_mul_of_pos_right (by unfold k; nlinarith) (by positivity)
    _ = (k * u) ^ 2 := by ring
    _ ≤ r ^ 2 := Nat.pow_le_pow_left hkr _
    _ ≤ q := by simpa [pow_two] using Nat.sqrt_le q
  have hL : u ≤ L := by
    unfold L
    nlinarith [show 0 ≤ d * u ^ 2 from Nat.zero_le _]
  have hm : d * u < q := lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.le_succ_of_le hL)) hsep
  have hdim : d * u * (L + (u + 1) + 3 * (d * u)) < L * (u + 1) * d := by
    rw [mul_assoc, mul_comm _ d]
    apply Nat.mul_lt_mul_of_pos_left _ hd
    unfold L
    nlinarith
  have hf := stepanov n d L (u + 1) (d * u) hn hd hm hsep hdim a b ha hb A B D hA hB hD h
    hdig t s hs
  have hq : q ≤ 8 * k * r * u := calc
    q ≤ (r + 1) * (r + 1) := (Nat.lt_succ_sqrt q).le
    _ ≤ (2 * r) * (2 * r) := Nat.mul_le_mul (by omega) (by omega)
    _ ≤ (2 * r) * (4 * k * u) := Nat.mul_le_mul_left _ (by nlinarith)
    _ = 8 * k * r * u := by ring
  have hlq : L ≤ q := le_trans (by nlinarith : L ≤ d * (L + 1)) hsep.le
  apply Nat.le_of_mul_le_mul_right _ hu
  change d * #s * u ≤ (q + (2 + 3 * d) * (8 * k) * r) * u
  calc
    d * #s * u = d * u * #s := by ring
    _ ≤ L + (u + 1 + 3 * d) * q := hf
    _ ≤ q * u + (2 + 3 * d) * q := by nlinarith
    _ ≤ q * u + (2 + 3 * d) * (8 * k * r * u) := Nat.add_le_add_left (Nat.mul_le_mul_left _ hq) _
    _ = (q + (2 + 3 * d) * (8 * k) * r) * u := by ring

end
end Flat

namespace Flat
noncomputable section
open scoped Classical

lemma weighted_bound (s t : Finset K) (ht : 0 < #t) (g : K → K) (f : K → ℂ)
    (hg : ∀ x ∈ s, g x ∈ t) (hf : ∑ y ∈ t, f y = 0) (hn : ∀ y ∈ t, ‖f y‖ = 1)
    (L : ℕ) (hL : ∀ y ∈ t, #t * #{x ∈ s | g x = y} ≤ #s + L) :
    ‖∑ x ∈ s, f (g x)‖ ≤ (L : ℝ) := by
  let r := ((#s : ℝ) + L) / #t
  let c := fun y ↦ #{x ∈ s | g x = y}
  have hp : 0 < (#t : ℝ) := by exact_mod_cast ht
  have hrc : ∀ y ∈ t, (c y : ℝ) ≤ r := by
    intro y hy
    rw [show r = _ from rfl, le_div_iff₀ hp, mul_comm]
    exact_mod_cast hL y hy
  have hs : ∑ y ∈ t, (c y : ℂ) * f y = ∑ x ∈ s, f (g x) := by
    refine Eq.trans ?_ (Finset.sum_fiberwise_of_maps_to hg (fun x ↦ f (g x)))
    refine Finset.sum_congr rfl fun y hy ↦ ?_
    rw [← nsmul_eq_mul, show c y = _ from rfl, ← Finset.sum_const]
    exact Finset.sum_congr rfl (fun x hx ↦ congrArg f (Finset.mem_filter.mp hx).2.symm)
  have hc : ∑ y ∈ t, (c y : ℝ) = #s := by
    exact_mod_cast (Finset.card_eq_sum_card_fiberwise hg).symm
  calc
    _ = ‖∑ y ∈ t, ((r : ℂ) - c y) * f y‖ := by
      simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hf, hs, mul_zero,
        zero_sub, norm_neg]
    _ ≤ ∑ y ∈ t, ‖((r : ℂ) - c y) * f y‖ := norm_sum_le _ _
    _ = ∑ y ∈ t, (r - c y) := by
      refine Finset.sum_congr rfl fun y hy ↦ ?_
      rw [norm_mul, hn y hy, mul_one, ← Complex.ofReal_natCast,
        ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr
          (hrc y hy))]
    _ = L := by
      rw [Finset.sum_sub_distrib, hc, Finset.sum_const, nsmul_eq_mul]
      unfold r
      field_simp
      ring
end
end Flat

namespace Flat
noncomputable section
open scoped Classical

lemma expand_base {r d q : ℕ} (hd : 0 < d) (hq : 1 < q) (he : r * d + 1 = q ^ 3) :
    ∃ A B D h : ℕ, A < q ∧ B < q ∧ D < q ∧ A * d + 1 = h * q ∧
      r = A + q * B + q ^ 2 * D := by
  have hp : 0 < q := by omega
  let A := r % q
  let B := (r / q) % q
  let D := r / q / q
  have hsum : r = A + q * B + q ^ 2 * D := by
    calc
      r = A + q * (r / q) := (Nat.mod_add_div _ _).symm
      _ = A + q * (B + q * D) := by rw [show B + q * D = r / q from Nat.mod_add_div _ _]
      _ = A + q * B + q ^ 2 * D := by ring
  have hlt : r < q ^ 3 := by nlinarith
  have hD : D < q := by
    unfold D
    rw [Nat.div_lt_iff_lt_mul hp, Nat.div_lt_iff_lt_mul hp]
    simpa [pow_succ, pow_two] using hlt
  have hv : q ∣ A * d + 1 := by
    have hi : A * d + 1 + q * ((r / q) * d) = q ^ 3 := by
      calc
        _ = (A + q * (r / q)) * d + 1 := by ring
        _ = q ^ 3 := by rw [show A + q * (r / q) = r from Nat.mod_add_div _ _, he]
    exact (Nat.dvd_add_iff_left (dvd_mul_right _ ((r / q) * d))).mpr
      (hi.symm ▸ dvd_pow_self q (by decide : 3 ≠ 0))
  obtain ⟨h, hh⟩ := hv
  exact ⟨A, B, D, h, Nat.mod_lt _ hp, Nat.mod_lt _ hp, hD, hh.trans (mul_comm _ _), hsum⟩

lemma fiber_step {n r d C : ℕ} (hn : 0 < n) (hd : 0 < d)
    (he : r * d + 1 = 2 ^ (3 * n))
    (hc : ∀ a b : K, a ≠ 0 → b ≠ 0 → ∀ A B D : ℕ, A < 2 ^ n → B < 2 ^ n → D < 2 ^ n →
      ∀ h : ℕ, A * d + 1 = h * (2 ^ n) →
      ∀ t : K, ∀ s : Finset K, (∀ z ∈ s, z ≠ 0 ∧ z + a ≠ 0 ∧ z + b ≠ 0 ∧
        z ^ (2 ^ n) = z + a ∧ z ^ A * (z + a) ^ B * (z + b) ^ D = t) →
      d * #s ≤ 2 ^ n + C * Nat.sqrt (2 ^ n))
    {θ : K} (hθ : θ ∈ E (3 * n)) (h : θ ∉ E n) (t : K) :
    d * #{x ∈ E n | (θ + x) ^ r = t} ≤ 2 ^ n + C * Nat.sqrt (2 ^ n) := by
  let q : ℕ := 2 ^ n
  have hq : 1 < q := one_lt_pow₀ (by decide) hn.ne'
  have heq : r * d + 1 = q ^ 3 := by rw [he, Nat.mul_comm 3, pow_mul]
  obtain ⟨A, B, D, j, hA, hB, hD, hj, hr⟩ := expand_base hd hq heq
  let a := θ ^ q - θ
  let b := θ ^ (q ^ 2) - θ
  have ha : a ≠ 0 := sub_ne_zero.mpr fun he ↦ h ((mem_E hn).mpr he)
  have hb : b ≠ 0 := by
    apply sub_ne_zero.mpr
    intro hh
    apply notDouble hn hθ h
    rw [mem_E (by omega), Nat.mul_comm 2 n, pow_mul]
    exact hh
  let U := {x ∈ E n | (θ + x) ^ r = t}
  have hcard : #(U.image (fun x ↦ θ + x)) = #U :=
    Finset.card_image_of_injOn fun _ _ _ _ eq ↦ add_left_cancel eq
  change d * #U ≤ _
  rw [← hcard]
  refine hc a b ha hb A B D hA hB hD j hj t _ ?_
  intro z hz
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
  obtain ⟨hx, ht⟩ := Finset.mem_filter.mp hx
  have h0 : θ + x ≠ 0 := by
    intro he'
    apply h
    rw [eq_neg_of_add_eq_zero_left he']
    simpa using eSub hn (ezero hn) hx
  have h1 := (mem_E hn).mp hx
  have h2 := (mem_E (show 0 < 2 * n by omega)).mp (double hn hx)
  rw [Nat.mul_comm 2 n, pow_mul] at h2
  have hza : (θ + x) ^ q = θ + x + a := by
    change iterateFrobenius K 2 n (θ + x) = _
    rw [map_add, show iterateFrobenius K 2 n x = x from h1]
    unfold a
    change θ ^ q + x = _
    ring
  have hzb : (θ + x) ^ (q ^ 2) = θ + x + b := by
    have hh : (θ + x) ^ (q ^ 2) = θ ^ (q ^ 2) + x ^ (q ^ 2) := by
      unfold q
      rw [← pow_mul]
      exact map_add (iterateFrobenius K 2 (n * 2)) θ x
    rw [hh, h2]
    unfold b
    ring
  exact ⟨h0, hza ▸ pow_ne_zero _ h0, hzb ▸ pow_ne_zero _ h0, hza, by
    rw [← hza, ← hzb, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add, ← hr]
    exact ht⟩
end
end Flat

namespace Flat
noncomputable section
open scoped Classical

lemma uniform_bound {m : ℕ} (hm : 0 < m) {f : K → ℂ} (hf : Good m f) :
    ∃ C N : ℕ, ∀ n r : ℕ, 0 < n → N ≤ 2 ^ n →
    r * (2 ^ (3 * m) - 1) + 1 = 2 ^ (3 * n) →
    ∀ θ : K, θ ∈ E (3 * n) → θ ∉ E n → scaled n r θ f ≤ (C : ℝ) := by
  let d := 2 ^ (3 * m) - 1
  have hd : 0 < d := Nat.sub_pos_of_lt (one_lt_pow₀ (by decide) (by omega))
  obtain ⟨C, N, hc⟩ := step_bound d hd
  refine ⟨C, N, ?_⟩
  intro n r hn hN he θ hθ h
  let t := (E (3 * m)).erase 0
  have hm3 : 0 < 3 * m := by omega
  have ht : #t = d := by
    unfold t d
    rw [Finset.card_erase_of_mem (ezero hm3), card_E hm3]
  have hsum : ∑ y ∈ t, f y = 0 := by
    unfold t
    rw [Finset.sum_erase_eq_sub (ezero hm3), hf.zero, sub_zero, hf.sum hm]
  have hg : ∀ x ∈ E n, (θ + x) ^ r ∈ t := by
    intro x hx
    have hz : θ + x ≠ 0 := by
      intro he'
      apply h
      rw [eq_neg_of_add_eq_zero_left he']
      simpa using eSub hn (ezero hn) hx
    exact Finset.mem_erase.mpr ⟨pow_ne_zero _ hz,
      pushRoot hm hn he (eAdd (by omega) hθ (cube hn hx))⟩
  have hw := weighted_bound (E n) t (by rw [ht]; exact hd) _ f hg hsum
    (fun y hy ↦ hf.norm _ (Finset.mem_erase.mp hy).2 (Finset.mem_erase.mp hy).1)
    (C * Nat.sqrt (2 ^ n)) (by
      intro y _
      rw [ht, card_E hn]
      exact fiber_step hn hd he (hc n hn hN) hθ h y)
  unfold scaled
  rw [div_le_iff₀ (by positivity)]
  refine hw.trans ?_
  rw [Nat.cast_mul]
  gcongr
  apply Real.le_sqrt (by positivity) (by positivity) |>.mpr
  rw [pow_two]
  exact_mod_cast Nat.sqrt_le (2 ^ n)

end
end Flat

namespace Flat
noncomputable section
open scoped Classical

theorem katz {m : ℕ} (hm : 0 < m) {θ : K} (hθ : θ ∈ E (3 * m)) (h : θ ∉ E m)
    {f : K → ℂ} (hf : Good m f) :
    ‖∑ x ∈ E m, f (θ + x)‖ ≤ 2 * Real.sqrt (2 ^ m) := by
  have hpos : 0 < Real.sqrt ((2 : ℝ) ^ m) := by positivity
  by_contra! hbad
  let ε := scaled m 1 θ f - 2
  have hε : 0 < ε := by
    unfold ε scaled
    simp only [pow_one]
    exact sub_pos.mpr ((lt_div_iff₀ hpos).mpr hbad)
  have hgrow : ∀ k : ℕ, ∃ n r : ℕ, k < n ∧ 0 < r ∧
      r * (2 ^ (3 * m) - 1) + 1 = 2 ^ (3 * n) ∧
      θ ∈ E (3 * n) ∧ θ ∉ E n ∧ 2 + (k + 1 : ℝ) * ε ≤ scaled n r θ f := by
    intro k
    induction k with
    | zero =>
      refine ⟨m, 1, hm, by decide, ?_, hθ, h, ?_⟩
      · rw [one_mul, Nat.sub_add_cancel (Nat.one_le_pow _ _ (by decide))]
      · unfold ε
        push_cast
        linarith
    | succ k ih =>
      obtain ⟨n, r, hkn, hr, he, ht, ht', hlow⟩ := ih
      have hn : 0 < n := by omega
      refine ⟨2 * n, ((2 ^ n) ^ 3 + 1) * r, by omega, by positivity, nextPower he,
        ?_, notDouble hn ht ht', ?_⟩
      · rw [show 3 * (2 * n) = 2 * (3 * n) by ring]
        exact double (by omega) ht
      have hu := scaled_increase hm hn hr he hf ht ht'
      have hterm : 0 ≤ (k : ℝ) * ε := by positivity
      push_cast
      nlinarith [sq_nonneg (scaled n r θ f - 2)]
  obtain ⟨C, N, hbound⟩ := uniform_bound hm hf
  obtain ⟨j, hj⟩ := exists_nat_gt ((C : ℝ) / ε)
  have hj' := (div_lt_iff₀ hε).mp hj
  obtain ⟨n, r, hkn, hr, he, ht, ht', hlow⟩ := hgrow (j + N)
  have hn : 0 < n := by omega
  have hN : N ≤ 2 ^ n := le_trans (by omega : N ≤ n) (Nat.lt_two_pow_self).le
  have hu := hbound n r hn hN he θ ht ht'
  push_cast at hlow
  nlinarith [show 0 ≤ (N : ℝ) * ε by positivity]

end
end Flat

namespace Flat
noncomputable section
open scoped Classical

/-- We follow the degree-three finite-field construction of Katz, used in the earlier
Lean proof by @cybergenesis621 (open-math-agents #5158). The cyclic equivalence makes
the value at an additive frequency into a multiplicative character. -/
private lemma cyclic_labels {n q : ℕ} (hn : 0 < n) (hq : q + 1 = 2 ^ n) :
    ∃ L : K → ZMod q,
      (∀ x ∈ E n, x ≠ 0 → ∀ y ∈ E n, y ≠ 0 → L (x * y) = L x + L y) ∧
      (∀ x ∈ E n, x ≠ 0 → ∀ y ∈ E n, y ≠ 0 → L x = L y → x = y) ∧
      ∃ x ∈ E n, x ≠ 0 ∧ L x = 1 := by
  have hc : Nat.card (R n) = 2 ^ n := calc
    _ = Nat.card ↥(E n) := Nat.card_congr
      (Equiv.subtypeEquivRight fun _ ↦ (EofR hn).symm)
    _ = _ := by simp [card_E hn]
  let : Finite (R n) := Nat.finite_of_card_ne_zero (hc ▸ (by positivity : (2 : ℕ) ^ n ≠ 0))
  have hu : Nat.card (R n)ˣ = q := by rw [Nat.card_units, hc, ← hq]; omega
  let σ : (R n)ˣ ≃* Multiplicative (ZMod q) := by
    rw [← hu]
    exact (zmodCyclicMulEquiv (G := (R n)ˣ) inferInstance).symm
  let U (x : K) (hx : x ∈ E n ∧ x ≠ 0) : (R n)ˣ :=
    Units.mk0 (⟨x, (EofR hn).mp hx.1⟩ : R n) (fun eq ↦ hx.2 (congrArg Subtype.val eq))
  let L (x : K) := if hx : x ∈ E n ∧ x ≠ 0 then (σ (U x hx)).toAdd else (0 : ZMod q)
  refine ⟨L, ?_, ?_, ?_⟩
  · intro x hx h0 y hy h1
    have hm := And.intro (eMul hn hx hy) (mul_ne_zero h0 h1)
    have hmul : U (x * y) hm = U x ⟨hx, h0⟩ * U y ⟨hy, h1⟩ := by
      apply Units.ext
      exact Subtype.ext rfl
    unfold L
    rw [dif_pos hm, dif_pos ⟨hx, h0⟩, dif_pos ⟨hy, h1⟩, hmul, map_mul]
    rfl
  · intro x hx h0 y hy h1 he
    unfold L at he
    rw [dif_pos ⟨hx, h0⟩, dif_pos ⟨hy, h1⟩] at he
    exact congrArg (fun u : (R n)ˣ ↦ ((u : R n) : K))
      (σ.injective (Multiplicative.toAdd.injective he))
  · let u := σ.symm (Multiplicative.ofAdd (1 : ZMod q))
    let x : K := ((u : R n) : K)
    have hx : x ∈ E n := (EofR hn).mpr (u : R n).property
    have h0 : x ≠ 0 := fun he ↦ u.ne_zero (Subtype.ext he)
    refine ⟨x, hx, h0, ?_⟩
    have he : U x ⟨hx, h0⟩ = u := Units.ext (Subtype.ext rfl)
    unfold L
    rw [dif_pos ⟨hx, h0⟩, he]
    simp [u]

private lemma cyclic_value {q : ℕ} [NeZero q] (a : ZMod q) :
    e ((a.val : ℝ) / q) = ZMod.stdAddChar a := by
  have hc := ZMod.stdAddChar_coe (N := q) (a.val : ℤ)
  rw [Int.cast_natCast, ZMod.natCast_zmod_val] at hc
  rw [hc, additiveChar]
  push_cast
  congr 1
  ring

private lemma line_estimate {n q : ℕ} (hn : 0 < n) (hq : q + 1 = 2 ^ (3 * n))
    (hkatz : ∀ θ : K, θ ∈ E (3 * n) → θ ∉ E n →
      ∀ f : K → ℂ, f 0 = 0 →
      (∀ z ∈ E (3 * n), z ≠ 0 → ‖f z‖ = 1) →
      (∀ x ∈ E (3 * n), ∀ y ∈ E (3 * n), f (x * y) = f x * f y) →
      (∃ z ∈ E (3 * n), z ≠ 0 ∧ f z ≠ 1) →
      ‖∑ x ∈ E n, f (θ + x)‖ ≤ 2 * Real.sqrt (2 ^ n)) :
    ∃ A : Finset (ZMod q), #A = 2 ^ n ∧
      ∀ r : ZMod q, r ≠ 0 → ‖fourierMod A r‖ ≤ 2 * Real.sqrt (2 ^ n) := by
  have hn3 : 0 < 3 * n := by omega
  let : NeZero q := ⟨by
    have := one_lt_pow₀ (by decide : 1 < (2 : ℕ)) hn3.ne'
    omega⟩
  obtain ⟨L, hm, hi, w, hw, hw0, hw1⟩ := cyclic_labels hn3 hq
  have hlt : #(E n) < #(E (3 * n)) := by
    rw [card_E hn, card_E hn3]
    exact Nat.pow_lt_pow_right (by decide) (by omega)
  obtain ⟨θ, ht, he⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  have hsum (x) (hx : x ∈ E n) : θ + x ∈ E (3 * n) := eAdd hn3 ht (cube hn hx)
  have hnz (x) (hx : x ∈ E n) : θ + x ≠ 0 := by
    intro heq
    apply he
    have hh := eSub hn (ezero hn) hx
    rwa [← heq, add_sub_cancel_right] at hh
  have hinj : Set.InjOn (fun x ↦ L (θ + x)) ↑(E n) :=
    fun x hx y hy hxy ↦ add_left_cancel (hi _ (hsum x hx) (hnz x hx) _ (hsum y hy) (hnz y hy) hxy)
  refine ⟨(E n).image fun x ↦ L (θ + x), (Finset.card_image_of_injOn hinj).trans (card_E hn), ?_⟩
  intro r hr
  let f (z : K) := if z = 0 then (0 : ℂ) else ZMod.stdAddChar (L z * r)
  have hf0 : f 0 = 0 := if_pos rfl
  have hf (z : K) (hz : z ≠ 0) : f z = ZMod.stdAddChar (L z * r) := if_neg hz
  have hpre : fourierMod ((E n).image fun x ↦ L (θ + x)) r =
      ∑ x ∈ E n, f (θ + x) := by
    rw [fourierMod, Finset.sum_image hinj]
    exact Finset.sum_congr rfl (fun x hx ↦ (cyclic_value _).trans (hf _ (hnz x hx)).symm)
  rw [hpre]
  refine hkatz θ ht he f hf0 ?_ ?_ ⟨w, hw, hw0, ?_⟩
  · intro z _ hz0
    rw [hf _ hz0, ZMod.stdAddChar_apply, Circle.norm_coe]
  · intro x hx y hy
    by_cases hx0 : x = 0
    · simp [hx0, hf0]
    by_cases hy0 : y = 0
    · simp [hy0, hf0]
    rw [hf _ (mul_ne_zero hx0 hy0), hf _ hx0, hf _ hy0,
      hm _ hx hx0 _ hy hy0, add_mul, AddChar.map_add_eq_mul]
  · rw [hf _ hw0, hw1, one_mul]
    exact fun h ↦ hr (ZMod.injective_stdAddChar (h.trans ((ZMod.stdAddChar (N := q)).map_zero_eq_one).symm))

theorem from_katz (hkatz : ∀ n : ℕ, 0 < n →
    ∀ θ : K, θ ∈ E (3 * n) → θ ∉ E n →
    ∀ f : K → ℂ, f 0 = 0 →
    (∀ z ∈ E (3 * n), z ≠ 0 → ‖f z‖ = 1) →
    (∀ x ∈ E (3 * n), ∀ y ∈ E (3 * n), f (x * y) = f x * f y) →
    (∃ z ∈ E (3 * n), z ≠ 0 ∧ f z ≠ 1) →
    ‖∑ x ∈ E n, f (θ + x)‖ ≤ 2 * Real.sqrt (2 ^ n)) :
    ∃ Q : Set ℕ, Q.Infinite ∧ ∃ C : ℝ, ∃ A : (q : ℕ) → Finset (ZMod q),
      Tendsto (fun q ↦ (#(A q) : ℝ) / (q : ℝ) ^ ((1 : ℝ) / 3))
        (atTop ⊓ Filter.principal Q) (𝓝 1) ∧
      ∀ q ∈ Q, ∀ r : ZMod q, r ≠ 0 → ‖fourierMod (A q) r‖ ≤ C * (q : ℝ) ^ ((1 : ℝ) / 6) := by
  let Q : Set ℕ := { q | ∃ n : ℕ, 0 < n ∧ q + 1 = 2 ^ (3 * n) }
  have hQ : Q.Infinite := by
    intro hfin
    obtain ⟨b, hb⟩ := hfin.bddAbove
    have hh := Nat.lt_two_pow_self (n := (3 * (b + 1)))
    have hh' : 2 ^ (3 * (b + 1)) - 1 ∈ Q := ⟨b + 1, Nat.succ_pos _, by omega⟩
    have hle := hb hh'
    omega
  let C : ℝ := 2 * 2 ^ ((1 : ℝ) / 6)
  have hall (q : ℕ) (hq : q ∈ Q) : ∃ A : Finset (ZMod q),
      (#A : ℝ) = ((q : ℝ) + 1) ^ ((1 : ℝ) / 3) ∧
      ∀ r : ZMod q, r ≠ 0 → ‖fourierMod A r‖ ≤ C * (q : ℝ) ^ ((1 : ℝ) / 6) := by
    obtain ⟨n, hn, hqn⟩ := hq
    have hq1 : 1 ≤ (q : ℝ) := by
      have hh := Nat.lt_two_pow_self (n := (3 * n))
      exact_mod_cast (show 1 ≤ q by omega)
    obtain ⟨A, hcard, hbound⟩ := line_estimate hn hqn (hkatz n hn)
    have hp : (q : ℝ) + 1 = ((2 : ℝ) ^ n) ^ 3 := by
      rw [← pow_mul, Nat.mul_comm n 3]
      exact_mod_cast hqn
    refine ⟨A, ?_, fun r hr ↦ ?_⟩
    · rw [hcard, hp, ← Real.rpow_natCast_mul (by positivity)]
      norm_num
    · have hroot : Real.sqrt (2 ^ n) = ((q : ℝ) + 1) ^ ((1 : ℝ) / 6) := by
        rw [hp, ← Real.rpow_natCast_mul (by positivity), Real.sqrt_eq_rpow]
        norm_num
      apply (hbound r hr).trans
      unfold C
      rw [hroot, mul_assoc,
        ← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (Nat.cast_nonneg q)]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) (by linarith)
        (by norm_num)) (by norm_num)
  choose! A hA using hall
  refine ⟨Q, hQ, C, A, ?_, fun q hq ↦ (hA q hq).2⟩
  have hlim : Tendsto (fun q : ℕ ↦ (1 + (q : ℝ)⁻¹) ^ ((1 : ℝ) / 3)) atTop (𝓝 1) := by
    have hi : Tendsto (fun q : ℕ ↦ (q : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    simpa using (hi.const_add 1).rpow_const (p := (1 : ℝ) / 3) (Or.inr (by norm_num))
  apply (hlim.mono_left inf_le_left).congr'
  apply mem_inf_principal.mpr
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with q hq hmem
  rw [(hA q hmem).1, ← Real.div_rpow (by positivity) (by positivity), add_div,
    div_self (by positivity : (q : ℝ) ≠ 0), one_div (q : ℝ)]
end
end Flat

theorem solution : ∃ Q : Set ℕ, Q.Infinite ∧ ∃ C : ℝ, ∃ A : (q : ℕ) → Finset (ZMod q),
      Tendsto (fun q ↦ (#(A q) : ℝ) / (q : ℝ) ^ ((1 : ℝ) / 3))
        (atTop ⊓ Filter.principal Q) (𝓝 1) ∧
      ∀ q ∈ Q, ∀ r : ZMod q, r ≠ 0 → ‖fourierMod (A q) r‖ ≤ C * (q : ℝ) ^ ((1 : ℝ) / 6) := by
  apply Flat.from_katz
  intro n hn θ hθ h f hzero hnorm hmul hnontriv
  exact Flat.katz hn hθ h ⟨hzero, hnorm, hmul, hnontriv⟩

end OpenProblemsAttempt
