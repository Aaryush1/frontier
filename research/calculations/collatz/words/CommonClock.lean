import GroupPower
import PowerBridge
import ModeratePower

/-!
# A common monomial denominator for separated Collatz states

Pad terms at time t by 2^(M−t). Include clocks 2^(M−t)3^k and the
reference 2^M in the same finite list of powers. A single change of
basis turns all the padded terms into polynomial representatives over
a common monomial denominator.
-/

noncomputable section
namespace Vocabulary.SequenceLattice
open Filter MvPolynomial

variable {ι κ σ : Type}

lemma clock_equal (φ : Poly σ →ₐ[ℚ] BoundaryField) (e E d : Expn σ)
    (M t k : ℕ → ℕ) (ht : ∀ n, t n ≤ M n) (r u : ℚ) (hu : u ≠ 0)
    (hE : mv φ e * movingPower M (fun _ => 0) = algebraMap ℚ BoundaryField r * mv φ E)
    (hd : mv φ e * movingPower (fun n => M n - t n) k =
      algebraMap ℚ BoundaryField u * mv φ d) :
    mv φ d * integral (fun n => (2:ℤ)^(t n)) =
      algebraMap ℚ BoundaryField (r/u) * mv φ E * integral (fun n => (3:ℤ)^(k n)) := by
  have he : movingPower (fun n => M n - t n) k * integral (fun n => (2:ℤ)^(t n)) =
      movingPower M (fun _ => 0) * integral (fun n => (3:ℤ)^(k n)) := by
    rw [movingPower,integral,movingPower,integral,← Germ.coe_mul,← Germ.coe_mul]
    apply Germ.coe_eq.mpr
    filter_upwards with n
    simp only [Pi.mul_apply,Int.cast_pow,Int.cast_ofNat,pow_zero,mul_one]
    rw [mul_right_comm,← pow_add,Nat.sub_add_cancel (ht n)]
  have hu' : algebraMap ℚ BoundaryField u ≠ 0 := by
    simpa using (algebraMap ℚ BoundaryField).injective.ne hu
  apply mul_left_cancel₀ hu'
  rw [← mul_assoc,← hd,mul_assoc,he,← mul_assoc,hE,map_div₀]
  field_simp

theorem common_clock [Fintype ι] [Fintype κ]
    (N : ℕ → ℕ) {R : ℕ} (hN : ∀ n, 1 ≤ N n) (g : Scale BoundaryField)
    (hmem : ∀ y, Moderate N y → y ∈ g.ring)
    (t k : ι → ℕ → ℕ) (ht : ∀ i n, t i n ≤ R*N n) (hk : ∀ i n, k i n ≤ t i n)
    (a b : ι → κ → ℕ → ℕ) (hab : ∀ i j n, a i j n + b i j n ≤ t i n) :
    ∃ (s : ℕ) (φ : Poly (Fin s) →ₐ[ℚ] BoundaryField) (w : Place → Weight (Fin s))
      (E : Expn (Fin s)) (d : ι → Expn (Fin s)) (c : ι → ℚ)
      (e : Expn (Fin s)) (P : ι → κ → Poly (Fin s)),
      UnitMap g φ w ∧ (∀ i, c i ≠ 0) ∧
      (∀ i, mv φ (d i) * integral (fun n => (2:ℤ)^(t i n)) =
        algebraMap ℚ BoundaryField (c i) * mv φ E * integral (fun n => (3:ℤ)^(k i n))) ∧
      ∀ i j, mv φ e * movingPower (fun n => R*N n - t i n + a i j n) (b i j) =
        φ (P i j) := by
  let A : Option (ι × Option κ) → ℕ → ℕ
    | none => fun n => R*N n
    | some (i,none) => fun n => R*N n - t i n
    | some (i,some j) => fun n => R*N n - t i n + a i j n
  let B : Option (ι × Option κ) → ℕ → ℕ
    | none => fun _ => 0
    | some (i,none) => k i
    | some (i,some j) => b i j
  have hAB (p : Option (ι × Option κ)) (n : ℕ) : A p n + B p n ≤ R*N n := by
    rcases p with _|⟨i,_|j⟩
    · exact le_rfl
    · simp only [A,B]
      have := ht i n
      have := hk i n
      omega
    simp only [A,B]
    have := ht i n
    have := hab i j n
    omega
  obtain ⟨s,φ,w,e,v,r,U,hr,he⟩ := power_unit_map A B N hN hAB g
    (fun x y D hd => hmem _ (moderate_power N x y D hd))
  refine ⟨s,φ,w,v none,(fun i => v (some (i,none))),
    (fun i => r none / r (some (i,none))),e,
    (fun i j => monomial (v (some (i,some j))) (r (some (i,some j)))),U,
    fun i => div_ne_zero (hr _) (hr _),?_,?_⟩
  · intro i
    exact clock_equal φ e _ _ (fun n => R*N n) (t i) (k i) (ht i) _ _
      (hr _) (he none) (he (some (i,none)))
  intro i j
  rw [mon_eval,Algebra.smul_def]
  exact he (some (i,some j))

end Vocabulary.SequenceLattice
