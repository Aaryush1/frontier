import FormalConjectures.ErdosProblems.«1101»

/-!
# Good prime sequences under arbitrary superpolynomial ceilings

This formalization strengthens the growth conclusion of the pinned second
part. For any T eventually above every fixed power, a sequence of primes u
can be chosen to satisfy the required gap estimate, grow faster than every
fixed power and obey u n ≤ T n eventually.

The earlier result is recorded in PALOMAR-2026-12-05-000020. Our approach
uses the random ordered pools method from the Erdős 1101 forum. The public
description of lefttosolve2/open-math-agents PR 13437 (Codex, gpt-6.2-sol)
confirmed the earlier argument. We wrote the Lean proof afresh, allowing
the pool growth to be controlled by a variable unbounded exponent.
-/

open Erdos1101 Filter Finset
open scoped BigOperators Topology Asymptotics
namespace OpenProblemsAttempt
noncomputable section

structure Rate where
  f : ℕ → ℕ
  mono : Monotone f
  upper : ∀ n, f n ≤ Nat.sqrt n
  diverges : Tendsto f atTop atTop

def poolSize (r : Rate) (n : ℕ) := (n+2)^(r.f n + 2)
def poolUpper (r : Rate) (C n : ℕ) := poolSize r n * (n+2)^C
def scale (r : Rate) (C n : ℕ) := ∏ i ∈ range (n+1), poolUpper r C i
def slack (r : Rate) (n : ℕ) := n / Nat.sqrt (r.f n) + 1
def density (u : ℕ → ℕ) : ℝ := ∏' i : ℕ, (1 - 1 / (u i : ℝ))
def Hits (u : ℕ → ℕ) (y m : ℕ) (i : ℕ) : Prop := ∃ j ∈ Ioc y (y+m), u i ∣ j

/-- A convenient explicit consequence of the elementary Chebyshev bounds. -/
private lemma primePoolCountAux1101 (U : ℕ) (x s : ℝ)
    (hx : 2 ≤ x) (hs : 1 ≤ s) (hU : (U : ℝ) = s*x^10)
    (hlog : Real.log U ≤ 6*x^2) : x*s ≤ (Nat.primeCounting U : ℝ) := by
  have hx' : 0 < x := by linarith
  have hs' : 0 < s := by linarith
  have hbig : 128*s*x^3 ≤ (U : ℝ) :=
    calc
      128*s*x^3 = s*x^3*2^7 := by ring
      _ ≤ s*x^3*x^7 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hx _) (by positivity)
      _ = (U : ℝ) := by rw [hU]; ring
  have hx3 : 8 ≤ x^3 := by
    linarith only [pow_le_pow_left₀ (show (0:ℝ) ≤ 2 by norm_num) hx 3]
  have hmin : 2 ≤ (U : ℝ) := by nlinarith only [hbig, mul_le_mul hs hx3 (by norm_num) hs'.le]
  have hlog2 : (U : ℝ)/2 ≤ U*Real.log 2 := by
    have h : (1:ℝ)/2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    linarith only [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg U : (0:ℝ) ≤ U)]
  have hd : Real.log (U + (1:ℝ)) ≤ 2*Real.log U := by
    have h := Real.log_le_log (by positivity : 0 < (U : ℝ)+1)
      (show (U:ℝ)+1 ≤ (U:ℝ)^2 by nlinarith)
    simpa only [Real.log_pow, Nat.cast_ofNat] using h
  have hπ := (Chebyshev.psi_ge U).trans (Chebyshev.psi_le_primeCounting_mul_log U)
  by_contra! h
  have hstep : (Nat.primeCounting U : ℝ)+2 ≤ 2*x*s := by nlinarith only [h, mul_le_mul hx hs (by norm_num) hx'.le]
  have hfinal := mul_le_mul hstep hlog (Real.log_nonneg (show (1:ℝ) ≤ U by linarith))
    (by positivity)
  linarith only [hπ, hd, hlog2, hfinal, hbig, show 0 < s*x^3 by positivity]

private lemma primePoolCount1101 (r : Rate) (i : ℕ) :
    (i+2)*poolSize r i ≤ Nat.primeCounting (poolUpper r 10 i) := by
  have hsize : 1 ≤ (poolSize r i : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (show poolSize r i ≠ 0 by unfold poolSize; positivity)
  have hx : (2:ℝ) ≤ i+2 := by simp
  have hU : (poolUpper r 10 i : ℝ) = (poolSize r i : ℝ)*(i+2)^10 := by
    simp only [poolUpper, Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_ofNat]
  have hlog : Real.log (poolUpper r 10 i) ≤ 6*(i+(2:ℝ))^2 := by
    rw [hU, poolSize, Nat.cast_pow, Nat.cast_add, Nat.cast_ofNat, ← pow_add, Real.log_pow]
    have hb : ((r.f i + 2 + 10 : ℕ) : ℝ) ≤ 6*(i+2) := by
      exact_mod_cast (show r.f i + 2 + 10 ≤ 6*(i+2) by have := (r.upper i).trans (Nat.sqrt_le_self i); omega)
    have hl : Real.log (i+(2:ℝ)) ≤ i+2 := by
      linarith [Real.log_le_sub_one_of_pos (by positivity : (0:ℝ) < i+2)]
    rw [pow_two, ← mul_assoc]
    exact mul_le_mul hb hl (Real.log_nonneg (by linarith)) (by positivity)
  exact_mod_cast primePoolCountAux1101 _ _ _ hx hsize hU hlog

/-- Taking consecutive disjoint blocks of prime ranks gives ordered pools.
The ratio of the largest possible value to the pool size is polynomial. -/
theorem pools1101 (r : Rate) : ∃ (C : ℕ) (P : ℕ → Finset ℕ),
    (∀ i, (P i).card = poolSize r i) ∧
    (∀ i p, p ∈ P i → p.Prime ∧ poolSize r i ≤ p ∧ p ≤ poolUpper r C i) ∧
    ∀ i j, i < j → ∀ p ∈ P i, ∀ q ∈ P j, p < q := by
  let f := Nat.nth Nat.Prime
  have hm : StrictMono f := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  let P (i : ℕ) := (Ico ((i+1)*poolSize r i) ((i+2)*poolSize r i)).image f
  refine ⟨10, P, ?_, ?_, ?_⟩
  · intro i
    simp only [P, card_image_of_injective _ hm.injective, Nat.card_Ico]
    rw [show i+2 = i+1+1 by rfl, Nat.succ_mul, Nat.add_sub_cancel_left]
  · intro i p hp
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hp
    obtain ⟨hlo,hhi⟩ := mem_Ico.mp hk
    refine ⟨Nat.prime_nth_prime k, ?_, ?_⟩
    · exact (Nat.le_mul_of_pos_left _ (by omega : 0 < i+1)).trans (hlo.trans (hm.id_le k))
    · by_contra! h
      have hle := Nat.monotone_primeCounting' (show poolUpper r 10 i + 1 ≤ Nat.nth Nat.Prime k from h)
      rw [Nat.primeCounting'_nth_eq, ← Nat.primeCounting_eq_primeCounting'_succ] at hle
      exact (hhi.trans_le (primePoolCount1101 r i)).not_ge hle
  · intro i j hij p hp q hq
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hp
    obtain ⟨l,hl,rfl⟩ := mem_image.mp hq
    have hs : poolSize r i ≤ poolSize r j := by
      unfold poolSize
      exact (Nat.pow_le_pow_left (by omega : i+2 ≤ j+2) _).trans
        (Nat.pow_le_pow_right (by omega) (Nat.add_le_add_right (r.mono hij.le) 2))
    exact hm (((mem_Ico.mp hk).2.trans_le
      (Nat.mul_le_mul (show i+2 ≤ j+1 by omega) hs)).trans_le (mem_Ico.mp hl).1)

/-- The logarithm of any choice from the pools is bounded by a constant
times √(n+2) log(n+2), hence is sublinear. -/
lemma growth1101 (r : Rate) (C : ℕ) (u : ℕ → ℕ) (hu : ∀ i, 2 ≤ u i ∧ u i ≤ poolUpper r C i) :
    (fun n => Real.log (u n : ℝ)) =o[atTop] (fun n => (n : ℝ)) := by
  apply Asymptotics.IsLittleO.of_bound
  intro ε hε
  have hh : Tendsto (fun n : ℕ => (n : ℝ)+2) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hb := ((isLittleO_log_rpow_atTop (show (0:ℝ) < 1/2 by norm_num)).comp_tendsto hh).bound
    (show 0 < ε/4 by positivity)
  filter_upwards [hb, eventually_ge_atTop ((C+2)^2), eventually_ge_atTop 2] with n hn hC hn2
  have h2 : (2 : ℝ) ≤ n := by exact_mod_cast hn2
  have hu1 : (1:ℝ) ≤ u n := by exact_mod_cast (show 1 ≤ u n by have := (hu n).1; omega)
  have hlog : 0 ≤ Real.log (n+(2:ℝ)) := Real.log_nonneg (by linarith)
  simp only [Function.comp_apply, Real.norm_eq_abs, ← Real.sqrt_eq_rpow, abs_of_nonneg hlog,
    abs_of_nonneg (Real.sqrt_nonneg _)] at hn
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hu1),
    abs_of_nonneg (Nat.cast_nonneg n)]
  have hExp : ((r.f n + 2 + C : ℕ) : ℝ) ≤ 2*√(n+(2:ℝ)) := by
    have hl : (r.f n : ℝ) ≤ √(n:ℝ) :=
      (Nat.cast_le.mpr (r.upper n)).trans Real.nat_sqrt_le_real_sqrt
    have hs : (C:ℝ)+2 ≤ √(n:ℝ) := by
      rw [Real.le_sqrt (by positivity) (by positivity)]
      exact_mod_cast hC
    push_cast
    linarith [Real.sqrt_le_sqrt (by linarith : (n:ℝ) ≤ n+2)]
  calc
    Real.log (u n : ℝ) ≤ Real.log (poolUpper r C n : ℝ) :=
      Real.log_le_log (by linarith) (by exact_mod_cast (hu n).2)
    _ = ((r.f n + 2 + C : ℕ) : ℝ) * Real.log (n+(2:ℝ)) := by
      rw [poolUpper, poolSize, ← pow_add, Nat.cast_pow, Nat.cast_add, Nat.cast_ofNat, Real.log_pow]
    _ ≤ (2*√(n+(2:ℝ))) * (ε/4*√(n+(2:ℝ))) := mul_le_mul hExp hn hlog (by positivity)
    _ = ε/2 * (n+2) := by
      linarith only [congrArg (fun t => ε * t) (Real.sq_sqrt (by positivity : (0:ℝ) ≤ n+2))]
    _ ≤ ε*n := by nlinarith

/-- A superpolynomial ceiling need not itself be monotone. Use the least
exponent which exceeds the ceiling somewhere on the remaining tail. -/
theorem ceiling1101 (T : ℕ → ℕ) (hT : ∀ d : ℕ, ∀ᶠ n in atTop, (n+2)^d ≤ T n) :
    ∃ r : Rate, ∀ C : ℕ, ∀ᶠ n in atTop, poolUpper r C n ≤ T n := by
  let S (n : ℕ) : Set ℕ := {k | ∃ m ≥ n, T m < (m+2)^k}
  have hs (n : ℕ) : (S n).Nonempty := by
    obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (T n) (show 1 < n+2 by omega)
    exact ⟨k, n, le_rfl, hk⟩
  let g (n : ℕ) := sInf (S n)
  have hg (n : ℕ) : ∃ m ≥ n, T m < (m+2)^(g n) := Nat.sInf_mem (hs n)
  have hm : Monotone g := by
    intro i j hij
    obtain ⟨m,hm,hlt⟩ := hg j
    exact Nat.sInf_le (s := S i) ⟨m,hij.trans hm,hlt⟩
  have ht : Tendsto g atTop atTop := by
    refine tendsto_atTop.2 fun d => ?_
    obtain ⟨N,hN⟩ := eventually_atTop.1 (hT d)
    filter_upwards [eventually_ge_atTop N] with n hn
    obtain ⟨m,hm,hlt⟩ := hg n
    by_contra! h
    exact hlt.not_ge ((Nat.pow_le_pow_right (by omega : 0 < m+2) h.le).trans (hN m (hn.trans hm)))
  let f (n : ℕ) := min (Nat.sqrt n) (g n / 2)
  have hfm : Monotone f := fun _ _ h =>
    min_le_min (Nat.sqrt_le_sqrt h) (Nat.div_le_div_right (hm h))
  have hft : Tendsto f atTop atTop := by
    refine tendsto_atTop.2 fun d => ?_
    filter_upwards [eventually_ge_atTop (d*d), ht.eventually (eventually_ge_atTop (2*d))] with n hn hg
    exact le_min (Nat.le_sqrt.mpr hn) (by omega)
  refine ⟨⟨f, hfm, fun _ => min_le_left _ _, hft⟩, fun C => ?_⟩
  filter_upwards [ht.eventually (eventually_ge_atTop (2*C+6))] with n hn
  rw [poolUpper, poolSize, ← pow_add]
  change (n+2)^(f n+2+C) ≤ T n
  by_contra! h
  have hle : g n ≤ f n+2+C := Nat.sInf_le (s := S n) ⟨n,le_rfl,h⟩
  have hf : f n ≤ g n / 2 := min_le_right _ _
  omega

/-- All primes that can hit one of the next n² positive integers. -/
def possible (n y : ℕ) := (Ioc y (y+n^2)).biUnion Nat.primeFactors

lemma sizeMonotone (r : Rate) : Monotone (poolSize r) := by
  intro a b h
  exact (Nat.pow_le_pow_left (Nat.add_le_add_right h 2) _).trans
    (Nat.pow_le_pow_right (by omega) (Nat.add_le_add_right (r.mono h) 2))

lemma sizeLower (r : Rate) (n : ℕ) : (n+2)^2 ≤ poolSize r n :=
  Nat.pow_le_pow_right (by omega) (by omega)

lemma sizePositive (r : Rate) (n : ℕ) : 0 < poolSize r n := by
  unfold poolSize
  positivity

lemma tendingSqrt : Tendsto Nat.sqrt atTop atTop := by
  refine tendsto_atTop.2 fun b => ?_
  filter_upwards [eventually_ge_atTop (b*b)] with n hn
  exact Nat.le_sqrt.mpr hn

lemma count_primes_le (k j : ℕ) (hj : 0 < j) (hj' : j ≤ 2^k) : j.primeFactors.card ≤ k := by
  apply (Nat.pow_le_pow_iff_right (show 1 < 2 by decide)).mp
  calc
    2^j.primeFactors.card = ∏ _p ∈ j.primeFactors, 2 := (prod_const _).symm
    _ ≤ ∏ p ∈ j.primeFactors, p := prod_le_prod (fun _ _ => Nat.zero_le _) fun _ hp =>
      (Nat.mem_primeFactors.mp hp).1.two_le
    _ ≤ j := Nat.le_of_dvd hj (Nat.prod_primeFactors_dvd j)
    _ ≤ _ := hj'

lemma scaleSize (r : Rate) (C n : ℕ) (hn : C ≤ n) : scale r C n + n^2 ≤ 2^((n+2)^4) := by
  let m := n+2
  have hm : 2 ≤ m := by omega
  have hscale : scale r C n ≤ (m ^ (2*m))^(n+1) := by
    calc
      _ ≤ ∏ _i ∈ range (n+1), m^(2*m) := by
        apply prod_le_prod (fun _ _ => Nat.zero_le _)
        intro i hi
        have hi' := mem_range.mp hi
        unfold poolUpper poolSize
        rw [← pow_add]
        apply (Nat.pow_le_pow_left (show i+2 ≤ m by omega) _).trans
        apply Nat.pow_le_pow_right (by omega)
        have := (r.upper i).trans (Nat.sqrt_le_self _)
        omega
      _ = _ := by rw [prod_const, card_range]
  have hn2 : n^2 ≤ m ^ (2*m*(n+1)) := by
    apply (Nat.pow_le_pow_left (show n ≤ m by omega) _).trans
    exact Nat.pow_le_pow_right (by omega) (by nlinarith)
  rw [← pow_mul] at hscale
  calc
    _ ≤ m^(2*m*(n+1)) + m^(2*m*(n+1)) := Nat.add_le_add hscale hn2
    _ = 2 * m^(2*m*(n+1)) := (two_mul _).symm
    _ ≤ 2 * (2^m)^(2*m*(n+1)) :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _)
    _ = 2^(m*(2*m*(n+1))+1) := by rw [← pow_mul, pow_succ, mul_comm]
    _ ≤ 2^((n+2)^4) := by
      apply Nat.pow_le_pow_right (by decide)
      dsimp [m]
      nlinarith [Nat.zero_le (n^3), Nat.zero_le (n^4)]

lemma possibleSize (r : Rate) (C : ℕ) :
    ∀ᶠ n in atTop, ∀ y < scale r C n, (possible n y).card ≤ (n+2)^6 := by
  filter_upwards [eventually_ge_atTop C] with n hn
  intro y hy
  calc
    _ ≤ ∑ j ∈ Ioc y (y+n^2), j.primeFactors.card := card_biUnion_le
    _ ≤ ∑ _j ∈ Ioc y (y+n^2), (n+2)^4 := by
      apply sum_le_sum
      intro j hj
      obtain ⟨hle, hge⟩ := mem_Ioc.mp hj
      exact count_primes_le _ j (by omega) (le_trans (by omega) (scaleSize r C n hn))
    _ = n^2 * (n+2)^4 := by simp
    _ ≤ (n+2)^2 * (n+2)^4 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _)
    _ = _ := by ring

/-- The excess number of hits buys far more choices than the polynomial
losses in the union bound. -/
lemma scaleExponents (r : Rate) (C : ℕ) :
    ∀ᶠ n in atTop, C*(n+1) + 6*(n+slack r n) + n ≤ r.f n * (n/Nat.sqrt (r.f n)) := by
  filter_upwards [(tendingSqrt.comp r.diverges).eventually
    (eventually_ge_atTop (4*C+40)), eventually_ge_atTop 1] with n hq hn
  let q := Nat.sqrt (r.f n)
  let j := n/q
  change 4*C+40 ≤ q at hq
  have hqn : q ≤ n := le_trans (Nat.sqrt_le_self _) ((r.upper n).trans (Nat.sqrt_le_self _))
  have hj : 1 ≤ j := Nat.div_pos hqn (by omega)
  have hjq : n ≤ 2*q*j := by
    have h := Nat.div_add_mod n q
    have h' := Nat.mod_lt n (show 0 < q by omega)
    change q*j + n%q = n at h
    nlinarith [Nat.mul_le_mul_left q hj]
  change C*(n+1) + 6*(n+(j+1)) + n ≤ r.f n * j
  calc
    _ ≤ (2*C+20)*n := by
      have hj' : j ≤ n := Nat.div_le_self _ _
      nlinarith
    _ ≤ (2*C+20)*(2*q*j) := Nat.mul_le_mul_left _ hjq
    _ = (4*C+40)*(q*j) := by ring
    _ ≤ q*(q*j) := Nat.mul_le_mul_right _ hq
    _ = q*q*j := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.sqrt_le _)

lemma budget1101 (r : Rate) (C : ℕ) :
    ∀ᶠ n in atTop, scale r C n * ((n+2)^6)^(n+slack r n) * 2^n ≤
      ∏ i ∈ range (n + slack r n), poolSize r i := by
  filter_upwards [scaleExponents r C] with n hE
  let j := n/Nat.sqrt (r.f n)
  let m := n+2
  let pre := ∏ i ∈ range (n+1), poolSize r i
  have hX : scale r C n ≤ pre * m^(C*(n+1)) := by
    unfold scale poolUpper
    rw [prod_mul_distrib, pow_mul]
    refine Nat.mul_le_mul_left pre ?_
    calc
      _ ≤ ∏ _i ∈ range (n+1), m^C :=
        prod_le_prod (fun _ _ => Nat.zero_le _) fun i hi =>
          Nat.pow_le_pow_left (by have := mem_range.mp hi; omega) C
      _ = _ := by rw [prod_const, card_range]
  calc
    _ ≤ pre * m^(C*(n+1)) * (m^6)^(n+slack r n) * m^n :=
      Nat.mul_le_mul (Nat.mul_le_mul_right _ hX) (Nat.pow_le_pow_left (by omega) _)
    _ = pre * m^(C*(n+1) + 6*(n+slack r n) + n) := by
      rw [← pow_mul, mul_assoc pre, ← pow_add, mul_assoc pre, ← pow_add]
    _ ≤ pre * m^(r.f n * j) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hE)
    _ = pre * ∏ _i ∈ range j, m^(r.f n) := by rw [prod_const, card_range, pow_mul]
    _ ≤ pre * ∏ i ∈ range j, poolSize r (n+1+i) := by
      refine Nat.mul_le_mul_left _ (prod_le_prod (fun _ _ => Nat.zero_le _) fun i _ => ?_)
      exact (Nat.pow_le_pow_left (show m ≤ n+1+i+2 by omega) _).trans
        (Nat.pow_le_pow_right (by omega) ((r.mono (show n ≤ n+1+i by omega)).trans (by omega)))
    _ = _ := by
      rw [show n+slack r n = n+1+j by unfold slack; omega, prod_range_add]

section RandomChoices
open MeasureTheory
open scoped ENNReal

/-- A prescribed ordered list occurs at some increasing tuple of indices. -/
private def choiceEvent1101 (P : ℕ → Finset ℕ) {k : ℕ} (f : Fin k → ℕ) :
    Set (∀ i, ↥(P i)) :=
  {ω | ∃ j : Fin k → ℕ, StrictMono j ∧ ∀ t, (ω (j t) : ℕ) = f t}

private lemma position1101 {k : ℕ} (j : Fin k → ℕ) (hj : StrictMono j)
    (t : Fin k) : t.val ≤ j t := by
  cases k with
  | zero => exact Fin.elim0 t
  | succ k =>
    induction t using Fin.induction with
    | zero => exact Nat.zero_le _
    | succ t ih =>
      exact Nat.succ_le_of_lt (lt_of_le_of_lt ih (hj t.castSucc_lt_succ))

/-- Disjoint ordered pools force the positions of a list. Thus each
nonempty list event is contained in one finite cylinder. -/
private lemma choiceEventBound1101 (M : ℕ → ℕ) (P : ℕ → Finset ℕ)
    (hord : ∀ i j, i < j → ∀ p ∈ P i, ∀ q ∈ P j, p < q)
    (hm : Monotone M)
    (ν : ∀ i, Measure ↥(P i)) [∀ i, IsProbabilityMeasure (ν i)]
    (hν : ∀ i a, ν i {a} = (M i : ℝ≥0∞)⁻¹)
    {k : ℕ} (f : Fin k → ℕ) :
    Measure.infinitePi ν (choiceEvent1101 P f) ≤
      ((∏ i ∈ range k, M i : ℕ) : ℝ≥0∞)⁻¹ := by
  classical
  by_cases he : (choiceEvent1101 P f).Nonempty
  · obtain ⟨ω, j, hj, hω⟩ := he
    have inc : choiceEvent1101 P f ⊆
        Set.pi (↑(univ.image j) : Set ℕ) (fun i => {ω i}) := by
      rintro σ ⟨l, _, hσ⟩
      apply Set.mem_pi.mpr
      intro i hi
      obtain ⟨t, _, rfl⟩ := mem_image.mp hi
      have heq := (hσ t).trans (hω t).symm
      have hpos : l t = j t := by
        rcases lt_trichotomy (l t) (j t) with h|h|h
        · exact (heq.not_lt (hord _ _ h _ (σ _).property _ (ω _).property)).elim
        · exact h
        · exact (heq.symm.not_lt (hord _ _ h _ (ω _).property _ (σ _).property)).elim
      rw [hpos] at heq
      exact Subtype.ext heq
    have hsize : (∏ i ∈ range k, M i) ≤ ∏ i ∈ univ.image j, M i := by
      rw [prod_image hj.injective.injOn, ← Fin.prod_univ_eq_prod_range]
      exact prod_le_prod' (fun t _ => hm (position1101 j hj t))
    refine (measure_mono inc).trans ?_
    rw [Measure.infinitePi_pi ν (fun i _ => measurableSet_singleton (ω i))]
    simp_rw [hν]
    rw [← ENNReal.prod_inv_distrib (by
      intro i _ l _ _
      exact Or.inr (ENNReal.natCast_ne_top _)), ENNReal.inv_le_inv]
    exact_mod_cast hsize
  · rw [Set.not_nonempty_iff_eq_empty.mp he, measure_empty]
    exact zero_le

private def badChoices1101 (P : ℕ → Finset ℕ) (X k : ℕ) (H : ℕ → Finset ℕ) :
    Set (∀ i, ↥(P i)) :=
  ⋃ y : Fin X, ⋃ f : Fin k → ↥(H y), choiceEvent1101 P (fun t => (f t : ℕ))

/-- A union over the starting point and ordered lists of possible hits. -/
private lemma badChoicesBound1101 (M : ℕ → ℕ) (P : ℕ → Finset ℕ)
    (hord : ∀ i j, i < j → ∀ p ∈ P i, ∀ q ∈ P j, p < q)
    (hm : Monotone M)
    (ν : ∀ i, Measure ↥(P i)) [∀ i, IsProbabilityMeasure (ν i)]
    (hν : ∀ i a, ν i {a} = (M i : ℝ≥0∞)⁻¹)
    (X k B n : ℕ) (H : ℕ → Finset ℕ)
    (hH : ∀ y < X, (H y).card ≤ B)
    (hb : X * B^k * 2^n ≤ ∏ i ∈ range k, M i) :
    Measure.infinitePi ν (badChoices1101 P X k H) ≤ (2⁻¹ : ℝ≥0∞)^n := by
  classical
  let D := ∏ i ∈ range k, M i
  have hy (y : Fin X) : Measure.infinitePi ν
      (⋃ f : Fin k → ↥(H y), choiceEvent1101 P (fun t => (f t : ℕ))) ≤
      (B : ℝ≥0∞)^k * (D : ℝ≥0∞)⁻¹ := by
    refine (measure_iUnion_fintype_le _ _).trans ?_
    calc
      _ ≤ ∑ _f : Fin k → ↥(H y), (D : ℝ≥0∞)⁻¹ := by
        exact sum_le_sum fun f _ => choiceEventBound1101 M P hord hm ν hν (fun t => (f t : ℕ))
      _ ≤ _ := by
        rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, nsmul_eq_mul]
        apply mul_le_mul_left
        exact_mod_cast Nat.pow_le_pow_left (hH y y.isLt) k
  unfold badChoices1101
  refine (measure_iUnion_fintype_le _ _).trans ((sum_le_sum (fun y _ => hy y)).trans ?_)
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc, ← div_eq_mul_inv]
  apply ENNReal.div_le_of_le_mul
  rw [← ENNReal.inv_pow, mul_comm _ (D : ℝ≥0∞), ← div_eq_mul_inv]
  apply (ENNReal.le_div_iff_mul_le (Or.inl (by positivity)) (Or.inl (by finiteness))).mpr
  exact_mod_cast hb

/-- Independent uniform selections avoid all oversized hit sets at every
sufficiently large scale, by the summable first Borel–Cantelli bound. -/
theorem random1101 (M : ℕ → ℕ) (hM : ∀ i, 0 < M i) (P : ℕ → Finset ℕ)
    (hP : ∀ i, (P i).card = M i)
    (hord : ∀ i j, i < j → ∀ p ∈ P i, ∀ q ∈ P j, p < q)
    (hm : Monotone M)
    (X k B : ℕ → ℕ) (H : ℕ → ℕ → Finset ℕ)
    (hH : ∀ᶠ n in atTop, ∀ y < X n, (H n y).card ≤ B n)
    (hbudget : ∀ᶠ n in atTop,
      X n * (B n)^(k n) * 2^n ≤ ∏ i ∈ range (k n), M i) :
    ∃ u : ℕ → ℕ, (∀ i, u i ∈ P i) ∧
      ∀ᶠ n in atTop, ∀ y < X n, ∀ S : Finset ℕ,
        (∀ i ∈ S, u i ∈ H n y) → S.card < k n := by
  classical
  let _ : ∀ i, Nonempty ↥(P i) := fun i =>
    Fintype.card_pos_iff.mp (by rw [Fintype.card_coe, hP]; exact hM i)
  let ν : ∀ i, Measure ↥(P i) := fun i => (PMF.uniformOfFintype ↥(P i)).toMeasure
  let _ : ∀ i, IsProbabilityMeasure (ν i) := fun i => by unfold ν; infer_instance
  have hν (i : ℕ) (a : ↥(P i)) : ν i {a} = (M i : ℝ≥0∞)⁻¹ := by
    unfold ν
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton a),
        PMF.uniformOfFintype_apply, Fintype.card_coe, hP]
  let μ := Measure.infinitePi ν
  let E (n : ℕ) := badChoices1101 P (X n) (k n) (H n)
  let F (n : ℕ) := if μ (E n) ≤ (2⁻¹ : ℝ≥0∞)^n then E n else ∅
  have hf : (∑' n, μ (F n)) ≠ ∞ := by
    refine ne_top_of_le_ne_top (tsum_geometric_lt_top.mpr ENNReal.one_half_lt_one).ne
      (ENNReal.tsum_le_tsum ?_)
    intro n
    unfold F
    split_ifs with h
    · exact h
    · simp
  obtain ⟨ω, hω⟩ := (ae_eventually_notMem hf).exists
  refine ⟨fun i => ω i, fun i => (ω i).property, ?_⟩
  filter_upwards [hω, hH, hbudget] with n hn hcap hb
  have he : μ (E n) ≤ (2⁻¹ : ℝ≥0∞)^n :=
    badChoicesBound1101 M P hord hm ν hν _ _ _ _ _ hcap hb
  intro y hy S hs
  by_contra! hk
  obtain ⟨T, hTS, hT⟩ := exists_subset_card_eq hk
  let j := T.orderEmbOfFin hT
  let f : Fin (k n) → ↥(H n y) :=
    fun t => ⟨ω (j t), hs _ (hTS (T.orderEmbOfFin_mem hT t))⟩
  apply hn
  unfold F
  rw [if_pos he]
  exact Set.mem_iUnion.mpr ⟨⟨y, hy⟩, Set.mem_iUnion.mpr ⟨f, j, j.strictMono, fun _ => rfl⟩⟩

end RandomChoices

section IntervalSieve

private lemma factor_pos1101 {p : ℕ} (hp : p.Prime) : 0 < 1 - 1 / (p : ℝ) := by
  have h : 1 < (p : ℝ) := by exact_mod_cast hp.one_lt
  exact sub_pos.mpr ((div_lt_one (by linarith)).mpr h)

private lemma density1101 (u : ℕ → ℕ) (hp : ∀ i, (u i).Prime)
    (hs : Summable (fun i => 1 / (u i : ℝ))) :
    0 < density u ∧ ∀ P : Finset ℕ,
      density u ≤ ∏ i ∈ P, (1 - 1 / (u i : ℝ)) := by
  let f : ℕ → ℝ := fun i => 1 - 1 / (u i : ℝ)
  have hf : ∀ i, 0 < f i := fun i => factor_pos1101 (hp i)
  have hlog : Summable (fun i => Real.log (f i)) := by
    simpa only [f, sub_eq_add_neg] using Real.summable_log_one_add_of_summable hs.neg
  change 0 < ∏' i, f i ∧ ∀ P : Finset ℕ, (∏' i, f i) ≤ ∏ i ∈ P, f i
  rw [← Real.rexp_tsum_eq_tprod hf hlog]
  refine ⟨Real.exp_pos _, fun P => ?_⟩
  have hle : ∀ i, Real.log (f i) ≤ 0 := fun i =>
    Real.log_nonpos (hf i).le (sub_le_self _ (by positivity))
  have hsum := hlog.neg.sum_le_tsum P fun i _ => neg_nonneg.mpr (hle i)
  simp only [sum_neg_distrib, tsum_neg, neg_le_neg_iff] at hsum
  refine (Real.exp_le_exp.mpr hsum).trans_eq ?_
  rw [Real.exp_sum]
  exact prod_congr rfl (fun i _ => Real.exp_log (hf i))

private lemma floor1101 (n p : ℕ) (hp : 0 < p) :
    ((n / p : ℕ) : ℝ) ≤ (n : ℝ) / p ∧ (n : ℝ) / p ≤ ((n / p : ℕ) : ℝ) + 1 := by
  have hp' : 0 < (p : ℝ) := by exact_mod_cast hp
  constructor
  · exact (le_div_iff₀ hp').mpr (by exact_mod_cast Nat.div_mul_le_self n p)
  · apply (div_le_iff₀ hp').mpr
    have h : n ≤ (n / p + 1) * p := by
      rw [add_mul, mul_comm (n / p), one_mul]
      have := Nat.div_add_mod n p
      have := Nat.mod_lt n hp
      omega
    exact_mod_cast h

private def survives1101 (u : ℕ → ℕ) (P : Finset ℕ) (a : ℕ) : Prop :=
  ∀ i ∈ P, ¬ u i ∣ a

private def survivors1101 (u : ℕ → ℕ) (P : Finset ℕ) (n : ℕ) : Finset ℕ := by
  classical
  exact (Ioc 0 n).filter (survives1101 u P)

private lemma remove1101 (u : ℕ → ℕ) (hm : StrictMono u) (hp : ∀ i, (u i).Prime)
    (P : Finset ℕ) (i : ℕ) (hi : i ∉ P) (n : ℕ) :
    (survivors1101 u P (n / u i)).card + (survivors1101 u (insert i P) n).card =
      (survivors1101 u P n).card := by
  classical
  have hpos := (hp i).pos
  have hcop (j : ℕ) (hj : j ∈ P) : ¬ u j ∣ u i := by
    intro hd
    have he := hm.injective ((Nat.prime_dvd_prime_iff_eq (hp j) (hp i)).mp hd)
    exact hi (he ▸ hj)
  have div :
      ((survivors1101 u P n).filter fun a => u i ∣ a) =
        (survivors1101 u P (n / u i)).image (fun b => u i * b) := by
    ext a
    simp only [survivors1101, mem_filter, mem_Ioc, mem_image, survives1101]
    constructor
    · rintro ⟨⟨⟨h0, hn⟩, h⟩, b, rfl⟩
      have hb : 0 < b := Nat.pos_of_ne_zero (by rintro rfl; simp at h0)
      refine ⟨b, ⟨⟨hb, (Nat.le_div_iff_mul_le hpos).mpr (by rwa [mul_comm])⟩, ?_⟩, rfl⟩
      exact fun j hj hd => h j hj (dvd_mul_of_dvd_right hd _)
    · rintro ⟨b, ⟨⟨hb, hn⟩, h⟩, rfl⟩
      refine ⟨⟨⟨Nat.mul_pos hpos hb, ?_⟩, ?_⟩, dvd_mul_right _ _⟩
      · rw [mul_comm]
        exact (Nat.le_div_iff_mul_le hpos).mp hn
      · intro j hj hd
        exact h j hj (((hp j).dvd_mul.mp hd).resolve_left (hcop j hj))
  have keep :
      ((survivors1101 u P n).filter fun a => ¬ u i ∣ a) = survivors1101 u (insert i P) n := by
    ext a
    simp only [survivors1101, mem_filter, survives1101, forall_mem_insert]
    tauto
  have h := card_filter_add_card_filter_not (s := survivors1101 u P n) (fun a => u i ∣ a)
  rw [div, keep, card_image_of_injective _ (fun _ _ h => mul_left_cancel₀ hpos.ne' h)] at h
  exact h

private lemma survivors_estimate1101 (u : ℕ → ℕ) (hm : StrictMono u)
    (hp : ∀ i, (u i).Prime) (P : Finset ℕ) (n : ℕ) :
    |((survivors1101 u P n).card : ℝ) - (n : ℝ) * (∏ i ∈ P, (1 - 1 / (u i : ℝ)))| ≤
      (3 : ℝ) ^ P.card := by
  induction P using Finset.induction_on generalizing n with
  | empty =>
    have h : survivors1101 u ∅ n = Ioc 0 n := by
      ext a
      simp [survivors1101, survives1101]
    simp [h]
  | insert i P hi ih =>
    let d := ∏ j ∈ P, (1 - 1 / (u j : ℝ))
    have hd : 0 < d := prod_pos fun j _ => factor_pos1101 (hp j)
    have hd1 : d ≤ 1 := prod_le_one (fun j _ => (factor_pos1101 (hp j)).le)
      (fun j _ => sub_le_self _ (by positivity))
    have hcard := congrArg Nat.cast (α := ℕ) (β := ℝ) (remove1101 u hm hp P i hi n)
    rw [Nat.cast_add] at hcard
    have hs := abs_le.mp (ih n)
    have ht := abs_le.mp (ih (n / u i))
    have hf := floor1101 n (u i) (hp i).pos
    have hlo := mul_le_mul_of_nonneg_right hf.1 hd.le
    have hhi := mul_le_mul_of_nonneg_right hf.2 hd.le
    have hpow : 1 ≤ (3 : ℝ)^P.card := one_le_pow₀ (by norm_num)
    rw [prod_insert hi, card_insert_of_notMem hi, pow_succ,
      show (n : ℝ) * ((1 - 1 / (u i : ℝ)) * d) = n*d - ((n : ℝ) / u i) * d by ring]
    unfold d at *
    apply abs_le.mpr
    constructor <;> linarith only [hs.1, hs.2, ht.1, ht.2, hcard, hlo, hhi, hd1, hpow]

private lemma interval_sub1101 (p : ℕ → Prop) [DecidablePred p] (y m : ℕ) :
    ((Ioc 0 y).filter p).card + ((Ioc y (y+m)).filter p).card =
      ((Ioc 0 (y+m)).filter p).card := by
  have h : Ioc 0 (y+m) = Ioc 0 y ∪ Ioc y (y+m) := by
    ext a
    simp only [mem_Ioc, mem_union]
    omega
  rw [h, filter_union, card_union_of_disjoint]
  rw [Finset.disjoint_left]
  intro a ha hb
  exact (not_lt.mpr (mem_Ioc.mp (mem_filter.mp ha).1).2) (mem_Ioc.mp (mem_filter.mp hb).1).1

private lemma interval_div1101 (y m p : ℕ) (hp : 0 < p) :
    (((Ioc y (y+m)).filter fun a => p ∣ a).card : ℝ) ≤ 1 + 1 / (p : ℝ) * m := by
  have h := interval_sub1101 (fun a => p ∣ a) y m
  rw [Nat.Ioc_filter_dvd_card_eq_div, Nat.Ioc_filter_dvd_card_eq_div] at h
  have he := congrArg Nat.cast (α := ℕ) (β := ℝ) h
  rw [Nat.cast_add] at he
  have h1 := (floor1101 y p hp).2
  have h2 := (floor1101 (y+m) p hp).1
  rw [Nat.cast_add, add_div] at h2
  rw [div_mul_eq_mul_div, one_mul]
  linarith only [he, h1, h2]

private lemma interval_survivors1101 (u : ℕ → ℕ) (hm : StrictMono u) (hp : ∀ i, (u i).Prime)
    (P : Finset ℕ) (y m : ℕ) [DecidablePred (survives1101 u P)] :
    (∏ i ∈ P, (1 - 1 / (u i : ℝ))) * m ≤
      (((Ioc y (y+m)).filter (survives1101 u P)).card : ℝ) + 2 * (3 : ℝ)^P.card := by
  have h := interval_sub1101 (survives1101 u P) y m
  have he := congrArg Nat.cast (α := ℕ) (β := ℝ) h
  rw [Nat.cast_add] at he
  have hl := (abs_le.mp (survivors_estimate1101 u hm hp P y)).2
  have hr := (abs_le.mp (survivors_estimate1101 u hm hp P (y+m))).1
  rw [Nat.cast_add] at hr
  have hsurv (n : ℕ) : survivors1101 u P n = (Ioc 0 n).filter (survives1101 u P) := by
    ext a
    simp [survivors1101]
  rw [hsurv] at hl hr
  linarith only [he, hl, hr]

/-- Finite sieving leaves the product density up to a bounded error. Each
additional prime hitting the interval costs at most one plus the interval
length divided by that prime. -/
theorem sieve1101 (u : ℕ → ℕ) (hm : StrictMono u) (hp : ∀ i, (u i).Prime)
    (hs : Summable (fun i => 1 / (u i : ℝ))) (ε : ℝ) (he : 0 < ε) :
    0 < density u ∧ ∃ K : ℕ, ∀ y m : ℕ, ∀ S : Finset ℕ,
      (∀ i, Hits u y m i → i ∈ S) →
      (S.card : ℝ) + K < (density u - ε) * m →
      ∃ a ∈ Ioc y (y+m), a ∈ ASet u := by
  classical
  obtain ⟨hd, hP⟩ := density1101 u hp hs
  obtain ⟨P, htail⟩ := hs.vanishing (Iio_mem_nhds he)
  refine ⟨hd, 2 * 3 ^ P.card, ?_⟩
  intro y m S hS hlarge
  by_contra! hbad
  let T := (Ioc y (y+m)).filter (survives1101 u P)
  let D (i : ℕ) := (Ioc y (y+m)).filter (fun a => u i ∣ a)
  have hcover : T ⊆ (S \ P).biUnion D := by
    intro a ha
    obtain ⟨ha', hfree⟩ := mem_filter.mp ha
    have h := hbad a ha'
    change ¬ ∀ i, ¬ u i ∣ a at h
    push Not at h
    obtain ⟨i, hi⟩ := h
    refine mem_biUnion.mpr ⟨i, mem_sdiff.mpr ⟨hS i ⟨a, ha', hi⟩, ?_⟩, mem_filter.mpr ⟨ha', hi⟩⟩
    exact fun hiP => hfree i hiP hi
  have hcount : (T.card : ℝ) ≤ (S.card : ℝ) + ε*m := by
    have hsum : ∑ i ∈ S \ P, (1 / (u i : ℝ)) ≤ ε :=
      le_of_lt (htail _ (Finset.disjoint_left.mpr fun _ hi hj => (mem_sdiff.mp hi).2 hj))
    calc
      _ ≤ ∑ i ∈ S \ P, ((D i).card : ℝ) := by
        exact_mod_cast (card_le_card hcover).trans card_biUnion_le
      _ ≤ ∑ i ∈ S \ P, (1 + 1 / (u i : ℝ) * m) :=
        sum_le_sum fun i _ => interval_div1101 y m (u i) (hp i).pos
      _ = ((S \ P).card : ℝ) + (∑ i ∈ S \ P, 1 / (u i : ℝ)) * m := by
        rw [sum_add_distrib, ← sum_mul]
        simp
      _ ≤ _ := add_le_add (Nat.cast_le.mpr (card_le_card sdiff_subset))
        (mul_le_mul_of_nonneg_right hsum (by positivity))
  have hlow : density u * m ≤ (T.card : ℝ) + 2 * (3 : ℝ)^P.card :=
    (mul_le_mul_of_nonneg_right (hP P) (by positivity)).trans (interval_survivors1101 u hm hp P y m)
  push_cast at hlarge
  linarith only [hcount, hlow, hlarge]

end IntervalSieve

lemma slackSmall (r : Rate) (e b : ℝ) (he : 0 < e) :
    ∀ᶠ n in atTop, (slack r n : ℝ) + b < e*n := by
  have hw : Tendsto (fun n => (Nat.sqrt (r.f n) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendingSqrt.comp r.diverges)
  filter_upwards [hw.eventually (eventually_gt_atTop (2/e)),
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_gt_atTop (2*(b+1)/e))]
    with n hq hn
  let q := Nat.sqrt (r.f n)
  let j := n/q
  have h1 : 2 < q * e := (div_lt_iff₀ he).mp hq
  have h2 : 2*(b+1) < n * e := (div_lt_iff₀ he).mp hn
  have h3 : (j : ℝ) * q ≤ n := by exact_mod_cast Nat.div_mul_le_self n q
  change ((j+1 : ℕ) : ℝ) + b < _
  push_cast
  linarith [mul_le_mul_of_nonneg_right h3 he.le,
    mul_le_mul_of_nonneg_left h1.le (show 0 ≤ (j : ℝ) by positivity)]

/-- Convert the count of distinct divisors into an integer interval length.
The sieve error is fixed first and the additive constant may depend on it. -/
lemma intervals1101 (r : Rate) (d e : ℝ) (hd : 0 < d) (he : 0 < e) :
    ∃ δ > (0 : ℝ), ∀ K : ℕ, ∀ᶠ n : ℕ in atTop, ∃ m : ℕ, m ≤ n^2 ∧
      (m : ℝ) < (1+e)*n*d⁻¹ ∧ (n : ℝ) + slack r n + K < (d-δ)*m := by
  let δ := d*e/(2*(1+e))
  have hδ : 0 < δ := by unfold δ; positivity
  have hde : 0 < d-δ := by
    rw [sub_pos]
    exact (div_lt_iff₀ (by positivity : 0 < 2*(1+e))).mpr (by nlinarith)
  have hid : (1+e)*d⁻¹*(d-δ) = 1+e/2 := by
    unfold δ
    field_simp
    ring
  refine ⟨δ, hδ, fun K => ?_⟩
  filter_upwards [slackSmall r (e/2) (K+1+(d-δ)) (by positivity),
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop ((1+e)*d⁻¹))]
    with n hs hn
  let a := ((n : ℝ) + slack r n + K + 1) / (d-δ)
  let m := ⌈a⌉₊
  have hm : (m : ℝ) < (1+e)*n*d⁻¹ := by
    apply lt_of_lt_of_le (Nat.ceil_lt_add_one (show 0 ≤ a by unfold a; positivity))
    rw [← le_sub_iff_add_le]
    apply (div_le_iff₀ hde).mpr
    linarith [congrArg (· * (n:ℝ)) hid]
  refine ⟨m, ?_, hm, ?_⟩
  · have : (m : ℝ) ≤ (n:ℝ)^2 := by
      apply hm.le.trans
      nlinarith [mul_le_mul_of_nonneg_left hn (Nat.cast_nonneg (α := ℝ) n)]
    exact_mod_cast this
  · linarith [(div_le_iff₀ hde).mp (Nat.le_ceil a)]

lemma reciprocal1101 (r : Rate) (u : ℕ → ℕ) (hu : ∀ i, poolSize r i ≤ u i) :
    Summable (fun i => 1 / (u i : ℝ)) := by
  have h := (summable_nat_add_iff (f := fun i : ℕ => 1 / (i : ℝ)^2) 2).mpr
    (Real.summable_one_div_nat_pow.mpr (by decide))
  refine Summable.of_nonneg_of_le (fun _ => by positivity) ?_ h
  intro i
  apply one_div_le_one_div_of_le (by positivity)
  exact_mod_cast (sizeLower r i).trans (hu i)

lemma paramBounded (u : ℕ → ℕ) (hp : ∀ i, (u i).Prime) (x : ℕ) :
    BddAbove {k | ∏ i ∈ range k, u i ≤ x} := by
  refine ⟨x, ?_⟩
  intro k hk
  calc
    k ≤ 2^k := Nat.lt_two_pow_self.le
    _ = ∏ _i ∈ range k, 2 := by rw [prod_const, card_range]
    _ ≤ ∏ i ∈ range k, u i := prod_le_prod (fun _ _ => Nat.zero_le _) fun i _ => (hp i).two_le
    _ ≤ x := hk

lemma tendsParam (u : ℕ → ℕ) (hp : ∀ i, (u i).Prime) : Tendsto (t u) atTop atTop := by
  refine tendsto_atTop.2 fun b => ?_
  filter_upwards [eventually_ge_atTop (∏ i ∈ range b, u i)] with x hx
  exact le_csSup (paramBounded u hp x) hx

lemma scaleParam (r : Rate) (C : ℕ) (u : ℕ → ℕ) (hp : ∀ i, (u i).Prime)
    (hu : ∀ i, u i ≤ poolUpper r C i) (x : ℕ) : x < scale r C (t u x) := by
  have h : x < ∏ i ∈ range (t u x + 1), u i := by
    by_contra! no
    exact Nat.not_succ_le_self (t u x) (le_csSup (paramBounded u hp x) no)
  exact h.trans_le (prod_le_prod (fun _ _ => Nat.zero_le _) fun i _ => hu i)

lemma manyAllowed (r : Rate) (u : ℕ → ℕ) (hp : ∀ i, (u i).Prime)
    (hu : ∀ i, poolSize r i ≤ u i) : (ASet u).Infinite := by
  have hpow : StrictMono (fun n : ℕ => (2 : ℕ)^n) := pow_right_strictMono₀ (by norm_num)
  apply (Set.infinite_range_of_injective hpow.injective).mono
  rintro _ ⟨k, rfl⟩ i hi
  have e := Nat.le_of_dvd (show 0 < 2 by decide) ((hp i).dvd_of_dvd_pow hi)
  have h := (sizeLower r i).trans (hu i)
  have h4 : 4 ≤ u i := (Nat.pow_le_pow_left (by omega : 2 ≤ i+2) 2).trans h
  omega

/-- One sequence of primes meeting all the eventual coverage estimates
satisfies the strict bound on every consecutive gap below x. -/
lemma gaps1101 (r : Rate) (C : ℕ) (u : ℕ → ℕ)
    (hm : StrictMono u) (hp : ∀ i, (u i).Prime)
    (hl : ∀ i, poolSize r i ≤ u i) (hu : ∀ i, u i ≤ poolUpper r C i)
    (hgood : ∀ᶠ n in atTop, ∀ y < scale r C n, ∀ S : Finset ℕ,
      (∀ i ∈ S, u i ∈ possible n y) → S.card < n+slack r n) :
    IsGood u := by
  classical
  have hs := reciprocal1101 r u hl
  refine ⟨hm, fun i j hij => (Nat.coprime_primes (hp i) (hp j)).mpr
    (hm.injective.ne hij), hs, ?_⟩
  intro e he
  have hd := (sieve1101 u hm hp hs 1 zero_lt_one).1
  obtain ⟨δ, hδ, hlen⟩ := intervals1101 r (density u) e hd he
  obtain ⟨K, hK⟩ := (sieve1101 u hm hp hs δ hδ).2
  have hmA : StrictMono (A u) := Nat.nth_strictMono (p := fun a => a ∈ ASet u)
    (manyAllowed r u hp hl)
  filter_upwards [(tendsParam u hp).eventually hgood, (tendsParam u hp).eventually (hlen K)]
    with x hx hsize
  intro k hk
  let n := t u x
  let y := A u k
  obtain ⟨m, hm2, hm', hcost⟩ := hsize
  let S := (range (y + n^2 + 1)).filter (Hits u y m)
  have hmem (i : ℕ) (hi : Hits u y m i) : i ∈ S := by
    refine mem_filter.mpr ⟨mem_range.mpr ?_, hi⟩
    obtain ⟨j, hj, hj'⟩ := hi
    obtain ⟨hlo, hhi⟩ := mem_Ioc.mp hj
    have hle : i ≤ j := (hm.id_le i).trans (Nat.le_of_dvd (by omega) hj')
    change m ≤ n^2 at hm2
    omega
  have hs' : S.card < n+slack r n := by
    apply hx y (hk.trans (scaleParam r C u hp hu x)) S
    intro i hi
    obtain ⟨j, hj, hj'⟩ := (mem_filter.mp hi).2
    obtain ⟨hlo, hhi⟩ := mem_Ioc.mp hj
    change m ≤ n^2 at hm2
    exact mem_biUnion.mpr ⟨j, mem_Ioc.mpr ⟨hlo, hhi.trans (Nat.add_le_add_left hm2 y)⟩,
      Nat.mem_primeFactors.mpr ⟨hp i, hj', by omega⟩⟩
  have hs'' : (S.card : ℝ) < (n : ℝ) + slack r n := by exact_mod_cast hs'
  obtain ⟨a, ha, hallow⟩ := hK y m S hmem ((add_lt_add_left hs'' _).trans hcost)
  obtain ⟨ha₁, ha₂⟩ := mem_Ioc.mp ha
  have hk' : A u (k+1) ≤ a := by
    let b := Nat.count (fun z => z ∈ ASet u) a
    have hb : A u b = a := Nat.nth_count (p := fun z => z ∈ ASet u) hallow
    have hkb : k < b := hmA.lt_iff_lt.mp (show A u k < A u b by rw [hb]; exact ha₁)
    exact (hmA.monotone hkb).trans_eq hb
  have haq : (A u (k+1) : ℝ) ≤ (A u k : ℝ) + m := by exact_mod_cast hk'.trans ha₂
  change (A u (k+1) : ℝ) - A u k < (1+e)*n*(density u)⁻¹
  exact (sub_le_iff_le_add'.mpr haq).trans_lt hm'

/-- The sequence can be kept below any prescribed superpolynomial
ceiling eventually, while growing faster than every fixed power. -/
theorem arbitraryCeiling1101 (T : ℕ → ℕ)
    (hT : ∀ d : ℕ, ∀ᶠ n in atTop, (n+2)^d ≤ T n) :
    ∃ u, IsGood u ∧ (fun n => Real.log (u n : ℝ)) =o[atTop] (fun n => (n : ℝ)) ∧
      (∀ i, (u i).Prime) ∧ (∀ᶠ n in atTop, u n ≤ T n) ∧
      ∀ d : ℕ, ∀ᶠ n in atTop, (n+2)^d < u n := by
  obtain ⟨r, hr⟩ := ceiling1101 T hT
  obtain ⟨C, P, hP, hprop, hord⟩ := pools1101 r
  obtain ⟨u, hu, hgood⟩ := random1101 (poolSize r) (sizePositive r) P hP hord
    (sizeMonotone r) (scale r C) (fun n => n+slack r n) (fun n => (n+2)^6)
    possible (possibleSize r C) (budget1101 r C)
  have hm : StrictMono u := fun i j hij => hord i j hij _ (hu i) _ (hu j)
  have hp (i : ℕ) := (hprop i _ (hu i)).1
  have hl (i : ℕ) := (hprop i _ (hu i)).2.1
  have hu' (i : ℕ) := (hprop i _ (hu i)).2.2
  refine ⟨u, gaps1101 r C u hm hp hl hu' hgood,
    growth1101 r C u (fun i => ⟨(hp i).two_le, hu' i⟩), hp, ?_, ?_⟩
  · filter_upwards [hr C] with n hn
    exact (hu' n).trans hn
  · intro d
    filter_upwards [r.diverges.eventually (eventually_ge_atTop d)] with n hn
    exact lt_of_lt_of_le (Nat.pow_lt_pow_right (by omega : 1 < n+2)
      (by omega : d < r.f n+2)) (hl n)

theorem solution : ∃ u, IsGood u ∧ (fun n => Real.log (u n : ℝ)) =o[atTop]
    (fun n => (n : ℝ)) := by
  have hT : ∀ d : ℕ, ∀ᶠ n in atTop, (n+2)^d ≤ (n+2)^n := by
    intro d
    filter_upwards [eventually_ge_atTop d] with n hn
    exact Nat.pow_le_pow_right (by omega) hn
  obtain ⟨u, hu, hlog, _⟩ := arbitraryCeiling1101 (fun n => (n+2)^n) hT
  exact ⟨u, hu, hlog⟩

end
end OpenProblemsAttempt
