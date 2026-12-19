import FormalConjectures.OEIS.«110566»

/-!
# The sharp bound on the 3-part of harmonic denominator cancellation

For a common multiple J, write T(n,J) = J*H_n as an integer sum.
When 81 divides J we may keep only multiples of 3, then divide both
arguments by 3. Repetition reduces the question to the leading four
ternary digits of n and a single finite table modulo 81.

Mira Leung's earlier disproof at 81 is recorded in
https://github.com/google-deepmind/formal-conjectures/pull/8718 .
The proof below also excludes every multiple of 81 and verifies sharpness at 66.
-/

namespace TriH

def L (n : ℕ) := (Finset.Icc 1 n).lcm id

theorem in_L {n i : ℕ} (hi : 0 < i) (hi' : i ≤ n) : i ∣ L n :=
  Finset.dvd_lcm (f := id) (Finset.mem_Icc.mpr ⟨hi, hi'⟩)

theorem L_exact (n : ℕ) (hn : 0 < n) :
    3^(Nat.log 3 n) ∣ L n ∧ ¬3^(Nat.log 3 n+1) ∣ L n := by
  refine ⟨in_L (by positivity) (Nat.pow_log_le_self 3 hn.ne'), ?_⟩
  change ¬3^(Nat.log 3 n+1) ∣ Nat.lcmUpto n
  rw [Nat.prime_three.pow_dvd_iff_le_factorization (Nat.lcmUpto_ne_zero n),
      Nat.factorization_lcmUpto n Nat.prime_three]
  exact Nat.not_succ_le_self _

theorem L_cancel (n : ℕ) :
    L n = OeisA110566.a n * (harmonic n).den := by
  have hd : (harmonic n).den ∣ L n := by
    rw [harmonic_eq_sum_Icc]
    refine (Finset.Rat.den_sum_dvd_lcm_den _ _).trans (Finset.lcm_dvd ?_)
    intro i hi
    obtain ⟨hi, hi'⟩ := Finset.mem_Icc.mp hi
    have hi0 : 0 < i := hi
    rw [Rat.den_inv_of_ne_zero (by positivity), Rat.num_natCast, Int.natAbs_natCast]
    exact in_L hi0 hi'
  exact (Nat.div_mul_cancel hd).symm

end TriH

namespace TriH

open Finset

def T (n J : ℕ) := ∑ i ∈ Finset.Icc 1 n, J / i

theorem submultiple {n J M : ℕ} (hJ : ∀ i : ℕ, 0 < i → i ≤ n → i ∣ J) :
    ∀ i : ℕ, 0 < i → i ≤ n / M → i ∣ J / M := by
  intro i hi hin
  by_cases hM : M = 0
  · simp [hM]
  apply Nat.dvd_div_of_mul_dvd
  apply hJ (M * i) (Nat.mul_pos (Nat.pos_of_ne_zero hM) hi)
  rw [mul_comm]
  exact Nat.mul_le_of_le_div M i n hin

/-- If 81 divides the common multiple, only indices divisible by three can contribute. -/
private theorem third (n J : ℕ) (hJ : 81 ∣ J)
    (hall : ∀ i : ℕ, 0 < i → i ≤ n → i ∣ J) :
    T n J ≡ T (n / 3) (J / 3) [MOD 81] := by
  unfold T
  calc
    _ ≡ ∑ i ∈ Icc 1 n, (if 3 ∣ i then J / i else 0) [MOD 81] := by
      apply Nat.ModEq.sum
      intro i hi
      split
      · exact Nat.ModEq.refl _
      · rename_i h
        have hp : Nat.Coprime 81 i :=
          (Nat.prime_three.coprime_iff_not_dvd.mpr h).pow_left 4
        apply Nat.modEq_zero_iff_dvd.mpr
        apply hp.dvd_of_dvd_mul_left
        rw [Nat.mul_div_cancel' (hall i (mem_Icc.mp hi).1 (mem_Icc.mp hi).2)]
        exact hJ
    _ = _ := by
      rw [← sum_filter]
      symm
      refine sum_bij (fun i _ => 3 * i) ?_ ?_ ?_ ?_
      · simp only [mem_Icc, mem_filter]
        intro i hi
        omega
      · intro i _ j _ heq
        omega
      · intro i hi
        rw [mem_filter, mem_Icc] at hi
        exact ⟨i / 3, mem_Icc.mpr (by omega), by omega⟩
      · intro i _
        exact Nat.div_div_eq_div_mul _ _ _

theorem slice (n J t : ℕ) (hJ : 27 * 3 ^ t ∣ J)
    (hall : ∀ i : ℕ, 0 < i → i ≤ n → i ∣ J) :
    T n J ≡ T (n / 3 ^ t) (J / 3 ^ t) [MOD 81] := by
  induction t generalizing n J with
  | zero =>
    rw [pow_zero, Nat.div_one, Nat.div_one]
  | succ t ih =>
    rw [pow_succ', ← mul_assoc] at hJ
    have h81 : 81 ∣ J := dvd_trans (dvd_mul_right 81 (3 ^ t)) hJ
    refine (third n J h81 hall).trans ?_
    rw [pow_succ', ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
    apply ih
    · apply Nat.dvd_div_of_mul_dvd
      rw [← mul_assoc]
      exact hJ
    · exact submultiple hall

end TriH

namespace TriH

def J0 : ℕ := 32433859254793982911622772305630400

theorem big_all (i : ℕ) (hi : 0 < i) (hu : i ≤ 80) : i ∣ J0 := by
  have h : ∀ j : Fin 80, j.val + 1 ∣ J0 := by decide +kernel
  have hj := h ⟨i - 1, by omega⟩
  change i - 1 + 1 ∣ J0 at hj
  rwa [Nat.sub_add_cancel hi] at hj

/-- Compute the same sum by a direct fold on the upper endpoint. -/
private def smallSum (q : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0 (fun i s => s + J0 / (i + 1)) q

private theorem T_eq_smallSum (q : ℕ) : T q J0 = smallSum q := by
  unfold T
  induction q with
  | zero => simp [smallSum]
  | succ q ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih]
    rfl

theorem small (q : ℕ) (hl : 27 ≤ q) (hu : q < 81) : ¬ 81 ∣ T q J0 := by
  rw [T_eq_smallSum]
  have h : ∀ j : Fin 54, ¬ 81 ∣ smallSum (j.val + 27) := by decide +kernel
  have hj := h ⟨q - 27, by omega⟩
  change ¬ 81 ∣ smallSum (q - 27 + 27) at hj
  rwa [Nat.sub_add_cancel hl] at hj

end TriH

namespace TriH

theorem cast_T {q J : ℕ} (hall : ∀ i : ℕ, 0 < i → i ≤ q → i ∣ J) :
    (T q J : ℚ) = (J:ℚ)*harmonic q := by
  rw [T,Nat.cast_sum,harmonic_eq_sum_Icc,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp hi
  rw [Nat.cast_div (hall i hl hu) (by exact_mod_cast (Nat.ne_of_gt hl)), div_eq_mul_inv]

lemma mul_T {n J d : ℕ} (h : J = 81*d*(harmonic n).den)
    (hall : ∀ i : ℕ, 0 < i → i ≤ n → i ∣ J) : 81 ∣ T n J := by
  have hh : (T n J : ℚ) = 81 * d * (harmonic n).num := by
    rw [cast_T hall,h,Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat,mul_assoc,mul_comm ((harmonic n).den:ℚ),
      Rat.mul_den_eq_num]
  have hi : (T n J : ℤ) = 81 * d * (harmonic n).num := by exact_mod_cast hh
  exact Int.natCast_dvd_natCast.mp ⟨(d:ℤ)*(harmonic n).num,by rw [← mul_assoc]; exact hi⟩

lemma rescale {q u : ℕ} (h : ∀ i : ℕ, 0 < i → i ≤ q → i ∣ 27*u)
    (hb : ∀ i : ℕ, 0 < i → i ≤ q → i ∣ J0) :
    1201254046473851218948991566875200 * T q (27*u) = u*T q J0 := by
  apply Nat.cast_injective (R := ℚ)
  rw [Nat.cast_mul,Nat.cast_mul,cast_T h,cast_T hb]
  unfold J0
  push_cast
  ring

end TriH

namespace TriH

theorem sharp : OeisA110566.a 66 = 27 := by
  decide +kernel

end TriH

namespace TriH

/-- The 3-part of the denominator cancellation is always at most 27. -/
theorem avoids_81 (n : ℕ) (hn : 0 < n) : ¬ 81 ∣ OeisA110566.a n := by
  rintro ⟨d,ha⟩
  have hL := L_cancel n
  rw [ha] at hL
  have hall : ∀ i : ℕ, 0 < i → i ≤ n → i ∣ L n := fun _ h h' => in_L h h'
  have hT := mul_T hL hall
  obtain ⟨hdiv,hnot⟩ := L_exact n hn
  have hlog : 3 ≤ Nat.log 3 n := by
    by_contra! hu
    apply hnot
    apply (Nat.pow_dvd_pow 3 (show Nat.log 3 n + 1 ≤ 4 by omega)).trans
    rw [hL]
    exact dvd_mul_of_dvd_left (dvd_mul_right 81 _) _
  let t := Nat.log 3 n - 3
  have ht : Nat.log 3 n = t+3 := by omega
  have ht3 : 3^(Nat.log 3 n) = 3^t*27 := by rw [ht,pow_add]; rfl
  have hp : 0 < 3^t := by positivity
  have hlo : 27 ≤ n/3^t := by
    rw [Nat.le_div_iff_mul_le hp,mul_comm,← ht3]
    exact Nat.pow_log_le_self _ hn.ne'
  have hhi : n/3^t < 81 := by
    rw [Nat.div_lt_iff_lt_mul hp,mul_comm]
    have hu := Nat.lt_pow_succ_log_self (by decide : 1 < 3) n
    rw [pow_succ,ht3,mul_assoc] at hu
    exact hu
  rw [ht3] at hdiv
  have hi := (slice n (L n) t (by rwa [mul_comm]) hall).dvd_iff (dvd_refl _)
  have hs := submultiple (M:=3^t) hall
  obtain ⟨u,hu⟩ := hdiv
  have heu : L n / 3^t = 27*u := by rw [hu,mul_assoc,Nat.mul_div_cancel_left _ hp]
  have h3 : ¬3 ∣ u := by
    rintro ⟨v,hv⟩
    apply hnot
    rw [pow_succ,ht3,hu,hv,← mul_assoc]
    exact dvd_mul_right _ _
  have hc : Nat.Coprime 81 u := (Nat.prime_three.coprime_iff_not_dvd.mpr h3).pow_left 4
  have he := hi.mp hT
  rw [heu] at he hs
  apply small _ hlo hhi
  apply hc.dvd_of_dvd_mul_left
  rw [← rescale hs (fun _ h1 h2 => big_all _ h1 (by omega))]
  exact dvd_mul_of_dvd_right he _

end TriH

namespace OpenProblemsAttempt

theorem solution : ¬ ∀ m : ℕ, Odd m → ∃ n > 0, OeisA110566.a n = m := by
  intro h
  obtain ⟨n,hn,ha⟩ := h 81 (by decide)
  exact TriH.avoids_81 n hn (by rw [ha])

end OpenProblemsAttempt
