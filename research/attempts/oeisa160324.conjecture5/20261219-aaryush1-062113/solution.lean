import FormalConjectures.OEIS.«160324»

/-!
# Missing sums of three polygonal numbers of orders 34, 35 and 36

The counterexample at m = 33 and the idea to use inert primes are from
cjchaffin and OpenAI Codex GPT-6.2 Astra, Open Math Agents PR 15250.
https://github.com/lefttosolve2/open-math-agents/pull/15250

We use a rational reference vector (1,7,0) of length 85 for the diagonal
form with coefficients (561,136,2112). The dot product with this vector
splits the obstruction into two linear factors. An elementary descent
on one of those factors suffices.
-/

namespace PolygonGap

def Good (a : ℕ) : Prop := a % 8 = 1 ∨ a % 8 = 3

lemma good_mul {a b : ℕ} (ha : Good a) (hb : Good b) : Good (a*b) := by
  unfold Good at *
  rw [Nat.mul_mod]
  rcases ha with ha|ha <;> rcases hb with hb|hb <;> rw [ha,hb] <;> decide

lemma good_square {p : ℕ} (hp : Odd p) : Good (p*p) := by
  unfold Good
  rw [Nat.mul_mod]
  rw [Nat.odd_iff] at hp
  have hr : p%8 = 1 ∨ p%8 = 3 ∨ p%8 = 5 ∨ p%8 = 7 := by omega
  rcases hr with h|h|h|h <;> rw [h] <;> decide

lemma inert {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) (hg : ¬Good p) {x y : ℤ}
    (h : (p:ℤ) ∣ x^2 + 2*y^2) : (p:ℤ) ∣ x ∧ (p:ℤ) ∣ y := by
  let : Fact p.Prime := ⟨hp⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at h
  push_cast at h
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hy : (y : ZMod p) = 0 := by
    by_contra hy
    apply hg
    apply (ZMod.exists_sq_eq_neg_two_iff h2).mp
    refine ⟨(x:ZMod p)/y, ?_⟩
    rw [← sq,div_pow,eq_div_iff (pow_ne_zero 2 hy)]
    linear_combination -h
  rw [hy] at h
  simp at h
  exact ⟨h,hy⟩

/-- A norm cannot give an odd factor of residue 5 or 7 if all common
prime divisors split in the norm form. -/
lemma good_of_norm (a : ℕ) (b x y : ℤ) (ha : Odd a)
    (hc : ∀ p : ℕ, p.Prime → p ∣ a → (p:ℤ) ∣ b → Good p)
    (he : (a:ℤ)*b = x^2 + 2*y^2) : Good a := by
  induction a using Nat.strong_induction_on generalizing b x y with
  | h a ih =>
    by_cases h1 : a = 1
    · subst a
      exact Or.inl rfl
    obtain ⟨p,hp,hpa⟩ := Nat.exists_prime_and_dvd h1
    have hodd := Odd.of_dvd_nat ha hpa
    obtain ⟨m, rfl⟩ := hpa
    have hm := (Nat.odd_mul.mp ha).2
    have hpos : 0 < m := by rw [Nat.odd_iff] at hm; omega
    have hlt : m < p*m := by
      simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt hpos
    rw [Nat.cast_mul] at he
    by_cases hg : Good p
    · apply good_mul hg
      apply ih m hlt (p*b) x y hm
      · intro q hq hqm hqb
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_mul] at hqb
        let : Fact q.Prime := ⟨hq⟩
        rcases mul_eq_zero.mp hqb with hqp|hqb
        · rw [ZMod.intCast_zmod_eq_zero_iff_dvd, Int.natCast_dvd_natCast] at hqp
          have hq' := (Nat.dvd_prime hp).mp hqp
          exact (hq'.resolve_left hq.ne_one).symm ▸ hg
        exact hc q hq (dvd_mul_of_dvd_right hqm _)
          ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hqb)
      · rw [← he]; ring
    have hpb := mt (hc p hp (dvd_mul_right p m)) hg
    have hp2 : p ≠ 2 := by rw [Nat.odd_iff] at hodd; omega
    obtain ⟨⟨u,rfl⟩,⟨v,rfl⟩⟩ := inert hp hp2 hg (x:=x) (y:=y)
      (he ▸ dvd_mul_of_dvd_left (dvd_mul_right (p:ℤ) m) b)
    have hp0 : (p:ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
    have he' : (m:ℤ)*b = p*(u^2+2*v^2) := by
      apply mul_left_cancel₀ hp0
      linear_combination he
    have hpm : p ∣ m := by
      let : Fact p.Prime := ⟨hp⟩
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at hpb
      have hmb : (p:ℤ) ∣ (m:ℤ)*b := he'.symm ▸ dvd_mul_right _ _
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_mul] at hmb
      rw [← Int.natCast_dvd_natCast, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact (mul_eq_zero.mp hmb).resolve_right hpb
    obtain ⟨r,rfl⟩ := hpm
    rw [← mul_assoc]
    apply good_mul (good_square hodd)
    apply ih r ((Nat.le_of_dvd hpos (dvd_mul_left r p)).trans_lt hlt) b u v
      (Nat.odd_mul.mp hm).2
    · intro q hq hqr
      exact hc q hq (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hqr _) _)
    rw [Nat.cast_mul,mul_assoc] at he'
    exact mul_left_cancel₀ hp0 he'

lemma not_five {T : ℕ} {X Y Z : ℤ}
    (ht : ¬5 ∣ T)
    (hq : (T:ℤ)^2 = 561*X^2 + 136*Y^2 + 2112*Z^2)
    (h : (5:ℤ) ∣ 5*(T:ℤ) + 33*X + 56*Y) : False := by
  have h5 : ∀ t x y z : ZMod 5, t^2 = 561*x^2 + 136*y^2 + 2112*z^2 →
      5*t + 33*x + 56*y = 0 → t = 0 := by decide +kernel
  have he := congrArg (fun u : ℤ => (u : ZMod 5)) hq
  have hh : ((5*(T:ℤ) + 33*X + 56*Y:ℤ) : ZMod 5) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (by simpa using h)
  push_cast at he hh
  exact ht ((ZMod.natCast_eq_zero_iff _ _).mp (h5 _ _ _ _ he hh))

lemma obstruct (k T : ℕ) (hT : T = 1019^k) (hr : T % 16 = 11)
    (X Y Z : ℤ) (hx : X % 16 = 1) (hy : Y % 2 = 1)
    (hq : (T:ℤ)^2 = 561*X^2 + 136*Y^2 + 2112*Z^2) : False := by
  let A := (5*(T:ℤ) - 33*X - 56*Y)/2
  let B := 5*(T:ℤ) + 33*X + 56*Y
  have has : 2*A = 5*(T:ℤ) - 33*X - 56*Y := by unfold A; omega
  have har : A % 8 = 7 := by unfold A; omega
  have hs : 2*A + B = 10*(T:ℤ) := by unfold B; omega
  let U := 10*(7*X-Y) - 8*(10*Z)
  let V := 4*(7*X-Y) + 10*(10*Z)
  have hn : A*B = U^2 + 2*V^2 := by
    unfold U V B
    apply mul_left_cancel₀ (by decide : (2:ℤ) ≠ 0)
    linear_combination (5*(T:ℤ) + 33*X + 56*Y) * has + 25 * hq
  have ha0 : 0 ≤ A := by
    by_contra! hneg
    have hb : 0 < B := by omega
    have hlt := mul_neg_of_neg_of_pos hneg hb
    nlinarith [sq_nonneg U, sq_nonneg V]
  have hc : ∀ p : ℕ, p.Prime → p ∣ A.toNat → (p:ℤ) ∣ B → Good p := by
    intro p hp hpa hpb
    have hpa' : (p:ℤ) ∣ A := by
      simpa [Int.toNat_of_nonneg ha0] using Int.natCast_dvd_natCast.mpr hpa
    have hdiv : p ∣ 10*T := by
      apply Int.natCast_dvd_natCast.mp
      rw [Nat.cast_mul, Nat.cast_ofNat, ←hs]
      exact dvd_add (dvd_mul_of_dvd_right hpa' _) hpb
    rcases hp.dvd_mul.mp hdiv with h10|ht
    · have hp10 : p = 2 ∨ p = 5 := by
        rcases hp.dvd_mul.mp (show p ∣ 2*5 from h10) with h|h
        · exact Or.inl (((Nat.dvd_prime Nat.prime_two).mp h).resolve_left hp.ne_one)
        exact Or.inr (((Nat.dvd_prime (by decide : Nat.Prime 5)).mp h).resolve_left hp.ne_one)
      rcases hp10 with rfl|rfl
      · have := Nat.mod_eq_zero_of_dvd hpa
        omega
      have ht5 : ¬5 ∣ T := by
        rw [hT]
        exact fun h => (by decide : ¬5 ∣ 1019) ((by decide : Nat.Prime 5).dvd_of_dvd_pow h)
      exact (not_five ht5 hq (by simpa [B] using hpb)).elim
    · rw [hT] at ht
      have hp' := (Nat.dvd_prime (by norm_num : Nat.Prime 1019)).mp (hp.dvd_of_dvd_pow ht)
      rw [hp'.resolve_left hp.ne_one]
      exact Or.inr rfl
  have hag := good_of_norm A.toNat B U V (Nat.odd_iff.mpr (by omega)) hc
    (by rw [Int.toNat_of_nonneg ha0, hn])
  unfold Good at hag
  omega

open OeisA160324

lemma tri (x : ℕ) : 2*((x*(x-1)/2 : ℕ):ℤ) = (x:ℤ)*((x:ℤ)-1) := by
  have h := congrArg (fun n : ℕ => (n:ℤ))
    (Nat.mul_div_cancel' (Nat.even_mul_pred_self x).two_dvd)
  by_cases hx : 1 ≤ x
  · rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_mul, Nat.cast_sub hx, Nat.cast_one] at h
    exact h
  rw [show x = 0 by omega]
  norm_num

lemma squares (x y z : ℕ) :
    561*(32*(x:ℤ)-15)^2 + 136*(66*(y:ℤ)-31)^2 + 2112*(17*(z:ℤ)-8)^2 =
      35904*((polygonalNumber 34 x + polygonalNumber 35 y + polygonalNumber 36 z : ℕ):ℤ)
      + 392089 := by
  unfold polygonalNumber
  simp only [show 34-2 = (32:ℕ) by decide, show 35-2 = (33:ℕ) by decide,
    show 36-2 = (34:ℕ) by decide, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  linear_combination -574464 * tri x - 592416 * tri y - 610368 * tri z

lemma tail_gap (N : ℕ) :
    ∃ n ≥ N, ¬∃ x y z : ℕ,
      n = polygonalNumber 34 x + polygonalNumber 35 y + polygonalNumber 36 z := by
  let k := 35904*N + 392089
  let T := 1019^(80*k+1)
  have hg : k ≤ T^2 := by
    have h₁ : 80*k+1 < T := Nat.lt_pow_self (by decide)
    exact (show k ≤ T by omega).trans (Nat.le_pow (by decide))
  have hc : T ≡ 1019 [MOD 35904] := by
    have h1 := (show 1019^80 ≡ 1 [MOD 35904] by decide +kernel).pow k
    rw [one_pow, ← pow_mul] at h1
    simpa [T,pow_succ] using h1.mul_right 1019
  have hr : T%16 = 11 := by
    change T%35904 = 1019%35904 at hc
    omega
  have hc' : 392089 ≡ T^2 [MOD 35904] :=
    (show 392089 ≡ 1019^2 [MOD 35904] by decide).trans (hc.symm.pow 2)
  unfold k at hg
  obtain ⟨n, hn⟩ := (Nat.modEq_iff_dvd' (by omega : 392089 ≤ T^2)).mp hc'
  refine ⟨n, by omega, ?_⟩
  rintro ⟨x,y,z,hxyz⟩
  apply obstruct (80*k+1) T rfl hr (32*x-15) (66*y-31) (17*z-8) (by omega) (by omega)
  rw [squares, ← hxyz]
  exact_mod_cast (show T^2 = 35904*n + 392089 by omega)

end PolygonGap

namespace OpenProblemsAttempt
open OeisA160324

theorem solution : ¬ (∀ m : ℕ, 2 < m →
    ∀ᶠ n in Filter.atTop,
      ∃ x1 x2 x3 : ℕ, n = polygonalNumber (m+1) x1 +
        polygonalNumber (m+2) x2 + polygonalNumber (m+3) x3) := by
  intro hall
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp (hall 33 (by decide))
  obtain ⟨n,hn,hgap⟩ := PolygonGap.tail_gap N
  exact hgap (hN n hn)

end OpenProblemsAttempt
