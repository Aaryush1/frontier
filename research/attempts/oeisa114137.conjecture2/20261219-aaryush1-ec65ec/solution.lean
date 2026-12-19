import FormalConjectures.OEIS.«114137»

/-!
# An arithmetic progression of odd numbers missing from A114137

The period-360 covering by samuelburbulla is described in
https://github.com/google-deepmind/formal-conjectures/pull/8071 .
Rotating it by 113 steps gives the smaller positive starting value K below.
Each pair of adjacent 16-bit fields records two factors for one residue class.
The proof verifies their required properties directly for all 360 cases.
-/

namespace Missed

def K : ℕ := 91117164601349817002092584182291208241
def P : ℕ := 23972429857253129795529631146736372463325
def data : ℕ := 0x30003001f000500070003000d000b001300030005000500030003027700f100070003003d0005004900030011000700030003000b0005000700030029000d001f000300070005000300030049001100070003001f000500130003000b00070003000300050005000700030011000d00490003000700050003000300f1001f00070003000b0005006d000300110007000300030049000500070003f0f1000d0013000300070005000300030011000b0007000300050005001f0003052900070003000300970005000700030011000d0025000300070005000300030049002900070003014b0005001300030011000700030003001f000500070003000d000b0049000300050005000300035b0f001100070003003d0005006d0003001f000700030003000b0005000700030011000d00130003000700050003000300f1009700070003001f000500490003000b0007000300030005000500070003014b000d002500030007000500030003001f001100070003000b000500130003002900070003000302770005000700030011000d00490003000700050003000300f1000b0007000300050005001f000300110007000300030049000500070003001f000d0013000300070005000300030029001100070003014b000500490003f0f1000700030003001f000500070003000d000b00250003000500050003000300f1004900070003003d0005001300030011000700030003000b0005000700030029000d001f000300070005000300030097001100070003001f0005006d0003000b00070003000300050005000700030011000d00130003000700050003000300f1001f00070003000b00050049000300110007000300035b0f000500070003f0f1000d0025000300070005000300030011000b000700030005000500130003052900070003000300970005000700030011000d00490003000700050003000300f1002900070003014b0005006d00030011000700030003001f000500070003000d000b0013000300050005000300030277001100070003003d000500490003001f000700030003000b0005000700030011000d001f000300070005000300030097004900070003001f000500130003000b0007000300030005000500070003014b000d004900030007000500030003001f001100070003000b0005006d0003002900070003000300490005000700030011000d00130003000700050003000300f1000b0007000300050005001f000300110007000300030097000500070003001f000d0025000300070005000300030029001100070003014b000500130003f0f1000700030003001f000500070003000d000b0049000300050005000300035b0f00f100070003003d0005006d00030011000700030003000b0005000700030029000d0013000300070005000300030097001100070003001f000500490003000b00070003000300050005000700030011000d0025000300070005000300030049001f00070003000b00050013000300110007000300030277000500070003f0f1000d0049000300070005000300030011000b0007000300050005001f0003052900070003000300490005000700030011000d00130003000700050003000300f1002900070003014b0005004900030011000700030003001f000500070003000d000b0025000300050005000300030049001100070003003d000500130003001f000700030003000b0005000700030011000d001f0003000700050003000300f1009700070003001f0005006d0003000b0007000300030005000500070003014b000d001300030007000500030003001f001100070003000b00050049000300290007000300035b0f0005000700030011000d0025000300070005000300030049000b00070003000500050013000300110007000300030097000500070003001f000d0049000300070005000300030029001100070003014b0005006d0003f0f10007

end Missed

namespace Missed

open scoped ArithmeticFunction.Omega

def first (r : ℕ) : ℕ := (data >>> (32*r)) % 65536
def second (r : ℕ) : ℕ := (data >>> (32*r+16)) % 65536

def test (r : ℕ) : Bool :=
  let p := first r
  let q := second r
  let d := p*q
  Nat.blt 1 p && Nat.blt 1 q && Nat.blt d K &&
    (P%d == 0) && (2^360 % d == 1) && ((2^r+K)%d == 0)

def check : ℕ → Bool :=
  Nat.rec (motive := fun _ => Bool) true (fun r ok => test r && ok)

lemma apply_check {r m : ℕ} (hm : r < m) (hc : check m = true) : test r = true := by
  induction m with
  | zero => omega
  | succ i ih =>
    change (test i && check i) = true at hc
    rw [Bool.and_eq_true] at hc
    by_cases h : r < i
    · exact ih h hc.2
    · rw [show r=i by omega,hc.1]

set_option maxRecDepth 8192 in
lemma checked : check 360 = true := by decide +kernel

/-- The binary period and the additive step each preserve a suitable composite divisor. -/
lemma covered (n m : ℕ) : ∃ p q : ℕ, 1 < p ∧ 1 < q ∧ p*q < 2^n+(K+2*P*m) ∧
    p*q ∣ 2^n+(K+2*P*m) := by
  let r := n%360
  have hc := apply_check (Nat.mod_lt n (by decide : 0 < 360)) checked
  let p := first r
  let q := second r
  let d := p*q
  change (Nat.blt 1 p && Nat.blt 1 q && Nat.blt d K &&
    (P%d == 0) && (2^360 % d == 1) && ((2^r+K)%d == 0)) = true at hc
  simp only [Bool.and_eq_true,Nat.blt_eq,beq_iff_eq] at hc
  obtain ⟨⟨⟨⟨⟨hp,hq⟩,hd⟩,hp'⟩,ht⟩,hK⟩ := hc
  have hd' : 1 < d := hp.trans_le (Nat.le_mul_of_pos_right p (by omega : 0 < q))
  refine ⟨p,q,hp,hq,hd.trans_le ((Nat.le_add_right _ _).trans (Nat.le_add_left _ _)),?_⟩
  have period : 2^360 ≡ 1 [MOD d] := ht.trans (Nat.mod_eq_of_lt hd').symm
  have he : 2^n ≡ 2^r [MOD d] := by
    calc
      _ = 2^r * (2^360)^(n/360) := by rw [← pow_mul,← pow_add,Nat.mod_add_div]
      _ ≡ 2^r * 1^(n/360) [MOD d] := (period.pow _).mul_left _
      _ = _ := by rw [one_pow,mul_one]
  have hs : 2*P*m ≡ 0 [MOD d] := Nat.modEq_zero_iff_dvd.mpr
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero hp') _) _)
  apply Nat.modEq_zero_iff_dvd.mp
  have ha := he.add (hs.add_left K)
  rw [add_zero] at ha
  exact ha.trans (Nat.modEq_zero_iff_dvd.mpr (Nat.dvd_of_mod_eq_zero hK))

lemma no_semiprime (n m : ℕ) : ¬ (2^n+(K+2*P*m)).IsSemiprime := by
  obtain ⟨p,q,hp,hq,hl,t,ht⟩ := covered n m
  rw [ht] at hl ⊢
  have hu : 1 < t := by
    by_contra! h
    have he := Nat.mul_le_mul_left (p*q) h
    omega
  intro hs
  have hΩ := hs.2
  rw [ArithmeticFunction.cardFactors_mul (by positivity) (by omega),
    ArithmeticFunction.cardFactors_mul (by omega) (by omega)] at hΩ
  have := ArithmeticFunction.cardFactors_pos_iff_one_lt.mpr hp
  have := ArithmeticFunction.cardFactors_pos_iff_one_lt.mpr hq
  have := ArithmeticFunction.cardFactors_pos_iff_one_lt.mpr hu
  omega

theorem omitted (n m : ℕ) : OeisA114137.a n ≠ K+2*P*m := by
  intro h
  let S := {s : ℕ | s > 2^n ∧ s.IsSemiprime ∧ Odd s}
  change sInf S - 2^n = K+2*P*m at h
  have hS : S.Nonempty := by
    by_contra hn
    rw [Set.not_nonempty_iff_eq_empty.mp hn, Nat.sInf_empty,Nat.zero_sub] at h
    have hu : 0 < K+2*P*m := Nat.add_pos_left (by decide : 0 < K) _
    exact hu.ne h
  have hm := Nat.sInf_mem hS
  apply no_semiprime n m
  have : sInf S = 2^n+(K+2*P*m) := by
    have : sInf S > 2^n := hm.1
    omega
  rw [← this]
  exact hm.2.1

theorem infinitely_many : {k : ℕ | Odd k ∧ ∀ n, OeisA114137.a n ≠ k}.Infinite := by
  have h : StrictMono (fun i : ℕ => K+2*P*i) := by
    intro i j hij
    exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left hij (by decide : 0 < 2*P)) _
  apply (Set.infinite_range_of_injective h.injective).mono
  rintro _ ⟨m,rfl⟩
  exact ⟨(show Odd K by decide).add_even (even_two.mul_right _ |>.mul_right _),
    fun n => omitted n m⟩

end Missed

namespace OpenProblemsAttempt

theorem solution : ¬ ∀ k : ℕ, Odd k → ∃ n : ℕ, OeisA114137.a n = k := by
  intro h
  obtain ⟨n,hn⟩ := h Missed.K (by decide)
  exact Missed.omitted n 0 (by simpa)

end OpenProblemsAttempt
