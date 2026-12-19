import FormalConjectures.OEIS.«100800»

/-!
# Returning to a multiple by repeated addition of the decimal digit sum

A prefix construction inspired by the previously published solution of
waspflannel and OpenAI GPT-6.2 Astra in Open Math Agents PR 21453.
https://github.com/lefttosolve2/open-math-agents/pull/21453
We consulted the mathematical statements in the public OMA proof.
Later versions credit colorcatalyst, Cameron-Lyons and kernl.
https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/OeisA100800.conjecture.lean

The prefix resolves finitely many initial values and desired residues.
Each step inserts one zero and some nines, inducing a carry that solves
one large class of the remaining requirements.
-/


namespace DigitOrbit
open OeisA100800

private lemma decimal_step (x : ℕ) :
    sumDigits x = x % 10 + sumDigits (x / 10) := by
  by_cases hx : x = 0
  · simp [hx, sumDigits]
  · unfold sumDigits
    rw [Nat.digits_eq_cons_digits_div (by decide) hx, List.sum_cons]

/-- Concatenation with a block of k decimal digits, allowing leading zeros. -/
lemma join (a b k : ℕ) (h : b < 10^k) :
    sumDigits (a*10^k+b) = sumDigits a + sumDigits b := by
  induction k generalizing b with
  | zero =>
    have hb : b = 0 := by simpa using h
    simp [hb, sumDigits]
  | succ k ih =>
    rw [pow_succ] at h ⊢
    rw [← mul_assoc, decimal_step (_ + _)]
    have hb : b / 10 < 10^k := (Nat.div_lt_iff_lt_mul (by decide)).mpr h
    have h₁ : (a*10^k*10+b) % 10 = b % 10 := by omega
    have h₂ : (a*10^k*10+b) / 10 = a*10^k + b/10 := by omega
    rw [h₁, h₂, ih _ hb, decimal_step b]
    omega

lemma nine (n : ℕ) : sumDigits n ≡ n [MOD 9] :=
  (Nat.modEq_nine_digits_sum n).symm

lemma bound (x k : ℕ) (h : x < 10^k) : sumDigits x ≤ 9*k := by
  induction k generalizing x with
  | zero =>
    have hx : x = 0 := by simpa using h
    simp [hx, sumDigits]
  | succ k ih =>
    rw [pow_succ] at h
    have hx : x / 10 < 10^k := (Nat.div_lt_iff_lt_mul (by decide)).mpr h
    have := ih _ hx
    rw [decimal_step]
    omega

lemma pos (n : ℕ) (h : 0 < n) : 0 < sumDigits n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [decimal_step]
    by_cases hn : n < 10
    · omega
    · have := ih (n / 10) (by omega) (by omega)
      omega

lemma repunit (k : ℕ) : sumDigits (10^k-1) = 9*k := by
  induction k with
  | zero => simp [sumDigits]
  | succ k ih =>
    have hp : 0 < 10^k := by positivity
    have hs : 10^(k+1)-1 = 9*10^k+(10^k-1) := by rw [pow_succ]; omega
    have hd : sumDigits 9 = 9 := by decide
    rw [hs, join _ _ _ (by omega), ih, hd]
    omega

end DigitOrbit

namespace DigitOrbit

/-- All multiples of gcd(n,9) lie in one orbit of addition by 9 modulo n. -/
lemma solve {n x y : ℕ} (hn : 0 < n) (hx : n.gcd 9 ∣ x) (hy : n.gcd 9 ∣ y) :
    ∃ t : Fin n, x ≡ y + 9*t.val [MOD n] := by
  have hgen : ∃ u : ℕ, n.gcd 9 ≡ 9 * u [MOD n] := by
    rw [Nat.gcd_comm]
    rcases (Nat.le_of_dvd hn (Nat.gcd_dvd_right 9 n)).eq_or_lt with he | hlt
    · exact ⟨0, by simp [he, Nat.ModEq]⟩
    · obtain ⟨u, _, hu⟩ := Nat.exists_mul_mod_eq_gcd hlt
      exact ⟨u, (Nat.mod_eq_of_lt hlt).trans hu.symm⟩
  obtain ⟨u, hu⟩ := hgen
  have hle : y ≤ x + n * y :=
    (Nat.le_mul_of_pos_left y hn).trans (Nat.le_add_left _ _)
  have hd : n.gcd 9 ∣ x + n * y - y :=
    Nat.dvd_sub (dvd_add hx (dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) y)) hy
  obtain ⟨v, hv⟩ := hd
  refine ⟨⟨u * v % n, Nat.mod_lt _ hn⟩, ?_⟩
  calc
    x ≡ x + n * y [MOD n] := Nat.modEq_add_modulus_mul_iff.mpr (Nat.ModEq.refl _)
    _ = y + n.gcd 9 * v := by omega
    _ ≡ y + (9 * u) * v [MOD n] := (hu.mul_right v).add_left y
    _ = y + 9 * (u * v) := by rw [mul_assoc]
    _ ≡ y + 9 * (u * v % n) [MOD n] := ((Nat.mod_modEq _ _).symm.mul_left 9).add_left y

end DigitOrbit

namespace DigitOrbit
open OeisA100800 Function

lemma divisible_of_digits {n x : ℕ} (h : n.gcd 9 ∣ sumDigits x) : n.gcd 9 ∣ x :=
  ((nine x).dvd_iff (Nat.gcd_dvd_right n 9)).mp h

lemma digits_of_divisible {n x : ℕ} (h : n.gcd 9 ∣ x) : n.gcd 9 ∣ sumDigits x :=
  ((nine x).dvd_iff (Nat.gcd_dvd_right n 9)).mpr h

/-- While the low block stays below its boundary, its evolution depends on the
    prefix only through the digit sum. Thus even the first overshoot is shared
    by every prefix with that same digit sum. -/
lemma crossing {n H b x : ℕ} (_hn : 0 < n) (hH : 0 < H) (hx : x < 10^b)
    (hd : n.gcd 9 ∣ x) :
    ∃ r < 9 * (H+b), n.gcd 9 ∣ 10^b + r ∧ ∀ p : ℕ, sumDigits p = 9 * H →
      ∃ i : ℕ, f^[i] (p * 10^b + x) = (p+1) * 10^b + r := by
  induction he : 10^b - x using Nat.strong_induction_on generalizing x with
  | h k ih =>
    let y := x + 9*H + sumDigits x
    have hy : x < y := by unfold y; omega
    have hdy : n.gcd 9 ∣ y :=
      Nat.dvd_add (Nat.dvd_add hd (dvd_mul_of_dvd_left (Nat.gcd_dvd_right _ _) _))
        (digits_of_divisible hd)
    have hstep (p : ℕ) (hp : sumDigits p = 9*H) :
        f (p * 10^b + x) = p * 10^b + y := by
      rw [f, join p x b hx, hp]
      unfold y
      omega
    by_cases hlow : y < 10^b
    · obtain ⟨r,hr,hdr,hp⟩ := ih (10^b-y) (by omega) hlow hdy rfl
      refine ⟨r,hr,hdr,fun p hp' => ?_⟩
      obtain ⟨i,hi⟩ := hp p hp'
      exact ⟨i+1, by rw [iterate_succ_apply, hstep p hp', hi]⟩
    · have hy' : 10^b + (y-10^b) = y := by omega
      refine ⟨y-10^b, ?_, by rwa [hy'], fun p hp => ?_⟩
      · have hs := bound x b hx
        unfold y
        omega
      · refine ⟨1, ?_⟩
        rw [iterate_one, hstep p hp, add_mul, one_mul, add_assoc, hy']

end DigitOrbit

namespace DigitOrbit

/-- Number of states that can be eliminated in s choices among n colors. -/
def cap (n s : ℕ) : ℕ := Nat.rec 0 (fun _ c => c + c / n + 1) s

lemma cap_zero (n : ℕ) : cap n 0 = 0 := rfl

private lemma cap_step (n s : ℕ) : cap n (s + 1) = cap n s + cap n s / n + 1 := rfl

lemma cut {n s : ℕ} (hn : 0 < n) (S : Finset (ℕ × ℕ)) (f : ℕ × ℕ → Fin n)
    (hc : S.card ≤ cap n (s + 1)) :
    ∃ t : Fin n, (S.filter (fun w => f w ≠ t)).card ≤ cap n s := by
  by_cases h : S.card ≤ cap n s
  · exact ⟨⟨0, hn⟩, (Finset.card_filter_le _ _).trans h⟩
  have hlarge : (Finset.univ : Finset (Fin n)).card * (cap n s / n) < S.card := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact lt_of_le_of_lt (Nat.mul_div_le _ _) (lt_of_not_ge h)
  obtain ⟨t, _, ht⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (f := f) (fun _ _ => Finset.mem_univ _) hlarge
  have he := S.card_filter_add_card_filter_not (fun w => f w = t)
  change (S.filter (fun w => f w = t)).card + (S.filter (fun w => f w ≠ t)).card = S.card at he
  rw [cap_step] at hc
  exact ⟨t, by omega⟩

/-- The increment is at least one, and multiplying the increment by n gives
strictly more than the previous capacity. This already gives quadratic growth. -/
private lemma cap_growth {n : ℕ} (hn : 0 < n) (s : ℕ) :
    s ≤ cap n s ∧ s ^ 2 ≤ 2 * n * cap n s := by
  induction s with
  | zero => simp [cap_zero]
  | succ s ih =>
    rw [cap_step]
    have he : cap n s + 1 ≤ n * (cap n s / n + 1) := Nat.lt_mul_div_succ _ hn
    exact ⟨Nat.succ_le_succ (ih.1.trans (Nat.le_add_right _ _)),
      by nlinarith only [ih.1, ih.2, he]⟩

private lemma decimal_room (k : ℕ) : 27 * (k + 2) < 10 ^ (k + 2) := by
  induction k with
  | zero => decide
  | succ k ih =>
    change 27 * (k + 2 + 1) < 10 ^ (k + 2 + 1)
    rw [pow_succ]
    omega

lemma capacity (n : ℕ) (hn : 0 < n) :
    ∃ s : ℕ, 27 * n * (n * s + 1) ≤ cap n s ∧
      27 * (n * s + 1) < 10 ^ (n * s + 1) ∧ n < 10 ^ (n * s + 1) := by
  let s := 108 * n ^ 3
  have hs : 0 < s := by dsimp [s]; positivity
  have hns : n ≤ n * s := le_mul_of_one_le_right (Nat.zero_le _) hs
  have hroom : 27 * (n * s + 1) < 10 ^ (n * s + 1) := by
    simpa only [show n * s - 1 + 2 = n * s + 1 by omega] using decimal_room (n * s - 1)
  refine ⟨s, ?_, hroom, by omega⟩
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 2 * n)
  calc
    _ ≤ 2 * n * (27 * n * (n * s + n * s)) := by gcongr; omega
    _ = s ^ 2 := by dsimp [s]; ring
    _ ≤ _ := (cap_growth hn s).2

end DigitOrbit


namespace DigitOrbit
open OeisA100800 Function

def Meets (n b p : ℕ) (w : ℕ × ℕ) : Prop :=
  ∃ i : ℕ, f^[i] (p*10^b + w.1) ≡ p*10^b + w.2 [MOD n]

lemma unit_digit (b : ℕ) : sumDigits (10^b) = 1 := by
  have h := join 1 0 b (by positivity)
  simpa [show sumDigits 0 = 0 by decide, show sumDigits 1 = 1 by decide] using h

/-- A suitable number of trailing nines settles a given pair of residues
as soon as the orbit crosses the next decimal boundary. -/
lemma offer {n b H : ℕ} (hn : 0 < n) (hH : 0 < H) (hb : 9*(H+b) < 10^b)
    (w : ℕ × ℕ) (hw : w.1 < 10^b ∧ n.gcd 9 ∣ w.1 ∧ n.gcd 9 ∣ w.2) :
    ∃ t : Fin n, ∀ p, sumDigits p = 9*H →
      sumDigits (p+1) + 9*t.val = 9*H+1 → Meets n b p w := by
  obtain ⟨r,hr,hd,hcross⟩ := crossing hn hH hw.1 hw.2.1
  have hs := digits_of_divisible hd
  have hj : sumDigits (10^b + r) = 1 + sumDigits r := by
    simpa [show sumDigits 1 = 1 by decide] using join 1 r b (hr.trans hb)
  have hd' : n.gcd 9 ∣ (10^b+r) + 9*H + sumDigits (10^b+r) :=
    dvd_add (dvd_add hd (dvd_mul_of_dvd_left (Nat.gcd_dvd_right _ _) _)) hs
  obtain ⟨t,ht⟩ := solve hn hd' hw.2.2
  refine ⟨t, fun p hp hp' => ?_⟩
  obtain ⟨i,hi⟩ := hcross p hp
  refine ⟨i+1, ?_⟩
  rw [iterate_succ_apply',hi,f,join _ _ _ (hr.trans hb)]
  apply Nat.ModEq.add_right_cancel' (9*t.val)
  have hleft :
      (p+1)*10^b+r+(sumDigits (p+1)+sumDigits r)+9*t.val =
        p*10^b + (10^b+r+9*H+sumDigits (10^b+r)) := by
    rw [hj,add_mul,one_mul]
    omega
  rw [hleft,add_assoc (p*_) w.2]
  exact ht.add_left _

def appendRun (q t : ℕ) : ℕ := q*10^(t+1) + (10^t-1)

lemma run_size {q l : ℕ} (t : ℕ) (hq : q < 10^l) :
    appendRun q t < 10^(l + (t+1)) := by
  have h : 10^t-1 < 10^(t+1) := by
    rw [pow_succ]
    have : 0 < 10^t := by positivity
    omega
  unfold appendRun
  rw [pow_add _ l]
  calc
    _ < (q+1)*10^(t+1) := by rw [add_mul,one_mul]; omega
    _ ≤ _ := Nat.mul_le_mul_right _ hq

lemma run_digits {q H t : ℕ} (ht : t ≤ H) (hq : sumDigits q = 9*(H-t)) :
    sumDigits (appendRun q t) = 9*H ∧ sumDigits (appendRun q t+1)+9*t = 9*H+1 := by
  have hpos : 0 < 10^t := by positivity
  have hlt : 10^t < 10^(t+1) := by rw [pow_succ]; omega
  unfold appendRun
  rw [add_assoc, Nat.sub_add_cancel hpos, join _ _ _ hlt, unit_digit,
    join _ _ (t+1) (by omega), repunit]
  omega

def bump (b t : ℕ) (w : ℕ × ℕ) : ℕ × ℕ :=
  ((10^t-1)*10^b+w.1, (10^t-1)*10^b+w.2)

lemma bump_ok {n b t : ℕ} {w : ℕ × ℕ}
    (hw : w.1 < 10^b ∧ n.gcd 9 ∣ w.1 ∧ n.gcd 9 ∣ w.2) :
    (bump b t w).1 < 10^(b+t+1) ∧ n.gcd 9 ∣ (bump b t w).1 ∧
        n.gcd 9 ∣ (bump b t w).2 := by
  have h0 : n.gcd 9 ∣ 10^t-1 :=
    divisible_of_digits (by rw [repunit]; exact dvd_mul_of_dvd_left (Nat.gcd_dvd_right _ _) _)
  have h1 := dvd_mul_of_dvd_left h0 (10^b)
  refine ⟨?_,dvd_add h1 hw.2.1,dvd_add h1 hw.2.2⟩
  change (10^t-1)*10^b+w.1 < 10^(b+t+1)
  rw [show b+t+1 = t+1+b by omega,pow_add]
  calc
    _ < (10^t-1 + 1)*10^b := by rw [add_mul,one_mul]; omega
    _ ≤ _ := by
      apply Nat.mul_le_mul_right
      rw [pow_succ]
      have : 0 < 10^t := by positivity
      omega

lemma bump_return {n b t q : ℕ} {w : ℕ × ℕ}
    (h : Meets n (b+t+1) q (bump b t w)) : Meets n b (appendRun q t) w := by
  have he : (appendRun q t)*10^b = q*10^(b+t+1)+(10^t-1)*10^b := by
    unfold appendRun
    rw [add_mul,mul_assoc,←pow_add,show t+1+b = b+t+1 by omega]
  unfold Meets
  rw [he,add_assoc (q*_) _ w.1,add_assoc (q*_) _ w.2]
  exact h

end DigitOrbit


namespace DigitOrbit
open OeisA100800 Function

theorem cover {n : ℕ} (hn : 0 < n) (s H b : ℕ) (S : Finset (ℕ × ℕ))
    (hc : S.card ≤ cap n s) (hH : n*s < H) (hb : 9*(H+b) < 10^b)
    (hw : ∀ w ∈ S, w.1 < 10^b ∧ n.gcd 9 ∣ w.1 ∧ n.gcd 9 ∣ w.2) :
    ∃ p : ℕ, sumDigits p = 9*H ∧ p < 10^(H+s) ∧ ∀ w ∈ S, Meets n b p w := by
  induction s generalizing H b S with
  | zero =>
    rw [cap_zero] at hc
    rw [Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hc)]
    have hpos : 0 < 10^H := by positivity
    exact ⟨10^H-1,repunit H,by rw [Nat.add_zero]; omega,by simp⟩
  | succ s ih =>
    rw [Nat.mul_succ] at hH
    have he : ∀ w : ℕ × ℕ, ∃ t : Fin n, ∀ p, w ∈ S →
        sumDigits p = 9*H → sumDigits (p+1)+9*t.val = 9*H+1 → Meets n b p w := by
      intro w
      by_cases h : w ∈ S
      · obtain ⟨t,ht⟩ := offer hn (by omega) hb w (hw w h)
        exact ⟨t,fun p _ => ht p⟩
      exact ⟨⟨0,hn⟩,fun _ h' => (h h').elim⟩
    choose color hcolor using he
    obtain ⟨t,hcut⟩ := cut hn S color hc
    let R := S.filter (fun w => color w ≠ t)
    have hc' : (R.image (bump b t.val)).card ≤ cap n s :=
      Finset.card_image_le.trans hcut
    have hh' : n*s < H-t.val := by omega
    have hb' : 9*(H-t.val+(b+t.val+1)) < 10^(b+t.val+1) := by
      have hk : 10^(b+1) ≤ 10^(b+t.val+1) :=
        Nat.pow_le_pow_right (by decide) (by omega)
      rw [pow_succ] at hk
      omega
    have hw' : ∀ v ∈ R.image (bump b t.val), v.1 < 10^(b+t.val+1) ∧
        n.gcd 9 ∣ v.1 ∧ n.gcd 9 ∣ v.2 := by
      intro v hv
      obtain ⟨w,hwR,rfl⟩ := Finset.mem_image.mp hv
      exact bump_ok (hw w (Finset.mem_filter.mp hwR).1)
    obtain ⟨q,hq,hq',hrest⟩ := ih _ _ _ hc' hh' hb' hw'
    have hd := run_digits (t:=t.val) (H:=H) (by omega) hq
    refine ⟨appendRun q t.val,hd.1,?_,?_⟩
    · rw [show H+s.succ = (H-t.val+s)+(t.val+1) by omega]
      exact run_size _ hq'
    intro w hwS
    by_cases hwc : color w = t
    · have h := hcolor w (appendRun q t.val) hwS
      rw [hwc] at h
      exact h hd.1 hd.2
    exact bump_return (hrest _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hwS,hwc⟩)))

end DigitOrbit


namespace DigitOrbit
open OeisA100800 Function Finset

lemma grows (n i : ℕ) (hn : 0 < n) : n+i ≤ f^[i] n := by
  induction i with
  | zero => simp
  | succ i hi =>
    have h := pos (f^[i] n) (by omega)
    rw [iterate_succ_apply', f]
    omega

lemma preserved (n i : ℕ) : n.gcd 9 ∣ f^[i] n := by
  induction i with
  | zero => exact Nat.gcd_dvd_left _ _
  | succ i hi =>
    rw [iterate_succ_apply', f]
    exact dvd_add hi (digits_of_divisible hi)

/-- First entry into the interval starting at P. -/
lemma entrance {n P k : ℕ} (hn : 0 < n) (hP : n < P) (hu : P ≤ 10^k) :
    ∃ i x : ℕ, 0 < i ∧ f^[i] n = P+x ∧ x < 9*k := by
  have hex : ∃ i, P ≤ f^[i] n := ⟨P, (Nat.le_add_left _ _).trans (grows _ _ hn)⟩
  let j := Nat.find hex
  have hj : P ≤ f^[j] n := Nat.find_spec hex
  have hj0 : j ≠ 0 := by
    intro h
    rw [h, iterate_zero_apply] at hj
    omega
  have hlt : f^[j-1] n < P :=
    Nat.lt_of_not_ge (Nat.find_min hex (show j-1 < j by omega))
  have hs := bound _ k (hlt.trans_le hu)
  have hstep : f^[j] n = f^[j-1] n + sumDigits (f^[j-1] n) := by
    simpa only [Nat.succ_eq_add_one, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hj0), f] using
      (iterate_succ_apply' f (j-1) n)
  exact ⟨j, f^[j] n-P, by omega, by omega, by omega⟩

lemma target {n P : ℕ} (hn : 0 < n) (hd : n.gcd 9 ∣ P) :
    ∃ y < n, n.gcd 9 ∣ y ∧ n ∣ P+y := by
  let y := (n-P%n)%n
  have hy : n ∣ P+y := by
    rw [← Nat.modEq_zero_iff_dvd]
    calc
      P+y ≡ P%n+(n-P%n) [MOD n] :=
        (Nat.mod_modEq _ _).symm.add (Nat.mod_modEq _ _)
      _ = n := Nat.add_sub_of_le (Nat.mod_lt _ hn).le
      _ ≡ 0 [MOD n] := Nat.modEq_zero_iff_dvd.mpr (dvd_refl _)
  exact ⟨y,Nat.mod_lt _ hn,(Nat.dvd_add_right hd).mp
    ((Nat.gcd_dvd_left n 9).trans hy),hy⟩

theorem returns (n : ℕ) (hn : 0 < n) : ∃ k, n ∣ f^[k+1] n := by
  obtain ⟨s,hc,hb,hbig⟩ := capacity n hn
  let H := n*s+1
  change 27*n*H ≤ cap n s at hc
  change 27*H < 10^H at hb
  change n < 10^H at hbig
  let S := ((range (27*H)) ×ˢ (range n)).filter
    (fun w => n.gcd 9 ∣ w.1 ∧ n.gcd 9 ∣ w.2)
  have hsize : S.card ≤ cap n s := by
    apply le_trans (card_filter_le _ _)
    rw [card_product, card_range, card_range]
    simpa only [show 27*H*n = 27*n*H by ring] using hc
  have hw : ∀ w ∈ S, w.1 < 10^H ∧ n.gcd 9 ∣ w.1 ∧ n.gcd 9 ∣ w.2 := by
    intro w hwS
    obtain ⟨hm,hd⟩ := mem_filter.mp hwS
    exact ⟨(mem_range.mp (mem_product.mp hm).1).trans hb,hd⟩
  obtain ⟨p,hp,hu,hcover⟩ := cover hn s H H S hsize (Nat.lt_succ_self _) (by omega) hw
  have hp0 : 0 < p := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h, show sumDigits 0 = 0 by decide] at hp
    unfold H at hp
    omega
  let P := p*10^H
  have hd : n.gcd 9 ∣ P := dvd_mul_of_dvd_left
    (divisible_of_digits (by rw [hp]; exact dvd_mul_of_dvd_left (Nat.gcd_dvd_right _ _) _)) _
  have hP : n < P := hbig.trans_le (Nat.le_mul_of_pos_left _ hp0)
  have hPu : P ≤ 10^(H+s+H) := by
    rw [pow_add _ (H+s)]
    exact Nat.mul_le_mul_right _ hu.le
  obtain ⟨i,x,hi,he,hx⟩ := entrance hn hP hPu
  have hdx : n.gcd 9 ∣ x := (Nat.dvd_add_right hd).mp (he ▸ preserved n i)
  obtain ⟨y,hy,hdy,hyt⟩ := target hn hd
  have hs : s ≤ H := (Nat.le_mul_of_pos_left _ hn).trans (Nat.le_succ _)
  have hwS : (x,y) ∈ S :=
    mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr (by dsimp; omega),mem_range.mpr hy⟩,hdx,hdy⟩
  obtain ⟨j,hj⟩ := hcover _ hwS
  change f^[j] (P+x) ≡ P+y [MOD n] at hj
  refine ⟨j+i-1, ?_⟩
  rw [show j+i-1+1 = j+i by omega, iterate_add_apply,he]
  exact (hj.dvd_iff (dvd_refl n)).mpr hyt

end DigitOrbit

namespace OpenProblemsAttempt
open OeisA100800 Function

theorem solution : ∀ n : ℕ, n ≠ 0 → a n ≠ 0 := by
  intro n h
  have hn := Nat.pos_of_ne_zero h
  rw [a,dif_pos (DigitOrbit.returns n hn)]
  apply Nat.ne_of_gt
  exact lt_of_lt_of_le (Nat.add_pos_left hn _) (DigitOrbit.grows _ _ hn)

end OpenProblemsAttempt

