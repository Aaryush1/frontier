import FormalConjectures.OEIS.«92243»

open OeisA92243

namespace OpenProblemsAttempt
noncomputable section

/- Bit i represents the integer i. We sieve through the last prime needed,
then compare neighboring gaps at every prime simultaneously. The radius
160 and the endpoint are certified by census, so neither relies on a
prior estimate of prime gaps or a supplied table of primes. -/
set_option maxHeartbeats 0

def ones (k : Nat) := (1 <<< k : Nat) - 1
def rep (n p : Nat) := ones (p * (n/p+1)) / ones p

-- Step k examines k+1. Start at twice the divisor to retain the divisor itself.
noncomputable def sieve (n : Nat) : Nat → Nat
  | 0 => 0
  | k+1 =>
    let s := sieve n k
    let p := k+2
    if (s >>> p) &&& 1 == 1 then s else s ||| (rep n p <<< (2*p))

def primes (n k : Nat) :=
  let w := ones (n+1) ^^^ 3
  w &&& (w ^^^ sieve n k)

-- Split the bits into 32 residue classes to count them without a long loop.
noncomputable def tally (n x : Nat) : Nat → Nat
  | 0 => 0
  | i+1 => tally n x i + (((x >>> i) &&& rep n 32) % ones 32)

def pop (n x : Nat) := tally n (x &&& ones n) 32

structure Scan where
  seen : Nat
  up : Nat
  down : Nat

-- At radius k the shifted masks indicate contact on the left or right.
-- XOR excludes ties, and seen prevents a second contribution.
noncomputable def scan (x : Nat) : Nat → Scan
  | 0 => ⟨0,0,0⟩
  | k+1 =>
    let s := scan x k
    let l := x <<< (k+1)
    let r := x >>> (k+1)
    let fresh := (l ^^^ r) &&& x &&& (x ^^^ s.seen)
    ⟨s.seen ||| l ||| r, s.up ||| (fresh &&& l), s.down ||| (fresh &&& r)⟩

def bound := 3666581
def bits := primes bound 1914
def result := scan bits 160
theorem ones_eq (k : Nat) : ones k = 2^k - 1 := by
  simp [ones, Nat.shiftLeft_eq]

theorem ones_bit (k i : Nat) : (ones k).testBit i = decide (i < k) := by
  rw [ones_eq, Nat.testBit_two_pow_sub_one]

-- The quotient gives a periodic mask, with a one every p bits.
noncomputable def periodic (p : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => 2^p * periodic p k + 1

theorem periodic_mul (p k : Nat) :
    periodic p k * ones p + 1 = 2^(p*k) := by
  induction k with
  | zero => simp [periodic]
  | succ k ih =>
    rw [periodic, Nat.add_mul, Nat.mul_assoc, Nat.one_mul, Nat.add_assoc,
        show ones p + 1 = 2^p by rw [ones_eq, Nat.sub_add_cancel (Nat.two_pow_pos p)],
        ← Nat.mul_succ, Nat.succ_eq_add_one, ih, Nat.mul_succ, Nat.add_comm (p*k), Nat.pow_add]

theorem periodic_bit (p k i : Nat) (hp : 0 < p) (hi : i < p*k) :
    (periodic p k).testBit i = true ↔ p ∣ i := by
  induction k generalizing i with
  | zero => simp at hi
  | succ k ih =>
    rw [periodic, Nat.testBit_two_pow_mul_add _ (Nat.one_lt_two_pow (by omega))]
    split
    · rw [show (1:Nat) = 2^0 from rfl, Nat.testBit_two_pow, decide_eq_true_eq]
      constructor
      · rintro rfl; exact Nat.dvd_zero _
      · intro hd
        by_cases h : i = 0
        · exact h.symm
        · have := Nat.le_of_dvd (by omega : i > 0) hd; omega
    · rw [Nat.mul_succ] at hi
      rw [ih _ (by omega), Nat.dvd_sub_iff_left (by omega) (Nat.dvd_refl p)]

theorem rep_bit {n p i : Nat} (hp : 0 < p) (hi : i ≤ n) :
    (rep n p).testBit i = true ↔ p ∣ i := by
  have e : rep n p = periodic p (n/p+1) := by
    apply Nat.div_eq_of_eq_mul_left
    · rw [ones_eq]; have := Nat.one_lt_two_pow (show p ≠ 0 by omega); omega
    · rw [ones_eq, ← periodic_mul, Nat.add_sub_cancel]
  rw [e, periodic_bit _ _ _ hp (Nat.lt_of_le_of_lt hi (Nat.lt_mul_div_succ n hp))]

theorem mark_bit {n p i : Nat} (hp : 0 < p) (hi : i ≤ n) :
    (rep n p <<< (2*p)).testBit i = true ↔ 2*p ≤ i ∧ p ∣ i := by
  rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq, rep_bit hp (by omega)]
  by_cases h : 2*p ≤ i
  · rw [Nat.dvd_sub_iff_left h (Nat.dvd_mul_left p 2)]
  · simp [h]

theorem low_bit (x p : Nat) : ((x >>> p) &&& 1 == 1) = true ↔ x.testBit p = true := by
  rw [Nat.and_one_is_mod, beq_iff_eq, Nat.mod_two_eq_one_iff_testBit_zero,
      Nat.testBit_shiftRight, Nat.add_zero]

-- Skipping an already marked divisor is safe because its own divisor
-- also divides every multiple we would have marked.
theorem sieve_bit {n k i : Nat} (hk : k+1 ≤ n) (hi : i ≤ n) :
    (sieve n k).testBit i = true ↔
      ∃ d, 2 ≤ d ∧ d ≤ k+1 ∧ 2*d ≤ i ∧ d ∣ i := by
  induction k generalizing i with
  | zero =>
    simp only [sieve, Nat.zero_testBit, Bool.false_eq_true, false_iff]
    rintro ⟨d, hd, h, _⟩; omega
  | succ k ih =>
    rw [sieve]
    simp only [low_bit]
    split
    · rename_i h
      obtain ⟨d, hd, hd', _, hdv⟩ := (ih (by omega) (by omega)).mp h
      rw [ih (by omega) hi]
      constructor
      · rintro ⟨a, ha, ha', h1, h2⟩; exact ⟨a, ha, by omega, h1, h2⟩
      · rintro ⟨a, ha, ha', h1, h2⟩
        by_cases e : a = k+2
        · subst a; exact ⟨d, hd, hd', by omega, Nat.dvd_trans hdv h2⟩
        · exact ⟨a, ha, by omega, h1, h2⟩
    · rw [Nat.testBit_or, Bool.or_eq_true, ih (by omega) hi, mark_bit (by omega) hi]
      constructor
      · rintro (⟨a, ha, ha', h1, h2⟩ | ⟨h1, h2⟩)
        · exact ⟨a, ha, by omega, h1, h2⟩
        · exact ⟨k+2, by omega, by omega, h1, h2⟩
      · rintro ⟨a, ha, ha', h1, h2⟩
        by_cases e : a = k+2
        · subst a; exact Or.inr ⟨h1, h2⟩
        · exact Or.inl ⟨a, ha, by omega, h1, h2⟩

theorem xor_mask (x y i : Nat) :
    (x &&& (x ^^^ y)).testBit i = true ↔ x.testBit i = true ∧ ¬ y.testBit i = true := by
  rw [Nat.testBit_and, Nat.testBit_xor]
  cases x.testBit i <;> cases y.testBit i <;> decide

theorem window_bit {n i : Nat} (hi : i ≤ n) :
    (ones (n+1) ^^^ 3).testBit i = true ↔ 2 ≤ i := by
  rw [Nat.testBit_xor, ones_bit, show (3:Nat) = ones 2 by decide, ones_bit]
  simp [show i < n+1 by omega]
  omega

-- A prime looks left and right at equal radii. Only its first
-- contact contributes, and simultaneous contact contributes neither way.
theorem scan_spec {x i a b : Nat} (hx : x.testBit i = true)
    (ha : 0 < a) (hb : 0 < b)
    (hl : ∀ d, 0 < d → d ≤ a → ((x <<< d).testBit i = true ↔ d = a))
    (hr : ∀ d, 0 < d → d ≤ b → ((x >>> d).testBit i = true ↔ d = b))
    (k : Nat) :
    ((scan x k).seen.testBit i = true ↔ a ≤ k ∨ b ≤ k) ∧
    ((scan x k).up.testBit i = true ↔ a ≤ k ∧ a < b) ∧
    ((scan x k).down.testBit i = true ↔ b ≤ k ∧ b < a) := by
  induction k with
  | zero => simp [scan, Nat.not_le.mpr ha, Nat.not_le.mpr hb]
  | succ k ih =>
    obtain ⟨hs, hu, hd⟩ := ih
    simp only [scan, Nat.testBit_or, Nat.testBit_and, Nat.testBit_xor, hx,
      Bool.or_eq_true, Bool.and_eq_true, hu, hd]
    by_cases h : a ≤ k ∨ b ≤ k
    · rw [hs.mpr h]
      simp
      omega
    · have no : (scan x k).seen.testBit i = false := by
        exact Bool.eq_false_iff.mpr (fun e => h (hs.mp e))
      rw [no]
      have L := hl (k+1) (by omega) (by omega)
      have R := hr (k+1) (by omega) (by omega)
      cases el : (x <<< (k+1)).testBit i <;> cases er : (x >>> (k+1)).testBit i <;>
        simp [el, er] at L R ⊢ <;> omega

-- Each lane retains every 32nd bit. Reduction modulo 2^32 - 1
-- weights each retained bit by one.
def lane (n x i k : Nat) := ((x % 2^k) >>> i) &&& rep n 32

theorem lane_eq (n x i k : Nat) :
    lane n x i k = ((x >>> i) &&& rep n 32) % 2^(k-i) := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [lane, Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_mod_two_pow,
    Bool.and_assoc, show i+j < k ↔ j < k-i by omega]

theorem extend_mod (y j : Nat) :
    y % 2^(j+1) = y % 2^j + (if y.testBit j then 2^j else 0) := by
  rw [Nat.pow_succ, ← Nat.mod_add_div (y % (2^j*2)) (2^j),
    Nat.mod_mul_right_mod, Nat.mod_mul_right_div_self, Nat.testBit_eq_decide_div_mod_eq]
  rcases Nat.mod_two_eq_zero_or_one (y / 2^j) with h|h <;> simp [h]

theorem lane_step {n x i k : Nat} (hk : k < n) (hi : i < 32) :
    lane n x i (k+1) = lane n x i k +
      if k % 32 = i ∧ x.testBit k = true then 2^(k-i) else 0 := by
  rw [lane_eq, lane_eq]
  by_cases h : i ≤ k
  · rw [show k+1-i = k-i+1 by omega, extend_mod, Nat.testBit_and,
        Nat.testBit_shiftRight, Nat.add_sub_of_le h]
    simp only [Bool.and_eq_true, rep_bit (n:=n) (p:=32) (i:=k-i) (by decide) (by omega), Nat.dvd_iff_mod_eq_zero]
    have e : (k-i)%32 = 0 ↔ k%32 = i := by omega
    simp only [e, and_comm]
  · rw [if_neg (by omega), show k+1-i = k-i by omega, Nat.add_zero]

theorem pow_residue {j : Nat} (h : 32 ∣ j) : 2^j % ones 32 = 1 := by
  obtain ⟨u,rfl⟩ := h
  rw [Nat.pow_mul, Nat.pow_mod, show 2^32 % ones 32 = 1 by decide, Nat.one_pow]
  decide

theorem lane_count {n x i k : Nat} (hk : k ≤ n) (hi : i < 32) (hn : n < ones 32) :
    lane n x i k % ones 32 ≤ k ∧
    (k < n → lane n x i (k+1) % ones 32 = lane n x i k % ones 32 +
      if k % 32 = i ∧ x.testBit k = true then 1 else 0) := by
  have h : lane n x i k % ones 32 ≤ k := by
    induction k with
    | zero => simp [lane_eq, Nat.mod_one]
    | succ k ih =>
      have t := ih (by omega)
      rw [lane_step hk hi]
      split
      · rename_i h
        rw [Nat.add_mod, pow_residue (Nat.dvd_iff_mod_eq_zero.mpr (by omega)),
            Nat.mod_eq_of_lt (by omega)]
        omega
      · simp; omega
  refine ⟨h, fun lt => ?_⟩
  rw [lane_step lt hi]
  split
  · rw [Nat.add_mod, pow_residue (Nat.dvd_iff_mod_eq_zero.mpr (by omega)),
        Nat.mod_eq_of_lt (by omega)]
  · simp

theorem tally_step {n x k j : Nat} (hk : k < n) (hj : j ≤ 32) (hn : n < ones 32) :
    tally n (x % 2^(k+1)) j = tally n (x % 2^k) j +
      if k % 32 < j ∧ x.testBit k = true then 1 else 0 := by
  induction j with
  | zero => simp [tally]
  | succ j ih =>
    rw [tally, tally, ih (by omega)]
    have e := (lane_count (x:=x) (i:=j) (Nat.le_of_lt hk) (by omega) hn).2 hk
    unfold lane at e
    rw [e]
    grind

theorem pop_step {n x k : Nat} (hk : k < n) (hn : n < ones 32) :
    tally n (x % 2^(k+1)) 32 = tally n (x % 2^k) 32 +
      if x.testBit k then 1 else 0 := by
  rw [tally_step hk (Nat.le_refl _) hn]
  simp [Nat.mod_lt k (show 0 < 32 by decide)]

theorem tally_zero (n j : Nat) : tally n 0 j = 0 := by
  induction j with
  | zero => rfl
  | succ j ih => simp [tally, ih]

theorem scan_empty {x i : Nat} (h : x.testBit i = false) (k : Nat) :
    (scan x k).up.testBit i = false ∧ (scan x k).down.testBit i = false := by
  induction k with
  | zero => simp [scan]
  | succ k ih => simp [scan, h, ih.1, ih.2]

open Finset

theorem pop_range {n : ℕ} (hn : n < ones 32) (x : ℕ) :
    pop n x = ∑ i ∈ range n, if x.testBit i then 1 else 0 := by
  have aux (k : ℕ) (hk : k ≤ n) :
      tally n (x % 2^k) 32 = ∑ i ∈ range k, if x.testBit i then 1 else 0 := by
    induction k with
    | zero => simp [Nat.mod_one, tally_zero]
    | succ k ih =>
      rw [pop_step hk hn, ih (by omega), sum_range_succ]
  rw [pop, ones_eq, Nat.and_two_pow_sub_one_eq_mod]
  exact aux n le_rfl

theorem bits_prime {i : ℕ} (hi : i ≤ bound) : bits.testBit i = true ↔ i.Prime := by
  rw [bits, primes, xor_mask, window_bit hi, sieve_bit (by decide) hi]
  constructor
  · rintro ⟨h, h'⟩
    by_contra hn
    have hs := Nat.minFac_sq_le_self (show 0 < i by omega) hn
    have hm := (Nat.minFac_prime (show i ≠ 1 by omega)).two_le
    have hl : i.minFac ≤ 1915 := by
      by_contra! big
      have hsq := Nat.mul_le_mul (show 1916 ≤ i.minFac by omega)
        (show 1916 ≤ i.minFac by omega)
      rw [sq] at hs
      unfold bound at hi
      omega
    have hd : 2 * i.minFac ≤ i := by
      rw [sq] at hs
      exact (Nat.mul_le_mul_right _ hm).trans hs
    exact h' ⟨i.minFac, hm, hl, hd, Nat.minFac_dvd _⟩
  · intro h
    refine ⟨h.two_le, ?_⟩
    rintro ⟨d, hd, _, h2, dv⟩
    have := (Nat.dvd_prime_two_le h hd).mp dv
    omega

-- Centers omit the first prime (2) and the final prime (bound).
def trimEnds (x : ℕ) := x &&& (ones bound ^^^ 7)

-- All closed computation is checked together, so the kernel can share the sieve.
set_option maxRecDepth 65536 in
theorem census :
    pop bound bits = 261150 ∧ bits.testBit bound = true ∧
    bits &&& result.seen = bits ∧
    pop bound (trimEnds result.up) = 126044 ∧
    pop bound (trimEnds result.down) = 126043 := by
  decide +kernel

noncomputable def p := Nat.nth Nat.Prime

theorem increasing : StrictMono p :=
  Nat.nth_strictMono Nat.infinite_setOfPred_prime

theorem prime_p (k : ℕ) : (p k).Prime :=
  Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime k

theorem end_prime : p 261150 = bound := by
  have hc : Nat.count Nat.Prime bound = 261150 := by
    rw [Nat.count_eq_card_filter_range, ← census.1, pop_range (by decide),
      sum_boole, Nat.cast_id]
    apply congrArg Finset.card
    exact filter_congr (fun i hi => (bits_prime (mem_range.mp hi).le).symm)
  rw [← hc, p, Nat.nth_count ((bits_prime le_rfl).mp census.2.1)]

theorem adjacent {j y : ℕ} (hy : y.Prime) (lt : y < p (j+1)) : y ≤ p j :=
  Nat.le_nth_of_lt_nth_succ (p := Nat.Prime) lt hy

theorem first_left (j : ℕ) (hj : p (j+1) ≤ bound) (d : ℕ)
    (hd : 0 < d) (le : d ≤ p (j+1) - p j) :
    (bits <<< d).testBit (p (j+1)) = true ↔ d = p (j+1) - p j := by
  have lt : p j < p (j+1) := increasing (Nat.lt_succ_self j)
  rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq, bits_prime (by omega)]
  constructor
  · rintro ⟨_, h⟩
    have := adjacent (j:=j) h (by omega)
    omega
  · intro e
    exact ⟨by omega, by rw [show p (j+1) - d = p j by omega]; exact prime_p j⟩

theorem first_right (j : ℕ) (hj : p (j+1) ≤ bound) (d : ℕ)
    (hd : 0 < d) (le : d ≤ p (j+1) - p j) :
    (bits >>> d).testBit (p j) = true ↔ d = p (j+1) - p j := by
  have lt : p j < p (j+1) := increasing (Nat.lt_succ_self j)
  rw [Nat.testBit_shiftRight, bits_prime (by omega)]
  constructor
  · intro h
    by_contra ne
    have := adjacent (j:=j) h (by omega)
    omega
  · intro e
    rw [show d + p j = p (j+1) by omega]
    exact prime_p _

def point (x i : ℕ) : ℤ := if x.testBit i then 1 else 0

theorem point_sum (x : ℕ) :
    ∑ i ∈ range bound, point x i = (pop bound x : ℤ) := by
  rw [pop_range (by decide), Nat.cast_sum]
  apply sum_congr rfl
  intro i _
  simp [point, apply_ite]

theorem point_trimEnds {i : ℕ} (hi : i < bound) (h : 3 ≤ i) (x : ℕ) :
    point (trimEnds x) i = point x i := by
  unfold point trimEnds
  rw [Nat.testBit_and, Nat.testBit_xor, ones_bit, show (7 : ℕ) = ones 3 by decide, ones_bit]
  simp [hi, Nat.not_lt.mpr h]

set_option maxRecDepth 65536 in
theorem point_outside {i : ℕ} (hi : i < bound) (h : ¬(3 ≤ i ∧ i.Prime)) :
    point (trimEnds result.up) i - point (trimEnds result.down) i = 0 := by
  by_cases h3 : 3 ≤ i
  · have hx := Bool.eq_false_iff.mpr (fun e => h ⟨h3, (bits_prime hi.le).mp e⟩)
    obtain ⟨hu, hd⟩ := scan_empty hx 160
    rw [point_trimEnds hi h3, point_trimEnds hi h3]
    simp [point, result, hu, hd]
  · unfold point trimEnds
    simp only [Nat.testBit_and, Nat.testBit_xor, ones_bit,
      show (7 : ℕ) = ones 3 by decide]
    simp [hi, Nat.lt_of_not_ge h3]

theorem signed_comparison {u v : ℕ} {a b : ℕ} {i : ℕ}
    (hu : u.testBit i = true ↔ a < b) (hv : v.testBit i = true ↔ b < a) :
    ((b : ℤ) - a).sign = point u i - point v i := by
  unfold point
  rcases lt_trichotomy a b with l | e | g
  · rw [Int.sign_eq_one_of_pos (by omega), if_pos (hu.mpr l),
        if_neg (fun t => (not_lt_of_ge l.le) (hv.mp t))]
    rfl
  · subst b
    simp [hu, hv]
  · rw [Int.sign_eq_neg_one_of_neg (by omega), if_pos (hv.mpr g),
        if_neg (fun t => (not_lt_of_ge g.le) (hu.mp t))]
    rfl

theorem at_center (j : ℕ) (hj : j+2 ≤ 261150) :
    ((OeisA92243.primeGap (j+2) : ℤ) - OeisA92243.primeGap (j+1)).sign =
      point (trimEnds result.up) (p (j+1)) - point (trimEnds result.down) (p (j+1)) := by
  have lt : p j < p (j+1) := increasing (Nat.lt_succ_self j)
  have rt : p (j+1) < p (j+2) := increasing (Nat.lt_succ_self (j+1))
  have last : p (j+2) ≤ bound := (increasing.monotone hj).trans_eq end_prime
  have mid := rt.trans_le last
  have start : 3 ≤ p (j+1) := by
    have e : p 1 = 3 := Nat.nth_prime_one_eq_three
    exact e.ge.trans (increasing.monotone (by omega))
  have hx := (bits_prime mid.le).mpr (prime_p _)
  have hs : result.seen.testBit (p (j+1)) = true := by
    have e := congrArg (fun x : ℕ => x.testBit (p (j+1))) census.2.2.1
    simpa only [Nat.testBit_and, hx, Bool.true_and] using e
  obtain ⟨seen, up, down⟩ := scan_spec hx (Nat.sub_pos_of_lt lt) (Nat.sub_pos_of_lt rt)
    (first_left j mid.le) (first_right (j+1) last) 160
  have cover := seen.mp hs
  rw [point_trimEnds mid start, point_trimEnds mid start]
  change ((↑(p (j+2) - p (j+1)) : ℤ) - ↑(p (j+1) - p j)).sign = _
  apply signed_comparison
  · rw [result, up]; omega
  · rw [result, down]; omega

-- Send comparison k to its center, the prime at zero-based index k-1.
theorem score : a 261150 = 1 := by
  let centers := (range bound).filter (fun i => 3 ≤ i ∧ i.Prime)
  let weight := fun i => point (trimEnds result.up) i - point (trimEnds result.down) i
  have total : ∑ i ∈ centers, weight i = 1 := by
    have extend : ∑ i ∈ centers, weight i = ∑ i ∈ range bound, weight i := by
      apply sum_subset (filter_subset _ _)
      intro i hi hn
      exact point_outside (mem_range.mp hi) (fun h => hn (mem_filter.mpr ⟨hi,h⟩))
    rw [extend]
    unfold weight
    rw [sum_sub_distrib, point_sum, point_sum, census.2.2.2.1, census.2.2.2.2]
    decide
  rw [a, if_neg (by decide), ← total]
  apply sum_bij (fun k _ => p (k-1))
  · intro k hk
    obtain ⟨lo, hi⟩ := mem_Icc.mp hk
    refine mem_filter.mpr ⟨mem_range.mpr ?_, ?_, prime_p _⟩
    · exact (increasing (show k-1 < 261150 by omega)).trans_eq end_prime
    · have e : p 1 = 3 := Nat.nth_prime_one_eq_three
      exact e.ge.trans (increasing.monotone (by omega))
  · intro k hk l hl e
    have := increasing.injective e
    have := mem_Icc.mp hk
    have := mem_Icc.mp hl
    omega
  · intro i hi
    obtain ⟨h, lo, hp⟩ := mem_filter.mp hi
    let j := Nat.count Nat.Prime i
    have e : p j = i := Nat.nth_count hp
    have lower : 1 ≤ j := increasing.le_iff_le.mp (by
      rw [e, show p 1 = 3 from Nat.nth_prime_one_eq_three]; exact lo)
    have upper : j < 261150 := increasing.lt_iff_lt.mp (by
      rw [e, end_prime]; exact mem_range.mp h)
    exact ⟨j+1, mem_Icc.mpr ⟨by omega, by omega⟩, e⟩
  · intro k hk
    obtain ⟨lo, hi⟩ := mem_Icc.mp hk
    obtain ⟨j, rfl⟩ : ∃ j, k = j+2 := ⟨k-2, by omega⟩
    exact at_center j hi

theorem solution : ∃ n > 250000, a n > 0 := by
  exact ⟨261150, by decide, by rw [score]; decide⟩

end
end OpenProblemsAttempt
