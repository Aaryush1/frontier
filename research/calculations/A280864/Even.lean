import FormalConjectures.OEIS.«280864»

/-! Existence of the cup-of-coffee sequence. -/

namespace Coffee

open OeisA280864

/-- A sufficiently large prime times the product of the required factors
is eligible and strictly larger than every value in the finite history. -/
private theorem fresh (a : ℕ → ℕ) (n : ℕ) :
    ∃ k, Eligible (a (n-2)) (a (n-1)) k ∧ UnusedBefore a n k := by
  let R := requiredFactors (a (n-2)) (a (n-1))
  let F := forbiddenFactors (a (n-2)) (a (n-1))
  obtain ⟨q, hq, hprime⟩ := Nat.exists_infinite_primes
    (max (F.sup id) ((Finset.range n).sup a) + 1)
  have hr {p : ℕ} (hp : p ∈ R) : p.Prime :=
    (Nat.mem_primeFactors.mp (Finset.mem_sdiff.mp hp).1).1
  have hR : 0 < ∏ p ∈ R, p := Finset.prod_pos fun _ hp => (hr hp).pos
  refine ⟨q * ∏ p ∈ R, p, ⟨Nat.mul_pos hprime.pos hR, ?_, ?_⟩, ?_⟩
  · intro p hp
    exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem id hp) q
  · intro p hp hd
    obtain ⟨hprev, hold⟩ := Finset.mem_inter.mp hp
    have hpp := (Nat.mem_primeFactors.mp hprev).1
    rcases hpp.dvd_mul.mp hd with hdq | hdR
    · have he := (Nat.prime_dvd_prime_iff_eq hpp hprime).mp hdq
      have hle : p ≤ F.sup id := Finset.le_sup (f := id) hp
      omega
    · obtain ⟨r, hrR, hpr⟩ := (hpp.prime.dvd_finsetProd_iff id).mp hdR
      have he : p = r := (Nat.prime_dvd_prime_iff_eq hpp (hr hrR)).mp hpr
      exact (Finset.mem_sdiff.mp hrR).2 (he ▸ hold)
  · intro i hi
    have hle : a i ≤ (Finset.range n).sup a := Finset.le_sup (Finset.mem_range.mpr hi)
    exact (lt_of_lt_of_le (by omega : a i < q) (Nat.le_mul_of_pos_right q hR)).ne

private noncomputable def pickNext (n : ℕ) (a : ℕ → ℕ) : ℕ :=
  open Classical in
  if n = 0 then 1 else if n = 1 then 2 else Nat.find (fresh a n)

/-- The value at index n uses only the preceding n values. -/
private noncomputable def stream (n : ℕ) : ℕ :=
  Nat.strongRecOn (motive := fun _ => ℕ) n
    (fun j rec => pickNext j (fun i => if hi : i < j then rec i hi else 0))

private theorem stream_step (n : ℕ) :
    stream n = pickNext n (fun i => if i < n then stream i else 0) := by
  unfold stream
  rw [Nat.strongRecOn_eq]
  simp only [dite_eq_ite]

theorem exists_rule : ∃ a : ℕ → ℕ, FollowsRule a := by
  classical
  refine ⟨stream, ?_, ?_, ?_⟩
  · rw [stream_step]; simp [pickNext]
  · rw [stream_step]; simp [pickNext]
  intro n hn
  let b : ℕ → ℕ := fun i => if i < n then stream i else 0
  have hprev {i : ℕ} (hi : i < n) : b i = stream i := if_pos hi
  have heq (k : ℕ) :
      (Eligible (b (n-2)) (b (n-1)) k ∧ UnusedBefore b n k) ↔
      (Eligible (stream (n-2)) (stream (n-1)) k ∧ UnusedBefore stream n k) := by
    rw [hprev (by omega : n-2 < n), hprev (by omega : n-1 < n)]
    apply and_congr_right
    intro _
    unfold UnusedBefore
    exact forall_congr' fun i => forall_congr' fun hi => by rw [hprev hi]
  have hnext : stream n = Nat.find (fresh b n) := by
    rw [stream_step, pickNext, if_neg (by omega : n ≠ 0), if_neg (by omega : n ≠ 1)]
  have hk := (heq _).mp (Nat.find_spec (fresh b n))
  rw [← hnext] at hk
  refine ⟨hk.1, hk.2, ?_⟩
  intro k he hu
  rw [hnext]
  exact Nat.find_min' (fresh b n) ((heq _).mpr ⟨he, hu⟩)

theorem eventually_gt {a : ℕ → ℕ} (ha : FollowsRule a) (k : ℕ) :
    ∃ N, ∀ n ≥ N, k < a n :=
  Filter.eventually_atTop.mp
    ((followsRule_injective ha).nat_tendsto_atTop.eventually (Filter.eventually_gt_atTop k))

/-- At an index whose term exceeds k, an eligible k must already have occurred. -/
theorem occurs_before {a : ℕ → ℕ} (ha : FollowsRule a) {n k : ℕ} (hn : 2 ≤ n)
    (hlt : k < a n) (he : Eligible (a (n-2)) (a (n-1)) k) :
    ∃ i < n, a i = k := by
  by_contra! h
  exact hlt.not_ge ((ha.2.2 n hn).2.2 k he h)

theorem occurs_of_eligible {a : ℕ → ℕ} (ha : FollowsRule a) (k : ℕ)
    (h : ∀ N, ∃ n ≥ N, Eligible (a (n-2)) (a (n-1)) k) :
    ∃ n, a n = k := by
  obtain ⟨N, hN⟩ := eventually_gt ha k
  obtain ⟨n, hn, he⟩ := h (max 2 N)
  obtain ⟨i, _, hi⟩ := occurs_before ha (by omega : 2 ≤ n) (hN n (by omega)) he
  exact ⟨i, hi⟩

end Coffee
namespace Coffee
open OeisA280864

theorem term_pos {a : ℕ → ℕ} (ha : FollowsRule a) (i : ℕ) : 0 < a i := by
  match i with
  | 0 => rw [ha.1]; decide
  | 1 => rw [ha.2.1]; decide
  | i+2 => exact (ha.2.2 (i+2) (by omega)).1.1

/-- A fresh prime times the radical of the required primes is an allowed option. -/
theorem fresh_product {x y q : ℕ} (hq : q.Prime) (hn : ¬q ∣ y) :
    Eligible x y (q * ∏ p ∈ requiredFactors x y, p) := by
  have hr {p : ℕ} (hp : p ∈ requiredFactors x y) : p.Prime :=
    (Nat.mem_primeFactors.mp (Finset.mem_sdiff.mp hp).1).1
  refine ⟨Nat.mul_pos hq.pos (Finset.prod_pos fun _ hp => (hr hp).pos), ?_, ?_⟩
  · intro p hp
    exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem id hp) q
  · intro p hp hd
    obtain ⟨hprev, hold⟩ := Finset.mem_inter.mp hp
    have hpp := (Nat.mem_primeFactors.mp hprev).1
    rcases hpp.dvd_mul.mp hd with hdq | hdR
    · have he := (Nat.prime_dvd_prime_iff_eq hpp hq).mp hdq
      exact hn (he ▸ (Nat.mem_primeFactors.mp hprev).2.1)
    · obtain ⟨r, hrR, hpr⟩ := (hpp.prime.dvd_finsetProd_iff id).mp hdR
      have he : p = r := (Nat.prime_dvd_prime_iff_eq hpp (hr hrR)).mp hpr
      exact (Finset.mem_sdiff.mp hrR).2 (he ▸ hold)

theorem unused_prime_mul {a : ℕ → ℕ} {n q : ℕ} (hf : ∀ i < n, ¬q ∣ a i)
    (r : ℕ) : UnusedBefore a n (q*r) := by
  intro i hi h
  exact hf i hi (h ▸ dvd_mul_right _ _)

/-- A bounded pool of prime factors would give a uniform bound for all
greedy choices, using one prime outside that pool. -/
theorem unbounded_primes {a : ℕ → ℕ} (ha : FollowsRule a) (B : ℕ) :
    ∃ q > B, q.Prime ∧ ∃ i, q ∣ a i := by
  by_contra! h
  obtain ⟨q, hq, hprime⟩ := Nat.exists_infinite_primes (B+1)
  have hnq : ∀ i, ¬q ∣ a i := h q hq hprime
  obtain ⟨N, hN⟩ := eventually_gt ha (q * ∏ p ∈ Finset.Icc 1 B, p)
  let n := max 2 N
  have hs : requiredFactors (a (n-2)) (a (n-1)) ⊆ Finset.Icc 1 B := by
    intro p hp
    obtain ⟨hpr,hd,-⟩ := Nat.mem_primeFactors.mp (Finset.mem_sdiff.mp hp).1
    exact Finset.mem_Icc.mpr ⟨hpr.pos, le_of_not_gt (fun hgt => h p hgt hpr _ hd)⟩
  have he := (ha.2.2 n (le_max_left _ _)).2.2 _ (fresh_product hprime (hnq _))
    (unused_prime_mul (fun i _ => hnq i) _)
  apply (hN n (le_max_right _ _)).not_ge
  refine he.trans (Nat.mul_le_mul_left _ ?_)
  exact Finset.prod_le_prod_of_subset_of_one_le hs (fun _ _ => Nat.zero_le _)
    (fun i hi _ => (Finset.mem_Icc.mp hi).1)

theorem new_prime {a : ℕ → ℕ} (ha : FollowsRule a) (B N : ℕ) :
    ∃ n ≥ N, ∃ q > B, q.Prime ∧ q ∣ a n ∧ ∀ i < n, ¬q ∣ a i := by
  obtain ⟨q, hq, hpr, hx⟩ := unbounded_primes ha (max B ((Finset.range N).sup a))
  refine ⟨Nat.find hx, ?_, q, by omega, hpr, Nat.find_spec hx, fun i hi => Nat.find_min hx hi⟩
  by_contra! hlt
  have hle := Nat.le_of_dvd (term_pos ha _) (Nat.find_spec hx)
  have hle' : a (Nat.find hx) ≤ (Finset.range N).sup a :=
    Finset.le_sup (Finset.mem_range.mpr hlt)
  omega

/-- A new prime is the only prime whose run begins at its first appearance. -/
theorem required_after_new {a : ℕ → ℕ} (ha : FollowsRule a) {n q : ℕ} (hn : 2 ≤ n)
    (hpr : q.Prime) (hd : q ∣ a n) (hf : ∀ i < n, ¬q ∣ a i) :
    requiredFactors (a (n-1)) (a n) = {q} := by
  let R := requiredFactors (a (n-2)) (a (n-1))
  have hprev : q ∉ (a (n-1)).primeFactors := by
    intro hp
    exact hf _ (by omega) (Nat.mem_primeFactors.mp hp).2.1
  have hnew : q ∈ (a n).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hpr, hd, (term_pos ha _).ne'⟩
  have hs : insert q R ⊆ (a n).primeFactors := by
    intro p hp
    rcases Finset.mem_insert.mp hp with h | h
    · exact h ▸ hnew
    exact Nat.mem_primeFactors.mpr
      ⟨(Nat.mem_primeFactors.mp (Finset.mem_sdiff.mp h).1).1,
        (ha.2.2 n hn).1.2.1 p h, (term_pos ha _).ne'⟩
  have hg : a n ≤ q * ∏ p ∈ R, p := (ha.2.2 n hn).2.2 _
    (fresh_product hpr (hf _ (by omega))) (unused_prime_mul hf _)
  have hprod := (Finset.prod_dvd_prod_of_subset _ _ id hs).trans (Nat.prod_primeFactors_dvd _)
  rw [Finset.prod_insert (by exact fun h => hprev (Finset.mem_sdiff.mp h).1)] at hprod
  have he : a n = q * ∏ p ∈ R, p := le_antisymm hg (Nat.le_of_dvd (term_pos ha _) hprod)
  ext p
  rw [requiredFactors, Finset.mem_sdiff, Finset.mem_singleton]
  constructor
  · rintro ⟨hp,hp'⟩
    obtain ⟨hprime,hpd,-⟩ := Nat.mem_primeFactors.mp hp
    rw [he] at hpd
    rcases hprime.dvd_mul.mp hpd with hpq | hpR
    · exact (Nat.prime_dvd_prime_iff_eq hprime hpr).mp hpq
    obtain ⟨r, hr, hdr⟩ := (hprime.prime.dvd_finsetProd_iff id).mp hpR
    have hrr := (Finset.mem_sdiff.mp hr).1
    have her : p = r := (Nat.prime_dvd_prime_iff_eq hprime (Nat.mem_primeFactors.mp hrr).1).mp hdr
    exact (hp' (her.symm ▸ hrr)).elim
  · rintro rfl
    exact ⟨hnew, hprev⟩

/-- The first appearance of q is followed by q itself when it is unused.
Otherwise it is followed by its smallest larger multiple. -/
theorem after_new {a : ℕ → ℕ} (ha : FollowsRule a) {n q : ℕ} (hn : 2 ≤ n)
    (hpr : q.Prime) (hd : q ∣ a n) (hf : ∀ i < n, ¬q ∣ a i) :
    (a n = q ∧ a (n+1) = 2*q) ∨ (a n ≠ q ∧ a (n+1) = q) := by
  have hR := required_after_new ha hn hpr hd hf
  have hg := ha.2.2 (n+1) (by omega)
  unfold GreedyAt at hg
  rw [show n+1-2 = n-1 by omega, Nat.add_sub_cancel] at hg
  have hdn : q ∣ a (n+1) := hg.1.2.1 q (by simp [hR])
  have hnf : q ∉ forbiddenFactors (a (n-1)) (a n) := by
    intro hq
    exact hf _ (by omega) (Nat.mem_primeFactors.mp (Finset.mem_inter.mp hq).2).2.1
  have hreq (k : ℕ) (hk : q ∣ k) : ∀ p ∈ requiredFactors (a (n-1)) (a n), p ∣ k := by
    simpa only [hR, Finset.mem_singleton, forall_eq] using hk
  have hun (k : ℕ) (hk : q ∣ k) (hne : a n ≠ k) : UnusedBefore a (n+1) k := by
    intro i hi he
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h | rfl
    · exact hf _ h (he.symm ▸ hk)
    exact hne he
  by_cases he : a n = q
  · refine Or.inl ⟨he, ?_⟩
    have hq : 0 < q := hpr.pos
    have he2 : Eligible (a (n-1)) (a n) (2*q) := by
      refine ⟨by omega, hreq _ (dvd_mul_left _ _), ?_⟩
      intro p hp _
      have hp' := (Finset.mem_inter.mp hp).1
      rw [he, hpr.primeFactors, Finset.mem_singleton] at hp'
      exact hnf (hp' ▸ hp)
    refine le_antisymm (hg.2.2 _ he2 (hun _ (dvd_mul_left _ _) (by omega))) ?_
    by_contra! hlt
    have heq := Nat.eq_of_dvd_of_lt_two_mul hg.1.1.ne' hdn hlt
    exact hg.2.1 n (by omega) (he.trans heq.symm)
  · refine Or.inr ⟨he, ?_⟩
    have heq : Eligible (a (n-1)) (a n) q := by
      refine ⟨hpr.pos, hreq _ (dvd_refl _), ?_⟩
      intro p hp hpq
      have hpp := (Nat.mem_primeFactors.mp (Finset.mem_inter.mp hp).1).1
      have hp' := (Nat.prime_dvd_prime_iff_eq hpp hpr).mp hpq
      exact hnf (hp' ▸ hp)
    exact le_antisymm (hg.2.2 _ heq (hun _ (dvd_refl _) he)) (Nat.le_of_dvd hg.1.1 hdn)

/-- If q has just ended its first run, all smaller positive even numbers
are eligible. When the run ends at q, odd numbers work too. -/
theorem eligible_after_new {a : ℕ → ℕ} (ha : FollowsRule a) {n q k : ℕ} (hn : 2 ≤ n)
    (hpr : q.Prime) (hd : q ∣ a n) (hf : ∀ i < n, ¬q ∣ a i)
    (hk : 0 < k) (hkq : k < q) (he : 2 ∣ k ∨ a n ≠ q) :
    Eligible (a n) (a (n+1)) k := by
  have hqk := Nat.not_dvd_of_pos_of_lt hk hkq
  rcases after_new ha hn hpr hd hf with ⟨h1,h2⟩ | ⟨-,h2⟩
  · have heven := he.resolve_right (not_not.mpr h1)
    rw [h1,h2]
    refine ⟨hk, ?_, ?_⟩
    · intro p hp
      obtain ⟨hp, hpq⟩ := Finset.mem_sdiff.mp hp
      obtain ⟨hpp,hp2,-⟩ := Nat.mem_primeFactors.mp hp
      rcases hpp.dvd_mul.mp hp2 with h | h
      · exact h.trans heven
      exact (hpq (Nat.mem_primeFactors.mpr ⟨hpp, h, hpr.ne_zero⟩)).elim
    · intro p hp
      have hpq := (Finset.mem_inter.mp hp).2
      rw [hpr.primeFactors, Finset.mem_singleton] at hpq
      exact hpq.symm ▸ hqk
  · rw [h2]
    simp [Eligible, hk, requiredFactors, forbiddenFactors, hpr.primeFactors, hqk]
    exact ⟨hpr, hd, (term_pos ha _).ne'⟩

theorem all_even {a : ℕ → ℕ} (ha : FollowsRule a) {k : ℕ} (hk : 0 < k) (he : 2 ∣ k) :
    ∃ n, a n = k := by
  apply occurs_of_eligible ha
  intro N
  obtain ⟨n, hn, q, hq, hpr, hd, hf⟩ := new_prime ha k (max 2 N)
  refine ⟨n+2, by omega, ?_⟩
  rw [Nat.add_sub_cancel, show n+2-1 = n+1 by omega]
  exact eligible_after_new ha (by omega) hpr hd hf hk hq (.inl he)

end Coffee

#print axioms Coffee.exists_rule
#print axioms Coffee.occurs_of_eligible

#print axioms Coffee.new_prime
#print axioms Coffee.after_new
#print axioms Coffee.all_even
