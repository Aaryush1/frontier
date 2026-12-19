import FormalConjectures.Wikipedia.RefactorableNumber
/-!
## A quantitative form of Colton's conjecture

For every positive integer P and all sufficiently large Y, we produce at least
Y^P pairs starting below Y^(2*(P+2)). Thus the lower exponent can be made
arbitrarily close to the square-root upper exponent.

The qualitative theorem was already solved by the squarefree sieve approach
of hhmm-umr (PALOMAR-2026-12-05-000017), cited in the revised Formal Conjectures
bibliography. See https://github.com/google-deepmind/formal-conjectures/pull/9289 .
We develop this counting version here, including the upper bound.
-/

open Finset Filter
namespace OpenProblemsAttempt
noncomputable section

/-- Telescoping a sum over all possible integer divisors at least five.
This costs a quarter of the available interval per linear form. -/
lemma sieve_sum (K r : ℕ) :
    (∑ i ∈ range r, K / ((i + 5) * (i + 5))) + K / (r + 4) ≤ K / 4 := by
  induction r with
  | zero => simp
  | succ r ih =>
    have h₁ := Nat.div_mul_le_self K ((r+5)*(r+5))
    have h₂ := Nat.div_mul_le_self K (r+5)
    have h : K / ((r+5)*(r+5)) + K / (r+5) ≤ K / (r+4) := by
      rw [Nat.le_div_iff_mul_le (by omega)]
      apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < r+5)
      have h₃ := Nat.mul_le_mul_right (r+4) h₂
      have h₄ := Nat.mul_le_mul_left (K / ((r+5)*(r+5)))
        (Nat.mul_le_mul_right (r+5) (by omega : r+4 ≤ r+5))
      nlinarith only [h₁,h₃,h₄]
    rw [sum_range_succ, add_assoc]
    exact (Nat.add_le_add_left h _).trans ih

def term (M R x : ℕ) := R + M * (x + 1)

def bad (M R K j p : ℕ) : Finset ℕ :=
  (range K).filter fun x => p.Prime ∧ p*p ∣ term M R x + j

def rejected (M R K s : ℕ) : Finset ℕ :=
  (range 3).biUnion fun j => (range s).biUnion fun i => bad M R K j (i+5)

lemma bad_bound (M R K j p : ℕ) (hM : p.Prime → (p*p).Coprime M) :
    (bad M R K j p).card ≤ K / (p*p) + 1 := by
  rw [← card_range (K / _ + 1)]
  apply card_le_card_of_injOn (fun x => x / (p*p))
  · intro x hx
    have h := mem_range.mp (mem_filter.mp hx).1
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right h.le))
  intro x hx y hy he
  obtain ⟨_,hp,hx'⟩ := mem_filter.mp hx
  obtain ⟨_,_,hy'⟩ := mem_filter.mp hy
  have h : term M R x + j ≡ term M R y + j [MOD p*p] :=
    (Nat.modEq_zero_iff_dvd.mpr hx').trans (Nat.modEq_zero_iff_dvd.mpr hy').symm
  have ht := Nat.ModEq.add_right_cancel (Nat.ModEq.refl j) h
  unfold term at ht
  have hmul := Nat.ModEq.add_left_cancel (Nat.ModEq.refl R) ht
  have heq := Nat.ModEq.cancel_left_of_coprime (hM hp) hmul
  have hmod := Nat.ModEq.add_right_cancel (Nat.ModEq.refl 1) heq
  change x % (p*p) = y % (p*p) at hmod
  have h₁ := Nat.mod_add_div x (p*p)
  change x / (p*p) = y / (p*p) at he
  rw [hmod, he, Nat.mod_add_div] at h₁
  exact h₁.symm

lemma rejected_bound (M R K s : ℕ)
    (hM : ∀ p : ℕ, 5 ≤ p → p.Prime → (p*p).Coprime M) :
    (rejected M R K s).card ≤ 3 * (K / 4 + s) := by
  refine card_biUnion_le.trans ?_
  calc
    _ ≤ ∑ _j ∈ range 3, (K / 4 + s) := by
      refine sum_le_sum fun j _ => card_biUnion_le.trans ?_
      calc
        _ ≤ ∑ i ∈ range s, (K / ((i+5)*(i+5)) + 1) :=
          sum_le_sum fun i _ => bad_bound M R K j _ (hM _ (by omega))
        _ ≤ _ := by
          rw [sum_add_distrib]
          simp only [sum_const,card_range, smul_eq_mul,mul_one]
          exact Nat.add_le_add_right ((Nat.le_add_right _ _).trans (sieve_sum K s)) s
    _ = _ := by simp

/-- After excluding prime squares from three shifts there are still at
least L choices, even when the common difference is as large as L. -/
def survivors (M R L : ℕ) :=
  range (256*L) \ rejected M R (256*L) (17*L)

lemma many (M R L : ℕ)
    (hM : ∀ p : ℕ, 5 ≤ p → p.Prime → (p*p).Coprime M) :
    L ≤ (survivors M R L).card := by
  let r := rejected M R (256*L) (17*L)
  have h : ((range (256*L)) ∩ r).card ≤ 3 * (256*L/4 + 17*L) :=
    (card_le_card inter_subset_right).trans (rejected_bound M R _ _ hM)
  have hc := card_sdiff_add_card_inter (range (256*L)) r
  rw [card_range] at hc
  change L ≤ (range (256*L) \ r).card
  omega

lemma term_size {M R L x : ℕ} (hR : R < M) (hx : x ∈ survivors M R L) :
    M ≤ term M R x ∧ term M R x + 2 ≤ (256*L + 2) * M := by
  have hx' := mem_range.mp (mem_sdiff.mp hx).1
  unfold term
  constructor
  · nlinarith
  · nlinarith [Nat.mul_le_mul_left M (show x+1 ≤ 256*L by omega)]

lemma good {M R L x : ℕ} (hR : R < M) (hL : M ≤ L)
    (hx : x ∈ survivors M R L) {p : ℕ} (hp : p.Prime) (hp' : 5 ≤ p)
    {j : ℕ} (hj : j < 3) : ¬ p*p ∣ term M R x + j := by
  intro hd
  obtain ⟨h₁,h₂⟩ := term_size hR hx
  have h₃ := Nat.le_of_dvd (by omega : 0 < term M R x + j) hd
  have h₄ : p < 17*L := by
    by_contra! h
    have h₅ := Nat.mul_le_mul h h
    have h₆ := Nat.mul_le_mul_left (256*L+2) hL
    nlinarith
  apply (mem_sdiff.mp hx).2
  refine mem_biUnion.mpr ⟨j,mem_range.mpr hj,mem_biUnion.mpr
    ⟨p-5,mem_range.mpr (by omega),?_⟩⟩
  rw [Nat.sub_add_cancel hp']
  exact mem_filter.mpr ⟨(mem_sdiff.mp hx).1,hp,hd⟩

lemma card_prime_pow {p : ℕ} (hp : p.Prime) (i : ℕ) :
    (p^i).divisors.card = i + 1 := by
  rw [Nat.divisors_prime_pow hp, card_map, card_range]

lemma card_sqfree_pow {n : ℕ} (hn : Squarefree n) {k : ℕ} (hk : k ≠ 0) :
    (n^k).divisors.card = (k + 1)^n.primeFactors.card := by
  rw [Nat.card_divisors (pow_ne_zero _ hn.ne_zero), Nat.primeFactors_pow n hk]
  rw [← Finset.prod_const]
  apply prod_congr rfl
  intro p hp
  have hf := Nat.factorization_eq_one_of_squarefree hn (Nat.prime_of_mem_primeFactors hp)
    (Nat.dvd_of_mem_primeFactors hp)
  simp [Nat.factorization_pow, hf]

lemma card_sqfree {n : ℕ} (hn : Squarefree n) :
    n.divisors.card = 2^n.primeFactors.card := by
  simpa using card_sqfree_pow hn (k:=1) one_ne_zero

/-- A uniform bound for the number of distinct prime factors.
Separate out a fixed finite initial segment and charge each remaining
factor at least 192(P+2) bits of the size budget. -/
lemma small_omega {P s z : ℕ} (hs : 8 * 2^(192*(P+2)) ≤ s)
    (hz : 0 < z) (hz' : z ≤ 2^(24*s*(P+2))) :
    4*z.primeFactors.card ≤ s := by
  let B : ℕ := 2^(192*(P+2))
  let v := z.primeFactors.filter fun p => B ≤ p
  have large : B^v.card ≤ z := by
    calc
      _ = ∏ _p ∈ v, B := by simp
      _ ≤ ∏ p ∈ v, p := prod_le_prod (fun _ _ => Nat.zero_le _)
        (fun p hp => (mem_filter.mp hp).2)
      _ ≤ z := Nat.le_of_dvd hz ((prod_dvd_prod_of_subset v z.primeFactors (fun i => i) (filter_subset _ _)).trans
        (Nat.prod_primeFactors_dvd z))
  have hlog : 192*(P+2)*v.card ≤ 24*s*(P+2) := by
    apply (pow_right_strictMono₀ (by decide : 1 < (2:ℕ))).le_iff_le.mp
    rw [pow_mul]
    exact large.trans hz'
  have h₁ : 8*v.card ≤ s := by
    apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < 24*(P+2))
    nlinarith only [hlog]
  have h₂ : z.primeFactors.card ≤ B + v.card := by
    have h : z.primeFactors ⊆ range B ∪ v := by
      intro a ha
      rcases lt_or_ge a B with h | h
      · exact mem_union_left _ (mem_range.mpr h)
      · exact mem_union_right _ (mem_filter.mpr ⟨ha,h⟩)
    simpa using (card_le_card h).trans (card_union_le _ _)
  change 8*B ≤ s at hs
  omega

lemma sqfree_part {z v : ℕ} (hv : v ∣ z) (h2 : ¬2 ∣ v) (h3 : ¬3 ∣ v)
    (h : ∀ p : ℕ, p.Prime → 5 ≤ p → ¬p*p ∣ z) : Squarefree v := by
  rw [Nat.squarefree_iff_prime_squarefree]
  intro p hp hd
  have hpv : p ∣ v := (dvd_mul_right p p).trans hd
  have h5 : 5 ≤ p := by
    have := hp.two_le
    have : p ≠ 4 := by rintro rfl; norm_num at hp
    have : p ≠ 3 := by rintro rfl; exact h3 hpv
    have : p ≠ 2 := by rintro rfl; exact h2 hpv
    omega
  exact h p hp h5 (hd.trans hv)

lemma extract_part {p a z : ℕ} (hp : 1 < p)
    (h : z ≡ p ^ a [MOD p ^ (a+1)]) :
    ∃ v, z = p^a*v ∧ ¬p ∣ v := by
  obtain ⟨v,hv⟩ := (h.dvd_iff (pow_dvd_pow p (Nat.le_succ a))).mpr (dvd_refl _)
  refine ⟨v,hv,?_⟩
  intro hd
  have h' : p^(a+1) ∣ z := by
    rw [hv,pow_succ]
    exact Nat.mul_dvd_mul_left _ hd
  have h'' := (h.dvd_iff (dvd_refl _)).mp h'
  have hlt := pow_lt_pow_right₀ hp (Nat.lt_succ_self a)
  exact (Nat.not_dvd_of_pos_of_lt (pow_pos (by omega : 0 < p) _) hlt) h''

lemma neighbor_coprime {u v t : ℕ} (hu : u ∣ t) (hv : v ∣ t+2)
    (hu' : ¬ 2 ∣ u) : u.Coprime v := by
  apply Nat.coprime_of_dvd'
  intro p hp ha hb
  have h : p ∣ 2 := (Nat.dvd_add_iff_right (ha.trans hu)).mpr (hb.trans hv)
  have he : p = 2 := (Nat.dvd_prime Nat.prime_two).mp h |>.resolve_left hp.ne_one
  exact (hu' (he ▸ ha)).elim

lemma even_term {u v a l : ℕ} (hu : Squarefree u) (hv : Squarefree v)
    (h2u : ¬2 ∣ u) (h2v : ¬2 ∣ v) (huv : u.Coprime v)
    (ha : a+2 = 2^l) (hl : 2*l ≤ a)
    (h₁ : 4*u.primeFactors.card ≤ a+2) (h₂ : 4*v.primeFactors.card ≤ a+2) :
    (2^(a+1)*(u*v)).IsRefactorable := by
  have hc : (2^(a+1)).Coprime (u*v) := by
    apply Nat.Coprime.pow_left
    exact (Nat.prime_two.coprime_iff_not_dvd.mpr h2u).mul_right
      (Nat.prime_two.coprime_iff_not_dvd.mpr h2v)
  have hu' : 0 < u := Nat.pos_of_ne_zero hu.ne_zero
  have hv' : 0 < v := Nat.pos_of_ne_zero hv.ne_zero
  refine ⟨by exact Nat.succ_le_of_lt (by positivity), ?_⟩
  rw [hc.card_divisors_mul,card_prime_pow Nat.prime_two,huv.card_divisors_mul,
    card_sqfree hu,card_sqfree hv, show a+1+1=2^l from ha, ← pow_add, ← pow_add]
  exact (pow_dvd_pow 2 (show l+(u.primeFactors.card+v.primeFactors.card) ≤ a+1 by omega)).trans
    (dvd_mul_right _ _)

lemma odd_term {w b k : ℕ} (hw : Squarefree w)
    (h3 : ¬3 ∣ w) (hb : 2*b+1 = 3^k) (hk : k ≤ b)
    (h₁ : 4*w.primeFactors.card ≤ 2*b+1) :
    ((3^b*w)^2).IsRefactorable := by
  have hc : (3^(2*b)).Coprime (w^2) :=
    ((Nat.prime_three.coprime_iff_not_dvd.mpr h3).pow_right _).pow_left _
  have hw' : 0 < w := Nat.pos_of_ne_zero hw.ne_zero
  rw [mul_pow, ← pow_mul, Nat.mul_comm b 2]
  refine ⟨Nat.succ_le_of_lt (by positivity), ?_⟩
  rw [hc.card_divisors_mul, card_prime_pow Nat.prime_three, hb,
    card_sqfree_pow hw (by decide : 2 ≠ 0)]
  change 3^k * 3^w.primeFactors.card ∣ _
  rw [← pow_add]
  exact (pow_dvd_pow 3 (show k+w.primeFactors.card ≤ 2*b by omega)).trans (dvd_mul_right _ _)

lemma three_bound (k : ℕ) : 2*k+1 ≤ 3^k := by
  induction k with
  | zero => decide
  | succ k ih => rw [pow_succ]; omega

lemma two_bound (l : ℕ) (hl : 3 ≤ l) : 2*l+2 ≤ 2^l := by
  induction l,hl using Nat.le_induction with
  | base => decide
  | succ i h ih => rw [pow_succ]; omega

/-- The powers of two and three specifying the desired divisor counts
can be made comparable, with CRT modulus at most Y. -/
lemma scales (B : ℕ) : ∀ᶠ Y : ℕ in atTop, ∃ a b l k : ℕ,
    a+2 = 2^l ∧ 2*b+1 = 3^k ∧ 2*l ≤ a ∧ k ≤ b ∧
    2 ≤ a ∧ 1 ≤ b ∧ a+2 ≤ 2*b+1 ∧ B ≤ a+2 ∧
    2^(a+1)*3^(b+1) ≤ Y ∧ Y ≤ 2^(24*(a+2)) := by
  filter_upwards [eventually_ge_atTop (2^(4*3^(B+8)) : ℕ)] with Y hY
  let q := Nat.log 2 Y
  have hY0 : 0 < Y := lt_of_lt_of_le (by positivity) hY
  have hq : 4*3^(B+8) ≤ q := Nat.le_log_of_pow_le (by decide) hY
  have hq' : 3^(B+8) ≤ q/4 := by omega
  let k := Nat.log 3 (q/4)
  have hk : B+8 ≤ k := Nat.le_log_of_pow_le (by decide) hq'
  have hq0 := lt_of_lt_of_le (by positivity : 0 < 3^(B+8)) hq'
  have ht : 3^k ≤ q/4 := Nat.pow_log_le_self 3 hq0.ne'
  have hq'' : q/4 < 3^k * 3 := by
    rw [← pow_succ]
    exact Nat.lt_pow_succ_log_self (by decide) _
  let l := Nat.log 2 (3^k)
  have h₁ : 2^l ≤ 3^k := Nat.pow_log_le_self _ (by positivity)
  have h₂ : 3^k < 2^l * 2 := by
    rw [← pow_succ]
    exact Nat.lt_pow_succ_log_self (by decide) _
  have h₃ := three_bound k
  have hl : 3 ≤ l := by
    apply Nat.le_log_of_pow_le (by decide : 1 < (2:ℕ))
    omega
  have h₄ := two_bound l hl
  obtain ⟨b,hb⟩ := (show Odd ((3:ℕ)^k) from (show Odd (3:ℕ) from ⟨1, rfl⟩).pow)
  let a := 2^l - 2
  have ha : a+2 = 2^l := by dsimp [a];omega
  refine ⟨a,b,l,k,ha,hb.symm,by omega,by omega,by omega,by omega,by omega,by omega,?_,?_⟩
  · calc
      _ ≤ 2^(a+1)*4^(b+1) := by gcongr; decide
      _ = 2^(a+1+2*(b+1)) := by
        rw [pow_add (2:ℕ) (a+1) (2*(b+1)),pow_mul]; rfl
      _ ≤ 2^q := by gcongr; all_goals omega
      _ ≤ Y := Nat.pow_log_le_self _ hY0.ne'
  · refine (Nat.lt_pow_succ_log_self (by decide : 1 < (2:ℕ)) Y).le.trans ?_
    exact Nat.pow_le_pow_right (by decide : 0 < 2) (show q+1 ≤ 24*(a+2) by omega)

lemma crt_res (a b : ℕ) : ∃ R : ℕ, R < 2^(a+1)*3^(b+1) ∧
    R ≡ 2^a [MOD 2^(a+1)] ∧ R + 1 ≡ 3^b [MOD 3^(b+1)] := by
  have h : (2^(a+1)).Coprime (3^(b+1)) :=
    ((show Nat.Coprime 2 3 by decide).pow_right _).pow_left _
  let r := Nat.chineseRemainder h (2^a) (3^b - 1)
  refine ⟨r.val, Nat.chineseRemainder_lt_mul h _ _ (by positivity) (by positivity), r.property.1, ?_⟩
  have h₁ := r.property.2.add_right 1
  rw [Nat.sub_add_cancel (show 1 ≤ 3^b from Nat.succ_le_of_lt (by positivity))] at h₁
  exact h₁

lemma easy_mod {p : ℕ} (hp : p.Prime) (hp' : 5 ≤ p) (a b : ℕ) :
    (p*p).Coprime (2^(a+1)*3^(b+1)) := by
  have h : p.Coprime (2^(a+1)*3^(b+1)) :=
    (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))).pow_right _
      |>.mul_right ((hp.coprime_iff_not_dvd.mpr
        (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))).pow_right _)
  exact h.mul_left h

lemma allowed {a b R : ℕ}
    (h₂ : R ≡ 2^a [MOD 2^(a+1)]) (h₃ : R+1 ≡ 3^b [MOD 3^(b+1)]) (x : ℕ) :
    let t := R + (2^(a+1) * 3^(b+1)) * (x+1)
    t ≡ 2^a [MOD 2^(a+1)] ∧ t+1 ≡ 3^b [MOD 3^(b+1)] := by
  have ht : R ≡ R + (2^(a+1)*3^(b+1)) * (x+1) [MOD 2^(a+1)*3^(b+1)] :=
    Nat.left_modEq_add_iff.mpr (dvd_mul_right _ _)
  exact ⟨(ht.symm.of_dvd (dvd_mul_right _ _)).trans h₂,
    ((ht.symm.of_dvd (dvd_mul_left _ _)).add_right 1).trans h₃⟩

def pairStart (t : ℕ) := t * (t+2)

/-- Neighbours t,t+2 give the odd square (t+1)^2 and its predecessor. -/
lemma both {P t a b l k : ℕ} (ha : a+2=2^l) (hb : 2*b+1=3^k)
    (hl : 2*l ≤ a) (hk : k ≤ b) (ha' : 2 ≤ a) (hb' : 1 ≤ b)
    (hab : a+2 ≤ 2*b+1) (hs : 8*2^(192*(P+2)) ≤ a+2)
    (ht : t+2 ≤ 2^(24*(a+2)*(P+2)))
    (hr : t ≡ 2^a [MOD 2^(a+1)]) (hr' : t+1 ≡ 3^b [MOD 3^(b+1)])
    (hg : ∀ (p : ℕ), p.Prime → 5 ≤ p → ∀ j < 3, ¬p*p ∣ t+j) :
    (pairStart t).IsRefactorable ∧ (pairStart t + 1).IsRefactorable := by
  obtain ⟨u,hu,h2u⟩ := extract_part (by decide) hr
  obtain ⟨w,hw,h3w⟩ := extract_part (by decide) hr'
  have t4 : 4 ∣ t := by
    rw [hu]
    exact (pow_dvd_pow 2 ha').trans (dvd_mul_right _ _)
  have t3 : 3 ∣ t+1 := by
    rw [hw]
    exact (pow_dvd_pow 3 hb').trans (dvd_mul_right _ _)
  have tv : t + 2 ≡ 2^1 [MOD 2^(1+1)] := by
    have e : t ≡ 0 [MOD 4] := Nat.modEq_zero_iff_dvd.mpr t4
    exact e.add_right 2
  obtain ⟨v,hv,h2v⟩ := extract_part (by decide) tv
  have du : u ∣ t := by rw [hu]; exact dvd_mul_left _ _
  have dv : v ∣ t+2 := by rw [hv]; exact dvd_mul_left _ _
  have dw : w ∣ t+1 := by rw [hw]; exact dvd_mul_left _ _
  have h3u : ¬3 ∣ u := fun h => (show ¬3 ∣ t by omega) (h.trans du)
  have h3v : ¬3 ∣ v := fun h => (show ¬3 ∣ t+2 by omega) (h.trans dv)
  have h2w : ¬2 ∣ w := fun h => (show ¬2 ∣ t+1 by omega) (h.trans dw)
  have su : Squarefree u := sqfree_part du h2u h3u
    (fun p hp h => hg p hp h 0 (by decide))
  have sv : Squarefree v := sqfree_part dv h2v h3v
    (fun p hp h => hg p hp h 2 (by decide))
  have sw : Squarefree w := sqfree_part dw h2w h3w
    (fun p hp h => hg p hp h 1 (by decide))
  have ut : u ≤ t := by
    rw [hu]
    exact Nat.le_mul_of_pos_left _ (by positivity)
  have hu' := small_omega hs (Nat.pos_of_ne_zero su.ne_zero) (ut.trans (by omega))
  have hv' := small_omega hs (Nat.pos_of_ne_zero sv.ne_zero)
    ((Nat.le_of_dvd (by omega) dv).trans ht)
  have hw' := small_omega hs (Nat.pos_of_ne_zero sw.ne_zero)
    ((Nat.le_of_dvd (by omega) dw).trans (by omega))
  constructor
  · have e : pairStart t = 2^(a+1)*(u*v) := by
      unfold pairStart
      conv_lhs => arg 2; rw [hv]
      rw [hu,pow_succ 2 a,pow_one]
      ring
    rw [e]
    exact even_term su sv h2u h2v (neighbor_coprime du dv h2u) ha hl hu' hv'
  · rw [show pairStart t + 1 = (t+1)^2 by unfold pairStart; ring, hw]
    exact odd_term sw h3w hb hk (hw'.trans hab)

/-- A bound on every term of the sieve, expressed on the two scales
used to count integers and to count prime factors. -/
lemma size_est {M R Y P x : ℕ} (hR : R < M) (hM : M ≤ Y) (hY : 258 ≤ Y)
    (hx : x ∈ survivors M R (Y^P)) :
    term M R x + 2 ≤ Y^(P+2) := by
  refine (term_size hR hx).2.trans ?_
  have hp : 1 ≤ Y^P := Nat.succ_le_of_lt (pow_pos (by omega : 0 < Y) _)
  calc
    _ ≤ (258*Y^P) * Y := Nat.mul_le_mul (by omega) hM
    _ ≤ (Y*Y^P) * Y := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hY)
    _ = Y^(P+2) := by rw [pow_add];ring

lemma pair_inj : Function.Injective pairStart := by
  apply StrictMono.injective
  intro x y h
  unfold pairStart
  nlinarith

def pairsBelow (X : ℕ) :=
  (range X).filter fun n => n.IsRefactorable ∧ (n+1).IsRefactorable

theorem quantitative (P : ℕ) (hP : 0 < P) :
    ∀ᶠ Y : ℕ in atTop, Y^P ≤ (pairsBelow (Y^(2*(P+2)))).card := by
  filter_upwards [eventually_ge_atTop 258, scales (8*2^(192*(P+2)))] with Y hY sc
  obtain ⟨a,b,l,k,ha,hb,hl,hk,ha',hb',hab,hs,hM,hY'⟩ := sc
  obtain ⟨R,hR,h₂,h₃⟩ := crt_res a b
  let M := 2^(a+1)*3^(b+1)
  have hL : M ≤ Y^P := hM.trans (Nat.le_self_pow hP.ne' _)
  have hc : ∀ p : ℕ, 5 ≤ p → p.Prime → (p*p).Coprime M :=
    fun _ h hp => easy_mod hp h a b
  refine (many M R (Y^P) hc).trans ?_
  apply card_le_card_of_injOn (fun x => pairStart (term M R x))
  · intro x hx
    let t := term M R x
    have hsize : t+2 ≤ Y^(P+2) := size_est hR hM hY hx
    have hs' : t+2 ≤ 2^(24*(a+2)*(P+2)) := by
      rw [pow_mul (2:ℕ) (24*(a+2)) (P+2)]
      exact hsize.trans (Nat.pow_le_pow_left hY' _)
    have hlim : pairStart t < Y^(2*(P+2)) := by
      rw [mul_comm 2 (P+2),pow_mul]
      exact lt_of_lt_of_le (show pairStart t < (t+2)^2 by unfold pairStart; nlinarith)
        (Nat.pow_le_pow_left hsize _)
    obtain ⟨h₂',h₃'⟩ := allowed h₂ h₃ x
    refine mem_filter.mpr ⟨mem_range.mpr hlim, ?_⟩
    exact both ha hb hl hk ha' hb' hab hs hs' h₂' h₃'
      (fun p hp hp' j hj => good hR hL hx hp hp' hj)
  · intro x _ y _ hxy
    have e : term M R x = term M R y := pair_inj hxy
    have hm : 0 < M := by unfold M;positivity
    exact Nat.succ.inj (Nat.eq_of_mul_eq_mul_left hm (Nat.add_left_cancel e))


/-- In a pair one member must be an odd square, which limits the
exponent in the preceding estimate. -/
lemma odd_square {z : ℕ} (hz : z.IsRefactorable) (ho : ¬ 2 ∣ z) :
    ∃ t, z = t*t := by
  have hz0 := hz.pos.ne'
  have hd := hz.2
  rw [Nat.card_divisors hz0] at hd
  refine ⟨∏ p ∈ z.primeFactors, p^(z.factorization p / 2), ?_⟩
  rw [← Finset.prod_mul_distrib]
  refine (Nat.prod_primeFactors_pow_factorization hz0).trans (prod_congr rfl ?_)
  intro p hp
  have hp' : ¬2 ∣ z.factorization p + 1 := fun h =>
    ho ((h.trans (dvd_prod_of_mem (fun i => z.factorization i + 1) hp)).trans hd)
  rw [← pow_add]
  congr 1
  omega

theorem upper_bound (X : ℕ) : (pairsBelow X).card ≤ 2*(X.sqrt+1) := by
  let s := (range (X.sqrt+1)).image fun x => x*x
  let t := (range (X.sqrt+1)).image fun x => x*x-1
  have h : pairsBelow X ⊆ s ∪ t := by
    intro n hn
    obtain ⟨h,ha,hb⟩ := mem_filter.mp hn
    have hn' := mem_range.mp h
    by_cases h₂ : 2 ∣ n
    · obtain ⟨x,hx⟩ := odd_square hb (by omega)
      have hx' : x ≤ X.sqrt := Nat.le_sqrt.mpr (by omega)
      exact mem_union_right _ (mem_image.mpr ⟨x,mem_range.mpr (by omega),by omega⟩)
    · obtain ⟨x,hx⟩ := odd_square ha h₂
      have hx' : x ≤ X.sqrt := Nat.le_sqrt.mpr (by omega)
      exact mem_union_left _ (mem_image.mpr ⟨x,mem_range.mpr (by omega),hx.symm⟩)
  refine (card_le_card h).trans ((card_union_le _ _).trans ?_)
  have hs : s.card ≤ X.sqrt+1 := card_image_le.trans (card_range _).le
  have ht : t.card ≤ X.sqrt+1 := card_image_le.trans (card_range _).le
  omega

theorem solution :
    {n : ℕ | n.IsRefactorable ∧ (n + 1).IsRefactorable}.Infinite := by
  intro h
  obtain ⟨Y,hy,hY⟩ := ((quantitative 1 one_pos).and
    (eventually_gt_atTop h.toFinset.card)).exists
  have hsub : pairsBelow (Y^(2*(1+2))) ⊆ h.toFinset := by
    intro t ht
    exact h.mem_toFinset.mpr (mem_filter.mp ht).2
  rw [pow_one] at hy
  exact hY.not_ge (hy.trans (card_le_card hsub))

end
end OpenProblemsAttempt

