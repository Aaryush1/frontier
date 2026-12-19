import FormalConjectures.OEIS.«331631»
/-! A permutation built by tripling each least missing seed until its digits reappear. -/

namespace OpenProblemsAttempt
open OeisA331631
open scoped Classical
noncomputable section

/- The base-10 digits are least significant first. Euler gives a power
whose low digits agree with the seed, so the first success is finite. -/
theorem existsHit (s : ℕ) : ∃ e : ℕ, 0 < e ∧ ContainsSeed s (s * 3 ^ e) := by
  let M := 10 ^ (Nat.digits 10 s).length
  have hm : 0 < M := by unfold M; positivity
  have hs : s < M := Nat.lt_base_pow_length_digits (by decide)
  have hc : Nat.Coprime 3 M := Nat.Coprime.pow_right _ (by decide : Nat.Coprime 3 10)
  refine ⟨M.totient, Nat.totient_pos.mpr hm, ?_⟩
  have h := (Nat.ModEq.pow_totient hc).mul_left s
  rw [mul_one] at h
  change s * 3 ^ M.totient % M = s % M at h
  rw [Nat.mod_eq_of_lt hs] at h
  let v := s * 3 ^ M.totient
  have hv : s + M * (v / M) = v := by
    simpa only [h] using Nat.mod_add_div (s * 3 ^ M.totient) M
  refine ⟨[], Nat.digits 10 (v / M), ?_⟩
  rw [List.nil_append, Nat.digits_append_digits (by decide)]
  exact congrArg (Nat.digits 10) hv

def finish (s : ℕ) := Nat.find (existsHit s)

theorem finish_spec (s : ℕ) : StopsAt s (finish s) := by
  exact ⟨(Nat.find_spec (existsHit s)).1, (Nat.find_spec (existsHit s)).2,
    fun j hj hlt hmem => Nat.find_min (existsHit s) hlt ⟨hj, hmem⟩⟩

theorem existsNext (S : Finset ℕ) : ∃ s, 0 < s ∧ s ∉ S := by
  refine ⟨S.sup id + 1, by omega, ?_⟩
  intro h
  have h' : S.sup id + 1 ≤ S.sup id := Finset.le_sup (f := id) h
  omega

def nextSeed (S : Finset ℕ) := Nat.find (existsNext S)
def used : ℕ → Finset ℕ :=
  Nat.rec ∅ fun _ S =>
    let s := nextSeed S
    S ∪ (Finset.range (finish s + 1)).image (fun j => s * 3 ^ j)

def seed (i : ℕ) := nextSeed (used i)
def stop (i : ℕ) := finish (seed i)
def start : ℕ → ℕ := Nat.rec 0 fun i s => s + stop i + 1

theorem start_zero : start 0 = 0 := rfl
theorem start_succ (i : ℕ) : start (i+1) = start i + stop i + 1 := rfl

theorem seed_spec (i : ℕ) : 0 < seed i ∧ seed i ∉ used i :=
  Nat.find_spec (existsNext (used i))

theorem seed_le {i x : ℕ} (hx : 0 < x) (hn : x ∉ used i) : seed i ≤ x :=
  Nat.find_min' (existsNext (used i)) ⟨hx, hn⟩

theorem used_succ (i x : ℕ) :
    x ∈ used (i + 1) ↔ x ∈ used i ∨ ∃ j ≤ stop i, seed i * 3 ^ j = x := by
  change x ∈ used i ∪ (Finset.range (stop i + 1)).image (fun j => seed i * 3 ^ j) ↔ _
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_range, Nat.lt_succ_iff]

theorem seed_strict : StrictMono seed := by
  apply strictMono_nat_of_lt_succ
  intro i
  obtain ⟨hp, hn⟩ := seed_spec (i+1)
  have hle := seed_le (i := i) hp (fun h => hn ((used_succ i _).mpr (.inl h)))
  apply lt_of_le_of_ne hle
  intro he
  exact hn ((used_succ i _).mpr (.inr ⟨0, Nat.zero_le _, by simpa using he⟩))

theorem start_strict : StrictMono start := by
  apply strictMono_nat_of_lt_succ
  intro i
  rw [start_succ]
  omega

theorem existsBlock (n : ℕ) : ∃ i, n < start (i+1) :=
  ⟨n, lt_of_lt_of_le (Nat.lt_succ_self n) start_strict.le_apply⟩

def idx (n : ℕ) := Nat.find (existsBlock n)
def seq (n : ℕ) := seed (idx n) * 3 ^ (n - start (idx n))

theorem seq_apply (i j : ℕ) (hj : j ≤ stop i) :
    seq (start i + j) = seed i * 3 ^ j := by
  have h : idx (start i + j) = i := by
    apply (Nat.find_eq_iff (existsBlock (start i + j))).mpr
    constructor
    · rw [start_succ]
      omega
    · intro k hki
      have hle : start (k + 1) ≤ start i := start_strict.monotone hki
      omega
  simp only [seq, h, Nat.add_sub_cancel_left]

theorem blockOf (n : ℕ) : ∃ i j, j ≤ stop i ∧ n = start i + j := by
  let i := idx n
  have hi : n < start (i + 1) := Nat.find_spec (existsBlock n)
  have hlo : start i ≤ n := by
    by_contra! h
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (show i ≠ 0 by
      intro h0
      rw [h0, start_zero] at h
      omega)
    rw [hk] at h
    have hki : k < idx n := by change k < i; omega
    exact Nat.find_min (existsBlock n) hki h
  rw [start_succ] at hi
  exact ⟨i, n - start i, by omega, by omega⟩

theorem used_iff (i x : ℕ) : x ∈ used i ↔ ∃ n < start i, seq n = x := by
  induction i with
  | zero => simp [used, start]
  | succ i ih =>
    rw [used_succ, ih, start_succ]
    constructor
    · rintro (⟨n, hn, he⟩ | ⟨j, hj, he⟩)
      · exact ⟨n, by omega, he⟩
      · exact ⟨start i + j, by omega, (seq_apply i j hj).trans he⟩
    · rintro ⟨n, hn, he⟩
      by_cases h : n < start i
      · exact .inl ⟨n, h, he⟩
      · have hd : n - start i ≤ stop i := by omega
        right
        refine ⟨n - start i, hd, ?_⟩
        rw [← seq_apply i _ hd, Nat.add_sub_of_le (le_of_not_gt h)]
        exact he

theorem follows : FollowsRule seq := by
  refine ⟨start, stop, rfl, ?_⟩
  intro i
  dsimp only
  have h0 : seq (start i) = seed i := by simpa using seq_apply i 0 (Nat.zero_le _)
  rw [h0]
  refine ⟨?_, finish_spec (seed i), seq_apply i, rfl⟩
  refine ⟨⟨(seed_spec i).1, fun n hn he => (seed_spec i).2 ((used_iff i _).mpr ⟨n, hn, he⟩)⟩, ?_⟩
  intro x hx
  apply seed_le hx.1
  intro h
  obtain ⟨n, hn, he⟩ := (used_iff i _).mp h
  exact hx.2 n hn he

theorem onto (k : ℕ) (hk : k > 0) : ∃ n, seq n = k := by
  have hm : k ∈ used (k+1) := by
    by_contra h
    have hle := seed_le hk h
    exact (not_lt_of_ge hle) ((Nat.lt_succ_self k).trans_le seed_strict.le_apply)
  obtain ⟨n, _, he⟩ := (used_iff _ _).mp hm
  exact ⟨n, he⟩

theorem separate {i l j k : ℕ} (hil : i < l) (hj : j ≤ stop i) :
    seed i * 3 ^ j ≠ seed l * 3 ^ k := by
  intro he
  have hkj : k ≤ j := by
    by_contra! h
    have h1 : seed i * 3 ^ j < seed l * 3 ^ j :=
      Nat.mul_lt_mul_of_pos_right (seed_strict hil) (by positivity)
    have h2 : seed l * 3 ^ j ≤ seed l * 3 ^ k :=
      Nat.mul_le_mul_left _ (pow_le_pow_right₀ (by decide : (1:ℕ) ≤ 3) h.le)
    exact ne_of_lt (h1.trans_le h2) he
  have he' : seed i * 3 ^ (j-k) = seed l := by
    apply Nat.eq_of_mul_eq_mul_right (show 0 < (3:ℕ) ^ k by positivity)
    rw [Nat.mul_assoc, ← pow_add, Nat.sub_add_cancel hkj, he]
  apply (seed_spec l).2
  apply (used_iff l _).mpr
  have hle : start (i+1) ≤ start l := start_strict.monotone hil
  rw [start_succ] at hle
  exact ⟨start i + (j-k), by omega, (seq_apply i (j-k) (by omega)).trans he'⟩

theorem oneToOne : Function.Injective seq := by
  intro x y h
  obtain ⟨i,j,hj,rfl⟩ := blockOf x
  obtain ⟨l,k,hk,rfl⟩ := blockOf y
  rw [seq_apply i j hj, seq_apply l k hk] at h
  rcases lt_trichotomy i l with hil | rfl | hli
  · exact absurd h (separate hil hj)
  · have he : (3:ℕ) ^ j = 3 ^ k := Nat.eq_of_mul_eq_mul_left (seed_spec i).1 h
    have hm : StrictMono (fun u : ℕ => (3:ℕ) ^ u) :=
      fun _ _ hlt => pow_lt_pow_right₀ (by decide : (1:ℕ) < 3) hlt
    rw [hm.injective he]
  · exact absurd h.symm (separate hli hk)

theorem solution :
    ∃ a : ℕ → ℕ, FollowsRule a ∧ Function.Injective a ∧
      ∀ k > 0, ∃ n, a n = k := by
  exact ⟨seq, follows, oneToOne, onto⟩

end
end OpenProblemsAttempt
