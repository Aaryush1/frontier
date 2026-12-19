import FormalConjectures.ErdosProblems.«344»

/-!
# Subcompleteness at the square-root threshold

The increasing enumeration satisfies 2 a(n) ≤ n² + 2 eventually.

* If a(n)/n does not tend to infinity, dense prefixes supply a long
  progression. Fix the attainable residues of an initial segment and
  extend coverage by adding the remaining terms one by one.
* Otherwise split the sequence into five subsequences. Three have
  subset sums with bounded gaps, giving a dense triple convolution.
  Subset sums of the fourth suppress its irrational limiting frequencies,
  and a fixed step handles the rational ones. This produces arbitrarily
  long progressions with the same step.
* To finish, group terms of the fifth subsequence by residue. The
  resulting packets have sums divisible by that step, and their subset
  sums have bounded gaps among its multiples.
-/

open Erdos344
open Erdos344.erdos_344
open Erdos344.erdos_344.variants
open Filter

namespace OpenProblemsAttempt

open Finset
set_option maxHeartbeats 1500000

private def Sparse344 (a : ℕ → ℕ) : Prop :=
  ∀ C : ℕ, ∀ᶠ n : ℕ in atTop, C*n ≤ a n

private def Fast344 (a : ℕ → ℕ) : Prop :=
  ∃ C : ℕ, ∀ n : ℕ, a n ≤ C*(n+1)^2

private def BoundedGaps344 (B : Set ℕ) : Prop :=
  ∃ D : ℕ, ∀ n : ℕ, ∃ b ∈ B, b ≤ n ∧ n ≤ b+D

private noncomputable def phase344 (θ : ℝ) (x : ℕ) : ℂ :=
  Complex.exp (-2 * (Real.pi:ℂ) * Complex.I * (θ:ℂ) * x)

private noncomputable def smooth344 (w : List ℕ) (θ : ℝ) : ℂ :=
  (w.map fun x => (1+phase344 θ x)/2).prod

/- ## Dense prefixes and long finite progressions -/

/-- Progressions supported by a finite set of indices. -/
private def DenseAP344 (a : ℕ → ℕ) (s : Finset ℕ) (d l : ℕ) : Prop :=
  ∃ x : ℕ, ∀ k : ℕ, k ≤ l → ∃ b ⊆ s, x + k*d = ∑ i ∈ b, a i

private theorem dense_mono344 {a : ℕ → ℕ} {s t : Finset ℕ} {d l : ℕ}
    (h : DenseAP344 a s d l) (hst : s ⊆ t) : DenseAP344 a t d l := by
  obtain ⟨x, hx⟩ := h
  refine ⟨x, fun k hk => ?_⟩
  obtain ⟨b, hb, he⟩ := hx k hk
  exact ⟨b, hb.trans hst, he⟩

/-- Swapping two choices of extra summands extends a progression if the translates touch. -/
private theorem dense_swap344 {a : ℕ → ℕ} {s t p q : Finset ℕ} {d l u : ℕ}
    (h : DenseAP344 a s d l) (hst : s ⊆ t)
    (hp : p ⊆ t) (hq : q ⊆ t) (hsp : Disjoint s p) (hsq : Disjoint s q)
    (he : ∑ i ∈ p, a i + u*d = ∑ i ∈ q, a i) (hu : u ≤ l+1) :
    DenseAP344 a t d (l+u) := by
  obtain ⟨x, hx⟩ := h
  refine ⟨x + ∑ i ∈ p, a i, fun k hk => ?_⟩
  by_cases hkl : k ≤ l
  · obtain ⟨b, hb, hb'⟩ := hx k hkl
    refine ⟨b ∪ p, union_subset (hb.trans hst) hp, ?_⟩
    rw [sum_union (hsp.mono_left hb), ← hb']
    omega
  · obtain ⟨b, hb, hb'⟩ := hx (k-u) (by omega)
    refine ⟨b ∪ q, union_subset (hb.trans hst) hq, ?_⟩
    rw [sum_union (hsq.mono_left hb), ← hb', ← he]
    have hh := congrArg (fun j : ℕ => j*d) (Nat.sub_add_cancel (show u ≤ k by omega))
    rw [add_mul] at hh
    omega

private theorem dense_pair344 {a : ℕ → ℕ} {s t : Finset ℕ} {d l u i j : ℕ}
    (h : DenseAP344 a s d l) (hst : s ⊆ t)
    (hi : i ∈ t) (hj : j ∈ t) (hi' : i ∉ s) (hj' : j ∉ s)
    (he : a i + u*d = a j) (hu : u ≤ l+1) :
    DenseAP344 a t d (l+u) := by
  exact dense_swap344 (p := {i}) (q := {j}) h hst
    (by simpa) (by simpa) (by simpa) (by simpa) (by simpa) hu

/-- Non-sparsity supplies a fixed gap occurring arbitrarily far out. -/
private theorem dense_gap344 {a : ℕ → ℕ} (ha : StrictMono a) (hns : ¬ Sparse344 a) :
    ∃ d : ℕ, 0 < d ∧ ∀ M : ℕ, ∃ i : ℕ, M ≤ i ∧ a i + d = a (i+1) := by
  unfold Sparse344 at hns
  push Not at hns
  obtain ⟨C, hC⟩ := hns
  have hg : ∃ᶠ i : ℕ in atTop, a (i+1) ≤ a i + 2*C := by
    by_contra h
    obtain ⟨M, hM⟩ := eventually_atTop.mp (not_frequently.mp h)
    have aux : ∀ i, M ≤ i → 2*C*i ≤ a i + 2*C*M := by
      intro i hi
      induction i, hi using Nat.le_induction with
      | base => omega
      | succ i hi ih =>
        have := hM i hi
        rw [Nat.mul_succ]
        omega
    obtain ⟨n, hn, hn'⟩ := frequently_atTop.mp hC (2*M)
    have hn'' := aux n (by omega)
    have := Nat.mul_le_mul_left C hn
    nlinarith
  have hg' : ∃ᶠ i : ℕ in atTop, ∃ d : Fin (2*C+1), a i + d.val = a (i+1) := by
    refine hg.mono fun i hi => ?_
    have : a i < a (i+1) := ha (Nat.lt_succ_self i)
    exact ⟨⟨a (i+1) - a i, by omega⟩, by simp; omega⟩
  obtain ⟨d, hd⟩ := frequently_exists.mp hg'
  obtain ⟨i, -, hi⟩ := frequently_atTop.mp hd 0
  have : a i < a (i+1) := ha (Nat.lt_succ_self i)
  exact ⟨d.val, by omega, frequently_atTop.mp hd⟩

private theorem dense_seed344 {a : ℕ → ℕ} {d : ℕ}
    (hg : ∀ M : ℕ, ∃ i : ℕ, M ≤ i ∧ a i + d = a (i+1)) (K l : ℕ) :
    ∃ m : ℕ, K ≤ m ∧ DenseAP344 a (Ico K m) d l := by
  induction l with
  | zero =>
    exact ⟨K, le_rfl, 0, fun k hk => ⟨∅, empty_subset _, by simp [show k = 0 by omega]⟩⟩
  | succ l ih =>
    obtain ⟨m, hm, hap⟩ := ih
    obtain ⟨i, hi, hei⟩ := hg m
    refine ⟨i+2, by omega, dense_pair344 (i := i) (j := i+1) (u := 1) hap ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩
    · exact fun x hx => mem_Ico.mpr ⟨(mem_Ico.mp hx).1, by have := mem_Ico.mp hx; omega⟩
    · exact mem_Ico.mpr (by omega)
    · exact mem_Ico.mpr (by omega)
    · simp only [mem_Ico]; omega
    · simp only [mem_Ico]; omega
    · simpa using hei
    · omega

/-- In the high-density case every large integer is a sum of two distinct terms. -/
private theorem dense_small344 {a : ℕ → ℕ} (ha : StrictMono a)
    (h : ∀ᶠ n : ℕ in atTop, 2 * a n ≤ 3 * n) : IsSubcomplete (Set.range a) := by
  obtain ⟨M, hM⟩ := eventually_atTop.mp h
  refine ⟨3*M+12, 1, by omega, fun t => ?_⟩
  let n := 3*M+12+t*1
  let k := 2*n/3
  have hn : 3*M+12 ≤ n := by unfold n; omega
  have hk : M ≤ k := by unfold k; omega
  have hk' : a k ≤ n := by have := hM k hk; unfold k at *; omega
  let S := ((range (k+1)).image a).erase (n/2)
  have hS : k ≤ S.card := by
    unfold S
    apply le_trans _ pred_card_le_card_erase
    rw [card_image_of_injective _ ha.injective, card_range]
    omega
  have hall : ∀ x ∈ S, x ≤ n ∧ x ∈ Set.range a := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := mem_image.mp (mem_erase.mp hx).2
    exact ⟨(ha.monotone (Nat.le_of_lt_succ (mem_range.mp hi))).trans hk', i, rfl⟩
  let T := S.image (fun x => n-x)
  have hT : T.card = S.card := by
    apply card_image_of_injOn
    intro x hx y hy hxy
    have hx' := (hall x hx).1
    have hy' := (hall y hy).1
    change n-x = n-y at hxy
    omega
  have hst : ¬ Disjoint S T := by
    intro hd
    have hsub : S ∪ T ⊆ range (n+1) := by
      intro x hx
      apply mem_range.mpr
      rcases mem_union.mp hx with hx | hx
      · exact Nat.lt_succ_of_le (hall x hx).1
      · obtain ⟨y, -, rfl⟩ := mem_image.mp hx
        omega
    have := card_le_card hsub
    rw [card_range, card_union_of_disjoint hd, hT] at this
    unfold k at hS
    omega
  obtain ⟨x, hx, hx'⟩ := not_disjoint_iff.mp hst
  obtain ⟨y, hy, he⟩ := mem_image.mp hx'
  change n-y = x at he
  have hy' := (hall y hy).1
  have hne : x ≠ y := by have : x ≠ n/2 := (mem_erase.mp hx).1; omega
  refine ⟨{x,y}, ?_, ?_⟩
  · intro z hz
    simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl
    · exact (hall _ hx).2
    · exact (hall _ hy).2
  · change n = _
    rw [sum_pair hne]
    omega

/-- An elevated term before the midpoint raises the sum of the whole prefix. -/
private theorem dense_mass344 {a : ℕ → ℕ} (ha : StrictMono a) (ha₀ : 0 < a 0)
    {k n : ℕ} (hh : 3*k < 2*a k) (hkn : 2*k ≤ n) (hnk : n ≤ 4*k) :
    9*n^2 ≤ 16*(∑ i ∈ range n, a i) := by
  have hstep : ∀ i j, i ≤ j → a i + j ≤ a j + i := by
    intro i j hij
    induction j, hij using Nat.le_induction with
    | base => omega
    | succ j hj ih =>
      have : a j < a (j+1) := ha (Nat.lt_succ_self j)
      omega
  have hl : (∑ i ∈ range k, (2*i+2)) ≤ ∑ i ∈ range k, 2*a i := by
    exact sum_le_sum fun i _ => by have := hstep 0 i (Nat.zero_le _); omega
  have hr : (∑ i ∈ Ico k n, (2*i+(k+1))) ≤ ∑ i ∈ Ico k n, 2*a i := by
    exact sum_le_sum fun i hi => by have := hstep k i (mem_Ico.mp hi).1; omega
  simp only [sum_add_distrib, ← Finset.mul_sum, sum_const, smul_eq_mul, card_range,
    Nat.card_Ico] at hl hr
  rw [← Finset.mul_sum (range k) (fun x => x) 2] at hl
  rw [← Finset.mul_sum (Ico k n) (fun x => x) 2] at hr
  have hle : k ≤ n := by omega
  have hid : (∑ i ∈ range n, i)*2 + n = n*n := by
    rw [sum_range_id_mul_two, Nat.mul_sub, Nat.mul_one]
    exact Nat.sub_add_cancel (by nlinarith)
  have he : n*n ≤ 8*((n-k)*k) := by
    calc n*n ≤ (2*(n-k)) * (4*k) := Nat.mul_le_mul (by omega) hnk
         _ = 8*((n-k)*k) := by ring
  have he' : (n-k)*(k+1) = (n-k)*k + (n-k) := by ring
  linarith only [hl, hr, sum_range_add_sum_Ico a hle,
    sum_range_add_sum_Ico (fun i => i) hle, hid, he, he', Nat.sub_add_cancel hle, Nat.zero_le k]

/-- At the first return to a bounded ratio after twice a high index,
either the original index or the new midpoint supplies the excess mass. -/
private theorem dense_returns344 {a : ℕ → ℕ} (ha : StrictMono a) (ha₀ : 0 < a 0)
    (hns : ¬ Sparse344 a) (hh : ¬ ∀ᶠ n : ℕ in atTop, 2 * a n ≤ 3 * n) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ M : ℕ, ∃ n : ℕ, M ≤ n ∧ a n ≤ C*n ∧
      9*n^2 ≤ 16*(∑ i ∈ range n, a i) := by
  unfold Sparse344 at hns
  push Not at hns hh
  obtain ⟨c, hc⟩ := hns
  let C := c+2
  refine ⟨C, by unfold C; omega, fun M => ?_⟩
  obtain ⟨m, hm, ham⟩ := frequently_atTop.mp hh (M+1)
  have hex : ∃ n : ℕ, 2*m ≤ n ∧ a n ≤ C*n := by
    obtain ⟨n, hn, han⟩ := frequently_atTop.mp hc (2*m)
    exact ⟨n, hn, han.le.trans (Nat.mul_le_mul_right n (by unfold C; omega))⟩
  let n := Nat.find hex
  obtain ⟨hn, han⟩ : 2*m ≤ n ∧ a n ≤ C*n := Nat.find_spec hex
  refine ⟨n, by omega, han, ?_⟩
  by_cases h : n ≤ 4*m
  · exact dense_mass344 ha ha₀ ham hn h
  · have hlt : n/2 < n := by omega
    have hhigh : C*(n/2) < a (n/2) :=
      lt_of_not_ge fun hle => Nat.find_min hex hlt ⟨by omega, hle⟩
    have hC : 2*(n/2) ≤ C*(n/2) := Nat.mul_le_mul_right _ (by unfold C; omega)
    exact dense_mass344 (k := n/2) ha ha₀ (by omega) (by omega) (by omega)

/-- Pigeonhole simultaneously on the interval of width B, the residue mod d and
the residue mod R. The last coordinate forces a useful lower bound on the gap. -/
private theorem dense_bins344 {a : ℕ → ℕ} (ha : StrictMono a) {d B R X : ℕ}
    (hd : 0 < d) (hB : 0 < B) (hR : 0 < R)
    (t : Finset ℕ) (hb : ∀ i ∈ t, a i ≤ X) (hc : (X/B+1)*(d*R) < t.card) :
    ∃ i ∈ t, ∃ j ∈ t, i ≠ j ∧ ∃ u : ℕ, a i + u*d = a j ∧ R ≤ u*d ∧ u ≤ B := by
  let f := fun i => (a i / B, a i % d, a i % R)
  let bins := range (X/B+1) ×ˢ (range d ×ˢ range R)
  have hm : Set.MapsTo f ↑t ↑bins := by
    intro i hi
    exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (hb i hi))),
      mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt _ hd), mem_range.mpr (Nat.mod_lt _ hR)⟩⟩
  have hbins : bins.card < t.card := by simpa [bins] using hc
  have hex : ∃ i ∈ t, ∃ j ∈ t, a i < a j ∧ f i = f j := by
    obtain ⟨i, hi, j, hj, hij, he⟩ := exists_ne_map_eq_of_card_lt_of_maps_to hbins hm
    rcases lt_or_gt_of_ne hij with h | h
    · exact ⟨i, hi, j, hj, ha h, he⟩
    · exact ⟨j, hj, i, hi, ha h, he.symm⟩
  obtain ⟨i, hi, j, hj, hij, he⟩ := hex
  simp only [f, Prod.mk.injEq] at he
  obtain ⟨hdiv, hmod, hmodR⟩ := he
  obtain ⟨u, hu⟩ := (Nat.modEq_iff_dvd' hij.le).mp (show a i ≡ a j [MOD d] from hmod)
  rw [Nat.mul_comm] at hu
  have hr : R ≤ a j - a i := Nat.le_of_dvd (by omega)
    ((Nat.modEq_iff_dvd' hij.le).mp (show a i ≡ a j [MOD R] from hmodR))
  have hgap : a j - a i ≤ B := by
    have hmi := Nat.mod_add_div (a i) B
    have hmj := Nat.mod_add_div (a j) B
    rw [hdiv] at hmi
    have := Nat.mod_lt (a j) hB
    omega
  have := Nat.le_mul_of_pos_right u hd
  exact ⟨i, hi, j, hj, ha.lt_iff_lt.mp hij |>.ne, u, by omega, by omega, by omega⟩

/-- Grow the progression by a fixed number of swaps, recording the unused indices. -/
private theorem dense_boost344 {a : ℕ → ℕ} (ha : StrictMono a) {d B R X : ℕ}
    (hd : 0 < d) (hB : 0 < B) (hR : 0 < R)
    {s t : Finset ℕ} (ht : t ⊆ s) (hb : ∀ i ∈ t, a i ≤ X)
    (hap : DenseAP344 a (s \ t) d B) (p : ℕ) (hc : (X/B+1)*(d*R) + 2*p ≤ t.card) :
    ∃ v ⊆ t, v.card + 2*p = t.card ∧ ∃ r, B ≤ r ∧ p*R ≤ r*d ∧ DenseAP344 a (s \ v) d r := by
  induction p with
  | zero => exact ⟨t, Subset.rfl, by simp, B, le_rfl, by simp, hap⟩
  | succ p ih =>
    obtain ⟨v, hv, hvc, r, hr, hrd, hp⟩ := ih (by omega)
    obtain ⟨i, hi, j, hj, hij, u, he, hu, hu'⟩ := dense_bins344 ha hd hB hR v
      (fun x hx => hb x (hv hx)) (by omega)
    have hpair : ({i,j} : Finset ℕ) ⊆ v := insert_subset hi (singleton_subset_iff.mpr hj)
    refine ⟨v \ {i,j}, sdiff_subset.trans hv, ?_, r+u, by omega, ?_, ?_⟩
    · rw [card_sdiff_of_subset hpair, card_pair hij]
      omega
    · rw [Nat.succ_mul p R, add_mul r u d]
      omega
    · refine dense_pair344 hp ?_ ?_ ?_ ?_ ?_ he (by omega)
      · exact fun x hx => mem_sdiff.mpr ⟨(mem_sdiff.mp hx).1,
          fun hh => (mem_sdiff.mp hx).2 (mem_sdiff.mp hh).1⟩
      · exact mem_sdiff.mpr ⟨ht (hv hi), by simp⟩
      · exact mem_sdiff.mpr ⟨ht (hv hj), by simp⟩
      · exact fun hh => (mem_sdiff.mp hh).2 hi
      · exact fun hh => (mem_sdiff.mp hh).2 hj

/-- A sufficiently large set contains a block of d indices in one residue class. -/
private theorem dense_block344 (a : ℕ → ℕ) {d : ℕ} (hd : 0 < d)
    (t : Finset ℕ) (hc : d*d < t.card) :
    ∃ b ⊆ t, b.card = d ∧ d ∣ ∑ i ∈ b, a i := by
  have hm : ∀ i ∈ t, a i % d ∈ range d := fun i _ => mem_range.mpr (Nat.mod_lt _ hd)
  obtain ⟨z, -, hz⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (f := fun i => a i % d) (n := d) hm (by simpa)
  obtain ⟨b, hb, he⟩ := exists_subset_card_eq hz.le
  refine ⟨b, hb.trans (filter_subset _ _), he, Nat.dvd_of_mod_eq_zero ?_⟩
  rw [sum_nat_mod, sum_const_nat (m := z) (fun i hi => (mem_filter.mp (hb hi)).2), he,
    Nat.mul_mod_right]

/-- Once the span exceeds d times the largest term, absorb entire residue blocks.
At most d² terms are left unused. -/
private theorem dense_absorb344 {a : ℕ → ℕ} {d X : ℕ} (hd : 0 < d)
    {s t : Finset ℕ} (ht : t ⊆ s) (hb : ∀ i ∈ t, a i ≤ X)
    {l : ℕ} (hl : d*X ≤ l*d) (hap : DenseAP344 a (s \ t) d l) :
    ∃ r, DenseAP344 a s d r ∧ l*d + (∑ i ∈ t, a i) ≤ r*d + d*d*X := by
  induction t using Finset.strongInductionOn generalizing l with
  | _ t ih =>
    by_cases hc : t.card ≤ d*d
    · have hsum := sum_le_card_nsmul t a X hb
      rw [smul_eq_mul] at hsum
      exact ⟨l, dense_mono344 hap sdiff_subset,
        Nat.add_le_add_left (hsum.trans (Nat.mul_le_mul_right _ hc)) _⟩
    obtain ⟨b, hb', he, u, hu⟩ := dense_block344 a hd t (by omega)
    rw [Nat.mul_comm] at hu
    have hnu : u ≤ l := by
      have hsum := sum_le_card_nsmul b a X (fun i hi => hb i (hb' hi))
      rw [smul_eq_mul, he, hu] at hsum
      exact Nat.le_of_mul_le_mul_right (hsum.trans hl) hd
    have hnext : DenseAP344 a (s \ (t \ b)) d (l+u) := by
      refine dense_swap344 (p := ∅) (q := b) hap ?_ (empty_subset _) ?_
        (by simp) ?_ (by simp [hu]) (by omega)
      · exact fun i hi => mem_sdiff.mpr ⟨(mem_sdiff.mp hi).1,
          fun hh => (mem_sdiff.mp hi).2 (mem_sdiff.mp hh).1⟩
      · exact fun i hi => mem_sdiff.mpr ⟨ht (hb' hi), fun hh => (mem_sdiff.mp hh).2 hi⟩
      · exact disjoint_left.mpr fun i hi hi' => (mem_sdiff.mp hi).2 (hb' hi')
    obtain ⟨r, hr, hrl⟩ := ih (t \ b)
      (sdiff_ssubset hb' (card_pos.mp (by omega))) (sdiff_subset.trans ht)
      (fun i hi => hb i (mem_sdiff.mp hi).1) (l := l+u)
      (by rw [add_mul]; omega) hnext
    refine ⟨r, hr, ?_⟩
    rw [add_mul, ← hu] at hrl
    rw [← sum_sdiff hb']
    omega

/-- Combine the two kinds of growth. The unaccounted terms consist of the
initial segment, the swapped pairs, and the last incomplete residue blocks. -/
private theorem dense_grow344 {a : ℕ → ℕ} (ha : StrictMono a) {d B R X K m n p : ℕ}
    (hd : 0 < d) (hB : 0 < B) (hR : 0 < R)
    (hkm : K ≤ m) (hb : ∀ i ∈ range n, a i ≤ X)
    (hseed : DenseAP344 a (Ico K m) d B)
    (hc : (X/B+1)*(d*R) + 2*p + m ≤ n) (hpx : d*X ≤ p*R) :
    ∃ l, DenseAP344 a (Ico K n) d l ∧
      (∑ i ∈ range n, a i) ≤ l*d+(m+2*p+d*d)*X := by
  have ht : Ico m n ⊆ Ico K n := by
    intro i hi
    exact mem_Ico.mpr ⟨hkm.trans (mem_Ico.mp hi).1, (mem_Ico.mp hi).2⟩
  have ht' : Ico m n ⊆ range n := fun i hi => mem_range.mpr (mem_Ico.mp hi).2
  have hs : Ico K m ⊆ Ico K n \ Ico m n := by
    intro i hi
    obtain ⟨hi₁, hi₂⟩ := mem_Ico.mp hi
    exact mem_sdiff.mpr ⟨mem_Ico.mpr ⟨hi₁, by omega⟩,
      fun h => (not_le_of_gt hi₂) (mem_Ico.mp h).1⟩
  obtain ⟨v, hv, hvc, r, -, hr, hap⟩ := dense_boost344 ha hd hB hR ht
    (fun i hi => hb i (ht' hi)) (dense_mono344 hseed hs) p (by rw [Nat.card_Ico]; omega)
  have hvn := hv.trans ht'
  obtain ⟨l, hl, hsum⟩ := dense_absorb344 hd (hv.trans ht)
    (fun i hi => hb i (hvn hi)) (hpx.trans hr) hap
  refine ⟨l, hl, ?_⟩
  have hleft : (range n \ v).card = m+2*p := by
    rw [card_sdiff_of_subset hvn, card_range]
    rw [Nat.card_Ico] at hvc
    omega
  have hrest := sum_le_card_nsmul (range n \ v) a X (fun i hi => hb i (mem_sdiff.mp hi).1)
  rw [smul_eq_mul, hleft] at hrest
  rw [← sum_sdiff hvn, add_mul (m+2*p) (d*d)]
  refine (Nat.add_le_add_right hrest _).trans ?_
  omega

private theorem dense_parameters344 {C d m n : ℕ} (hC : 0 < C) (_hd : 0 < d)
    (Q R B : ℕ) (hQ : Q = 64*C) (hR : R = 2*Q*d*C) (hB : B = 8*C*(d*R))
    (hn : Q + 8*(d*R) + (m+d*d)*Q ≤ n) :
    ∃ p : ℕ, (C*n/B+1)*(d*R) + 2*p + m ≤ n ∧ d*(C*n) ≤ p*R ∧
      64*((m+2*p+d*d)*(C*n)) ≤ 3*n^2 := by
  let p := n/Q
  have hQ' : 64 ≤ Q := by omega
  have hpu : p*Q ≤ n := Nat.div_mul_le_self _ _
  have hpl : n ≤ 2*(p*Q) := by
    have hn' : Q ≤ n := by omega
    have hf : 1 ≤ p := (Nat.le_div_iff_mul_le (by omega : 0 < Q)).mpr (by simpa)
    have hpq : Q ≤ p*Q := Nat.le_mul_of_pos_left _ hf
    have he : n % Q + p*Q = n := by rw [Nat.mul_comm p]; exact Nat.mod_add_div n Q
    have := Nat.mod_lt n (by omega : 0 < Q)
    omega
  have hbins : 8*((C*n/B)*(d*R)) ≤ n := by
    apply Nat.le_of_mul_le_mul_left _ hC
    calc C * (8*((C*n/B)*(d*R))) = C*n/B * B := by rw [hB]; ring
         _ ≤ C*n := Nat.div_mul_le_self _ _
  have hpp : 64*p ≤ n := by
    rw [Nat.mul_comm]
    exact (Nat.mul_le_mul_left p hQ').trans hpu
  have hmm : 64*m ≤ n := by
    have : 64*m ≤ (m+d*d)*Q := by
      rw [Nat.mul_comm]
      exact Nat.mul_le_mul (by omega) hQ'
    omega
  refine ⟨p, ?_, ?_, ?_⟩
  · rw [add_mul (C*n/B), one_mul]
    omega
  · calc d*(C*n) ≤ d*(C*(2*(p*Q))) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hpl)
         _ = p*R := by rw [hR]; ring
  · calc 64*((m+2*p+d*d)*(C*n)) = ((m+d*d)*Q + 2*(p*Q))*n := by rw [hQ]; ring
         _ ≤ (n + 2*n)*n := Nat.mul_le_mul_right _ (by omega)
         _ = 3*n^2 := by ring

private theorem dense_prefix344 (a : ℕ → ℕ) (ha : StrictMono a) (ha₀ : 0 < a 0)
    (hns : ¬ Sparse344 a) :
    IsSubcomplete (Set.range a) ∨
      ∃ d : ℕ, 0 < d ∧ ∀ K N : ℕ, ∃ n x l : ℕ, N ≤ n ∧ n^2 + N ≤ 2 * (l*d) ∧
        ∀ k : ℕ, k ≤ l → x + k*d ∈ subsetSums (a '' Set.Ico K n) := by
  by_cases hsmall : ∀ᶠ n : ℕ in atTop, 2*a n ≤ 3*n
  · exact Or.inl (dense_small344 ha hsmall)
  obtain ⟨d, hd, hg⟩ := dense_gap344 ha hns
  obtain ⟨C, hC, hex⟩ := dense_returns344 ha ha₀ hns hsmall
  let Q := 64*C
  let R := 2*Q*d*C
  let B := 8*C*(d*R)
  have hC' : 0 < C := by omega
  have hQ : 0 < Q := by unfold Q; positivity
  have hR : 0 < R := by unfold R; positivity
  have hB : 0 < B := by unfold B; positivity
  refine Or.inr ⟨d, hd, fun K N => ?_⟩
  obtain ⟨m, hm, hseed⟩ := dense_seed344 hg K B
  obtain ⟨n, hn, han, hmass⟩ := hex (Q + 8*(d*R) + (m+d*d)*Q + N + 32)
  obtain ⟨p, hc, hp, hloss⟩ := dense_parameters344 (m := m) (n := n) hC' hd Q R B
    rfl rfl rfl (by omega)
  have hb : ∀ i ∈ range n, a i ≤ C*n :=
    fun i hi => (ha (mem_range.mp hi)).le.trans han
  obtain ⟨l, ⟨x, hx⟩, hsum⟩ := dense_grow344 ha hd hB hR hm hb hseed hc hp
  have hN : 32*N ≤ n^2 := by rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
  refine ⟨n, x, l, by omega, by omega, fun k hk => ?_⟩
  obtain ⟨b, hb', he⟩ := hx k hk
  refine ⟨b.image a, ?_, ?_⟩
  · intro y hy
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hy
    exact ⟨i, mem_Ico.mp (hb' hi), rfl⟩
  · rw [sum_image (ha.injective.injOn)]
    exact he

/- ## Packets with sums divisible by a prescribed modulus -/

private theorem packet_add344 {A B S : Set ℕ} {x y : ℕ}
    (hA : A ⊆ S) (hB : B ⊆ S) (hAB : Disjoint A B)
    (hx : x ∈ subsetSums A) (hy : y ∈ subsetSums B) : x+y ∈ subsetSums S := by
  obtain ⟨s, hs, rfl⟩ := hx
  obtain ⟨t, ht, rfl⟩ := hy
  refine ⟨s ∪ t, ?_, ?_⟩
  · rw [coe_union]
    exact Set.union_subset (hs.trans hA) (ht.trans hB)
  · exact (sum_union (disjoint_left.mpr (fun _ hi hj =>
      Set.disjoint_left.mp hAB (hs hi) (ht hj)))).symm

/-- Among each block of d² terms, take d with the same residue. Their mean is an
integer and lies between the terms at the two endpoints of the block. -/
private theorem packet_block344 (a : ℕ → ℕ) (ha : StrictMono a)
    (d : ℕ) (hd : 0 < d) (i : ℕ) :
    ∃ s : Finset ℕ, ∃ w : ℕ, s ⊆ Ico (i * d^2) ((i+1) * d^2) ∧
      (∑ j ∈ s, a j) = d * w ∧ a (i * d^2) ≤ w ∧ w ≤ a ((i+1) * d^2) := by
  obtain ⟨r, hr, hcard⟩ := exists_le_card_fiber_of_mul_le_card_of_maps_to
    (s := Ico (i * d^2) ((i+1) * d^2)) (t := range d) (n := d)
    (f := fun j => a j % d) (fun j _ => mem_range.mpr (Nat.mod_lt _ hd))
    (nonempty_range_iff.mpr hd.ne') (by simp [add_mul, pow_two])
  obtain ⟨s, hs, hs'⟩ := exists_subset_card_eq hcard
  have hsub : s ⊆ Ico (i * d^2) ((i+1) * d^2) := hs.trans (filter_subset _ _)
  have hmod : (∑ j ∈ s, a j) ≡ (∑ _ ∈ s, r) [MOD d] := by
    apply Nat.ModEq.sum
    intro j hj
    exact ((mem_filter.mp (hs hj)).2).trans (Nat.mod_eq_of_lt (mem_range.mp hr)).symm
  have hdvd : d ∣ ∑ j ∈ s, a j := by
    apply Nat.modEq_zero_iff_dvd.mp
    refine hmod.trans (Nat.modEq_zero_iff_dvd.mpr ?_)
    simp [hs']
  obtain ⟨w, hw⟩ := hdvd
  refine ⟨s, w, hsub, hw, Nat.le_of_mul_le_mul_left ?_ hd, Nat.le_of_mul_le_mul_left ?_ hd⟩
  · rw [← hw]
    simpa only [hs', smul_eq_mul] using card_nsmul_le_sum s a (a (i * d^2))
      (fun j hj => ha.monotone (mem_Ico.mp (hsub hj)).1)
  · rw [← hw]
    simpa only [hs', smul_eq_mul] using sum_le_card_nsmul s a (a ((i+1) * d^2))
      (fun j hj => ha.monotone (mem_Ico.mp (hsub hj)).2.le)

/-- The last half of the preceding blocks eventually outweigh the next block. -/
private theorem packet_growth344 (a w : ℕ → ℕ) (hs : Sparse344 a) (hf : Fast344 a)
    (k : ℕ) (hk : 0 < k) (hl : ∀ i, a (i*k) ≤ w i)
    (hu : ∀ i, w i ≤ a ((i+1)*k)) :
    ∀ᶠ n : ℕ in atTop, w n ≤ ∑ i ∈ range n, w i := by
  obtain ⟨C, hC⟩ := hf
  let L := C * (4*k+1)^2
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hs L)
  filter_upwards [eventually_ge_atTop (2*(N+1))] with n hn
  let m := n / 2
  have hm : N < m := by dsimp [m]; omega
  have hsize : (n+1)*k+1 ≤ m*(4*k+1) := by
    have ht : n + 1 ≤ m*4 := by dsimp [m]; omega
    calc
      _ ≤ m*4*k + m := Nat.add_le_add (Nat.mul_le_mul_right _ ht) (by omega)
      _ = _ := by ring
  calc
    w n ≤ C * ((n+1)*k + 1)^2 := (hu n).trans (hC _)
    _ ≤ C * (m*(4*k+1))^2 := by gcongr
    _ = m * (L*m) := by dsimp [L]; ring
    _ = ∑ _ ∈ Ico m (m+m), L*m := by simp
    _ ≤ ∑ i ∈ Ico m (m+m), w i := by
      apply sum_le_sum
      intro i hi
      have hmi : m ≤ i*k := (mem_Ico.mp hi).1.trans (Nat.le_mul_of_pos_right i hk)
      exact (Nat.mul_le_mul_left L hmi).trans ((hN _ (hm.le.trans hmi)).trans (hl i))
    _ ≤ ∑ i ∈ range n, w i := by
      apply sum_le_sum_of_subset
      intro i hi
      have := (mem_Ico.mp hi).2
      apply mem_range.mpr
      dsimp [m] at this
      omega

/-- Once the interval up to the prefix total overlaps its translate by the next
weight at every step, the gap bound at that prefix remains valid thereafter. -/
private theorem packet_cover344 (w : ℕ → ℕ) (hw : ∀ n, n ≤ w n)
    (hg : ∀ᶠ n : ℕ in atTop, w n ≤ ∑ i ∈ range n, w i) :
    ∃ D : ℕ, ∀ x : ℕ, ∃ s : Finset ℕ, (∑ i ∈ s, w i) ≤ x ∧ x ≤ (∑ i ∈ s, w i)+D := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp hg
  let D := ∑ i ∈ range N, w i
  have cover : ∀ n ≥ N, ∀ x ≤ ∑ i ∈ range n, w i,
      ∃ s ⊆ range n, (∑ i ∈ s, w i) ≤ x ∧ x ≤ (∑ i ∈ s, w i)+D := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base =>
      intro x hx
      exact ⟨∅, empty_subset _, by simp, by simpa [D] using hx⟩
    | succ n hn ih =>
      intro x hx
      rw [sum_range_succ] at hx
      rw [range_add_one]
      by_cases ht : x ≤ ∑ i ∈ range n, w i
      · obtain ⟨s, hs, h₁, h₂⟩ := ih x ht
        exact ⟨s, hs.trans (subset_insert _ _), h₁, h₂⟩
      · have := hN n hn
        obtain ⟨s, hs, h₁, h₂⟩ := ih (x - w n) (by omega)
        have hns : n ∉ s := fun h => (Nat.lt_irrefl n) (mem_range.mp (hs h))
        refine ⟨insert n s, insert_subset_insert _ hs, ?_⟩
        rw [sum_insert hns]
        omega
  refine ⟨D, fun x => ?_⟩
  have hx : x ≤ ∑ i ∈ range (N+x+1), w i :=
    (hw x).trans (single_le_sum (fun _ _ => Nat.zero_le _) (mem_range.mpr (by omega)))
  obtain ⟨s, _, h⟩ := cover (N+x+1) (by omega) x hx
  exact ⟨s, h⟩

private theorem packets344 (a : ℕ → ℕ) (ha : StrictMono a)
    (hs : Sparse344 a) (hf : Fast344 a) (d : ℕ) (hd : 0 < d) :
    BoundedGaps344 {n : ℕ | n*d ∈ subsetSums (Set.range a)} := by
  choose s w hsub hsum hl hu using packet_block344 a ha d hd
  have hk : 0 < d^2 := by positivity
  have hw : ∀ i, i ≤ w i := fun i =>
    (Nat.le_mul_of_pos_right i hk).trans ((ha.id_le _).trans (hl i))
  obtain ⟨D, hD⟩ := packet_cover344 w hw (packet_growth344 a w hs hf _ hk hl hu)
  refine ⟨D, fun x => ?_⟩
  obtain ⟨t, h₁, h₂⟩ := hD x
  refine ⟨∑ i ∈ t, w i, ?_, h₁, h₂⟩
  have hdisj : (t : Set ℕ).PairwiseDisjoint s := by
    intro i _ j _ hij
    apply disjoint_left.mpr
    intro b hbi hbj
    obtain ⟨hi, hi'⟩ := mem_Ico.mp (hsub i hbi)
    obtain ⟨hj, hj'⟩ := mem_Ico.mp (hsub j hbj)
    rcases lt_or_gt_of_ne hij with h | h
    · exact (not_le_of_gt hi') ((Nat.mul_le_mul_right _ h).trans hj)
    · exact (not_le_of_gt hj') ((Nat.mul_le_mul_right _ h).trans hi)
  refine ⟨(t.biUnion s).image a, ?_, ?_⟩
  · intro b hb
    obtain ⟨j, _, rfl⟩ := mem_image.mp hb
    exact ⟨j, rfl⟩
  · rw [sum_image ha.injective.injOn, sum_biUnion hdisj, mul_comm, mul_sum]
    exact sum_congr rfl (fun i _ => (hsum i).symm)

private theorem density344 (B : Set ℕ) (hB : BoundedGaps344 B) :
    ∃ K : ℕ, 0 < K ∧ ∀ᶠ n : ℕ in atTop,
      ∃ U : Finset ℕ, (∀ x ∈ U, x ∈ B ∧ x ≤ n) ∧ 4*n+1 ≤ K*U.card := by
  classical
  obtain ⟨D, hD⟩ := hB
  refine ⟨4*(D+1), by positivity, Eventually.of_forall fun n => ?_⟩
  let U := (range (n+1)).filter (· ∈ B)
  refine ⟨U, ?_, ?_⟩
  · intro x hx
    obtain ⟨hr, hb⟩ := mem_filter.mp hx
    exact ⟨hb, Nat.le_of_lt_succ (mem_range.mp hr)⟩
  · have hcover : range (n+1) ⊆ U.biUnion (fun b => Icc b (b+D)) := by
      intro x hx
      obtain ⟨b, hb, hbx, hxb⟩ := hD x
      exact mem_biUnion.mpr ⟨b, mem_filter.mpr ⟨mem_range.mpr (hbx.trans_lt (mem_range.mp hx)), hb⟩,
        mem_Icc.mpr ⟨hbx, hxb⟩⟩
    have hcount : n+1 ≤ (D+1)*U.card := by
      calc
        n+1 = #(range (n+1)) := by simp
        _ ≤ #(U.biUnion fun b => Icc b (b+D)) := card_le_card hcover
        _ ≤ ∑ b ∈ U, #(Icc b (b+D)) := card_biUnion_le
        _ = (D+1)*U.card := by simp [Nat.add_assoc, Nat.mul_comm]
    rw [mul_assoc]
    omega

/- ## Residue representatives and extension in the dense case -/

/-- Every attainable residue is already represented in a fixed prefix, with
both the indices and the representing sums bounded by the prefix length. -/
private theorem prefix_reps344 {a : ℕ → ℕ} (ha : StrictMono a) {d : ℕ} (hd : 0 < d) :
    ∃ K : ℕ, ∀ b ∈ subsetSums (Set.range a),
      ∃ c ∈ subsetSums (a '' Set.Iio K), c ≤ K ∧ c ≡ b [MOD d] := by
  have h : ∀ᶠ K : ℕ in atTop, ∀ r ∈ range d,
      (∃ b ∈ subsetSums (Set.range a), b % d = r) →
        ∃ c ∈ subsetSums (a '' Set.Iio K), c ≤ K ∧ c % d = r := by
    apply (eventually_all_finset _).mpr
    intro r _
    by_cases hr : ∃ b ∈ subsetSums (Set.range a), b % d = r
    · obtain ⟨b, hb, hbr⟩ := hr
      filter_upwards [eventually_gt_atTop b] with K hK
      intro _
      refine ⟨b, ?_, hK.le, hbr⟩
      obtain ⟨s, hs, rfl⟩ := hb
      refine ⟨s, ?_, rfl⟩
      intro x hx
      obtain ⟨i, rfl⟩ := hs hx
      have hle : a i ≤ ∑ j ∈ s, j := single_le_sum (f := fun j : ℕ => j) (fun _ _ => Nat.zero_le _) hx
      exact ⟨i, (ha.id_le i).trans_lt (hle.trans_lt hK), rfl⟩
    · exact Eventually.of_forall (fun _ h => (hr h).elim)
  obtain ⟨K, hK⟩ := h.exists
  exact ⟨K, fun b hb => hK _ (mem_range.mpr (Nat.mod_lt b hd)) ⟨b, hb, rfl⟩⟩

private theorem prefix_next344 {a : ℕ → ℕ} (ha : StrictMono a) {n y : ℕ}
    (hy : y ∈ subsetSums (a '' Set.Iio n)) :
    y+a n ∈ subsetSums (a '' Set.Iio (n+1)) := by
  obtain ⟨s, hs, rfl⟩ := hy
  have hns : a n ∉ s := by
    intro h
    obtain ⟨j, hj, he⟩ := hs h
    exact (ha (show j < n from hj)).ne he
  refine ⟨insert (a n) s, ?_, ?_⟩
  · intro x hx
    rcases mem_insert.mp hx with rfl | h
    · exact ⟨n, Nat.lt_succ_self n, rfl⟩
    · exact Set.image_mono (Set.Iio_subset_Iio (Nat.le_succ n)) (hs h)
  · rw [sum_insert hns, Nat.add_comm]

/-- A fresh term acts by a permutation on the represented residues. Iterating
addition d-1 times gives the inverse translation. -/
private theorem prefix_back344 {a : ℕ → ℕ} (ha : StrictMono a) {d : ℕ} (hd : 0 < d)
    {K i : ℕ} (hK : ∀ b ∈ subsetSums (Set.range a),
      ∃ c ∈ subsetSums (a '' Set.Iio K), c ≤ K ∧ c ≡ b [MOD d])
    (hi : K ≤ i) {b : ℕ} (hb : b ∈ subsetSums (Set.range a)) :
    ∃ c ∈ subsetSums (Set.range a), c+a i ≡ b [MOD d] := by
  have aux (t : ℕ) : ∃ c ∈ subsetSums (Set.range a), c ≡ b+t*a i [MOD d] := by
    induction t with
    | zero => exact ⟨b, hb, by simpa using Nat.ModEq.refl (n := d) b⟩
    | succ t ih =>
      obtain ⟨u, hu, he⟩ := ih
      obtain ⟨v, hv, _, hvu⟩ := hK u hu
      have hv' : v ∈ subsetSums (a '' Set.Iio i) :=
        subsetSums_mono (Set.image_mono (Set.Iio_subset_Iio hi)) hv
      refine ⟨v+a i, subsetSums_mono (Set.image_subset_range _ _) (prefix_next344 ha hv'), ?_⟩
      rw [Nat.succ_mul, ← Nat.add_assoc]
      exact (hvu.trans he).add_right _
  obtain ⟨c, hc, he⟩ := aux (d-1)
  refine ⟨c, hc, (he.add_right (a i)).trans ?_⟩
  rw [Nat.add_assoc, ← Nat.succ_mul, show (d-1).succ = d by omega]
  simp

/-- Extend the covered interval one term at a time. Its width at stage i
can be taken to be the integer part of (i²+2)/2. -/
private theorem prefix_extend344 {a : ℕ → ℕ} (ha : StrictMono a) (ha₀ : 0 < a 0)
    {d : ℕ} (hd : 0 < d) {K n x l : ℕ}
    (hK : ∀ b ∈ subsetSums (Set.range a),
      ∃ c ∈ subsetSums (a '' Set.Iio K), c ≤ K ∧ c ≡ b [MOD d])
    (hKn : K ≤ n) (hbound : ∀ i ≥ n, 2 * a i ≤ i^2 + 2)
    (hspan : n^2 + 2*K + 2 ≤ 2 * (l*d))
    (hap : ∀ k : ℕ, k ≤ l → x + k*d ∈ subsetSums (a '' Set.Ico K n)) :
    IsSubcomplete (Set.range a) := by
  have ha' : ∀ i : ℕ, i+1 ≤ a i := by
    intro i
    induction i with
    | zero => exact ha₀
    | succ i ih => exact Nat.succ_le_of_lt (ih.trans_lt (ha (Nat.lt_succ_self i)))
  have cover : ∀ i ≥ n, ∀ y : ℕ, x+K ≤ y → 2*y ≤ 2*(x+K)+i^2+2 →
      ∀ b ∈ subsetSums (Set.range a), y ≡ x+b [MOD d] →
        y ∈ subsetSums (a '' Set.Iio i) := by
    intro i hi
    induction i, hi using Nat.le_induction with
    | base =>
      intro y h₁ h₂ b hb he
      obtain ⟨c, hc, hcK, hcb⟩ := hK b hb
      have hxy : x+c ≤ y := by omega
      obtain ⟨k, hk⟩ := (Nat.modEq_iff_dvd' hxy).mp ((hcb.add_left x).trans he.symm)
      rw [Nat.mul_comm] at hk
      have hkl : k ≤ l := Nat.le_of_mul_le_mul_right (by omega) hd
      have hy : y = c+(x+k*d) := by omega
      rw [hy]
      refine packet_add344 (Set.image_mono (Set.Iio_subset_Iio hKn)) ?_ ?_ hc (hap k hkl)
      · exact Set.image_mono (fun _ hj => hj.2)
      · exact (Set.disjoint_image_iff ha.injective).mpr
          (Set.disjoint_left.mpr (fun _ hj hj' => (not_le_of_gt hj) hj'.1))
    | succ i hi ih =>
      intro y h₁ h₂ b hb he
      by_cases hy : 2*y ≤ 2*(x+K)+i^2+2
      · exact subsetSums_mono (Set.image_mono (Set.Iio_subset_Iio (Nat.le_succ i)))
          (ih y h₁ hy b hb he)
      · have haᵢ := hbound i hi
        have hay : a i ≤ y := by omega
        obtain ⟨c, hc, hcb⟩ := prefix_back344 ha hd hK (hKn.trans hi) hb
        have hmod : y-a i ≡ x+c [MOD d] := by
          apply Nat.ModEq.add_right_cancel' (a i)
          rw [Nat.sub_add_cancel hay, Nat.add_assoc]
          exact he.trans (hcb.symm.add_left _)
        have hlow : x+K ≤ y-a i := by omega
        have hhigh : 2*(y-a i) ≤ 2*(x+K)+i^2+2 := by
          have hs : (i+1)^2 = i^2 + 2*i + 1 := by ring
          have := ha' i
          omega
        simpa only [Nat.sub_add_cancel hay] using
          prefix_next344 ha (ih _ hlow hhigh c hc hmod)
  refine ⟨x+K*d, d, hd, fun k => ?_⟩
  let y := x+K*d+k*d
  have hlow : x+K ≤ y := by
    have := Nat.le_mul_of_pos_right K hd
    dsimp [y]
    omega
  have hhigh : 2*y ≤ 2*(x+K)+(n+2*y)^2+2 := by nlinarith
  have hmod : y ≡ x+0 [MOD d] := by
    dsimp [y]
    rw [Nat.add_assoc, ← Nat.add_mul]
    exact (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left d _)).add_left _
  exact subsetSums_mono (Set.image_subset_range _ _)
    (cover (n+2*y) (by omega) y hlow hhigh 0 (zero_mem_subsetSums _) hmod)

private theorem dense344 (a : ℕ → ℕ) (ha : StrictMono a) (ha₀ : 0 < a 0)
    (h : ∀ᶠ n : ℕ in atTop, 2 * a n ≤ n^2 + 2)
    (hns : ¬ Sparse344 a) : IsSubcomplete (Set.range a) := by
  rcases dense_prefix344 a ha ha₀ hns with hdone | ⟨d, hd, hprog⟩
  · exact hdone
  obtain ⟨K, hK⟩ := prefix_reps344 ha hd
  obtain ⟨M, hM⟩ := eventually_atTop.mp h
  obtain ⟨n, x, l, hn, hspan, hap⟩ := hprog K (M+2*K+2)
  exact prefix_extend344 ha ha₀ hd hK (by omega) (fun i hi => hM _ (by omega))
    (by omega) hap

/- ## Separated fractional parts at record denominators -/

section Block344

private noncomputable def err344 (α : ℝ) (k : ℕ) := k*α - round (k*α)

/-- For arbitrarily large q the first q multiples have spacing at least 1/(2q)
modulo one. The determinant of two distinct rational approximations is integral. -/
private theorem record344 (α : ℝ) (hi : Irrational α) (N : ℕ) :
    ∃ q : ℕ, N < q ∧ ∀ k : ℕ, 0 < k → k < q →
      ∀ z : ℤ, 1 ≤ 2*(q:ℝ)*|(k:ℝ)*α-z| := by
  classical
  obtain ⟨r,hr,hmin⟩ := exists_min_image (Icc 1 (N+1)) (fun n => |err344 α n|)
    ⟨1,by simp⟩
  have hr0 : 0 < r := (mem_Icc.mp hr).1
  have hpos : 0 < |err344 α r| :=
    abs_pos.mpr (sub_ne_zero.mpr ((hi.natCast_mul hr0.ne').ne_int _))
  obtain ⟨n,hn⟩ := exists_nat_gt (1 / |err344 α r|)
  have hn0 : 0 < n := Nat.cast_pos.mp (lt_trans (by positivity) hn)
  obtain ⟨j,hj,_,hj'⟩ := Real.exists_nat_abs_mul_sub_round_le α hn0
  have hex : ∃ q : ℕ, 0 < q ∧ |err344 α q| < |err344 α r| := by
    refine ⟨j,hj,hj'.trans_lt ?_⟩
    rw [div_lt_iff₀ (by positivity)]
    nlinarith only [(div_lt_iff₀ hpos).mp hn,hpos]
  let q := Nat.find hex
  obtain ⟨hq,hq'⟩ := Nat.find_spec hex
  change 0 < q at hq
  change |err344 α q| < |err344 α r| at hq'
  have hN : N < q := by
    by_contra! hh
    exact hq'.not_ge (hmin q (mem_Icc.mpr ⟨hq,by omega⟩))
  refine ⟨q,hN,?_⟩
  intro k hk hkq z
  have hrk : |err344 α r| ≤ |err344 α k| :=
    not_lt.mp (fun he => hkq.not_ge (Nat.find_min' hex ⟨hk,he⟩))
  have hsmall : |err344 α q| < |(k:ℝ)*α-z| :=
    hq'.trans_le (hrk.trans (round_le _ _))
  let Z : ℤ := (q:ℤ)*z - (k:ℤ)*round (q*α)
  have hdet : (Z:ℝ) = k*err344 α q - q*((k:ℝ)*α-z) := by
    unfold Z err344
    push_cast
    ring
  have hk0 : 0 < (k:ℝ) := by exact_mod_cast hk
  have hk' : (k:ℝ) < q := by exact_mod_cast hkq
  have hcmp : |(k:ℝ)*err344 α q| < |(q:ℝ)*((k:ℝ)*α-z)| := by
    rw [abs_mul,abs_mul,abs_of_pos hk0,abs_of_pos (hk0.trans hk')]
    exact (mul_lt_mul_of_pos_left hsmall hk0).trans_le
      (mul_le_mul_of_nonneg_right hk'.le (abs_nonneg _))
  have hZ : Z ≠ 0 := by
    intro h
    rw [h,Int.cast_zero] at hdet
    exact hcmp.ne (congrArg abs (sub_eq_zero.mp hdet.symm))
  have hle : (1:ℝ) ≤ |(Z:ℝ)| := by
    exact_mod_cast (show (1:ℤ) ≤ |Z| by have := abs_pos.mpr hZ; omega)
  rw [hdet] at hle
  have ht := hle.trans (abs_sub _ _)
  have hm := (hk0.trans hk')
  rw [abs_mul (q:ℝ),abs_of_pos hm] at ht hcmp
  linarith

/-- At most 2k of the 8k separated points can have error below k/(2q). -/
private theorem many_errors344 (F : Finset ℕ) (k q : ℕ) (α : ℝ)
    (_hk : 0 < k) (hsize : F.card = 8*k) (hq : ∀ x ∈ F, x < q)
    (hsep : ∀ j : ℕ, 0 < j → j < q → ∀ z : ℤ, 1 ≤ 2*(q:ℝ)*|(j:ℝ)*α-z|) :
    6*(k:ℝ)*k ≤ 2*(q:ℝ)*(∑ x ∈ F, |err344 α x|) := by
  let g := fun x : ℕ => 2*(q:ℝ)*err344 α x
  have hs (a b : ℕ) (hab : a < b) (hb : b ∈ F) : 1 ≤ |g b - g a| := by
    have h := hsep (b-a) (by omega) (by have := hq b hb; omega)
      (round (b*α) - round (a*α))
    rw [Nat.cast_sub hab.le, Int.cast_sub] at h
    unfold g err344
    rw [← mul_sub, abs_mul, abs_of_nonneg (show (0:ℝ) ≤ 2*q by positivity)]
    rw [show b*α-(round (b*α):ℝ) - (a*α-(round (a*α):ℝ)) =
      ((b:ℝ)-a)*α - ((round (b*α):ℝ)-(round (a*α):ℝ)) by ring]
    exact h
  let D := F.filter fun x => |g x| < k
  let f := fun x => ⌊g x + k⌋₊
  have hfloor (x : ℕ) (hx : x ∈ D) :
      (f x:ℝ) ≤ g x + k ∧ g x + k < (f x:ℝ)+1 ∧ (f x:ℝ) < 2*k := by
    obtain ⟨h₁,h₂⟩ := abs_lt.mp (mem_filter.mp hx).2
    have hh : (f x:ℝ) ≤ g x + k := Nat.floor_le (by linarith)
    exact ⟨hh,Nat.lt_floor_add_one _,by linarith⟩
  have hd : D.card ≤ 2*k := by
    rw [← card_range (2*k)]
    apply card_le_card_of_injOn f
    · intro x hx
      apply mem_range.mpr
      exact_mod_cast (hfloor x hx).2.2
    · intro x hx y hy he
      obtain ⟨hx₁,hx₂,_⟩ := hfloor x hx
      obtain ⟨hy₁,hy₂,_⟩ := hfloor y hy
      rw [he] at hx₁ hx₂
      rcases lt_trichotomy x y with h|h|h
      · exact False.elim ((hs x y h (mem_filter.mp hy).1).not_gt (abs_lt.mpr
          ⟨by linarith,by linarith⟩))
      · exact h
      · exact False.elim ((hs y x h (mem_filter.mp hx).1).not_gt (abs_lt.mpr
          ⟨by linarith,by linarith⟩))
  have hd' : 6*k ≤ (F \ D).card := by
    rw [card_sdiff_of_subset (show D ⊆ F from filter_subset ..)]
    omega
  calc
    _ ≤ ∑ _ ∈ F \ D, (k:ℝ) := by
      rw [sum_const,nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact_mod_cast hd'
    _ ≤ ∑ x ∈ F \ D, |g x| := by
      apply sum_le_sum
      intro x hx
      obtain ⟨h,h'⟩ := mem_sdiff.mp hx
      exact not_lt.mp (fun hg => h' (mem_filter.mpr ⟨h,hg⟩))
    _ ≤ ∑ x ∈ F, |g x| := sum_le_sum_of_subset_of_nonneg sdiff_subset (fun _ _ _ => abs_nonneg _)
    _ = _ := by
      rw [mul_sum]
      apply sum_congr rfl
      intro x _
      exact (abs_mul _ _).trans (by rw [abs_of_nonneg (show (0:ℝ) ≤ 2*q by positivity)])

/-- If every subset sum is close to an integer, adding one term at a time
shows that rounding is additive. Split the errors by sign to control absolute values. -/
private theorem no_block344 (α δ : ℝ) (_hδ : 0 < δ) (hδ' : δ ≤ 1/4)
    (A : Set ℕ) (h : ∀ s ∈ subsetSums A, |err344 α s| < δ)
    (F : Finset ℕ) (hF : (↑F : Set ℕ) ⊆ A) :
    (∑ x ∈ F, |err344 α x|) ≤ 2*δ := by
  have hadd (S : Finset ℕ) (hS : (↑S : Set ℕ) ⊆ A) :
      (∑ x ∈ S, err344 α x) = err344 α (S.sum id) := by
    induction S using Finset.induction_on with
    | empty => simp [err344]
    | @insert a S ha ih =>
      have hS' : (↑S : Set ℕ) ⊆ A := fun _ h => hS (mem_insert_of_mem h)
      have hx : |err344 α a| < δ := h _ ⟨{a},by
        simpa using hS (show a ∈ (↑(insert a S) : Set ℕ) from mem_insert_self ..), by simp⟩
      have hy : |err344 α (S.sum id)| < δ := h _ ⟨S,hS',rfl⟩
      rw [sum_insert ha,sum_insert ha,ih hS']
      let b := S.sum id
      change err344 α a + err344 α b = err344 α (a+b)
      change |err344 α b| < δ at hy
      have hr : round (((a+b:ℕ):ℝ)*α) = round (a*α) + round (b*α) := by
        obtain ⟨h₁,h₂⟩ := abs_lt.mp hx
        obtain ⟨h₃,h₄⟩ := abs_lt.mp hy
        unfold err344 at h₁ h₂ h₃ h₄
        rw [round_eq_iff]
        push_cast
        constructor <;> linarith
      unfold err344
      rw [hr]
      push_cast
      ring
  have hsum (S : Finset ℕ) (hS : S ⊆ F) : |∑ x ∈ S, err344 α x| < δ := by
    have hm : (↑S : Set ℕ) ⊆ A := fun _ hx => hF (hS hx)
    rw [hadd S hm]
    exact h _ ⟨S,hm,rfl⟩
  let S := F.filter fun x => 0 ≤ err344 α x
  have hp : (∑ x ∈ S, |err344 α x|) = ∑ x ∈ S, err344 α x :=
    sum_congr rfl (fun _ hx => abs_of_nonneg (mem_filter.mp hx).2)
  have hn : (∑ x ∈ F \ S, |err344 α x|) = -(∑ x ∈ F \ S, err344 α x) := by
    rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro x hx
    obtain ⟨hx,h'⟩ := mem_sdiff.mp hx
    exact abs_of_neg (lt_of_not_ge (fun hh => h' (mem_filter.mpr ⟨hx,hh⟩)))
  have hs : S ⊆ F := filter_subset ..
  rw [← sum_sdiff hs,hp,hn]
  linarith only [(abs_lt.mp (hsum S hs)).2,(abs_lt.mp (hsum (F \ S) sdiff_subset)).1]

private theorem block_scale344 {C : ℕ} (hC : 0 < C) (K q : ℕ)
    (h : C*(K+8*(K+1)+1)^2 < q) :
    ∃ k, K < k ∧ C*(K+8*k+1)^2 < q ∧ q ≤ C*(20*k)^2 := by
  have hex : ∃ j : ℕ, q ≤ C*(K+8*(j+1)+1)^2 := by
    refine ⟨q,?_⟩
    have ht : 0 < K+8*(q+1)+1 := by omega
    calc
      q ≤ K+8*(q+1)+1 := by omega
      _ ≤ (K+8*(q+1)+1)^2 := by rw [sq]; exact Nat.le_mul_of_pos_left _ ht
      _ ≤ _ := Nat.le_mul_of_pos_left _ hC
  let k := Nat.find hex
  have hu : q ≤ C*(K+8*(k+1)+1)^2 := Nat.find_spec hex
  have hk : K < k := by
    by_contra! h₀
    have hh : K+8*(k+1)+1 ≤ K+8*(K+1)+1 := by omega
    exact h.not_ge (hu.trans (Nat.mul_le_mul_left C (Nat.pow_le_pow_left hh _)))
  refine ⟨k,hk,?_,hu.trans (Nat.mul_le_mul_left C (Nat.pow_le_pow_left (by omega) _))⟩
  by_contra! hn
  have h' : q ≤ C*(K+8*((k-1)+1)+1)^2 := by rwa [Nat.sub_add_cancel (by omega : 1 ≤ k)]
  have : k ≤ k-1 := Nat.find_min' hex h'
  omega

private theorem far_sum344 (a : ℕ → ℕ) (ha : StrictMono a) (hf : Fast344 a)
    (α : ℝ) (hi : Irrational α) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1/4 ∧ ∀ K : ℕ, ∃ s ∈ subsetSums (a '' Set.Ici K),
      δ ≤ |err344 α s| := by
  obtain ⟨D,hD⟩ := hf
  let C := D+1
  have hC : 0 < C := Nat.succ_pos _
  have hC' : (1:ℝ) ≤ C := by exact_mod_cast hC
  have hC0 : 0 < (C:ℝ) := by linarith
  let δ := 1/(1000*(C:ℝ))
  have hδ : 0 < δ := by unfold δ; positivity
  have hδ' : δ ≤ 1/4 := by unfold δ; rw [div_le_iff₀ (by positivity)]; linarith
  refine ⟨δ,hδ,hδ',?_⟩
  intro K
  obtain ⟨q,hq,hsep⟩ := record344 α hi (C*(K+8*(K+1)+1)^2)
  obtain ⟨k,hk,h₁,h₂⟩ := block_scale344 hC K q hq
  let F := (Ico K (K+8*k)).image a
  have hsize : F.card = 8*k := by
    unfold F
    rw [card_image_of_injective _ ha.injective,Nat.card_Ico]
    omega
  have hsub : (↑F : Set ℕ) ⊆ a '' Set.Ici K := by
    intro x hx
    obtain ⟨i,hi,e⟩ := mem_image.mp hx
    exact ⟨i,(mem_Ico.mp hi).1,e⟩
  have hsmall (x : ℕ) (hx : x ∈ F) : x < q := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    have hh := (mem_Ico.mp hi).2
    exact lt_of_le_of_lt ((hD _).trans (Nat.mul_le_mul (Nat.le_succ _) (Nat.pow_le_pow_left
      (Nat.add_le_add_right hh.le 1) _))) h₁
  have hmany := many_errors344 F k q α (by omega) hsize hsmall hsep
  by_contra! h
  have hsum := no_block344 _ _ hδ hδ' _ h F hsub
  have hk0 : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hq' : (q:ℝ) ≤ C*(20*(k:ℝ))^2 := by exact_mod_cast h₂
  have hcost : (6:ℝ)*k*k ≤ 2*(C*(20*(k:ℝ))^2)*(2*δ) := hmany.trans
    (mul_le_mul (by linarith) hsum (sum_nonneg fun _ _ => abs_nonneg _) (by positivity))
  unfold δ at hcost
  field_simp at hcost
  nlinarith

private theorem norm_half344 (α : ℝ) (s : ℕ) :
    ‖(1 + phase344 α s)/2‖ = Real.cos (Real.pi * |err344 α s|) := by
  let z := (-Real.pi * err344 α s : ℝ)
  have hper : Complex.exp ((z:ℂ)*Complex.I + (z:ℂ)*Complex.I) = phase344 α s := by
    have hv := Complex.exp_int_mul_two_pi_mul_I (round (s*α))
    rw [← mul_one (phase344 α s), ← hv]
    unfold phase344
    rw [← Complex.exp_add]
    congr 1
    unfold z err344
    push_cast
    ring
  have hc : (1+phase344 α s)/2 =
      Complex.exp ((z:ℂ)*Complex.I) * (Real.cos z:ℂ) := by
    rw [Complex.ofReal_cos, Complex.cos, ← mul_div_assoc, mul_add, ← Complex.exp_add,
      ← Complex.exp_add, hper, neg_mul, add_neg_cancel, Complex.exp_zero, add_comm]
  rw [hc, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  have hπ := Real.pi_pos
  have hz : Real.cos z = Real.cos (Real.pi * |err344 α s|) := by
    rw [← Real.cos_abs z]
    unfold z
    rw [abs_mul,abs_neg,abs_of_pos hπ]
  have he : |err344 α s| ≤ 1/2 := abs_sub_round _
  rw [hz, abs_of_nonneg]
  apply Real.cos_nonneg_of_mem_Icc
  constructor
  · nlinarith [abs_nonneg (err344 α s)]
  · nlinarith

private theorem block344 (a : ℕ → ℕ) (ha : StrictMono a) (hf : Fast344 a)
    (α : ℝ) (hirr : Irrational α) :
    ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧ ∀ K : ℕ, ∃ s : ℕ, s ∈ subsetSums (a '' Set.Ici K) ∧
      ‖(1 + phase344 α s)/2‖ ≤ ρ := by
  obtain ⟨δ,hδ,hδ',h⟩ := far_sum344 a ha hf α hirr
  have hπ := Real.pi_pos
  refine ⟨Real.cos (Real.pi*δ), ?_, ?_, ?_⟩
  · exact Real.cos_nonneg_of_mem_Icc ⟨by nlinarith,by nlinarith⟩
  · simpa using Real.cos_lt_cos_of_nonneg_of_le_pi (x:=0) (y:=Real.pi*δ)
      le_rfl (by nlinarith) (by positivity)
  · intro K
    obtain ⟨s,hs,hse⟩ := h K
    refine ⟨s,hs,?_⟩
    rw [norm_half344]
    have he : |err344 α s| ≤ 1/2 := abs_sub_round _
    exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by nlinarith)
      (mul_le_mul_of_nonneg_left hse hπ.le)

end Block344

/- ## Damping a finite family of irrational frequencies -/

-- A list of block sums is usable if choosing any of the blocks gives a genuine
-- subset sum of the original sequence.
private def Usable344 (a : ℕ → ℕ) (w : List ℕ) : Prop :=
  ∀ t : List ℕ, t.Sublist w → t.sum ∈ subsetSums (Set.range a)

private theorem usable_cons344 {a : ℕ → ℕ} (ha : StrictMono a) {w : List ℕ}
    (hw : Usable344 a w) {s : ℕ} (hs : s ∈ subsetSums (a '' Set.Ici (w.sum + 1))) :
    Usable344 a (s :: w) := by
  intro t ht
  cases ht with
  | cons _ hu => exact hw _ hu
  | cons_cons _ hu =>
    rename_i u
    obtain ⟨A, hA, hAs⟩ := hs
    obtain ⟨B, hB, hBu⟩ := hw _ hu
    have hdisj : Disjoint A B := by
      refine Finset.disjoint_left.mpr ?_
      intro x hx hy
      obtain ⟨j, hj, rfl⟩ := hA hx
      have hj' : w.sum < a j := lt_of_lt_of_le (Nat.lt_of_succ_le hj) (ha.id_le j)
      have hj'' : a j ≤ u.sum := by
        rw [hBu]
        exact Finset.single_le_sum (f := fun i : ℕ => i) (fun i _ => Nat.zero_le i) hy
      exact hj'.not_ge (hj''.trans (hu.sum_le_sum fun i _ => Nat.zero_le i))
    refine ⟨A ∪ B, ?_, ?_⟩
    · intro x hx
      rcases Finset.mem_union.mp hx with hx | hx
      · obtain ⟨j, _, rfl⟩ := hA hx
        exact ⟨j, rfl⟩
      · exact hB hx
    · rw [List.sum_cons, hAs, hBu, Finset.sum_union hdisj]

private theorem smoothing_phase_norm344 (β : ℝ) (x : ℕ) : ‖phase344 β x‖ = 1 := by
  unfold phase344
  rw [Complex.norm_exp]
  simp [Complex.mul_re, Complex.mul_im]

private theorem smoothing_phase_rat344 (q : ℚ) (k : ℕ) :
    phase344 q (k * q.den) = 1 := by
  unfold phase344
  rw [Complex.ofReal_ratCast, Rat.cast_def, Nat.cast_mul]
  have hd : (q.den : ℂ) ≠ 0 := by exact_mod_cast q.den_pos.ne'
  convert Complex.exp_int_mul_two_pi_mul_I (-q.num * k) using 2
  push_cast
  field_simp

private theorem smooth_cons_norm344 (w : List ℕ) (β : ℝ) (s : ℕ) :
    ‖smooth344 (s :: w) β‖ = ‖(1 + phase344 β s)/2‖ * ‖smooth344 w β‖ := by
  rw [smooth344, List.map_cons, List.prod_cons, norm_mul, smooth344]

private theorem smooth_cons_le344 (w : List ℕ) (β : ℝ) (s : ℕ) :
    ‖smooth344 (s :: w) β‖ ≤ ‖smooth344 w β‖ := by
  rw [smooth_cons_norm344]
  refine mul_le_of_le_one_left (norm_nonneg _) ?_
  rw [norm_div]
  have hi := norm_add_le (1 : ℂ) (phase344 β s)
  rw [norm_one, smoothing_phase_norm344] at hi
  norm_num
  linarith

private theorem smooth_norm_le344 (w : List ℕ) (β : ℝ) : ‖smooth344 w β‖ ≤ 1 := by
  induction w with
  | nil => simp [smooth344]
  | cons s w ih => exact (smooth_cons_le344 w β s).trans ih

private theorem smooth_continuous344 (w : List ℕ) : Continuous (smooth344 w) := by
  induction w with
  | nil => exact (continuous_const : Continuous (fun _ : ℝ => (1 : ℂ)))
  | cons s w ih =>
    have he : smooth344 (s :: w) = fun β => ((1 + phase344 β s)/2) * smooth344 w β := by
      funext β
      rw [smooth344, List.map_cons, List.prod_cons, smooth344]
    rw [he]
    exact Continuous.mul (by unfold phase344; fun_prop) ih

-- Each new block contracts the chosen frequency by ρ, and can only decrease
-- the smoothing factor at any other frequency.
private theorem amplify344 {a : ℕ → ℕ} (ha : StrictMono a)
    {α ρ : ℝ} (hρ : 0 ≤ ρ)
    (hb : ∀ K : ℕ, ∃ s : ℕ, s ∈ subsetSums (a '' Set.Ici K) ∧
      ‖(1 + phase344 α s)/2‖ ≤ ρ)
    {w : List ℕ} (hw : Usable344 a w) (m : ℕ) :
    ∃ v : List ℕ, Usable344 a v ∧ ‖smooth344 v α‖ ≤ ρ^m ∧
      ∀ β : ℝ, ‖smooth344 v β‖ ≤ ‖smooth344 w β‖ := by
  induction m with
  | zero => exact ⟨w, hw, by rw [pow_zero]; exact smooth_norm_le344 w α, fun _ => le_rfl⟩
  | succ m ih =>
    obtain ⟨v, hv, hvα, hvβ⟩ := ih
    obtain ⟨s, hs, hsα⟩ := hb (v.sum + 1)
    refine ⟨s :: v, usable_cons344 ha hv hs, ?_, ?_⟩
    · rw [smooth_cons_norm344, pow_succ']
      exact mul_le_mul hsα hvα (norm_nonneg _) hρ
    · exact fun β => (smooth_cons_le344 v β s).trans (hvβ β)

private theorem smoothing344 (a : ℕ → ℕ) (ha : StrictMono a) (hf : Fast344 a)
    (K : ℕ) (θ : ℕ → Fin K → ℝ) (hθ : ∀ n i, θ n i ∈ Set.Icc (0:ℝ) 1)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ d : ℕ, 0 < d ∧ ∀ H N : ℕ, ∃ n : ℕ, N ≤ n ∧ ∃ w : List ℕ,
      w.sum + H*d ≤ n ∧
      (∀ t : List ℕ, t.Sublist w → t.sum ∈ subsetSums (Set.range a)) ∧
      ∀ i : Fin K, ∀ k : ℕ, k ≤ H →
        ‖smooth344 w (θ n i) * (phase344 (θ n i) (k*d) - 1)‖ ≤ ε := by
  have hθ' : ∀ n, θ n ∈ Set.Icc (0 : Fin K → ℝ) 1 :=
    fun n => ⟨fun i => (hθ n i).1, fun i => (hθ n i).2⟩
  obtain ⟨α, _, φ, hφ, hlim⟩ := isCompact_Icc.tendsto_subseq hθ'
  -- At the limits, one step d and one fixed list suffice for all k.
  have hfin : ∀ S : Finset (Fin K), ∃ d : ℕ, 0 < d ∧ ∃ w : List ℕ, Usable344 a w ∧
      ∀ i ∈ S, ∀ k : ℕ,
        ‖smooth344 w (α i) * (phase344 (α i) (k*d) - 1)‖ < ε := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      refine ⟨1, one_pos, [], ?_, by simp⟩
      intro t ht
      rw [List.sublist_nil.mp ht, List.sum_nil]
      exact zero_mem_subsetSums _
    | @insert i S _ ih =>
      obtain ⟨d, hd, w, hw, hwS⟩ := ih
      by_cases hirr : Irrational (α i)
      · obtain ⟨ρ, hρ, hρ', hb⟩ := block344 a ha hf (α i) hirr
        obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (half_pos hε) hρ'
        obtain ⟨v, hv, hvi, hvw⟩ := amplify344 ha hρ hb hw m
        refine ⟨d, hd, v, hv, ?_⟩
        intro j hj k
        rcases Finset.mem_insert.mp hj with rfl | hj
        · rw [norm_mul]
          have htwo := norm_sub_le (phase344 (α j) (k*d)) 1
          rw [smoothing_phase_norm344, norm_one] at htwo
          exact (mul_le_mul_of_nonneg_left htwo (norm_nonneg _)).trans_lt (by
            linarith [hvi.trans_lt hm])
        · specialize hwS j hj k
          rw [norm_mul] at hwS ⊢
          exact (mul_le_mul_of_nonneg_right (hvw _) (norm_nonneg _)).trans_lt hwS
      · obtain ⟨q, hq⟩ := exists_rat_of_not_irrational hirr
        refine ⟨d*q.den, Nat.mul_pos hd q.den_pos, w, hw, ?_⟩
        intro j hj k
        rcases Finset.mem_insert.mp hj with rfl | hj
        · rw [hq, ← Nat.mul_assoc, smoothing_phase_rat344, sub_self, mul_zero, norm_zero]
          exact hε
        · rw [Nat.mul_comm d q.den, ← Nat.mul_assoc]
          exact hwS j hj (k*q.den)
  obtain ⟨d, hd, w, hw, hbound⟩ := hfin Finset.univ
  refine ⟨d, hd, ?_⟩
  intro H N
  -- Continuity transfers finitely many of these strict bounds simultaneously.
  have hev : ∀ᶠ m : ℕ in atTop, ∀ i : Fin K, ∀ k ∈ Finset.Iic H,
      ‖smooth344 w (θ (φ m) i) * (phase344 (θ (φ m) i) (k*d) - 1)‖ ≤ ε := by
    refine eventually_all.mpr fun i => (eventually_all_finset _).mpr fun k _ => ?_
    have hc : Continuous (fun β : ℝ => ‖smooth344 w β * (phase344 β (k*d) - 1)‖) := by
      exact ((smooth_continuous344 w).mul (by unfold phase344; fun_prop)).norm
    exact (hc.continuousAt.tendsto.comp (tendsto_pi_nhds.mp hlim i)).eventually_le_const
      (hbound i (Finset.mem_univ i) k)
  obtain ⟨m, hm, hmN, hmw⟩ :=
    (hev.and ((hφ.tendsto_atTop.eventually_ge_atTop N).and
      (hφ.tendsto_atTop.eventually_ge_atTop (w.sum + H*d)))).exists
  exact ⟨φ m, hmN, w, hmw, hw, fun i k hk => hm i k (Finset.mem_Iic.mpr hk)⟩

/- ## Finite Fourier analysis with explicit normalization -/

private noncomputable def coeff344 (U : Finset ℕ) (m r : ℕ) : ℂ :=
  (∑ x ∈ U, phase344 ((r:ℝ)/m) x) / m

private noncomputable def wave344 (U V W : Finset ℕ) (m : ℕ) (w : List ℕ) (t : ℕ) : ℂ :=
  ∑ r ∈ range m, coeff344 U m r * coeff344 V m r * coeff344 W m r *
    smooth344 w ((r:ℝ)/m) * phase344 (-((r:ℝ)/m)) t

section Character344

open scoped ComplexConjugate

private theorem character344 (m r : ℕ) (hr : 0 < r) (hrm : r < m) :
    ∑ t ∈ range m, phase344 (-((r:ℝ)/m)) t = 0 := by
  let z := Complex.exp (2 * (Real.pi:ℂ) * Complex.I / m)
  have hz : IsPrimitiveRoot z m := Complex.isPrimitiveRoot_exp m (by omega)
  have hn : z^r ≠ 1 := fun h => hrm.not_ge (Nat.le_of_dvd hr ((hz.pow_eq_one_iff_dvd r).mp h))
  have hzero : ∑ t ∈ range m, (z^r)^t = 0 := by
    apply (mul_eq_zero.mp _).resolve_right (sub_ne_zero.mpr hn)
    rw [geom_sum_mul, ← pow_mul, Nat.mul_comm, pow_mul, hz.pow_eq_one, one_pow, sub_self]
  refine Eq.trans ?_ hzero
  apply sum_congr rfl
  intro t _
  unfold phase344 z
  rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

private theorem phase_flip344 (θ : ℝ) (x : ℕ) :
    conj (phase344 θ x) = phase344 (-θ) x := by
  unfold phase344
  rw [← Complex.exp_conj]
  congr 1
  simp [map_ofNat]

private theorem phase_add344 (θ : ℝ) (x y : ℕ) :
    phase344 θ (x+y) = phase344 θ x * phase344 θ y := by
  rw [phase344,phase344,phase344,Nat.cast_add,mul_add,Complex.exp_add]

private theorem phase_pair344 (m x y : ℕ) (hx : x < m) (hy : y < m) :
    ∑ r ∈ range m, phase344 ((r:ℝ)/m) x * phase344 (-((r:ℝ)/m)) y =
      if x = y then (m:ℂ) else 0 := by
  have hsmall (u v : ℕ) (hu : u < v) (hv : v < m) :
      ∑ r ∈ range m, phase344 ((r:ℝ)/m) u * phase344 (-((r:ℝ)/m)) v = 0 := by
    refine Eq.trans ?_ (character344 m (v-u) (by omega) (by omega))
    apply sum_congr rfl
    intro r _
    unfold phase344
    rw [← Complex.exp_add,Nat.cast_sub hu.le]
    congr 1
    push_cast
    ring
  rcases lt_trichotomy x y with h|h|h
  · exact (hsmall _ _ h hy).trans (if_neg h.ne).symm
  · subst y
    rw [if_pos rfl]
    have he (r : ℕ) : phase344 ((r:ℝ)/m) x * phase344 (-((r:ℝ)/m)) x = 1 := by
      unfold phase344
      rw [← Complex.exp_add, Complex.ofReal_neg]
      convert Complex.exp_zero using 2
      ring
    simp [he]
  · have hl := congrArg (fun z : ℂ => conj z) (hsmall _ _ h hx)
    simp only [map_sum,map_mul,phase_flip344,neg_neg,map_zero] at hl
    rw [if_neg h.ne.symm]
    exact (sum_congr rfl (fun _ _ => mul_comm ..)).trans hl

private theorem parseval344 (U : Finset ℕ) (m : ℕ) (hm : 0 < m)
    (hU : ∀ x ∈ U, x < m) :
    (∑ r ∈ range m, ‖coeff344 U m r‖^2) ≤ 1 := by
  have hm0 : (m:ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have he : (((∑ r ∈ range m, ‖coeff344 U m r‖^2 : ℝ):ℂ)) * (m:ℂ)^2 =
      U.card * (m:ℂ) := by
    rw [Complex.ofReal_sum, sum_mul]
    let f := fun r x y : ℕ => phase344 ((r:ℝ)/m) x * phase344 (-((r:ℝ)/m)) y
    have ht (r : ℕ) : ((‖coeff344 U m r‖^2 : ℝ):ℂ)*(m:ℂ)^2 =
        ∑ x ∈ U, ∑ y ∈ U, f r x y := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
      unfold coeff344 f
      rw [map_div₀, map_sum,map_natCast]
      simp only [phase_flip344, ← mul_sum, ← sum_mul]
      field_simp
    rw [sum_congr rfl (fun r _ => ht r), sum_comm]
    have he' (x : ℕ) (hx : x ∈ U) : (∑ r ∈ range m, ∑ y ∈ U, f r x y) = (m:ℂ) := by
      rw [sum_comm]
      have hh : ∀ y ∈ U, (∑ r ∈ range m, f r x y) =
          if x=y then (m:ℂ) else 0 := fun y hy => phase_pair344 m x y (hU x hx) (hU y hy)
      rw [sum_congr rfl hh]
      simp [hx]
    rw [sum_congr rfl he', sum_const, nsmul_eq_mul]
  have he' : (∑ r ∈ range m, ‖coeff344 U m r‖^2) * (m:ℝ)^2 =
      U.card * (m:ℝ) := by exact_mod_cast he
  have hcard : U.card ≤ m := by
    have hsub : U ⊆ range m := fun x hx => mem_range.mpr (hU x hx)
    exact (card_le_card hsub).trans_eq (card_range _)
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  apply le_of_mul_le_mul_right _ (show 0 < (m:ℝ)^2 by positivity)
  rw [he',one_mul,sq]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) hm'.le

private noncomputable def shiftWave344 (U V W : Finset ℕ) (m : ℕ)
    (w : List ℕ) (s t : ℕ) : ℂ :=
  ∑ r ∈ range m, coeff344 U m r * coeff344 V m r * coeff344 W m r *
    smooth344 w ((r:ℝ)/m) * phase344 ((r:ℝ)/m) s * phase344 (-((r:ℝ)/m)) t

private theorem wave_base344 (U V W : Finset ℕ) (m n : ℕ)
    (hU : ∀ x ∈ U, x ≤ n) (hV : ∀ x ∈ V, x ≤ n) (hW : ∀ x ∈ W, x ≤ n)
    (s t : ℕ) (hm : 3*n+s < m) (ht : t < m)
    (h : shiftWave344 U V W m [] s t ≠ 0) :
    ∃ b ∈ U, ∃ c ∈ V, ∃ e ∈ W, t = b+c+e+s := by
  have hm0 : (m:ℂ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  by_contra! hn
  apply h
  apply mul_right_cancel₀ (show (m:ℂ)^3 ≠ 0 by positivity)
  rw [zero_mul, shiftWave344, sum_mul]
  let f := fun r x y z : ℕ => phase344 ((r:ℝ)/m) (x+y+z+s) * phase344 (-((r:ℝ)/m)) t
  have hexp (r : ℕ) :
      coeff344 U m r * coeff344 V m r * coeff344 W m r *
        smooth344 [] ((r:ℝ)/m) * phase344 ((r:ℝ)/m) s * phase344 (-((r:ℝ)/m)) t *
        (m:ℂ)^3 = ∑ x ∈ U, ∑ y ∈ V, ∑ z ∈ W, f r x y z := by
    let g := phase344 ((r:ℝ)/m)
    let h := phase344 (-((r:ℝ)/m)) t
    calc
      _ = (∑ x ∈ U, g x)*(∑ y ∈ V, g y)*(∑ z ∈ W, g z)*g s*h := by
        simp only [coeff344, smooth344,List.map_nil,List.prod_nil,mul_one,g,h]
        field_simp
      _ = _ := by
        rw [sum_mul,sum_mul,sum_mul,sum_mul]
        apply sum_congr rfl
        intro x _
        rw [mul_sum V g (g x),sum_mul,sum_mul,sum_mul]
        apply sum_congr rfl
        intro y _
        rw [mul_sum,sum_mul,sum_mul]
        simp only [f,phase_add344,g,h]
  rw [sum_congr rfl (fun r _ => hexp r),sum_comm]
  apply sum_eq_zero
  intro x hx
  rw [sum_comm]
  apply sum_eq_zero
  intro y hy
  rw [sum_comm]
  apply sum_eq_zero
  intro z hz
  have hm' : x+y+z+s < m := by
    have := hU x hx
    have := hV y hy
    have := hW z hz
    omega
  exact (phase_pair344 _ _ _ hm' ht).trans (if_neg (hn _ hx _ hy _ hz).symm)

private theorem wave_step344 (U V W : Finset ℕ) (m : ℕ) (w : List ℕ) (u s t : ℕ) :
    shiftWave344 U V W m (u::w) s t =
      (shiftWave344 U V W m w s t + shiftWave344 U V W m w (u+s) t)/2 := by
  unfold shiftWave344
  rw [← sum_add_distrib, sum_div]
  apply sum_congr rfl
  intro r _
  rw [phase_add344 _ u s]
  simp only [smooth344,List.map_cons,List.prod_cons]
  ring

/-- Remove a shift from the averaging list and carry its value into the offset
when it is used. All represented sums stay inside a single period. -/
private theorem shift_support344 (U V W : Finset ℕ) (m n : ℕ)
    (hU : ∀ x ∈ U, x ≤ n) (hV : ∀ x ∈ V, x ≤ n) (hW : ∀ x ∈ W, x ≤ n)
    (w : List ℕ) (s t : ℕ) (hm : 3*n+s+w.sum < m) (ht : t < m)
    (h : shiftWave344 U V W m w s t ≠ 0) :
    ∃ b ∈ U, ∃ c ∈ V, ∃ e ∈ W, ∃ l : List ℕ, l.Sublist w ∧ t = b+c+e+s+l.sum := by
  induction w generalizing s with
  | nil =>
    obtain ⟨b,hb,c,hc,e,he,hq⟩ := wave_base344 U V W m n hU hV hW s t
      (by simpa using hm) ht h
    exact ⟨b,hb,c,hc,e,he,[],.slnil,by simpa using hq⟩
  | cons u w ih =>
    rw [List.sum_cons] at hm
    rw [wave_step344] at h
    by_cases h₀ : shiftWave344 U V W m w s t = 0
    · have h₁ : shiftWave344 U V W m w (u+s) t ≠ 0 := by
        intro hh
        simp [h₀,hh] at h
      obtain ⟨b,hb,c,hc,e,he,l,hl,hq⟩ := ih (u+s) (by omega) h₁
      exact ⟨b,hb,c,hc,e,he,u::l,.cons_cons _ hl,by rw [List.sum_cons]; omega⟩
    · obtain ⟨b,hb,c,hc,e,he,l,hl,hq⟩ := ih s (by omega) h₀
      exact ⟨b,hb,c,hc,e,he,l,.cons _ hl,hq⟩

private theorem wave_support344 (U V W : Finset ℕ) (m n : ℕ)
    (hU : ∀ x ∈ U, x ≤ n) (hV : ∀ x ∈ V, x ≤ n) (hW : ∀ x ∈ W, x ≤ n)
    (w : List ℕ) (hm : 3*n+w.sum < m) (t : ℕ) (ht : t < m)
    (h : wave344 U V W m w t ≠ 0) :
    ∃ b ∈ U, ∃ c ∈ V, ∃ e ∈ W, ∃ l : List ℕ, l.Sublist w ∧ t = b+c+e+l.sum := by
  have he : shiftWave344 U V W m w 0 t = wave344 U V W m w t := by
    simp [shiftWave344,wave344,phase344]
  have hh := shift_support344 U V W m n hU hV hW w 0 t (by simpa using hm) ht
    (by rwa [he])
  simpa only [Nat.add_zero] using hh

end Character344

/- ## Progressions at the scale of the three dense sets -/

-- Averaging over the full period isolates the zero coefficient.
private theorem wave_peak344 (U V W : Finset ℕ) (m : ℕ) (hm : 0 < m) (w : List ℕ) :
    ∃ t : ℕ, t < m ∧
      (U.card:ℝ)/m * ((V.card:ℝ)/m) * ((W.card:ℝ)/m) ≤ ‖wave344 U V W m w t‖ := by
  have hz (A : Finset ℕ) : coeff344 A m 0 = (A.card : ℂ) / m := by
    simp [coeff344, phase344]
  have hs : smooth344 w 0 = 1 := by
    induction w with
    | nil => simp [smooth344]
    | cons s w ih =>
      rw [smooth344, List.map_cons, List.prod_cons, ← smooth344, ih]
      norm_num [phase344]
  have hsum : ∑ t ∈ range m, wave344 U V W m w t =
      (m : ℂ) * ((U.card : ℂ)/m * ((V.card : ℂ)/m) * ((W.card : ℂ)/m)) := by
    unfold wave344
    rw [Finset.sum_comm, Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr hm)]
    · simp [hz, hs, phase344]
    · intro r hr hr0
      rw [← Finset.mul_sum, character344 m r (Nat.pos_of_ne_zero hr0)
        (Finset.mem_range.mp hr), mul_zero]
  obtain ⟨t, ht, hmax⟩ := Finset.exists_max_image (range m)
    (fun t => ‖wave344 U V W m w t‖) ⟨0, Finset.mem_range.mpr hm⟩
  refine ⟨t, Finset.mem_range.mp ht, ?_⟩
  have hle : ‖∑ x ∈ range m, wave344 U V W m w x‖ ≤ (m : ℝ) * ‖wave344 U V W m w t‖ := by
    calc
      _ ≤ ∑ x ∈ range m, ‖wave344 U V W m w x‖ := norm_sum_le _ _
      _ ≤ ∑ _x ∈ range m, ‖wave344 U V W m w t‖ := Finset.sum_le_sum hmax
      _ = _ := by simp
  rw [hsum] at hle
  simp only [norm_mul, norm_div, Complex.norm_natCast] at hle
  exact le_of_mul_le_mul_left hle (by exact_mod_cast hm)

-- The Parseval bound gives a list of bounded length containing every
-- frequency whose coefficient exceeds the fixed threshold.
private theorem major_modes344 (ε : ℝ) (hε : 0 < ε) :
    ∃ K : ℕ, ∀ m : ℕ, 0 < m → ∀ u : ℕ → ℂ, (∑ r ∈ range m, ‖u r‖^2) ≤ 1 →
      ∃ θ : Fin K → ℝ, (∀ i, θ i ∈ Set.Icc (0 : ℝ) 1) ∧
        ∀ r ∈ range m, ε < ‖u r‖ → ∃ i, θ i = (r : ℝ)/m := by
  classical
  obtain ⟨K, hK⟩ := exists_nat_ge (1/ε^2)
  refine ⟨K, ?_⟩
  intro m hm u hu
  let S := (range m).filter fun r => ε < ‖u r‖
  have hsum : (S.card : ℝ) * ε^2 ≤ 1 := by
    calc
      _ = ∑ _r ∈ S, ε^2 := by simp
      _ ≤ ∑ r ∈ S, ‖u r‖^2 := Finset.sum_le_sum fun r hr =>
        pow_le_pow_left₀ hε.le (Finset.mem_filter.mp hr).2.le 2
      _ ≤ ∑ r ∈ range m, ‖u r‖^2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => sq_nonneg _)
      _ ≤ 1 := hu
  have hc : S.card ≤ K := by
    exact_mod_cast ((le_div_iff₀ (sq_pos_of_pos hε)).mpr hsum).trans hK
  let e := S.equivFin
  refine ⟨fun i => if hi : i.val < S.card then
      ((e.symm ⟨i.val, hi⟩).val : ℝ)/m else 0, ?_, ?_⟩
  · intro i
    dsimp only
    split
    next hi =>
      have hri := Finset.mem_range.mp (Finset.mem_filter.mp (e.symm ⟨i.val, hi⟩).property).1
      exact ⟨by positivity, (div_le_one (by exact_mod_cast hm)).mpr (by exact_mod_cast hri.le)⟩
    next => exact ⟨le_rfl, zero_le_one⟩
  · intro r hr hu'
    let j := e ⟨r, Finset.mem_filter.mpr ⟨hr, hu'⟩⟩
    refine ⟨Fin.castLE hc j, ?_⟩
    simp [Fin.castLE, j]

-- Factoring out a phase of norm one leaves exactly the difference controlled
-- by the smoothing lemma.
private theorem mode_shift344 (u v z : ℂ) (w : List ℕ) (β : ℝ) (t h : ℕ) :
    ‖u*v*z*smooth344 w β*phase344 (-β) t - u*v*z*smooth344 w β*phase344 (-β) (t+h)‖ =
      (‖u‖ * ‖smooth344 w β * (phase344 β h - 1)‖) * (‖v‖ * ‖z‖) := by
  have ht : phase344 (-β) t = phase344 (-β) (t+h) * phase344 β h := by
    unfold phase344
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [ht, show u*v*z*smooth344 w β*(phase344 (-β) (t+h)*phase344 β h) -
      u*v*z*smooth344 w β*phase344 (-β) (t+h) =
      (u * (smooth344 w β * (phase344 β h - 1))) * (v*z) * phase344 (-β) (t+h) by ring]
  simp only [norm_mul, smoothing_phase_norm344, mul_one]

private theorem wave_shift344 (U V W : Finset ℕ) (m : ℕ) (w : List ℕ)
    (hU : (∑ r ∈ range m, ‖coeff344 U m r‖^2) ≤ 1)
    (hV : (∑ r ∈ range m, ‖coeff344 V m r‖^2) ≤ 1)
    (hW : (∑ r ∈ range m, ‖coeff344 W m r‖^2) ≤ 1)
    (ε : ℝ) (hε : 0 < ε) (t h : ℕ)
    (hmajor : ∀ r ∈ range m, ε < ‖coeff344 U m r‖ →
      ‖smooth344 w ((r:ℝ)/m) * (phase344 ((r:ℝ)/m) h - 1)‖ ≤ ε) :
    ‖wave344 U V W m w t - wave344 U V W m w (t+h)‖ ≤ 2*ε := by
  have hvw : (∑ r ∈ range m, ‖coeff344 V m r‖ * ‖coeff344 W m r‖) ≤ 1 := by
    refine le_of_sq_le_sq ?_ zero_le_one
    rw [one_pow]
    refine (Finset.sum_mul_sq_le_sq_mul_sq (range m) (fun r => ‖coeff344 V m r‖)
      (fun r => ‖coeff344 W m r‖)).trans ?_
    exact (mul_le_mul hV hW (by positivity) zero_le_one).trans_eq (one_mul _)
  unfold wave344
  rw [← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ r ∈ range m, 2*ε * (‖coeff344 V m r‖ * ‖coeff344 W m r‖) := by
      refine Finset.sum_le_sum ?_
      intro r hr
      rw [mode_shift344]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      by_cases hbig : ε < ‖coeff344 U m r‖
      · have hu : ‖coeff344 U m r‖ ≤ 1 := by
          refine le_of_sq_le_sq ?_ zero_le_one
          rw [one_pow]
          exact (Finset.single_le_sum (f := fun s => ‖coeff344 U m s‖^2)
            (fun _ _ => sq_nonneg _) hr).trans hU
        exact (mul_le_mul hu (hmajor r hr hbig) (norm_nonneg _) zero_le_one).trans
          (by linarith)
      · have htwo : ‖phase344 ((r:ℝ)/m) h - 1‖ ≤ 2 := by
          refine (norm_sub_le _ _).trans ?_
          rw [smoothing_phase_norm344, norm_one]
          norm_num
        rw [norm_mul, mul_comm 2 ε]
        exact mul_le_mul (le_of_not_gt hbig) ((mul_le_of_le_one_left (norm_nonneg _)
          (smooth_norm_le344 w _)).trans htwo) (by positivity) hε.le
    _ ≤ 2*ε := by
      rw [← Finset.mul_sum]
      exact mul_le_of_le_one_right (by positivity) hvw

-- Take the full truncation so that all frequencies can be selected along
-- one sequence of cutoffs, including the finitely many small cutoffs.
private theorem sections344 (B : Set ℕ) (K : ℕ) (hK : 0 < K)
    (h : ∀ᶠ n : ℕ in atTop, ∃ U : Finset ℕ,
      (∀ x ∈ U, x ∈ B ∧ x ≤ n) ∧ 4*n+1 ≤ K*U.card) :
    ∃ U : ℕ → Finset ℕ, (∀ n x, x ∈ U n → x ∈ B ∧ x ≤ n) ∧
      ∀ᶠ n : ℕ in atTop, (1 : ℝ)/K ≤ ((U n).card : ℝ)/((4*n+1 : ℕ) : ℝ) := by
  classical
  let U (n : ℕ) := (range (n+1)).filter fun x => x ∈ B
  refine ⟨U, ?_, ?_⟩
  · intro n x hx
    obtain ⟨hx', hxB⟩ := Finset.mem_filter.mp hx
    exact ⟨hxB, Nat.le_of_lt_succ (Finset.mem_range.mp hx')⟩
  · filter_upwards [h] with n hn
    obtain ⟨T, hT, hTcard⟩ := hn
    have hsub : T ⊆ U n := fun x hx => Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hT x hx).2), (hT x hx).1⟩
    have hcard : 4*n+1 ≤ K*(U n).card := hTcard.trans
      (Nat.mul_le_mul_left K (Finset.card_le_card hsub))
    refine (div_le_div_iff₀ (by positivity) (by positivity)).mpr ?_
    rw [one_mul, mul_comm ((U n).card : ℝ)]
    exact_mod_cast hcard

private theorem spectral344 (B C D R : Set ℕ) (hB : BoundedGaps344 B)
    (hC : BoundedGaps344 C) (hD : BoundedGaps344 D)
    (a : ℕ → ℕ) (ha : StrictMono a) (hf : Fast344 a) (hr : R = Set.range a) :
    ∃ d : ℕ, 0 < d ∧ ∀ H : ℕ, ∃ x : ℕ, ∀ k : ℕ, k ≤ H →
      ∃ b ∈ B, ∃ c ∈ C, ∃ e ∈ D, ∃ r ∈ subsetSums R,
        x + k*d = b+c+e+r := by
  subst R
  obtain ⟨Kb, hKb, hB'⟩ := density344 B hB
  obtain ⟨Kc, hKc, hC'⟩ := density344 C hC
  obtain ⟨Kd, hKd, hD'⟩ := density344 D hD
  obtain ⟨U, hU, hU'⟩ := sections344 B Kb hKb hB'
  obtain ⟨V, hV, hV'⟩ := sections344 C Kc hKc hC'
  obtain ⟨W, hW, hW'⟩ := sections344 D Kd hKd hD'
  let δ : ℝ := (1 : ℝ)/Kb * (1/Kc) * (1/Kd)
  have hδ : 0 < δ := by unfold δ; positivity
  let ε := δ/4
  have hε : 0 < ε := by unfold ε; positivity
  obtain ⟨K, hK⟩ := major_modes344 ε hε
  have hPu (n : ℕ) : (∑ r ∈ range (4*n+1), ‖coeff344 (U n) (4*n+1) r‖^2) ≤ 1 :=
    parseval344 (U n) _ (by omega) (fun x hx => (hU n x hx).2.trans_lt (by omega))
  choose θ hθ hlarge using fun n => hK (4*n+1) (by omega) _ (hPu n)
  obtain ⟨d, hd, hstep⟩ := smoothing344 a ha hf K θ hθ ε hε
  refine ⟨d, hd, ?_⟩
  intro H
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hU'.and (hV'.and hW'))
  obtain ⟨n, hn, w, hlen, hw, hsup⟩ := hstep H N
  obtain ⟨hb, hc, he⟩ := hN n hn
  let m := 4*n+1
  have hnm : n < m := by unfold m; omega
  have hm : 0 < m := by omega
  have hu := fun x hx => (hU n x hx).2
  have hv := fun x hx => (hV n x hx).2
  have hw' := fun x hx => (hW n x hx).2
  have hpv := parseval344 (V n) m hm (fun x hx => (hv x hx).trans_lt hnm)
  have hpw := parseval344 (W n) m hm (fun x hx => (hw' x hx).trans_lt hnm)
  obtain ⟨t, ht, hpeak⟩ := wave_peak344 (U n) (V n) (W n) m hm w
  have hbig : 2*ε < ‖wave344 (U n) (V n) (W n) m w t‖ := by
    refine lt_of_lt_of_le ?_ hpeak
    refine lt_of_lt_of_le (show 2*ε < δ by unfold ε; linarith) ?_
    exact mul_le_mul (mul_le_mul hb hc (by positivity) (by positivity)) he
      (by positivity) (by positivity)
  have hit (k : ℕ) (hk : k ≤ H) : wave344 (U n) (V n) (W n) m w (t+k*d) ≠ 0 := by
    have hmajor : ∀ r ∈ range m, ε < ‖coeff344 (U n) m r‖ →
        ‖smooth344 w ((r:ℝ)/m) * (phase344 ((r:ℝ)/m) (k*d) - 1)‖ ≤ ε := by
      intro r hr hr'
      obtain ⟨i, hi⟩ := hlarge n r hr hr'
      exact hi ▸ hsup i k hk
    have hshift := wave_shift344 (U n) (V n) (W n) m w (hPu n) hpv hpw ε hε t (k*d) hmajor
    intro hz
    rw [hz, sub_zero] at hshift
    exact hbig.not_ge hshift
  have hmargin : 3*n+w.sum < m := by unfold m; omega
  have hsupport := wave_support344 (U n) (V n) (W n) m n hu hv hw' w hmargin
  -- The representation of t leaves enough space to prevent wraparound at
  -- all H subsequent shifts.
  have ht' : t ≤ 3*n+w.sum := by
    obtain ⟨b, hb', c, hc', e, he', l, hl, ht'⟩ :=
      hsupport t ht (by simpa using hit 0 (Nat.zero_le _))
    have := hl.sum_le_sum (fun x _ => Nat.zero_le x)
    have := hu b hb'
    have := hv c hc'
    have := hw' e he'
    omega
  refine ⟨t, ?_⟩
  intro k hk
  have ht'' : t+k*d < m := by
    have := Nat.mul_le_mul_right d hk
    unfold m
    omega
  obtain ⟨b, hb', c, hc', e, he', l, hl, hrepr⟩ :=
    hsupport (t+k*d) ht'' (hit k hk)
  exact ⟨b, (hU n b hb').1, c, (hV n c hc').1, e, (hW n e he').1,
    l.sum, hw l hl, hrepr⟩

/- ## Combining the five subsequences -/

private theorem sparse344 (a : ℕ → ℕ) (ha : StrictMono a)
    (hs : Sparse344 a) (hf : Fast344 a) : IsSubcomplete (Set.range a) := by
  let b (i n : ℕ) := a (5*n+i)
  have hb (i : ℕ) : StrictMono (b i) := by
    intro m n hmn
    exact ha (show 5*m+i < 5*n+i by omega)
  have hs' (i : ℕ) : Sparse344 (b i) := by
    intro C
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hs C)
    filter_upwards [eventually_ge_atTop N] with n hn
    exact (Nat.mul_le_mul_left C (show n ≤ 5*n+i by omega)).trans (hN _ (by omega))
  have hf' (i : ℕ) : Fast344 (b i) := by
    obtain ⟨C, hC⟩ := hf
    refine ⟨C * (5+i)^2, fun n => ?_⟩
    calc
      b i n ≤ C * (5*n+i+1)^2 := hC _
      _ ≤ C * ((5+i)*(n+1))^2 := by gcongr; nlinarith
      _ = _ := by ring
  have hg (i : ℕ) : BoundedGaps344 (subsetSums (Set.range (b i))) := by
    simpa only [mul_one, Set.ofPred_mem_eq] using packets344 (b i) (hb i) (hs' i) (hf' i) 1 one_pos
  obtain ⟨d, hd, hprog⟩ := spectral344 _ _ _ _ (hg 0) (hg 1) (hg 2) (b 3) (hb 3) (hf' 3) rfl
  obtain ⟨H, hH⟩ := packets344 (b 4) (hb 4) (hs' 4) (hf' 4) d hd
  obtain ⟨x, hx⟩ := hprog H
  let T (i : ℕ) := a '' {n : ℕ | n % 5 < i}
  have hsub (i : ℕ) (hi : i < 5) : Set.range (b i) ⊆ T (i+1) := by
    rintro _ ⟨n, rfl⟩
    exact ⟨5*n+i, show (5*n+i) % 5 < i+1 by omega, rfl⟩
  have hadd (i : ℕ) (hi : i < 5) {u v : ℕ}
      (hu : u ∈ subsetSums (T i)) (hv : v ∈ subsetSums (Set.range (b i))) :
      u+v ∈ subsetSums (T (i+1)) := by
    refine packet_add344 ?_ (hsub i hi) ?_ hu hv
    · exact Set.image_mono (fun _ hn => Nat.lt_succ_of_lt hn)
    · apply Set.disjoint_left.mpr
      rintro _ ⟨j, hj, rfl⟩ ⟨n, he⟩
      change j % 5 < i at hj
      have he' : 5*n+i = j := ha.injective he
      omega
  refine ⟨x, d, hd, fun k => ?_⟩
  obtain ⟨m, hm, hmk, hkm⟩ := hH k
  obtain ⟨u, hu, v, hv, z, hz, r, hr, he⟩ := hx (k-m) (by omega)
  have he' : x + k*d = x + (k-m)*d + m*d := by
    rw [Nat.add_assoc, ← Nat.add_mul, Nat.sub_add_cancel hmk]
  rw [he', he]
  apply subsetSums_mono (Set.image_subset_range a {n : ℕ | n % 5 < 5})
  exact hadd 4 (by decide) (hadd 3 (by decide) (hadd 2 (by decide)
    (hadd 1 (by decide) (subsetSums_mono (hsub 0 (by decide)) hu) hv) hz) hr) hm

/- ## Enumerating the positive elements and applying the dichotomy -/

/-- Enumerating only the positive elements aligns the zero-based index with
the number counted just before each term. -/
private theorem enumerate344 (A : Set ℕ)
    (hA : ∀ᶠ N : ℕ in atTop, Real.sqrt (2 * N) ≤ A.countUpTo N) :
    ∃ a : ℕ → ℕ, StrictMono a ∧ 0 < a 0 ∧ Set.range a ⊆ A ∧
      ∀ᶠ n : ℕ in atTop, 2 * a n ≤ n^2 + 2 := by
  classical
  have hs : ∀ᶠ N : ℕ in atTop, 2 * N ≤ (A.countUpTo N)^2 := by
    filter_upwards [hA] with N hN
    exact_mod_cast (Real.sqrt_le_iff.mp hN).2
  obtain ⟨M, hM⟩ := eventually_atTop.mp hs
  let p := fun n : ℕ => 0 < n ∧ n ∈ A
  have hp : (Set.ofPred p).Infinite := by
    intro hfin
    let t := (Set.ofPred p).ncard
    let N := M+t^2+1
    have hN : M ≤ N := by dsimp [N]; omega
    have hcard : A.countUpTo N ≤ t :=
      Set.ncard_le_ncard (fun _ hi => ⟨hi.2.1, hi.1⟩) hfin
    have hle := (hM N hN).trans (Nat.pow_le_pow_left hcard 2)
    dsimp [N] at hle
    omega
  let a := Nat.nth p
  have ha : StrictMono a := Nat.nth_strictMono hp
  have hm (n : ℕ) : 0 < a n ∧ a n ∈ A := Nat.nth_mem_of_infinite hp n
  refine ⟨a, ha, (hm 0).1, ?_, ?_⟩
  · rintro _ ⟨n, rfl⟩
    exact (hm n).2
  · filter_upwards [eventually_gt_atTop M] with n hn
    have hcount : A.countUpTo (a n - 1) = n := by
      have hset : A ∩ Set.Icc 1 (a n - 1) = ↑((range (a n)).filter p) := by
        ext i
        have := (hm n).1
        simp only [Set.mem_inter_iff, Set.mem_Icc, mem_coe, mem_filter, mem_range, p]
        exact ⟨fun h => ⟨by omega, h.2.1, h.1⟩, fun h => ⟨h.2.2, h.2.1, by omega⟩⟩
      rw [Set.countUpTo, hset, Set.ncard_coe_finset, ← Nat.count_eq_card_filter_range]
      exact Nat.count_nth_of_infinite hp n
    have hna : n ≤ a n := ha.id_le n
    have h := hM (a n - 1) (by omega)
    rw [hcount] at h
    omega

private theorem fast_of_bound344 {a : ℕ → ℕ} (ha : StrictMono a)
    (h : ∀ᶠ n : ℕ in atTop, 2 * a n ≤ n^2 + 2) : Fast344 a := by
  obtain ⟨M, hM⟩ := eventually_atTop.mp h
  refine ⟨a M+1, fun n => ?_⟩
  by_cases hn : n ≤ M
  · exact (ha.monotone hn).trans ((Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ (by positivity)))
  · have := hM n (by omega)
    exact (show a n ≤ (n+1)^2 by nlinarith).trans (Nat.le_mul_of_pos_left _ (by omega))

theorem solution : ∀ A : Set ℕ, (∀ᶠ N : ℕ in atTop, Real.sqrt (2 * N) ≤ A.countUpTo N) →
      IsSubcomplete A := by
  intro A hA
  obtain ⟨a, ha, ha₀, hsub, h⟩ := enumerate344 A hA
  apply IsSubcomplete.mono hsub
  by_cases hs : Sparse344 a
  · exact sparse344 a ha hs (fast_of_bound344 ha h)
  · exact dense344 a ha ha₀ h hs

end OpenProblemsAttempt
