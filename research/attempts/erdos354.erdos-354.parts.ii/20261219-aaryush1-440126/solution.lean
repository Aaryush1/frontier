import FormalConjectures.ErdosProblems.«354»

/-!
# Completeness from golden ratio carries

Take γ to be the square root of the golden ratio. In fact the sequence
of floors of a single positive multiple of γⁿ is complete.

The even-indexed floors have infinitely many Fibonacci carries. Each
one gives a choice of two subset sums differing by one. Taking disjoint
triples yields arbitrarily long intervals of sums. The odd-indexed
floors have subset sums with bounded gaps, which fill the remaining
integers after a finite prefix.
-/

open Erdos354
open Erdos354.erdos_354
open Erdos354.erdos_354.parts

namespace OpenProblemsAttempt

open Filter Finset
open scoped goldenRatio

/-- The floor sequence is bounded below by zero and the next term
never exceeds the sum of its predecessors by more than one. A fixed
positive initial term absorbs this excess beyond that prefix. -/
private theorem gap354 (a : ℕ → ℤ) (hn : ∀ i, 0 ≤ a i) (ht : Tendsto a atTop atTop)
    (hr : ∀ i, a (i+2) ≤ a (i+1) + a i + 1) :
    ∃ D : ℕ, ∀ x : ℤ, 0 ≤ x →
      ∃ s : Finset ℕ, (∑ i ∈ s, a i) ≤ x ∧ x ≤ (∑ i ∈ s, a i)+(D : ℤ) := by
  obtain ⟨r, h⟩ := (ht.eventually_ge_atTop 1).exists
  let N := r+3
  have hg (n : ℕ) (hnN : N ≤ n) : a n ≤ ∑ i ∈ range n, a i := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m+2 := ⟨n-2, by unfold N at hnN; omega⟩
    rw [sum_range_succ, sum_range_succ]
    have hx := single_le_sum (s := range m) (f := a)
      (fun i _ => hn i) (mem_range.mpr (show r < m by unfold N at hnN; omega))
    linarith [hr m]
  let D := (∑ i ∈ range N, a i).toNat
  have cover : ∀ n ≥ N, ∀ x : ℤ, 0 ≤ x → x ≤ ∑ i ∈ range n, a i →
      ∃ s ⊆ range n, (∑ i ∈ s, a i) ≤ x ∧ x ≤ (∑ i ∈ s, a i)+(D : ℤ) := by
    intro n hn'
    induction n, hn' using Nat.le_induction with
    | base =>
      intro x hx h
      exact ⟨∅, empty_subset _, by simpa using hx, by simpa [D] using h.trans (Int.self_le_toNat _)⟩
    | succ n hN ih =>
      intro x hx h
      rw [sum_range_succ] at h
      rw [range_add_one]
      by_cases hle : x ≤ ∑ i ∈ range n, a i
      · obtain ⟨s, hs, h₁, h₂⟩ := ih x hx hle
        exact ⟨s, hs.trans (subset_insert _ _), h₁, h₂⟩
      · have := hg n hN
        obtain ⟨s, hs, h₁, h₂⟩ := ih (x - a n) (by omega) (by omega)
        have hns : n ∉ s := fun h => (Nat.lt_irrefl n) (mem_range.mp (hs h))
        refine ⟨insert n s, insert_subset_insert _ hs, ?_⟩
        rw [sum_insert hns]
        omega
  refine ⟨D, fun x hx => ?_⟩
  obtain ⟨i, hi⟩ := (ht.eventually_ge_atTop x).exists
  obtain ⟨s, _, h⟩ := cover (N+i+1) (by omega) x hx (hi.trans (single_le_sum
    (f := a) (fun i _ => hn i) (mem_range.mpr (by omega))))
  exact ⟨s, h⟩

private theorem step354 (u : ℝ) (i : ℕ) :
    φ^(i+2)*u = φ^(i+1)*u + φ^i*u := by
  rw [pow_add, Real.goldenRatio_sq, pow_succ]
  ring

private theorem range354 (u : ℝ) (i : ℕ) :
    let a := FloorMultiples u φ
    a (i+1) + a i ≤ a (i+2) ∧ a (i+2) ≤ a (i+1) + a i + 1 := by
  dsimp [FloorMultiples]
  constructor
  · apply Int.le_floor.mpr
    rw [Int.cast_add, step354]
    exact add_le_add (Int.floor_le _) (Int.floor_le _)
  · apply Int.lt_add_one_iff.mp
    apply Int.floor_lt.mpr
    push_cast
    rw [step354]
    linarith [Int.lt_floor_add_one (φ^(i+1)*u), Int.lt_floor_add_one (φ^i*u)]

/-- A bounded nonnegative sequence satisfying the Fibonacci recurrence
on a tail must vanish strictly beyond the beginning of that tail. -/
private theorem vanish354 (d : ℕ → ℝ) (hn : ∀ n, 0 ≤ d n) (hb : ∀ n, d n < 1)
    (N : ℕ) (he : ∀ n ≥ N, d (n+2) = d (n+1) + d n) (k : ℕ) (hk : N < k) :
    d k = 0 := by
  have hm (n : ℕ) (h : N < n) : d n ≤ d (n+1) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    rw [show m.succ+1 = m+2 from rfl, he m (by omega)]
    exact le_add_of_nonneg_right (hn m)
  have hg (m : ℕ) : (m+1 : ℝ)*d k ≤ d (k+2*m) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [show k+2*(m+1) = k+2*m+2 by omega, he _ (by omega)]
      push_cast
      nlinarith [hm (k+2*m) (by omega), hn k]
  by_contra hne
  have hp := (hn k).lt_of_ne (Ne.symm hne)
  obtain ⟨m, hm'⟩ := exists_nat_gt (1 / d k)
  have hx := (div_lt_iff₀ hp).mp hm'
  nlinarith [hg m, hb (k+2*m)]

/-- The fractional parts cannot obey the recurrence forever, since two
successive positive integer values would have irrational ratio. -/
private theorem carries354 (u : ℝ) (hu : 0 < u) (N : ℕ) :
    let a := FloorMultiples u φ
    ∃ n ≥ N, a (n+2) = a (n+1)+a n+1 := by
  let a := FloorMultiples u φ
  let d (n : ℕ) := φ^n*u - a n
  change ∃ n ≥ N, a (n+2) = a (n+1)+a n+1
  by_contra! hbad
  have he (n : ℕ) (hn : N ≤ n) : d (n+2) = d (n+1) + d n := by
    have hb := range354 u n
    have hc : a (n+2) = a (n+1) + a n := by
      have : a (n+1) + a n ≤ a (n+2) ∧ a (n+2) ≤ a (n+1) + a n + 1 := hb
      have := hbad n hn
      omega
    unfold d
    rw [hc, Int.cast_add, step354]
    ring
  have hn (n : ℕ) : 0 ≤ d n := sub_nonneg.mpr (Int.floor_le _)
  have hb (n : ℕ) : d n < 1 := sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one _)
  have hval (k : ℕ) (hk : N < k) : φ^k*u = a k :=
    sub_eq_zero.mp (vanish354 d hn hb N he k hk)
  have hφ := Real.goldenRatio_pos
  have hp : 0 < (a (N+1) : ℝ) := by rw [← hval _ (by omega)]; positivity
  apply Real.goldenRatio_irrational.ne_rat ((a (N+2) : ℚ) / a (N+1))
  push_cast
  apply (eq_div_iff hp.ne').mpr
  rw [← hval _ (by omega), ← hval _ (by omega), pow_succ φ (N+1)]
  ring

/-- Each disjoint triple with a carry extends the interval by one.
We remember a common bound for the indices in all representations. -/
private theorem interval354 (a : ℕ → ℤ)
    (hc : ∀ N, ∃ n ≥ N, a (n+2) = a (n+1)+a n+1) (D : ℕ) :
    ∃ M : ℕ, ∃ P : ℤ, ∀ k : ℕ, k ≤ D →
      ∃ s ⊆ range M, ∑ i ∈ s, a i = P+k := by
  induction D with
  | zero =>
    refine ⟨0, 0, fun k hk => ⟨∅, empty_subset _, ?_⟩⟩
    simp [show k = 0 by omega]
  | succ D ih =>
    obtain ⟨M, P, h⟩ := ih
    obtain ⟨n, hn, he⟩ := hc M
    have ht {s : Finset ℕ} (hs : s ⊆ range M) :
        s ⊆ range (n+3) := hs.trans (range_mono (by omega))
    have hn' {s : Finset ℕ} (hs : s ⊆ range M) (i : ℕ) (hi : n ≤ i) : i ∉ s :=
      fun h => (not_lt.mpr (hn.trans hi)) (mem_range.mp (hs h))
    refine ⟨n+3, P+a (n+1)+a n, ?_⟩
    intro k hk
    cases k with
    | zero =>
      obtain ⟨s, hs, hs'⟩ := h 0 (by omega)
      refine ⟨insert n (insert (n+1) s),
        insert_subset (mem_range.mpr (by omega))
          (insert_subset (mem_range.mpr (by omega)) (ht hs)), ?_⟩
      rw [sum_insert (by simp [hn' hs n le_rfl]), sum_insert (hn' hs (n+1) (by omega))]
      omega
    | succ k =>
      obtain ⟨s, hs, hs'⟩ := h k (by omega)
      refine ⟨insert (n+2) s, insert_subset (mem_range.mpr (by omega)) (ht hs), ?_⟩
      rw [sum_insert (hn' hs (n+2) (by omega))]
      omega

private theorem complete354 (A : ℕ → ℤ) (u v : ℝ) (hu : 0 < u) (hv : 0 < v)
    (he : ∀ n, A (2*n) = FloorMultiples u φ n)
    (ho : ∀ n, A (2*n+1) = FloorMultiples v φ n) :
    IsAddCompleteNatSeq' A := by
  let a := FloorMultiples u φ
  let b := FloorMultiples v φ
  have hφ := Real.goldenRatio_pos
  have hb (n : ℕ) : 0 ≤ b n := Int.floor_nonneg.mpr (by positivity)
  have ht : Tendsto b atTop atTop := by
    have ht' := (tendsto_pow_atTop_atTop_of_one_lt Real.one_lt_goldenRatio).atTop_mul_const hv
    apply tendsto_atTop.mpr
    intro z
    filter_upwards [ht'.eventually_ge_atTop (z : ℝ)] with n hn
    exact Int.le_floor.mpr hn
  obtain ⟨D, hD⟩ := gap354 b hb ht (fun i => (range354 v i).2)
  obtain ⟨M, P, hP⟩ := interval354 a (carries354 u hu) D
  filter_upwards [eventually_ge_atTop P] with x hx
  obtain ⟨s, hs, hs'⟩ := hD (x-P) (by omega)
  let k := (x-P-∑ i ∈ s, b i).toNat
  obtain ⟨t, _, ht'⟩ := hP k (by unfold k; omega)
  let f (n : ℕ) := 2*n
  let g (n : ℕ) := 2*n+1
  have hf : Function.Injective f := fun i j h => by unfold f at h; omega
  have hg : Function.Injective g := fun i j h => by unfold g at h; omega
  have hd : Disjoint (t.image f) (s.image g) := by
    apply disjoint_left.mpr
    intro y hy hz
    obtain ⟨i, _, rfl⟩ := mem_image.mp hy
    obtain ⟨j, _, heq⟩ := mem_image.mp hz
    unfold f g at heq
    omega
  refine ⟨t.image f ∪ s.image g, ?_⟩
  rw [sum_union hd, sum_image hf.injOn, sum_image hg.injOn]
  have ha' : ∑ i ∈ t, A (f i) = ∑ i ∈ t, a i := sum_congr rfl (fun i _ => he i)
  have hb' : ∑ i ∈ s, A (g i) = ∑ i ∈ s, b i := sum_congr rfl (fun i _ => ho i)
  rw [ha', hb', ht']
  unfold k
  omega

/-- Even a single floor sequence is complete for the square root of
the golden ratio, by splitting its indices according to parity. -/
private theorem single354 (α : ℝ) (hα : 0 < α) :
    IsAddCompleteNatSeq' (FloorMultiples α (Real.sqrt φ)) := by
  have hγ : 0 < Real.sqrt φ := Real.sqrt_pos.mpr Real.goldenRatio_pos
  refine complete354 _ α (Real.sqrt φ * α) hα (mul_pos hγ hα) ?_ ?_
  · intro n
    simp only [FloorMultiples, pow_mul, Real.sq_sqrt Real.goldenRatio_pos.le]
  · intro n
    simp only [FloorMultiples, pow_succ, pow_mul, Real.sq_sqrt Real.goldenRatio_pos.le, mul_assoc]

theorem solution : ∃ γ ∈ Set.Ioo (1 : ℝ) 2, ∀ᵉ (α > 0) (β > 0), Irrational (α / β) →
    IsAddCompleteNatSeq' (FloorMultiples.interleave α β γ) := by
  refine ⟨Real.sqrt φ, ⟨?_, ?_⟩, ?_⟩
  · have h := Real.one_lt_goldenRatio
    have hs := Real.sq_sqrt Real.goldenRatio_pos.le
    nlinarith [Real.sqrt_nonneg φ]
  · exact (Real.sqrt_lt' (by norm_num)).mpr (by linarith [Real.goldenRatio_lt_two])
  · intro α hα β _ _
    filter_upwards [single354 α hα] with x hx
    obtain ⟨s, hs⟩ := hx
    let f (n : ℕ) := 2*n
    have hf : Function.Injective f := fun i j h => by unfold f at h; omega
    refine ⟨s.image f, ?_⟩
    rw [sum_image hf.injOn, hs]
    exact sum_congr rfl (by intro i _; simp [f, FloorMultiples.interleave])

end OpenProblemsAttempt
