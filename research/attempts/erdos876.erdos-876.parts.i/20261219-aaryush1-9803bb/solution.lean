import FormalConjectures.ErdosProblems.«876»

/-!
# Quadratic growth and subset-sum-free sequences

This independently developed proof establishes a stronger obstruction
than the gap inequality. No positive increasing sequence of quadratic
upper growth is subset-sum-free.

The original question also has a negative resolution recorded by the
newer Formal Conjectures catalogue, which cites PALOMAR-2026-12-08-000003
v1. This file uses the sparse argument from our own proof of Erdős 344,
followed by a finite-group argument using the atom method. It is
self-contained relative to the imports of the pinned problem.
-/

open Erdos876
open Erdos876.erdos_876
open Erdos876.erdos_876.parts
open Filter

namespace OpenProblemsAttempt

open Finset
set_option maxHeartbeats 1500000

/- ## Sparse subcompleteness, from our Erdős 344 proof -/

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

/- ## Sparse growth and the quadratic upper bound -/

/-- Erdős's density observation. Translating the tail by the first few partial
sums gives disjoint sets, since a collision violates subset-sum-freeness. -/
private theorem sparse876 {A : Set ℕ} (hs : IsSubsetSumFree A)
    (a : ℕ → ℕ) (ha : StrictMono a) (hA : ∀ i, a i ∈ A) :
    Sparse344 a := by
  let s (j : ℕ) := ∑ i ∈ range j, a i
  have avoid {j k m n : ℕ} (hjk : j < k) (hkn : k ≤ n)
      (he : a m + s j = a n + s k) : False := by
    have hsum : s j + ∑ i ∈ Ico j k, a i = s k :=
      sum_range_add_sum_Ico a hjk.le
    have hpos : 0 < ∑ i ∈ Ico j k, a i := by
      exact (hs _ (hA j)).1.trans_le (single_le_sum (f := a)
        (fun _ _ => Nat.zero_le _) (mem_Ico.mpr ⟨le_rfl, hjk⟩))
    have hnm : a n < a m := by omega
    apply (hs _ (hA m)).2
    have hlt (i : ℕ) (hi : i ∈ Ico j k) : a i < a n :=
      ha ((mem_Ico.mp hi).2.trans_le hkn)
    refine ⟨insert (a n) ((Ico j k).image a), ?_, ?_⟩
    · intro x hx
      rcases mem_insert.mp hx with rfl | hx
      · exact ⟨hA _, hnm⟩
      · obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
        exact ⟨hA _, (hlt _ hi).trans hnm⟩
    · have hnot : a n ∉ (Ico j k).image a := by
        intro hx
        obtain ⟨i, hi, heq⟩ := mem_image.mp hx
        exact (hlt _ hi).ne heq
      rw [sum_insert hnot, sum_image ha.injective.injOn]
      omega
  intro C
  filter_upwards [eventually_ge_atTop (C*(C+1)+s C+C+1)] with n hn
  let f : ℕ × ℕ → ℕ := fun p => a p.1 + s p.2
  have hcard : #((Ico C n) ×ˢ (range (C+1))) ≤ #(range (a n+s C+1)) := by
    apply card_le_card_of_injOn f
    · rintro ⟨m,j⟩ h
      obtain ⟨hm, hj⟩ := mem_product.mp h
      have hm' : a m < a n := ha (mem_Ico.mp hm).2
      have hj' : s j ≤ s C := sum_le_sum_of_subset
        (range_mono (Nat.le_of_lt_succ (mem_range.mp hj)))
      exact mem_range.mpr (show a m+s j < _ by omega)
    · rintro ⟨m,j⟩ hm ⟨k,i⟩ hk he
      obtain ⟨hm, hj⟩ := mem_product.mp hm
      obtain ⟨hk, hi⟩ := mem_product.mp hk
      change a m + s j = a k + s i at he
      rcases lt_trichotomy j i with h | rfl | h
      · exact (avoid h ((Nat.le_of_lt_succ (mem_range.mp hi)).trans (mem_Ico.mp hk).1) he).elim
      · exact Prod.ext (ha.injective (Nat.add_right_cancel he)) rfl
      · exact (avoid h ((Nat.le_of_lt_succ (mem_range.mp hj)).trans (mem_Ico.mp hm).1) he.symm).elim
  rw [card_product, Nat.card_Ico, card_range, card_range, Nat.sub_mul,
    Nat.mul_add n, mul_one, mul_comm n C] at hcard
  omega

private theorem fast876 {A : Set ℕ}
    (hg : ∀ᶠ n : ℕ in atTop, gap A n < n) :
    Fast344 (Nat.nth (· ∈ A)) := by
  let a := Nat.nth (· ∈ A)
  obtain ⟨N, hN⟩ := eventually_atTop.mp hg
  let M := ∑ i ∈ range (N+1), a i
  have aux (n : ℕ) : a n ≤ M + n^2 := by
    induction n with
    | zero =>
      exact (single_le_sum (f := a) (fun _ _ => Nat.zero_le _) (mem_range.mpr
        (show 0 < N+1 by omega))).trans (Nat.le_add_right _ _)
    | succ n ih =>
      by_cases h : n+1 ≤ N
      · exact (single_le_sum (f := a) (fun _ _ => Nat.zero_le _) (mem_range.mpr
          (show n+1 < N+1 by omega))).trans (Nat.le_add_right _ _)
      · have hx : a (n+1) - a n < n+1 := hN (n+1) (by omega)
        have helper : (n+1)^2 = n^2 + 2*n+1 := by ring
        omega
  refine ⟨M+1, fun n => (aux n).trans ?_⟩
  rw [Nat.add_mul, one_mul]
  exact Nat.add_le_add (Nat.le_mul_of_pos_right _ (by positivity)) (Nat.pow_le_pow_left (Nat.le_succ n) _)

/- ## Aperiodicity and residue sets of subset sums -/

open scoped Pointwise

private def Aper876 {G : Type} [AddCommGroup G] (S : Finset G) : Prop :=
  ∀ g : G, (∀ x ∈ S, g + x ∈ S) → g = 0

private noncomputable def res876 (q : ℕ) [NeZero q] (B : Set ℕ) : Finset (ZMod q) := by
  classical
  exact univ.filter fun r => ∃ s ∈ subsetSums B, (s : ZMod q) = r

private theorem mem_res876 {q : ℕ} [NeZero q] {B : Set ℕ} {r : ZMod q} :
    r ∈ res876 q B ↔ ∃ s ∈ subsetSums B, (s : ZMod q) = r := by
  classical
  simp [res876]

private theorem zero_res876 (q : ℕ) [NeZero q] (B : Set ℕ) : 0 ∈ res876 q B :=
  mem_res876.mpr ⟨0, zero_mem_subsetSums B, Nat.cast_zero⟩

private theorem res_mono876 (q : ℕ) [NeZero q] {A B : Set ℕ} (h : A ⊆ B) :
    res876 q A ⊆ res876 q B := by
  intro r hr
  obtain ⟨s, hs, rfl⟩ := mem_res876.mp hr
  exact mem_res876.mpr ⟨s, subsetSums_mono h hs, rfl⟩

private theorem res_add876 (q : ℕ) [NeZero q] {A B : Set ℕ} (h : Disjoint A B) :
    res876 q (A ∪ B) = res876 q A + res876 q B := by
  classical
  ext r
  constructor
  · intro hr
    obtain ⟨_, ⟨s, hs, rfl⟩, rfl⟩ := mem_res876.mp hr
    let t := s.filter (· ∈ A)
    let u := s.filter (· ∉ A)
    have ht : (t : Set ℕ) ⊆ A := fun _ hx => (mem_filter.mp hx).2
    have hu : (u : Set ℕ) ⊆ B := fun _ hx =>
      (hs (mem_filter.mp hx).1).resolve_left (mem_filter.mp hx).2
    refine mem_add.mpr ⟨↑(∑ i ∈ t, i), mem_res876.mpr ⟨_, ⟨t, ht, rfl⟩, rfl⟩,
      ↑(∑ i ∈ u, i), mem_res876.mpr ⟨_, ⟨u, hu, rfl⟩, rfl⟩, ?_⟩
    rw [← Nat.cast_add, show (∑ i ∈ t, i) + (∑ i ∈ u, i) = ∑ i ∈ s, i from
      sum_filter_add_sum_filter_not s (· ∈ A) (fun i => i)]
  · intro hr
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_add.mp hr
    obtain ⟨a, ha, rfl⟩ := mem_res876.mp hx
    obtain ⟨b, hb, rfl⟩ := mem_res876.mp hy
    exact mem_res876.mpr ⟨a + b, packet_add344 Set.subset_union_left Set.subset_union_right h ha hb,
      Nat.cast_add a b⟩

private theorem aper_left876 {G : Type} [AddCommGroup G] [DecidableEq G] {S T : Finset G}
    (h : Aper876 (S+T)) : Aper876 S := by
  intro g hg
  apply h g
  intro x hx
  obtain ⟨s, hs, t, ht, rfl⟩ := mem_add.mp hx
  exact mem_add.mpr ⟨_, hg s hs, _, ht, add_assoc _ _ _⟩

private theorem aper_mono876 {q : ℕ} [NeZero q] {A B : Set ℕ}
    (h : A ⊆ B) (hB : Aper876 (res876 q B)) : Aper876 (res876 q A) := by
  have he : A ∪ (B \ A) = B := by rw [Set.union_comm, Set.sdiff_union_of_subset h]
  apply aper_left876 (T := res876 q (B \ A))
  rw [← res_add876 q Set.disjoint_sdiff_right, he]
  exact hB

private theorem res_subsetSum876 (q : ℕ) [NeZero q] (S : Finset ℕ)
    (hinj : Set.InjOn (fun i : ℕ => (i : ZMod q)) S) :
    res876 q (S : Set ℕ) = (S.image (fun i : ℕ => (i : ZMod q))).subsetSum := by
  ext r
  constructor
  · intro hr
    obtain ⟨_, ⟨s, hs, rfl⟩, rfl⟩ := mem_res876.mp hr
    refine mem_subsetSum_iff.mpr ⟨s.image (fun i : ℕ => (i : ZMod q)), image_mono _ hs, ?_⟩
    rw [sum_image (hinj.mono hs), Nat.cast_sum]
  · intro hr
    obtain ⟨t, ht, rfl⟩ := mem_subsetSum_iff.mp hr
    let s := S.filter (fun i : ℕ => (i : ZMod q) ∈ t)
    have hs : s ⊆ S := filter_subset _ _
    have he : s.image (fun i : ℕ => (i : ZMod q)) = t := by
      ext x
      constructor
      · intro hx
        obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
        exact (mem_filter.mp hi).2
      · intro hx
        obtain ⟨i, hi, rfl⟩ := mem_image.mp (ht hx)
        exact mem_image.mpr ⟨i, mem_filter.mpr ⟨hi, hx⟩, rfl⟩
    refine mem_res876.mpr ⟨_, ⟨s, hs, rfl⟩, ?_⟩
    rw [← he, sum_image (hinj.mono hs), Nat.cast_sum]

private theorem subsetSum_add876 {G : Type} [AddCommGroup G] [DecidableEq G]
    {R S : Finset G} (h : Disjoint R S) :
    (R ∪ S).subsetSum = R.subsetSum + S.subsetSum := by
  ext x
  constructor
  · intro hx
    obtain ⟨t, ht, rfl⟩ := mem_subsetSum_iff.mp hx
    refine mem_add.mpr ⟨_, mem_subsetSum_iff.mpr ⟨t.filter (· ∈ R),
      fun _ hi => (mem_filter.mp hi).2, rfl⟩,
      _, mem_subsetSum_iff.mpr ⟨t.filter (· ∉ R), ?_, rfl⟩, ?_⟩
    · intro i hi
      exact (mem_union.mp (ht (mem_filter.mp hi).1)).resolve_left (mem_filter.mp hi).2
    · exact sum_filter_add_sum_filter_not t (· ∈ R) (fun i => i)
  · intro hx
    obtain ⟨u, hu, v, hv, rfl⟩ := mem_add.mp hx
    obtain ⟨s, hs, rfl⟩ := mem_subsetSum_iff.mp hu
    obtain ⟨t, ht, rfl⟩ := mem_subsetSum_iff.mp hv
    exact mem_subsetSum_iff.mpr ⟨s ∪ t, union_subset_union hs ht, sum_union (h.mono hs ht)⟩

private theorem aper_subsetSum_mono876 {G : Type} [AddCommGroup G] [DecidableEq G]
    {R S : Finset G} (h : R ⊆ S) (hS : Aper876 S.subsetSum) : Aper876 R.subsetSum := by
  apply aper_left876 (T := (S \ R).subsetSum)
  rw [← subsetSum_add876 disjoint_sdiff, union_comm, sdiff_union_of_subset h]
  exact hS

/- ## Minimal periods -/

private theorem shift876 {G : Type} [AddCommGroup G] (S : Finset G)
    (g : G) (h : ∀ x ∈ S, g + x ∈ S) (x : G) : g+x ∈ S ↔ x ∈ S := by
  classical
  have he : g +ᵥ S = S := by
    apply eq_of_subset_of_card_le _ (by rw [card_vadd_finset])
    intro y hy
    obtain ⟨z, hz, rfl⟩ := mem_vadd_finset.mp hy
    exact h z hz
  constructor
  · intro hx
    rw [← he] at hx
    obtain ⟨z, hz, hzx⟩ := mem_vadd_finset.mp hx
    exact (add_left_cancel (show g+z = g+x from hzx)) ▸ hz
  · exact h x

/-- The least positive period divides the original modulus. The represented
residues at this smaller modulus have trivial stabilizer. -/
private theorem period876 (B : Set ℕ) (d : ℕ) [NeZero d] :
    ∃ q : ℕ, ∃ _ : NeZero q, q ∣ d ∧ Aper876 (res876 q B) ∧
      ∀ n : ℕ, q ∣ n → (n : ZMod d) ∈ res876 d B := by
  classical
  let S := res876 d B
  let P (k : ℕ) : Prop := ∀ x ∈ S, (k : ZMod d) + x ∈ S
  have hd : 0 < d := NeZero.pos d
  have pd : P d := by simp [P]
  have hex : ∃ k : ℕ, 0 < k ∧ P k := ⟨d, hd, pd⟩
  let q := Nat.find hex
  have hq : 0 < q := (Nat.find_spec hex).1
  have hper : P q := (Nat.find_spec hex).2
  have hmin (k : ℕ) (hk : P k) (h : k < q) : k = 0 := by
    by_contra hne
    exact (not_le.mpr h) (Nat.find_min' hex ⟨Nat.pos_of_ne_zero hne, hk⟩)
  have hmul (k : ℕ) : P (q*k) := by
    induction k with
    | zero => simp [P]
    | succ k ih =>
      intro x hx
      rw [Nat.mul_succ, Nat.cast_add, add_comm _ (q : ZMod d), add_assoc]
      exact hper _ (ih x hx)
  have hdiv : q ∣ d := by
    apply Nat.dvd_of_mod_eq_zero
    apply hmin _ _ (Nat.mod_lt _ hq)
    intro x hx
    apply (shift876 S _ (hmul (d/q)) _).mp
    rw [← add_assoc, ← Nat.cast_add, add_comm (q * _), Nat.mod_add_div]
    exact pd x hx
  have heq (m n : ℕ) (h : m ≡ n [MOD q]) :
      (m : ZMod d) ∈ S ↔ (n : ZMod d) ∈ S := by
    have red (v : ℕ) : (v : ZMod d) ∈ S ↔ (↑(v%q) : ZMod d) ∈ S := by
      have ht := shift876 S _ (hmul (v/q)) (↑(v%q))
      rwa [← Nat.cast_add, add_comm (q * _), Nat.mod_add_div] at ht
    rw [red m, red n, show m % q = n % q from h]
  let _ : NeZero q := ⟨hq.ne'⟩
  refine ⟨q, inferInstance, hdiv, ?_, ?_⟩
  · intro g hg
    apply (ZMod.val_eq_zero g).mp
    apply hmin _ _ (ZMod.val_lt g)
    intro x hx
    obtain ⟨s, hs, rfl⟩ := mem_res876.mp hx
    have ht := hg (s : ZMod q) (mem_res876.mpr ⟨s, hs, rfl⟩)
    obtain ⟨t, ht, hts⟩ := mem_res876.mp ht
    rw [← Nat.cast_add]
    apply (heq t (g.val+s) ((ZMod.natCast_eq_natCast_iff _ _ _).mp ?_)).mp
    · exact mem_res876.mpr ⟨t, ht, rfl⟩
    · rw [Nat.cast_add, ZMod.natCast_zmod_val, hts]
  · intro n hn
    apply (heq n 0 (Nat.modEq_zero_iff_dvd.mpr hn)).mpr
    rw [Nat.cast_zero]
    exact zero_res876 _ _

/- ## Finite representatives -/

private theorem small876 (a : ℕ → ℕ) (ha : StrictMono a) (Q : ℕ) :
    ∃ K : ℕ, ∀ q : ℕ, ∀ [NeZero q], q ≤ Q →
      ∀ B : Set ℕ, a '' Set.Iio K ⊆ B → B ⊆ Set.range a → Aper876 (res876 q B) →
      ∀ x ∈ Set.range a, x ∉ B → q ∣ x := by
  have he : ∀ᶠ K : ℕ in atTop, ∀ q ∈ range Q,
      ∀ r ∈ res876 (q+1) (Set.range a),
        ∃ s ∈ subsetSums (a '' Set.Iio K), (s : ZMod (q+1)) = r := by
    apply (eventually_all_finset _).mpr
    intro q hq
    apply (eventually_all_finset _).mpr
    intro r hr
    obtain ⟨s, hs, rfl⟩ := mem_res876.mp hr
    filter_upwards [eventually_gt_atTop s] with K hK
    refine ⟨s, ?_, rfl⟩
    obtain ⟨t, ht, rfl⟩ := hs
    refine ⟨t, ?_, rfl⟩
    intro x hx
    obtain ⟨i, rfl⟩ := ht hx
    have hle : a i ≤ ∑ j ∈ t, j :=
      single_le_sum (f := fun j : ℕ => j) (fun _ _ => Nat.zero_le _) hx
    exact ⟨i, (ha.id_le i).trans_lt (hle.trans_lt hK), rfl⟩
  obtain ⟨K, hK⟩ := he.exists
  refine ⟨K, ?_⟩
  intro q hq hQ B hB hBA hp x hx hx'
  cases q with
  | zero => exact (hq.out rfl).elim
  | succ q =>
    apply (ZMod.natCast_eq_zero_iff x (q+1)).mp
    apply hp (x : ZMod (q+1))
    intro r hr
    obtain ⟨s, hs, rfl⟩ := mem_res876.mp hr
    have hxs : x+s ∈ subsetSums (Set.range a) := by
      apply packet_add344 (A := {x}) (B := B) (Set.singleton_subset_iff.mpr hx) hBA
        (Set.disjoint_singleton_left.mpr hx') _ hs
      exact ⟨{x}, by simp, by simp⟩
    obtain ⟨t, ht, he⟩ := hK q (mem_range.mpr hQ)
      (↑(x+s)) (mem_res876.mpr ⟨_, hxs, rfl⟩)
    exact mem_res876.mpr ⟨_, subsetSums_mono hB ht, he.trans (Nat.cast_add x s)⟩

private theorem bounded876 (B : Set ℕ) (d : ℕ) [NeZero d] :
    ∃ L : ℕ, ∀ r ∈ res876 d B, ∃ s ∈ subsetSums B, s ≤ L ∧ (s : ZMod d) = r := by
  suffices ∀ᶠ L : ℕ in atTop, ∀ r ∈ res876 d B,
      ∃ s ∈ subsetSums B, s ≤ L ∧ (s : ZMod d) = r from this.exists
  apply (eventually_all_finset _).mpr
  intro r hr
  obtain ⟨s, hs, rfl⟩ := mem_res876.mp hr
  filter_upwards [eventually_ge_atTop s] with L hL
  exact ⟨s, hs, hL, rfl⟩

private theorem fresh876 {A : Set ℕ} (hs : IsSubsetSumFree A) {y : ℕ} (hy : y ∈ A) :
    y ∉ subsetSums (A \ {y}) := by
  rintro ⟨t, ht, he⟩
  apply (hs y hy).2
  refine ⟨t, ?_, he⟩
  intro i hi
  obtain ⟨hiA, hne⟩ := ht hi
  have hle : i ≤ ∑ j ∈ t, j :=
    single_le_sum (f := fun j : ℕ => j) (fun _ _ => Nat.zero_le _) hi
  exact ⟨hiA, lt_of_le_of_ne (hle.trans_eq he.symm) hne⟩

/- ## The weak addition lemma -/

section

variable {G : Type} [AddCommGroup G] [DecidableEq G]

private def admissible876 (U Y A : Finset G) : Prop :=
  A.Nonempty ∧ A ⊆ U ∧ ∃ z ∈ U, z ∉ A+Y

private def minimal876 (U Y A : Finset G) : Prop :=
  ∀ T : Finset G, admissible876 U Y T →
    #(A+Y)+ #T ≤ #(T+Y)+ #A ∧ (#(T+Y)+ #A ≤ #(A+Y)+ #T → #A ≤ #T)

private theorem choose876 {U Y X : Finset G} (hX : admissible876 U Y X) (hy : 0 ∈ Y) :
    ∃ A : Finset G, admissible876 U Y A ∧ minimal876 U Y A := by
  classical
  let F := U.powerset.filter (admissible876 U Y)
  have hi (T : Finset G) : T ∈ F ↔ admissible876 U Y T :=
    ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨mem_powerset.mpr h.2.1,h⟩⟩
  let d (T : Finset G) := #(T+Y) - #T
  have hd (T : Finset G) : d T + #T = #(T+Y) :=
    Nat.sub_add_cancel (card_le_card (subset_add_left T hy))
  obtain ⟨S, hS, hs⟩ := exists_min_image F d ⟨X, (hi _).mpr hX⟩
  obtain ⟨A, hA, ha⟩ := exists_min_image (F.filter (fun T => d T = d S)) card
    ⟨S, mem_filter.mpr ⟨hS, rfl⟩⟩
  obtain ⟨hA, hda⟩ := mem_filter.mp hA
  refine ⟨A, (hi _).mp hA, ?_⟩
  intro T hT
  have ht := hs T ((hi _).mpr hT)
  have hdA := hd A
  have hdT := hd T
  refine ⟨by omega, fun h => ha _ (mem_filter.mpr ⟨(hi _).mpr hT, by omega⟩)⟩

private theorem dual876 {U Y A : Finset G} (hA : admissible876 U Y A)
    (hm : minimal876 U Y A) (hy : Y ⊆ U) (hp : U+U ⊆ U) (hn : -U ⊆ U) :
    #A + #(A+Y) ≤ #U := by
  let D := -(U \ (A+Y))
  obtain ⟨a, ha⟩ := hA.1
  obtain ⟨z, hz, hz'⟩ := hA.2.2
  have hs : D ⊆ U := (neg_subset_neg sdiff_subset).trans hn
  have hne : D.Nonempty := ⟨-z, mem_neg.mpr ⟨z, mem_sdiff.mpr ⟨hz, hz'⟩, rfl⟩⟩
  have hsub : D+Y ⊆ U \ (-A) := by
    intro x hx
    refine mem_sdiff.mpr ⟨hp (add_subset_add hs hy hx), ?_⟩
    obtain ⟨d, hd, y, hy', rfl⟩ := mem_add.mp hx
    obtain ⟨u, hu, rfl⟩ := mem_neg.mp hd
    intro h
    obtain ⟨v, hv, he⟩ := mem_neg.mp h
    apply (mem_sdiff.mp hu).2
    refine mem_add.mpr ⟨v, hv, y, hy', ?_⟩
    exact sub_eq_zero.mp (by rw [show v+y-u = v+(-u+y) by abel, ← he]; simp)
  have hD : admissible876 U Y D := by
    have ha' : -a ∈ -A := mem_neg.mpr ⟨a, ha, rfl⟩
    exact ⟨hne, hs, -a, hn (neg_subset_neg hA.2.1 ha'),
      fun h => (mem_sdiff.mp (hsub h)).2 ha'⟩
  have hc := hm D hD
  have h₁ : #(D+Y)+ #A ≤ #U := by
    have ht := card_sdiff_add_card_eq_card ((neg_subset_neg hA.2.1).trans hn)
    rw [card_neg] at ht
    have := card_le_card hsub
    omega
  have h₂ : #D + #(A+Y) = #U := by
    unfold D
    rw [card_neg]
    exact card_sdiff_add_card_eq_card ((add_subset_add hA.2.1 hy).trans hp)
  have := hc.2 (by omega)
  omega

private theorem translate876 {U Y A : Finset G} (hA : admissible876 U Y A)
    (hm : minimal876 U Y A) (hy : Y ⊆ U) (hp : U+U ⊆ U) (hn : -U ⊆ U)
    (y : G) (hy' : y ∈ Y) (hne : ({y} : Finset G)+A ≠ A) :
    Disjoint A (({y} : Finset G)+A) := by
  let T := ({y} : Finset G)+A
  have hT : T ⊆ U := (add_subset_add (singleton_subset_iff.mpr (hy hy')) hA.2.1).trans hp
  have ht : #T = #A := card_singleton_add _ _
  have ht' : #(T+Y) = #(A+Y) := by unfold T; rw [add_assoc, card_singleton_add]
  by_contra h
  have hle : A ∩ T ⊆ A := inter_subset_left
  have hlt : #(A ∩ T) < #A := by
    by_contra! hge
    have he := eq_of_subset_of_card_le hle hge
    apply hne
    exact eq_of_subset_of_card_le (show A ⊆ T from he ▸ inter_subset_right) ht.le |>.symm
  have hi : admissible876 U Y (A ∩ T) := by
    obtain ⟨z, hz, hz'⟩ := hA.2.2
    obtain ⟨a, ha, ha'⟩ := not_disjoint_iff.mp h
    exact ⟨⟨a, mem_inter.mpr ⟨ha, ha'⟩⟩, hle.trans hA.2.1, z, hz,
      fun h => hz' (add_subset_add_right hle h)⟩
  have hsmall := (hm _ hi).2
  have hsub : #(A ∩ T + Y) ≤ #((A+Y) ∩ (T+Y)) := card_le_card inter_add_subset
  have hu := card_union_add_card_inter (A+Y) (T+Y)
  rw [← union_add] at hu
  have hu' := card_union_add_card_inter A T
  have hsize := dual876 hA hm hy hp hn
  have hu'' : #((A ∪ T)+Y) < #U := by omega
  have hu₁ : admissible876 U Y (A ∪ T) :=
    ⟨hA.1.mono subset_union_left, union_subset hA.2.1 hT,
      exists_mem_notMem_of_card_lt_card hu''⟩
  have := (hm _ hu₁).1
  omega

private theorem moves876 {U Y A : Finset G}
    (hU : ∀ g : G, g ∈ U ↔ g ∈ AddSubgroup.closure (Y : Set G))
    (hA : admissible876 U Y A) (hy : 0 ∈ Y) :
    ∃ y ∈ Y, ({y} : Finset G)+A ≠ A := by
  by_contra! he
  have hmove (g : G) (hg : g ∈ AddSubgroup.closure (Y : Set G)) :
      ({g} : Finset G)+A = A := by
    induction hg using AddSubgroup.closure_induction with
    | mem x hx => exact he x hx
    | zero => exact he 0 hy
    | add x y _ _ hx hy => rw [← singleton_add_singleton, add_assoc, hy, hx]
    | neg x _ hx =>
      calc
        {-x} + A = ({-x} : Finset G) + ({x} + A) := by rw [hx]
        _ = A := by rw [← add_assoc, singleton_add_singleton, neg_add_cancel]; exact he 0 hy
  obtain ⟨a, ha⟩ := hA.1
  obtain ⟨z, hz, hz'⟩ := hA.2.2
  have hza := (AddSubgroup.closure (Y : Set G)).sub_mem
    ((hU _).mp hz) ((hU _).mp (hA.2.1 ha))
  apply hz'
  apply subset_add_left _ hy
  rw [← hmove _ hza]
  exact mem_add.mpr ⟨_, mem_singleton_self _, a, ha, sub_add_cancel _ _⟩

end

/-- The atom argument in the subgroup generated by Y. The negative
complement controls the atom's size, enabling the intersection step. -/
private theorem atom876 {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (X Y : Finset G) (hx : X.Nonempty) (hy : 0 ∈ Y)
    (hsub : (X : Set G) ⊆ AddSubgroup.closure (Y : Set G))
    (hmiss : ∃ g ∈ AddSubgroup.closure (Y : Set G), g ∉ X+Y) :
    2*X.card+Y.card ≤ 2*(X+Y).card := by
  classical
  let H := AddSubgroup.closure (Y : Set G)
  let U := univ.filter (· ∈ H)
  have hU (g : G) : g ∈ U ↔ g ∈ H := by simp [U]
  have hY : Y ⊆ U := fun _ h => (hU _).mpr (AddSubgroup.subset_closure h)
  have hp : U+U ⊆ U := by
    intro x hx
    obtain ⟨u, hu, v, hv, rfl⟩ := mem_add.mp hx
    exact (hU _).mpr (H.add_mem ((hU _).mp hu) ((hU _).mp hv))
  have hn : -U ⊆ U := by
    intro x hx
    obtain ⟨u, hu, rfl⟩ := mem_neg.mp hx
    exact (hU _).mpr (H.neg_mem ((hU _).mp hu))
  have hX : admissible876 U Y X := by
    obtain ⟨z, hz, hz'⟩ := hmiss
    exact ⟨hx, fun _ h => (hU _).mpr (hsub h), z, (hU _).mpr hz, hz'⟩
  obtain ⟨A, hA, hm⟩ := choose876 hX hy
  obtain ⟨y, hy', hne⟩ := moves876 hU hA hy
  have hdisj := translate876 hA hm hY hp hn y hy' hne
  have hs : A ∪ ({y}+A) ⊆ A+Y := by
    apply union_subset (subset_add_left A hy)
    rw [add_comm ({y} : Finset G)]
    exact add_subset_add_left (singleton_subset_iff.mpr hy')
  have hc := card_le_card hs
  rw [card_union_of_disjoint hdisj, card_singleton_add] at hc
  have ht : #Y ≤ #(A+Y) := card_le_card_add_left hA.1
  have hm' := (hm X hX).1
  omega

/-- An aperiodic sum has an incomplete occupied coset unless Y is trivial.
Apply the previous estimate in that coset and keep every other term. -/
private theorem weak876 {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (X Y : Finset G) (_hx : X.Nonempty) (hy : 0 ∈ Y) (h : Aper876 (X+Y)) :
    2*X.card+Y.card ≤ 2*(X+Y).card+1 := by
  classical
  let H := AddSubgroup.closure (Y : Set G)
  have hY (y : G) (hy : y ∈ Y) : y ∈ H := AddSubgroup.subset_closure hy
  by_cases hall : ∀ x ∈ X, ∀ g ∈ H, x+g ∈ X+Y
  · have hsing : Y ⊆ {0} := by
      intro y hy'
      apply mem_singleton.mpr
      apply h y
      intro t ht
      obtain ⟨x, hx', z, hz, rfl⟩ := mem_add.mp ht
      rw [add_left_comm]
      exact hall _ hx' _ (H.add_mem (hY _ hy') (hY _ hz))
    have hs := card_le_card hsing
    rw [card_singleton] at hs
    have := card_le_card (subset_add_left X hy)
    omega
  push Not at hall
  obtain ⟨x, hx', g, hg, hmiss⟩ := hall
  let Z := univ.filter fun z => z ∈ H ∧ x+z ∈ X
  have hz (z : G) : z ∈ Z ↔ z ∈ H ∧ x+z ∈ X := by simp [Z]
  have hZ : Z.Nonempty := ⟨0, (hz _).mpr ⟨H.zero_mem, by simpa using hx'⟩⟩
  have hsub : (Z : Set G) ⊆ H := fun _ h => ((hz _).mp h).1
  have hX : {x}+Z ⊆ X := by
    intro t ht
    obtain ⟨u, hu, z, hz', rfl⟩ := mem_add.mp ht
    rw [mem_singleton.mp hu]
    exact ((hz _).mp hz').2
  have hXY : {x}+(Z+Y) ⊆ X+Y := by rw [← add_assoc]; exact add_subset_add_right hX
  have hnot : g ∉ Z+Y := fun h => hmiss (hXY (mem_add.mpr ⟨x, mem_singleton_self _, g, h, rfl⟩))
  have hat := atom876 Z Y hZ hy hsub ⟨g, hg, hnot⟩
  have hdisj : Disjoint (X \ ({x}+Z)) ({x}+(Z+Y)) := by
    apply disjoint_left.mpr
    intro t ht ht'
    obtain ⟨u, hu, b, hb, rfl⟩ := mem_add.mp ht'
    obtain rfl := mem_singleton.mp hu
    obtain ⟨z, hz', y, hy', rfl⟩ := mem_add.mp hb
    apply (mem_sdiff.mp ht).2
    have hm := H.add_mem (hsub hz') (hY _ hy')
    exact mem_add.mpr ⟨_, mem_singleton_self _, z+y, (hz _).mpr ⟨hm, (mem_sdiff.mp ht).1⟩, rfl⟩
  have hc := card_le_card (union_subset
    (show X \ ({x}+Z) ⊆ X+Y from sdiff_subset.trans (subset_add_left X hy)) hXY)
  rw [card_union_of_disjoint hdisj, card_singleton_add] at hc
  have hs := card_sdiff_add_card_eq_card hX
  rw [card_singleton_add] at hs
  omega

/- ## Growth of translated sets -/

/-- The size gained by translating twice is at most the sum of the
individual gains. Count the intermediate translate in both unions. -/
private theorem translate_subadd876 {G : Type} [AddCommGroup G] [DecidableEq G]
    (X : Finset G) (a b : G) :
    #(X ∪ ({a+b}+X)) + #X ≤ #(X ∪ ({a}+X)) + #(X ∪ ({b}+X)) := by
  let U := X ∪ ({a}+X)
  let V := ({a} : Finset G) + (X ∪ ({b}+X))
  have hu : X ∪ ({a+b}+X) ⊆ U ∪ V := by
    apply union_subset_union (show X ⊆ U from subset_union_left)
    rw [← singleton_add_singleton, add_assoc]
    exact add_subset_add_left subset_union_right
  have hi : {a}+X ⊆ U ∩ V :=
    subset_inter subset_union_right (add_subset_add_left subset_union_left)
  have hc := Nat.add_le_add (card_le_card hu) (card_le_card hi)
  rw [card_singleton_add, card_union_add_card_inter] at hc
  unfold V at hc
  rw [card_singleton_add] at hc
  exact hc

/-- For each x in X the translates containing x are indexed by a subset
of x-X. Counting these incidences gives a translate with small overlap. -/
private theorem small_overlap876 {G : Type} [AddCommGroup G] [DecidableEq G]
    (X B : Finset G) (hsize : 4* #X < 3* #B) :
    ∃ b ∈ B, 4* #(X ∩ ({b}+X)) ≤ 3* #X := by
  have hcnt : (∑ b ∈ B, #(X ∩ ({b}+X))) ≤ #X * #X := by
    calc
      _ = ∑ x ∈ X, #(B.filter (fun b => x ∈ ({b} : Finset G)+X)) := by
        simp_rw [← filter_mem_eq_inter, card_eq_sum_ones, sum_filter]
        exact sum_comm
      _ ≤ ∑ _x ∈ X, #X := by
        refine sum_le_sum fun x _ => ?_
        have hsub : B.filter (fun b => x ∈ ({b} : Finset G)+X) ⊆ {x}+(-X) := by
          intro b hb
          obtain ⟨u, hu, y, hy, he⟩ := mem_add.mp (mem_filter.mp hb).2
          obtain rfl := mem_singleton.mp hu
          exact mem_add.mpr ⟨x, mem_singleton_self _, -y, mem_neg.mpr ⟨y, hy, rfl⟩,
            by rw [← he, add_neg_cancel_right]⟩
        have hc := card_le_card hsub
        rwa [card_singleton_add, card_neg] at hc
      _ = _ := by rw [sum_const, smul_eq_mul]
  by_contra! h
  have hne : B.Nonempty := card_pos.mp (by omega)
  have hs := sum_lt_sum_of_nonempty hne h
  rw [sum_const, smul_eq_mul, ← mul_sum] at hs
  linarith only [hcnt, hs, Nat.mul_le_mul_right (#X) hsize.le]

/-- Bounds on translation gains propagate to the k-fold sumset. -/
private theorem gain_nsmul876 {G : Type} [AddCommGroup G] [DecidableEq G]
    (X Y : Finset G) (m : ℕ)
    (hY : ∀ t ∈ Y, 80* #(X ∪ ({t}+X)) ≤ 80* #X + m)
    (k : ℕ) (b : G) (hb : b ∈ k • Y) :
    80* #(X ∪ ({b}+X)) ≤ 80* #X + k*m := by
  induction k generalizing b with
  | zero =>
    rw [zero_smul, Finset.mem_zero] at hb
    simp [hb, Finset.singleton_zero]
  | succ k ih =>
    rw [succ_nsmul] at hb
    obtain ⟨a, ha, t, ht, rfl⟩ := mem_add.mp hb
    have hu := ih a ha
    have hv := hY t ht
    have hw := translate_subadd876 X a t
    rw [Nat.succ_mul k m]
    omega

/-- Grow the sumset of the remaining labels until it yields a translate
of X with small overlap. Subadditivity gives the claimed single label. -/
private theorem gain876 {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (X T H : Finset G) (m : ℕ) (hm : 1000 < m) (hx : m/8 ≤ X.card)
    (ht : 3*m ≤ 4*T.card)
    (hH : ∀ g : G, g ∈ H ↔ g ∈ AddSubgroup.closure (T : Set G))
    (hlarge : 4*X.card < 3*H.card) :
    ∃ t ∈ T, 80*X.card + m ≤ 80*(X ∪ ({t}+X)).card := by
  let Y := insert (0 : G) T
  have hy : 0 ∈ Y := mem_insert_self _ _
  have hTY : T ⊆ Y := subset_insert _ _
  let L := AddSubgroup.closure (Y : Set G)
  have hHL (g : G) (hg : g ∈ H) : g ∈ L :=
    AddSubgroup.closure_mono (show (T : Set G) ⊆ (Y : Set G) from hTY) ((hH g).mp hg)
  have hsub (n : ℕ) : ((n • Y : Finset G) : Set G) ⊆ L := by
    induction n with
    | zero =>
      rw [zero_smul]
      intro g hg
      rw [Finset.mem_zero.mp hg]
      exact L.zero_mem
    | succ n ih =>
      rw [succ_nsmul]
      intro g hg
      obtain ⟨a, ha, t, ht', rfl⟩ := mem_add.mp hg
      exact L.add_mem (ih ha) (AddSubgroup.subset_closure ht')
  have hgrowth (n : ℕ) : #H ≤ #(n • Y) ∨ n * #Y ≤ 2 * #(n • Y) := by
    induction n with
    | zero => right; simp
    | succ n ih =>
      rw [succ_nsmul]
      by_cases h : #H ≤ #(n • Y + Y)
      · exact Or.inl h
      obtain ⟨g, hg, hmiss⟩ := exists_mem_notMem_of_card_lt_card (lt_of_not_ge h)
      have ha := atom876 (n • Y) Y ⟨0, zero_mem_nsmul hy⟩ hy (hsub n)
        ⟨g, hHL g hg, hmiss⟩
      have hle := card_le_card (subset_add_left (n • Y) hy)
      right
      rw [Nat.succ_mul]
      omega
  let k := 4* #X / m + 1
  have hk : 4* #X < k*m := by
    rw [mul_comm k]
    exact Nat.lt_mul_div_succ _ (by omega)
  have hk' : k*m < 20* #X := by
    unfold k
    rw [Nat.succ_mul]
    have := Nat.div_mul_le_self (4* #X) m
    omega
  have hky : 3* #X < k * #Y := by
    have hty : 3*m ≤ 4* #Y := by have := card_le_card hTY; omega
    have hmul := Nat.mul_le_mul_left k hty
    rw [mul_left_comm k 3, mul_left_comm k 4] at hmul
    omega
  have hsize : 4* #X < 3* #(k • Y) := by have := hgrowth k; omega
  obtain ⟨b, hb, hc⟩ := small_overlap876 X (k • Y) hsize
  by_contra! h
  have hY (t : G) (ht' : t ∈ Y) : 80* #(X ∪ ({t}+X)) ≤ 80* #X + m := by
    rcases mem_insert.mp ht' with rfl | ht'
    · simp [Finset.singleton_zero]
    · exact (h t ht').le
  have hb' := gain_nsmul876 X Y m hY k b hb
  have hu := card_union_add_card_inter X ({b}+X)
  rw [card_singleton_add] at hu
  omega

/- ## Quadratic growth of aperiodic subset sums -/

/-- When the sumset has less than twice the size of the second summand,
the first summand lies in the subgroup. A missing element z then
gives disjoint subsets X and z − Y of that subgroup. -/
private theorem quadLarge876 {G : Type} [AddCommGroup G] [DecidableEq G]
    (X Y H : Finset G) (K : AddSubgroup G) (hH : ∀ g, g ∈ H ↔ g ∈ K)
    (hx : 0 ∈ X) (hy : 0 ∈ Y) (hY : (Y : Set G) ⊆ K) (hy' : 1 < Y.card)
    (ha : Aper876 (X+Y)) (hs : (X+Y).card < 2*Y.card) : 4*X.card < 3*H.card := by
  have hX : (X : Set G) ⊆ K := by
    intro x hxx
    by_contra hn
    have hd : Disjoint Y ({x}+Y) := by
      apply disjoint_left.mpr
      intro z hz hz'
      obtain ⟨a, ha, b, hb, rfl⟩ := mem_add.mp hz'
      have hsub := K.sub_mem (hY hz) (hY hb)
      rw [add_sub_cancel_right, mem_singleton.mp ha] at hsub
      exact hn hsub
    have hc := card_le_card (union_subset (subset_add_right Y hx)
      (add_subset_add_right (singleton_subset_iff.mpr hxx)))
    rw [card_union_of_disjoint hd, card_singleton_add] at hc
    omega
  have hmiss : ∃ z ∈ K, z ∉ X+Y := by
    by_contra! hall
    have hsing : Y ⊆ {0} := by
      intro y hyy
      apply mem_singleton.mpr
      apply ha y
      intro z hz
      obtain ⟨x, hx', b, hb, rfl⟩ := mem_add.mp hz
      exact hall _ (K.add_mem (hY hyy) (K.add_mem (hX hx') (hY hb)))
    have hc := card_le_card hsing
    rw [card_singleton] at hc
    omega
  obtain ⟨z, hz, hn⟩ := hmiss
  have hd : Disjoint X ({z}+(-Y)) := by
    apply disjoint_left.mpr
    intro x hx' hx''
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_add.mp hx''
    obtain ⟨y, hy, rfl⟩ := mem_neg.mp hb
    exact hn (mem_add.mpr ⟨_, hx', _, hy, by rw [neg_add_cancel_right, mem_singleton.mp ha]⟩)
  have hsub : X ∪ ({z}+(-Y)) ⊆ H := by
    intro x hx'
    apply (hH _).mpr
    rcases mem_union.mp hx' with h | h
    · exact hX h
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_add.mp h
    obtain ⟨y, hy, rfl⟩ := mem_neg.mp hb
    rw [mem_singleton.mp ha]
    exact K.add_mem hz (K.neg_mem (hY hy))
  have hc := card_le_card hsub
  rw [card_union_of_disjoint hd, card_singleton_add, card_neg] at hc
  have := card_le_card (subset_add_left X hy)
  omega

private theorem quadInsert876 {G : Type} [AddCommGroup G] [DecidableEq G]
    {S : Finset G} {t : G} (ht : t ∉ S) :
    S.subsetSum ∪ ({t}+S.subsetSum) ⊆ (insert t S).subsetSum := by
  apply union_subset (subsetSum_mono (subset_insert _ _))
  intro x hx
  obtain ⟨a, ha, y, hy, rfl⟩ := mem_add.mp hx
  obtain ⟨B, hB, rfl⟩ := mem_subsetSum_iff.mp hy
  exact mem_subsetSum_iff.mpr ⟨insert t B, insert_subset_insert t hB, by
    rw [sum_insert (fun h => ht (hB h)), mem_singleton.mp ha]⟩

/-- Aperiodic subset sums grow quadratically. Greedily adjoin one label
at a time, keeping at least three quarters for the induction hypothesis. -/
private theorem quad876 {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (R : Finset G) (h : Aper876 R.subsetSum) :
    R.card^2 ≤ 1000*R.subsetSum.card := by
  classical
  induction R using Finset.strongInductionOn with
  | _ R ih =>
    by_cases hm : R.card ≤ 1000
    · rw [sq]
      exact Nat.mul_le_mul hm (card_le_card subset_subsetSum)
    replace hm := lt_of_not_ge hm
    by_contra! hbad
    have fill (k : ℕ) (hk : k ≤ R.card/9) :
        ∃ S ⊆ R, S.card = R.card/8 + k ∧ k*R.card ≤ 80*S.subsetSum.card := by
      induction k with
      | zero =>
        obtain ⟨S, hS, hs⟩ := exists_subset_card_eq (show R.card/8 ≤ R.card by omega)
        exact ⟨S, hS, hs, by simp⟩
      | succ k ihk =>
        obtain ⟨S, hS, hs, hw⟩ := ihk (by omega)
        let T := R \ S
        have hT : T ⊆ R := sdiff_subset
        have hcard : T.card + S.card = R.card := card_sdiff_add_card_eq_card hS
        have ht : 3*R.card ≤ 4*T.card := by omega
        have ht' : T ⊂ R := ⟨hT, fun h => by have := card_le_card h; omega⟩
        have hi := ih T ht' (aper_subsetSum_mono876 hT h)
        have hdec : S.subsetSum + T.subsetSum = R.subsetSum := by
          rw [← subsetSum_add876 (show Disjoint S T from disjoint_sdiff), union_comm]
          exact congrArg subsetSum (sdiff_union_of_subset hS)
        have hsmall : (S.subsetSum + T.subsetSum).card < 2*T.subsetSum.card := by
          rw [hdec]
          nlinarith only [hbad, hi, Nat.pow_le_pow_left ht 2, Nat.zero_le T.subsetSum.card]
        let K := AddSubgroup.closure (T : Set G)
        let H := univ.filter (· ∈ K)
        have hH (g : G) : g ∈ H ↔ g ∈ K := by simp [H]
        have hY : (T.subsetSum : Set G) ⊆ K := by
          intro y hy
          obtain ⟨B, hB, rfl⟩ := mem_subsetSum_iff.mp hy
          exact K.sum_mem (fun _ hx => AddSubgroup.subset_closure (hB hx))
        have hsy : T.card ≤ T.subsetSum.card := card_le_card subset_subsetSum
        have hsx : S.card ≤ S.subsetSum.card := card_le_card subset_subsetSum
        have hlarge := quadLarge876 S.subsetSum T.subsetSum H K hH
          zero_mem_subsetSum zero_mem_subsetSum hY (by omega) (by rw [hdec]; exact h) hsmall
        obtain ⟨t, htT, hgain⟩ := gain876 S.subsetSum T H R.card hm (by omega) ht hH hlarge
        obtain ⟨htR, htS⟩ := mem_sdiff.mp htT
        refine ⟨insert t S, insert_subset htR hS, ?_, ?_⟩
        · rw [card_insert_of_notMem htS, hs, Nat.add_assoc]
        · have := card_le_card (quadInsert876 htS)
          rw [Nat.succ_mul]
          omega
    obtain ⟨S, hS, _, hw⟩ := fill (R.card/9) le_rfl
    have hs := card_le_card (subsetSum_mono hS)
    have hm' : R.card ≤ 10*(R.card/9) := by omega
    have hbound := Nat.mul_le_mul_right R.card hm'
    rw [← sq, Nat.mul_assoc] at hbound
    omega

/- ## Dyadic blocks and the obstruction to aperiodicity -/

/-- Add the labels in `S` one quotient class at a time. The sum `P` of
the squared class sizes controls both their total size and the growth of
the set of attainable residues. -/
private theorem quotientBound876 (q : ℕ) [NeZero q] (A : Set ℕ) (S : Finset ℕ) (M : ℕ)
    (hd : Disjoint A (S : Set ℕ)) (ha : Aper876 (res876 q (A ∪ S)))
    (hm : ∀ x ∈ S, x / q < M) :
    ∃ P : ℕ, S.card^2 ≤ M*P ∧
      2000*(res876 q A).card + P ≤ 2000*(res876 q (A ∪ S)).card + 1000*M := by
  let E (i : ℕ) := S.filter (fun x => x / q = i)
  let F (i : ℕ) : Set ℕ := A ∪ {x | x ∈ S ∧ x / q < i}
  have hF (i : ℕ) : F i ⊆ A ∪ (S : Set ℕ) := by
    rintro x (hx | hx)
    · exact Or.inl hx
    · exact Or.inr hx.1
  refine ⟨∑ i ∈ range M, (E i).card^2, ?_, ?_⟩
  · have hcard : S.card = ∑ i ∈ range M, (E i).card :=
      card_eq_sum_card_fiberwise (f := fun x : ℕ => x / q)
        (fun x hx => mem_range.mpr (hm x hx))
    rw [hcard]
    simpa only [one_mul, one_pow, sum_const, smul_eq_mul, mul_one, card_range] using
      sum_mul_sq_le_sq_mul_sq (range M) (fun _ => (1 : ℕ)) (fun i => (E i).card)
  have step (i : ℕ) :
      2000*(res876 q (F i)).card + (E i).card^2 ≤
        2000*(res876 q (F (i+1))).card + 1000 := by
    have hdis : Disjoint (F i) (E i : Set ℕ) := by
      apply Set.disjoint_left.mpr
      intro x hx he
      obtain ⟨hs, hi⟩ := mem_filter.mp he
      rcases hx with hx | hx
      · exact Set.disjoint_left.mp hd hx hs
      · exact hx.2.ne hi
    have heq : F i ∪ (E i : Set ℕ) = F (i+1) := by
      ext x
      simp only [F, E, Set.mem_union, Set.mem_ofPred_eq, mem_coe, mem_filter,
        Nat.lt_succ_iff, le_iff_lt_or_eq]
      tauto
    have hinj : Set.InjOn (fun x : ℕ => (x : ZMod q)) (E i) := by
      intro x hx y hy hxy
      have hr := (ZMod.natCast_eq_natCast_iff' x y q).mp hxy
      have hdiv := (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
      calc
        x = x % q + q * (x / q) := (Nat.mod_add_div x q).symm
        _ = y % q + q * (y / q) := by rw [hr, hdiv]
        _ = y := Nat.mod_add_div y q
    have hquad : (E i).card^2 ≤ 1000*(res876 q (E i)).card := by
      have haper := aper_mono876 (A := (E i : Set ℕ))
        (fun _ hx => Or.inr (mem_filter.mp hx).1) ha
      rw [res_subsetSum876 q (E i) hinj] at haper ⊢
      simpa only [card_image_of_injOn hinj] using quad876 _ haper
    have hsum : res876 q (F i) + res876 q (E i) = res876 q (F (i+1)) := by
      rw [← res_add876 q hdis, heq]
    have hw := weak876 (res876 q (F i)) (res876 q (E i))
      ⟨0, zero_res876 _ _⟩ (zero_res876 _ _) (hsum.symm ▸ aper_mono876 (hF (i+1)) ha)
    rw [hsum] at hw
    omega
  have bound (k : ℕ) :
      2000*(res876 q A).card + (∑ i ∈ range k, (E i).card^2) ≤
        2000*(res876 q (F k)).card + 1000*k := by
    induction k with
    | zero => simp [F]
    | succ k ih =>
      rw [sum_range_succ]
      have := step k
      omega
  exact (bound M).trans (Nat.add_le_add_right
    (Nat.mul_le_mul_left _ (card_le_card (res_mono876 q (hF M)))) _)

/-- With `r = ⌊√q⌋`, the labels indexed from `2^j r` to `2^(j+1) r - 1`
have at most `D (2^j)^2` quotient classes. Each scale up to a fixed `J`
must therefore add a fixed positive proportion of all residues when `q`
is large. -/
private theorem blocks876 (b : ℕ → ℕ) (hb : StrictMono b) (hf : Fast344 b) :
    ∃ Q : ℕ, ∀ q : ℕ, ∀ [NeZero q], Q < q → ¬ Aper876 (res876 q (Set.range b)) := by
  obtain ⟨C, hC⟩ := hf
  let D := 4*C+1
  let J := 12000*D+1
  let M (j : ℕ) := (2^j)^2 * D
  refine ⟨6000*(D*M J), ?_⟩
  intro q _ hq ha
  have hpos : 0 < q := NeZero.pos q
  let r := Nat.sqrt q
  have hr : q ≤ 3*r^2 := by
    have h₁ := Nat.sqrt_le_add q
    have h₂ := Nat.le_mul_self (Nat.sqrt q)
    rw [sq]
    unfold r
    omega
  let n (j : ℕ) := 2^j * r
  let A (j : ℕ) := b '' Set.Iio (n j)
  let f (j : ℕ) := (res876 q (A j)).card
  have step (j : ℕ) (hj : j < J) :
      q + 12000*(D*f j) ≤ 12000*(D*f (j+1)) := by
    have hn : n (j+1) = 2*n j := by
      unfold n
      rw [pow_succ]
      ring
    let S := (Ico (n j) (2*n j)).image b
    have hd : Disjoint (A j) (S : Set ℕ) := by
      apply Set.disjoint_left.mpr
      rintro _ ⟨i, hi, rfl⟩ hs
      obtain ⟨k, hk, he⟩ := mem_image.mp hs
      exact (not_lt_of_ge ((mem_Ico.mp hk).1.trans_eq (hb.injective he))) hi
    have hs : A j ∪ (S : Set ℕ) ⊆ A (j+1) := by
      rintro x (hx | hx)
      · obtain ⟨i, hi, rfl⟩ := hx
        refine ⟨i, ?_, rfl⟩
        change i < n j at hi
        change i < n (j+1)
        omega
      · obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
        exact ⟨i, show i < n (j+1) from (mem_Ico.mp hi).2.trans_eq hn.symm, rfl⟩
    have hap := aper_mono876 (hs.trans (Set.image_subset_range _ _)) ha
    have hm : ∀ x ∈ S, x / q < M j := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
      apply (Nat.div_lt_iff_lt_mul hpos).mpr
      calc
        b i ≤ C*(i+1)^2 := hC i
        _ ≤ C*(2*n j)^2 :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (mem_Ico.mp hi).2 _)
        _ = (2^j)^2 * (4*C) * r^2 := by unfold n; ring
        _ ≤ (2^j)^2 * (4*C) * q := Nat.mul_le_mul_left _ (Nat.sqrt_le' q)
        _ < M j * q := Nat.mul_lt_mul_of_pos_right
          (Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self _) (by positivity)) hpos
    obtain ⟨P, hP, hG⟩ := quotientBound876 q (A j) S (M j) hd hap hm
    have hsize : r^2 ≤ D*P := by
      have hc : S.card = n j := by
        unfold S
        rw [card_image_of_injective _ hb.injective, Nat.card_Ico]
        omega
      rw [hc, show n j = 2^j * r from rfl, mul_pow, show M j = (2^j)^2 * D from rfl,
        mul_assoc] at hP
      exact Nat.le_of_mul_le_mul_left hP (by positivity)
    have hcost : 6000*(D*M j) < q := by
      have hM : M j ≤ M J := Nat.mul_le_mul_right _
        (Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide) hj.le) _)
      exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hM)).trans_lt hq
    have hG' : 2000*(D*f j) + D*P ≤ 2000*(D*f (j+1)) + 1000*(D*M j) := by
      have hle : (res876 q (A j ∪ S)).card ≤ f (j+1) :=
        card_le_card (res_mono876 q hs)
      have h := Nat.mul_le_mul_left D (hG.trans (Nat.add_le_add_right
        (Nat.mul_le_mul_left _ hle) _))
      simpa only [f, Nat.mul_add, mul_left_comm D 2000, mul_left_comm D 1000] using h
    omega
  have total (k : ℕ) (hk : k ≤ J) : k*q ≤ 12000*(D*f k) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have h := ih (by omega)
      have hs := step k hk
      rw [Nat.succ_mul]
      omega
  have hcap : f J ≤ q := by
    simpa only [ZMod.card] using card_le_univ (res876 q (A J))
  have hfinal := (total J le_rfl).trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hcap))
  rw [show J = 12000*D+1 from rfl, Nat.add_mul, one_mul, mul_assoc] at hfinal
  omega

/- ## Three disjoint subsequences -/

/-- A positive increasing sequence bounded by a quadratic cannot be
subset-sum-free. The residue reserve, source of the progression, and
eventual target terms occupy three different index classes modulo three. -/
private theorem obstruction876 {A : Set ℕ} (hs : IsSubsetSumFree A)
    (a : ℕ → ℕ) (ha : StrictMono a) (hA : ∀ i, a i ∈ A) (hf : Fast344 a) : False := by
  have hslow := sparse876 hs a ha hA
  let b (i n : ℕ) := a (3*n+i)
  have hb (i : ℕ) : StrictMono (b i) := by
    intro m n hmn
    exact ha (show 3*m+i < 3*n+i by omega)
  have hfast (i : ℕ) : Fast344 (b i) := by
    obtain ⟨C, hC⟩ := hf
    refine ⟨C*(3+i)^2, fun n => ?_⟩
    calc
      b i n ≤ C*(3*n+i+1)^2 := hC _
      _ ≤ C*((3+i)*(n+1))^2 := by gcongr; nlinarith
      _ = _ := by ring
  have hsparse (i : ℕ) : Sparse344 (b i) := by
    intro C
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hslow C)
    filter_upwards [eventually_ge_atTop N] with n hn
    exact (Nat.mul_le_mul_left C (show n ≤ 3*n+i by omega)).trans (hN _ (by omega))
  obtain ⟨Q, hQ⟩ := blocks876 _ (hb 0) (hfast 0)
  obtain ⟨K, hK⟩ := small876 a ha Q
  let B := Set.range (b 0) ∪ a '' Set.Iio K
  have hBA : B ⊆ Set.range a := by
    rintro _ (⟨j, rfl⟩ | ⟨j, _, rfl⟩)
    · exact ⟨3*j+0, rfl⟩
    · exact ⟨j, rfl⟩
  have hmiss (i n : ℕ) (hi : 1 ≤ i) (hi' : i ≤ 2) :
      b (3*K+i) n ∉ B := by
    rintro (⟨j, hj⟩ | ⟨j, hj, he⟩)
    · have he : 3*j+0 = 3*n+(3*K+i) := ha.injective hj
      omega
    · have he' : j = 3*n+(3*K+i) := ha.injective he
      change j < K at hj
      omega
  let U := Set.range (b (3*K+1))
  have hBU : Disjoint B U := by
    apply Set.disjoint_left.mpr
    rintro _ h ⟨n, rfl⟩
    exact hmiss 1 n le_rfl (by decide) h
  obtain ⟨x, d, hd, hprog⟩ := sparse344 _ (hb (3*K+1)) (hsparse _) (hfast _)
  let _ : NeZero d := ⟨hd.ne'⟩
  obtain ⟨q, hq, _, haper, hperiod⟩ := period876 B d
  have hsmall : q ≤ Q := le_of_not_gt fun hgt =>
    hQ q hgt (aper_mono876 (show Set.range (b 0) ⊆ B from Set.subset_union_left) haper)
  have hall := hK q hsmall B Set.subset_union_right hBA haper
  have hdivx : q ∣ x := by
    have hx : x ∈ subsetSums U := by simpa [U] using hprog 0
    obtain ⟨s, hs', rfl⟩ := hx
    apply Finset.dvd_sum
    intro v hv
    obtain ⟨i, rfl⟩ := hs' hv
    exact hall _ ⟨3*i+(3*K+1), rfl⟩ (hmiss 1 i le_rfl (by decide))
  obtain ⟨L, hL⟩ := bounded876 B d
  let n := x+L
  let y := b (3*K+2) n
  have hny : x+L ≤ y := (hb _).id_le n
  have hyB : y ∉ B := hmiss 2 n (by decide) le_rfl
  have hyU : y ∉ U := by
    rintro ⟨j, hj⟩
    have he : 3*j+(3*K+1) = 3*n+(3*K+2) := ha.injective hj
    omega
  have hdivy : q ∣ y := hall _ ⟨3*n+(3*K+2), rfl⟩ hyB
  obtain ⟨s, hsB, hLs, hres⟩ := hL _ (hperiod (y-x) (Nat.dvd_sub hdivy hdivx))
  have hmod := (ZMod.natCast_eq_natCast_iff _ _ _).mp hres
  obtain ⟨k, hk⟩ := (Nat.modEq_iff_dvd' (show s ≤ y-x by omega)).mp hmod
  have hy : y = s + (x+k*d) := by rw [mul_comm k]; omega
  apply fresh876 hs (show y ∈ A from hA _)
  have hB' : B ⊆ A \ {y} := by
    intro u hu
    refine ⟨?_, fun he => hyB ((show u = y from he) ▸ hu)⟩
    obtain ⟨i, rfl⟩ := hBA hu
    exact hA _
  have hU' : U ⊆ A \ {y} := by
    rintro _ ⟨i, rfl⟩
    exact ⟨hA _, fun he => hyU ⟨i, he⟩⟩
  have hmem := packet_add344 hB' hU' hBU hsB (hprog k)
  rwa [← hy] at hmem

theorem solution : ¬ (∃ A : Set ℕ, A.Infinite ∧ IsSubsetSumFree A ∧ ∀ᶠ n : ℕ in atTop, gap A n < n) := by
  rintro ⟨A, hA, hs, hg⟩
  exact obstruction876 hs _ (Nat.nth_strictMono (p := (· ∈ A)) hA)
    (Nat.nth_mem_of_infinite hA) (fast876 hg)

end OpenProblemsAttempt
