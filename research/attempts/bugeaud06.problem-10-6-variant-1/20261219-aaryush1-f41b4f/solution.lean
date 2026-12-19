import FormalConjectures.Books.BugeaudDistributionModuloOne.Problem10_6
/-!
An explicit universal sequence by slowly enlarging the set of dyadic
multipliers. This addresses the ratio formulation of Bugeaud, Problem 10.6.
The existence conclusion also follows from Boshernitzan's 1983 work on
homogeneous distribution (see the updated Formal Conjectures bibliography).
Here we give a direct construction and an elementary density proof.
-/

namespace OpenProblemsAttempt
open Bugeaud06 Filter Set

noncomputable section

/-- Keep every power of two. Admit a multiplier b when the exponent
has passed exp(b). No sorting convention or representation is needed. -/
def keep (u : ℕ) : Prop :=
  ∃ a b : ℕ, 0 < b ∧ (b = 1 ∨ Real.exp b + 1 ≤ a) ∧ u = 2 ^ a * b

lemma keep_pow (a : ℕ) : keep (2 ^ a) :=
  ⟨a,1,by decide,Or.inl rfl, by simp⟩

lemma inf_keep : (Set.ofPred keep).Infinite :=
  (Set.infinite_range_of_injective
    (pow_right_strictMono₀ (show (1:ℕ) < 2 by decide)).injective).mono
    (Set.range_subset_iff.mpr keep_pow)

def seqM := Nat.nth keep

lemma incM : StrictMono seqM := Nat.nth_strictMono inf_keep

lemma boundM (n : ℕ) : seqM n ≤ 2 ^ n :=
  Nat.nth_le_of_strictMonoOn_of_mapsTo (p:=keep) (fun a => 2 ^ a)
    (fun a _ => keep_pow a) ((pow_right_strictMono₀ (by decide : (1:ℕ) < 2)).strictMonoOn _)

lemma posM (n : ℕ) : 0 < seqM n := by
  obtain ⟨a,b,hb,-,h⟩ := Nat.nth_mem_of_infinite inf_keep n
  unfold seqM
  rw [h]
  positivity

lemma bounded_factor {n i : ℕ} (hn : Real.exp 1 ≤ n) (hi : i ≤ n + 1) :
    ∃ a b : ℕ, (b : ℝ) ≤ Real.log n ∧ seqM i = 2 ^ a * b := by
  obtain ⟨a,b,hb,hb',h⟩ := Nat.nth_mem_of_infinite inf_keep i
  refine ⟨a, b, ?_, h⟩
  have ha : a ≤ i := by
    have h' : 2 ^ a ≤ seqM i := by
      unfold seqM
      rw [h]
      exact Nat.le_mul_of_pos_right _ hb
    exact (pow_right_strictMono₀ (by decide : 1 < (2:ℕ))).le_iff_le.mp
      (h'.trans (boundM i))
  have hin : (a:ℝ) ≤ (n:ℝ) + 1 := by exact_mod_cast ha.trans hi
  rw [← Real.exp_le_exp, Real.exp_log ((Real.exp_pos 1).trans_le hn)]
  rcases hb' with rfl | h'
  · simpa using hn
  · linarith

lemma sep {u v a b : ℕ} (huv : u < v) (ha : 2 ^ a ∣ u)
    (hb : 2 ^ a ∣ v) (hu : u ≤ 2 ^ a * b)
    {L : ℝ} (hs : (b : ℝ) ≤ L) :
    (u:ℝ) ≤ ((v:ℝ) - u) * L := by
  have h : 2 ^ a ≤ v - u :=
    Nat.le_of_dvd (Nat.sub_pos_of_lt huv) (Nat.dvd_sub hb ha)
  calc
    _ ≤ ((2:ℝ) ^ a) * b := by exact_mod_cast hu
    _ ≤ _ := by
      have hx : (2:ℝ) ^ a ≤ ((v - u : ℕ):ℝ) := by exact_mod_cast h
      rw [Nat.cast_sub huv.le] at hx
      exact mul_le_mul hx hs (Nat.cast_nonneg _) ((by positivity : 0 ≤ (2:ℝ)^a).trans hx)

lemma growthM : IsGenuinelySublacunary seqM := by
  refine ⟨1, one_pos, ?_⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (Real.exp 1))]
    with n hn
  have hn' : Real.exp 1 ≤ n := hn
  have hl : 0 < Real.log n :=
    Real.log_pos ((Real.one_lt_exp_iff.mpr one_pos).trans_le hn')
  have hu : (0:ℝ) < seqM n := by exact_mod_cast posM n
  have huv := incM (Nat.lt_succ_self n)
  obtain ⟨a,b,hb,h⟩ := bounded_factor hn' (Nat.le_succ n)
  obtain ⟨c,d,hd,h'⟩ := bounded_factor hn' (le_refl (n+1))
  have hs : (seqM n:ℝ) ≤ ((seqM (n+1):ℝ) - seqM n) * Real.log n := by
    rcases le_total a c with hac | hca
    · exact sep huv (a:=a) (by rw [h]; exact dvd_mul_right _ _)
        ((pow_dvd_pow 2 hac).trans (by rw [h']; exact dvd_mul_right _ _)) h.le hb
    · exact sep huv (a:=c) ((pow_dvd_pow 2 hca).trans (by rw [h]; exact dvd_mul_right _ _))
        (by rw [h']; exact dvd_mul_right _ _) (huv.le.trans h'.le) hd
  rw [le_div_iff₀ hu]
  field_simp
  linarith

local notation "T" => AddCircle (1 : ℝ)

lemma int_mod (z : ℤ) : ((z : ℝ) : T) = 0 :=
  (AddCircle.coe_eq_zero_iff _).2 ⟨z, by simp [zsmul_eq_mul]⟩

lemma mod_bound (r : ℝ) (z : ℤ) : ‖(r : T)‖ ≤ |r - z| := by
  rw [UnitAddCircle.norm_eq]
  exact round_le r z

/-- An irrational initially very close to an integer can be doubled
until the distance to that integer lies between 1/4 and 1/2. -/
lemma dyadic_escape (x : ℝ) (hx : Irrational x) :
    ∃ j : ℕ, 1 / 4 < ‖((2 ^ j * x : ℝ) : T)‖ := by
  let d := x - round x
  have hd : 0 < |d| := abs_pos.mpr (sub_ne_zero.mpr (hx.ne_int _))
  have hs : 1 ≤ (1 / 2) / |d| := by
    rw [le_div_iff₀ hd, one_mul]
    exact abs_sub_round _
  obtain ⟨j,hj,hj'⟩ := exists_nat_pow_near hs (by norm_num : (1:ℝ) < 2)
  rw [le_div_iff₀ hd] at hj
  rw [div_lt_iff₀ hd, pow_succ] at hj'
  have he : |2 ^ j * d| = 2 ^ j * |d| := by rw [abs_mul,abs_of_pos (by positivity : 0 < (2:ℝ)^j)]
  have hm : ((2 ^ j * d : ℝ) : T) = ((2 ^ j * x : ℝ) : T) := by
    dsimp [d]
    rw [mul_sub, AddCircle.coe_sub]
    have hz := int_mod ((2:ℤ) ^ j * round x)
    push_cast at hz
    rw [hz, sub_zero]
  refine ⟨j, ?_⟩
  rw [← hm, (AddCircle.norm_coe_eq_abs_iff _ (by norm_num : (1:ℝ) ≠ 0)).2 (by
    rw [he, abs_one]
    exact hj),he]
  linarith

/-- Scale the orbit by N! before escaping. Every short multiplier then
has distance bounded uniformly away from zero at the same exponent. -/
lemma uniform_escape (ξ : ℝ) (hξ : Irrational ξ) (N A : ℕ) :
    ∃ a : ℕ, A ≤ a ∧ ∀ q : ℕ, 0 < q → q ≤ N →
      1 / 4 < (N.factorial : ℝ) *
        |(q:ℝ) * (2 ^ a * ξ) - round ((q:ℝ) * (2 ^ a * ξ))| := by
  have hi := hξ.natCast_mul (show (N.factorial * 2 ^ A) ≠ 0 by
    exact mul_ne_zero (Nat.factorial_pos _).ne' (by positivity))
  push_cast at hi
  obtain ⟨j,hj⟩ := dyadic_escape _ hi
  refine ⟨j+A, by omega, ?_⟩
  intro q hq hqN
  obtain ⟨b,hb⟩ := Nat.dvd_factorial hq hqN
  let y := (q:ℝ) * (2 ^ (j+A) * ξ)
  have be : b ≤ N.factorial := by rw [hb]; exact Nat.le_mul_of_pos_left _ hq
  have eq : 2 ^ j * (↑N.factorial * 2 ^ A * ξ) = (b:ℝ) * y := by
    dsimp [y]
    rw [hb, Nat.cast_mul, pow_add]
    ring
  rw [eq] at hj
  calc
    _ < ‖((b * y : ℝ) : T)‖ := hj
    _ ≤ |(b:ℝ) * y - ((b:ℤ) * round y : ℤ)| := mod_bound _ _
    _ = b * |y - round y| := by
      push_cast
      rw [← mul_sub, abs_mul, Nat.abs_cast]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast be) (abs_nonneg _)

lemma positive_step (y : ℝ) (d : ℝ) (F : ℕ) (hd : 0 < d)
    (hF : 1 / 4 < (F:ℝ) * d) :
    ∃ t : ℕ, 0 < t ∧ t ≤ 4 * F ∧ dist (y : T) ((t * d : ℝ) : T) ≤ d := by
  let a := Int.fract y
  have ha : 0 ≤ a := Int.fract_nonneg _
  have ha' : a < 1 := Int.fract_lt_one _
  let r := ⌊a / d⌋₊
  have hr : (r:ℝ) * d ≤ a := (le_div_iff₀ hd).mp (Nat.floor_le (div_nonneg ha hd.le))
  have hr' : a < ((r:ℝ)+1) * d := (div_lt_iff₀ hd).mp (Nat.lt_floor_add_one _)
  have lt : (r:ℝ) < 4 * (F:ℝ) := by
    apply (mul_lt_mul_iff_left₀ hd).mp
    linarith
  have ltn : r < 4 * F := by exact_mod_cast lt
  refine ⟨r+1, by omega, by omega, ?_⟩
  have he : (y : T) = (a : T) := (AddCircle.coe_fract y).symm
  rw [he, dist_eq_norm, ← AddCircle.coe_sub]
  refine (mod_bound _ 0).trans ?_
  push_cast
  rw [sub_zero,abs_le]
  constructor <;> linarith

lemma net_step (y : ℝ) (d : ℝ) (F : ℕ)
    (hF : 1 / 4 < (F:ℝ) * |d|) :
    ∃ t : ℕ, 0 < t ∧ t ≤ 4 * F ∧ dist (y : T) ((t * d : ℝ) : T) ≤ |d| := by
  rcases lt_trichotomy d 0 with hd|rfl|hd
  · rw [abs_of_neg hd] at hF ⊢
    obtain ⟨t,ht,ht',h⟩ := positive_step (-y) (-d) F (neg_pos.mpr hd) hF
    rw [mul_neg, AddCircle.coe_neg, AddCircle.coe_neg,dist_neg_neg] at h
    exact ⟨t,ht,ht',h⟩
  · norm_num at hF
  · rw [abs_of_pos hd] at hF ⊢
    exact positive_step y d F hd hF

lemma congr_step (ξ : ℝ) (a q t : ℕ) (z : ℤ) :
    ((ξ * ((2 ^ a * (q * t) : ℕ) : ℝ) : ℝ) : T) =
    (((t:ℝ) * ((q:ℝ) * ((2:ℝ)^a * ξ) - z) : ℝ) : T) := by
  have hz := int_mod ((t:ℤ) * z)
  push_cast at hz ⊢
  rw [mul_sub, AddCircle.coe_sub,hz,sub_zero]
  congr 1
  ring

lemma denseM (ξ : ℝ) (hξ : Irrational ξ) :
    Dense (Set.range fun n => (↑(ξ * seqM n) : T)) := by
  rw [Metric.dense_iff]
  intro x ε hε
  obtain ⟨y,rfl⟩ := QuotientAddGroup.mk_surjective x
  obtain ⟨k,hk⟩ := exists_nat_one_div_lt hε
  let N := k + 1
  have hN : 0 < N := Nat.succ_pos _
  have hN' : 1 / ((N:ℝ) + 1) < ε := by
    refine lt_of_le_of_lt ?_ hk
    exact one_div_le_one_div_of_le (by positivity) (by dsimp [N]; push_cast; linarith)
  let B := N * (4 * N.factorial)
  obtain ⟨A,hA⟩ := exists_nat_gt (Real.exp B + 1)
  obtain ⟨a,ha,h⟩ := uniform_escape ξ hξ N A
  let w := 2 ^ a * ξ
  obtain ⟨q,hq,hqN,hq'⟩ := Real.exists_nat_abs_mul_sub_round_le w hN
  let z := round ((q:ℝ) * w)
  obtain ⟨t,ht,ht',hclose⟩ := net_step y ((q:ℝ) * w - z) N.factorial (h q hq hqN)
  have hb : q * t ≤ B := Nat.mul_le_mul hqN ht'
  have hkeep : keep (2 ^ a * (q * t)) := by
    refine ⟨a,q*t,Nat.mul_pos hq ht,Or.inr ?_,rfl⟩
    calc
      _ ≤ Real.exp B + 1 := by gcongr
      _ ≤ A := hA.le
      _ ≤ _ := by exact_mod_cast ha
  obtain ⟨n, hn⟩ : ∃ n, seqM n = 2 ^ a * (q * t) :=
    Nat.subset_range_nth (p:=keep) hkeep
  refine ⟨_, ?_, ⟨n,rfl⟩⟩
  change dist ((ξ * seqM n : ℝ) : T) (y : T) < ε
  rw [hn, congr_step ξ a q t z, dist_comm]
  exact lt_of_le_of_lt (hclose.trans hq') hN'

theorem solution :
    ∃ m : ℕ → ℕ,
    StrictMono m ∧
    IsGenuinelySublacunary m ∧
    ∀ ξ : ℝ, Irrational ξ →
      Dense (Set.range fun n => (↑(ξ * m n) : AddCircle (1 : ℝ))) :=
  ⟨seqM, incM, growthM, denseM⟩

end
end OpenProblemsAttempt

