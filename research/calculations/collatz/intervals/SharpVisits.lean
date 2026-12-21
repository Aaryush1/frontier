import CriticalEntropy
import BridgeBound

/-! A uniform pointwise estimate for distinct shortcut Collatz visits to an initial interval. -/

section PointWeight

/- The square-root-cubed weight absorbs all earlier visits and every polynomial error. -/

open Finset Real
open scoped Classical
namespace CollatzVisits.Critical
noncomputable section
namespace Edge

def rate (m : ℕ) := weight (3/2) m / R^m

lemma rate_pos (m : ℕ) : 0 < rate m := div_pos (weight_pos _ _) (pow_pos R_pos _)

lemma weight_sqrt (m : ℕ) : weight (3/2) m = (√((m:ℝ)+8))^3 := by
  rw [weight,Real.sqrt_eq_rpow,←Real.rpow_mul_natCast (by positivity)]
  norm_num

lemma weight_sq (m : ℕ) : weight (3/2) m ≤ ((m:ℝ)+8)^2 := by
  rw [weight,←Real.rpow_natCast]
  apply Real.rpow_le_rpow_of_exponent_le (by linarith [Nat.cast_nonneg (α:=ℝ) m])
  norm_num

lemma weight_lag {j m : ℕ} (hd : depth j ≤ m) :
    weight (3/2) m ≤ (3^(j+1):ℝ)^2*weight (3/2) (m-depth j) := by
  let z := ((m:ℝ)+8)/(↑(m-depth j)+8)
  have h1 : 1 ≤ z := by
    unfold z
    rw [one_le_div (by positivity)]
    gcongr
    exact Nat.sub_le _ _
  have h2 : z ≤ 3^(j+1) := by
    apply le_trans _ (small_rank j)
    unfold z
    rw [div_le_iff₀ (by positivity),Nat.cast_sub hd]
    nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) (depth j))
      (sub_nonneg.mpr (Nat.cast_le.mpr hd : (depth j:ℝ) ≤ m))]
  rw [←div_le_iff₀ (weight_pos _ _),weight,weight,
    ←div_rpow (by positivity) (by positivity)]
  change z^(3/2:ℝ) ≤ _
  apply le_trans _ (pow_le_pow_left₀ (zero_le_one.trans h1) h2 2)
  rw [←Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)

lemma rate_lag {j m : ℕ} (hd : depth j ≤ m) :
    rate m * 4^(j+1) ≤ penalty j * rate (m-depth j) := by
  have hw := weight_lag hd
  have hr := R_pos
  have hs : (3^(j+1):ℝ)^2*4^(j+1) ≤ penalty j * R^(depth j) := by
    rw [penalty,depth,pow_mul,←pow_mul,Nat.mul_comm (j+1),pow_mul,←mul_pow,←mul_pow]
    apply pow_le_pow_left₀ (by norm_num)
    have h4 := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤3/2) R_gt.le 16
    linarith
  have ha := mul_le_mul_of_nonneg_right hw (show (0:ℝ)≤4^(j+1) by positivity)
  have hb := mul_le_mul_of_nonneg_right hs (weight_pos (3/2) (m-depth j)).le
  have hu : R^m = R^(m-depth j)*R^(depth j) := by rw [←pow_add,Nat.sub_add_cancel hd]
  rw [rate,rate,hu]
  field_simp
  linarith

lemma polynomial (m : ℕ) : ((m:ℝ)+16)^5 ≤ 16^5*R^m := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    have hh : (↑(m+1):ℝ)+16 ≤ 17/16*(m+16) := by
      push_cast
      linarith [Nat.cast_nonneg (α:=ℝ) m]
    have hs : (17/16:ℝ)^5 ≤ R := by linarith [R_gt]
    apply (pow_le_pow_left₀ (by positivity) hh 5).trans
    rw [mul_pow,pow_succ]
    exact (mul_le_mul hs ih (by positivity) R_pos.le).trans_eq (by ring)

lemma rate_error (m : ℕ) : rate m * (m+1:ℝ)^3 ≤ 16^5 := by
  have hr := R_pos
  rw [rate,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  apply le_trans _ (polynomial m)
  rw [show 5=2+3 by decide,pow_add]
  apply mul_le_mul _ _ (by positivity) (by positivity)
  · apply (weight_sq m).trans
    gcongr
    norm_num
  gcongr
  norm_num

end Edge
end
end CollatzVisits.Critical

end PointWeight

section BarrierCharges

/- A crossing at either end of a word is paid by the visit count at a smaller scale. -/

open Finset Real
open scoped Classical
namespace CollatzVisits.Critical
noncomputable section
namespace Edge

def extent (m j : ℕ) := min (m+1) (4^(j+1))

def crossing (x m j i : ℕ) :=
  below x m i (depth j) ∪ below x m (m-i) (depth j)

def crossings (x m j : ℕ) := (range (extent m j)).biUnion (crossing x m j)

def charged (x m : ℕ) := (range (m+1)).biUnion (crossings x m)

lemma avoids {x m y : ℕ} (hy : y ∈ visits x (2^m)) (hc : y ∉ charged x m)
    {i : ℕ} (hi : i ≤ m) : wing i (position i y) ∧ wing i (position (m-i) y) := by
  let j := Nat.log 4 i
  have hj : j ≤ m := (Nat.log_le_self _ _).trans hi
  have he : i < extent m j := lt_min (Nat.lt_succ_of_le hi)
    (Nat.lt_pow_succ_log_self (by decide) i)
  have hh : y ∉ crossing x m j i := by
    intro hu
    apply hc
    exact mem_biUnion.mpr ⟨j,mem_range.mpr (Nat.lt_succ_of_le hj),
      mem_biUnion.mpr ⟨i,mem_range.mpr he,hu⟩⟩
  have hu : y < 2^m := (mem_visits.mp hy).1
  constructor
  · apply high_prefix (d:=depth j) hu hi
    exact le_of_not_gt (fun h ↦ hh (mem_union_left _ (mem_filter.mpr ⟨hy,h⟩)))
  apply high_prefix (d:=depth j) hu (Nat.sub_le m i)
  exact le_of_not_gt (fun h ↦ hh (mem_union_right _ (mem_filter.mpr ⟨hy,h⟩)))

lemma cover (x m : ℕ) : visits x (2^m) ⊆ bridges m ∪ charged x m := by
  intro y hy
  by_cases hc : y ∈ charged x m
  · exact mem_union_right _ hc
  apply mem_union_left
  apply mem_filter.mpr
  refine ⟨mem_range.mpr (mem_visits.mp hy).1,?_⟩
  intro i hi
  have hh := (avoids hy hc (Nat.sub_le m i)).2
  rw [Nat.sub_sub_self hi] at hh
  exact ⟨(avoids hy hc hi).1,hh⟩

lemma crossing_bound {i m : ℕ} (hi : i ≤ m) (x j : ℕ) :
    ((crossing x m j i).card:ℝ) ≤ 2*net x (m-depth j)+2*(m+1:ℝ) := by
  have hh := (Nat.cast_le (α:=ℝ)).mpr
    (card_union_le (below x m i (depth j)) (below x m (m-i) (depth j)))
  rw [Nat.cast_add] at hh
  apply hh.trans
  linarith [below_le x m i (depth j),below_le x m (m-i) (depth j),
    number_le x (m-depth j),(show (i:ℝ) ≤ m by exact_mod_cast hi),
    (show (↑(m-i):ℝ) ≤ m by exact_mod_cast Nat.sub_le m i)]

lemma crossings_bound (x m j : ℕ) :
    ((crossings x m j).card:ℝ) ≤ 2*(4:ℝ)^(j+1)*net x (m-depth j)+2*(m+1:ℝ)^2 := by
  have h0 : extent m j ≤ m+1 := min_le_left _ _
  have h1 : extent m j ≤ 4^(j+1) := min_le_right _ _
  have hs (i : ℕ) (hi : i ∈ range (extent m j)) :
      ((crossing x m j i).card:ℝ) ≤ 2*net x (m-depth j)+2*(m+1:ℝ) :=
    crossing_bound (by have := mem_range.mp hi;omega) x j
  have hh : ((crossings x m j).card:ℝ) ≤ ∑ i ∈ range (extent m j), ((crossing x m j i).card:ℝ) := by
    rw [←Nat.cast_sum]
    exact_mod_cast card_biUnion_le
  apply hh.trans
  apply (sum_le_sum hs).trans
  rw [sum_const,card_range,nsmul_eq_mul]
  have h2 : (extent m j:ℝ) ≤ m+1 := by exact_mod_cast h0
  have h3 : (extent m j:ℝ) ≤ 4^(j+1) := by exact_mod_cast h1
  linarith [mul_le_mul_of_nonneg_right h3 (net_nonneg x (m-depth j)),
    mul_le_mul_of_nonneg_right h2 (show (0:ℝ) ≤ m+1 by positivity)]

theorem sharp_charge (x m : ℕ) : net x m ≤ (bridges m).card +
    2*∑ j ∈ range (m+1), (4:ℝ)^(j+1)*net x (m-depth j) + 2*(m+1:ℝ)^3 := by
  apply (net_le x m).trans
  have hh := (Nat.cast_le (α:=ℝ)).mpr
    ((card_le_card (cover x m)).trans (card_union_le _ _))
  rw [Nat.cast_add] at hh
  apply hh.trans
  have hu : ((charged x m).card:ℝ) ≤ ∑ j ∈ range (m+1), ((crossings x m j).card:ℝ) := by
    rw [←Nat.cast_sum]
    exact_mod_cast card_biUnion_le
  have ht := hu.trans (sum_le_sum (fun j _ ↦ crossings_bound x m j))
  simp only [sum_add_distrib,mul_assoc,←mul_sum,sum_const,card_range,nsmul_eq_mul,
    Nat.cast_add,Nat.cast_one] at ht
  linarith

end Edge
end
end CollatzVisits.Critical

end BarrierCharges

section SharpVisit

/- Uniform visit bounds at the entropy exponent with a logarithmic denominator to the power 3/2. -/

open Finset Real
open scoped Classical
namespace CollatzVisits.Critical
noncomputable section
namespace Edge

def allowance := 2*(125*bridgePrice + 1000 + 2*16^5)

lemma allowance_pos : 0 < allowance := by
  have := bridgePrice_pos
  unfold allowance
  positivity

lemma weight_block_edge {m j : ℕ} (hm : m < 12*4^j) :
    weight (3/2) m ≤ 125*((2:ℝ)^j)^3 := by
  have hh : (m:ℝ) < 12*4^j := by exact_mod_cast hm
  have he : (1:ℝ) ≤ 4^j := one_le_pow₀ (by norm_num)
  have hu : √((m:ℝ)+8) ≤ 5*2^j := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity,?_⟩
    rw [mul_pow,←pow_mul,Nat.mul_comm j,pow_mul]
    norm_num
    linarith
  rw [weight_sqrt]
  exact (pow_le_pow_left₀ (by positivity) hu 3).trans_eq (by ring)

lemma bridge_cost (m : ℕ) : rate m * (bridges m).card ≤ 125*bridgePrice + 1000 := by
  have hb := bridgePrice_pos
  have hr := R_pos
  by_cases hm : m < 3
  · have h1 := card_le_card (filter_subset (safe m m) (range (2^m)))
    rw [card_range] at h1
    have h2 : ((bridges m).card:ℝ) ≤ 8 := by
      have hv : (bridges m).card ≤ 2^3 := h1.trans (Nat.pow_le_pow_right (by decide) hm.le)
      exact_mod_cast hv
    have h3 : weight (3/2) m ≤ 100 := by
      apply (weight_sq _).trans
      have : (m:ℝ) ≤ 2 := by exact_mod_cast (show m ≤ 2 by omega)
      nlinarith [Nat.cast_nonneg (α:=ℝ) m]
    have hu : rate m ≤ 100 := by
      apply (div_le_self (weight_pos _ _).le (one_le_pow₀ (show 1 ≤ R by linarith [R_gt]))).trans h3
    linarith [mul_le_mul hu h2 (by positivity) (by norm_num : (0:ℝ)≤100)]
  let j := Nat.log 4 (m/3)
  have h1 : 4^j ≤ m/3 := Nat.pow_log_le_self _ (by omega)
  have h2 : m/3 < 4^(j+1) := Nat.lt_pow_succ_log_self (by decide) _
  rw [pow_succ] at h2
  have h3 : 3*4^j ≤ m := by omega
  have h4 := weight_block_edge (j:=j) (m:=m) (by omega)
  rw [rate,div_mul_eq_mul_div,mul_div_assoc]
  apply (mul_le_mul h4 (sharp_bridge h3) (by positivity) (by positivity)).trans
  field_simp
  linarith [show (0:ℝ) ≤ (2^j)^3 by positivity]

lemma lag_cost {x m : ℕ}
    (ih : ∀ a < m, rate a*net x a ≤ allowance) (j : ℕ) :
    rate m * (4^(j+1)*net x (m-depth j)) ≤ penalty j*allowance := by
  by_cases hd : depth j ≤ m
  · have hu : m-depth j < m := Nat.sub_lt (by unfold depth at hd;omega) (by unfold depth;omega)
    rw [←mul_assoc]
    apply (mul_le_mul_of_nonneg_right (rate_lag hd) (net_nonneg _ _)).trans
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (ih _ hu) (penalty_pos j).le
  rw [Nat.sub_eq_zero_of_le (by omega : m ≤ depth j)]
  rw [net,if_pos rfl,mul_zero,mul_zero]
  exact mul_nonneg (penalty_pos _).le allowance_pos.le

lemma lags_cost {x m : ℕ}
    (ih : ∀ a < m, rate a*net x a ≤ allowance) :
    rate m * (∑ j ∈ range (m+1), (4:ℝ)^(j+1)*net x (m-depth j)) ≤ allowance/8 := by
  rw [mul_sum]
  apply (sum_le_sum (fun j _ ↦ lag_cost ih j)).trans
  rw [←sum_mul]
  have hh := penalty_sum.1.sum_le_tsum (range (m+1)) (fun i _ ↦ (penalty_pos i).le)
  rw [penalty_sum.2] at hh
  exact (mul_le_mul_of_nonneg_right hh allowance_pos.le).trans_eq (by ring)

theorem sharp_net (x m : ℕ) : rate m*net x m ≤ allowance := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    have hh := mul_le_mul_of_nonneg_left (sharp_charge x m) (rate_pos m).le
    have ha := lags_cost ih
    have hb := bridge_cost m
    have hc := rate_error m
    have hd : allowance = 2*(125*bridgePrice + 1000 + 2*16^5) := rfl
    linarith [allowance_pos]

theorem dyadic_visits (x : ℕ) {m : ℕ} (hm : 0 < m) :
    ((visits x (2^m)).card:ℝ) * ((m:ℝ)+8)^(3/2:ℝ) ≤ allowance * R^m := by
  have hr := R_pos
  have hh := sharp_net x m
  rw [net,if_neg hm.ne',rate,weight,number,div_mul_eq_mul_div,div_le_iff₀ (by positivity)] at hh
  rw [mul_comm]
  exact hh

end Edge
end
end CollatzVisits.Critical

end SharpVisit
