import SharpVisits
import BridgeBound

/-! A uniform pointwise estimate for intervals anywhere on the positive line. -/

section IntervalWitness

/- The first failure of either wall has one of eighteen possible parity counts. -/

open Finset Real
open scoped Classical
namespace CollatzVisits.Critical
noncomputable section
namespace Edge

def packet (S : Finset ℕ) (t j b : ℕ) := S.filter fun y ↦
    odds t y + depth j + 1 + b = ⌊p*t⌋₊ ∧ position t y < -level j

def pair (S : Finset ℕ) (m j i b : ℕ) := packet S i j b ∪ packet S (m-i) j b

def trays (S : Finset ℕ) (m j i : ℕ) := (range 18).biUnion (pair S m j i)

def shelf (S : Finset ℕ) (m j : ℕ) := (range (extent m j)).biUnion (trays S m j)

def rack (S : Finset ℕ) (m : ℕ) := (range (m+1)).biUnion (shelf S m)

lemma wall_pos (i : ℕ) : 17 ≤ wall i := level_ge _

lemma wall_step (i : ℕ) : wall (i+1) ≤ wall i + 16 := by
  change wall (i+1) ≤ level (Nat.log 4 i)+16
  rw [←level_step]
  exact wall_le (Nat.lt_pow_succ_log_self (by decide) i)

lemma wall_mono : Monotone wall := by
  intro i j hij
  have h := Nat.log_monotone (b:=4) hij
  unfold wall level depth
  gcongr

lemma classify {m i t y : ℕ} {S : Finset ℕ} (hy : y ∈ S) (hi : i ≤ m)
    (he : t=i ∨ t=m-i) (hs : position t y < -wall i)
    (hl : -wall i-17 ≤ position t y) : y ∈ rack S m := by
  let j := Nat.log 4 i
  let a := odds t y + depth j + 1
  let b := ⌊p*t⌋₊ - a
  have hh : (a:ℝ) < p*t := by
    unfold a
    push_cast
    change position t y < -level j at hs
    unfold position level at hs
    linarith
  have hu : p*t ≤ (a:ℝ) + 17 := by
    unfold a
    push_cast
    change -level j-17 ≤ position t y at hl
    unfold position level at hl
    linarith
  have ha : a ≤ ⌊p*t⌋₊ := Nat.le_floor hh.le
  have hb : ⌊p*t⌋₊ ≤ a + 17 := by
    have hp := p_pos
    have hh' := (Nat.floor_le (by positivity : 0 ≤ p*t)).trans hu
    exact_mod_cast hh'
  have hj : j ≤ m := (Nat.log_le_self _ _).trans hi
  have hx : i < extent m j := lt_min (Nat.lt_succ_of_le hi)
    (Nat.lt_pow_succ_log_self (by decide) i)
  have hv : y ∈ packet S t j b := mem_filter.mpr ⟨hy,show a+b = _ by unfold b;omega,hs⟩
  refine mem_biUnion.mpr ⟨j,mem_range.mpr (Nat.lt_succ_of_le hj),
    mem_biUnion.mpr ⟨i,mem_range.mpr hx,mem_biUnion.mpr ⟨b,mem_range.mpr (by unfold b;omega),?_⟩⟩⟩
  rcases he with he|he
  · rw [he] at hv;exact mem_union_left _ hv
  rw [he] at hv
  exact mem_union_right _ hv

lemma first_failure {m y : ℕ} {S : Finset ℕ} (hy : y ∈ S) {t : ℕ} (ht : t+1 ≤ m)
    (hg : fence m t (position t y)) (hb : ¬ fence m (t+1) (position (t+1) y)) :
    y ∈ rack S m := by
  have h1 : -wall t ≤ position t y := hg.1
  have h2 : -wall (m-t) ≤ position t y := hg.2
  have hp := position_next t y
  by_cases h : wing (t+1) (position (t+1) y)
  · have hu : position (t+1) y < -wall (m-(t+1)) := lt_of_not_ge (fun h' ↦ hb ⟨h,h'⟩)
    apply classify hy (Nat.sub_le m (t+1)) (Or.inr (by omega)) hu
    have hr := wall_step (m-(t+1))
    rw [show m-(t+1)+1=m-t by omega] at hr
    linarith
  apply classify hy ht (Or.inl rfl) (lt_of_not_ge h)
  linarith [wall_mono (Nat.le_succ t)]

lemma unsafe_mem {m y : ℕ} {S : Finset ℕ} (hy : y ∈ S) (hs : ¬safe m m y) :
    y ∈ rack S m := by
  unfold safe at hs
  push Not at hs
  have hz : fence m 0 (position 0 y) := by
    have h (i : ℕ) : wing i (position 0 y) := by
      simp only [wing,position,odds,range_zero,sum_empty,Nat.cast_zero,mul_zero,sub_zero]
      linarith [wall_pos i]
    exact ⟨h _,h _⟩
  have he := Nat.find_spec hs
  cases h : Nat.find hs with
  | zero => rw [h] at he;exact False.elim (he.2 hz)
  | succ t =>
    rw [h] at he
    exact first_failure hy he.1 (by
      by_contra ha
      exact Nat.find_min hs (m:=t) (by omega) ⟨by omega,ha⟩) he.2

lemma local_cover (S : Finset ℕ) (m : ℕ) : S ⊆ S.filter (safe m m) ∪ rack S m := by
  intro y hy
  by_cases h : safe m m y
  · exact mem_union_left _ (mem_filter.mpr ⟨hy,h⟩)
  exact mem_union_right _ (unsafe_mem hy h)

end Edge
end
end CollatzVisits.Critical

end IntervalWitness

section LocalGeometry

/- Translation-invariant interval bounds and contraction at a negative crossing. -/

open Finset Real
open scoped Classical
namespace CollatzVisits.Critical
noncomputable section
namespace Edge

def close (m : ℕ) (S : Finset ℕ) := ∀ y ∈ S, ∀ z ∈ S, y < z+2^m

def onPath (x : ℕ) (S : Finset ℕ) := ∀ y ∈ S, ∃ i : ℕ, T^[i] x = y

def lag (j : ℕ) := depth j+8

lemma safe_mod {m y : ℕ} (hy : safe m m y) : safe m m (y%2^m) := by
  intro i hi
  obtain ⟨a,ha⟩ := Nat.pow_dvd_pow 2 hi
  have he : 2^i * (a*(y/2^m)) + y%2^m = y := by
    rw [←mul_assoc,←ha,add_comm,Nat.mod_add_div]
  have hv := (lift_block i (a*(y/2^m)) (y%2^m)).1
  rw [he] at hv
  rw [position,←hv]
  exact hy i hi

lemma mod_order {p y z : ℕ} (h : y < z+p) (he : y%p=z%p) : y ≤ z := by
  have hy := Nat.mod_add_div y p
  have hz := Nat.mod_add_div z p
  rcases le_or_gt (y/p) (z/p) with hh|hh
  · have hu := Nat.mul_le_mul_left p hh
    omega
  have hu := Nat.mul_le_mul_left p (show z/p+1 ≤ y/p from hh)
  rw [Nat.mul_add,Nat.mul_one] at hu
  omega

lemma local_safe {m : ℕ} {S : Finset ℕ} (hc : close m S) :
    (S.filter (safe m m)).card ≤ (bridges m).card := by
  apply card_le_card_of_injOn (fun y ↦ y%2^m)
  · intro y hy
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ (by positivity)),
      safe_mod (mem_filter.mp hy).2⟩
  intro y hy z hz he
  have h1 := (mem_filter.mp hy).1
  have h2 := (mem_filter.mp hz).1
  exact le_antisymm (mod_order (hc _ h1 _ h2) he) (mod_order (hc _ h2 _ h1) he.symm)

lemma lag_power (j : ℕ) : 2^(lag j+1) ≤ 3^(depth j+1) := by
  rw [show lag j+1 = 16*j+25 by unfold lag depth;omega,show depth j+1=16*j+17 by unfold depth;omega,
    pow_add 2 (16*j),pow_add 3 (16*j)]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left (by decide : 2 ≤ 3) (16*j)) (by decide : 2^25 ≤ 3^17)

lemma contraction {q t j : ℕ} (h : (q:ℝ)-p*t < -level j) :
    3^q * 2^(lag j+1) ≤ 2^t := by
  have hv : (q:ℝ)+((depth j:ℝ)+1) < p*t := by unfold level at h;linarith
  rw [p,div_mul_eq_mul_div,lt_div_iff₀ (log_pos (by norm_num))] at hv
  have hh : (3:ℝ)^(q+(depth j+1)) < 2^t := by
    rw [←log_lt_log_iff (by positivity) (by positivity),log_pow,log_pow]
    push_cast
    linarith
  have hu : 3^(q+(depth j+1)) < 2^t := by exact_mod_cast hh
  rw [pow_add] at hu
  exact (Nat.mul_le_mul_left _ (lag_power j)).trans hu.le

lemma lag_lt {q t j m : ℕ} (h : (q:ℝ)-p*t < -level j) (ht : t ≤ m) : lag j < m := by
  have hh : 2^(lag j+1) ≤ 2^t := (Nat.le_mul_of_pos_left _ (by positivity)).trans (contraction h)
  have hu : lag j+1 ≤ t := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp hh
  omega

lemma image_close {y z m t j : ℕ} (h : y < z+2^m) (ht : t ≤ m)
    (he : odds t y = odds t z) (hh : position t y < -level j) :
    T^[t] y < T^[t] z + 2^(m-lag j) := by
  have hl := (lag_lt hh ht).le
  have hu : 3^(odds t y) * 2^(m+1) ≤ 2^t * 2^(m-lag j) := by
    have hv := Nat.mul_le_mul_right (2^(m-lag j)) (contraction hh)
    rw [mul_assoc,←pow_add,show lag j+1+(m-lag j)=m+1 by omega] at hv
    exact hv
  apply lt_of_mul_lt_mul_left _ (by positivity : 0 ≤ 2^t)
  calc
    2^t*T^[t] y ≤ 3^(odds t y)*(y+2^t) := upper _ _
    _ < 3^(odds t y)*(z+2^(m+1)) := by
      apply Nat.mul_lt_mul_of_pos_left _ (by positivity)
      rw [pow_succ]
      have := Nat.pow_le_pow_right (by decide : 0<2) ht
      omega
    _ ≤ 2^t*(T^[t] z+2^(m-lag j)) := by
      rw [mul_add,mul_add]
      apply Nat.add_le_add _ hu
      rw [he]
      exact lower _ _

lemma rate_eight {m : ℕ} (hm : 8 ≤ m) : rate m ≤ rate (m-8)/6 := by
  have hw1 : (m:ℝ)+8 ≤ 2*(↑(m-8)+8) := by
    rw [Nat.cast_sub hm]
    push_cast
    linarith [show (8:ℝ) ≤ m by exact_mod_cast hm]
  have hw2 : weight (3/2) m ≤ 4*weight (3/2) (m-8) := by
    unfold weight
    apply (Real.rpow_le_rpow (by positivity) hw1 (by norm_num : (0:ℝ) ≤ 3/2)).trans
    rw [Real.mul_rpow (by norm_num) (by positivity)]
    gcongr
    rw [show (4:ℝ)=2^(2:ℕ) by norm_num,←Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  have hr := R_pos
  have h8 : 24 ≤ R^8 := by
    linarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 3/2) R_gt.le 8]
  have he : R^m=R^(m-8)*R^8 := by rw [←pow_add,Nat.sub_add_cancel hm]
  rw [rate,rate,he]
  field_simp
  linarith [mul_le_mul_of_nonneg_right h8 (weight_pos (3/2) (m-8)).le]

lemma local_lag {j m : ℕ} (hd : lag j ≤ m) :
    rate m * 4^(j+1) ≤ penalty j/6 * rate (m-lag j) := by
  unfold lag at *
  apply (rate_lag (show depth j ≤ m by omega)).trans
  rw [←Nat.sub_sub,div_mul_eq_mul_div,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (rate_eight (by omega)) (penalty_pos j).le

end Edge
end
end CollatzVisits.Critical

end LocalGeometry

section IntervalCount

/- An induction uniform over all translations of each interval. -/

open Finset Real
open scoped Classical
namespace CollatzVisits.Critical
noncomputable section
namespace Edge

def localAllowance := 4*(125*bridgePrice + 1000 + 36*16^5)

lemma localAllowance_pos : 0 < localAllowance := by
  have := bridgePrice_pos
  unfold localAllowance
  positivity

def pricePerPacket (j m : ℕ) :=
  rate m * (m:ℝ) + penalty j/6*localAllowance/(4:ℝ)^(j+1)

def smaller (x m : ℕ) :=
  ∀ k < m, ∀ A : Finset ℕ, close k A → onPath x A → rate k*A.card ≤ localAllowance

variable {x m t : ℕ} {S : Finset ℕ}

lemma image_path (hp : onPath x S) (t : ℕ) : onPath x (S.image (T^[t])) := by
  intro y hy
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
  obtain ⟨i,hi⟩ := hp z hz
  exact ⟨t+i,by rw [Function.iterate_add_apply,hi]⟩

lemma packet_cost (hc : close m S) (hp : onPath x S) (ih : smaller x m) (ht : t ≤ m)
    (j b : ℕ) : rate m * (packet S t j b).card ≤ pricePerPacket j m := by
  have hr := (rate_pos m).le
  have hd := (penalty_pos j).le
  have ha := localAllowance_pos
  let G := packet S t j b
  let U := G.image (T^[t])
  have hg : onPath x G := fun y hy ↦ hp y (mem_filter.mp hy).1
  have hs : rate m * U.card ≤ penalty j/6*localAllowance/(4:ℝ)^(j+1) := by
    by_cases he : G.Nonempty
    · obtain ⟨u,hu⟩ := he
      have hlag := lag_lt (mem_filter.mp hu).2.2 ht
      have hl : m-lag j < m := Nat.sub_lt (by omega) (by unfold lag;omega)
      have hx : close (m-lag j) U := by
        intro a ha' c hc'
        obtain ⟨y,hy,rfl⟩ := mem_image.mp ha'
        obtain ⟨z,hz,rfl⟩ := mem_image.mp hc'
        obtain ⟨hy',hy1,hy2⟩ := mem_filter.mp hy
        obtain ⟨hz',hz1,_⟩ := mem_filter.mp hz
        exact image_close (hc _ hy' _ hz') ht (by omega) hy2
      have hu' := ih _ hl U hx (image_path hg t)
      rw [le_div_iff₀ (by positivity),mul_right_comm]
      apply (mul_le_mul_of_nonneg_right (local_lag hlag.le) (Nat.cast_nonneg _)).trans
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hu' (by positivity)
    rw [show U = ∅ by simp [U,not_nonempty_iff_eq_empty.mp he],card_empty,Nat.cast_zero,mul_zero]
    positivity
  have hh := (Nat.cast_le (α:=ℝ)).mpr (path_loss T x G hg t)
  rw [Nat.cast_add] at hh
  have ht' : (t:ℝ) ≤ m := by exact_mod_cast ht
  change (G.card:ℝ) ≤ U.card+t at hh
  change rate m * G.card ≤ _
  unfold pricePerPacket
  linarith [mul_le_mul_of_nonneg_left hh hr,mul_le_mul_of_nonneg_left ht' hr]

lemma trays_cost (hc : close m S) (hp : onPath x S) (ih : smaller x m) (j i : ℕ)
    (hi : i ≤ m) : rate m * (trays S m j i).card ≤ 36*pricePerPacket j m := by
  have hh (b : ℕ) : rate m * (pair S m j i b).card ≤ 2*pricePerPacket j m := by
    have h := (Nat.cast_le (α:=ℝ)).mpr (card_union_le (packet S i j b) (packet S (m-i) j b))
    rw [Nat.cast_add] at h
    apply (mul_le_mul_of_nonneg_left h (rate_pos m).le).trans
    linarith [packet_cost hc hp ih hi j b,packet_cost hc hp ih (Nat.sub_le m i) j b]
  have hu : ((trays S m j i).card:ℝ) ≤ ∑ b ∈ range 18, ((pair S m j i b).card:ℝ) := by
    rw [←Nat.cast_sum]
    exact_mod_cast card_biUnion_le
  apply (mul_le_mul_of_nonneg_left hu (rate_pos m).le).trans
  rw [mul_sum]
  apply (sum_le_sum (fun b _ ↦ hh b)).trans
  rw [sum_const,card_range,nsmul_eq_mul]
  push_cast
  linarith

lemma shelf_cost (hc : close m S) (hp : onPath x S) (ih : smaller x m) (j : ℕ) :
    rate m * (shelf S m j).card ≤ 36*(rate m * (m+1:ℝ)^2 + penalty j/6*localAllowance) := by
  have hu : ((shelf S m j).card:ℝ) ≤
      ∑ i ∈ range (extent m j), ((trays S m j i).card:ℝ) := by
    rw [←Nat.cast_sum]
    exact_mod_cast card_biUnion_le
  have h0 : extent m j ≤ m+1 := min_le_left _ _
  have h1 : extent m j ≤ 4^(j+1) := min_le_right _ _
  apply (mul_le_mul_of_nonneg_left hu (rate_pos m).le).trans
  rw [mul_sum]
  apply (sum_le_sum (fun i hi ↦ trays_cost hc hp ih j i
    (Nat.le_of_lt_succ (lt_of_lt_of_le (mem_range.mp hi) h0)))).trans
  rw [sum_const,card_range,nsmul_eq_mul,pricePerPacket,mul_left_comm]
  have h2 : (extent m j:ℝ) ≤ m+1 := by exact_mod_cast h0
  have h3 : (extent m j:ℝ) ≤ 4^(j+1) := by exact_mod_cast h1
  have hd := penalty_pos j
  have ha := localAllowance_pos
  have hr := rate_pos m
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [mul_add]
  apply add_le_add
  · have hh := mul_le_mul_of_nonneg_right h2 (show 0 ≤ rate m * (m:ℝ) by positivity)
    have hz : 0 ≤ rate m * (m:ℝ) := by positivity
    linarith
  rw [←mul_div_assoc,div_le_iff₀ (by positivity),mul_comm]
  exact mul_le_mul_of_nonneg_left h3 (by positivity)

lemma rack_cost (hc : close m S) (hp : onPath x S) (ih : smaller x m) :
    rate m * (rack S m).card ≤ 36*16^5 + 3/4*localAllowance := by
  have hu : ((rack S m).card:ℝ) ≤ ∑ j ∈ range (m+1), ((shelf S m j).card:ℝ) := by
    rw [←Nat.cast_sum]
    exact_mod_cast card_biUnion_le
  apply (mul_le_mul_of_nonneg_left hu (rate_pos m).le).trans
  rw [mul_sum]
  apply (sum_le_sum (fun j _ ↦ shelf_cost hc hp ih j)).trans
  rw [←mul_sum,sum_add_distrib,sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one,
    ←sum_mul,←sum_div]
  have hh := penalty_sum.1.sum_le_tsum (range (m+1)) (fun i _ ↦ (penalty_pos i).le)
  rw [penalty_sum.2] at hh
  linarith [rate_error m,mul_le_mul_of_nonneg_right hh localAllowance_pos.le]

theorem local_net (x m : ℕ) (S : Finset ℕ) (hc : close m S) (hp : onPath x S) :
    rate m * S.card ≤ localAllowance := by
  induction m using Nat.strong_induction_on generalizing S with
  | h m ih =>
    have hh := (card_le_card (local_cover S m)).trans
      ((card_union_le _ _).trans (Nat.add_le_add_right (local_safe hc) _))
    have hu := (Nat.cast_le (α:=ℝ)).mpr hh
    rw [Nat.cast_add] at hu
    apply (mul_le_mul_of_nonneg_left hu (rate_pos m).le).trans
    have he : localAllowance = 4*(125*bridgePrice + 1000 + 36*16^5) := rfl
    linarith [bridge_cost m,rack_cost hc hp ih]

end Edge
end
end CollatzVisits.Critical

end IntervalCount

section TranslatedVisits

/- Pointwise entropy bounds in any translated interval, for either Collatz convention. -/

open Finset Real
open scoped Classical
namespace CollatzVisits.Critical
noncomputable section
namespace Edge

open CollatzConjecture

def intervalPrice := 2*localAllowance*R

def window (F : ℕ → ℕ) (x M N : ℕ) :=
  (Ico M (M+N)).filter (fun y ↦ ∃ t : ℕ, F^[t] x = y)

lemma intervalPrice_pos : 0 < intervalPrice := mul_pos
  (mul_pos (by norm_num) localAllowance_pos) R_pos

lemma linked_cost {x m : ℕ} {S : Finset ℕ} (hc : close m S)
    (hp : ∀ y ∈ S, linked x y) : rate m * S.card ≤ 2*localAllowance := by
  let G : ℕ → Prop := fun y ↦ ∃ t : ℕ, T^[t] x = y
  let U := S.filter G
  let V := (S.image (fun y ↦ y/3)).filter G
  have hu : close m U := fun _ hy _ hz ↦ hc _ (mem_filter.mp hy).1 _ (mem_filter.mp hz).1
  have hv : close m V := by
    intro y hy z hz
    obtain ⟨u,hu',rfl⟩ := mem_image.mp (mem_filter.mp hy).1
    obtain ⟨v,hv',rfl⟩ := mem_image.mp (mem_filter.mp hz).1
    have hh := hc _ hu' _ hv'
    have hn : 0 < (2:ℕ)^m := by positivity
    omega
  have hh : S ⊆ U ∪ V.image (fun z ↦ 3*z+1) := by
    intro y hy
    rcases hp y hy with h|⟨t,rfl⟩
    · exact mem_union_left _ (mem_filter.mpr ⟨hy,h⟩)
    apply mem_union_right
    exact mem_image.mpr ⟨_,mem_filter.mpr ⟨mem_image.mpr ⟨_,hy,by show (3*T^[t] x+1)/3=T^[t] x;omega⟩,
      ⟨t,rfl⟩⟩,rfl⟩
  have hs := (Nat.cast_le (α:=ℝ)).mpr ((card_le_card hh).trans
    ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _)))
  rw [Nat.cast_add] at hs
  apply (mul_le_mul_of_nonneg_left hs (rate_pos m).le).trans
  have h1 := local_net x m U hu (fun _ hy ↦ (mem_filter.mp hy).2)
  have h2 := local_net x m V hv (fun _ hy ↦ (mem_filter.mp hy).2)
  linarith

theorem local_dyadic {x m : ℕ} {S : Finset ℕ} (hc : close m S) (hp : ∀ y ∈ S, linked x y) :
    (S.card:ℝ) * ((m:ℝ)+8)^(3/2:ℝ) ≤ 2*localAllowance*R^m := by
  have hr := R_pos
  have hh := linked_cost hc hp
  rw [rate,weight,div_mul_eq_mul_div,div_le_iff₀ (by positivity)] at hh
  rw [mul_comm]
  exact hh

theorem translated_count {x N : ℕ} {S : Finset ℕ} (hN : 0 < N)
    (hc : ∀ y ∈ S, ∀ z ∈ S, y < z+N) (hp : ∀ y ∈ S, linked x y) :
    (S.card:ℝ) * (1+log (N:ℝ))^(3/2:ℝ) ≤ intervalPrice*(N:ℝ)^exponent := by
  have hr := R_pos
  have ha := localAllowance_pos
  have h1 : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hu : (N:ℝ) ≤ 2^(band N) := by exact_mod_cast (band_upper N).le
  have hv := log_le_log (by positivity) hu
  rw [log_pow] at hv
  have hw : 1+log (N:ℝ) ≤ band N+8 := by
    have h2 := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
    nlinarith [mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α:=ℝ) (band N))]
  have hlo : (2:ℝ)^(Nat.log 2 N) ≤ N := by exact_mod_cast Nat.pow_log_le_self 2 hN.ne'
  have hd : R^(Nat.log 2 N) ≤ (N:ℝ)^exponent := by
    rw [←entropy_power,←Real.rpow_mul_natCast (by norm_num),mul_comm,
      Real.rpow_natCast_mul (by norm_num)]
    exact Real.rpow_le_rpow (by positivity) hlo exponent_pos.le
  have ht : close (band N) S := by
    intro y hy z hz
    exact lt_of_lt_of_le (hc _ hy _ hz) (Nat.add_le_add_left (band_upper N).le _)
  apply (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
    (add_nonneg zero_le_one (log_nonneg h1)) hw (by norm_num : (0:ℝ)≤3/2)) (Nat.cast_nonneg _)).trans
  apply (local_dyadic ht hp).trans
  rw [band,pow_succ,intervalPrice]
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left hd
    (by positivity : 0 ≤ 2*localAllowance*R))

lemma window_near (F : ℕ → ℕ) (x M N : ℕ) :
    ∀ y ∈ window F x M N, ∀ z ∈ window F x M N, y < z+N := by
  intro y hy z hz
  have h1 := (mem_Ico.mp (mem_filter.mp hy).1).2
  have h2 := (mem_Ico.mp (mem_filter.mp hz).1).1
  omega

theorem shortcut_interval (x M : ℕ) {N : ℕ} (hN : 0 < N) :
    ((window T x M N).card:ℝ) ≤ intervalPrice*(N:ℝ)^exponent / (1+log (N:ℝ))^(3/2:ℝ) := by
  have hv := log_nonneg (show (1:ℝ) ≤ N by exact_mod_cast hN)
  rw [le_div_iff₀ (by positivity)]
  exact translated_count (x:=x) hN (window_near _ _ _ _) (fun _ hy ↦ Or.inl (mem_filter.mp hy).2)

theorem ordinary_interval (x M : ℕ) {N : ℕ} (hN : 0 < N) :
    ((window collatzStep x M N).card:ℝ) ≤ intervalPrice*(N:ℝ)^exponent / (1+log (N:ℝ))^(3/2:ℝ) := by
  have hv := log_nonneg (show (1:ℝ) ≤ N by exact_mod_cast hN)
  rw [le_div_iff₀ (by positivity)]
  exact translated_count (x:=x) hN (window_near _ _ _ _)
    (fun _ hy ↦ linked_ordinary (mem_filter.mp hy).2)

end Edge
end
end CollatzVisits.Critical

end TranslatedVisits
