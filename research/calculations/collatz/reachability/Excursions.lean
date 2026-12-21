import CrossingBound
import Approximants
import Sparse

/-! Source-side natural densities for upward excursions before the first descent. -/

section Source

/-
# Large gains counted by their starting values

Stop the 3/4-tilted parity mass at the first strict crossing of gain 2^h.
The overshoot factor is at most 3/2. A change from weights 3^q to 2^q
shows that the tilted mass of paths that have not crossed is exponentially
small in the horizon when that horizon is at least 18(h+1).
-/

open Finset
open scoped Classical
namespace CollatzVisits
noncomputable section

def exceeds (h t n : ℕ) : Prop := ∃ j ≤ t, 2^(h+j) < 3^(odds j n)

def sources (h t : ℕ) := (range (2^t)).filter (exceeds h t)

def mark (h t n : ℕ) : ℕ := if exceeds h t n then 1 else 0

def crossPrice (h t n : ℕ) : ℕ := if exceeds h t n then 3^(odds t n) else 0

def priceSum (h t : ℕ) := ∑ n ∈ range (2^t), crossPrice h t n

lemma exceeds_lift (h t n : ℕ) : exceeds h t (2^t+n) ↔ exceeds h t n := by
  have he (j : ℕ) (hj : j ≤ t) : odds j (2^t+n) = odds j n := by
    rw [← Nat.add_sub_of_le hj, pow_add]
    exact (lift_block _ _ _).1
  constructor
  · rintro ⟨j,hj,hv⟩
    exact ⟨j,hj,by rw [← he j hj];exact hv⟩
  rintro ⟨j,hj,hv⟩
  exact ⟨j,hj,by rw [he j hj];exact hv⟩

lemma exceeds_step (h t n : ℕ) : exceeds h (t+1) n ↔
    exceeds h t n ∨ 2^(h+(t+1)) < 3^(odds (t+1) n) := by
  constructor
  · rintro ⟨j,hj,hv⟩
    rcases eq_or_lt_of_le hj with rfl|hlt
    · exact Or.inr hv
    exact Or.inl ⟨j,Nat.le_of_lt_succ hlt,hv⟩
  rintro (⟨j,hj,hv⟩|hv)
  · exact ⟨j,by omega,hv⟩
  exact ⟨_,le_rfl,hv⟩

lemma source_step (h t n : ℕ) :
    4*crossPrice h t n + 2^(h+(t+1))*(mark h (t+1) n + mark h (t+1) (2^t+n)) ≤
      (crossPrice h (t+1) n + crossPrice h (t+1) (2^t+n)) + 4*2^(h+t)*mark h t n ∧
    2*(crossPrice h (t+1) n + crossPrice h (t+1) (2^t+n)) + 12*2^(h+t)*mark h t n ≤
      8*crossPrice h t n + 3*2^(h+(t+1))*(mark h (t+1) n + mark h (t+1) (2^t+n)) := by
  obtain ⟨he,hf⟩ := lift_block t 1 n
  simp only [mul_one] at he hf
  have hflip : Even (T^[t] (2^t+n)) ↔ ¬Even (T^[t] n) := by
    rw [hf, Nat.even_iff, Nat.even_iff]
    have hh : Odd (3^(odds t n)) := Odd.pow (by decide)
    rw [Nat.odd_iff] at hh
    omega
  have hh : ¬ exceeds h t n → 3^(odds t n) ≤ 2^(h+t) :=
    fun hp ↦ le_of_not_gt fun hu ↦ hp ⟨t,le_rfl,hu⟩
  simp only [crossPrice, mark,exceeds_step h t,exceeds_lift,odds_last,he,hflip,
    ← Nat.add_assoc h t 1,pow_succ 2]
  by_cases hm : exceeds h t n
  · by_cases hp : Even (T^[t] n) <;> simp [hm,hp,pow_succ] <;> omega
  specialize hh hm
  have he' : ¬2^(h+t)*2 < 3^(odds t n) := by omega
  by_cases hp : Even (T^[t] n) <;>
    simp only [hm,hp,not_true,not_false_eq_true,if_true,if_false,false_or,add_zero,
      pow_succ 3,he',mul_zero,zero_add] <;> split_ifs <;> omega

lemma mark_sum (h t : ℕ) : (∑ n ∈ range (2^t), mark h t n) = (sources h t).card := by
  simp [mark,sources]

theorem source_prices (h t : ℕ) :
    2^(h+t)*(sources h t).card ≤ priceSum h t ∧
    2*priceSum h t ≤ 3*2^(h+t)*(sources h t).card := by
  induction t with
  | zero =>
    have he (n : ℕ) : ¬ exceeds h 0 n := by
      rintro ⟨j,hj,hv⟩
      simp [Nat.eq_zero_of_le_zero hj] at hv
    simp [priceSum,crossPrice,sources,he]
  | succ t ih =>
    have hl := sum_le_sum (s:=range (2^t)) (fun n _ ↦ (source_step h t n).1)
    have hu := sum_le_sum (s:=range (2^t)) (fun n _ ↦ (source_step h t n).2)
    have hm : ∑ n ∈ range (2^t), (mark h (t+1) n + mark h (t+1) (2^t+n)) =
        (sources h (t+1)).card := by
      rw [← mark_sum,pow_succ 2,mul_two,sum_range_add,sum_add_distrib]
    have hp : ∑ n ∈ range (2^t), (crossPrice h (t+1) n + crossPrice h (t+1) (2^t+n)) =
        priceSum h (t+1) := by
      rw [priceSum,pow_succ 2,mul_two,sum_range_add,sum_add_distrib]
    rw [sum_add_distrib,←mul_sum,←mul_sum,hm,sum_add_distrib,hp,←mul_sum,mark_sum] at hl
    rw [sum_add_distrib,←mul_sum,←mul_sum,hp,mark_sum,sum_add_distrib,←mul_sum,←mul_sum,hm] at hu
    unfold priceSum at ih ⊢ hl hu
    constructor <;> linarith

theorem source_upper (h t : ℕ) : 2^h*(sources h t).card ≤ 2^t := by
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0<2^t)
  rw [← mul_assoc, mul_comm (2^t), ← pow_add,←mul_pow]
  apply (source_prices h t).1.trans
  have hu : ∑ n ∈ range (2^t), 3^(odds t n) = 4^t := by
    simpa [level] using multiplier_mass t 1 0 (by decide)
  change priceSum h t ≤ 4^t
  rw [← hu]
  apply sum_le_sum
  intro n _
  unfold crossPrice
  split
  · exact le_rfl
  exact Nat.zero_le _

lemma high_odds_gain {h r : ℕ} (hr : 6*(h+1) ≤ r) :
    2^(h+3*r) < 3^(2*r) := by
  let k := r-6*(h+1)
  have he : r = 6*(h+1)+k := by unfold k;omega
  calc
    _ ≤ 2^(19*(h+1)+3*k) := Nat.pow_le_pow_right (by decide) (by omega)
    _ < 3^(12*(h+1)+2*k) := by
      rw [pow_add,pow_add,pow_mul,pow_mul 3 12,pow_mul 2 3,pow_mul 3 2]
      apply Nat.mul_lt_mul_of_lt_of_le
      · exact Nat.pow_lt_pow_left (by decide) (by omega)
      · exact Nat.pow_le_pow_left (by decide) _
      · positivity
    _ = _ := by rw [show 12*(h+1)+2*k=2*r by omega]

lemma source_compare {h r : ℕ} (hr : 6*(h+1) ≤ r) (n : ℕ) :
    4^r * 3^(odds (3*r) n) ≤ 4^r*crossPrice h (3*r) n + 9^r * 2^(odds (3*r) n) := by
  unfold crossPrice
  split
  · omega
  next he =>
    have hh : odds (3*r) n ≤ 2*r := by
      by_contra! hv
      exact he ⟨3*r,le_rfl,(high_odds_gain hr).trans_le (Nat.pow_le_pow_right (by decide) hv.le)⟩
    rw [mul_zero,zero_add]
    generalize odds (3*r) n = q at *
    calc
      _ = 2^(2*r-q) * (2^q*3^q) := by
        rw [←mul_assoc,←pow_add,Nat.sub_add_cancel hh,pow_mul]
        rfl
      _ ≤ 3^(2*r-q) * (2^q*3^q) :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) _)
      _ = _ := by
        rw [mul_comm (2^q),←mul_assoc,←pow_add,Nat.sub_add_cancel hh,pow_mul]
        rfl

lemma source_cost {h r : ℕ} (hr : 6*(h+1) ≤ r) :
    256^r ≤ 4^r * priceSum h (3*r) + 243^r := by
  have hs := sum_le_sum (s:=range (2^(3*r))) (fun n _ ↦ source_compare hr n)
  rw [sum_add_distrib,←mul_sum,←mul_sum,←mul_sum] at hs
  have hm : ∑ n ∈ range (2^(3*r)), 3^(odds (3*r) n) = 4^(3*r) := by
    simpa [level] using multiplier_mass (3*r) 1 0 (by decide)
  have ht : ∑ n ∈ range (2^(3*r)), 2^(odds (3*r) n) = 3^(3*r) := by
    simpa [level] using double_mass (3*r) 1 0 (by decide)
  rw [hm,ht,pow_mul 4 3,pow_mul 3 3,←mul_pow,←mul_pow] at hs
  exact hs

/-- For horizon 3r the fraction of source words is at least
(2/3)·(1−(243/256)^r)·2^(−h). -/
theorem source_fine {h r : ℕ} (hr : 6*(h+1) ≤ r) :
    2*256^r ≤ 3*2^(h+5*r)*(sources h (3*r)).card + 2*243^r := by
  apply (Nat.mul_le_mul_left 2 (source_cost hr)).trans
  rw [mul_add]
  apply Nat.add_le_add_right
  rw [mul_left_comm 2]
  apply (Nat.mul_le_mul_left _ (source_prices h (3*r)).2).trans
  rw [show h+5*r = 2*r+(h+3*r) by omega,pow_add 2 (2*r),pow_mul 2 2]
  exact le_of_eq (by norm_num;ring)

lemma tilt_cost {r : ℕ} (hr : 6≤r) : 4*243^r ≤ 3*256^r := by
  induction r,hr using Nat.le_induction with
  | base => decide
  | succ r hr ih =>
    rw [pow_succ,pow_succ]
    omega

theorem source_lower (h : ℕ) : 2^(depth h) ≤ 6*2^h*(sources h (depth h)).card := by
  let r := 6*(h+1)
  have hr : 6 ≤ r := by unfold r;omega
  have hf := source_fine (h:=h) (r:=r) le_rfl
  rw [show depth h = 3*r by unfold depth r;omega]
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 2^(5*r))
  rw [←pow_add,show 5*r+3*r=8*r by omega,pow_mul 2 8]
  rw [pow_add] at hf
  norm_num
  linarith [tilt_cost hr]

end
end CollatzVisits

end Source

section RealizeSource

/-
# The exact source test for the finite-horizon gain event

Affine corrections are bounded by 3^t−2^t over t steps. Thus beyond
3^t, the multiplicative threshold and the actual threshold agree.
-/

open Finset
open scoped Classical
namespace CollatzVisits
noncomputable section

lemma correction_cap (t n : ℕ) : liftError t n + 2^t ≤ 3^t := by
  induction t with
  | zero => simp [liftError]
  | succ t ih =>
    rw [pow_succ 2,pow_succ 3]
    by_cases he : Even (T^[t] n)
    · rw [extend_even_error he];omega
    rw [extend_odd_error he]
    omega

lemma gain_from_exceeds {h t n : ℕ} (hn : 0<n) (he : exceeds h t n) :
    ∃ j ≤ t, 2^h*n < T^[j] n := by
  obtain ⟨j,hj,hv⟩ := he
  refine ⟨j,hj,?_⟩
  apply Nat.lt_of_mul_lt_mul_left (a:=2^j)
  rw [← mul_assoc,mul_comm (2^j),←pow_add]
  exact (Nat.mul_lt_mul_of_pos_right hv hn).trans_le (lower j n)

lemma gain_factor {h t n j : ℕ} (hn : 3^t ≤ n) (hj : j ≤ t)
    (hv : 2^h*n < T^[j] n) : 2^(h+j) < 3^(odds j n) := by
  have hh := Nat.mul_lt_mul_of_pos_left hv (by positivity : 0<2^j)
  rw [← mul_assoc,mul_comm (2^j),←pow_add,←lift_error_id] at hh
  by_contra! hb
  rcases eq_or_lt_of_le hb with he|hl
  · have h0 : h+j=0 := by
      have ho : Odd (3^(odds j n)) := Odd.pow (by decide)
      rw [he] at ho
      by_contra! hne
      exact Nat.not_even_iff_odd.mpr ho (even_two.pow_of_ne_zero hne)
    have : j = 0 := by omega
    have : h = 0 := by omega
    subst j h
    simp at hv
  have hc := correction_cap j n
  have hd := (Nat.pow_le_pow_right (by decide : 0<3) hj).trans hn
  have hu := Nat.mul_le_mul_right n (show 3^(odds j n)+1 ≤ 2^(h+j) from hl)
  rw [Nat.succ_mul] at hu
  have : 0 < 2^j := by positivity
  omega

theorem exceeds_iff_gain {h t n : ℕ} (hn : 3^t ≤ n) :
    exceeds h t n ↔ ∃ j ≤ t, 2^h*n < T^[j] n := by
  refine ⟨gain_from_exceeds (lt_of_lt_of_le (by positivity) hn),?_⟩
  rintro ⟨j,hj,hv⟩
  exact ⟨j,hj,gain_factor hn hj hv⟩


lemma no_drop_factor {t n j : ℕ} (hn : 3^t ≤ n) (hj : j ≤ t) :
    n ≤ T^[j] n ↔ 2^j ≤ 3^(odds j n) := by
  constructor
  · intro hv
    have hh := Nat.mul_le_mul_left (2^j) hv
    rw [←lift_error_id] at hh
    by_contra! hl
    have hc := correction_cap j n
    have hd := (Nat.pow_le_pow_right (by decide : 0<3) hj).trans hn
    have hu := Nat.mul_le_mul_right n (show 3^(odds j n)+1 ≤ 2^j from hl)
    rw [Nat.succ_mul] at hu
    have : 0 < 2^j := by positivity
    omega
  intro h
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0<2^j)
  exact (Nat.mul_le_mul_right n h).trans (lower j n)

lemma odds_mod {t j : ℕ} (hj : j ≤ t) (n : ℕ) : odds j n = odds j (n % 2^t) := by
  have hh : 2^t*(n/2^t)+(n%2^t)=n := by rw [add_comm,Nat.mod_add_div]
  conv_lhs => rhs; rw [←hh]
  rw [show 2^t*(n/2^t)=2^j*(2^(t-j)*(n/2^t)) by
    rw [←mul_assoc,←pow_add,Nat.add_sub_of_le hj]]
  exact (lift_block _ _ _).1

lemma exceeds_mod (h t n : ℕ) : exceeds h t (n % 2^t) ↔ exceeds h t n := by
  have he (j : ℕ) (hj : j ≤ t) : odds j n = odds j (n % 2^t) := odds_mod hj n
  constructor
  · rintro ⟨j,hj,hv⟩
    exact ⟨j,hj,by rw [he j hj];exact hv⟩
  rintro ⟨j,hj,hv⟩
  exact ⟨j,hj,by rw [←he j hj];exact hv⟩

theorem source_test {h t n : ℕ} (hn : 3^t ≤ n) :
    n % 2^t ∈ sources h t ↔ ∃ j ≤ t, 2^h*n < T^[j] n := by
  rw [sources,mem_filter,mem_range,exceeds_mod,exceeds_iff_gain hn]
  exact and_iff_right (Nat.mod_lt _ (by positivity))

end
end CollatzVisits

end RealizeSource

section SafeSource

/-
# Source gains on the initial excursion

The input count remains of order 2^(−h) even when the orbit must avoid
falling below its starting value before reaching the gain. The proof
compares its tilted mass with the total mass of ballot words.
-/

open Finset
open scoped Classical
namespace CollatzVisits
noncomputable section

def stable (t n : ℕ) : Prop := ∀ i ≤ t, 2^i ≤ 3^(odds i n)

def succeeds (h t n : ℕ) : Prop := ∃ j ≤ t, stable j n ∧ 2^(h+j) < 3^(odds j n)

def safeSources (h t : ℕ) := (range (2^t)).filter (succeeds h t)

def safeMark (h t n : ℕ) : ℕ := if succeeds h t n then 1 else 0

def safePrice (h t n : ℕ) : ℕ := if succeeds h t n then 3^(odds t n) else 0

def safeSum (h t : ℕ) := ∑ n ∈ range (2^t), safePrice h t n

lemma succeeds_congr {h t n m : ℕ} (he : ∀ i ≤ t, odds i n = odds i m) :
    succeeds h t n ↔ succeeds h t m := by
  constructor
  · rintro ⟨j,hj,hs,hv⟩
    refine ⟨j,hj,?_,by rw [←he j hj];exact hv⟩
    intro i hi
    rw [←he i (hi.trans hj)]
    exact hs i hi
  rintro ⟨j,hj,hs,hv⟩
  refine ⟨j,hj,?_,by rw [he j hj];exact hv⟩
  intro i hi
  rw [he i (hi.trans hj)]
  exact hs i hi

lemma succeeds_lift (h t n : ℕ) : succeeds h t (2^t+n) ↔ succeeds h t n := by
  apply succeeds_congr
  intro j hj
  rw [← Nat.add_sub_of_le hj, pow_add]
  exact (lift_block _ _ _).1

lemma succeeds_mono {h t u n : ℕ} (hs : succeeds h t n) (ht : t ≤ u) : succeeds h u n := by
  obtain ⟨j,hj,hs,hv⟩ := hs
  exact ⟨j,hj.trans ht,hs,hv⟩

lemma safe_fresh {h t n : ℕ} (hn : ¬ succeeds h t n) :
    2*safePrice h (t+1) n ≤ 3*2^(h+(t+1))*safeMark h (t+1) n := by
  unfold safePrice safeMark
  split
  · rename_i hs
    obtain ⟨j,hj,hj',hv⟩ := hs
    have he : j=t+1 := by
      by_contra! hne
      exact hn ⟨j,by omega,hj',hv⟩
    have hu : 3^(odds t n) ≤ 2^(h+t) := by
      by_contra! hgt
      exact hn ⟨t,le_rfl,fun i hi ↦ hj' i (by omega),hgt⟩
    rw [mul_one,odds_last,←Nat.add_assoc,pow_succ 2]
    split
    · rw [add_zero];omega
    rw [pow_succ 3];omega
  simp

lemma safe_step (h t n : ℕ) :
    2*(safePrice h (t+1) n + safePrice h (t+1) (2^t+n)) + 12*2^(h+t)*safeMark h t n ≤
      8*safePrice h t n + 3*2^(h+(t+1))*(safeMark h (t+1) n + safeMark h (t+1) (2^t+n)) := by
  by_cases hs : succeeds h t n
  · obtain ⟨he,hf⟩ := lift_block t 1 n
    simp only [mul_one] at he hf
    have hflip : Even (T^[t] (2^t+n)) ↔ ¬Even (T^[t] n) := by
      rw [hf, Nat.even_iff, Nat.even_iff]
      have hh : Odd (3^(odds t n)) := Odd.pow (by decide)
      rw [Nat.odd_iff] at hh
      omega
    have h₁ := succeeds_mono hs (Nat.le_succ t)
    have h₂ := succeeds_mono ((succeeds_lift h t n).mpr hs) (Nat.le_succ t)
    simp only [safePrice,safeMark,if_pos hs,if_pos h₁,if_pos h₂,odds_last,he,hflip,
      ←Nat.add_assoc h t 1,pow_succ 2]
    by_cases hp : Even (T^[t] n) <;> simp [hp,pow_succ] <;> omega
  rw [show safePrice h t n = 0 by simp [safePrice,hs],show safeMark h t n = 0 by simp [safeMark,hs],
    mul_zero,mul_zero,zero_add,add_zero,mul_add,mul_add]
  exact Nat.add_le_add (safe_fresh hs) (safe_fresh (by rwa [succeeds_lift]))

lemma safe_prices (h t : ℕ) :
    2*safeSum h t ≤ 3*2^(h+t)*(safeSources h t).card := by
  have hc (t : ℕ) : (∑ n ∈ range (2^t), safeMark h t n) = (safeSources h t).card := by
    simp [safeMark,safeSources]
  induction t with
  | zero =>
    have he (n : ℕ) : ¬ succeeds h 0 n := by
      rintro ⟨j,hj,_,hv⟩
      simp [Nat.eq_zero_of_le_zero hj] at hv
    simp [safeSum,safePrice,safeSources,he]
  | succ t ih =>
    have hu := sum_le_sum (s:=range (2^t)) (fun n _ ↦ safe_step h t n)
    have hm : ∑ n ∈ range (2^t), (safeMark h (t+1) n + safeMark h (t+1) (2^t+n)) =
        (safeSources h (t+1)).card := by
      rw [← hc,pow_succ 2,mul_two,sum_range_add,sum_add_distrib]
    have hp : ∑ n ∈ range (2^t), (safePrice h (t+1) n + safePrice h (t+1) (2^t+n)) =
        safeSum h (t+1) := by
      rw [safeSum,pow_succ 2,mul_two,sum_range_add,sum_add_distrib]
    rw [sum_add_distrib,←mul_sum,←mul_sum,hp,hc,sum_add_distrib,←mul_sum,←mul_sum,hm] at hu
    unfold safeSum at ih ⊢ hu
    linarith

lemma stable_of_leads {t n : ℕ} (hl : leads t n) : stable t n := by
  intro i hi
  by_cases hz : i=0
  · simp [hz]
  have he := hl i (by omega) hi
  apply le_of_pow_le_pow_left₀ (n:=2) (by decide) (by simp)
  rw [←pow_mul,mul_comm i,←pow_mul,mul_comm (odds i n) 2]
  apply (Nat.pow_le_pow_right (by decide : 0<2) he.le).trans
  rw [pow_mul,pow_mul]
  exact Nat.pow_le_pow_left (by decide) _

lemma safe_term (h q : ℕ) :
    (leadCount (depth h) q).card * 3^q ≤ ∑ n ∈ range (2^depth h),
      if odds (depth h) n = q then safePrice h (depth h) n else 0 := by
  apply le_trans _ (sum_le_sum_of_subset (show leadCount (depth h) q ⊆ range (2^depth h)
    from filter_subset _ _))
  rw [←smul_eq_mul,←sum_const]
  apply sum_le_sum
  intro n hn
  obtain ⟨hl,ho⟩ := (mem_filter.mp hn).2
  have hs : succeeds h (depth h) n :=
    ⟨_,le_rfl,stable_of_leads hl,by rw [ho];exact crossed hn⟩
  rw [if_pos ho,safePrice,if_pos hs,ho]

lemma safe_sum_lower (h : ℕ) : 4^(depth h) ≤ 4*safeSum h (depth h) := by
  apply (ballot_mass (show 0<depth h by unfold depth;omega)).trans
  apply Nat.mul_le_mul_left
  apply (sum_le_sum fun q _ ↦ safe_term h q).trans
  rw [sum_comm]
  apply sum_le_sum
  intro n _
  rw [sum_ite_eq]
  rw [if_pos (mem_range.mpr (Nat.lt_succ_of_le (odds_le _ _)))]

theorem safe_lower (h : ℕ) : 2^(depth h) ≤ 6*2^h*(safeSources h (depth h)).card := by
  have hl := safe_sum_lower h
  have hu := safe_prices h (depth h)
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 2^(depth h))
  rw [pow_add] at hu
  rw [←mul_pow]
  change 4^depth h ≤ _
  linarith

theorem safe_upper (h t : ℕ) : 2^h*(safeSources h t).card ≤ 2^t := by
  apply le_trans _ (source_upper h t)
  apply Nat.mul_le_mul_left
  apply card_le_card
  intro n hn
  obtain ⟨hn,j,hj,_,hv⟩ := mem_filter.mp hn
  exact mem_filter.mpr ⟨hn,j,hj,hv⟩

end
end CollatzVisits

end SafeSource

section PeriodCount

/- A finite union of residue classes has its expected natural density even
if a finite initial interval is omitted or modified. -/

open Finset Filter
open scoped Classical Topology
namespace CollatzVisits
noncomputable section

lemma period_step {P : ℕ → Prop} {B p : ℕ} {R : Finset ℕ}
    (hr : R ⊆ range p) (he : ∀ n ≥ B, P n ↔ n % p ∈ R)
    {k : ℕ} (hk : B ≤ p*k) :
    hits P (p*(k+1)) = hits P (p*k) + R.card := by
  have hh (m : ℕ) : hits P (p*k+m) = hits P (p*k) +
      ∑ i ∈ range m, if P (p*k+i) then 1 else 0 := by
    induction m with
    | zero => simp
    | succ m ih => rw [←add_assoc,hits_step,ih,sum_range_succ,add_assoc]
  rw [Nat.mul_succ,hh]
  congr 1
  calc
    _ = ∑ i ∈ range p, if i ∈ R then 1 else 0 := by
      apply sum_congr rfl
      intro i hi
      have hmod : (p*k+i)%p=i := by simp [Nat.add_mod, Nat.mod_eq_of_lt (mem_range.mp hi)]
      simp only [he _ (by omega : B ≤ p*k+i),hmod]
    _ = R.card := by
      rw [←sum_filter,show (range p).filter (fun i ↦ i ∈ R) = R from by
        ext i; simp only [mem_filter];exact and_iff_right_of_imp fun h ↦ hr h]
      simp

lemma residue_frequency {P : ℕ → Prop} {B p : ℕ} {R : Finset ℕ}
    (hp : 0<p) (hr : R ⊆ range p) (he : ∀ n ≥ B, P n ↔ n % p ∈ R) :
    Tendsto (frequency P) atTop (𝓝 ((R.card:ℝ)/p)) := by
  obtain ⟨μ,hμ⟩ := translated_density (P:=P) (B:=B) hp (by
    intro n hn
    rw [he n hn,he (n+p) (by omega)]
    simp)
  have hk : Tendsto (fun k ↦ p*k) atTop atTop :=
    tendsto_atTop_mono (fun k ↦ Nat.le_mul_of_pos_left k hp) (tendsto_id (α:=ℕ))
  have h₂ : Tendsto (fun k ↦ 2*(p*k)) atTop atTop :=
    tendsto_atTop_mono (fun k ↦ Nat.le_mul_of_pos_left _ (by decide)) hk
  have hlim := ((hμ.comp h₂).const_mul 2).sub (hμ.comp hk)
  rw [show (2:ℝ)*μ-μ=μ by ring] at hlim
  have hid : (fun k : ℕ ↦ (2:ℝ)*frequency P (2*(p*k)) - frequency P (p*k))
      =ᶠ[atTop] fun _ ↦ ((R.card:ℝ)/p) := by
    filter_upwards [eventually_ge_atTop (B+1)] with k hk
    have hpk := Nat.le_mul_of_pos_left k hp
    have hs (j : ℕ) : hits P (p*(k+j)) = hits P (p*k) + R.card*j := by
      induction j with
      | zero => simp
      | succ j ih =>
        rw [←add_assoc,period_step hr he (show B≤p*(k+j) by
          exact (show B ≤ p*k by omega).trans (Nat.mul_le_mul_left _ (Nat.le_add_right _ _))),
          ih,Nat.mul_succ,add_assoc]
    have hk0 : 0 < k := by omega
    have hd : hits P (2*(p*k)) = hits P (p*k) + R.card*k := by
      rw [show 2*(p*k)=p*(k+k) by ring,hs]
    rw [frequency,frequency,hd]
    push_cast
    field_simp
    ring
  have hμ' := hlim.congr' hid
  have hu : μ=(R.card:ℝ)/p := tendsto_nhds_unique hμ' tendsto_const_nhds
  rwa [←hu]

end
end CollatzVisits

end PeriodCount

section Excursion

/-
# Finite-time descriptions of excursions

An initial excursion ends as soon as the shortcut map descends strictly
below its starting value. At any fixed horizon the gain event and the
test for still being at least as high as the start are eventually periodic.
-/

open Finset Filter
open scoped Classical Topology
namespace CollatzVisits
noncomputable section

def excBy (h t n : ℕ) : Prop :=
  ∃ j ≤ t, (∀ i ≤ j, n ≤ T^[i] n) ∧ 2^h*n < T^[j] n

def excursion (h n : ℕ) : Prop :=
  ∃ j : ℕ, (∀ i ≤ j, n ≤ T^[i] n) ∧ 2^h*n < T^[j] n

def elevated (t n : ℕ) := n ≤ T^[t] n

def highSet (t : ℕ) := (range (2^t)).filter fun n ↦ 2^t ≤ 3^(odds t n)

def excRatio (h t : ℕ) : ℝ := (safeSources h t).card / (2:ℝ)^t

def highRatio (t : ℕ) : ℝ := (highSet t).card / (2:ℝ)^t

lemma exc_test {h t n : ℕ} (hn : 3^t ≤ n) :
    excBy h t n ↔ n%2^t ∈ safeSources h t := by
  rw [safeSources,mem_filter,mem_range,and_iff_right (Nat.mod_lt _ (by positivity)),
    ←succeeds_congr (h:=h) (n:=n) (m:=n%2^t) (t:=t) (fun i hi ↦ odds_mod hi n)]
  constructor
  · rintro ⟨j,hj,hf,hv⟩
    exact ⟨j,hj,fun i hi ↦ (no_drop_factor hn (hi.trans hj)).mp (hf i hi),gain_factor hn hj hv⟩
  rintro ⟨j,hj,hf,hv⟩
  refine ⟨j,hj,fun i hi ↦ (no_drop_factor hn (hi.trans hj)).mpr (hf i hi),?_⟩
  apply Nat.lt_of_mul_lt_mul_left (a:=2^j)
  rw [← mul_assoc,mul_comm (2^j),←pow_add]
  exact (Nat.mul_lt_mul_of_pos_right hv (lt_of_lt_of_le (by positivity) hn)).trans_le (lower j n)

lemma high_test {t n : ℕ} (hn : 3^t ≤ n) : elevated t n ↔ n%2^t ∈ highSet t := by
  rw [elevated,no_drop_factor hn le_rfl,highSet,mem_filter,mem_range,
    and_iff_right (Nat.mod_lt _ (by positivity)),← odds_mod le_rfl]

theorem finite_gain_density (h t : ℕ) :
    Tendsto (frequency (fun n ↦ ∃ j ≤ t, 2^h*n < T^[j] n)) atTop
      (𝓝 ((sources h t).card / (2:ℝ)^t)) := by
  simpa only [Nat.cast_pow,Nat.cast_ofNat] using
    residue_frequency (P:=fun n ↦ ∃ j ≤ t, 2^h*n < T^[j] n)
      (R:=sources h t) (B:=3^t) (p:=2^t) (by positivity) (filter_subset _ _)
      (fun _ hn ↦ (source_test hn).symm)

lemma excBy_density (h t : ℕ) : Tendsto (frequency (excBy h t)) atTop (𝓝 (excRatio h t)) := by
  simpa only [excRatio,Nat.cast_pow,Nat.cast_ofNat] using
    residue_frequency (P:=excBy h t) (R:=safeSources h t) (B:=3^t) (p:=2^t)
      (by positivity) (filter_subset _ _) (fun _ hn ↦ exc_test hn)

lemma elevated_density (t : ℕ) : Tendsto (frequency (elevated t)) atTop (𝓝 (highRatio t)) := by
  simpa only [highRatio,Nat.cast_pow,Nat.cast_ofNat] using
    residue_frequency (P:=elevated t) (R:=highSet t) (B:=3^t) (p:=2^t)
      (by positivity) (filter_subset _ _) (fun _ hn ↦ high_test hn)

lemma high_count (a : ℕ) : (highSet (27*a)).card * 2^(17*a) ≤ 3^(27*a) := by
  calc
    _ = ∑ _n ∈ highSet (27*a), 2^(17*a) := by rw [sum_const,smul_eq_mul]
    _ ≤ ∑ n ∈ highSet (27*a), 2^(odds (27*a) n) := by
      apply sum_le_sum
      intro n hn
      apply Nat.pow_le_pow_right (by decide)
      by_contra! hlt
      have hl := (mem_filter.mp hn).2
      have hu : 3^(17*a) ≤ 2^(27*a) := by
        rw [pow_mul,pow_mul]
        exact Nat.pow_le_pow_left (by decide) _
      exact (Nat.pow_lt_pow_right (by decide : 1<3) hlt).not_ge (hu.trans hl)
    _ ≤ ∑ n ∈ range (2^(27*a)), 2^(odds (27*a) n) := sum_le_sum_of_subset (filter_subset _ _)
    _ = _ := by simpa [level] using double_mass (27*a) 1 0 (by decide)

lemma high_ratio_bound (a : ℕ) : highRatio (27*a) ≤ (1/2:ℝ)^a := by
  rw [highRatio,div_pow,div_le_div_iff₀ (by positivity) (by positivity),one_pow,one_mul]
  have hh : (highSet (27*a)).card * 2^a ≤ 2^(27*a) := by
    apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < 2^(17*a))
    rw [mul_right_comm]
    apply (Nat.mul_le_mul_right (2^a) (high_count a)).trans
    rw [←pow_add,show 27*a+17*a=44*a by omega,pow_mul 2 44,pow_mul 3 27,←mul_pow]
    exact Nat.pow_le_pow_left (by decide) _
  exact_mod_cast hh

lemma excBy_sub (h t N : ℕ) :
    (range N).filter (excBy h t) ⊆ (range N).filter (excursion h) := by
  intro n hn
  obtain ⟨hn,j,_,hf,hv⟩ := mem_filter.mp hn
  exact mem_filter.mpr ⟨hn,j,hf,hv⟩

lemma excBy_close (h t N : ℕ) :
    dist (frequency (excursion h) N) (frequency (excBy h t) N) ≤ frequency (elevated t) N := by
  have hs : (range N).filter (excursion h) ⊆
      (range N).filter (excBy h t) ∪ (range N).filter (elevated t) := by
    intro n hn
    obtain ⟨hn,j,hf,hv⟩ := mem_filter.mp hn
    rcases le_total j t with hj|hj
    · exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨hn,j,hj,hf,hv⟩))
    exact mem_union.mpr (Or.inr (mem_filter.mpr ⟨hn,hf t hj⟩))
  have hl : hits (excBy h t) N ≤ hits (excursion h) N := card_le_card (excBy_sub h t N)
  have hu : hits (excursion h) N ≤ hits (excBy h t) N + hits (elevated t) N :=
    (card_le_card hs).trans (card_union_le _ _)
  rw [Real.dist_eq,frequency,frequency,frequency,←sub_div,
    abs_of_nonneg (div_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hl)) (by positivity))]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [sub_le_iff_le_add']
  exact_mod_cast hu

end
end CollatzVisits

end Excursion

section ExcursionLaw

/-
# Natural density of large gains before first descent

For a fixed threshold 2^h, count inputs that reach a value strictly
greater than 2^h times the start, before falling strictly below the start.
The natural density exists, lies between 1/(6·2^h) and 1/2^h, and is
approximated to absolute error 2^(−a) by the first 27a steps.
-/

open Finset Filter
open scoped Classical Topology
namespace CollatzVisits
noncomputable section

lemma half_limit : Tendsto (fun a : ℕ ↦ (1/2:ℝ)^a) atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

lemma excursion_density (h : ℕ) :
    ∃ μ : ℝ, Tendsto (frequency (excursion h)) atTop (𝓝 μ) := by
  apply cauchySeq_tendsto_of_complete
  apply Metric.cauchySeq_iff'.mpr
  intro ε he
  obtain ⟨a,ha⟩ := ((tendsto_order.1 half_limit).2 (ε/4) (by positivity)).exists
  have hg := (high_ratio_bound a).trans_lt ha
  obtain ⟨M,hM⟩ := eventually_atTop.1 ((tendsto_order.1 (elevated_density (27*a))).2 (ε/4) hg)
  obtain ⟨L,hL⟩ := eventually_atTop.1
    (Metric.tendsto_nhds.mp (excBy_density h (27*a)) (ε/4) (by positivity))
  let N := max M L
  have ht (n : ℕ) (hn : N ≤ n) :
      dist (frequency (excursion h) n) (excRatio h (27*a)) < ε/2 := by
    obtain ⟨h₁,h₂⟩ := max_le_iff.mp hn
    apply lt_of_le_of_lt (dist_triangle _ (frequency (excBy h (27*a)) n) _)
    linarith [excBy_close h (27*a) n,hM n h₁,hL n h₂]
  refine ⟨N,fun n hn ↦ ?_⟩
  exact lt_of_le_of_lt (dist_triangle_right _ _ (excRatio h (27*a)))
    (by linarith [ht n hn,ht N le_rfl])

lemma excursion_approx {h : ℕ} {μ : ℝ}
    (hd : Tendsto (frequency (excursion h)) atTop (𝓝 μ)) (a : ℕ) :
    dist μ (excRatio h (27*a)) ≤ (1/2:ℝ)^a :=
  (le_of_tendsto_of_tendsto' (hd.dist (excBy_density h (27*a))) (elevated_density (27*a))
    (excBy_close h (27*a))).trans (high_ratio_bound a)

lemma excursion_ratio_lower {h : ℕ} {μ : ℝ}
    (hd : Tendsto (frequency (excursion h)) atTop (𝓝 μ)) (t : ℕ) :
    excRatio h t ≤ μ := by
  apply le_of_tendsto_of_tendsto' (excBy_density h t) hd
  intro n
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact Nat.cast_le.mpr (card_le_card (excBy_sub h t n))

lemma excursion_lower {h : ℕ} {μ : ℝ}
    (hd : Tendsto (frequency (excursion h)) atTop (𝓝 μ)) :
    1 ≤ 6*2^h*μ := by
  apply le_trans _ (mul_le_mul_of_nonneg_left (excursion_ratio_lower hd (depth h)) (by positivity))
  rw [excRatio,←mul_div_assoc,le_div_iff₀ (by positivity),one_mul]
  exact_mod_cast safe_lower h

lemma excRatio_upper (h t : ℕ) : (2:ℝ)^h*excRatio h t ≤ 1 := by
  rw [excRatio,←mul_div_assoc,div_le_iff₀ (by positivity),one_mul]
  exact_mod_cast safe_upper h t

lemma excursion_upper {h : ℕ} {μ : ℝ}
    (hd : Tendsto (frequency (excursion h)) atTop (𝓝 μ)) :
    2^h*μ ≤ 1 := by
  have ht : Tendsto (fun a : ℕ ↦ excRatio h (27*a)) atTop (𝓝 μ) := by
    apply Metric.tendsto_nhds.mpr
    intro ε he
    filter_upwards [(tendsto_order.1 half_limit).2 ε he] with a ha
    rw [dist_comm]
    exact (excursion_approx hd a).trans_lt ha
  exact le_of_tendsto (ht.const_mul ((2:ℝ)^h)) (Eventually.of_forall fun a ↦ excRatio_upper h _)

/-- Here the quantifier over times is unrestricted, but every earlier
iterate must be at least as large as the start. -/
theorem excursion_law (h : ℕ) :
    ∃ μ : ℝ, Tendsto (frequency (excursion h)) atTop (𝓝 μ) ∧
      1 ≤ 6*2^h*μ ∧ 2^h*μ ≤ 1 ∧
      ∀ a : ℕ, dist μ (excRatio h (27*a)) ≤ (1/2:ℝ)^a := by
  obtain ⟨μ,hd⟩ := excursion_density h
  exact ⟨μ,hd,excursion_lower hd,excursion_upper hd,excursion_approx hd⟩

end
end CollatzVisits

end ExcursionLaw

section OrdinaryBridge

/-
# Exact transfer of a threshold before descent

A new shortcut record can only be reached by an odd step. The skipped
ordinary iterate is twice the new record. The reverse direction uses
the same identity, allowing for an ordinary orbit stopped mid-step.
-/

open CollatzConjecture
namespace CollatzVisits

def clears (f : ℕ → ℕ) (n M x : ℕ) : Prop :=
  ∃ j : ℕ, (∀ i ≤ j, n ≤ f^[i] x) ∧ M < f^[j] x

lemma clears_prepend {f : ℕ → ℕ} {n M x : ℕ} (hx : n ≤ x) (h : clears f n M (f x)) :
    clears f n M x := by
  obtain ⟨j,hf,hv⟩ := h
  refine ⟨j+1,?_,by rw [Function.iterate_succ_apply];exact hv⟩
  intro i hi
  cases i with
  | zero => exact hx
  | succ i =>
    rw [Function.iterate_succ_apply]
    exact hf i (Nat.le_of_succ_le_succ hi)

lemma after_one {f : ℕ → ℕ} {n x j : ℕ} (hf : ∀ i ≤ j+1, n ≤ f^[i] x) :
    ∀ i ≤ j, n ≤ f^[i] (f x) := by
  intro i hi
  rw [← Function.iterate_succ_apply]
  exact hf _ (Nat.succ_le_succ hi)

lemma even_ordinary {x : ℕ} (he : Even x) : collatzStep x = T x := by
  simp [collatzStep,T,he]

lemma odd_double {x : ℕ} (he : ¬Even x) : collatzStep x = 2*T x := by
  rw [collatzStep,if_neg he,peel_odd he]

lemma odd_follow {x : ℕ} (he : ¬Even x) : collatzStep (collatzStep x) = T x := by
  rw [odd_double he,collatzStep,if_pos (even_two_mul _)]
  omega

lemma ordinary_from_short {n M j x : ℕ} (hx : x ≤ M) (hf : ∀ i ≤ j, n ≤ T^[i] x)
    (hv : M < T^[j] x) : clears collatzStep n (2*M) x := by
  induction j generalizing x with
  | zero => exact False.elim (hx.not_gt hv)
  | succ j ih =>
    have hn : n ≤ x := hf 0 (by omega)
    rw [Function.iterate_succ_apply] at hv
    apply clears_prepend hn
    by_cases he : Even x
    · rw [even_ordinary he]
      exact ih (by have := peel_even he;omega) (after_one hf) hv
    by_cases hs : M < T x
    · have hg : 2*M < collatzStep x := by rw [odd_double he];omega
      exact ⟨0,fun i hi ↦ by rw [Nat.eq_zero_of_le_zero hi,Function.iterate_zero_apply];omega,hg⟩
    have hd : n ≤ collatzStep x := by rw [collatzStep,if_neg he];omega
    apply clears_prepend hd
    rw [odd_follow he]
    exact ih (le_of_not_gt hs) (after_one hf) hv

lemma short_from_ordinary {n M j x : ℕ} (hM : n ≤ M)
    (hf : ∀ i ≤ j, n ≤ collatzStep^[i] x) (hv : 2*M < collatzStep^[j] x) :
    clears T n M x := by
  induction j using Nat.strong_induction_on generalizing x with
  | h j ih =>
    have hn : n ≤ x := hf 0 (Nat.zero_le _)
    cases j with
    | zero =>
      change 2*M < x at hv
      exact ⟨0,fun i hi ↦ by rw [Nat.eq_zero_of_le_zero hi];exact hn,by
        rw [Function.iterate_zero_apply];omega⟩
    | succ j =>
      rw [Function.iterate_succ_apply] at hv
      apply clears_prepend hn
      have hs := after_one hf
      by_cases he : Even x
      · rw [← even_ordinary he]
        exact ih j (Nat.lt_succ_self _) hs hv
      cases j with
      | zero =>
        change 2*M < collatzStep x at hv
        rw [odd_double he] at hv
        exact ⟨0,fun i hi ↦ by rw [Nat.eq_zero_of_le_zero hi,Function.iterate_zero_apply];omega,by
          rw [Function.iterate_zero_apply];omega⟩
      | succ j =>
        rw [Function.iterate_succ_apply] at hv
        rw [← odd_follow he]
        exact ih j (by omega) (after_one hs) hv

theorem clears_equiv {n M : ℕ} (hM : n ≤ M) :
    clears collatzStep n (2*M) n ↔ clears T n M n := by
  constructor
  · rintro ⟨j,hf,hv⟩
    exact short_from_ordinary hM hf hv
  rintro ⟨j,hf,hv⟩
  exact ordinary_from_short hM hf hv

lemma clears_odd (n : ℕ) : clears collatzStep n n n ↔ Odd n := by
  constructor
  · rintro ⟨j,hf,hv⟩
    apply Nat.not_even_iff_odd.mp
    intro he
    by_cases hn : n=0
    · subst n
      have hz : collatzStep^[j] 0 = 0 :=
        Function.iterate_fixed (f:=collatzStep) (by simp [collatzStep]) j
      exact hv.ne hz.symm
    cases j with
    | zero => exact (lt_irrefl n) hv
    | succ j =>
      have hu := hf 1 (by omega)
      rw [Function.iterate_one,collatzStep,if_pos he] at hu
      omega
  intro ho
  have hv : n < collatzStep n := by
    rw [collatzStep,if_neg (Nat.not_even_iff_odd.mpr ho)]
    omega
  refine ⟨1,?_,hv⟩
  intro i hi
  interval_cases i
  · exact le_rfl
  exact hv.le

end CollatzVisits

end OrdinaryBridge

section OrdinaryExcursion

/-
# Excursions for the ordinary Collatz map

The pointwise relation shifts positive dyadic thresholds by exactly
one. A first upward shortcut crossing always comes from an odd step,
so the intermediate ordinary iterate is twice the shortcut value.
-/

open Finset Filter CollatzConjecture
open scoped Classical Topology
namespace CollatzVisits
noncomputable section

/-- Reach a strict gain by a factor of 2^h without previously dropping
below the starting value, using ordinary Collatz steps. -/
def ordinaryExcursion (h n : ℕ) : Prop :=
  ∃ j : ℕ, (∀ i ≤ j, n ≤ collatzStep^[i] n) ∧ 2^h*n < collatzStep^[j] n

lemma ordinary_excursion_shift (h n : ℕ) : ordinaryExcursion (h+1) n ↔ excursion h n := by
  change clears collatzStep n (2^(h+1)*n) n ↔ clears T n (2^h*n) n
  rw [pow_succ',mul_assoc]
  exact clears_equiv (Nat.le_mul_of_pos_left _ (by positivity))

lemma ordinary_excursion_zero (n : ℕ) : ordinaryExcursion 0 n ↔ Odd n := by
  change clears collatzStep n (2^0*n) n ↔ _
  rw [pow_zero,one_mul,clears_odd]

lemma ordinary_excursion_odd {h n : ℕ} (ha : ordinaryExcursion h n) : Odd n := by
  obtain ⟨j,hf,hv⟩ := ha
  exact (clears_odd n).mp ⟨j,hf,(Nat.le_mul_of_pos_left _ (by positivity : 0<2^h)).trans_lt hv⟩

lemma excursion_odd {h n : ℕ} (ha : excursion h n) : Odd n :=
  ordinary_excursion_odd ((ordinary_excursion_shift h n).mpr ha)

lemma excursion_zero (n : ℕ) : excursion 0 n ↔ Odd n := by
  refine ⟨excursion_odd,fun ho ↦ ?_⟩
  have hv : n < T n := by have := peel_odd (Nat.not_even_iff_odd.mpr ho);omega
  refine ⟨1,?_,by simpa using hv⟩
  intro i hi
  interval_cases i
  · exact le_rfl
  exact hv.le

theorem ordinary_excursion_eq (h : ℕ) : ordinaryExcursion h = excursion (h-1) := by
  funext n
  apply propext
  cases h with
  | zero => exact (ordinary_excursion_zero n).trans (excursion_zero n).symm
  | succ h => exact ordinary_excursion_shift h n

theorem excursion_half : Tendsto (frequency (excursion 0)) atTop (𝓝 (1/2:ℝ)) := by
  have hc : ∀ n ≥ 0, excursion 0 n ↔ n%2 ∈ ({1} : Finset ℕ) := by
    intro n _
    rw [excursion_zero,Nat.odd_iff,mem_singleton]
  simpa using residue_frequency (p:=2) (by decide) (by decide) hc

theorem ordinary_excursion_law (h : ℕ) :
    ∃ μ : ℝ, Tendsto (frequency (ordinaryExcursion h)) atTop (𝓝 μ) ∧
      1 ≤ 3*2^h*μ ∧ 2^h*μ ≤ 2 ∧
      ∀ a : ℕ, dist μ (excRatio (h-1) (27*a)) ≤ (1/2:ℝ)^a := by
  rw [ordinary_excursion_eq]
  cases h with
  | zero =>
    exact ⟨_,excursion_half,by norm_num,by norm_num,excursion_approx excursion_half⟩
  | succ h =>
    obtain ⟨μ,hd,hl,hu,ha⟩ := excursion_law h
    rw [Nat.succ_sub_one,pow_succ]
    exact ⟨μ,hd,by linarith,by linarith,ha⟩

end
end CollatzVisits

end OrdinaryExcursion

section Quartile

/-
# Exact initial excursions above twice the start

Only starts congruent to 3 modulo 4 exceed twice their initial value
before their first descent, under the shortcut convention. The ordinary
threshold is four times the initial value.
-/

open Finset Filter
open scoped Classical Topology
namespace CollatzVisits
noncomputable section

lemma cycle_one (j : ℕ) : T^[j] 1 = 1 ∨ T^[j] 1 = 2 := by
  induction j with
  | zero => exact Or.inl rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    rcases ih with he|he <;> rw [he] <;> decide

theorem excursion_one (n : ℕ) : excursion 1 n ↔ n % 4 = 3 := by
  constructor
  · intro ha
    have ho := Nat.not_even_iff_odd.mpr (excursion_odd ha)
    have he := peel_odd ho
    obtain ⟨j,hf,hv⟩ := ha
    rw [pow_one] at hv
    by_contra! hm
    have hp : Even (T n) := by rw [Nat.even_iff] at ho ⊢;omega
    have hh := peel_even hp
    by_cases hn : n = 1
    · subst n;have := cycle_one j;omega
    have h1 : 2 ≤ j := by
      by_contra! hj
      interval_cases j
      · rw [Function.iterate_zero_apply] at hv;omega
      rw [Function.iterate_one] at hv;omega
    have hs := hf 2 h1
    change n ≤ T (T n) at hs
    rw [Nat.even_iff] at ho
    omega
  intro hm
  have ho : ¬Even n := by rw [Nat.even_iff];omega
  have he := peel_odd ho
  have hp : ¬Even (T n) := by rw [Nat.even_iff];omega
  have hh := peel_odd hp
  refine ⟨2,?_,?_⟩
  · intro i hi
    interval_cases i
    · exact le_rfl
    · change n ≤ T n;omega
    change n ≤ T (T n);omega
  change 2*n < T (T n)
  omega

theorem ordinary_excursion_two (n : ℕ) : ordinaryExcursion 2 n ↔ n % 4 = 3 :=
  (ordinary_excursion_shift 1 n).trans (excursion_one n)

theorem excursion_quarter : Tendsto (frequency (excursion 1)) atTop (𝓝 (1/4:ℝ)) := by
  have hc : ∀ n ≥ 0, excursion 1 n ↔ n%4 ∈ ({3} : Finset ℕ) := by
    intro n _
    rw [excursion_one,mem_singleton]
  simpa using residue_frequency (p:=4) (by decide) (by decide) hc

theorem ordinary_excursion_quarter :
    Tendsto (frequency (ordinaryExcursion 2)) atTop (𝓝 (1/4:ℝ)) := by
  rw [ordinary_excursion_eq]
  exact excursion_quarter

end
end CollatzVisits

end Quartile
