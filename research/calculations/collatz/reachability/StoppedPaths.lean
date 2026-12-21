import Excursions

/-! Two-sided overshoot estimates and aperiodicity of the unrestricted excursion test. -/

section Stopped

/-
# Stopping the tilted parity mass at both barriers

The gain multiplier starts at 1. On first dropping below 1 it is at
least 1/2. On first strictly exceeding H it is at most 3H/2. We bound
the stopped process from below and above using these two facts.
At time 2, the prefixes E, OE and OO give a stronger starting bound.
-/

open Finset
open scoped Classical
namespace CollatzVisits
noncomputable section

def downCap (h t n : ℕ) : ℕ :=
  if succeeds h t n then 2*2^(h+t) else if stable t n then 2*3^(odds t n) else 2^t

def upCap (h t n : ℕ) : ℕ :=
  if succeeds h t n then 3*2^(h+t) else if stable t n then 2*3^(odds t n) else 2*2^t

lemma stable_lift (t n : ℕ) : stable t (2^t+n) ↔ stable t n := by
  have he (j : ℕ) (hj : j ≤ t) : odds j (2^t+n) = odds j n := by
    rw [← Nat.add_sub_of_le hj,pow_add]
    exact (lift_block _ _ _).1
  constructor
  · intro h j hj
    rw [←he j hj]
    exact h j hj
  intro h j hj
  rw [he j hj]
  exact h j hj

lemma cap_stop {h t n : ℕ} (hs : succeeds h t n ∨ ¬stable t n) :
    downCap h (t+1) n = 2*downCap h t n ∧ upCap h (t+1) n = 2*upCap h t n := by
  by_cases he : succeeds h t n
  · have hh := succeeds_mono he (Nat.le_succ t)
    simp only [downCap,upCap,he,hh,if_true,←Nat.add_assoc h t 1,pow_succ 2]
    omega
  have hn := hs.resolve_left he
  have hn' : ¬ stable (t+1) n := fun hh ↦ hn fun i hi ↦ hh i (by omega)
  have hh : ¬ succeeds h (t+1) n := by
    rintro ⟨j,hj,hf,hv⟩
    rcases eq_or_lt_of_le hj with heq|hl
    · exact hn' (heq ▸ hf)
    exact he ⟨j,Nat.le_of_lt_succ hl,hf,hv⟩
  simp only [downCap,upCap,if_neg he,if_neg hh,if_neg hn,if_neg hn',pow_succ 2]
  omega

lemma cap_fresh {h t n : ℕ} (hs : ¬ succeeds h t n) (ht : stable t n) :
    downCap h (t+1) n ≤ 2*3^(odds (t+1) n) ∧
    2*3^(odds (t+1) n) ≤ upCap h (t+1) n := by
  by_cases he : succeeds h (t+1) n
  · have hu := safe_fresh hs
    simp only [safeMark,safePrice,if_pos he,mul_one] at hu
    simp only [downCap,upCap,if_pos he]
    refine ⟨?_,hu⟩
    obtain ⟨j,hj,hf,hv⟩ := he
    have hj' : j=t+1 := by
      by_contra! hn
      exact hs ⟨j,by omega,hf,hv⟩
    rw [hj'] at hv
    omega
  simp only [downCap,upCap,if_neg he]
  by_cases hh : stable (t+1) n
  · simp [hh]
  rw [if_neg hh,if_neg hh]
  have hl : 3^(odds (t+1) n) < 2^(t+1) := by
    by_contra! hn
    apply hh
    intro i hi
    rcases eq_or_lt_of_le hi with rfl|hlt
    · exact hn
    exact ht i (Nat.le_of_lt_succ hlt)
  have hm : 2^t ≤ 3^(odds (t+1) n) := by
    rw [odds_last]
    exact (ht t le_rfl).trans (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _))
  rw [pow_succ 2]
  rw [pow_succ 2] at hl
  omega

lemma cap_pair (h t n : ℕ) :
    downCap h (t+1) n + downCap h (t+1) (2^t+n) ≤ 4*downCap h t n ∧
    4*upCap h t n ≤ upCap h (t+1) n + upCap h (t+1) (2^t+n) := by
  by_cases hs : succeeds h t n ∨ ¬stable t n
  · have hl : succeeds h t (2^t+n) ∨ ¬stable t (2^t+n) := by
      rwa [succeeds_lift,stable_lift]
    have h₁ := cap_stop hs
    have h₂ := cap_stop hl
    have h₃ : downCap h t (2^t+n)=downCap h t n ∧ upCap h t (2^t+n)=upCap h t n := by
      have he := (lift_block t 1 n).1
      simp only [mul_one] at he
      simp only [downCap,upCap,succeeds_lift,stable_lift,he,and_self]
    omega
  push Not at hs
  obtain ⟨he,hf⟩ := lift_block t 1 n
  simp only [mul_one] at he hf
  have hflip : Even (T^[t] (2^t+n)) ↔ ¬Even (T^[t] n) := by
    rw [hf,Nat.even_iff,Nat.even_iff]
    have hh : Odd (3^(odds t n)) := Odd.pow (by decide)
    rw [Nat.odd_iff] at hh
    omega
  have heq : 3^(odds (t+1) n) + 3^(odds (t+1) (2^t+n)) = 4*3^(odds t n) := by
    rw [odds_last,odds_last,he]
    by_cases hp : Even (T^[t] n) <;> simp [hflip,hp,pow_succ] <;> omega
  have h₁ := cap_fresh hs.1 hs.2
  have h₂ := cap_fresh (h:=h) (t:=t) (n:=2^t+n)
    (by rw [succeeds_lift];exact hs.1) ((stable_lift t n).mpr hs.2)
  rw [show downCap h t n = 2*3^(odds t n) by simp [downCap,hs.1,hs.2],
    show upCap h t n = 2*3^(odds t n) by simp [upCap,hs.1,hs.2]]
  omega

end
end CollatzVisits

end Stopped

section TwoBarriers

/- Finite stopped-process bounds from the exact first two steps. -/

open Finset
open scoped Classical
namespace CollatzVisits
noncomputable section

def lowTotal (h t : ℕ) := ∑ n ∈ range (2^t), downCap h t n

def highTotal (h t : ℕ) := ∑ n ∈ range (2^t), upCap h t n

lemma failed_two {n h : ℕ} (hh : 0<h) (hn : odds 2 n ≤ 1) :
    downCap h 2 n = 4 ∧ upCap h 2 n = 8 := by
  have hq := Nat.pow_le_pow_right (by decide : 0<3) hn
  have hf : ¬stable 2 n := by
    intro hs
    have := hs 2 le_rfl
    norm_num at *
    omega
  have he : ¬ succeeds h 2 n := by
    rintro ⟨j,hj,_,hv⟩
    have hu : odds j n ≤ 1 := by
      by_cases h : j=2
      · subst j;exact hn
      exact (odds_le j n).trans (by omega)
    by_cases hz : j=0
    · simp [hz] at hv
    have hm := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 2 ≤ h+j)
    have hq' := Nat.pow_le_pow_right (by decide : 0<3) hu
    norm_num at hm hq'
    omega
  simp [downCap,upCap,hf,he]

lemma cap_two {h : ℕ} (hh : 0<h) : lowTotal h 2 ≤ 30 ∧ 42 ≤ highTotal h 2 := by
  have he : ¬succeeds h 1 3 := by
    rintro ⟨j,hj,_,hv⟩
    have hq := Nat.pow_le_pow_right (by decide : 0<3) ((odds_le j 3).trans hj)
    by_cases hz : j=0
    · simp [hz] at hv
    have hm := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 2 ≤ h+j)
    norm_num at hm hq
    omega
  have hs : stable 1 3 := by
    intro i hi;interval_cases i <;> decide
  have h₃ := cap_fresh he hs
  rw [show 3^(odds (1+1) 3) = 9 by decide] at h₃
  change downCap h 2 3 ≤ 2*9 ∧ 2*9 ≤ upCap h 2 3 at h₃
  have h₀ := failed_two (n:=0) hh (by decide)
  have h₁ := failed_two (n:=1) hh (by decide)
  have h₂ := failed_two (n:=2) hh (by decide)
  unfold lowTotal highTotal
  rw [show (2:ℕ)^2=4 by decide]
  simp only [sum_range_succ,sum_range_zero]
  omega

lemma totals_step (h t : ℕ) :
    lowTotal h (t+1) ≤ 4*lowTotal h t ∧ 4*highTotal h t ≤ highTotal h (t+1) := by
  have hd := sum_le_sum (s:=range (2^t)) fun n _ ↦ (cap_pair h t n).1
  have hu := sum_le_sum (s:=range (2^t)) fun n _ ↦ (cap_pair h t n).2
  rw [sum_add_distrib,←mul_sum] at hd
  rw [sum_add_distrib,←mul_sum] at hu
  unfold lowTotal highTotal
  rw [pow_succ,mul_two,sum_range_add,sum_range_add]
  exact ⟨hd,hu⟩

theorem stopped_totals {h t : ℕ} (hh : 0<h) (ht : 2≤t) :
    8*lowTotal h t ≤ 15*4^t ∧ 21*4^t ≤ 8*highTotal h t := by
  induction t,ht using Nat.le_induction with
  | base =>
    have := cap_two hh
    norm_num
    omega
  | succ t ht ih =>
    have hs := totals_step h t
    rw [pow_succ]
    omega

end
end CollatzVisits

end TwoBarriers

section CapLaw

/- Sharper constants for the natural densities before first descent. -/

open Finset Filter
open scoped Classical Topology
namespace CollatzVisits
noncomputable section

def highMark (t n : ℕ) : ℕ := if 2^t ≤ 3^(odds t n) then 1 else 0

lemma cap_each (h t n : ℕ) :
    2^t + 2*2^(h+t)*safeMark h t n ≤ downCap h t n + 2^t*safeMark h t n ∧
    upCap h t n + 2*2^t*safeMark h t n ≤
       2*2^t + 3*2^(h+t)*safeMark h t n + 2*2^(h+t)*highMark t n := by
  unfold downCap upCap safeMark highMark
  by_cases he : succeeds h t n
  · simp only [if_pos he,mul_one]
    split <;> simp <;> omega
  simp only [if_neg he,mul_zero,add_zero]
  by_cases hs : stable t n
  · have hl := hs t le_rfl
    have hu : 3^(odds t n) ≤ 2^(h+t) :=
      le_of_not_gt fun hgt ↦ he ⟨t,le_rfl,hs,hgt⟩
    rw [if_pos hs,if_pos hs,if_pos hl,mul_one]
    omega
  simp [hs]

lemma cap_sums (h t : ℕ) :
    4^t + 2*2^(h+t)*(safeSources h t).card ≤ lowTotal h t + 2^t*(safeSources h t).card ∧
    highTotal h t + 2*2^t*(safeSources h t).card ≤
       2*4^t + 3*2^(h+t)*(safeSources h t).card + 2*2^(h+t)*(highSet t).card := by
  have hd := sum_le_sum (s:=range (2^t)) fun n _ ↦ (cap_each h t n).1
  have hu := sum_le_sum (s:=range (2^t)) fun n _ ↦ (cap_each h t n).2
  have hs : (∑ n ∈ range (2^t), safeMark h t n) = (safeSources h t).card := by
    simp [safeMark,safeSources]
  have hh : (∑ n ∈ range (2^t), highMark t n) = (highSet t).card := by
    simp [highMark,highSet]
  have hp : (∑ _n ∈ range (2^t), 2^t) = 4^t := by
    rw [sum_const,smul_eq_mul,card_range,←mul_pow];rfl
  simp only [sum_add_distrib,←mul_sum,hs,hh,hp] at hd hu
  exact ⟨hd,hu⟩

theorem capped_count {h t : ℕ} (hh : 0<h) (ht : 2≤t) :
    16*2^h*(safeSources h t).card ≤ 7*2^t + 8*(safeSources h t).card ∧
    5*2^t + 16*(safeSources h t).card ≤
      24*2^h*(safeSources h t).card + 16*2^h*(highSet t).card := by
  have hu := cap_sums h t
  have hb := stopped_totals hh ht
  have hp : 4^t = 2^t*2^t := by rw [←mul_pow];rfl
  rw [hp,pow_add] at hu
  rw [hp] at hb
  constructor <;> apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 2^t) <;> linarith

lemma capped_ratio {h t : ℕ} (hh : 0<h) (ht : 2≤t) :
    16*2^h*excRatio h t ≤ 7+8*excRatio h t ∧
    5+16*excRatio h t ≤ 24*2^h*excRatio h t + 16*2^h*highRatio t := by
  have hp : (0:ℝ) < 2^t := by positivity
  obtain ⟨hu,hl⟩ := capped_count hh ht
  unfold excRatio highRatio
  constructor
  · rw [←mul_div_assoc,←mul_div_assoc,add_div_eq_mul_add_div _ _ hp.ne',div_le_div_iff_of_pos_right hp]
    exact_mod_cast hu
  rw [←mul_div_assoc,←mul_div_assoc,←mul_div_assoc,add_div_eq_mul_add_div _ _ hp.ne',←add_div,
    div_le_div_iff_of_pos_right hp]
  exact_mod_cast hl

lemma high_decay : Tendsto (fun a : ℕ ↦ highRatio (27*a)) atTop (𝓝 0) := by
  exact squeeze_zero (fun _ ↦ by unfold highRatio; positivity) high_ratio_bound half_limit

lemma excRatio_limit {h : ℕ} {μ : ℝ} (hd : Tendsto (frequency (excursion h)) atTop (𝓝 μ)) :
    Tendsto (fun a : ℕ ↦ excRatio h (27*a)) atTop (𝓝 μ) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [(tendsto_order.1 half_limit).2 ε he] with a ha
  rw [dist_comm]
  exact (excursion_approx hd a).trans_lt ha

/-- Stop at the first drop or the first strict gain. The actual two-step
values give explicit constants by retaining both overshoot bounds. -/
theorem capped_density {h : ℕ} {μ : ℝ} (hh : 0<h)
    (hd : Tendsto (frequency (excursion h)) atTop (𝓝 μ)) :
    5 ≤ (24*2^h-16)*μ ∧ (16*2^h-8)*μ ≤ 7 := by
  have hl := excRatio_limit hd
  have h1 : 16*2^h*μ ≤ 7+8*μ := by
    apply le_of_tendsto_of_tendsto (hl.const_mul _) ((hl.const_mul _).const_add _)
    filter_upwards [eventually_ge_atTop 1] with a ha
    exact (capped_ratio hh (show 2≤27*a by omega)).1
  have h2 : 5+16*μ ≤ 24*2^h*μ + 16*2^h*0 := by
    apply le_of_tendsto_of_tendsto ((hl.const_mul _).const_add _)
      ((hl.const_mul _).add (high_decay.const_mul _))
    filter_upwards [eventually_ge_atTop 1] with a ha
    exact (capped_ratio hh (show 2≤27*a by omega)).2
  constructor <;> linarith

theorem excursion_stopped (h : ℕ) :
    ∃ μ : ℝ, Tendsto (frequency (excursion h)) atTop (𝓝 μ) ∧
      1 ≤ (6*2^h-4)*μ ∧ (2*2^h-1)*μ ≤ 1 := by
  by_cases hh : h=0
  · subst h
    exact ⟨_,excursion_half,by norm_num,by norm_num⟩
  obtain ⟨μ,hd⟩ := excursion_density h
  obtain ⟨hl,hu⟩ := capped_density (Nat.pos_of_ne_zero hh) hd
  exact ⟨μ,hd,by linarith,by linarith⟩

end
end CollatzVisits

end CapLaw

section Aperiodic

/-
# Balanced prefixes and the failure of periodicity

Keep the shortcut multiplier in [1,3) by halving above 2 and using
an odd step below 2. After any such prefix, lifting by multiples of
2^t times any fixed odd number can prescribe a string of odd or even
steps. This creates incompatible outcomes in the same congruence class.
-/

open Finset
open scoped Classical
namespace CollatzVisits
noncomputable section

def balancedSeed (t n : ℕ) : Prop :=
  ∀ j ≤ t, 2^j ≤ 3^(odds j n) ∧ 3^(odds j n) < 3*2^j

lemma prefix_odds {j t : ℕ} (hj : j ≤ t) (n b d : ℕ) :
    odds j (2^t*b*d+n) = odds j n := by
  rw [show 2^t*b*d=2^j*(2^(t-j)*(b*d)) by
    rw [←mul_assoc,←pow_add,Nat.add_sub_of_le hj,mul_assoc]]
  exact (lift_block _ _ _).1

lemma seed_lift {j t n : ℕ} (hs : balancedSeed j n) (hj : j ≤ t) (b d : ℕ) :
    balancedSeed j (2^t*b*d+n) := by
  intro i hi
  rw [prefix_odds (hi.trans hj)]
  exact hs i hi

lemma parity_choice {b : ℕ} (hb : Odd b) (t n : ℕ) (P : Prop) :
    ∃ d < 2, (Even (T^[t] (2^t*b*d+n)) ↔ P) := by
  by_cases he : Even (T^[t] n) ↔ P
  · exact ⟨0,by decide,by simpa using he⟩
  refine ⟨1,by decide,?_⟩
  rw [mul_one,(lift_block _ _ _).2]
  have ho : Odd (3^(odds t n)*b) := Odd.mul (Odd.pow (by decide)) hb
  rw [Nat.odd_iff] at ho
  have hh : Even (3^(odds t n)*b+T^[t] n) ↔ ¬ Even (T^[t] n) := by
    rw [Nat.even_iff,Nat.even_iff];omega
  rw [hh]
  tauto

lemma seed_exists (B t : ℕ) : ∃ n, B ≤ n ∧ n < B+2^t ∧ balancedSeed t n := by
  induction t with
  | zero =>
    refine ⟨B,le_rfl,by simp,?_⟩
    intro j hj
    simp [Nat.eq_zero_of_le_zero hj]
  | succ t ih =>
    obtain ⟨n,hB,hu,hs⟩ := ih
    obtain ⟨d,hd,he⟩ := parity_choice (by decide : Odd 1) t n (2*2^t ≤ 3^(odds t n))
    let m := 2^t*1*d+n
    refine ⟨m,by unfold m;omega,?_,?_⟩
    · unfold m;rw [pow_succ,mul_one]
      have := Nat.mul_le_mul_left (2^t) (by omega : d ≤ 1)
      omega
    intro i hi
    rcases eq_or_lt_of_le hi with rfl|hlt
    · rw [odds_last,prefix_odds le_rfl,pow_succ 2]
      have hh := hs t le_rfl
      by_cases hp : Even (T^[t] m)
      · rw [if_pos hp,add_zero]
        have := he.mp hp
        omega
      rw [if_neg hp,pow_succ 3]
      have := mt he.mpr hp
      omega
    exact seed_lift hs le_rfl 1 d i (Nat.le_of_lt_succ hlt)

lemma seed_extend {t n b : ℕ} (hs : balancedSeed t n) (hb : Odd b) (r δ : ℕ) (hδ : δ ≤ 1) :
    ∃ d < 2^r, balancedSeed t (2^t*b*d+n) ∧
      ∀ i ≤ r, odds (t+i) (2^t*b*d+n) = odds t (2^t*b*d+n)+i*δ := by
  induction r with
  | zero => exact ⟨0,by decide,seed_lift hs le_rfl b 0,fun i hi ↦ by simp [Nat.eq_zero_of_le_zero hi]⟩
  | succ r ih =>
    obtain ⟨d,hd,hd',hu⟩ := ih
    let m := 2^t*b*d+n
    obtain ⟨c,hc,he⟩ := parity_choice hb (t+r) m (δ=0)
    refine ⟨2^r*c+d,?_,seed_lift hs le_rfl b _,?_⟩
    · have := Nat.mul_le_mul_left (2^r) (by omega : c≤1)
      rw [pow_succ]
      omega
    intro i hi
    rw [show 2^t*b*(2^r*c+d)+n=2^(t+r)*b*c+m by unfold m;rw [pow_add];ring,
      prefix_odds (Nat.le_add_right _ _)]
    rcases eq_or_lt_of_le hi with rfl|hlt
    · rw [←Nat.add_assoc,odds_last,prefix_odds le_rfl]
      have hm : odds (t+r) m = odds t m+r*δ := hu r le_rfl
      rw [hm,Nat.succ_mul]
      simp only [he]
      split <;> omega
    rw [prefix_odds (Nat.add_le_add_left (Nat.le_of_lt_succ hlt) t)]
    exact hu i (Nat.le_of_lt_succ hlt)

lemma seed_wins {h t n : ℕ} (hh : 2 ≤ h) (hn : 0<n) (hs : balancedSeed t n)
    (hu : ∀ i ≤ 2*h, odds (t+i) n = odds t n+i*1) : excursion h n := by
  have hf (i : ℕ) (hi : i ≤ t+2*h) : 2^i ≤ 3^(odds i n) := by
    rcases le_total i t with hit|hti
    · exact (hs i hit).1
    rw [←Nat.add_sub_of_le hti,hu _ (by omega),mul_one,pow_add,pow_add]
    exact Nat.mul_le_mul (hs t le_rfl).1 (Nat.pow_le_pow_left (by decide) _)
  have hg : 2^(h+(t+2*h)) < 3^(odds (t+2*h) n) := by
    rw [hu _ le_rfl,mul_one,pow_add 3,show h+(t+2*h)=t+3*h by omega,pow_add,pow_mul,pow_mul]
    exact Nat.mul_lt_mul_of_le_of_lt (hs t le_rfl).1
      (Nat.pow_lt_pow_left (by decide) (by omega)) (by positivity)
  refine ⟨t+2*h,?_,?_⟩
  · intro i hi
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0<2^i)
    exact (Nat.mul_le_mul_right n (hf i hi)).trans (lower i n)
  apply Nat.lt_of_mul_lt_mul_left (a:=2^(t+2*h))
  rw [←mul_assoc,mul_comm (2^(t+2*h)),←pow_add]
  exact (Nat.mul_lt_mul_of_pos_right hg hn).trans_le (lower _ _)

lemma seed_loses {h t n : ℕ} (hh : 2 ≤ h) (hn : 3^(t+2) ≤ n) (hs : balancedSeed t n)
    (hu : ∀ i ≤ 2, odds (t+i) n = odds t n+i*0) : ¬excursion h n := by
  rintro ⟨j,hf,hv⟩
  rcases le_total j (t+2) with hj|hj
  · have hg := gain_factor hn hj hv
    have hu' : 3^(odds j n) < 3*2^j := by
      rcases le_total j t with hit|hti
      · exact (hs j hit).2
      rw [←Nat.add_sub_of_le hti,hu _ (by omega),mul_zero,add_zero]
      exact (hs t le_rfl).2.trans_le
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _)))
    have hm := Nat.mul_le_mul_right (2^j)
      (Nat.pow_le_pow_right (by decide : 0<2) hh)
    rw [pow_add] at hg
    change 4*2^j ≤ 2^h*2^j at hm
    omega
  have he := (no_drop_factor hn le_rfl).mp (hf (t+2) hj)
  rw [hu _ le_rfl,mul_zero,add_zero,pow_add] at he
  have := (hs t le_rfl).2
  norm_num at he
  omega

/-- Every sufficiently late block of p·4^h consecutive integers contains
a starting value that disagrees with its translate by p. -/
theorem excursion_shift_gap {h p B : ℕ} (hh : 2 ≤ h) (hp : 0<p) (hB : 9*p^2 ≤ B) :
    ∃ n ≥ B, n < B+p*4^h ∧ ¬(excursion h (n+p) ↔ excursion h n) := by
  obtain ⟨t,b,hb,he⟩ := Nat.exists_eq_two_pow_mul_odd hp.ne'
  have ht : 2^t ≤ p := by
    rw [he]
    exact Nat.le_mul_of_pos_right _ (by rw [Nat.odd_iff] at hb;omega)
  have hmin : 3^(t+2) ≤ B := by
    apply le_trans _ hB
    rw [pow_add,mul_comm (3^t)]
    apply Nat.mul_le_mul_left
    apply le_trans _ (Nat.pow_le_pow_left ht 2)
    rw [←pow_mul,mul_comm t,pow_mul]
    exact Nat.pow_le_pow_left (by decide) t
  obtain ⟨n,hn,hu,hs⟩ := seed_exists B t
  obtain ⟨u,h₁,hs₁,hwin⟩ := seed_extend hs hb (2*h) 1 le_rfl
  obtain ⟨v,h₂,hs₂,hlose⟩ := seed_extend hs hb 2 0 (by decide)
  have hw : excursion h (p*u+n) := by
    rw [he]
    exact seed_wins hh (lt_of_lt_of_le (by positivity : 0<3^(t+2)) (by omega)) hs₁ hwin
  have hl : ¬excursion h (p*v+n) := by
    rw [he]
    exact seed_loses hh (by omega) hs₂ hlose
  have hu' : u < 4^h := by rw [pow_mul] at h₁;exact h₁
  have hv' : v < 4^h := h₂.trans_le (Nat.le_of_eq (by decide : (2:ℕ)^2=4) |>.trans
    (show 4 ≤ 4^h from Nat.pow_le_pow_right (by decide : 0<4) (by omega : 1≤h)))
  by_contra! hc
  have hi (k : ℕ) (hk : k < 4^h) : excursion h (p*k+n) ↔ excursion h n := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hpk := Nat.mul_le_mul_left p hk.le
      rw [Nat.mul_succ] at hpk
      rw [Nat.mul_succ,add_right_comm]
      exact (hc (p*k+n) (by omega) (by omega)).trans (ih (by omega))
  exact hl ((hi v hv').mpr ((hi u hu').mp hw))

theorem excursion_periodic_iff (h : ℕ) :
    (∃ p : ℕ, 0 < p ∧ ∃ B : ℕ, ∀ n ≥ B, excursion h (n+p) ↔ excursion h n) ↔ h ≤ 1 := by
  constructor
  · rintro ⟨p,hp,B,hB⟩
    by_contra! hh
    obtain ⟨n,hn,_,hgap⟩ := excursion_shift_gap (by omega : 2≤h) hp
      (show 9*p^2 ≤ B+9*p^2 by omega)
    exact hgap (hB n (by omega))
  intro hh
  interval_cases h
  · exact ⟨2,by decide,0,fun n _ ↦ by simp [excursion_zero,Nat.odd_iff]⟩
  exact ⟨4,by decide,0,fun n _ ↦ by simp [excursion_one]⟩

theorem ordinary_excursion_periodic_iff (h : ℕ) :
    (∃ p : ℕ, 0 < p ∧ ∃ B : ℕ, ∀ n ≥ B, ordinaryExcursion h (n+p) ↔ ordinaryExcursion h n)
      ↔ h ≤ 2 := by
  rw [ordinary_excursion_eq,excursion_periodic_iff]
  omega

end
end CollatzVisits

end Aperiodic

section Discrepancy

/-
# Every eventually periodic approximation has positive error

At threshold 2^h with h ≥ 2, the initial-excursion predicate disagrees
with any eventually p-periodic set on a set having natural density at
least 1/(p·(4^h+1)).
-/

open Finset Filter
open scoped Classical Topology
namespace CollatzVisits
noncomputable section

def mismatch (h : ℕ) (P : ℕ → Prop) (n : ℕ) : Prop := ¬(excursion h n ↔ P n)

lemma disagreement_gap {h p M : ℕ} {P : ℕ → Prop} (hh : 2 ≤ h) (hp : 0<p)
    (hP : ∀ n ≥ M, P (n+p) ↔ P n) (B : ℕ) (hB : M+9*p^2 ≤ B) :
    ∃ n ≥ B, n < B+p*(4^h+1) ∧ mismatch h P n := by
  obtain ⟨n,hn,hu,hg⟩ := excursion_shift_gap hh hp (by omega : 9*p^2 ≤ B)
  rw [Nat.mul_succ]
  by_cases he : excursion h n ↔ P n
  · refine ⟨n+p,by omega,by omega,fun hne ↦ ?_⟩
    exact hg (hne.trans ((hP n (by omega)).trans he.symm))
  exact ⟨n,hn,by omega,he⟩

lemma bounded_gap_hits {P : ℕ → Prop} {B L : ℕ}
    (hg : ∀ b ≥ B, ∃ n ≥ b, n < b+L ∧ P n) (N : ℕ) :
    N ≤ B+(hits P N+1)*L := by
  induction N using Nat.strong_induction_on with
  | h N ih =>
    rw [Nat.succ_mul]
    by_cases hn : N ≤ B+L
    · omega
    obtain ⟨n,hlo,hhi,hp⟩ := hg (N-L) (by omega)
    have hu : n<N := by omega
    have hs : hits P (n+1) ≤ hits P N :=
      card_le_card (filter_subset_filter _ (range_mono hu))
    rw [hits_step,if_pos hp] at hs
    have := (ih n hu).trans (Nat.add_le_add_left (Nat.mul_le_mul_right L hs) B)
    omega

lemma mismatch_count {h p M : ℕ} {P : ℕ → Prop} (hh : 2 ≤ h) (hp : 0<p)
    (hP : ∀ n ≥ M, P (n+p) ↔ P n) (N : ℕ) :
    N ≤ M+9*p^2+(hits (mismatch h P) N+1)*(p*(4^h+1)) :=
  bounded_gap_hits (disagreement_gap hh hp hP) N

lemma mismatch_finite_density {p M : ℕ} {P : ℕ → Prop} (hp : 0<p)
    (hP : ∀ n ≥ M, P (n+p) ↔ P n) (h t : ℕ) :
    ∃ μ : ℝ, Tendsto (frequency (fun n ↦ ¬(excBy h t n ↔ P n))) atTop (𝓝 μ) := by
  apply translated_density (B:=M+3^t) (by positivity : 0 < 2^t*p)
  intro n hn
  have hm : M ≤ n := (Nat.le_add_right _ _).trans hn
  have hr (k : ℕ) : P (n+k*p) ↔ P n := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.succ_mul,←add_assoc,hP _ (by omega)]
      exact ih
  rw [hr,exc_test (show 3^t≤n by omega),exc_test (show 3^t ≤ n+2^t*p by omega)]
  simp [Nat.add_mod]

lemma mismatch_close (h t : ℕ) (P : ℕ → Prop) (N : ℕ) :
    dist (frequency (mismatch h P) N) (frequency (fun n ↦ ¬(excBy h t n ↔ P n)) N)
      ≤ frequency (elevated t) N := by
  let Q := fun n ↦ ¬(excBy h t n ↔ P n)
  have he (n : ℕ) (hn : ¬elevated t n) : mismatch h P n ↔ Q n := by
    have hh : excursion h n ↔ excBy h t n := by
      constructor
      · rintro ⟨j,hf,hv⟩
        exact ⟨j,le_of_not_gt fun ht ↦ hn (hf t ht.le),hf,hv⟩
      rintro ⟨j,_,hf,hv⟩
      exact ⟨j,hf,hv⟩
    unfold mismatch Q
    rw [hh]
  have count (A C : ℕ → Prop) (hAC : ∀ n, ¬elevated t n → A n → C n) :
      frequency A N ≤ frequency C N + frequency (elevated t) N := by
    have hs : (range N).filter A ⊆ (range N).filter C ∪ (range N).filter (elevated t) := by
      intro n hn
      obtain ⟨hn,ha⟩ := mem_filter.mp hn
      by_cases hx : elevated t n
      · exact mem_union.mpr (Or.inr (mem_filter.mpr ⟨hn,hx⟩))
      exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨hn,hAC n hx ha⟩))
    have hc : hits A N ≤ hits C N + hits (elevated t) N :=
      (card_le_card hs).trans (card_union_le _ _)
    rw [frequency,frequency,frequency,←add_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact_mod_cast hc
  rw [Real.dist_eq,abs_le]
  change _ ∧ frequency (mismatch h P) N - frequency Q N ≤ _
  have h1 := count (mismatch h P) Q fun n hn ↦ (he n hn).mp
  have h2 := count Q (mismatch h P) fun n hn ↦ (he n hn).mpr
  unfold Q at *
  constructor <;> linarith

lemma mismatch_density {p M : ℕ} {P : ℕ → Prop} (hp : 0<p)
    (hP : ∀ n ≥ M, P (n+p) ↔ P n) (h : ℕ) :
    ∃ μ : ℝ, Tendsto (frequency (mismatch h P)) atTop (𝓝 μ) := by
  apply cauchySeq_tendsto_of_complete
  apply Metric.cauchySeq_iff'.mpr
  intro ε he
  obtain ⟨a,ha⟩ := ((tendsto_order.1 half_limit).2 (ε/4) (by positivity)).exists
  have hg := (high_ratio_bound a).trans_lt ha
  obtain ⟨K,hK⟩ := eventually_atTop.1 ((tendsto_order.1 (elevated_density (27*a))).2 (ε/4) hg)
  obtain ⟨μ,hμ⟩ := mismatch_finite_density hp hP h (27*a)
  obtain ⟨L,hL⟩ := eventually_atTop.1 (Metric.tendsto_nhds.mp hμ (ε/4) (by positivity))
  let N := max K L
  have ht (n : ℕ) (hn : N ≤ n) : dist (frequency (mismatch h P) n) μ < ε/2 := by
    obtain ⟨h₁,h₂⟩ := max_le_iff.mp hn
    apply lt_of_le_of_lt (dist_triangle _
      (frequency (fun n ↦ ¬(excBy h (27*a) n ↔ P n)) n) _)
    linarith [mismatch_close h (27*a) P n,hK n h₁,hL n h₂]
  refine ⟨N,fun n hn ↦ ?_⟩
  exact lt_of_le_of_lt (dist_triangle_right _ _ μ) (by linarith [ht n hn,ht N le_rfl])

lemma gap_density_lower {Q : ℕ → Prop} {B L : ℕ} {μ : ℝ}
    (hc : ∀ N, N ≤ B+(hits Q N+1)*L)
    (hd : Tendsto (frequency Q) atTop (𝓝 μ)) : 1 ≤ (L:ℝ)*μ := by
  have ht := (tendsto_const_div_atTop_nhds_zero_nat ((B:ℝ)+L)).add (hd.const_mul (L:ℝ))
  rw [zero_add] at ht
  apply ge_of_tendsto ht
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hp : (0:ℝ) < N := by exact_mod_cast (show 0<N by omega)
  rw [frequency,←mul_div_assoc,←add_div,le_div_iff₀ hp,one_mul]
  have hu : N ≤ B+L+L*hits Q N := by
    have := hc N
    rw [Nat.succ_mul,mul_comm (hits Q N)] at this
    omega
  exact_mod_cast hu

/-- Agreement except on a set of zero natural density is impossible,
even if the candidate is periodic only after an initial finite interval. -/
theorem excursion_discrepancy {h p M : ℕ} {P : ℕ → Prop} (hh : 2 ≤ h) (hp : 0<p)
    (hP : ∀ n ≥ M, P (n+p) ↔ P n) :
    ∃ μ : ℝ, Tendsto (frequency (mismatch h P)) atTop (𝓝 μ) ∧
      1 ≤ (p:ℝ)*(4^h+1)*μ := by
  obtain ⟨μ,hμ⟩ := mismatch_density hp hP h
  have hl := gap_density_lower (mismatch_count hh hp hP) hμ
  push_cast at hl
  exact ⟨μ,hμ,hl⟩

end
end CollatzVisits

end Discrepancy
