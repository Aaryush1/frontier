import UnitBarrier
import Summability

/-! Uniform summability at the parity entropy exponent, with a logarithmic improvement. -/

section CappedWalk

/-
# The critical tilted walk on shortcut parity words

The normalized odd count is centered at p = log 2 / log 3. The change
of measure makes every word of length t have reciprocal entropy weight
times an exponential function of its displacement from the center.
-/
open Finset Real
open scoped Classical
namespace CollatzVisits
noncomputable section
namespace Critical

def p := log 2 / log 3

def theta := log (p/(1-p))

def R := exp (-theta*p)/(1-p)

def exponent := log R / log 2

lemma p_range : 3/5 < p ∧ p < 2/3 := by
  have hh := log_pos (by norm_num : (1:ℝ)<3)
  rw [p,lt_div_iff₀ hh,div_lt_iff₀ hh]
  have h1 := log_lt_log (by norm_num : (0:ℝ)<3^3) (by norm_num : (3:ℝ)^3 < 2^5)
  have h2 := log_lt_log (by norm_num : (0:ℝ)<2^3) (by norm_num : (2:ℝ)^3 < 3^2)
  rw [log_pow,log_pow] at h1 h2
  push_cast at h1 h2
  constructor <;> linarith

lemma p_pos : 0 < p := by linarith [p_range.1]

lemma p_small : p < 1 := by linarith [p_range.2]

lemma other_pos : 0 < 1-p := sub_pos.mpr p_small

lemma theta_lb : 1/3 ≤ theta := by
  have h1 : 3/2 ≤ p/(1-p) := (le_div_iff₀ other_pos).mpr (by linarith [p_range.1])
  have h2 := log_le_log (by norm_num : (0:ℝ)<3/2) h1
  have h3 := one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<3/2)
  norm_num at h3
  unfold theta
  linarith

lemma R_pos : 0 < R := div_pos (exp_pos _) other_pos

lemma R_right : exp (theta*(1-p)) = p*R := by
  rw [show theta*(1-p)=theta+(-theta*p) by ring,exp_add]
  have he : exp theta = p/(1-p) := exp_log (div_pos p_pos other_pos)
  rw [he,R]
  ring

lemma R_left : exp (theta*(-p)) = (1-p)*R := by
  rw [R,mul_div_cancel₀ _ other_pos.ne']
  congr 1
  ring

lemma R_gt : 3/2 < R := by
  have ht : 0 < theta := by linarith [theta_lb]
  have hh := one_lt_exp_iff.mpr (mul_pos ht other_pos)
  rw [R_right] at hh
  nlinarith [mul_lt_mul_of_pos_right p_range.2 R_pos]

theorem entropy_formula :
    exponent = -(p*log p+(1-p)*log (1-p))/log 2 := by
  have h1 := other_pos.ne'
  have h2 := p_pos.ne'
  unfold exponent R theta
  rw [log_div (exp_pos _).ne' h1,log_div h2 h1,log_exp]
  ring

lemma entropy_power : (2:ℝ)^exponent = R := by
  rw [Real.rpow_def_of_pos (by norm_num),exponent,mul_div_cancel₀ _
    (log_pos (by norm_num : (1:ℝ)<2)).ne',exp_log R_pos]

def position (t x : ℕ) := (odds t x:ℝ) - p*t

def live (D : ℝ) (t x : ℕ) := ∀ i ≤ t, -D ≤ position i x

def payoff (D : ℝ) (t : ℕ) (f : ℝ → ℝ) (x : ℕ) :=
  if live D t x then (R^t)⁻¹ * exp (theta*position t x) * f (position t x) else 0

def mean (D : ℝ) (t : ℕ) (f : ℝ → ℝ) := ∑ x ∈ range (2^t), payoff D t f x

def branch (f : ℝ → ℝ) (s : ℝ) := (1-p)*f (s-p) + p*f (s+(1-p))

variable {D : ℝ} {f g : ℝ → ℝ}

lemma move_pair (f : ℝ → ℝ) (t x : ℕ) :
    f (position (t+1) x) + f (position (t+1) (2^t+x)) =
      f (position t x-p) + f (position t x+(1-p)) := by
  obtain ⟨h1,h2⟩ := lift_block t 1 x
  simp only [mul_one] at h1 h2
  have ho : Odd (3^(odds t x)) := (by decide : Odd 3).pow
  rw [Nat.odd_iff] at ho
  unfold position
  rw [odds_last,odds_last,h1,h2]
  by_cases hn : Even (T^[t] x)
  · have hn' : ¬Even (3^(odds t x)+T^[t] x) := by rw [Nat.even_iff] at hn ⊢;omega
    rw [if_pos hn,if_neg hn']
    push_cast
    congr 2 <;> ring
  have hn' : Even (3^(odds t x)+T^[t] x) := by rw [Nat.even_iff] at hn ⊢;omega
  rw [if_neg hn,if_pos hn',add_comm]
  push_cast
  congr 2 <;> ring

lemma live_lift (D : ℝ) (t x : ℕ) : live D t (2^t+x) ↔ live D t x := by
  have hh (i : ℕ) (hi : i ≤ t) : position i (2^t+x) = position i x := by
    obtain ⟨u,hu⟩ := Nat.pow_dvd_pow 2 hi
    unfold position
    rw [hu,(lift_block i u x).1]
  exact ⟨fun h i hi ↦ (hh i hi) ▸ h i hi,fun h i hi ↦ (hh i hi).symm ▸ h i hi⟩

lemma live_previous {t x : ℕ} (h : live D (t+1) x) : live D t x :=
  fun i hi ↦ h i (by omega)

lemma position_next (t x : ℕ) : position t x-1 ≤ position (t+1) x := by
  unfold position
  rw [odds_last]
  split <;> push_cast <;> linarith [p_small]

lemma payoff_bound (hf : ∀ s, -D-1 ≤ s → 0 ≤ f s) {t x : ℕ} (hx : live D t x) :
    payoff D (t+1) f x ≤ (R^(t+1))⁻¹ * exp (theta*position (t+1) x) * f (position (t+1) x) := by
  unfold payoff
  split
  · exact le_rfl
  have h0 := hf _ (le_trans (show -D-1 ≤ position t x-1 by linarith [hx t le_rfl]) (position_next t x))
  have := R_pos
  positivity

lemma pair_bound (hf : ∀ s, -D-1 ≤ s → 0 ≤ f s) (t x : ℕ) :
    payoff D (t+1) f x + payoff D (t+1) f (2^t+x) ≤ payoff D t (branch f) x := by
  by_cases hx : live D t x
  · apply (add_le_add (payoff_bound hf hx) (payoff_bound hf ((live_lift _ _ _).2 hx))).trans
    have hh := move_pair (fun s ↦ (R^(t+1))⁻¹ * exp (theta*s) * f s) t x
    rw [hh,payoff,if_pos hx,branch,pow_succ]
    rw [show theta*(position t x-p) = theta*position t x+theta*(-p) by ring,
      show theta*(position t x+(1-p)) = theta*position t x+theta*(1-p) by ring]
    rw [exp_add,exp_add,R_left,R_right]
    have := R_pos
    exact le_of_eq (by field_simp)
  have hy : ¬live D (t+1) x := fun h ↦ hx (live_previous h)
  have hz : ¬live D (t+1) (2^t+x) := fun h ↦ hx ((live_lift _ _ _).1 (live_previous h))
  simp [payoff,hx,hy,hz]

lemma mean_step (hf : ∀ s, -D-1 ≤ s → 0 ≤ f s) (t : ℕ) :
    mean D (t+1) f ≤ mean D t (branch f) := by
  rw [mean,mean,pow_succ,mul_two,sum_range_add,←sum_add_distrib]
  exact sum_le_sum fun x _ ↦ pair_bound hf _ _

lemma mean_zero (hD : 0 ≤ D) (f : ℝ → ℝ) : mean D 0 f = f 0 := by
  have h : live D 0 0 := by intro i hi;rw [show i=0 by omega];simp [position,hD]
  simp [mean,payoff,h,position]

lemma mean_mono (h : ∀ s, -D ≤ s → f s ≤ g s) (t : ℕ) :
    mean D t f ≤ mean D t g := by
  apply sum_le_sum
  intro x _
  unfold payoff
  split <;> rename_i hx
  · apply mul_le_mul_of_nonneg_left (h _ (hx t le_rfl))
    have := R_pos
    positivity
  exact le_rfl

lemma mean_nonneg (h : ∀ s, -D ≤ s → 0 ≤ f s) (t : ℕ) : 0 ≤ mean D t f := by
  apply sum_nonneg
  intro x _
  unfold payoff
  split <;> rename_i hx
  · have := h _ (hx t le_rfl)
    have := R_pos
    positivity
  exact le_rfl

lemma mean_lin (D : ℝ) (t : ℕ) (f g : ℝ → ℝ) (c : ℝ) :
    mean D t (fun s ↦ f s+c*g s) = mean D t f + c*mean D t g := by
  simp only [mean,Finset.mul_sum,←sum_add_distrib]
  apply sum_congr rfl
  intro x _
  unfold payoff
  split <;> ring

end Critical
end
end CollatzVisits

end CappedWalk

section Killing

/-
# Exponential losses for a centered walk killed at a lower barrier
-/
open Finset Real
open scoped Classical
namespace CollatzVisits
noncomputable section
namespace Critical

def alive (D : ℝ) (t : ℕ) := mean D t (fun _ ↦ 1)
def height (D s : ℝ) := s+D+1
def kernel (D L s : ℝ) := exp (-L*height D s)
def reserve (D L s : ℝ) := 1-kernel D L s

variable {D L : ℝ}

lemma alive_nonneg (D : ℝ) (t : ℕ) : 0 ≤ alive D t :=
  mean_nonneg (fun _ _ ↦ zero_le_one) _

lemma alive_anti (D : ℝ) : Antitone (alive D) := by
  apply antitone_nat_of_succ_le
  intro t
  apply (mean_step (D:=D) (f:=fun _ ↦ 1) (fun _ _ ↦ zero_le_one) t).trans
  exact mean_mono (fun _ _ ↦ by simp [branch]) _

lemma height_anti (D : ℝ) : Antitone (fun t ↦ mean D t (height D)) := by
  apply antitone_nat_of_succ_le
  intro t
  apply (mean_step (D:=D) (f:=height D) (fun _ h ↦ by unfold height;linarith) t).trans
  exact mean_mono (fun _ _ ↦ by unfold branch height;exact le_of_eq (by ring)) _

lemma reserve_le (D L s : ℝ) : reserve D L s ≤ L*height D s := by
  unfold reserve kernel
  linarith [add_one_le_exp (-L*height D s)]

lemma reserve_ge (hL : 0 ≤ L) {s : ℝ} (hs : -D-1 ≤ s) : 0 ≤ reserve D L s := by
  apply sub_nonneg.mpr
  apply exp_le_one_iff.mpr
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hL) (by unfold height;linarith)

lemma quadratic_exp (hL : 0 ≤ L) : 1+L+L^2/4 ≤ exp L := by
  have h0 : 0 ≤ L/2+1 := by linarith
  have ht := pow_le_pow_left₀ h0 (add_one_le_exp (L/2)) 2
  rw [sq (exp _),←exp_add,show L/2+L/2=L by ring] at ht
  linarith

lemma centered_exp (hL : 0 ≤ L) :
    1+L^2/100 ≤ (1-p)*exp (L*p) + p*exp (-L*(1-p)) := by
  have h1 := mul_le_mul_of_nonneg_left (quadratic_exp (mul_nonneg hL p_pos.le)) other_pos.le
  have h2 := mul_le_mul_of_nonneg_left (add_one_le_exp (-L*(1-p))) p_pos.le
  have h3 : (1:ℝ)/25 ≤ (1-p)*p^2 := by
    have hp : (3/5:ℝ)^2 ≤ p^2 := pow_le_pow_left₀ (by norm_num) p_range.1.le _
    nlinarith [mul_le_mul_of_nonneg_left hp other_pos.le,p_range.2]
  linarith [mul_le_mul_of_nonneg_left h3 (sq_nonneg L)]

lemma branch_reserve (hL : 0 ≤ L) (D s : ℝ) :
    branch (reserve D L) s ≤ reserve D L s + (-(L^2/100))*kernel D L s := by
  have h := mul_le_mul_of_nonneg_left (centered_exp hL) (exp_pos (-L*height D s)).le
  unfold branch reserve kernel
  rw [show -L*height D (s-p) = -L*height D s + L*p by unfold height;ring,
      show -L*height D (s+(1-p)) = -L*height D s + -L*(1-p) by unfold height;ring,
      exp_add,exp_add]
  linarith

lemma reserve_next (hL : 0 ≤ L) (D : ℝ) (t : ℕ) :
    L^2/100 * mean D t (kernel D L) ≤ mean D t (reserve D L) - mean D (t+1) (reserve D L) := by
  have h := (mean_step (D:=D) (f:=reserve D L) (fun _ hs ↦ reserve_ge hL hs) t).trans
    (mean_mono (g:=fun s ↦ reserve D L s + (-(L^2/100))*kernel D L s)
      (fun s _ ↦ branch_reserve hL D s) t)
  rw [mean_lin] at h
  linarith

lemma reserve_interval (hL : 0 ≤ L) (D : ℝ) (a n : ℕ) :
    L^2/100 * ∑ i ∈ range n, mean D (a+i) (kernel D L) ≤ mean D a (reserve D L) := by
  rw [mul_sum]
  have hs := sum_range_sub' (fun i ↦ mean D (a+i) (reserve D L)) n
  simp_rw [←add_assoc,add_zero] at hs
  apply le_trans (sum_le_sum (s:=range n) (fun _ _ ↦ reserve_next hL D _))
  rw [hs]
  exact sub_le_self _ (mean_nonneg (fun _ h ↦ reserve_ge hL (by linarith)) _)

lemma reserve_total (hD : 0 ≤ D) (hL : 0 ≤ L) (n : ℕ) :
    L^2/100 * ∑ i ∈ range n, mean D i (kernel D L) ≤ L*(D+1) := by
  have h := reserve_interval hL D 0 n
  simp only [zero_add,mean_zero hD] at h
  exact h.trans (by simpa [height] using reserve_le D L 0)

lemma kernel_floor (hD : 0 ≤ D) (hL : 0 ≤ L) (n : ℕ) :
    alive D n - L*(D+1) ≤ mean D n (kernel D L) := by
  have hh : mean D n (height D) ≤ D+1 := by
    simpa [mean_zero hD,height] using height_anti D (Nat.zero_le n)
  have hm := mean_mono (D:=D) (f:=fun _ ↦ 1)
    (g:=fun s ↦ kernel D L s + L*height D s)
    (fun s _ ↦ by have := reserve_le D L s; unfold reserve at this; linarith) n
  rw [mean_lin] at hm
  unfold alive
  linarith [mul_le_mul_of_nonneg_left hh hL]

lemma survival_bound (hD : 0 ≤ D) {N : ℕ} (hn : 0 < N) :
    alive D (N^2) ≤ 101*(D+1)/N := by
  let L : ℝ := (N:ℝ)⁻¹
  have hL : 0 < L := by unfold L;positivity
  have h (i : ℕ) (hi : i ∈ range (N^2)) :
      alive D (N^2) - L*(D+1) ≤ mean D i (kernel D L) :=
    (sub_le_sub (alive_anti D (mem_range.mp hi).le) le_rfl).trans (kernel_floor hD hL.le i)
  have hs := (mul_le_mul_of_nonneg_left (sum_le_sum h) (by positivity : 0≤L^2/100)).trans
    (reserve_total hD hL.le _)
  rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_pow,←mul_assoc] at hs
  have h1 : L^2/100 * (N:ℝ)^2 = 1/100 := by unfold L;field_simp
  rw [h1] at hs
  rw [div_eq_mul_inv]
  unfold L at *
  linarith

end Critical
end
end CollatzVisits

end Killing

section BridgeCost

/-
# A whole block of near-neutral parity bridges

The lower barrier may be moderately far below zero, but a terminal
word must return to at least -2. A second choice of exponential
parameter bounds the total endpoint weight over the whole block.
-/
open Finset Real
open scoped Classical
namespace CollatzVisits
noncomputable section
namespace Critical

def bridges (D : ℝ) (t : ℕ) :=
  (range (2^t)).filter fun x ↦ live D t x ∧ -2 ≤ position t x

def bridgeMass (D : ℝ) (t : ℕ) := ((bridges D t).card:ℝ)/R^t

def K := exp (2*theta+1)

lemma K_pos : 0 < K := exp_pos _

lemma bridgeMass_nonneg (D : ℝ) (t : ℕ) : 0 ≤ bridgeMass D t := by
  have := R_pos
  unfold bridgeMass
  positivity

lemma return_price {D s : ℝ} (hD : 3 ≤ D) (hs : -2 ≤ s) :
    1 ≤ K * (exp (theta*s) * kernel D (D+1)⁻¹ s) := by
  have hp : 0 < D+1 := by linarith
  have hv : (D+1)⁻¹ ≤ theta :=
    le_trans (by rw [←one_div];gcongr;linarith) theta_lb
  have hn : 0 ≤ (D+1)⁻¹ := by positivity
  unfold K kernel height
  rw [←exp_add,←exp_add,one_le_exp_iff]
  have hu : (D+1)⁻¹ * (s+D+1) = (D+1)⁻¹*s + 1 := by field_simp;ring
  rw [neg_mul,hu]
  nlinarith [mul_nonneg (sub_nonneg.mpr hv) (show 0 ≤ s+2 by linarith)]

lemma bridgeMass_le {D : ℝ} (hD : 3 ≤ D) (t : ℕ) :
    bridgeMass D t ≤ K * mean D t (kernel D (D+1)⁻¹) := by
  have hr := R_pos
  have hk := K_pos
  unfold bridgeMass bridges mean
  rw [div_eq_mul_inv,←nsmul_eq_mul,←sum_const, sum_filter,mul_sum]
  apply sum_le_sum
  intro x _
  unfold payoff
  split <;> rename_i hx
  · rw [if_pos hx.1]
    have h := mul_le_mul_of_nonneg_left (return_price hD hx.2)
      (by positivity : 0≤(R^t)⁻¹)
    linarith
  split
  · unfold kernel
    positivity
  rw [mul_zero]

lemma kernel_interval {D : ℝ} (hD : 3 ≤ D) (a n : ℕ) :
    ∑ i ∈ range n, mean D (a+i) (kernel D (D+1)⁻¹) ≤
      100*(D+1)^2 * alive D a := by
  have h0 : 0 < D+1 := by linarith
  have h1 := reserve_interval (D:=D) (a:=a) (n:=n) (by positivity : 0≤(D+1)⁻¹)
  have h2 : mean D a (reserve D (D+1)⁻¹) ≤ alive D a :=
    mean_mono (fun _ _ ↦ sub_le_self _ (exp_pos _).le) _
  have h := mul_le_mul_of_nonneg_left (h1.trans h2) (by positivity : 0≤100*(D+1)^2)
  rw [←mul_assoc,show 100*(D+1)^2 * ((D+1)⁻¹^2/100) = 1 by field_simp,one_mul] at h
  exact h

theorem bridge_block {D : ℝ} (hD : 3 ≤ D) {N : ℕ} (hn : 0<N) (m : ℕ) :
    ∑ t ∈ Ico (N^2) m, bridgeMass D t ≤ 10100*K*(D+1)^3/N := by
  have hk := K_pos
  have hp : 0 < D+1 := by linarith
  rw [Finset.sum_Ico_eq_sum_range]
  apply le_trans (sum_le_sum (fun _ _ ↦ bridgeMass_le hD _))
  rw [←mul_sum]
  apply le_trans (mul_le_mul_of_nonneg_left (kernel_interval hD _ _) hk.le)
  apply le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (survival_bound (D:=D) (by linarith) hn) (by positivity)) hk.le)
  exact le_of_eq (by ring)

end Critical
end
end CollatzVisits

end BridgeCost

section PathCharge

/-
# Charging a low prefix to a smaller visit set

Only starts in one orbit are counted. At each chosen time a shift of
that orbit loses at most as many points as the time index, even for
a trajectory with a repeated state.
-/
open Finset Real
open scoped Classical
namespace CollatzVisits
noncomputable section
namespace Critical

def number (x m : ℕ) := ((visits x (2^m)).card:ℝ)

def below (x m t d : ℕ) := (visits x (2^m)).filter fun y ↦ T^[t] y < 2^(m-d)

lemma number_nonneg (x m : ℕ) : 0 ≤ number x m := by unfold number;positivity

lemma number_cap (x m : ℕ) : number x m ≤ 2^m := by
  have hh := card_le_card (filter_subset (fun y ↦ ∃ i, T^[i] x = y) (range (2^m)))
  rw [card_range] at hh
  unfold number visits
  exact_mod_cast hh

lemma below_le (x m t d : ℕ) : ((below x m t d).card:ℝ) ≤ number x (m-d) + t := by
  have hs (y : ℕ) (hy : y ∈ below x m t d) : ∃ i, T^[i] x = y :=
    (mem_visits.mp (mem_filter.mp hy).1).2
  have hu : (below x m t d).image (T^[t]) ⊆ visits x (2^(m-d)) := by
    intro z hz
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
    obtain ⟨i,hi⟩ := hs y hy
    exact mem_visits.mpr ⟨(mem_filter.mp hy).2,⟨t+i,by rw [Function.iterate_add_apply,hi]⟩⟩
  have hh := (path_loss T x _ hs t).trans (Nat.add_le_add_right (card_le_card hu) t)
  unfold number
  exact_mod_cast hh

lemma high_prefix {m t d y : ℕ} (hy : y < 2^m) (ht : t ≤ m)
    (hd : 2^(m-d) ≤ T^[t] y) : -((d:ℝ)+1) ≤ position t y := by
  have hv : 2^t * 2^(m-d) ≤ 3^(odds t y) * 2^(m+1) := by
    apply (Nat.mul_le_mul_left _ hd).trans
    apply (upper t y).trans
    apply Nat.mul_le_mul_left
    rw [pow_succ,mul_two]
    exact add_le_add hy.le (Nat.pow_le_pow_right (by decide) ht)
  have h0 : (2:ℝ)^t * 2^(m-d) ≤ 3^(odds t y) * 2^(m+1) := by exact_mod_cast hv
  have hh := log_le_log (by positivity) h0
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_pow,log_pow,log_pow,log_pow,Nat.cast_add,Nat.cast_one] at hh
  have hu : (m:ℝ) ≤ ↑(m-d)+(d:ℝ) := by exact_mod_cast (show m ≤ m-d+d by omega)
  have hl2 := log_pos (by norm_num : (1:ℝ)<2)
  have hl3 := log_pos (by norm_num : (1:ℝ)<3)
  have hp : log 2 < log 3 := log_lt_log (by norm_num) (by norm_num)
  rw [position,p,div_mul_eq_mul_div,le_sub_comm,div_le_iff₀ hl3]
  nlinarith [mul_le_mul_of_nonneg_right hu hl2.le,mul_le_mul_of_nonneg_left hp.le (Nat.cast_nonneg (α:=ℝ) d)]

def useful (m d : ℕ) :=
  (range (2^m)).filter fun y ↦ live ((d:ℝ)+1) m y ∧ -2 ≤ position m y

lemma visits_union (x m d : ℕ) :
    visits x (2^m) ⊆ below x m m 1 ∪
      ((range (m+1)).biUnion fun t ↦ below x m t d) ∪ useful m d := by
  intro y hy
  by_cases he : T^[m] y < 2^(m-1)
  · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hy,he⟩))
  by_cases h : ∃ t ≤ m, T^[t] y < 2^(m-d)
  · obtain ⟨t,ht,hh⟩ := h
    exact mem_union_left _ (mem_union_right _ (mem_biUnion.mpr
      ⟨t,mem_range.mpr (Nat.lt_succ_of_le ht),mem_filter.mpr ⟨hy,hh⟩⟩))
  push Not at h
  have hv := (mem_visits.mp hy).1
  have ht := high_prefix (d:=1) hv (le_refl m) (le_of_not_gt he)
  norm_num at ht
  exact mem_union_right _ (mem_filter.mpr ⟨mem_range.mpr hv,
    fun i hi ↦ high_prefix hv hi (h i hi),ht⟩)

lemma many_low (x m d : ℕ) :
    (((range (m+1)).biUnion fun t ↦ below x m t d).card:ℝ) ≤
      (m+1:ℝ)*(number x (m-d)+m) := by
  calc
    _ ≤ ∑ t ∈ range (m+1), ((below x m t d).card:ℝ) := by
      rw [←Nat.cast_sum]
      exact_mod_cast card_biUnion_le
    _ ≤ ∑ _t ∈ range (m+1), (number x (m-d)+m) := by
      apply sum_le_sum
      intro t ht
      exact (below_le _ _ _ _).trans (add_le_add le_rfl (Nat.cast_le.mpr (Nat.le_of_lt_succ (mem_range.mp ht))))
    _ = _ := by simp; ring

theorem charge (x m d : ℕ) :
    number x m ≤ number x (m-1) + (m+1:ℝ)*number x (m-d) +
      (m+2:ℝ)^2 + (useful m d).card := by
  have hh := (card_le_card (visits_union x m d)).trans
    ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
  have hv := (Nat.cast_le (α:=ℝ)).mpr hh
  push_cast at hv
  change number x m ≤ _ at hv
  have hl := below_le x m m 1
  have hb := many_low x m d
  linarith [Nat.cast_nonneg (α:=ℝ) m]

end Critical
end
end CollatzVisits

end PathCharge

section EntropyWeight

/-
# Weights for the entropy exponent and the logarithmic refinement
-/
open Finset Real
open scoped Classical
namespace CollatzVisits
noncomputable section
namespace Critical

def weight (s : ℝ) (m : ℕ) := ((m:ℝ)+8)^s
def depth (j : ℕ) := 16*(j+1)
def penalty (j : ℕ) := (1/9:ℝ)^(j+1)

lemma weight_pos (s : ℝ) (m : ℕ) : 0 < weight s m := by unfold weight; positivity

lemma weight_mono {s : ℝ} (hs : 0 ≤ s) : Monotone (weight s) := by
  intro m n h
  unfold weight
  gcongr

lemma weight_shift {s : ℝ} (hs : s ≤ 1) {m d : ℕ} (hd : d ≤ m) :
    weight s m ≤ (1+(d:ℝ)/8)*weight s (m-d) := by
  have h0 : (1:ℝ) ≤ ((m:ℝ)+8)/(↑(m-d)+8) := by
    rw [one_le_div (by positivity)]
    gcongr
    exact Nat.sub_le _ _
  have hu : ((m:ℝ)+8)/(↑(m-d)+8) ≤ 1+(d:ℝ)/8 := by
    rw [div_le_iff₀ (by positivity),Nat.cast_sub hd]
    nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) d)
      (sub_nonneg.mpr (Nat.cast_le.mpr hd : (d:ℝ) ≤ m))]
  rw [←div_le_iff₀ (weight_pos s (m-d)),weight,weight,
    ←div_rpow (by positivity) (by positivity)]
  exact (rpow_le_self_of_one_le h0 hs).trans hu

lemma weight_previous {s : ℝ} (hs : s ≤ 1) {m : ℕ} (hm : 0 < m) :
    weight s m / R^m ≤ 3/4*(weight s (m-1)/R^(m-1)) := by
  have hr := R_pos
  have hw := weight_shift hs (show 1 ≤ m from hm)
  have hg : weight s m ≤ 3/4 * R * weight s (m-1) := by
    norm_num at hw
    nlinarith [mul_lt_mul_of_pos_right R_gt (weight_pos s (m-1))]
  have hu : R^m = R^(m-1)*R := by rw [←pow_succ,Nat.sub_add_cancel hm]
  rw [hu]
  field_simp
  linarith

lemma weight_simple {s : ℝ} (hs : s ≤ 1) (m : ℕ) : weight s m ≤ (m:ℝ)+8 :=
  rpow_le_self_of_one_le (by linarith [Nat.cast_nonneg (α:=ℝ) m]) hs

lemma penalty_sum : Summable penalty ∧ (∑' j, penalty j) = 1/8 := by
  have h0 := hasSum_geometric_of_lt_one (by norm_num : (0:ℝ)≤1/9) (by norm_num : (1/9:ℝ)<1)
  have hh : HasSum penalty (1/8) := by
    unfold penalty
    simp_rw [pow_succ]
    rw [show (1/8:ℝ)=(1-1/9)⁻¹*(1/9) by norm_num]
    exact h0.mul_right (1/9:ℝ)
  exact ⟨hh.summable,hh.tsum_eq⟩

lemma penalty_pos (j : ℕ) : 0 < penalty j := by unfold penalty; positivity

lemma small_rank (j : ℕ) : 1+(depth j:ℝ)/8 ≤ 3^(j+1) := by
  have h := one_add_mul_le_pow (show (-2:ℝ) ≤ 2 by norm_num) (j+1)
  unfold depth
  push_cast
  norm_num at h
  linarith

lemma weight_delay {s : ℝ} (hs : s ≤ 1) {j m : ℕ} (h : m < 4^(j+1)) (hd : depth j ≤ m) :
    (m+1:ℝ)*weight s m/R^m ≤ penalty j * (weight s (m-depth j)/R^(m-depth j)) := by
  have h1 : (m:ℝ)+1 ≤ 4^(j+1) := by exact_mod_cast h
  have h2 := (weight_shift hs hd).trans (mul_le_mul_of_nonneg_right
    (small_rank j) (weight_pos _ _).le)
  have hr := R_pos
  have hw := weight_pos s m
  have h3 : (4:ℝ)^(j+1)*3^(j+1) ≤ penalty j * R^(depth j) := by
    rw [penalty,depth,pow_mul,←mul_pow,←mul_pow]
    apply pow_le_pow_left₀ (by norm_num)
    have h4 := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤3/2) R_gt.le 16
    linarith
  have hu : R^m = R^(m-depth j)*R^(depth j) := by rw [←pow_add,Nat.sub_add_cancel hd]
  rw [hu]
  have h4 := mul_le_mul h1 h2 hw.le (by positivity)
  rw [←mul_assoc] at h4
  have h5 := h4.trans (mul_le_mul_of_nonneg_right h3 (weight_pos _ _).le)
  field_simp
  linarith

lemma weight_block {s : ℝ} (hs : 0 ≤ s) (hu : s ≤ 1) {j m : ℕ} (h : m < 4^(j+1)) :
    weight s m ≤ 12*((4:ℝ)^s)^j := by
  have hh : (m:ℝ) < 4^(j+1) := by exact_mod_cast h
  have h1 : (1:ℝ) ≤ 4^j := one_le_pow₀ (by norm_num)
  have hv : (m:ℝ)+8 ≤ 12*4^j := by rw [pow_succ] at hh; linarith
  have hl := Real.rpow_le_rpow (by positivity) hv hs
  rw [Real.mul_rpow (by norm_num) (by positivity),← Real.rpow_natCast_mul (by norm_num),
      mul_comm (j:ℝ),Real.rpow_mul_natCast (by norm_num)] at hl
  exact hl.trans (mul_le_mul_of_nonneg_right (rpow_le_self_of_one_le (by norm_num) hu)
    (by positivity))

end Critical
end
end CollatzVisits

end EntropyWeight

section BlockBudgets

/-
# Summable upper bounds for polynomial errors and exceptional bridge blocks
-/
open Finset Real
open scoped Classical
namespace CollatzVisits
noncomputable section
namespace Critical

def price (m : ℕ) := ((m:ℝ)+8)^3 / R^m

def bill (s : ℝ) (j : ℕ) := (121200*18^3*K)*(((j:ℝ)+1)^3 * ((4:ℝ)^s/2)^j)

lemma price_nonneg (m : ℕ) : 0 ≤ price m := by have := R_pos;unfold price;positivity

lemma bill_nonneg (s : ℝ) (j : ℕ) : 0 ≤ bill s j := by have := K_pos;unfold bill;positivity

lemma shifted_cube {r : ℝ} (hr : 0 < r) (hl : r < 1) (m : ℕ) :
    Summable (fun j : ℕ ↦ ((j:ℝ)+m)^3*r^j) := by
  have h := summable_pow_mul_geometric_of_norm_lt_one 3
    (show ‖r‖ < 1 by rwa [Real.norm_eq_abs,abs_of_pos hr])
  apply (((summable_nat_add_iff m).mpr h).div_const (r^m)).congr
  intro j
  rw [Nat.cast_add,pow_add]
  field_simp

lemma price_summable : Summable price := by
  have hr := R_pos
  have h := shifted_cube (r:=R⁻¹) (by positivity) (inv_lt_one_of_one_lt₀ (by linarith [R_gt])) 8
  simp only [inv_pow,←div_eq_mul_inv,Nat.cast_ofNat] at h
  exact h

lemma bill_summable {s : ℝ} (hs : s < 1/2) : Summable (bill s) := by
  have h1 := Real.rpow_lt_rpow_of_exponent_lt (show (1:ℝ)<4 by norm_num) hs
  rw [←Real.sqrt_eq_rpow,show Real.sqrt 4=2 by norm_num] at h1
  have hh := (shifted_cube (r:=(4:ℝ)^s/2) (by positivity) (by linarith) 1).mul_left
    (121200*18^3*K)
  simp only [Nat.cast_one] at hh
  exact hh

theorem bill_bound {s : ℝ} (hs : 0 ≤ s) (hu : s ≤ 1) (j m : ℕ) (hm : m ≤ 4^(j+1)) :
    ∑ i ∈ Ico (4^j) m, weight s i * bridgeMass (↑(depth j)+1) i ≤ bill s j := by
  have hd : 3 ≤ (depth j:ℝ)+1 := by unfold depth;push_cast;linarith [Nat.cast_nonneg (α:=ℝ) j]
  have hk := K_pos
  calc
    _ ≤ ∑ i ∈ Ico (4^j) m, 12*((4:ℝ)^s)^j * bridgeMass (↑(depth j)+1) i := by
      apply sum_le_sum
      intro i hi
      exact mul_le_mul_of_nonneg_right (weight_block hs hu ((mem_Ico.mp hi).2.trans_le hm))
        (bridgeMass_nonneg _ _)
    _ ≤ 12*((4:ℝ)^s)^j * (10100*K*((depth j:ℝ)+1+1)^3 / (↑(2^j:ℕ):ℝ)) := by
      rw [←mul_sum,show (4:ℕ)^j = (2^j)^2 by rw [←pow_mul,mul_comm,pow_mul];rfl]
      exact mul_le_mul_of_nonneg_left (bridge_block hd (by positivity) _) (by positivity)
    _ ≤ 12*((4:ℝ)^s)^j * (10100*K*(18*((j:ℝ)+1))^3 / (↑(2^j:ℕ):ℝ)) := by
      gcongr
      unfold depth
      push_cast
      linarith [Nat.cast_nonneg (α:=ℝ) j]
    _ = _ := by
      unfold bill
      push_cast
      rw [div_pow]
      ring

end Critical
end
end CollatzVisits

end BlockBudgets

section Absorb

/-
# A finite-sum absorption estimate on blocks of powers of four
-/
open Finset Real
open scoped Classical
namespace CollatzVisits
noncomputable section
namespace Critical

lemma lag_sum {f : ℕ → ℝ} (hf : ∀ i, 0 ≤ f i) (h0 : f 0 = 0) (n d : ℕ) :
    ∑ i ∈ range n, f (i-d) ≤ ∑ i ∈ range n, f i := by
  induction d with
  | zero => simp
  | succ d ih =>
    apply le_trans _ ih
    cases n with
    | zero => simp
    | succ n =>
      rw [sum_range_succ',sum_range_succ]
      simp only [Nat.succ_sub_succ_eq_sub,Nat.zero_sub,h0,add_zero]
      exact le_add_of_nonneg_right (hf _)

lemma bounded_blocks {u b : ℕ → ℝ} (hu : u 0=0) (hb : ∀ j, 0 ≤ b j)
    {N : ℕ} (h : ∀ j, ∀ m ≤ 4^(j+1), m ≤ N → ∑ i ∈ Ico (4^j) m, u i ≤ b j)
    (k : ℕ) : ∑ i ∈ range (min N (4^k)), u i ≤ ∑ j ∈ range k, b j := by
  induction k with
  | zero => cases N with
    | zero => simp
    | succ n => simp [hu]
  | succ k ih =>
    rw [sum_range_succ]
    by_cases hh : N ≤ 4^k
    · have hh' := hh.trans (Nat.pow_le_pow_right (by decide : 0<4) (Nat.le_succ _))
      rw [min_eq_left hh] at ih
      rw [min_eq_left hh']
      exact ih.trans (le_add_of_nonneg_right (hb _))
    have h1 : 4^k ≤ min N (4^(k+1)) := le_min (by omega)
      (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))
    rw [min_eq_right (le_of_not_ge hh)] at ih
    rw [←sum_range_add_sum_Ico _ h1]
    exact add_le_add ih (h _ _ (min_le_right _ _) (min_le_left _ _))

lemma finite_absorb {u w b e r : ℕ → ℝ} {N : ℕ}
    (hu : ∀ i, 0 ≤ u i) (hu0 : u 0=0) (hw0 : w 0=0)
    (hb : ∀ i, 0 ≤ b i) (he : ∀ i, 0 ≤ e i) (hr : ∀ i, 0 ≤ r i)
    (hbs : Summable b) (hes : Summable e) (hrs : Summable r)
    (hrt : (∑' j, r j) ≤ 1/8)
    (hstep : ∀ i, u i ≤ 3/4*u (i-1) + e i + w i)
    (hblock : ∀ j, ∀ m ≤ 4^(j+1), m ≤ N →
      ∑ i ∈ Ico (4^j) m, w i ≤ r j*(∑ i ∈ range N, u i)+b j) :
    ∑ i ∈ range N, u i ≤ 8*((∑' i, e i)+(∑' i, b i)) := by
  let S := ∑ i ∈ range N, u i
  have hs : 0 ≤ S := sum_nonneg fun i _ ↦ hu i
  let c := fun j ↦ r j*S+b j
  have hc (j : ℕ) : 0 ≤ c j := add_nonneg (mul_nonneg (hr _) hs) (hb _)
  have hh := bounded_blocks (b:=c) hw0 hc hblock N
  have hn : N ≤ 4^N := Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by decide) _)
  rw [min_eq_left hn] at hh
  have hc' : (∑ j ∈ range N, c j) ≤ (1/8)*S+∑' j, b j := by
    have hb' := hbs.sum_le_tsum (range N) (fun i _ ↦ hb i)
    have hr' := (hrs.sum_le_tsum (range N) (fun i _ ↦ hr i)).trans hrt
    unfold c
    rw [sum_add_distrib,←sum_mul]
    exact add_le_add (mul_le_mul_of_nonneg_right hr' hs) hb'
  have ht := sum_le_sum (s:=range N) (fun i _ ↦ hstep i)
  rw [sum_add_distrib,sum_add_distrib,←mul_sum] at ht
  have he' := hes.sum_le_tsum (range N) (fun i _ ↦ he i)
  have hv := hh.trans hc'
  unfold S at hv
  linarith [lag_sum hu hu0 N 1]

end Critical
end
end CollatzVisits

end Absorb

section WeightedPath

/-
# Summability of critical weighted visit counts
-/
open Finset Real
open scoped Classical
namespace CollatzVisits
noncomputable section
namespace Critical

def net (x m : ℕ) := if m=0 then 0 else number x m

def costAt (s : ℝ) (x m : ℕ) := weight s m / R^m * net x m

def excess (s : ℝ) (x m : ℕ) :=
  max 0 (costAt s x m - (3/4*costAt s x (m-1)+price m))

lemma net_nonneg (x m : ℕ) : 0 ≤ net x m := by
  unfold net
  split
  · exact le_rfl
  exact number_nonneg _ _

lemma net_le (x m : ℕ) : net x m ≤ number x m := by
  unfold net
  split
  · exact number_nonneg _ _
  exact le_rfl

lemma number_le (x m : ℕ) : number x m ≤ net x m + 1 := by
  unfold net
  split <;> rename_i h
  · simpa [h] using number_cap x 0
  linarith

lemma net_charge (x m d : ℕ) :
    net x m ≤ net x (m-1) + (m+1:ℝ)*net x (m-d) +
      (m+8:ℝ)^2 + (bridges ((d:ℝ)+1) m).card := by
  apply (net_le x m).trans
  change number x m ≤ _ + (↑(useful m d).card:ℝ)
  have hm : (0:ℝ) ≤ m := by positivity
  linarith [charge x m d,number_le x (m-1),
    mul_le_mul_of_nonneg_left (number_le x (m-d)) (by positivity : 0≤(m:ℝ)+1)]

lemma cost_pos (s : ℝ) (x m : ℕ) : 0 ≤ costAt s x m :=
  mul_nonneg (div_nonneg (weight_pos s m).le (pow_nonneg R_pos.le _)) (net_nonneg _ _)

lemma cost_zero (s : ℝ) (x : ℕ) : costAt s x 0 = 0 := by simp [costAt,net]

lemma edge_bound {s : ℝ} (hs : s ≤ 1) (x : ℕ) {m : ℕ} (hm : 0 < m) :
    weight s m / R^m * net x (m-1) ≤ 3/4*costAt s x (m-1) := by
  rw [costAt,←mul_assoc]
  exact mul_le_mul_of_nonneg_right (weight_previous hs hm) (net_nonneg _ _)

lemma delay_bound {s : ℝ} (hs : s ≤ 1) (x : ℕ) {m j : ℕ} (h : m < 4^(j+1)) :
    weight s m / R^m * ((m+1:ℝ)*net x (m-depth j)) ≤
      penalty j * costAt s x (m-depth j) := by
  by_cases hd : depth j ≤ m
  · apply le_trans _ (le_of_eq (show penalty j * (weight s (m-depth j)/R^(m-depth j)) *
        net x (m-depth j) = penalty j * costAt s x (m-depth j) by rw [costAt,mul_assoc]))
    apply le_trans _ (mul_le_mul_of_nonneg_right (weight_delay hs h hd) (net_nonneg _ _))
    exact le_of_eq (by ring)
  simp [costAt,net,Nat.sub_eq_zero_of_le (le_of_not_ge hd)]

lemma price_bound {s : ℝ} (hs : s ≤ 1) (m : ℕ) :
    weight s m / R^m * ((m:ℝ)+8)^2 ≤ price m := by
  have hr := R_pos
  unfold price
  calc
    _ ≤ ((m:ℝ)+8)/R^m * ((m:ℝ)+8)^2 :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
        (weight_simple hs m) (by positivity)) (sq_nonneg _)
    _ = _ := by ring

lemma excess_zero (s : ℝ) (x : ℕ) : excess s x 0 = 0 := by
  rw [excess,cost_zero]
  exact max_eq_left (by linarith [price_nonneg 0])

lemma excess_bound {s : ℝ} (hs : s ≤ 1) (x : ℕ) {m j : ℕ} (h : m < 4^(j+1)) :
    excess s x m ≤ penalty j * costAt s x (m-depth j) +
      weight s m * bridgeMass ((depth j:ℝ)+1) m := by
  have hn := add_nonneg (mul_nonneg (penalty_pos j).le (cost_pos s x (m-depth j)))
    (mul_nonneg (weight_pos s m).le (bridgeMass_nonneg ((depth j:ℝ)+1) m))
  by_cases hm : m=0
  · rw [hm,excess_zero];rwa [hm] at hn
  apply max_le hn
  have hp := div_nonneg (weight_pos s m).le (pow_nonneg R_pos.le m)
  have hh := mul_le_mul_of_nonneg_left (net_charge x m (depth j)) hp
  rw [mul_add,mul_add,mul_add,←costAt] at hh
  apply sub_le_iff_le_add.mpr
  have he : weight s m / R^m * (bridges ((depth j:ℝ)+1) m).card =
      weight s m * bridgeMass ((depth j:ℝ)+1) m := by unfold bridgeMass;ring
  linarith [edge_bound hs x (show 0 < m by omega),delay_bound hs x h,price_bound hs m]

lemma excess_block {s : ℝ} (hs : 0 ≤ s) (hu : s ≤ 1) (x N j m : ℕ)
    (hm : m ≤ 4^(j+1)) (hn : m ≤ N) :
    ∑ i ∈ Ico (4^j) m, excess s x i ≤
      penalty j * (∑ i ∈ range N, costAt s x i) + bill s j := by
  apply le_trans (sum_le_sum (s:=Ico (4^j) m)
    (fun i hi ↦ excess_bound hu x ((mem_Ico.mp hi).2.trans_le hm)))
  rw [sum_add_distrib,←mul_sum]
  apply add_le_add _ (bill_bound hs hu j m hm)
  apply mul_le_mul_of_nonneg_left _ (penalty_pos _).le
  apply le_trans _ (lag_sum (cost_pos s x) (cost_zero s x) N (depth j))
  exact sum_le_sum_of_subset_of_nonneg
    (fun _ hi ↦ mem_range.mpr ((mem_Ico.mp hi).2.trans_le hn))
    (fun _ _ _ ↦ cost_pos _ _ _)

def budget (s : ℝ) := 8*((∑' i, price i)+(∑' i, bill s i))

theorem critical_budget {s : ℝ} (hs : 0 ≤ s) (hu : s < 1/2) (x N : ℕ) :
    ∑ i ∈ range N, costAt s x i ≤ budget s := by
  apply finite_absorb (cost_pos s x) (cost_zero _ _) (excess_zero s x)
    (bill_nonneg s) price_nonneg (fun _ ↦ (penalty_pos _).le)
    (bill_summable hu) price_summable penalty_sum.1 penalty_sum.2.le
    _ (excess_block hs (by linarith) x N)
  intro i
  rw [add_comm,←sub_le_iff_le_add]
  exact le_max_right _ _

theorem critical_summable {s : ℝ} (hs : 0 ≤ s) (hu : s < 1/2) (x : ℕ) :
    Summable (costAt s x) :=
  summable_of_sum_range_le (cost_pos _ _) (critical_budget hs hu x)

end Critical
end
end CollatzVisits

end WeightedPath

section CriticalTail

/-
# Endpoint power sums, with a logarithmic improvement

The reciprocal entropy power times any nonnegative logarithmic power
below one half is uniformly summable over distinct states of a single
ordinary or shortcut orbit. No assumption about an eventual cycle
or the size of the initial value enters the bound.
-/
open Finset Real Filter CollatzConjecture
open scoped Classical Topology
namespace CollatzVisits
noncomputable section
namespace Critical

def toll (s : ℝ) (y : ℕ) := (1+log (y:ℝ))^s / (y:ℝ)^exponent

def band (y : ℕ) := Nat.log 2 y + 1

lemma exponent_pos : 0 < exponent :=
  div_pos (log_pos (by linarith [R_gt])) (log_pos (by norm_num))

lemma toll_nonneg (s : ℝ) (y : ℕ) : 0 ≤ toll s y := by
  have hl : 0 ≤ log (y:ℝ) := by
    by_cases hy : y=0
    · simp [hy]
    exact log_nonneg (by exact_mod_cast (show 1 ≤ y by omega))
  unfold toll
  positivity

lemma band_upper (y : ℕ) : y < 2^(band y) := Nat.lt_pow_succ_log_self (by decide) _

lemma toll_bound {s : ℝ} (hs : 0 ≤ s) (y : ℕ) :
    toll s y ≤ R * (weight s (band y) / R^(band y)) := by
  have hr := R_pos
  have hw := weight_pos s (band y)
  by_cases hy : y=0
  · rw [toll,hy,Nat.cast_zero,Real.zero_rpow exponent_pos.ne',div_zero]
    subst y
    positivity
  have h0 : 0 < (y:ℝ) := by exact_mod_cast (show 0 < y by omega)
  have h1 : (1:ℝ) ≤ y := by exact_mod_cast (show 1 ≤ y by omega)
  have hu := log_le_log h0 (show (y:ℝ) ≤ 2^(band y) by exact_mod_cast (band_upper y).le)
  rw [log_pow] at hu
  have hv : 1+log (y:ℝ) ≤ band y+8 := by
    have h2 := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
    nlinarith [mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α:=ℝ) (band y))]
  have hlo : (2:ℝ)^(Nat.log 2 y) ≤ y := by exact_mod_cast Nat.pow_log_le_self 2 hy
  have hd : R^(Nat.log 2 y) ≤ (y:ℝ)^exponent := by
    rw [←entropy_power,←Real.rpow_mul_natCast (by norm_num),mul_comm,
      Real.rpow_natCast_mul (by norm_num)]
    exact Real.rpow_le_rpow (by positivity) hlo exponent_pos.le
  calc
    toll s y ≤ weight s (band y)/R^(Nat.log 2 y) :=
      div_le_div₀ hw.le (Real.rpow_le_rpow (add_nonneg zero_le_one (log_nonneg h1)) hv hs)
        (pow_pos hr _) hd
    _ = R * (weight s (band y) / R^(band y)) := by
      rw [band,pow_succ]
      field_simp

def linked (x y : ℕ) :=
  (∃ t, T^[t] x = y) ∨ (∃ t, 3*T^[t] x+1 = y)

lemma linked_ordinary {x y : ℕ} (h : ∃ t, collatzStep^[t] x = y) : linked x y := by
  obtain ⟨t,rfl⟩ := h
  obtain ⟨j,hj|⟨_,hj⟩⟩ := ordinary_decomposition x t
  · exact Or.inl ⟨j,hj.symm⟩
  exact Or.inr ⟨j,hj.symm⟩

lemma band_number {x : ℕ} {S : Finset ℕ} (h : ∀ y ∈ S, linked x y)
    (m : ℕ) : ((S.filter fun y ↦ band y=m).card:ℝ) ≤ 2*net x m := by
  by_cases hm : m=0
  · simp [hm,band,net]
  let V := visits x (2^m)
  have hh : (S.filter fun y ↦ band y=m) ⊆ V ∪ V.image (fun z ↦ 3*z+1) := by
    intro y hy
    obtain ⟨hs,hb⟩ := mem_filter.mp hy
    have hu : y < 2^m := hb ▸ band_upper y
    rcases h y hs with ⟨t,ht⟩|⟨t,ht⟩
    · exact mem_union_left _ (mem_visits.mpr ⟨hu,t,ht⟩)
    exact mem_union_right _ (mem_image.mpr ⟨T^[t] x,
      mem_visits.mpr ⟨by omega,t,rfl⟩,ht⟩)
  have hv := (card_le_card hh).trans
    ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))
  rw [←two_mul] at hv
  rw [net,if_neg hm,number]
  exact_mod_cast hv

lemma band_cost {s : ℝ} (hs : 0 ≤ s) {x : ℕ} {S : Finset ℕ}
    (h : ∀ y ∈ S, linked x y) (m : ℕ) :
    ∑ y ∈ S.filter (fun y ↦ band y=m), toll s y ≤ 2*R*costAt s x m := by
  have hr := R_pos
  have hw := weight_pos s m
  apply le_trans (sum_le_card_nsmul _ _ (R*(weight s m / R^m)) (fun y hy ↦ by
    simpa only [(mem_filter.mp hy).2] using toll_bound hs y))
  rw [nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right (band_number h m) (by positivity)).trans_eq
    (by unfold costAt;ring)

theorem uniform_toll {s : ℝ} (hs : 0 ≤ s) (hu : s < 1/2) {x : ℕ} {S : Finset ℕ}
    (h : ∀ y ∈ S, linked x y) : ∑ y ∈ S, toll s y ≤ 2*R*budget s := by
  have hr := R_pos
  have hf : ∀ y ∈ S, band y ∈ range (S.sup band+1) :=
    fun _ hy ↦ mem_range.mpr (Nat.lt_succ_of_le (le_sup (f:=band) hy))
  rw [←sum_fiberwise_of_maps_to hf]
  apply le_trans (sum_le_sum (fun i _ ↦ band_cost hs h i))
  rw [←mul_sum]
  exact mul_le_mul_of_nonneg_left (critical_budget hs hu _ _) (by positivity)

lemma simple_toll {s : ℝ} (hs : 0 ≤ s) (hu : s < 1/2) {x : ℕ} {f : ℕ → ℕ}
    (hf : ∀ i, linked x (f i)) (hinj : Function.Injective f) :
    Summable (fun i ↦ toll s (f i)) := by
  apply summable_of_sum_le (c:=2*R*budget s) (fun i ↦ toll_nonneg _ _)
  intro A
  rw [←sum_image hinj.injOn]
  apply uniform_toll hs hu (x:=x)
  intro y hy
  obtain ⟨i,_,rfl⟩ := mem_image.mp hy
  exact hf i

theorem shortcut_critical {s : ℝ} (hs : 0 ≤ s) (hu : s < 1/2) {x : ℕ}
    (h : Function.Injective (fun i : ℕ ↦ T^[i] x)) :
    Summable (fun i ↦ (1+log (T^[i] x:ℝ))^s / (T^[i] x:ℝ)^exponent) :=
  simple_toll hs hu (x:=x) (fun i ↦ Or.inl ⟨i,rfl⟩) h

theorem ordinary_critical {s : ℝ} (hs : 0 ≤ s) (hu : s < 1/2) {x : ℕ}
    (h : Function.Injective (fun i : ℕ ↦ collatzStep^[i] x)) :
    Summable (fun i ↦ (1+log (collatzStep^[i] x:ℝ))^s / (collatzStep^[i] x:ℝ)^exponent) :=
  simple_toll hs hu (x:=x) (fun i ↦ linked_ordinary ⟨i,rfl⟩) h

end Critical
end
end CollatzVisits

end CriticalTail
