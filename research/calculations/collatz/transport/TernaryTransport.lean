import TernarySpectrum
import LogLaw
import MergeBarrier
import GainAsymptotics
import EscapeTests

/-! Odd-orbit mass transport, unconditional convergence and finite rational criteria for boundedness. -/

section PointLaw

/-
# Ternary probability transfer on positive integer representatives
-/
open Filter Finset Real
open scoped Classical Topology
namespace CollatzVisits
noncomputable section
namespace Scales

def pointProb (k y : ℕ) := cellMass k (y % 3^k)

def amplification (k y : ℕ) := (3:ℝ)^k * pointProb k y

def score (k y : ℕ) := amplification k y / (y:ℝ)^2

def retain (x : ℕ) := (3*(x:ℝ)/(3*x+1))^2

lemma point_bds (k y : ℕ) : 0 ≤ pointProb k y ∧ pointProb k y ≤ 1 :=
  law_probability (cylinder_tri _ _)

lemma point_prob_mod (k y : ℕ) : pointProb k y = law (fun n ↦ n%3^k=y%3^k) := by
  unfold pointProb cellMass cylinder
  simp

lemma half_acts (k a y : ℕ) : half k a ≡ y [MOD 3^k] ↔ a ≡ 2*y [MOD 3^k] := by
  have h : 2 * half k a ≡ a [MOD 3^k] := by
    rw [half]
    have ho : Odd (3^k) := (by decide : Odd 3).pow
    rw [Nat.odd_iff] at ho
    split <;> rename_i h <;> rw [Nat.even_iff] at h
    · rw [show 2*(a/2)=a by omega]
    rw [show 2*((a+3^k)/2)=a+3^k by omega,Nat.ModEq,Nat.add_mod_right]
  exact ⟨fun he ↦ h.symm.trans (he.mul_left 2), fun he ↦
    Nat.ModEq.cancel_left_of_coprime (Nat.Coprime.pow_left k (by decide : Nat.Coprime 3 2))
      (h.trans he)⟩

lemma ternary_raise (k a y : ℕ) (hy : y%3=2) :
    3*a+1 ≡ 2*y [MOD 3^(k+1)] ↔ a ≡ 2*y/3 [MOD 3^k] := by
  have he : 2*y = 3*(2*y/3) + 1 := by omega
  conv_lhs => rw [he,pow_succ']
  constructor
  · intro h
    have hh := Nat.ModEq.add_right_cancel' 1 h
    rw [Nat.ModEq,Nat.mul_mod_mul_left,Nat.mul_mod_mul_left] at hh
    exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3) hh
  exact fun h ↦ (h.mul_left' 3).add_right _

lemma ternary_vanish (k a y : ℕ) (hy : y%3≠2) :
    ¬ 3*a+1 ≡ 2*y [MOD 3^(k+1)] := by
  intro h
  have h3 := Nat.ModEq.of_dvd (show 3 ∣ 3^(k+1) by rw [pow_succ]; exact dvd_mul_left _ _) h
  rw [Nat.ModEq] at h3
  omega

theorem point_recursion (k y : ℕ) :
    pointProb (k+1) y = pointProb (k+1) (2*y)/4 +
      if y%3=2 then 3 * pointProb k (2*y/3)/4 else 0 := by
  let P := fun n : ℕ ↦ n%3^(k+1) = y%3^(k+1)
  have hp : Tri (k+1) P := by intro n; simp [P]
  have hv : halve (k+1) P = fun n ↦ n%3^(k+1) = (2*y)%3^(k+1) :=
    funext fun n ↦ propext (half_acts _ n y)
  have h := law_recursion hp
  rw [hv,←point_prob_mod (k+1) (2*y)] at h
  rw [point_prob_mod]
  split <;> rename_i hy
  · have hu : raise (k+1) P = fun n ↦ n%3^k = (2*y/3)%3^k :=
      funext fun n ↦ propext ((half_acts _ (3*n+1) y).trans (ternary_raise _ n y hy))
    rw [hu,←point_prob_mod k (2*y/3)] at h
    exact h
  have hu : raise (k+1) P = fun _ ↦ False :=
    funext fun n ↦ propext ((half_acts _ (3*n+1) y).trans (iff_false_intro (ternary_vanish _ n y hy)))
  rw [hu,law_zero] at h
  simpa only [mul_zero,zero_div] using h

lemma point_base (y : ℕ) : pointProb 0 y = 1 := by
  simp [point_prob_mod,Nat.mod_one,law_one]

lemma amplification_base (y : ℕ) : amplification 0 y = 1 := by simp [amplification,point_base]

lemma score_base (y : ℕ) : score 0 y = 1/(y:ℝ)^2 := by simp [score,amplification_base]

lemma amplification_nonneg (k y : ℕ) : 0 ≤ amplification k y :=
  mul_nonneg (by positivity) (point_bds k y).1

lemma score_nonneg (k y : ℕ) : 0 ≤ score k y := div_nonneg (amplification_nonneg _ _) (sq_nonneg _)

lemma score_le (k y : ℕ) : score k y ≤ 3^k/(y:ℝ)^2 :=
  div_le_div_of_nonneg_right (mul_le_of_le_one_right (by positivity) (point_bds _ _).2) (sq_nonneg _)

lemma amplification_step (k y : ℕ) :
    amplification (k+1) y = amplification (k+1) (2*y)/4 +
      if y%3=2 then 9 * amplification k (2*y/3)/4 else 0 := by
  unfold amplification
  rw [point_recursion,pow_succ]
  split <;> ring

theorem score_recursion (k y : ℕ) :
    score (k+1) y = score (k+1) (2*y) +
      if y%3=2 then retain (2*y/3)*score k (2*y/3) else 0 := by
  unfold score
  rw [amplification_step,add_div]
  have he : amplification (k+1) (2*y)/4 / (y:ℝ)^2 =
      amplification (k+1) (2*y)/(↑(2*y:ℕ):ℝ)^2 := by push_cast; rw [mul_pow]; norm_num; ring
  rw [he]
  split
  · rename_i hy
    have hz : 0 < 2*y/3 := by omega
    have h : 3*((2*y/3:ℕ):ℝ)+1=2*(y:ℝ) := by exact_mod_cast (show 3*(2*y/3)+1=2*y by omega)
    have hy0 : 0 < y := by omega
    rw [retain,h]
    field_simp
    ring
  rw [zero_div]

end Scales
end
end CollatzVisits

end PointLaw

section Ticket

/-
# Positive trajectories, indexed by odd departures
-/
open Filter Finset Real
open scoped Classical Topology
namespace CollatzVisits
noncomputable section
namespace Scales

def arrives (k x y : ℕ) := ∃ t, odds t x = k ∧ T^[t] x = y

lemma odds_mono_path (x : ℕ) : Monotone (fun t ↦ odds t x) := by
  apply monotone_nat_of_le_succ
  intro t
  rw [odds_last]
  exact Nat.le_add_right _ _

lemma same_odds_drop {x s t : ℕ} (hs : s ≤ t) (ho : odds s x = odds t x) :
    T^[t] x ≤ T^[s] x := by
  induction t,hs using Nat.le_induction with
  | base => rfl
  | succ t hst ih =>
    have h := odds_mono_path x hst
    change odds s x ≤ odds t x at h
    rw [odds_last] at ho
    split at ho <;> rename_i he
    · specialize ih (by omega)
      rw [Function.iterate_succ_apply']
      have := peel_even he
      omega
    omega

lemma arrive_after {x y k : ℕ} (h : arrives k x y) :
    arrives (k + if Even y then 0 else 1) x (T y) := by
  obtain ⟨t,ht,rfl⟩ := h
  exact ⟨t+1,by rw [odds_last,ht],Function.iterate_succ_apply' _ _ _⟩

lemma arrives_cat {x y z k l : ℕ} (h : arrives k x y) (h' : arrives l y z) :
    arrives (k+l) x z := by
  obtain ⟨s,hs,rfl⟩ := h
  obtain ⟨t,ht,rfl⟩ := h'
  exact ⟨s+t,by rw [odds_cat,hs,ht],by rw [add_comm,Function.iterate_add_apply]⟩

lemma odd_first {x : ℕ} (hx : 0<x) : ∃ y, arrives 0 x y ∧ ¬ Even y := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_cases he : Even x
    · obtain ⟨y,hy,ho⟩ := ih (T x) (by have := peel_even he; omega) (T_pos hx)
      have hn : arrives 0 x (T x) := ⟨1,by rw [odds_succ,if_pos he,odds_zero],rfl⟩
      exact ⟨y,arrives_cat hn hy,ho⟩
    exact ⟨x,⟨0,odds_zero x,rfl⟩,he⟩

lemma odd_arrives (k : ℕ) {x : ℕ} (hx : 0<x) : ∃ y, arrives k x y ∧ ¬ Even y := by
  induction k with
  | zero => exact odd_first hx
  | succ k ih =>
    obtain ⟨y,hy,ho⟩ := ih
    have ht := arrive_after hy
    rw [if_neg ho] at ht
    have hpos : 0 < y := by rw [Nat.even_iff] at ho; omega
    obtain ⟨z,hz,ho'⟩ := odd_first (T_pos hpos)
    exact ⟨z,arrives_cat (k:=k+1) (l:=0) ht hz,ho'⟩

lemma odds_after_odd {x s t : ℕ} (hs : s < t) (ho : ¬Even (T^[s] x)) :
    odds s x < odds t x := by
  have h : odds (s+1) x ≤ odds t x := odds_mono_path x hs
  rw [odds_last,if_neg ho] at h
  exact h

lemma unique_odd_arrival {k x y z : ℕ} (hy : arrives k x y) (ho : ¬Even y)
    (hz : arrives k x z) (ho' : ¬Even z) : y = z := by
  obtain ⟨s,hs,rfl⟩ := hy
  obtain ⟨t,ht,rfl⟩ := hz
  rcases lt_trichotomy s t with h|rfl|h
  · have := odds_after_odd h ho; omega
  · rfl
  have := odds_after_odd h ho'; omega

def oddState (k x : ℕ) := if hx : 0<x then (odd_arrives k hx).choose else 0

lemma oddState_spec (k : ℕ) {x : ℕ} (hx : 0<x) :
    arrives k x (oddState k x) ∧ ¬Even (oddState k x) := by
  rw [oddState,dif_pos hx]
  exact (odd_arrives k hx).choose_spec

lemma oddState_eq {k x y : ℕ} (hx : 0<x) (hy : arrives k x y) (ho : ¬Even y) :
    oddState k x = y :=
  unique_odd_arrival (oddState_spec _ hx).1 (oddState_spec _ hx).2 hy ho

lemma arrives_even {k x y : ℕ} (h : arrives k x (2*y)) : arrives k x y := by
  have ha := arrive_after h
  have he : Even (2*y) := even_two_mul y
  have ht : T (2*y) = y := by have := peel_even he; omega
  rwa [if_pos he,ht,add_zero] at ha

lemma arrives_odd {k x y : ℕ} (hy : y%3=2) (h : arrives k x (2*y/3)) :
    arrives (k+1) x y := by
  have ha := arrive_after h
  have ho : ¬Even (2*y/3) := by rw [Nat.even_iff]; omega
  have ht : T (2*y/3) = y := by have := peel_odd ho; omega
  rwa [if_neg ho,ht] at ha

lemma arrivals_split {k x y : ℕ} (h : arrives (k+1) x y) :
    arrives (k+1) x (2*y) ∨ y%3=2 ∧ arrives k x (2*y/3) := by
  obtain ⟨t,ht,rfl⟩ := h
  cases t with
  | zero => rw [odds_zero] at ht; omega
  | succ t =>
    rw [Function.iterate_succ_apply']
    rw [odds_last] at ht
    split at ht <;> rename_i he
    · exact Or.inl ⟨t,ht,(peel_even he).symm⟩
    have := peel_odd he
    exact Or.inr ⟨by omega,t,by omega,by omega⟩

lemma arrivals_disjoint {k x y : ℕ} (he : arrives (k+1) x (2*y)) (hy : y%3=2) :
    ¬arrives k x (2*y/3) := by
  rintro ⟨s,hs,hs'⟩
  obtain ⟨t,ht,ht'⟩ := he
  have hst : s < t := by
    by_contra! hv
    have hu : odds t x ≤ odds s x := odds_mono_path x hv
    omega
  have ho : ¬Even (T^[s] x) := by rw [hs',Nat.even_iff];omega
  have hh : T^[s+1] x = y := by
    rw [Function.iterate_succ_apply']
    have := peel_odd ho
    omega
  have hf := same_odds_drop (x:=x) (s:=s+1) (t:=t) hst
    (by rw [odds_last,if_neg ho,hs,ht])
  omega

end Scales
end
end CollatzVisits

end Ticket

section Routing

/-
# Inverse square mass transfer along the odd orbit
-/
open Filter Finset Real
open scoped Classical Topology
namespace CollatzVisits
noncomputable section
namespace Scales

def credit (k x : ℕ) := if Even x then (0:ℝ)
  else (∏ i ∈ range k, retain (oddState i x))/(x:ℝ)^2

def routed (k y x : ℕ) := if arrives k x y then credit k x else 0

def totalAt (k y : ℕ) := ∑' x, routed k y x

def survival (k : ℕ) := ∑' x, credit k x

lemma retain_nonneg (x : ℕ) : 0 ≤ retain x := sq_nonneg _

lemma retain_mono : Monotone retain := by
  intro x y h
  unfold retain
  apply pow_le_pow_left₀ (by positivity)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hh : (x:ℝ) ≤ y := by exact_mod_cast h
  nlinarith

lemma retain_lt (x : ℕ) : retain x < 1 := by
  have h : 3*(x:ℝ)/(3*x+1) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  exact pow_lt_one₀ (by positivity) h (by decide : 2≠0)

lemma credit_succ (k x : ℕ) : credit (k+1) x = retain (oddState k x)*credit k x := by
  unfold credit
  rw [prod_range_succ]
  split <;> ring

lemma credit_nonneg (k x : ℕ) : 0 ≤ credit k x := by
  unfold credit
  split
  · exact le_rfl
  exact div_nonneg (prod_nonneg fun _ _ ↦ retain_nonneg _) (sq_nonneg _)

lemma credit_anti (x : ℕ) : Antitone (fun k ↦ credit k x) := by
  apply antitone_nat_of_succ_le
  intro k
  rw [credit_succ]
  exact mul_le_of_le_one_left (credit_nonneg _ _) (retain_lt _).le

lemma credit_bound (k x : ℕ) : credit k x ≤ 1/(x:ℝ)^2 := by
  apply (credit_anti x (Nat.zero_le k)).trans
  unfold credit
  split
  · positivity
  simp

lemma routed_nonneg (k y x : ℕ) : 0 ≤ routed k y x := by
  unfold routed
  split
  · exact credit_nonneg _ _
  exact le_rfl

lemma routed_le (k y x : ℕ) : routed k y x ≤ credit k x := by
  unfold routed
  split
  · exact le_rfl
  exact credit_nonneg _ _

lemma credit_summable (k : ℕ) : Summable (credit k) :=
  Summable.of_nonneg_of_le (credit_nonneg k) (credit_bound k)
    (Real.summable_one_div_nat_pow.mpr (by decide : 1<2))

lemma routed_summable (k y : ℕ) : Summable (routed k y) :=
  Summable.of_nonneg_of_le (routed_nonneg k y) (routed_le k y) (credit_summable k)

lemma totalAt_nonneg (k y : ℕ) : 0 ≤ totalAt k y := tsum_nonneg (routed_nonneg _ _)

lemma totalAt_le (k y : ℕ) : totalAt k y ≤ survival k :=
  (routed_summable _ _).tsum_le_tsum (routed_le _ _) (credit_summable k)

lemma routed_affine (k y x : ℕ) (hy : y%3=2) :
    routed (k+1) y x = routed (k+1) (2*y) x + retain (2*y/3)*routed k (2*y/3) x := by
  by_cases hx : Even x
  · simp [routed,credit,hx]
  have hx0 : 0<x := by rw [Nat.even_iff] at hx;omega
  by_cases he : arrives (k+1) x (2*y)
  · simp [routed,he,arrives_even he,arrivals_disjoint he hy]
  have hh : arrives (k+1) x y ↔ arrives k x (2*y/3) :=
    ⟨fun h ↦ ((arrivals_split h).resolve_left he).2,arrives_odd hy⟩
  by_cases ho : arrives k x (2*y/3)
  · have hf := oddState_eq hx0 ho (by rw [Nat.even_iff];omega)
    simp [routed,he,hh,ho,credit_succ,hf]
  simp [routed,he,hh,ho]

lemma routed_double (k y x : ℕ) (hy : y%3≠2) :
    routed (k+1) y x = routed (k+1) (2*y) x := by
  have hh : arrives (k+1) x y ↔ arrives (k+1) x (2*y) :=
    ⟨fun h ↦ (arrivals_split h).resolve_right (fun p ↦ hy p.1),arrives_even⟩
  simp [routed,hh]

lemma totalAt_recursion (k y : ℕ) :
    totalAt (k+1) y = totalAt (k+1) (2*y) +
      if y%3=2 then retain (2*y/3)*totalAt k (2*y/3) else 0 := by
  unfold totalAt
  split <;> rename_i hy
  · simp_rw [fun x ↦ routed_affine k y x hy]
    rw [Summable.tsum_add (routed_summable _ _)
      ((routed_summable k (2*y/3)).mul_left _),tsum_mul_left]
  simp_rw [fun x ↦ routed_double k y x hy,add_zero]

lemma totalAt_zero {y : ℕ} (hy : ¬Even y) :
    totalAt 0 y = score 0 y := by
  unfold totalAt
  rw [tsum_eq_single y,score_base]
  · have h : arrives 0 y y := ⟨0,odds_zero _,rfl⟩
    simp [routed,h,credit,hy]
  intro x hx
  by_cases he : Even x
  · simp [routed,credit,he]
  have hh : ¬arrives 0 x y := by
    rintro ⟨t,ht,rfl⟩
    cases t with
    | zero => exact hx rfl
    | succ t => rw [odds_succ,if_neg he] at ht;omega
  simp [routed,hh]

end Scales
end
end CollatzVisits

end Routing

section Representation

/-
# Exact representation of ternary probabilities by odd seeds

The incoming recursion determines its solution because both candidate
solutions vanish at infinity for fixed k. There is no boundary term
at infinity, even when a forward trajectory is unbounded.
-/
open Filter Finset Real
open scoped Classical Topology
namespace CollatzVisits
noncomputable section
namespace Scales

lemma arrived_bound {k x y : ℕ} (h : arrives k x y) : y ≤ 3^k*(x+1) := by
  obtain ⟨t,ht,rfl⟩ := h
  have hh := upper t x
  rw [ht] at hh
  have h2 : 0 < 2^t := by positivity
  apply Nat.le_of_mul_le_mul_left _ h2
  refine hh.trans ?_
  rw [mul_left_comm (2^t)]
  apply Nat.mul_le_mul_left
  rw [mul_add,mul_one]
  exact Nat.add_le_add_right (Nat.le_mul_of_pos_left _ h2) _

lemma totalAt_tail (k : ℕ) : Tendsto (totalAt k) atTop (𝓝 0) := by
  have hh : Tendsto (fun y ↦ ∑' x, routed k y x) atTop
      (𝓝 (∑' _x : ℕ, (0:ℝ))) := by
    apply tendsto_tsum_of_dominated_convergence (credit_summable k)
    · intro x
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_gt_atTop (3^k*(x+1))] with y hy
      have h : ¬arrives k x y := fun ha ↦ hy.not_ge (arrived_bound ha)
      simp [routed,h]
    exact Eventually.of_forall fun y x ↦ by
      rw [Real.norm_eq_abs,abs_of_nonneg (routed_nonneg _ _ _)]
      exact routed_le _ _ _
  simp only [tsum_zero] at hh
  exact hh

lemma score_summable (k : ℕ) : Summable (score k) := by
  apply Summable.of_nonneg_of_le (score_nonneg k) _
    ((Real.summable_one_div_nat_pow.mpr (by decide : 1<2)).mul_left ((3:ℝ)^k))
  intro y
  simpa only [←mul_div_assoc,mul_one] using score_le k y

lemma score_tail (k : ℕ) : Tendsto (score k) atTop (𝓝 0) :=
  (score_summable k).tendsto_atTop_zero

lemma transport_unique {k : ℕ} (ih : ∀ y : ℕ, ¬Even y → totalAt k y = score k y)
    {y : ℕ} (hy : 0<y) : totalAt (k+1) y = score (k+1) y := by
  let D := fun z : ℕ ↦ totalAt (k+1) z - score (k+1) z
  have he (z : ℕ) : D z = D (2*z) := by
    unfold D
    rw [totalAt_recursion,score_recursion]
    split <;> rename_i hz
    · rw [ih _ (by rw [Nat.even_iff];omega)]
      ring
    ring
  have hu (j : ℕ) : D (2^j*y) = D y := by
    induction j with
    | zero => simp
    | succ j hj => rw [pow_succ',mul_assoc,←he,hj]
  have ht : Tendsto (fun j : ℕ ↦ 2^j*y) atTop atTop := by
    refine tendsto_atTop_mono (f:=fun j ↦ j) ?_ tendsto_id
    intro j
    exact Nat.lt_two_pow_self.le.trans (Nat.le_mul_of_pos_right _ hy)
  have hd : Tendsto D atTop (𝓝 0) := by
    simpa [D] using (totalAt_tail (k+1)).sub (score_tail (k+1))
  have hc : Tendsto (fun _j : ℕ ↦ D y) atTop (𝓝 0) :=
    (hd.comp ht).congr' (Eventually.of_forall hu)
  exact sub_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds hc)

lemma odd_transport (k : ℕ) {y : ℕ} (hy : ¬Even y) : totalAt k y = score k y := by
  induction k generalizing y with
  | zero => exact totalAt_zero hy
  | succ k ih =>
    apply transport_unique (k:=k) (fun _ ho ↦ ih ho)
    rw [Nat.even_iff] at hy
    omega

theorem transport_identity {k y : ℕ} (hk : 0<k) (hy : 0<y) :
    score k y = ∑' x, if arrives k x y then credit k x else 0 := by
  cases k with
  | zero => omega
  | succ k => exact (transport_unique (fun _ ho ↦ odd_transport _ ho) hy).symm

lemma score_le_survival {k y : ℕ} (hk : 0<k) (hy : 0<y) : score k y ≤ survival k := by
  rw [transport_identity hk hy]
  exact totalAt_le _ _

lemma score_ge_credit {k x y : ℕ} (hy : ¬Even y) (h : arrives k x y) : credit k x ≤ score k y := by
  rw [←odd_transport k hy]
  have hh := (routed_summable k y).le_tsum x (fun i _ ↦ routed_nonneg _ _ i)
  rw [show routed k y x = credit k x by rw [routed,if_pos h]] at hh
  exact hh

end Scales
end
end CollatzVisits

end Representation

section Observable

/-
# A finite rational extremum at each ternary precision

The maximizing integer representative already lies in [1,3^k].
There is no need to put any height cutoff on trajectories.
-/
open Filter Finset Real
open scoped Classical Topology
namespace CollatzVisits
noncomputable section
namespace Scales

lemma reps_nonempty (k : ℕ) : (Icc 1 (3^k:ℕ)).Nonempty :=
  ⟨1,mem_Icc.mpr ⟨le_rfl,Nat.one_le_iff_ne_zero.mpr (by positivity)⟩⟩

def peak (k : ℕ) := (Icc 1 (3^k)).sup' (reps_nonempty k) (score k)

lemma peak_attained (k : ℕ) : ∃ y : ℕ, 0<y ∧ y≤3^k ∧ peak k = score k y := by
  obtain ⟨y,hy,he⟩ := Finset.exists_mem_eq_sup' (reps_nonempty k) (score k)
  exact ⟨y,(mem_Icc.mp hy).1,(mem_Icc.mp hy).2,he⟩

theorem peak_rational (k : ℕ) : ∃ q : ℚ, peak k = q := by
  obtain ⟨y,_,_,he⟩ := peak_attained k
  obtain ⟨p,hp⟩ := rational_law (cylinder_tri k {y%3^k})
  refine ⟨3^k*p/(y:ℚ)^2,?_⟩
  rw [he,score,amplification,pointProb,cellMass,hp]
  push_cast
  rfl

lemma peak_nonneg (k : ℕ) : 0 ≤ peak k := by
  obtain ⟨y,_,_,he⟩ := peak_attained k
  exact he.symm ▸ score_nonneg k y

lemma score_le_peak (k : ℕ) {y : ℕ} (hy : 0<y) : score k y ≤ peak k := by
  let a := (y-1)%3^k+1
  have ha : 0<a := Nat.succ_pos _
  have ha' : a ≤ 3^k := Nat.mod_lt _ (by positivity)
  have hle : a ≤ y := by
    have hh := Nat.mod_le (y-1) (3^k)
    unfold a
    omega
  have hr : a%3^k = y%3^k := by
    unfold a
    rw [Nat.mod_add_mod,Nat.sub_add_cancel hy]
  have he : amplification k y = amplification k a := by unfold amplification pointProb; rw [hr]
  apply le_trans _ (le_sup' (score k) (mem_Icc.mpr ⟨ha,ha'⟩))
  rw [score,score,he]
  have hh := amplification_nonneg k a
  gcongr

lemma amplification_even (k : ℕ) {x : ℕ} (hx : Even x) :
    amplification k x / 4 ≤ amplification k (T x) := by
  cases k with
  | zero => norm_num [amplification_base]
  | succ k =>
    rw [amplification_step k (T x),peel_even hx]
    apply le_add_of_nonneg_right
    split
    · exact div_nonneg (mul_nonneg (by norm_num) (amplification_nonneg _ _)) (by norm_num)
    exact le_rfl

lemma amplification_odd (k : ℕ) {x : ℕ} (hx : ¬Even x) :
    9 * amplification k x / 4 ≤ amplification (k+1) (T x) := by
  have hu := peel_odd hx
  have hm : T x%3=2 := by omega
  rw [amplification_step,if_pos hm,show 2*T x/3=x by omega]
  exact le_add_of_nonneg_left (div_nonneg (amplification_nonneg _ _) (by norm_num))

theorem orbit_projection (x t : ℕ) :
    ((3:ℝ)^(odds t x)/2^t)^2 ≤ amplification (odds t x) (T^[t] x) := by
  induction t with
  | zero => norm_num [amplification_base]
  | succ t ih =>
    rw [odds_last,Function.iterate_succ_apply']
    split <;> rename_i he
    · rw [add_zero,pow_succ]
      apply le_trans _ (amplification_even _ he)
      apply le_trans _ (div_le_div_of_nonneg_right ih (by norm_num : (0:ℝ)≤4))
      exact le_of_eq (by ring)
    rw [pow_succ,pow_succ]
    apply le_trans _ (amplification_odd _ he)
    apply le_trans _ (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ih
      (by norm_num : (0:ℝ)≤9)) (by norm_num : (0:ℝ)≤4))
    exact le_of_eq (by ring)

end Scales
end
end CollatzVisits

end Observable

section EscapePeak

/-
# Persistent peaks forced by a single unbounded trajectory
-/
open Filter Finset Real CollatzConjecture
open scoped Classical Topology
namespace CollatzVisits
noncomputable section
namespace Scales

lemma escaped_no_repeat {x i j : ℕ} (hx : escapes x) (hij : i < j) : T^[i] x ≠ T^[j] x := by
  intro he
  let v := fun t : ℕ ↦ T^[t] x
  let B := (range j).sup v
  have hrep : Function.IsPeriodicPt T (j-i) (T^[i] x) := by
    change T^[j-i] (T^[i] x) = T^[i] x
    rw [←Function.iterate_add_apply,Nat.sub_add_cancel hij.le,he]
  have bound (t : ℕ) : T^[t] x ≤ B := by
    by_cases ht : t < i
    · exact le_sup (f:=v) (mem_range.mpr (ht.trans hij))
    have hu := hrep.iterate_mod_apply (t-i)
    rw [←Function.iterate_add_apply,←Function.iterate_add_apply,
      Nat.sub_add_cancel (le_of_not_gt ht)] at hu
    rw [←hu]
    have hm := Nat.mod_lt (t-i) (show 0<j-i by omega)
    exact le_sup (f:=v) (mem_range.mpr (by omega))
  obtain ⟨t,ht⟩ := hx (3*B+1)
  obtain ⟨u,hu⟩ := ordinary_decomposition x t
  have := bound u
  rcases hu with he|⟨_,he⟩ <;> omega

lemma escaped_injective {x : ℕ} (hx : escapes x) :
    Function.Injective (fun t : ℕ ↦ T^[t] x) := by
  intro i j h
  exact le_antisymm (le_of_not_gt fun hij ↦ escaped_no_repeat hx hij h.symm)
    (le_of_not_gt fun hij ↦ escaped_no_repeat hx hij h)

def floorPeak (x : ℕ) := 1/((x:ℝ)*exp (1190/9))^2

lemma floorPeak_pos {x : ℕ} (hx : 0<x) : 0 < floorPeak x := by unfold floorPeak;positivity

lemma floorPeak_bound {x : ℕ} (hx : escapes x) (t : ℕ) :
    floorPeak x ≤ score (odds t x) (T^[t] x) := by
  have hx0 := escapes_pos hx
  have hd := (shortcutDynamics.finite_distortion (by norm_num) hx0 t 0
    (escaped_injective hx).injOn (fun i _ ↦ by rw [pow_zero];exact orbit_pos hx0 i)).2
  rw [pow_zero,mul_one] at hd
  change (↑(T^[t] x):ℝ)*2^t/3^(odds t x) ≤ (x:ℝ)*exp (1190/9) at hd
  have hy := orbit_pos hx0 t
  rw [score]
  apply le_trans _ (div_le_div_of_nonneg_right (orbit_projection _ _) (sq_nonneg _))
  calc
    floorPeak x ≤ 1/((↑(T^[t] x):ℝ)*2^t/3^(odds t x))^2 := by
      unfold floorPeak
      gcongr
    _ = _ := by field_simp

theorem escape_forces_peak {x : ℕ} (hx : escapes x) (k : ℕ) : floorPeak x ≤ peak k := by
  obtain ⟨y,⟨t,ht,rfl⟩,_⟩ := odd_arrives k (escapes_pos hx)
  rw [←ht]
  exact (floorPeak_bound hx t).trans (score_le_peak _ (orbit_pos (escapes_pos hx) _))

theorem bounded_of_peak (h : ∀ ε : ℝ, 0<ε → ∃ k : ℕ, peak k < ε) :
    ∀ x : ℕ, ∃ K : ℕ, ∀ j : ℕ, collatzStep^[j] x ≤ K := by
  intro x
  by_contra! hx
  have h0 := escapes_pos (x:=x) hx
  obtain ⟨k,hk⟩ := h _ (floorPeak_pos h0)
  exact hk.not_ge (escape_forces_peak hx k)

end Scales
end
end CollatzVisits

end EscapePeak

section PeakTest

/-
# A boundedness criterion using only the high-gain ternary law

The critical exponent is exactly two. In the bounded case each seed
loses a positive fraction of its weight at every odd departure,
uniformly in time for that seed. No bound uniform in the seed is used.
-/
open Filter Finset Real CollatzConjecture
open scoped Classical Topology
namespace CollatzVisits
noncomputable section
namespace Scales

lemma bounded_credit {x B : ℕ} (hb : ∀ j : ℕ, T^[j] x ≤ B) (k : ℕ) :
    credit k x ≤ (retain B)^k/(x:ℝ)^2 := by
  unfold credit
  split <;> rename_i he
  · exact div_nonneg (pow_nonneg (retain_nonneg _) _) (sq_nonneg _)
  have hx : 0<x := by rw [Nat.even_iff] at he;omega
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  calc
    _ ≤ ∏ _i ∈ range k, retain B := by
      apply prod_le_prod (fun _ _ ↦ retain_nonneg _)
      intro i _
      obtain ⟨t,_,ht⟩ := (oddState_spec i hx).1
      exact retain_mono (ht ▸ hb t)
    _ = _ := by simp

lemma credit_vanishes {x B : ℕ} (hb : ∀ j : ℕ, T^[j] x ≤ B) :
    Tendsto (fun k ↦ credit k x) atTop (𝓝 0) := by
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (retain_nonneg B)
    (retain_lt B)).div_const ((x:ℝ)^2)
  rw [zero_div] at h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun k ↦ credit_nonneg k x) (bounded_credit hb)

theorem survival_vanishes
    (h : ∀ x : ℕ, ∃ K : ℕ, ∀ j : ℕ, collatzStep^[j] x ≤ K) :
    Tendsto survival atTop (𝓝 0) := by
  have ht : Tendsto (fun k ↦ ∑' x, credit k x) atTop (𝓝 (∑' _x : ℕ, (0:ℝ))) := by
    apply tendsto_tsum_of_dominated_convergence
      (Real.summable_one_div_nat_pow.mpr (by decide : 1<2))
    · intro x
      obtain ⟨B,hB⟩ := h x
      apply credit_vanishes (B:=B)
      intro j
      rw [←ordinary]
      exact hB _
    exact Eventually.of_forall fun k x ↦ by
      rw [Real.norm_eq_abs,abs_of_nonneg (credit_nonneg k x)]
      exact credit_bound k x
  simp only [tsum_zero] at ht
  exact ht

lemma peak_le_survival {k : ℕ} (hk : 0<k) : peak k ≤ survival k := by
  obtain ⟨y,hy,_,he⟩ := peak_attained k
  rw [he]
  exact score_le_survival hk hy

theorem bounded_iff_peak :
    (∀ x : ℕ, ∃ K : ℕ, ∀ j : ℕ, collatzStep^[j] x ≤ K) ↔ Tendsto peak atTop (𝓝 0) := by
  constructor
  · intro hb
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (survival_vanishes hb)
      (Eventually.of_forall peak_nonneg) ((eventually_gt_atTop 0).mono fun _ hk ↦ peak_le_survival hk)
  intro hp
  exact bounded_of_peak fun _ he ↦ (hp.eventually (gt_mem_nhds he)).exists

theorem bounded_iff_survival :
    (∀ x : ℕ, ∃ K : ℕ, ∀ j : ℕ, collatzStep^[j] x ≤ K) ↔ Tendsto survival atTop (𝓝 0) := by
  refine ⟨survival_vanishes,fun hs ↦ bounded_of_peak ?_⟩
  intro ε he
  obtain ⟨k,hk,hu⟩ := ((eventually_gt_atTop 0).and (hs.eventually (gt_mem_nhds he))).exists
  exact ⟨k,(peak_le_survival hk).trans_lt hu⟩

theorem bounded_iff_infrequent_peak :
    (∀ x : ℕ, ∃ K : ℕ, ∀ j : ℕ, collatzStep^[j] x ≤ K) ↔
    ∀ ε : ℝ, 0<ε → ∃ k : ℕ, peak k < ε :=
  ⟨fun h _ he ↦ ((bounded_iff_peak.mp h).eventually (gt_mem_nhds he)).exists,bounded_of_peak⟩

end Scales
end
end CollatzVisits

end PeakTest

section Conservation

/-
# Exact survival and loss formulas in terms of the ternary law
-/
open Filter Finset Real
open scoped Classical Topology
namespace CollatzVisits
noncomputable section
namespace Scales

def oddMass (k y : ℕ) := if Even y then (0:ℝ) else score k y

lemma oddMass_nonneg (k y : ℕ) : 0 ≤ oddMass k y := by
  unfold oddMass
  split
  · exact le_rfl
  exact score_nonneg _ _

lemma oddMass_le (k y : ℕ) : oddMass k y ≤ score k y := by
  unfold oddMass
  split
  · exact score_nonneg _ _
  exact le_rfl

lemma oddMass_summable (k : ℕ) : Summable (oddMass k) :=
  Summable.of_nonneg_of_le (oddMass_nonneg k) (oddMass_le k) (score_summable k)

lemma oddMass_identity (k y : ℕ) :
    oddMass k y = ∑' x, if y = oddState k x then credit k x else 0 := by
  by_cases hy : Even y
  · rw [oddMass,if_pos hy]
    symm
    refine (tsum_congr (g:=fun _ : ℕ ↦ (0:ℝ)) ?_).trans (by simp)
    intro x
    by_cases hx : Even x
    · simp [credit,hx]
    have hx0 : 0<x := by rw [Nat.even_iff] at hx;omega
    have he : y ≠ oddState k x := fun h ↦ (oddState_spec k hx0).2 (h ▸ hy)
    rw [if_neg he]
  rw [oddMass,if_neg hy,←odd_transport k hy,totalAt]
  apply tsum_congr
  intro x
  by_cases hx : Even x
  · simp [routed,credit,hx]
  have hx0 : 0<x := by rw [Nat.even_iff] at hx;omega
  have hh : arrives k x y ↔ y = oddState k x :=
    ⟨fun h ↦ (oddState_eq hx0 h hy).symm,fun h ↦ h.symm ▸ (oddState_spec k hx0).1⟩
  simp [routed,hh]

theorem weighted_identity (k : ℕ) (g : ℕ → ℝ) (h0 : ∀ y, 0 ≤ g y) (h1 : ∀ y, g y ≤ 1) :
    (∑' y, g y*oddMass k y) = ∑' x, g (oddState k x)*credit k x := by
  let f := fun x y : ℕ ↦ g y * (if y=oddState k x then credit k x else 0)
  have hv (x y : ℕ) : f x y = if y=oddState k x then g (oddState k x)*credit k x else 0 := by
    unfold f
    split <;> rename_i h
    · rw [h]
    rw [mul_zero]
  have hn (p : ℕ × ℕ) : 0 ≤ Function.uncurry f p := by
    change 0 ≤ f p.1 p.2
    rw [hv]
    split
    · exact mul_nonneg (h0 _) (credit_nonneg _ _)
    exact le_rfl
  have hf (x : ℕ) : HasSum (f x) (g (oddState k x)*credit k x) := by
    rw [show f x = _ from funext (hv x)]
    exact hasSum_ite_eq _ _
  have hs : Summable (Function.uncurry f) := by
    apply (summable_prod_of_nonneg hn).mpr
    refine ⟨fun x ↦ (hf x).summable,?_⟩
    apply Summable.of_nonneg_of_le _ _ (credit_summable k)
    · intro x
      exact tsum_nonneg (fun y ↦ hn (x,y))
    intro x
    change (∑' y, f x y) ≤ credit k x
    rw [(hf x).tsum_eq]
    exact mul_le_of_le_one_left (credit_nonneg _ _) (h1 _)
  have he := hs.tsum_comm
  simp_rw [fun x ↦ (hf x).tsum_eq] at he
  rw [←he]
  apply tsum_congr
  intro y
  rw [oddMass_identity,←tsum_mul_left]

theorem survival_identity (k : ℕ) : survival k = ∑' y, oddMass k y := by
  simpa [survival] using (weighted_identity k (fun _ ↦ 1) (fun _ ↦ zero_le_one)
    (fun _ ↦ le_rfl)).symm

theorem retained_identity (k : ℕ) :
    survival (k+1) = ∑' y, retain y * oddMass k y := by
  rw [weighted_identity _ _ retain_nonneg (fun y ↦ (retain_lt y).le)]
  unfold survival
  simp_rw [credit_succ]

lemma retained_summable (k : ℕ) : Summable (fun y ↦ retain y * oddMass k y) :=
  Summable.of_nonneg_of_le (fun y ↦ mul_nonneg (retain_nonneg y) (oddMass_nonneg k y))
    (fun y ↦ mul_le_of_le_one_left (oddMass_nonneg k y) (retain_lt y).le)
    (oddMass_summable k)

theorem loss_identity (k : ℕ) :
    HasSum (fun y ↦ (1-retain y)*oddMass k y) (survival k - survival (k+1)) := by
  rw [survival_identity k, retained_identity]
  simp_rw [sub_mul,one_mul]
  exact (oddMass_summable k).hasSum.sub (retained_summable k).hasSum

end Scales
end
end CollatzVisits

end Conservation

section LocalDecay

/-
# Unconditional summability at every fixed positive integer

Each site has a strict loss. The total loss over all times and all
sites is finite. Pointwise decay and several weighted uniform estimates
follow, even if an escaping trajectory exists.
-/
open Filter Finset Real
open scoped Classical Topology
namespace CollatzVisits
noncomputable section
namespace Scales

lemma survival_nonneg (k : ℕ) : 0 ≤ survival k := tsum_nonneg (credit_nonneg _)

lemma survival_anti : Antitone survival := fun i j hij ↦
  (credit_summable j).tsum_le_tsum (fun x ↦ credit_anti x hij) (credit_summable i)

lemma survival_limit :
    Tendsto survival atTop (𝓝 (⨅ k, survival k)) :=
  tendsto_atTop_ciInf survival_anti ⟨0,by rintro _ ⟨k,rfl⟩; exact survival_nonneg _⟩

lemma losses_sum :
    Summable (fun k ↦ survival k - survival (k+1)) := by
  apply summable_of_sum_range_le (c:=survival 0) (fun k ↦ sub_nonneg.mpr (survival_anti (by omega)))
  intro n
  rw [Finset.sum_range_sub']
  exact sub_le_self _ (survival_nonneg _)

lemma odd_score_sum {y : ℕ} (hy : ¬Even y) : Summable (fun k ↦ score k y) := by
  have h : 0 < 1-retain y := sub_pos.mpr (retain_lt y)
  apply Summable.of_nonneg_of_le (fun k ↦ score_nonneg _ _)
    _ (losses_sum.mul_left (1-retain y)⁻¹)
  intro k
  rw [←div_eq_inv_mul,le_div_iff₀ h,mul_comm]
  have hd := loss_identity k
  have hh := hd.summable.le_tsum y (fun z _ ↦ mul_nonneg
    (sub_nonneg.mpr (retain_lt z).le) (oddMass_nonneg _ _))
  rw [hd.tsum_eq,oddMass,if_neg hy] at hh
  exact hh

lemma score_half (k z : ℕ) : score k (2*z) ≤ score k z := by
  cases k with
  | zero =>
    rw [score_base,score_base]
    by_cases hz : z=0
    · simp [hz]
    have hz0 : 0<z := by omega
    gcongr
    omega
  | succ k =>
    rw [score_recursion k z]
    apply le_add_of_nonneg_right
    split
    · exact mul_nonneg (retain_nonneg _) (score_nonneg _ _)
    exact le_rfl

theorem score_pointwise_sum (y : ℕ) : Summable (fun k ↦ score k y) := by
  induction y using Nat.strong_induction_on with
  | h y ih =>
    by_cases hy : y=0
    · simp [hy,score]
    by_cases he : Even y
    · obtain ⟨z,hz⟩ := he
      rw [←two_mul] at hz
      have h := ih z (by omega)
      rw [hz]
      exact Summable.of_nonneg_of_le (fun _ ↦ score_nonneg _ _) (fun _ ↦ score_half _ _) h
    exact odd_score_sum he

theorem score_pointwise (y : ℕ) : Tendsto (fun k ↦ score k y) atTop (𝓝 0) :=
  (score_pointwise_sum y).tendsto_atTop_zero

lemma score_cap {k : ℕ} (hk : 0<k) (y : ℕ) : score k y ≤ survival 0 := by
  by_cases hy : y=0
  · simpa [hy,score] using survival_nonneg 0
  exact (score_le_survival hk (show 0<y by omega)).trans (survival_anti (Nat.zero_le _))

theorem weighted_uniform {w : ℕ → ℝ} (h : Tendsto w atTop (𝓝 0)) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ k in atTop, ∀ y : ℕ, w y * score k y < ε := by
  have hu := (h.mul_const (survival 0)).eventually
    (gt_mem_nhds (show 0 * survival 0 < ε by simpa using he))
  obtain ⟨m,hm⟩ := eventually_atTop.1 hu
  have hs : ∀ᶠ k in atTop, ∀ y ∈ range m, w y * score k y < ε := by
    apply (eventually_all_finset _).2
    intro y _
    exact ((score_pointwise y).const_mul (w y)).eventually
      (gt_mem_nhds (show w y * 0 < ε by simpa using he))
  filter_upwards [hs,eventually_gt_atTop 0] with k hk h0
  intro y
  by_cases hy : y < m
  · exact hk y (mem_range.mpr hy)
  by_cases hw : 0 ≤ w y
  · exact (mul_le_mul_of_nonneg_left (score_cap h0 y) hw).trans_lt (hm y (le_of_not_gt hy))
  exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hw) (score_nonneg _ _)).trans_lt he

end Scales
end
end CollatzVisits

end LocalDecay

section PeakConvergence

/-
# Unconditional convergence and finite variation of the finite maxima

An occupied site passes all its retained mass along to the next layer.
Thus a decrease of the largest mass costs at least as much total mass.
Both total mass and mass outside a maximal site decrease.
-/
open Filter Finset Real CollatzConjecture
open scoped Classical Topology
namespace CollatzVisits
noncomputable section
namespace Scales

lemma score_noOdds {x y : ℕ} (h : arrives 0 x y) (k : ℕ) : score k x ≤ score k y := by
  obtain ⟨t,ht,rfl⟩ := h
  induction t generalizing x with
  | zero => exact le_rfl
  | succ t ih =>
    rw [odds_succ] at ht
    split at ht <;> rename_i he
    · rw [Function.iterate_succ_apply]
      apply le_trans _ (ih ht)
      simpa only [peel_even he] using score_half k (T x)
    omega

lemma odd_peak (k : ℕ) : ∃ y : ℕ, ¬Even y ∧ score k y = peak k := by
  obtain ⟨a,ha,_,he⟩ := peak_attained k
  obtain ⟨y,hy,ho⟩ := odd_arrives 0 ha
  have h : 0<y := by rw [Nat.even_iff] at ho;omega
  exact ⟨y,ho,le_antisymm (score_le_peak k h) (he.trans_le (score_noOdds hy k))⟩

lemma peak_survival_all (k : ℕ) : peak k ≤ survival k := by
  obtain ⟨y,hy,he⟩ := odd_peak k
  rw [←he,←odd_transport k hy]
  exact totalAt_le _ _

lemma next_score (k : ℕ) {x : ℕ} (hx : ¬Even x) :
    retain x * score k x ≤ score (k+1) (T x) := by
  have hu := peel_odd hx
  have hm : T x%3=2 := by omega
  rw [score_recursion,if_pos hm,show 2*T x/3=x by omega]
  exact le_add_of_nonneg_left (score_nonneg _ _)

lemma peak_drop (k : ℕ) : peak k - peak (k+1) ≤ survival k - survival (k+1) := by
  obtain ⟨x,hx,he⟩ := odd_peak k
  have hx0 : 0<x := by rw [Nat.even_iff] at hx;omega
  have h0 := (next_score k hx).trans (score_le_peak _ (T_pos hx0))
  have hd := loss_identity k
  have hh := hd.summable.le_tsum x (fun z _ ↦ mul_nonneg
    (sub_nonneg.mpr (retain_lt z).le) (oddMass_nonneg _ _))
  rw [hd.tsum_eq,oddMass,if_neg hx] at hh
  rw [←he]
  linarith

def outside (k : ℕ) := survival k - peak k

lemma outside_nonneg (k : ℕ) : 0 ≤ outside k := sub_nonneg.mpr (peak_survival_all _)

theorem outside_anti : Antitone outside := by
  apply antitone_nat_of_succ_le
  intro k
  unfold outside
  linarith [peak_drop k]

def limitingPeak := (⨅ k, survival k) - (⨅ k, outside k)

theorem peak_converges : Tendsto peak atTop (𝓝 limitingPeak) := by
  have ho := tendsto_atTop_ciInf outside_anti
    (show BddBelow (Set.range outside) from ⟨0,by rintro _ ⟨k,rfl⟩; exact outside_nonneg _⟩)
  apply (survival_limit.sub ho).congr'
  exact Eventually.of_forall fun k ↦ by simp [outside]

theorem peak_variation : Summable (fun k ↦ |peak (k+1)-peak k|) := by
  have hs : Summable (fun k ↦ outside k - outside (k+1)) := by
    apply summable_of_sum_range_le (c:=outside 0) (fun k ↦ sub_nonneg.mpr (outside_anti (by omega)))
    intro n
    rw [Finset.sum_range_sub']
    exact sub_le_self _ (outside_nonneg _)
  apply Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) _ (losses_sum.add hs)
  intro k
  have hu : outside (k+1) ≤ outside k := outside_anti (by omega)
  have hv : survival (k+1) ≤ survival k := survival_anti (by omega)
  unfold outside at *
  rw [abs_le]
  constructor <;> linarith

theorem bounded_iff_limitingPeak :
    (∀ x : ℕ, ∃ K : ℕ, ∀ j : ℕ, collatzStep^[j] x ≤ K) ↔ limitingPeak = 0 := by
  rw [bounded_iff_peak]
  exact ⟨fun h ↦ tendsto_nhds_unique peak_converges h,fun h ↦ h ▸ peak_converges⟩

end Scales
end
end CollatzVisits

end PeakConvergence

section FiniteEstimate

/-
# Approximating the total mass by a single ternary period

A block of length 3^k contains each residue once. In the m-th full
block after the first, the denominator in the weighted sum is at
least (m 3^k)^2. This gives an explicit error at most 2/3^k.
-/
open Filter Finset Real
open scoped Classical Topology
namespace CollatzVisits
noncomputable section
namespace Scales

def headMass (k : ℕ) := ∑ y ∈ range (3^k), oddMass k y

def certificate (k : ℕ) := headMass k + 3/(3:ℝ)^k

lemma oddMass_rational (k y : ℕ) : ∃ q : ℚ, oddMass k y = q := by
  unfold oddMass
  split
  · exact ⟨0,by norm_num⟩
  obtain ⟨p,hp⟩ := rational_law (cylinder_tri k {y%3^k})
  refine ⟨3^k*p/(y:ℚ)^2,?_⟩
  rw [score,amplification,pointProb,cellMass,hp]
  push_cast
  rfl

theorem certificate_rational (k : ℕ) : ∃ q : ℚ, certificate k = q := by
  choose p hp using oddMass_rational k
  refine ⟨(∑ y ∈ range (3^k), p y) + 3/(3:ℚ)^k,?_⟩
  unfold certificate headMass
  simp_rw [hp]
  push_cast
  rfl

lemma mass_block (k m : ℕ) (hm : 0 < m) :
    ∑ i ∈ range (3^k), oddMass k (m*3^k+i) ≤ 1 / ((m:ℝ)^2 * 3^k) := by
  have hs : ∑ i ∈ range (3^k), cellMass k i = 1 := (cell_sum _ _).symm.trans (full_cells k)
  calc
    _ ≤ ∑ i ∈ range (3^k), ((3:ℝ)^k * cellMass k i) / ((m:ℝ)*3^k)^2 := by
      apply sum_le_sum
      intro i hi
      apply (oddMass_le _ _).trans
      have hr : (m*3^k+i)%3^k=i := by
        rw [add_comm,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt (mem_range.mp hi)]
      rw [score,amplification,pointProb,hr]
      have h0 := cell_nonnegative k i
      have h1 : (m:ℝ)*3^k ≤ ((m*3^k+i:ℕ):ℝ) := by push_cast; exact le_add_of_nonneg_right (by positivity)
      gcongr
    _ = _ := by
      rw [←sum_div,←mul_sum,hs]
      field_simp

lemma mass_truncate (k m : ℕ) (hm : 0 < m) :
    (∑ y ∈ range (m*3^k), oddMass k y) ≤ headMass k + (2-2/(m:ℝ))/3^k := by
  induction m,hm using Nat.le_induction with
  | base => simp [headMass]
  | succ m hm ih =>
    rw [Nat.succ_mul,sum_range_add]
    have hh : 1 / ((m:ℝ)^2 * 3^k) ≤
        (2-2/((m+1:ℕ):ℝ))/3^k - (2-2/(m:ℝ))/3^k := by
      have h1 : (1:ℝ) ≤ m := by exact_mod_cast hm
      have h0 : (0:ℝ) < m := by linarith
      push_cast
      field_simp
      linarith
    exact (add_le_add ih ((mass_block k m hm).trans hh)).trans_eq (by ring)

theorem head_bounds (k : ℕ) :
    headMass k ≤ survival k ∧ survival k ≤ headMass k + 2/(3:ℝ)^k := by
  rw [survival_identity]
  refine ⟨(oddMass_summable k).sum_le_tsum _ (fun i _ ↦ oddMass_nonneg _ _),
    (oddMass_summable k).tsum_le_of_sum_range_le ?_⟩
  intro N
  have hu : N ≤ (N+1)*3^k := (Nat.le_succ N).trans (Nat.le_mul_of_pos_right _ (by positivity))
  apply le_trans (sum_le_sum_of_subset_of_nonneg (range_mono hu) (fun _ _ _ ↦ oddMass_nonneg _ _))
  apply (mass_truncate k (N+1) (Nat.succ_pos _)).trans
  exact add_le_add le_rfl (div_le_div_of_nonneg_right (sub_le_self _ (by positivity)) (by positivity))

lemma certificate_bounds (k : ℕ) :
    survival k + 1/(3:ℝ)^k ≤ certificate k ∧ certificate k ≤ survival k + 3/(3:ℝ)^k := by
  obtain ⟨h1,h2⟩ := head_bounds k
  unfold certificate
  constructor
  · convert (add_le_add_left h2 (1/(3:ℝ)^k)) using 1; ring
  exact add_le_add h1 le_rfl

end Scales
end
end CollatzVisits

end FiniteEstimate

section FiniteTest

/-
# A decreasing finite rational criterion for boundedness
-/
open Filter Finset Real CollatzConjecture
open scoped Classical Topology
namespace CollatzVisits
noncomputable section
namespace Scales

theorem certificate_anti : Antitone certificate := by
  apply antitone_nat_of_succ_le
  intro k
  apply (certificate_bounds (k+1)).2.trans
  apply le_trans _ (certificate_bounds k).1
  apply add_le_add (survival_anti (by omega))
  rw [pow_succ]
  exact le_of_eq (by field_simp)

lemma certificate_pos (k : ℕ) : 0 < certificate k :=
  lt_of_lt_of_le (add_pos_of_nonneg_of_pos (survival_nonneg k) (by positivity))
    (certificate_bounds k).1

lemma survival_le_certificate (k : ℕ) : survival k ≤ certificate k :=
  (le_add_of_nonneg_right (by positivity)).trans (certificate_bounds k).1

theorem certificate_converges :
    Tendsto certificate atTop (𝓝 (⨅ k, survival k)) := by
  have hg : Tendsto (fun k : ℕ ↦ 3/(3:ℝ)^k) atTop (𝓝 0) := by
    simp_rw [div_eq_mul_inv,←inv_pow]
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 3⁻¹)
      (by norm_num : (3:ℝ)⁻¹ < 1)).const_mul 3
  have hu := survival_limit.add hg
  rw [add_zero] at hu
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le survival_limit hu
    survival_le_certificate (fun k ↦ (certificate_bounds k).2)

theorem bounded_iff_certificate :
    (∀ x : ℕ, ∃ K : ℕ, ∀ j : ℕ, collatzStep^[j] x ≤ K) ↔
    Tendsto certificate atTop (𝓝 0) := by
  rw [bounded_iff_survival]
  constructor
  · intro h
    rw [←tendsto_nhds_unique survival_limit h]
    exact certificate_converges
  intro h
  have he := tendsto_nhds_unique certificate_converges h
  rw [←he]
  exact survival_limit

theorem bounded_iff_certificates :
    (∀ x : ℕ, ∃ K : ℕ, ∀ j : ℕ, collatzStep^[j] x ≤ K) ↔
    ∀ ε : ℝ, 0<ε → ∃ k : ℕ, certificate k < ε := by
  constructor
  · intro h ε he
    exact ((bounded_iff_certificate.mp h).eventually (gt_mem_nhds he)).exists
  intro h
  apply bounded_of_peak
  intro ε he
  obtain ⟨k,hk⟩ := h _ he
  exact ⟨k,((peak_survival_all _).trans (survival_le_certificate _)).trans_lt hk⟩

theorem certificate_exclusion {x k : ℕ} (h : certificate k < floorPeak x) :
    ∃ K : ℕ, ∀ j : ℕ, collatzStep^[j] x ≤ K := by
  by_contra! hx
  exact h.not_ge (((escape_forces_peak hx k).trans (peak_survival_all _)).trans
    (survival_le_certificate _))

end Scales
end
end CollatzVisits

end FiniteTest

section Dissipation

/-
# The surviving mass is carried precisely by unbounded odd starts
-/
open Filter Finset Real CollatzConjecture
open scoped Classical Topology
namespace CollatzVisits
noncomputable section
namespace Scales

theorem credit_exact {x : ℕ} (hx : ¬Even x) (t : ℕ) :
    credit (odds t x) x =
      1/((↑(T^[t] x):ℝ)*2^t/3^(odds t x))^2 := by
  have hx0 : 0<x := by rw [Nat.even_iff] at hx;omega
  induction t with
  | zero => simp [credit,hx]
  | succ t ih =>
    have hu : 0 < T^[t] x := orbit_pos hx0 t
    rw [odds_last,Function.iterate_succ_apply']
    split <;> rename_i he
    · rw [add_zero,ih,pow_succ,show (↑(T^[t] x):ℝ) = 2*(T (T^[t] x):ℝ)
        from by exact_mod_cast (peel_even he).symm]
      ring
    have ho := oddState_eq hx0 (show arrives (odds t x) x (T^[t] x) from ⟨t,rfl,rfl⟩) he
    have hh : 3*(↑(T^[t] x):ℝ)+1=2*(T (T^[t] x):ℝ) := by exact_mod_cast (peel_odd he).symm
    have hv : 0<T (T^[t] x) := T_pos hu
    rw [credit_succ,ho,ih,pow_succ,pow_succ,retain,hh]
    field_simp
    ring

def finalCredit (x : ℕ) := ⨅ k, credit k x

lemma finalCredit_tendsto (x : ℕ) :
    Tendsto (fun k ↦ credit k x) atTop (𝓝 (finalCredit x)) :=
  tendsto_atTop_ciInf (credit_anti x) ⟨0,by rintro _ ⟨k,rfl⟩; exact credit_nonneg _ _⟩

lemma finalCredit_nonneg (x : ℕ) : 0 ≤ finalCredit x :=
  ge_of_tendsto (finalCredit_tendsto x) (Eventually.of_forall fun k ↦ credit_nonneg k x)

lemma finalCredit_le (x : ℕ) : finalCredit x ≤ 1/(x:ℝ)^2 :=
  le_of_tendsto (finalCredit_tendsto x) (Eventually.of_forall fun k ↦ credit_bound k x)

theorem finalCredit_summable : Summable finalCredit :=
  Summable.of_nonneg_of_le finalCredit_nonneg finalCredit_le
    (Real.summable_one_div_nat_pow.mpr (by decide : 1<2))

theorem residual_identity : (⨅ k, survival k) = ∑' x, finalCredit x := by
  have ht : Tendsto (fun k ↦ ∑' x, credit k x) atTop (𝓝 (∑' x, finalCredit x)) := by
    apply tendsto_tsum_of_dominated_convergence
      (Real.summable_one_div_nat_pow.mpr (by decide : 1<2)) finalCredit_tendsto
    exact Eventually.of_forall fun k x ↦ by
      rw [Real.norm_eq_abs,abs_of_nonneg (credit_nonneg k x)]
      exact credit_bound k x
  exact tendsto_nhds_unique survival_limit ht

theorem finalCredit_escape {x : ℕ} (hx : ¬Even x) (h : escapes x) :
    floorPeak x ≤ finalCredit x := by
  have hx0 := escapes_pos h
  apply ge_of_tendsto (finalCredit_tendsto x)
  refine Eventually.of_forall fun k ↦ ?_
  obtain ⟨y,⟨t,ht,rfl⟩,_⟩ := odd_arrives k hx0
  rw [←ht,credit_exact hx t]
  have hd := (shortcutDynamics.finite_distortion (by norm_num) hx0 t 0
    (escaped_injective h).injOn (fun i _ ↦ by rw [pow_zero];exact orbit_pos hx0 i)).2
  rw [pow_zero,mul_one] at hd
  change (↑(T^[t] x):ℝ)*2^t/3^(odds t x) ≤ (x:ℝ)*exp (1190/9) at hd
  have hy := orbit_pos hx0 t
  unfold floorPeak
  gcongr

theorem finalCredit_positive (x : ℕ) :
    0 < finalCredit x ↔ ¬Even x ∧ escapes x := by
  constructor
  · intro h
    constructor
    · intro hx
      have hv : Tendsto (fun k ↦ credit k x) atTop (𝓝 0) := by
        simp [credit,hx]
      exact h.ne' (tendsto_nhds_unique (finalCredit_tendsto x) hv)
    unfold escapes
    by_contra! hx
    obtain ⟨B,hB⟩ := hx
    have hv : ∀ j, T^[j] x ≤ B := fun j ↦ by rw [←ordinary]; exact hB _
    exact h.ne' (tendsto_nhds_unique (finalCredit_tendsto x) (credit_vanishes hv))
  rintro ⟨hx,h⟩
  exact (floorPeak_pos (escapes_pos h)).trans_le (finalCredit_escape hx h)

theorem certificate_mass_limit :
    Tendsto certificate atTop (𝓝 (∑' x, finalCredit x)) := by
  rw [←residual_identity]
  exact certificate_converges

end Scales
end
end CollatzVisits

end Dissipation
