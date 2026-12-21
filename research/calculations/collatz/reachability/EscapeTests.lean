import Approximants
import GainDensity

/-! Moving thresholds, the obstruction from escape and an unconditional range of convergence. -/

section Escape

/-
# Unbounded trajectories force detectable excess in high gain windows

These bounds concern diagonal limits, where the threshold changes with
height. They do not follow from the density law for fixed thresholds.
-/
open CollatzConjecture Finset Filter
open scoped Classical Topology
namespace CollatzVisits
noncomputable section

def escapes (x : ℕ) := ∀ L : ℕ, ∃ j : ℕ, L < collatzStep^[j] x

lemma escape_crosses {x : ℕ} (hx : escapes x) (h : ℕ) :
    1 ≤ hits (amplified h) (4*2^h*x+1) := by
  let A := 2^h*x
  have hA := hx A
  let j := Nat.find hA
  have h1 : A < collatzStep^[j] x := Nat.find_spec hA
  have hj : j ≠ 0 := by
    have h0 : x ≤ A := Nat.le_mul_of_pos_left _ (by positivity)
    intro hz
    rw [hz,Function.iterate_zero_apply] at h1
    omega
  have h2 : collatzStep^[j-1] x ≤ A := le_of_not_gt (Nat.find_min hA (show j-1 < j by omega))
  have hpos : 0 < A := by
    by_contra! ha
    have h0 : x ≤ A := Nat.le_mul_of_pos_left _ (by positivity)
    have hx0 : x = 0 := by omega
    have hz (k : ℕ) : collatzStep^[k] 0 = 0 := by
      induction k with
      | zero => rfl
      | succ k ih => rw [Function.iterate_succ_apply',ih];rfl
    rw [hx0,hz] at h1
    omega
  have h3 : collatzStep^[j] x ≤ 4*A := by
    have he : collatzStep^[j] x = collatzStep (collatzStep^[j-1] x) := by
      rw [← Function.iterate_succ_apply' collatzStep,Nat.succ_eq_add_one,Nat.sub_add_cancel (by omega)]
    rw [he,collatzStep]
    split <;> omega
  have hw : amplified h (collatzStep^[j] x) := ⟨x,j,h1,rfl⟩
  exact card_pos.mpr ⟨_,mem_filter.mpr ⟨mem_range.mpr (by rw [mul_assoc];exact Nat.lt_succ_of_le h3),hw⟩⟩

lemma greater_threshold {x N k : ℕ} (hx : escapes x) (hx0 : 0 < x)
    (hN : 8*2^k*x ≤ N) :
    ∃ h : ℕ, k ≤ h ∧ h < N ∧ N < 16*2^h*x ∧ 1 ≤ hits (amplified h) N := by
  let d := N/(8*x)
  have hd : 2^k ≤ d := (Nat.le_div_iff_mul_le (by positivity)).mpr (by nlinarith)
  have hd0 : 0<d := lt_of_lt_of_le (by positivity) hd
  let h := Nat.log 2 d
  have hp : 2^h ≤ d := Nat.pow_log_le_self 2 hd0.ne'
  have hk : k ≤ h := by
    by_contra! hg
    have h3 : d < 2^(h+1) := Nat.lt_pow_succ_log_self (by decide : 1<2) d
    exact h3.not_ge ((Nat.pow_le_pow_right (by decide) hg).trans hd)
  have h1 : 2^h * (8*x) ≤ N := (Nat.le_div_iff_mul_le (by positivity)).mp hp
  have h2 : 2^h ≤ N := (Nat.le_mul_of_pos_right _ (by positivity)).trans h1
  have h3 : N < 2^(h+1)*(8*x) := (Nat.div_lt_iff_lt_mul (by positivity)).mp
    (Nat.lt_pow_succ_log_self (by decide : 1<2) d)
  refine ⟨h,hk,Nat.lt_two_pow_self.trans_le h2,by rw [pow_succ] at h3;nlinarith,?_⟩
  have h4 : 4*2^h*x+1 ≤ N := by
    have h0 : 0<2^h*x := by positivity
    nlinarith
  exact (escape_crosses hx h).trans (card_le_card (filter_subset_filter _ (range_mono h4)))

lemma zero_course (k : ℕ) : collatzStep^[k] 0 = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply',ih];rfl

lemma escapes_pos {x : ℕ} (hx : escapes x) : 0 < x := by
  by_contra! he
  obtain ⟨k,hk⟩ := hx 0
  rw [show x = 0 by omega,zero_course] at hk
  omega

/-- Boundedness is equivalent to absence of hits at the critical moving
boundary for at least one threshold per constant. -/
theorem bounded_iff_diagonal :
    (∀ x : ℕ, ∃ K : ℕ, ∀ j : ℕ, collatzStep^[j] x ≤ K) ↔
    ∀ C : ℕ, ∃ h : ℕ, hits (amplified h) (4*2^h*C+1) = 0 := by
  constructor
  · intro hb C
    choose B hB using hb
    let h := (range (4*C+1)).sup B
    refine ⟨h,card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr ?_)⟩
    intro y hy
    obtain ⟨hy,m,j,hm,rfl⟩ := mem_filter.mp hy
    have hu : collatzStep^[j] m ≤ 2^h*(4*C) := by
      have hh := Nat.le_of_lt_succ (mem_range.mp hy)
      convert hh using 1
      ring
    have hl : m < 4*C := Nat.lt_of_mul_lt_mul_left (hm.trans_le hu)
    have hp : 0 < m := by
      by_contra! he
      rw [show m=0 by omega,zero_course] at hm
      omega
    have hh : B m ≤ h := le_sup (f:=B) (mem_range.mpr (by omega : m<4*C+1))
    exact Nat.lt_irrefl _ (Nat.lt_two_pow_self.trans_le
      ((Nat.le_mul_of_pos_right _ hp).trans (hm.le.trans ((hB m j).trans hh))))
  intro ha x
  by_contra! hx
  obtain ⟨h,hh⟩ := ha x
  have he := escape_crosses (x:=x) hx h
  omega

/-- A finite sum over dyadic thresholds, formed *before* taking the limit
in the target height N. Thresholds at h≥N cannot be attained below N. -/
def gainMoment (r : ℝ) (N : ℕ) :=
  ∑ h ∈ range N, r^h * frequency (amplified h) N

def gainPrefix (r : ℝ) (k N : ℕ) :=
  ∑ h ∈ range k, r^h * frequency (amplified h) N

lemma prefix_excess {h k N : ℕ} {r : ℝ} (hr : 0 ≤ r) (hh : k ≤ h) (hn : h < N) :
    gainPrefix r k N + r^h * frequency (amplified h) N ≤ gainMoment r N := by
  let f : ℕ → ℝ := fun j ↦ r^j * frequency (amplified j) N
  have hp (j : ℕ) (_ : j ∈ range N) (_ : j ∉ insert h (range k)) : 0 ≤ f j := by
    unfold f frequency
    positivity
  have hs : insert h (range k) ⊆ range N := insert_subset (mem_range.mpr hn)
    (range_mono (hh.trans hn.le))
  have hu := sum_le_sum_of_subset_of_nonneg hs hp
  rw [sum_insert (by simp [Nat.not_lt.mpr hh]),add_comm] at hu
  exact hu

lemma excess_estimate {x N h : ℕ} (hx : 0 < x) (hn : 0 < N) (h1 : N < 16*2^h*x)
    (h2 : 1 ≤ hits (amplified h) N) {r : ℝ} (hr : 0 ≤ r) :
    (r/2)^h / (16*x) ≤ r^h * frequency (amplified h) N := by
  have hn' : (N:ℝ) < 16*2^h*x := by exact_mod_cast h1
  have h2' : (1:ℝ) ≤ hits (amplified h) N := by exact_mod_cast h2
  rw [frequency, div_pow]
  field_simp
  have hg := mul_le_mul_of_nonneg_left (hn'.le.trans
    (le_mul_of_one_le_right (by positivity) h2')) (show 0 ≤ r^h by positivity)
  linarith
/-- A single escaping orbit would force divergence of every empirical
dyadic gain moment of weight r>2. In particular for 2<r<4, all individual
thresholds have limiting densities with a finite weighted sum, while the
actual empirical weighted sums would diverge to infinity. -/
theorem escape_moment {x : ℕ} (hx : escapes x) {r : ℝ} (hr : 2 < r) :
    Tendsto (gainMoment r) atTop atTop := by
  have hp := escapes_pos hx
  have h2 : 1 < r/2 := (one_lt_div (by norm_num)).mpr hr
  have hh := tendsto_pow_atTop_atTop_of_one_lt h2
  apply tendsto_atTop.2
  intro B
  obtain ⟨k,hk⟩ := eventually_atTop.1 (hh.eventually (eventually_ge_atTop (B * (16*x))))
  filter_upwards [eventually_ge_atTop (8*2^k*x)] with N hN
  obtain ⟨h,h1,h2,h3,h4⟩ := greater_threshold hx hp hN
  have h5 : B ≤ (r/2)^h / (16*x) := (le_div_iff₀ (by positivity)).mpr (hk _ h1)
  have h6 := prefix_excess (k:=0) (r:=r) (by linarith) (Nat.zero_le _) h2
  simp [gainPrefix] at h6
  exact h5.trans ((excess_estimate hp (by omega) h3 h4 (by linarith)).trans h6)
end
end CollatzVisits

end Escape

section Moments

/-
# Escape and noncommutation of two natural limits

At weight 2 an unbounded orbit would force a strictly positive extra
term in the empirical sum, beyond the sum of the limiting densities.
Thus interchanging the limits here would itself settle boundedness.
-/
open CollatzConjecture Finset Filter
open scoped Classical Topology
namespace CollatzVisits
noncomputable section

def expectedGain (r : ℝ) := ∑' h : ℕ, r^h * gainDensity true h

def predictedPrefix (r : ℝ) (k : ℕ) := ∑ h ∈ range k, r^h * gainDensity true h

lemma prefix_limit (r : ℝ) (k : ℕ) :
    Tendsto (gainPrefix r k) atTop (𝓝 (predictedPrefix r k)) := by
  unfold gainPrefix predictedPrefix
  induction k with
  | zero => simp only [range_zero,sum_empty]; exact tendsto_const_nhds
  | succ k ih =>
    have hh := gainDensity_spec true k
    rw [access_ordinary] at hh
    simpa only [sum_range_succ] using ih.add (hh.const_mul (r^k))

lemma predicted_limit {r : ℝ} (hr : 0 ≤ r) (hr4 : r < 4) :
    Tendsto (predictedPrefix r) atTop (𝓝 (expectedGain r)) :=
  ((critical_ratio true hr).mpr hr4).hasSum.tendsto_sum_nat

theorem excess_ordinary {x : ℕ} (hx : escapes x) {B : ℝ}
    (hB : B < expectedGain 2 + 1/(16*x)) :
    ∀ᶠ N in atTop, B < gainMoment 2 N := by
  have hp := escapes_pos hx
  have hl := (predicted_limit (r:=2) (by norm_num) (by norm_num)).add_const ((1:ℝ)/(16*x))
  obtain ⟨k,hk⟩ := (hl.eventually (lt_mem_nhds hB)).exists
  have hh := ((prefix_limit 2 k).add_const ((1:ℝ)/(16*x))).eventually (lt_mem_nhds hk)
  filter_upwards [eventually_ge_atTop (8*2^k*x),hh] with N hN hn
  obtain ⟨h,h1,h2,h3,h4⟩ := greater_threshold hx hp hN
  have hv := excess_estimate hp (by omega) h3 h4 (by norm_num : (0:ℝ)≤2)
  rw [div_self (by norm_num),one_pow] at hv
  exact lt_of_lt_of_le hn ((add_le_add_right hv _).trans
    (prefix_excess (r:=2) (by norm_num) h1 h2))

theorem bounded_of_no_excess
    (he : ∀ ε : ℝ, 0 < ε → ∃ᶠ N in atTop, gainMoment 2 N ≤ expectedGain 2 + ε) :
    ∀ x : ℕ, ∃ K : ℕ, ∀ j : ℕ, collatzStep^[j] x ≤ K := by
  intro x
  by_contra! hx
  have hp := escapes_pos (x:=x) hx
  have hpos : (0:ℝ) < 1/(16*x) := by positivity
  have ht := he ((1/(16*x))/2) (by linarith)
  have hg := excess_ordinary (x:=x) hx (B:=expectedGain 2 + 1/(16*x)/2) (by linarith)
  obtain ⟨N,hN,hN'⟩ := (ht.and_eventually hg).exists
  exact hN'.not_ge hN

/-- It would suffice to prove convergence to the expected gain along
any cofinal subsequence of target heights. -/
theorem bounded_of_exchange {s : ℕ → ℕ} (hs : Tendsto s atTop atTop)
    (he : Tendsto (gainMoment 2 ∘ s) atTop (𝓝 (expectedGain 2))) :
    ∀ x : ℕ, ∃ K : ℕ, ∀ j : ℕ, collatzStep^[j] x ≤ K := by
  apply bounded_of_no_excess
  intro ε hε
  apply frequently_atTop.2
  intro K
  have hh := he.eventually (gt_mem_nhds (lt_add_of_pos_right (expectedGain 2) hε))
  obtain ⟨j,hj,hj'⟩ := ((hs.eventually (eventually_ge_atTop K)).and hh).exists
  exact ⟨s j,hj,hj'.le⟩
end
end CollatzVisits

end Moments

section Envelope

/-
# A uniform bound for moving thresholds

For every N, the empirical fraction of gain events has a common
exponentially decreasing envelope. Near the minimum height 2^h we
count sparse visits, and higher up we advance again by 64h steps.
-/
open CollatzConjecture Finset Filter
open scoped Classical Topology
namespace CollatzVisits
noncomputable section

lemma none_low {h N : ℕ} (hn : N ≤ 2^h) : hits (amplified h) N = 0 := by
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro y hy
  obtain ⟨hy,m,j,hm,rfl⟩ := mem_filter.mp hy
  have hlt := (mem_range.mp hy).trans_le hn
  by_cases hm0 : m = 0
  · rw [hm0,zero_course] at hm
    omega
  have hbound := Nat.le_mul_of_pos_right (2^h) (Nat.pos_of_ne_zero hm0)
  omega

def origins (N h : ℕ) := range (N/2^h + 1)

lemma origins_bound {N h : ℕ} (hN : 2^h ≤ N) : (origins N h).card * 2^h ≤ 2*N := by
  rw [origins,card_range,Nat.succ_mul]
  have := Nat.div_mul_le_self N (2^h)
  omega

lemma coarse_count {N h M : ℕ} (hn : N ≤ M) :
    hits (amplified h) N ≤ 2 * (visited (origins N h) M).card := by
  let R := visited (origins N h) M
  have hs : (range N).filter (amplified h) ⊆ R ∪ R.image (fun n ↦ 3*n+1) := by
    intro y hy
    obtain ⟨hy,m,j,hm,rfl⟩ := mem_filter.mp hy
    have hv := mem_range.mp hy
    have hr : m ∈ origins N h := mem_range.mpr (Nat.lt_succ_of_le
      ((Nat.le_div_iff_mul_le (by positivity)).mpr (by rw [mul_comm];exact (hm.trans hv).le)))
    obtain ⟨z,he|⟨he,hh⟩⟩ := ordinary_decomposition m j
    · exact mem_union_left _ (mem_visited.mpr ⟨hv.trans_le hn,m,hr,z,he.symm⟩)
    exact mem_union_right _ (mem_image.mpr ⟨T^[z] m,mem_visited.mpr ⟨by omega,m,hr,z,rfl⟩,hh.symm⟩)
  exact (card_le_card hs).trans ((card_union_le _ _).trans
    ((Nat.add_le_add_left card_image_le _).trans (by rw [two_mul])))

lemma coarse_high {N h : ℕ} (hn : 2^(65*h) ≤ N) :
    hits (amplified h) N * 2^h ≤ (12 + 256*h)*N := by
  have hh := (Nat.pow_le_pow_right (by decide : 0<2) (show h ≤ 65*h by omega)).trans hn
  have h1 := transfer_count (a:=h) (J:=64*h) (N:=N) (by rwa [show h+64*h=65*h by omega])
    (origins N h)
  have h2 := dense_small (s:=h) (u:=h) (a:=h) (N:=N) (by omega)
    ((Nat.pow_le_pow_right (by decide) (show 64*h ≤ 65*h by omega)).trans hn)
  have h3 := (coarse_count (h:=h) (le_refl N)).trans (Nat.mul_le_mul_left _ h1)
  have h4 := Nat.mul_le_mul_right (2^h) h3
  have h5 := Nat.mul_le_mul_right (64*h) (origins_bound hh)
  rw [← card_range (N/2^h+1),← show origins N h = range (N/2^h+1) from rfl] at h4
  nlinarith only [h4,h5,h2,origins_bound hh]

lemma coarse_mid {N h k : ℕ} (hk : h ≤ k) (hkh : k ≤ 65*h)
    (hn : N ≤ 2^k) (hN : 2^k ≤ 2*N) (h0 : 2^h ≤ N) :
    (hits (amplified h) N : ℚ) ≤
      (28*(85/88:ℚ)^h + 20000*((h:ℚ)^2+1)/2^h)*N := by
  have h1 := visited_bound (origins N h) k
  have h2 : (hits (amplified h) N : ℚ) ≤ 2*(visited (origins N h) (2^k)).card :=
    by exact_mod_cast coarse_count (h:=h) hn
  have h3 : (rate:ℚ)^k ≤ (85/88:ℚ)^h*(2*N) := by
    rw [show rate = (85/88:ℚ)*2 by norm_num [rate],mul_pow]
    exact mul_le_mul (pow_le_pow_of_le_one (by norm_num) (by norm_num) hk)
      (by exact_mod_cast hN) (by positivity) (by positivity)
  have h4 : ((origins N h).card:ℚ) ≤ 2*N/2^h := by
    rw [le_div_iff₀ (by positivity)]
    exact_mod_cast origins_bound h0
  have h5 : (k:ℚ) ≤ 65*h := by exact_mod_cast hkh
  have h6 := mul_le_mul h4 (pow_le_pow_left₀ (by positivity) h5 2) (by positivity) (by positivity)
  have h7 : 2*(2*N/2^h*(65*(h:ℚ))^2) ≤ 20000*((h:ℚ)^2+1)/2^h*N := by
    field_simp
    nlinarith
  linarith only [h1,h2,h3,h6,h7]

lemma uniform_access_bound (N h : ℕ) :
    frequency (amplified h) N ≤ 28*(85/88:ℝ)^h + 20000*((h:ℝ)^2+1)/2^h := by
  by_cases h0 : N ≤ 2^h
  · rw [frequency,none_low h0,Nat.cast_zero,zero_div]
    positivity
  have hP : 0 < N := lt_trans (by positivity) (lt_of_not_ge h0)
  rw [frequency,div_le_iff₀ (by positivity)]
  by_cases h1 : 2^(65*h) ≤ N
  · have h2 : (hits (amplified h) N:ℝ) * 2^h ≤ (12 + 256*(h:ℝ))*N :=
      by exact_mod_cast coarse_high h1
    have h3 : 12 + 256*(h:ℝ) ≤ 20000*((h:ℝ)^2+1) := by nlinarith [sq_nonneg ((h:ℝ)-1)]
    rw [add_mul]
    apply le_add_of_nonneg_of_le (by positivity)
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    exact h2.trans (mul_le_mul_of_nonneg_right h3 (by positivity))
  let k := Nat.log 2 N+1
  have hN : 2^k ≤ 2*N := by
    unfold k
    rw [pow_succ']
    exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ hP.ne')
  have hn : N < 2^k := Nat.lt_pow_succ_log_self (by decide : 1<2) N
  have hk : h ≤ k := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp
    ((le_of_not_ge h0).trans hn.le)
  have hkh : k ≤ 65*h := by
    apply Nat.succ_le_of_lt
    by_contra! hg
    exact h1 ((Nat.pow_le_pow_right (by decide) hg).trans (Nat.pow_log_le_self _ hP.ne'))
  have hh := Rat.cast_le (K:=ℝ) |>.mpr (coarse_mid hk hkh hn.le hN (le_of_not_ge h0))
  push_cast at hh
  exact hh
end
end CollatzVisits

end Envelope

section Interchange

/-
# An unconditional range of interchange between height and gain limits

The range 0≤r<88/85 is the one covered by the uniform sparse-visit
envelope. The endpoint r=2 is beyond this method.
-/
open CollatzConjecture Finset Filter
open scoped Classical Topology
namespace CollatzVisits
noncomputable section

def envelope (r : ℝ) (h : ℕ) :=
  28 * (r * (85/88))^h + 20000 * ((h:ℝ)^2 * (r/2)^h + (r/2)^h)

lemma envelope_summable {r : ℝ} (h0 : 0 ≤ r) (hr : r < 88 / 85) :
    Summable (envelope r) := by
  have h1 : ‖r/2‖ < 1 := by rw [Real.norm_of_nonneg (by positivity)]; linarith
  have h2 := summable_pow_mul_geometric_of_norm_lt_one 2 h1
  have h3 := summable_geometric_of_lt_one (by positivity : 0 ≤ r/2) (by linarith)
  have h4 := summable_geometric_of_lt_one (by positivity : 0 ≤ r * (85/88)) (by linarith)
  exact (h4.mul_left 28).add ((h2.add h3).mul_left 20000)

lemma dominated_term {r : ℝ} (h0 : 0 ≤ r) (N h : ℕ) :
    ‖r^h * frequency (amplified h) N‖ ≤ envelope r h := by
  rw [Real.norm_of_nonneg (by unfold frequency;positivity)]
  apply (mul_le_mul_of_nonneg_left (uniform_access_bound N h) (pow_nonneg h0 h)).trans
  rw [envelope,mul_pow,div_pow r]
  exact le_of_eq (by ring)

lemma finite_tsum (r : ℝ) (N : ℕ) :
    ∑' h : ℕ, r^h * frequency (amplified h) N = gainMoment r N := by
  apply tsum_eq_sum
  intro h hh
  have hn : N ≤ h := le_of_not_gt (mt mem_range.mpr hh)
  rw [frequency,none_low (hn.trans Nat.lt_two_pow_self.le),Nat.cast_zero,zero_div,mul_zero]

theorem empirical_gain_limit {r : ℝ} (h0 : 0 ≤ r) (hr : r < 88 / 85) :
    Tendsto (gainMoment r) atTop (𝓝 (expectedGain r)) := by
  let F (N h : ℕ) := r^h * frequency (amplified h) N
  let G (h : ℕ) := r^h * gainDensity true h
  have hh (h : ℕ) : Tendsto (fun N ↦ F N h) atTop (𝓝 (G h)) := by
    have hg := gainDensity_spec true h
    rw [access_ordinary] at hg
    exact hg.const_mul _
  have h1 := tendsto_tsum_of_dominated_convergence (f:=F) (g:=G)
    (envelope_summable h0 hr) hh (Eventually.of_forall (dominated_term h0))
  exact h1.congr' (Eventually.of_forall (finite_tsum r))
end
end CollatzVisits

end Interchange
