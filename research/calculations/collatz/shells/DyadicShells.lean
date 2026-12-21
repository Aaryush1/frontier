import TernaryTransport
import GainAsymptotics

/-! A finite rational test for boundedness by dyadic shell oscillations. -/

section Shell

/-
# Dyadic shell masses of the ternary law

Replacing y² by the square of the lower endpoint of its dyadic
shell makes a large difference to the behavior of the finite sums.
-/
open Filter Finset Real
open scoped Classical Topology
namespace CollatzVisits
noncomputable section
namespace Scales

def dyad (y : ℕ) := ((y:ℝ) / 2^(Nat.log 2 y))^2

lemma dyad_nonneg (y : ℕ) : 0 ≤ dyad y := sq_nonneg _

lemma dyad_lt (y : ℕ) : dyad y < 4 := by
  have h : (y:ℝ) < (2:ℝ)^(Nat.log 2 y+1) := by
    exact_mod_cast Nat.lt_pow_succ_log_self (by decide : 1<2) y
  have hu : (y:ℝ) / 2^(Nat.log 2 y) < 2 := by
    rw [div_lt_iff₀ (by positivity),←pow_succ']
    exact h
  rw [dyad,show (4:ℝ)=2^2 by norm_num]
  exact pow_lt_pow_left₀ hu (by positivity) (by decide)

lemma one_le_dyad {y : ℕ} (hy : 0<y) : 1 ≤ dyad y := by
  unfold dyad
  apply one_le_pow₀
  rw [one_le_div (by positivity)]
  exact_mod_cast Nat.pow_log_le_self 2 hy.ne'

def shellEntry (k y : ℕ) := dyad y * oddMass k y

def shellCredit (k x : ℕ) := dyad (oddState k x) * credit k x

def shellMass (k : ℕ) := ∑' x, shellCredit k x

def shellTest (k : ℕ) := ∑ y ∈ range (3^k), shellEntry k y

theorem shell_formula (k : ℕ) :
    shellTest k = ∑ y ∈ range (3^k),
      if Even y then 0 else (3:ℝ)^k * cellMass k y / 4^(Nat.log 2 y) := by
  unfold shellTest
  apply sum_congr rfl
  intro y hy
  rw [shellEntry,oddMass]
  split
  · rw [mul_zero]
  rename_i ho
  have h0 : 0<y := by rw [Nat.even_iff] at ho; omega
  rw [dyad,score,amplification,pointProb,Nat.mod_eq_of_lt (mem_range.mp hy),
    show (4:ℝ)=2^2 by norm_num,←pow_mul,mul_comm 2 (Nat.log 2 y),pow_mul]
  field_simp

theorem shell_rational (k : ℕ) : ∃ q : ℚ, shellTest k = q := by
  choose p hp using oddMass_rational k
  refine ⟨∑ y ∈ range (3^k), ((y:ℚ)/2^(Nat.log 2 y))^2*p y,?_⟩
  unfold shellTest shellEntry dyad
  simp_rw [hp]
  push_cast
  rfl

lemma shellEntry_nonneg (k y : ℕ) : 0 ≤ shellEntry k y :=
  mul_nonneg (dyad_nonneg _) (oddMass_nonneg _ _)

lemma shellEntry_upper (k y : ℕ) : shellEntry k y ≤ 4*oddMass k y :=
  mul_le_mul_of_nonneg_right (dyad_lt _).le (oddMass_nonneg _ _)

lemma shellEntry_summable (k : ℕ) : Summable (shellEntry k) :=
  Summable.of_nonneg_of_le (shellEntry_nonneg k) (shellEntry_upper k)
    ((oddMass_summable k).mul_left 4)

lemma shellCredit_nonneg (k x : ℕ) : 0 ≤ shellCredit k x :=
  mul_nonneg (dyad_nonneg _) (credit_nonneg _ _)

lemma shellCredit_upper (k x : ℕ) : shellCredit k x ≤ 4*credit k x :=
  mul_le_mul_of_nonneg_right (dyad_lt _).le (credit_nonneg _ _)

lemma shellCredit_lower (k x : ℕ) : credit k x ≤ shellCredit k x := by
  by_cases hx : Even x
  · simp [shellCredit,credit,hx]
  have hx0 : 0<x := by rw [Nat.even_iff] at hx;omega
  obtain ⟨t,_,ht⟩ := (oddState_spec k hx0).1
  exact le_mul_of_one_le_left (credit_nonneg _ _) (one_le_dyad (ht ▸ orbit_pos hx0 t))

lemma shellCredit_summable (k : ℕ) : Summable (shellCredit k) :=
  Summable.of_nonneg_of_le (shellCredit_nonneg k) (shellCredit_upper k)
    ((credit_summable k).mul_left 4)

lemma shell_decompose (k : ℕ) : shellMass k = ∑' y, shellEntry k y := by
  have he := weighted_identity k (fun y ↦ (1/4)*dyad y)
    (fun y ↦ mul_nonneg (by norm_num) (dyad_nonneg _))
    (fun y ↦ by linarith [dyad_lt y])
  simp_rw [mul_assoc,tsum_mul_left] at he
  exact (mul_left_cancel₀ (by norm_num : (1/4:ℝ)≠0) he.symm)

lemma shellMass_bound (k : ℕ) : shellMass k ≤ 4*survival 0 := by
  apply le_trans _ (mul_le_mul_of_nonneg_left (survival_anti (Nat.zero_le k)) (by norm_num : (0:ℝ)≤4))
  rw [survival,←tsum_mul_left]
  exact (shellCredit_summable _).tsum_le_tsum (shellCredit_upper _) ((credit_summable _).mul_left 4)

lemma shellTest_nonneg (k : ℕ) : 0 ≤ shellTest k :=
  sum_nonneg (fun _ _ ↦ shellEntry_nonneg _ _)

lemma shellTest_bound (k : ℕ) : shellTest k ≤ 4*survival k := by
  apply le_trans (sum_le_sum (s:=range (3^k)) (fun y _ ↦ shellEntry_upper k y))
  rw [←mul_sum]
  exact mul_le_mul_of_nonneg_left (head_bounds k).1 (by norm_num)

theorem shell_gap (k : ℕ) : 0 ≤ shellMass k - shellTest k ∧
    shellMass k - shellTest k ≤ 8/(3:ℝ)^k := by
  have hm := shellEntry_summable k
  rw [shell_decompose,shellTest,←hm.sum_add_tsum_nat_add (3^k),add_sub_cancel_left]
  refine ⟨tsum_nonneg fun i ↦ shellEntry_nonneg _ _,?_⟩
  have ho := oddMass_summable k
  have h := ((summable_nat_add_iff (3^k)).mpr hm).tsum_le_tsum
    (fun i ↦ shellEntry_upper k (i+3^k)) (((summable_nat_add_iff (3^k)).mpr ho).mul_left 4)
  apply h.trans
  rw [tsum_mul_left]
  have hv := (head_bounds k).2
  rw [survival_identity,←ho.sum_add_tsum_nat_add (3^k),headMass] at hv
  apply le_trans (mul_le_mul_of_nonneg_left (le_of_add_le_add_left hv) (by norm_num : (0:ℝ)≤4))
  exact le_of_eq (by ring)

end Scales
end
end CollatzVisits

end Shell

section ShellStep

/-
# Over a fixed gap q, squared mantissas either grow by a common
factor or cross a dyadic boundary. No orbit can avoid all crossings.
-/
open Filter Finset Real
open scoped Classical Topology
namespace CollatzVisits
noncomputable section
namespace Scales

lemma shellCredit_exact {x : ℕ} (hx : ¬Even x) (k : ℕ) :
    ∃ n : ℕ, shellCredit k x = (9:ℝ)^k/4^n := by
  have hx0 : 0<x := by rw [Nat.even_iff] at hx;omega
  obtain ⟨t,ht,he⟩ := (oddState_spec k hx0).1
  refine ⟨t+Nat.log 2 (T^[t] x),?_⟩
  have h0 := orbit_pos hx0 t
  rw [shellCredit,←he,dyad,←ht,credit_exact hx t,pow_add,
    show (4:ℝ)=2^2 by norm_num,show (9:ℝ)=3^2 by norm_num]
  simp_rw [←pow_mul,mul_comm 2 (odds t x),mul_comm 2 t,mul_comm 2 (Nat.log 2 (T^[t] x)),pow_mul]
  field_simp

def gainStep (p q : ℕ) := (9:ℝ)^q/4^p

lemma gainStep_small {ε : ℝ} (he : 0<ε) :
    ∃ p q : ℕ, 0<q ∧ 1<gainStep p q ∧ gainStep p q < 1+ε := by
  obtain ⟨m,q,h0,hq⟩ := fine (log (1+ε)/2)
    (half_pos (log_pos (show 1<1+ε by linarith)))
  have hq0 : 0<q := by
    by_contra! h
    rw [show q=0 by omega,Nat.cast_zero,zero_mul] at h0
    exact h0.not_ge (sub_nonpos.mpr (mul_nonneg (Nat.cast_nonneg _) up_pos.le))
  have ha : gainStep (m+q) q = exp (2*(q*down-m*up)) := by
    unfold gainStep up down
    rw [log_div (by norm_num) (by norm_num),
      show (2:ℝ)*(q*(log 3-log 2)-m*log 2) = q*log 9-(↑(m+q:ℕ):ℝ)*log 4 by
        rw [show (9:ℝ)=3^2 by norm_num,show (4:ℝ)=2^2 by norm_num,log_pow,log_pow]
        push_cast
        ring,exp_sub,exp_nat_mul,exp_nat_mul,exp_log (by norm_num),exp_log (by norm_num)]
  refine ⟨m+q,q,hq0,?_,?_⟩
  · rw [ha]
    exact one_lt_exp_iff.mpr (mul_pos (by norm_num) h0)
  rw [ha,←exp_log (show 0<1+ε by linarith)]
  exact exp_lt_exp.mpr (by linarith)

lemma shellCredit_near (i j x : ℕ) (hij : i≤j) (hx : ¬Even x) :
    shellCredit j x < 4*shellCredit i x := by
  have hp : 0<credit j x := by
    rw [credit]
    rw [if_neg hx]
    have hx0 : 0<x := by rw [Nat.even_iff] at hx;omega
    apply div_pos _ (by positivity)
    apply prod_pos
    intro k _
    obtain ⟨t,_,ht⟩ := (oddState_spec k hx0).1
    have hh : 0<oddState k x := ht ▸ orbit_pos hx0 t
    unfold retain
    positivity
  exact (mul_lt_mul_of_pos_right (dyad_lt _) hp).trans_le
    (mul_le_mul_of_nonneg_left ((credit_anti _ hij).trans (shellCredit_lower _ _)) (by norm_num))

lemma shellGap_split (k x p q : ℕ) (ha : 1<gainStep p q) :
    shellCredit (k+q) x = gainStep p q * shellCredit k x ∨
    4*shellCredit (k+q) x ≤ gainStep p q * shellCredit k x := by
  by_cases he : Even x
  · left
    simp [shellCredit,credit,he]
  obtain ⟨n,hn⟩ := shellCredit_exact he k
  obtain ⟨m,hm⟩ := shellCredit_exact he (k+q)
  have h : gainStep p q * shellCredit k x = (9:ℝ)^(k+q) / 4^(n+p) := by
    rw [gainStep,hn,pow_add,pow_add]
    ring
  rw [h,hm]
  rcases lt_trichotomy m (n+p) with hlt|heq|hgt
  · exfalso
    have h1 : (4:ℝ)^(m+1) ≤ 4^(n+p) := pow_le_pow_right₀ (by norm_num) hlt
    have h2 : 4*((9:ℝ)^(k+q) / 4^(n+p)) ≤ (9:ℝ)^(k+q) / 4^m := by
      rw [←mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
      rw [pow_succ] at h1
      nlinarith [mul_le_mul_of_nonneg_left h1 (show 0≤(9:ℝ)^(k+q) by positivity)]
    rw [←h,←hm] at h2
    have hh := shellCredit_near k (k+q) x (by omega) he
    exact hh.not_ge ((mul_le_mul_of_nonneg_left
      (le_mul_of_one_le_left (shellCredit_nonneg _ _) ha.le) (by norm_num : (0:ℝ)≤4)).trans h2)
  · left;rw [heq]
  right
  have h1 : (4:ℝ)^(n+p+1) ≤ 4^m := pow_le_pow_right₀ (by norm_num) hgt
  rw [←mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  rw [pow_succ] at h1
  nlinarith [mul_le_mul_of_nonneg_left h1 (show 0≤(9:ℝ)^(k+q) by positivity)]

lemma shellGap_le (k x p q : ℕ) (ha : 1<gainStep p q) :
    shellCredit (k+q) x ≤ gainStep p q * shellCredit k x := by
  rcases shellGap_split k x p q ha with h|h
  · exact h.le
  linarith [shellCredit_nonneg (k+q) x]

end Scales
end
end CollatzVisits

end ShellStep

section ShellDrops

/-
# An unbounded trajectory forces repeated definite drops in shell mass
-/
open Filter Finset Real CollatzConjecture
open scoped Classical Topology
namespace CollatzVisits
noncomputable section
namespace Scales

lemma enduring_shell (hb : ¬(∀ x : ℕ, ∃ K : ℕ, ∀ j : ℕ, collatzStep^[j] x ≤ K)) :
    ∃ (x : ℕ) (c : ℝ), 0 < c ∧ ∀ k, c ≤ shellCredit k x := by
  have h : ∃ x, 0 < finalCredit x := by
    by_contra! hn
    have he (x) : finalCredit x = 0 := le_antisymm (hn _) (finalCredit_nonneg _)
    apply hb
    rw [bounded_iff_survival]
    have hu := survival_limit
    simp_rw [residual_identity,he,tsum_zero] at hu
    exact hu
  obtain ⟨x,hx⟩ := h
  refine ⟨x,finalCredit x,hx,fun k ↦ ?_⟩
  apply le_trans _ (shellCredit_lower _ _)
  exact ciInf_le (show BddBelow (Set.range (fun i ↦ credit i x)) from
      ⟨0,by rintro _ ⟨i,rfl⟩;exact credit_nonneg i x⟩) k

lemma shellCredit_cap (k x : ℕ) : shellCredit k x ≤ 4*survival 0 :=
  ((shellCredit_summable k).le_tsum x (fun _ _ ↦ shellCredit_nonneg _ _)).trans
    (shellMass_bound k)

lemma shell_wrap {c : ℝ} {x p q : ℕ} (hc : 0 < c) (hx : ∀ k, c ≤ shellCredit k x)
    (ha : 1 < gainStep p q) :
    ∃ L : ℕ, ∀ k : ℕ, ∃ i < L,
      4*shellCredit (k+i*q+q) x ≤ gainStep p q*shellCredit (k+i*q) x := by
  obtain ⟨L,hL⟩ := pow_unbounded_of_one_lt (4*survival 0/c) ha
  refine ⟨L,fun k ↦ ?_⟩
  by_contra! hn
  have he (i : ℕ) (hi : i≤L) :
      shellCredit (k+i*q) x = gainStep p q^i * shellCredit k x := by
    induction i with
    | zero => simp
    | succ i ih =>
      have hs := (shellGap_split (k+i*q) x p q ha).resolve_right ((hn i hi).not_ge)
      rw [Nat.succ_mul,←add_assoc,hs,ih (by omega),pow_succ',mul_assoc]
  have hu := shellCredit_cap (k+L*q) x
  rw [he L le_rfl] at hu
  exact (div_lt_iff₀ hc).mp hL |>.not_ge
    ((mul_le_mul_of_nonneg_left (hx k) (pow_nonneg (by linarith) _)).trans hu)

lemma shell_sum_gap {k p q : ℕ} (ha : 1 < gainStep p q) (x : ℕ) :
    gainStep p q*shellCredit k x - shellCredit (k+q) x ≤
      gainStep p q*shellMass k - shellMass (k+q) := by
  have h1 := (shellCredit_summable k).mul_left (gainStep p q)
  have h2 := shellCredit_summable (k+q)
  have ht := (h1.sub h2).le_tsum x (fun i _ ↦ sub_nonneg.mpr (shellGap_le k i p q ha))
  rw [h1.tsum_sub h2,tsum_mul_left] at ht
  exact ht

lemma shell_mass_drops (hb : ¬(∀ x : ℕ, ∃ K : ℕ, ∀ j : ℕ, collatzStep^[j] x ≤ K)) :
    ∃ (q L : ℕ) (c : ℝ), 0 < q ∧ 0 < c ∧ ∀ k : ℕ, ∃ i < L,
      c ≤ shellMass (k+i*q) - shellMass (k+i*q+q) := by
  obtain ⟨x,c,hc,hx⟩ := enduring_shell hb
  have h0 := survival_nonneg 0
  obtain ⟨p,q,hq,ha,hu⟩ := gainStep_small (ε:=c/(4*(4*survival 0+1))) (by positivity)
  have ha' : (gainStep p q-1)*(4*survival 0) ≤ c/4 := by
    have hv := (lt_div_iff₀ (show 0 < 4*(4*survival 0+1) by positivity)).mp
      (show gainStep p q-1 < c/(4*(4*survival 0+1)) by linarith)
    linarith
  obtain ⟨L,hL⟩ := shell_wrap hc hx ha
  refine ⟨q,L,c/2,hq,half_pos hc,fun k ↦ ?_⟩
  obtain ⟨i,hi,hh⟩ := hL k
  refine ⟨i,hi,?_⟩
  have hg := shell_sum_gap (k:=k+i*q) ha x
  have hw := (mul_le_mul_of_nonneg_left (shellMass_bound (k+i*q))
    (sub_nonneg.mpr ha.le)).trans ha'
  have hz := (hx (k+i*q)).trans (le_mul_of_one_le_left (shellCredit_nonneg _ _) ha.le)
  linarith

end Scales
end
end CollatzVisits

end ShellDrops

section ShellLimit

/-
# A criterion requiring only long stretches of small downward variation

The negation of boundedness would force downward jumps of fixed size
at bounded gaps. Existence of a limit alone is already sufficient.
-/
open Filter Finset Real CollatzConjecture
open scoped Classical Topology
namespace CollatzVisits
noncomputable section
namespace Scales

lemma shell_downward (hb : ¬(∀ x : ℕ, ∃ K : ℕ, ∀ j : ℕ, collatzStep^[j] x ≤ K)) :
    ∃ (q L K : ℕ) (c : ℝ), 0 < q ∧ 0 < c ∧ ∀ k ≥ K, ∃ i < L,
      c ≤ shellTest (k+i*q) - shellTest (k+i*q+q) := by
  obtain ⟨q,L,c,hq,hc,h⟩ := shell_mass_drops hb
  have he : Tendsto (fun k : ℕ ↦ 8/(3:ℝ)^k) atTop (𝓝 0) := by
    simp_rw [div_eq_mul_inv,←inv_pow]
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 3⁻¹)
      (by norm_num : (3:ℝ)⁻¹ < 1)).const_mul 8
  obtain ⟨K,hK⟩ := eventually_atTop.1 (he.eventually (gt_mem_nhds (half_pos hc)))
  refine ⟨q,L,K,c/2,hq,half_pos hc,fun k hk ↦ ?_⟩
  obtain ⟨i,hi,hd⟩ := h k
  refine ⟨i,hi,?_⟩
  have hu := (shell_gap (k+i*q)).2.trans_lt (hK _ (by omega))
  linarith [(shell_gap (k+i*q+q)).1]

lemma one_drop (u : ℕ → ℝ) {c : ℝ} {j q : ℕ} (hq : 0 < q)
    (hd : c ≤ u j - u (j+q)) : ∃ i < q, c/q ≤ u (j+i) - u (j+i+1) := by
  by_contra! h
  have hs : ∑ i ∈ range q, (u (j+i)-u (j+i+1)) < ∑ _i ∈ range q, c/(q:ℝ) :=
    sum_lt_sum_of_nonempty (nonempty_range_iff.mpr hq.ne') (fun i hi ↦ h i (mem_range.mp hi))
  have hu := sum_range_sub' (f:=fun i ↦ u (j+i)) q
  simp_rw [←add_assoc,add_zero] at hu
  have hq0 : (q:ℝ) ≠ 0 := by positivity
  rw [hu,sum_const,card_range,nsmul_eq_mul,mul_div_cancel₀ _ hq0] at hs
  exact hs.not_ge hd

theorem frequent_drops (hb : ¬(∀ x : ℕ, ∃ K : ℕ, ∀ j : ℕ, collatzStep^[j] x ≤ K)) :
    ∃ (L K : ℕ) (ε : ℝ), 0 < ε ∧ ∀ k ≥ K, ∃ t < L,
      ε ≤ shellTest (k+t)-shellTest (k+t+1) := by
  obtain ⟨q,L,K,c,hq,hc,h⟩ := shell_downward hb
  refine ⟨L*q,K,c/q,by positivity,fun k hk ↦ ?_⟩
  obtain ⟨i,hi,hd⟩ := h k hk
  obtain ⟨j,hj,hj'⟩ := one_drop _ hq hd
  have he : i*q+q ≤ L*q := by rw [←Nat.succ_mul]; exact Nat.mul_le_mul_right _ hi
  refine ⟨i*q+j,by omega,?_⟩
  rwa [←add_assoc]

lemma bounded_shell (h : ∀ x : ℕ, ∃ K : ℕ, ∀ j : ℕ, collatzStep^[j] x ≤ K) :
    Tendsto shellTest atTop (𝓝 0) := by
  have hh := (survival_vanishes h).const_mul 4
  rw [mul_zero] at hh
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hh
    shellTest_nonneg shellTest_bound

theorem bounded_iff_stretches :
    (∀ x : ℕ, ∃ K : ℕ, ∀ j : ℕ, collatzStep^[j] x ≤ K) ↔
    (∀ ε : ℝ, 0 < ε → ∀ L K : ℕ, ∃ k ≥ K, ∀ t < L,
       shellTest (k+t)-shellTest (k+t+1) < ε) := by
  constructor
  · intro h ε he L K
    obtain ⟨j,hj⟩ := eventually_atTop.1 ((bounded_shell h).eventually (gt_mem_nhds he))
    refine ⟨K+j,by omega,fun t _ ↦ ?_⟩
    exact (sub_le_self _ (shellTest_nonneg _)).trans_lt (hj _ (by omega))
  intro h
  by_contra hb
  obtain ⟨L,K,ε,he,hf⟩ := frequent_drops hb
  obtain ⟨k,hk,hs⟩ := h _ he L K
  obtain ⟨t,ht,hd⟩ := hf k hk
  exact hd.not_gt (hs t ht)

theorem bounded_iff_shell_converges :
    (∀ x : ℕ, ∃ K : ℕ, ∀ j : ℕ, collatzStep^[j] x ≤ K) ↔
    ∃ b : ℝ, Tendsto shellTest atTop (𝓝 b) := by
  refine ⟨fun h ↦ ⟨0,bounded_shell h⟩,?_⟩
  rintro ⟨b,h⟩
  apply bounded_iff_stretches.mpr
  intro ε he L K
  have hh := h.sub (h.comp (tendsto_add_atTop_nat 1))
  rw [sub_self] at hh
  obtain ⟨j,hj⟩ := eventually_atTop.1 (hh.eventually (gt_mem_nhds he))
  exact ⟨K+j,by omega,fun t _ ↦ hj (K+j+t) (by omega)⟩

end Scales
end
end CollatzVisits

end ShellLimit

section ShellAverage

/-
# An averaged variation criterion with a positive gap under escape
-/
open Filter Finset Real CollatzConjecture
open scoped Classical Topology
namespace CollatzVisits
noncomputable section
namespace Scales

def movement (k : ℕ) := |shellTest k-shellTest (k+1)|

def shellVariation (n : ℕ) := (n:ℝ)⁻¹ * ∑ i ∈ range n, movement i

lemma movement_nonneg (k : ℕ) : 0 ≤ movement k := abs_nonneg _

lemma shell_accumulate {L K : ℕ} {ε : ℝ}
    (hf : ∀ k ≥ K, ∃ t < L, ε ≤ shellTest (k+t)-shellTest (k+t+1)) (m : ℕ) :
    m*ε ≤ ∑ i ∈ range (K+m*L), movement i := by
  induction m with
  | zero => rw [Nat.cast_zero,zero_mul]; exact sum_nonneg fun _ _ ↦ movement_nonneg _
  | succ m ih =>
    obtain ⟨t,ht,hd⟩ := hf (K+m*L) (by omega)
    rw [Nat.succ_mul,←add_assoc,sum_range_add,Nat.cast_succ,add_mul,one_mul]
    apply add_le_add ih
    exact (hd.trans (le_abs_self _)).trans
      (single_le_sum (f:=fun i ↦ movement (K+m*L+i)) (fun _ _ ↦ movement_nonneg _)
        (mem_range.mpr ht))

lemma variation_gap (hb : ¬(∀ x : ℕ, ∃ K : ℕ, ∀ j : ℕ, collatzStep^[j] x ≤ K)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop, δ ≤ shellVariation n := by
  obtain ⟨L,K,ε,he,hf⟩ := frequent_drops hb
  have hL : 0 < L := by obtain ⟨t,ht,_⟩ := hf K le_rfl;omega
  refine ⟨ε/(4*L),by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (2*(K+L))] with n hn
  let m := n/(2*L)
  have hl : 0 < 2*L := by omega
  have h1 : m*(2*L) ≤ n := Nat.div_mul_le_self _ _
  have h2 : n < (2*L)*(m+1) := Nat.lt_mul_div_succ _ hl
  have h3 : 0 < m := (Nat.div_pos (by omega) hl)
  have h4 : K+m*L ≤ n := by nlinarith
  have h5 : n ≤ 4*L*m := by nlinarith [Nat.mul_le_mul_right L h3]
  have h6 := (shell_accumulate hf m).trans
    (sum_le_sum_of_subset_of_nonneg (range_mono h4) (fun _ _ _ ↦ movement_nonneg _))
  have hn' : 0 < n := by omega
  rw [shellVariation,←div_eq_inv_mul,div_le_div_iff₀ (by positivity) (by positivity)]
  have h7 : (n:ℝ) ≤ 4*L*m := by exact_mod_cast h5
  exact (mul_le_mul_of_nonneg_left h7 he.le).trans
    ((le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_right h6 (by positivity)))

lemma variation_zero (h : ∀ x : ℕ, ∃ K : ℕ, ∀ j : ℕ, collatzStep^[j] x ≤ K) :
    Tendsto shellVariation atTop (𝓝 0) := by
  have hh := bounded_shell h
  have hv := (hh.sub (hh.comp (tendsto_add_atTop_nat 1))).abs
  rw [sub_zero,abs_zero] at hv
  exact hv.cesaro

theorem bounded_iff_variation :
    (∀ x : ℕ, ∃ K : ℕ, ∀ j : ℕ, collatzStep^[j] x ≤ K) ↔
    ∀ ε : ℝ, 0 < ε → ∀ K : ℕ, ∃ n ≥ K, shellVariation n < ε := by
  constructor
  · intro h ε he K
    exact ((eventually_ge_atTop K).and ((variation_zero h).eventually (gt_mem_nhds he))).exists
  intro h
  by_contra hb
  obtain ⟨δ,hd,hv⟩ := variation_gap hb
  obtain ⟨K,hK⟩ := eventually_atTop.1 hv
  obtain ⟨n,hn,hu⟩ := h _ hd K
  exact hu.not_ge (hK n hn)

end Scales
end
end CollatzVisits

end ShellAverage

section Truncated

/-
# A uniformly small potential for measuring jumps of dyadic shell weights

For each nonnegative contribution w and parameter η > 0 use
ηw + min(w, η). Its sum over all seeds is uniformly small as η ↓ 0.
-/
open Filter Finset Real
open scoped Classical Topology
namespace CollatzVisits
noncomputable section
namespace Scales

def cutValue (η w : ℝ) := η*w + min w η

def cutWeight (η : ℝ) (k x : ℕ) := cutValue η (shellCredit k x)

def cutMass (η : ℝ) (k : ℕ) := ∑' x, cutWeight η k x

def cutLimit (η : ℝ) := ∑' x : ℕ, cutValue η (4*(1/(x:ℝ)^2))

variable {η w : ℝ}

lemma cutValue_nonneg (he : 0 ≤ η) (hw : 0 ≤ w) : 0 ≤ cutValue η w :=
  add_nonneg (mul_nonneg he hw) (le_min hw he)

lemma cutValue_mono (he : 0 ≤ η) : Monotone (cutValue η) :=
  fun _ _ h ↦ add_le_add (mul_le_mul_of_nonneg_left h he) (min_le_min_right η h)

lemma cutValue_upper (η w : ℝ) : cutValue η w ≤ (η+1)*w := by
  rw [cutValue,add_mul,one_mul]
  exact add_le_add le_rfl (min_le_left _ _)

lemma cutWeight_nonneg (he : 0 ≤ η) (k x : ℕ) : 0 ≤ cutWeight η k x :=
  cutValue_nonneg he (shellCredit_nonneg _ _)

lemma cutWeight_summable (he : 0 ≤ η) (k : ℕ) : Summable (cutWeight η k) :=
  Summable.of_nonneg_of_le (cutWeight_nonneg he k) (fun _ ↦ cutValue_upper _ _)
    ((shellCredit_summable k).mul_left (η+1))

lemma cutMass_nonneg (he : 0 ≤ η) (k : ℕ) : 0 ≤ cutMass η k :=
  tsum_nonneg (cutWeight_nonneg he _)

lemma cutLimit_summable (he : 0 ≤ η) :
    Summable (fun x : ℕ ↦ cutValue η (4*(1/(x:ℝ)^2))) :=
  Summable.of_nonneg_of_le (fun _ ↦ cutValue_nonneg he (by positivity))
    (fun _ ↦ cutValue_upper _ _)
    (((Real.summable_one_div_nat_pow.mpr (by decide : 1<2)).mul_left 4).mul_left (η+1))

lemma cutMass_le (he : 0 ≤ η) (k : ℕ) : cutMass η k ≤ cutLimit η :=
  (cutWeight_summable he k).tsum_le_tsum (fun x ↦ cutValue_mono he
    ((shellCredit_upper k x).trans (mul_le_mul_of_nonneg_left (credit_bound k x) (by norm_num))))
    (cutLimit_summable he)

lemma cutLimit_tends : Tendsto (fun n : ℕ ↦ cutLimit ((1/2:ℝ)^n)) atTop (𝓝 0) := by
  have h0 := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num : (1/2:ℝ) < 1)
  have hh : Tendsto (fun n : ℕ ↦ ∑' x : ℕ, cutValue ((1/2:ℝ)^n) (4*(1/(x:ℝ)^2)))
      atTop (𝓝 (∑' _x : ℕ, (0:ℝ))) := by
    apply tendsto_tsum_of_dominated_convergence
      (((Real.summable_one_div_nat_pow.mpr (by decide : 1<2)).mul_left 4).mul_left 2)
    · intro x
      have hw : 0 ≤ 4*(1/(x:ℝ)^2) := by positivity
      have h := (h0.mul_const (4*(1/(x:ℝ)^2))).add
        ((tendsto_const_nhds (x:=4*(1/(x:ℝ)^2))).min h0)
      rw [zero_mul,min_eq_right hw,add_zero] at h
      exact h
    refine Eventually.of_forall fun n x ↦ ?_
    rw [Real.norm_eq_abs,abs_of_nonneg (cutValue_nonneg (by positivity) (by positivity))]
    apply (cutValue_upper _ _).trans
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have hv := pow_le_one₀ (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1/2:ℝ) ≤ 1) (n:=n)
    linarith
  simp only [tsum_zero] at hh
  exact hh

lemma cutMass_small {ε : ℝ} (he : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ k, cutMass η k < ε := by
  obtain ⟨n,hn⟩ := (cutLimit_tends.eventually (gt_mem_nhds he)).exists
  exact ⟨(1/2:ℝ)^n,by positivity,fun k ↦ (cutMass_le (by positivity) k).trans_lt hn⟩

end Scales
end
end CollatzVisits

end Truncated

section CutLoss

/-
# The cost of a failure to increase

A jump deficit of size t advances either through small weights, where
the potential captures the entire deficit, or through a large weight
dropping by a factor of at least four from its reference value.
-/
open Filter Finset Real
open scoped Classical Topology
namespace CollatzVisits
noncomputable section
namespace Scales

variable {a η w z t : ℝ}

lemma cut_gap_pos (he : 0 ≤ η) (ha : 1 ≤ a) (hz : z ≤ a*w) :
    0 ≤ a*cutValue η w - cutValue η z := by
  rw [cutValue,cutValue,mul_add,mul_left_comm a η]
  apply sub_nonneg.mpr
  apply add_le_add (mul_le_mul_of_nonneg_left hz he)
  rcases le_total w η with h|h
  · rw [min_eq_left h]
    exact (min_le_left _ _).trans hz
  rw [min_eq_right h]
  exact (min_le_right _ _).trans (le_mul_of_one_le_left he ha)

lemma cut_gap_capture (he : 0 ≤ η) (ha : 1 ≤ a) (hw : 0 ≤ w)
    (hs : z = a*w ∨ 4*z ≤ a*w) :
    a*w-z ≤ a*cutValue η w - cutValue η z ∨
    η^2/2 ≤ a*cutValue η w - cutValue η z := by
  rcases hs with h|h
  · left
    rw [h,sub_self]
    exact cut_gap_pos he ha le_rfl
  have hv : 0 ≤ a*w := mul_nonneg (by linarith) hw
  have hz : z ≤ a*w := by linarith
  rw [cutValue,cutValue,mul_add,mul_left_comm a η]
  rcases le_total w η with h0|h0
  · left
    rw [min_eq_left h0]
    linarith [min_le_left z η,mul_le_mul_of_nonneg_left hz he]
  right
  rw [min_eq_right h0]
  have hh := mul_le_mul_of_nonneg_left (h0.trans (le_mul_of_one_le_left hw ha)) he
  have hu := mul_le_mul_of_nonneg_left h he
  linarith [sq_nonneg η,le_mul_of_one_le_left he ha,min_le_right z η]

lemma cut_loss {k p q : ℕ} (he : 0 ≤ η) (ha : 1 < gainStep p q)
    (ht : t ≤ η^2/2) (hd : t ≤ gainStep p q*shellMass k - shellMass (k+q)) :
    t ≤ gainStep p q*cutMass η k - cutMass η (k+q) := by
  let f := fun x ↦ gainStep p q*shellCredit k x - shellCredit (k+q) x
  let g := fun x ↦ gainStep p q*cutWeight η k x - cutWeight η (k+q) x
  have hf : Summable f :=
    ((shellCredit_summable k).mul_left _).sub (shellCredit_summable (k+q))
  have hg : Summable g :=
    ((cutWeight_summable he k).mul_left _).sub (cutWeight_summable he (k+q))
  have hn (x : ℕ) : 0 ≤ g x :=
    cut_gap_pos he ha.le (shellGap_le k x p q ha)
  have hv : (∑' x, g x) = gainStep p q*cutMass η k - cutMass η (k+q) := by
    unfold g cutMass
    rw [((cutWeight_summable he k).mul_left _).tsum_sub
      (cutWeight_summable he (k+q)),tsum_mul_left]
  rw [←hv]
  by_cases hh : ∀ x, f x ≤ g x
  · apply le_trans _ (hf.tsum_le_tsum hh hg)
    unfold f
    rw [((shellCredit_summable k).mul_left _).tsum_sub (shellCredit_summable (k+q)),tsum_mul_left]
    exact hd
  push Not at hh
  obtain ⟨x,hx⟩ := hh
  have hu := (cut_gap_capture he ha.le (shellCredit_nonneg k x)
    (shellGap_split k x p q ha)).resolve_left hx.not_ge
  exact (ht.trans hu).trans (hg.le_tsum x (fun i _ ↦ hn i))

lemma cut_drift {c : ℝ} {x : ℕ} (hc : 0 < c) (hx : ∀ k, c ≤ shellCredit k x)
    {δ : ℝ} (hd : 0 < δ) :
    ∃ (q : ℕ) (t : ℝ) (V : ℕ → ℝ), 0 < q ∧ 0 < t ∧
      (∃ B : ℝ, ∀ k, 0 ≤ V k ∧ V k ≤ B) ∧
      ∀ k, 0 ≤ δ + V k - V (k+q) ∧
        (shellMass (k+q)-shellMass k ≤ t → 1 ≤ δ + V k - V (k+q)) := by
  obtain ⟨η,he,h⟩ := cutMass_small (ε:=δ*c/2) (by positivity)
  obtain ⟨p,q,hq,ha,hu⟩ := gainStep_small (ε:=η^2/c) (by positivity)
  let t := (gainStep p q-1)*c/2
  have ht : 0 < t := half_pos (mul_pos (sub_pos.mpr ha) hc)
  have ht' : t ≤ η^2/2 := by
    have hh := (lt_div_iff₀ hc).mp (show gainStep p q-1 < η^2/c by linarith)
    unfold t
    linarith
  refine ⟨q,t,(fun k ↦ cutMass η k/t),hq,ht,⟨(δ*c/2)/t,fun k ↦
    ⟨div_nonneg (cutMass_nonneg he.le _) ht.le,div_le_div_of_nonneg_right (h k).le ht.le⟩⟩,?_⟩
  intro k
  have hb : (gainStep p q-1)*cutMass η k ≤ δ*t := by
    have hh := mul_le_mul_of_nonneg_left (h k).le (sub_nonneg.mpr ha.le)
    unfold t
    linarith
  have hh : 0 ≤ gainStep p q*shellMass k - shellMass (k+q) := by
    apply sub_nonneg.mpr
    rw [shellMass,shellMass,←tsum_mul_left]
    exact (shellCredit_summable _).tsum_le_tsum (fun i ↦ shellGap_le k i p q ha)
      ((shellCredit_summable k).mul_left _)
  have hi : δ + cutMass η k/t - cutMass η (k+q)/t =
      (δ*t + cutMass η k - cutMass η (k+q))/t := by field_simp
  rw [hi]
  constructor
  · apply div_nonneg _ ht.le
    linarith [cut_loss he.le ha (show 0 ≤ η^2/2 by positivity) hh]
  intro hsmall
  rw [le_div_iff₀ ht,one_mul]
  have hM : c ≤ shellMass k :=
    (hx k).trans ((shellCredit_summable k).le_tsum x (fun _ _ ↦ shellCredit_nonneg _ _))
  have hu' : t ≤ gainStep p q*shellMass k - shellMass (k+q) := by
    unfold t at *
    linarith [mul_le_mul_of_nonneg_left hM (sub_nonneg.mpr ha.le)]
  linarith [cut_loss he.le ha ht' hu']

end Scales
end
end CollatzVisits

end CutLoss

section BandCount

/-
# Uniformly bounding visits to a narrow band over a moving window
-/
open Filter Finset Real CollatzConjecture
open scoped Classical Topology
namespace CollatzVisits
noncomputable section
namespace Scales

def inBand (b t y : ℝ) := b ≤ y ∧ y < b+t

def countBand (f : ℕ → ℝ) (b t : ℝ) (j n : ℕ) :=
  ((range n).filter fun i ↦ inBand b t (f (j+i))).card

lemma countBand_sum (f : ℕ → ℝ) (b t : ℝ) (j n : ℕ) :
    (countBand f b t j n:ℝ) = ∑ i ∈ range n, if inBand b t (f (j+i)) then (1:ℝ) else 0 := by
  rw [countBand,←sum_filter]
  simp

lemma boundary_cost (V : ℕ → ℝ) {B : ℝ} (hV : ∀ i, 0 ≤ V i ∧ V i ≤ B) (q j n : ℕ) :
    ∑ i ∈ range n, (V (j+i)-V (j+i+q)) ≤ q*B := by
  have h := sum_range_add (fun i ↦ V (j+i)) q n
  rw [add_comm q n,sum_range_add] at h
  simp_rw [show ∀ i, j+(q+i) = j+i+q by intro i; omega] at h
  have hu : (∑ i ∈ range q, V (j+i)) ≤ q*B := by
    simpa using (sum_le_sum (s:=range q) (f:=fun i ↦ V (j+i)) (g:=fun _ ↦ B)
      (fun i _ ↦ (hV _).2))
  have hl : 0 ≤ ∑ i ∈ range q, V (j+(n+i)) := sum_nonneg fun i _ ↦ (hV _).1
  rw [sum_sub_distrib]
  linarith

lemma countBand_bound {V f : ℕ → ℝ} {δ B b t : ℝ} {q : ℕ}
    (hV : ∀ i, 0 ≤ V i ∧ V i ≤ B)
    (hh : ∀ i, (if inBand b t (f i) then (1:ℝ) else 0) ≤ δ + V i - V (i+q))
    (j n : ℕ) : (countBand f b t j n:ℝ) ≤ n*δ+q*B := by
  rw [countBand_sum]
  have hs (i : ℕ) : (if inBand b t (f i) then (1:ℝ) else 0) ≤ δ + (V i - V (i+q)) := by
    rw [←add_sub_assoc]
    exact hh _
  apply le_trans (sum_le_sum (s:=range n) (fun i _ ↦ hs (j+i)))
  rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul]
  exact add_le_add le_rfl (boundary_cost V hV q j n)

lemma band_price {b t u v d : ℝ} (ht : 0 < t) (hd : 0 ≤ d) (h : v-u ≤ t → 1 ≤ d) :
    (if inBand b t u then (1:ℝ) else 0) ≤
      d + (if u < b+t then 1 else 0) - (if v < b+t then 1 else 0) := by
  unfold inBand
  split_ifs <;> grind

def initialCost (K i : ℕ) := ((K-i:ℕ):ℝ)

lemma shorten_band {K q : ℕ} {b t : ℝ} (hq : 0 < q)
    (hh : ∀ i ≥ K, shellMass i-shellTest i < t/2) (i : ℕ) :
    (if inBand b (t/2) (shellTest i) then (1:ℝ) else 0) ≤
    (if inBand b t (shellMass i) then 1 else 0) + initialCost K i - initialCost K (i+q) := by
  by_cases hi : i < K
  · have he : 1 + initialCost K (i+q) ≤ initialCost K i := by
      unfold initialCost
      exact_mod_cast (show 1+(K-(i+q)) ≤ K-i by omega)
    split_ifs <;> linarith
  have h1 : initialCost K i = 0 := by simp [initialCost,Nat.sub_eq_zero_of_le (le_of_not_gt hi)]
  have h2 : initialCost K (i+q) = 0 := by simp [initialCost,Nat.sub_eq_zero_of_le (show K ≤ i+q by omega)]
  rw [h1,h2,add_zero,sub_zero]
  split
  · rename_i h
    have hp := (shell_gap i).1
    have hs := hh _ (le_of_not_gt hi)
    unfold inBand at *
    rw [if_pos (show b ≤ shellMass i ∧ shellMass i < b+t from ⟨by linarith [h.1],by linarith [h.2]⟩)]
  split <;> norm_num

lemma band_pricing {δ : ℝ} {V : ℕ → ℝ} {B t : ℝ} {q : ℕ} (ht : 0 < t) (hq : 0 < q)
    (hV : ∀ i, 0 ≤ V i ∧ V i ≤ B)
    (hh : ∀ k, 0 ≤ δ+V k-V (k+q) ∧ (shellMass (k+q)-shellMass k ≤ t → 1 ≤ δ+V k-V (k+q))) :
    ∃ C : ℝ, ∀ j n : ℕ, ∀ b : ℝ,
      (countBand shellTest b (t/2) j n:ℝ) ≤ n*δ + C := by
  have he : Tendsto (fun k : ℕ ↦ 8/(3:ℝ)^k) atTop (𝓝 0) := by
    simp_rw [div_eq_mul_inv,←inv_pow]
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ)≤3⁻¹)
      (by norm_num : (3:ℝ)⁻¹<1)).const_mul 8
  obtain ⟨K,hK⟩ := eventually_atTop.1 (he.eventually (gt_mem_nhds (half_pos ht)))
  have hgap (i : ℕ) (hi : i≥K) := (shell_gap i).2.trans_lt (hK i hi)
  refine ⟨q*(B+1+K),fun j n b ↦ ?_⟩
  let W := fun i : ℕ ↦ V i + (if shellMass i < b+t then 1 else 0) + initialCost K i
  apply countBand_bound (V:=W)
  · intro i
    have h1 : initialCost K i ≤ (K:ℝ) := by unfold initialCost;exact_mod_cast Nat.sub_le K i
    have h0 : 0 ≤ initialCost K i := by unfold initialCost; positivity
    unfold W
    split <;> constructor <;> linarith [(hV i).1,(hV i).2]
  intro i
  apply le_trans (shorten_band (b:=b) hq hgap i)
  have hu := band_price (b:=b) ht (hh i).1 (hh i).2
  unfold W
  linarith

end Scales
end
end CollatzVisits

end BandCount

section NoAtoms

/-
# An anti-concentration criterion for ordinary boundedness

A single escaping orbit forces every sufficiently narrow band to contain
at most a small fraction of values in every sufficiently long window.
Both window and band may move, with no relation between them.
-/
open Filter Finset Real CollatzConjecture
open scoped Classical Topology
namespace CollatzVisits
noncomputable section
namespace Scales

theorem anti_concentration (hb : ¬(∀ x : ℕ, ∃ K : ℕ, ∀ j : ℕ, collatzStep^[j] x ≤ K))
    {δ : ℝ} (hd : 0 < δ) :
    ∃ t : ℝ, 0 < t ∧ ∀ᶠ n in atTop, ∀ (j : ℕ) (b : ℝ),
      (countBand shellTest b t j n:ℝ) < n*δ := by
  obtain ⟨x,c,hc,hx⟩ := enduring_shell hb
  obtain ⟨q,t,V,hq,ht,⟨B,hV⟩,hh⟩ := cut_drift hc hx (half_pos hd)
  obtain ⟨C,hC⟩ := band_pricing ht hq hV hh
  obtain ⟨N,hN⟩ := exists_nat_gt (C/(δ/2))
  refine ⟨t/2,half_pos ht,?_⟩
  filter_upwards [eventually_ge_atTop N] with n hn
  intro j b
  have hh' := (div_lt_iff₀ (half_pos hd)).mp (hN.trans_le (Nat.cast_le.mpr hn))
  exact (hC j n b).trans_lt (by linarith)

theorem bounded_iff_dense_band :
    (∀ x : ℕ, ∃ K : ℕ, ∀ j : ℕ, collatzStep^[j] x ≤ K) ↔
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 < t → ∀ N : ℕ, ∃ n ≥ N, ∃ (j : ℕ) (b : ℝ),
      n*δ < (countBand shellTest b t j n:ℝ) := by
  constructor
  · intro h
    refine ⟨1/2,by norm_num,fun t ht N ↦ ?_⟩
    obtain ⟨j,hj⟩ := eventually_atTop.1 ((bounded_shell h).eventually (gt_mem_nhds ht))
    refine ⟨N+1,by omega,j,0,?_⟩
    have hh (i : ℕ) : inBand 0 t (shellTest (j+i)) :=
      ⟨shellTest_nonneg _,by rw [zero_add];exact hj _ (by omega)⟩
    have hv : countBand shellTest 0 t j (N+1) = N+1 := by simp [countBand,hh]
    rw [hv]
    have hN : 0 < (↑(N+1:ℕ):ℝ) := by positivity
    linarith
  rintro ⟨δ,hd,h⟩
  by_contra hb
  obtain ⟨t,ht,hv⟩ := anti_concentration hb hd
  obtain ⟨N,hN⟩ := eventually_atTop.1 hv
  obtain ⟨n,hn,j,b,hu⟩ := h t ht N
  exact hu.not_ge (hN n hn j b).le

def denseWindows (A : Set ℕ) :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ N K : ℕ, ∃ n ≥ N, ∃ j ≥ K,
    n*δ < (((range n).filter fun i ↦ j+i ∈ A).card:ℝ)

theorem bounded_of_dense_limit {A : Set ℕ} {b : ℝ} (hA : denseWindows A)
    (h : Tendsto shellTest (atTop ⊓ 𝓟 A) (𝓝 b)) :
    ∀ x : ℕ, ∃ K : ℕ, ∀ j : ℕ, collatzStep^[j] x ≤ K := by
  obtain ⟨δ,hd,hW⟩ := hA
  apply bounded_iff_dense_band.mpr
  refine ⟨δ,hd,fun t ht N ↦ ?_⟩
  have he := h.eventually (Ioo_mem_nhds (show b-t/2<b by linarith) (show b<b+t/2 by linarith))
  rw [eventually_inf_principal] at he
  obtain ⟨K,hK⟩ := eventually_atTop.1 he
  obtain ⟨n,hn,j,hj,hc⟩ := hW N K
  refine ⟨n,hn,j,b-t/2,hc.trans_le ?_⟩
  apply Nat.cast_le.mpr
  apply card_le_card
  intro i hi
  obtain ⟨hr,hm⟩ := mem_filter.mp hi
  have hv := hK (j+i) (by omega) hm
  refine mem_filter.mpr ⟨hr,hv.1.le,?_⟩
  linarith [hv.2]

end Scales
end
end CollatzVisits

end NoAtoms
