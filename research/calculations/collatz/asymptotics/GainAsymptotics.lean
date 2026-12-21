import SlopeLaw
import Submean

/-! Rational ternary residue laws and limiting final blocks of paths from small ancestors. -/

section ResidueLaw

/-
# The limiting distribution of high-gain targets on ternary classes

For a fixed union of residue classes modulo a power of three, the
proportion of marked targets in it has a limit as the ratio grows.
Its two branch weights are 1/4 and 3/4. The second branch discards a
ternary digit, so inducting on the number of digits contracts the
remaining oscillation by a factor of four at every stage.
-/
open Filter Finset
open scoped Classical Topology
namespace CollatzVisits
noncomputable section
namespace Scales

variable {P : ℕ → Prop} {k : ℕ}

lemma total_limit : Tendsto (mass (fun _ ↦ True)) atTop (𝓝 constant) := by
  apply inverse_square_limit.congr'
  filter_upwards [eventually_gt_atTop (1:ℝ)] with r hr
  have hp : Tri 0 (fun _ ↦ True) := fun _ ↦ Iff.rfl
  have hh := share_spec hp hr
  simp only [and_true] at hh
  rw [mass,tendsto_nhds_unique hh (past_density hr)]

lemma empty_limit : Tendsto (mass (fun _ ↦ False)) atTop (𝓝 0) := by
  have hv := inverse_square_limit.sub total_limit
  rw [sub_self] at hv
  apply hv.congr'
  apply Eventually.of_forall
  intro r
  have hp : Tri 0 (fun _ ↦ True) := fun _ ↦ Iff.rfl
  have hh := mass_complement hp r
  rw [show neg (fun _ ↦ True) = (fun _ ↦ False) by funext n;simp [neg]] at hh
  change allMass r - mass (fun _ ↦ True) r = _
  linarith

lemma mass_exists (hP : Tri k P) : ∃ c : ℝ, Tendsto (mass P) atTop (𝓝 c) := by
  induction k generalizing P with
  | zero =>
    have he (n : ℕ) : P n ↔ P 0 := by
      induction n with
      | zero => exact Iff.rfl
      | succ n ih => exact (hP n).trans ih
    by_cases h : P 0
    · have hh : P = fun _ ↦ True := by funext n; simp [he n,h]
      rw [hh]
      exact ⟨_,total_limit⟩
    have hh : P = fun _ ↦ False := by funext n; simp [he n,h]
    rw [hh]
    exact ⟨_,empty_limit⟩
  | succ k ih =>
    apply spread_limit
    intro n
    induction n generalizing P with
    | zero =>
      intro ε he
      refine ⟨2,fun r hr s hs ↦ ?_⟩
      have h1 := (mass_range hP (show 1 < r by linarith)).2
      have h2 := (mass_range hP (show 1 < s by linarith)).1
      rw [pow_zero]
      linarith
    | succ n hn =>
      obtain ⟨c,hc⟩ := ih hP.raise
      rw [pow_succ,show ∀ t : ℝ, t*(1/4) = t/4 by intro;ring]
      exact spread_contract (hn hP.halve) hc (overlap_zero hP) (fun _ ↦ rfl)

def law (P : ℕ → Prop) := limUnder atTop (mass P) / constant

lemma mass_spec (hP : Tri k P) :
    Tendsto (mass P) atTop (𝓝 (law P * constant)) := by
  obtain ⟨c,hc⟩ := mass_exists hP
  rw [law,div_mul_cancel₀ _ constant_pos.ne',hc.limUnder_eq]
  exact hc

lemma law_one : law (fun _ ↦ True) = 1 := by
  rw [law,total_limit.limUnder_eq,div_self constant_pos.ne']

lemma law_zero : law (fun _ ↦ False) = 0 := by
  rw [law,empty_limit.limUnder_eq,zero_div]

theorem law_recursion (hP : Tri (k+1) P) :
    law P = law (halve (k+1) P)/4 + 3*law (raise (k+1) P)/4 := by
  have h1 := ((mass_spec hP.halve).comp twice_top).div_const 4
  have h2 := (((mass_spec hP.raise).comp third_top).const_mul 3).div_const 4
  have hh := tendsto_nhds_unique (overlap_zero hP) ((h1.add h2).sub (mass_spec hP))
  apply mul_right_cancel₀ constant_pos.ne'
  linarith

lemma density_pos {r : ℝ} (hr : 1 < r) : 0 < density r := by
  obtain ⟨k,hk⟩ := exists_nat_gt r
  have hh : 0 < k := Nat.cast_pos.mp (by linarith : (0:ℝ) < k)
  have hi : r < (2:ℝ)^k := hk.trans (by exact_mod_cast Nat.lt_two_pow_self)
  apply lt_of_lt_of_le _ (density_anti hi.le)
  rw [density_dyadic hh]
  exact gainDensity_pos _ _

def fraction (P : ℕ → Prop) (r : ℝ) (N : ℕ) :=
  (hits (fun n ↦ past r n ∧ P n) N:ℝ) / hits (past r) N

lemma fraction_limit (hP : Tri k P) {r : ℝ} (hr : 1 < r) :
    Tendsto (fraction P r) atTop (𝓝 (share P r/density r)) := by
  have hh := (share_spec hP hr).div (past_density hr) (density_pos hr).ne'
  apply hh.congr'
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hn : (N:ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  exact div_div_div_cancel_right₀ hn _ _

theorem law_limit (hP : Tri k P) :
    Tendsto (fun r : ℝ ↦ share P r / density r) atTop (𝓝 (law P)) := by
  have hh := (mass_spec hP).div inverse_square_limit constant_pos.ne'
  rw [mul_div_cancel_right₀ _ constant_pos.ne'] at hh
  apply hh.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
  exact mul_div_mul_left _ _ (by positivity : (r:ℝ)^2 ≠ 0)

/-- The inner limit is over target height at a fixed ratio. The
outer limit is over the ratio required of the ancestor. -/
theorem ternary_target_law (hP : Tri k P) :
    (∀ r : ℝ, 1 < r → Tendsto (fraction P r) atTop (𝓝 (share P r/density r))) ∧
    Tendsto (fun r : ℝ ↦ share P r / density r) atTop (𝓝 (law P)) :=
  ⟨fun _ hr ↦ fraction_limit hP hr,law_limit hP⟩
end Scales
end
end CollatzVisits

end ResidueLaw

section RationalLaw

/-
# Rationality of every limiting ternary probability

Unrolling the even branch multiplies the coefficient of the unknown
probability by four. The odd branch has a shorter modulus and contributes
only a rational term by induction. Two even iterates must have the same
truth table on the finite residue system. Subtraction then determines
the initial probability rationally.
-/
open Filter
open scoped Classical Topology
namespace CollatzVisits
noncomputable section
namespace Scales

variable {P : ℕ → Prop} {k : ℕ}

lemma Tri.reduction (hP : Tri k P) (n : ℕ) : P n ↔ P (n%3^k) := by
  have aux (m : ℕ) : P (n%3^k+3^k*m) ↔ P (n%3^k) := by
    induction m with
    | zero => simp
    | succ m ih => rw [Nat.mul_succ,←add_assoc,hP _,ih]
  have hh := aux (n/3^k)
  rwa [Nat.mod_add_div] at hh

lemma duplicate_test (R : ℕ → ℕ → Prop) (hR : ∀ i, Tri k (R i)) :
    ∃ i j : ℕ, i ≠ j ∧ R i = R j := by
  let table := fun i : ℕ ↦ fun n : Fin (3^k) ↦ decide (R i n.val)
  obtain ⟨i,j,hij,h⟩ := Finite.exists_ne_map_eq_of_infinite table
  refine ⟨i,j,hij,?_⟩
  funext n
  apply propext
  rw [(hR i).reduction n,(hR j).reduction n]
  have hv := congrFun h ⟨n%3^k,Nat.mod_lt _ (by positivity)⟩
  simpa [table] using hv

lemma rational_collision {z c : ℝ} {i j : ℕ} (hne : i ≠ j) (u v : ℚ)
    (hu : 4^i*z = c+u) (hv : 4^j*z = c+v) :
    ∃ q : ℚ, z = q := by
  have hg : (4:ℝ)^i - 4^j ≠ 0 := by
    apply sub_ne_zero.mpr
    rcases lt_or_gt_of_ne hne with h|h
    · exact (pow_lt_pow_right₀ (by norm_num : (1:ℝ)<4) h).ne
    exact (pow_lt_pow_right₀ (by norm_num : (1:ℝ)<4) h).ne'
  refine ⟨(u-v)/(4^i-4^j),?_⟩
  push_cast
  rw [eq_div_iff hg]
  linarith

theorem rational_law (hP : Tri k P) : ∃ q : ℚ, law P = q := by
  induction k generalizing P with
  | zero =>
    have he (n : ℕ) : P n ↔ P 0 := by simpa [Nat.mod_one] using hP.reduction n
    by_cases h : P 0
    · have hh : P = fun _ ↦ True := by funext n; simp [he n,h]
      exact ⟨1,by rw [hh,law_one];norm_num⟩
    have hh : P = fun _ ↦ False := by funext n; simp [he n,h]
    exact ⟨0,by rw [hh,law_zero];norm_num⟩
  | succ k ih =>
    let R (i : ℕ) := (halve (k+1))^[i] P
    have hR (i : ℕ) : Tri (k+1) (R i) := by
      induction i with
      | zero => exact hP
      | succ i hi =>
        unfold R
        rw [Function.iterate_succ_apply']
        exact hi.halve
    have hh (n : ℕ) : ∃ q : ℚ, 4^n * law P = law (R n) + q := by
      induction n with
      | zero => exact ⟨0,by simp [R]⟩
      | succ i hi =>
        obtain ⟨q,hq⟩ := hi
        obtain ⟨b,hb⟩ := ih (hR i).raise
        have hr := law_recursion (hR i)
        refine ⟨4*q+3*b,?_⟩
        have he : R (i+1) = halve (k+1) (R i) := Function.iterate_succ_apply' _ _ _
        rw [he,pow_succ]
        push_cast
        linarith
    obtain ⟨i,j,hne,he⟩ := duplicate_test R hR
    obtain ⟨u,hu⟩ := hh i
    obtain ⟨v,hv⟩ := hh j
    rw [he] at hu
    exact rational_collision hne u v hu hv
end Scales
end
end CollatzVisits

end RationalLaw

section DigitLaw

/-
# Explicit limiting distributions modulo three and nine
-/
open Filter
open scoped Topology
namespace CollatzVisits
noncomputable section
namespace Scales

def digit (a : ℕ) (n : ℕ) := n%3=a
def pairDigits (a : ℕ) (n : ℕ) := n%9=a

lemma tri_digit (a : ℕ) : Tri 1 (digit a) := by
  intro n; simp [digit]

lemma tri_pair (a : ℕ) : Tri 2 (pairDigits a) := by
  intro n; rw [pairDigits,pairDigits,show 3^2=9 by decide,Nat.add_mod_right]

lemma half_mod_three (n : ℕ) : half 1 n%3 = (2*n)%3 := by
  rw [half,pow_one]
  split <;> rename_i hn <;> rw [Nat.even_iff] at hn <;> omega

lemma half_mod_nine (n : ℕ) : half 2 n%9 = (5*n)%9 := by
  rw [half,show 3^2=9 by decide]
  split <;> rename_i hn <;> rw [Nat.even_iff] at hn <;> omega

theorem three_law : law (digit 0) = 0 ∧ law (digit 1) = 1/5 ∧ law (digit 2) = 4/5 := by
  have h0 := law_recursion (k:=0) (tri_digit 0)
  have h1 := law_recursion (k:=0) (tri_digit 1)
  have h2 := law_recursion (k:=0) (tri_digit 2)
  have hv (a : ℕ) (ha : a < 3) : halve 1 (digit a) = digit (2*a%3) := by
    funext n; apply propext
    rw [halve,digit,digit,half_mod_three]
    omega
  have ht (a : ℕ) : raise 1 (digit a) = (fun _ ↦ 2=a) := by
    funext n; apply propext
    rw [Scales.raise,digit,half_mod_three]
    omega
  rw [hv 0 (by decide),ht] at h0
  rw [hv 1 (by decide),ht] at h1
  rw [hv 2 (by decide),ht] at h2
  norm_num [law_one,law_zero] at h0 h1 h2
  exact ⟨by linarith,by linarith,by linarith⟩

theorem nine_law :
    law (pairDigits 0) = 0 ∧ law (pairDigits 1) = 64/1365 ∧ law (pairDigits 2) = 256/1365 ∧
    law (pairDigits 3) = 0 ∧ law (pairDigits 4) = 41/273 ∧ law (pairDigits 5) = 16/1365 ∧
    law (pairDigits 6) = 0 ∧ law (pairDigits 7) = 4/1365 ∧ law (pairDigits 8) = 164/273 := by
  have hv (a : ℕ) (ha : a < 9) : halve 2 (pairDigits a) = pairDigits (2*a%9) := by
    funext n; apply propext
    rw [halve,pairDigits,pairDigits,half_mod_nine]
    omega
  have ht (a : ℕ) (ha : a < 9) : raise 2 (pairDigits a) =
      if a%3=2 then digit (2*a/3%3) else (fun _ ↦ False) := by
    funext n
    rw [Scales.raise,pairDigits,half_mod_nine]
    split
    · apply propext;rw [digit];omega
    apply propext
    refine ⟨fun h ↦ ?_,False.elim⟩
    have hh := congrArg (·%3) h
    rw [Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 9)] at hh
    omega
  have step (a : ℕ) (ha : a < 9) :
      law (pairDigits a) = law (pairDigits (2*a%9))/4 +
        3*law (if a%3=2 then digit (2*a/3%3) else (fun _ ↦ False))/4 := by
    rw [← hv a ha,← ht a ha]
    exact law_recursion (k:=1) (tri_pair a)
  have h0 := step 0 (by decide)
  have h1 := step 1 (by decide)
  have h2 := step 2 (by decide)
  have h3 := step 3 (by decide)
  have h4 := step 4 (by decide)
  have h5 := step 5 (by decide)
  have h6 := step 6 (by decide)
  have h7 := step 7 (by decide)
  have h8 := step 8 (by decide)
  obtain ⟨hA,hB,hC⟩ := three_law
  norm_num [hA,hB,hC,law_zero] at h0 h1 h2 h3 h4 h5 h6 h7 h8
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8]
end Scales
end
end CollatzVisits

end DigitLaw

section TerminalTransfer

/-
# Requiring a specified final block of a successful path

The suffix of length t is specified by a binary residue a < 2^t
at the beginning of that block. Dropping those final steps rescales
the ratio by the reciprocal linear multiplier of the block.
-/
open Filter Finset
open scoped Classical Topology
namespace CollatzVisits
noncomputable section
namespace Scales

def terminal (t a : ℕ) (r : ℝ) (y : ℕ) : Prop :=
  ∃ z m j : ℕ, z%2^t=a ∧ T^[j] m=z ∧ T^[t] z=y ∧ r*m<y

def aligned (t a : ℕ) (s : ℝ) (y : ℕ) : Prop :=
  ∃ z : ℕ, z%2^t=a ∧ T^[t] z=y ∧ past s z

def stretch (t a : ℕ) := (2:ℝ)^t/3^(odds t a)

lemma stretch_pos (t a : ℕ) : 0 < stretch t a := by unfold stretch; positivity

lemma terminal_subset (t a : ℕ) (r : ℝ) (y : ℕ) (hy : terminal t a r y) : past r y := by
  obtain ⟨z,m,j,_,hj,ht,hm⟩ := hy
  exact ⟨m,t+j,hm,by rw [Function.iterate_add_apply,hj,ht]⟩

lemma odds_residue {t z a : ℕ} (ha : z%2^t=a) : odds t z = odds t a := by
  have hh := (lift_block t (z/2^t) a).1
  rw [← ha,add_comm,Nat.mod_add_div,ha] at hh
  exact hh

lemma aligned_terminal (t a : ℕ) (r : ℝ) (y : ℕ) (hy : aligned t a (r*stretch t a) y) :
    terminal t a r y := by
  obtain ⟨z,ha,rfl,m,j,hm,hj⟩ := hy
  refine ⟨z,m,j,ha,hj,rfl,?_⟩
  have he := lower t z
  rw [odds_residue ha] at he
  have he' : (3:ℝ)^(odds t a)*z ≤ 2^t*T^[t] z := by exact_mod_cast he
  apply lt_of_mul_lt_mul_left _ (by positivity : (0:ℝ) ≤ 2^t)
  apply lt_of_lt_of_le _ he'
  rw [stretch,← mul_div_assoc,div_mul_eq_mul_div,div_lt_iff₀ (by positivity)] at hm
  linarith

lemma terminal_gap {r : ℝ} {t a J y N : ℕ} (hr : 1 < r) (hs : 1 < r*stretch t a)
    (hJ : 0 < J) (hy : y < N) (hl : floorHeight r (J+t) ≤ y)
    (hp : terminal t a r y) (hn : ¬aligned t a (r*stretch t a) y) :
    y ∈ visited (denseTail N J 0) N := by
  have hr' : 0 < r := by linarith
  obtain ⟨z,m,j,ha,hj,ht,hm⟩ := hp
  have hx : m < ⌈(y:ℝ)/r⌉₊ := Nat.lt_ceil.mpr ((lt_div_iff₀ hr').mpr (by rwa [mul_comm]))
  obtain ⟨x,k,hx,hk,hh⟩ := last_merge hx hj
  have hx' : r*x < y := by
    rw [mul_comm]
    exact (lt_div_iff₀ hr').mp (Nat.lt_ceil.mp hx)
  have he : T^[k+t] x = y := by rw [add_comm,Function.iterate_add_apply,hk,ht]
  have hk' : J < k := by
    by_contra! hu
    have hd := short_multiplier hr hl (Nat.add_le_add_right hu t) hx' he
    rw [odds_cat,hk,odds_residue ha,pow_add,pow_add] at hd
    apply hn
    refine ⟨z,ha,ht,slope_implies_gain hs (J:=k) ⟨x,k,le_rfl,hk,?_⟩⟩
    rw [stretch,← mul_div_assoc,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    linarith
  have h1 : (y:ℝ) ≤ r*T^[J] x := by
    rw [mul_comm]
    exact (div_le_iff₀ hr').mp ((Nat.le_ceil _).trans (Nat.cast_le.mpr (hh J hJ hk'.le)))
  have h2 : r*2^J ≤ y := by
    apply le_trans _ ((Nat.le_ceil _).trans (Nat.cast_le.mpr (max_le_iff.mp hl).1))
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (Nat.le_add_right J t)) hr'.le
  exact mem_visited.mpr ⟨hy,x,long_origin hr hy h2 hx' h1,k+t,he⟩

lemma terminal_approx {r : ℝ} {t a : ℕ} (hr : 1 < r) (hs : 1 < r*stretch t a)
    {k : ℕ} (hk : 0 < k) :
    ∀ᶠ N in atTop, frequency (terminal t a r) N ≤
      frequency (aligned t a (r*stretch t a)) N + 263*(1/2:ℝ)^k := by
  let J := 64*k
  let A := aligned t a (r*stretch t a)
  let B := floorHeight r (J+t)
  filter_upwards [eventually_ge_atTop (2^(k+64*k)),
    eventually_ge_atTop (B*2^k)] with N hN hB
  have hsub : upto (terminal t a r) N ⊆
      upto A N ∪ (range B ∪ visited (denseTail N J 0) N) := by
    intro y hy
    obtain ⟨hy,hp⟩ := joint_mem.mp hy
    by_cases hj : A y
    · exact mem_union_left _ (joint_mem.mpr ⟨hy,hj⟩)
    apply mem_union_right
    by_cases hl : y < B
    · exact mem_union_left _ (mem_range.mpr hl)
    exact mem_union_right _ (terminal_gap hr hs (J:=J) (by unfold J; positivity)
      (mem_range.mp hy) (le_of_not_gt hl) hp hj)
  have hv := (card_le_card hsub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left (card_union_le _ _) _))
  rw [card_range] at hv
  have hh := Nat.mul_le_mul_right (2^k) hv
  rw [add_mul,add_mul] at hh
  have he : hits (terminal t a r) N*2^k ≤ hits A N*2^k + 263*N :=
    hh.trans (Nat.add_le_add_left ((Nat.add_le_add hB (transfer_small hN)).trans (by omega)) _)
  have hu : (hits (terminal t a r) N:ℝ)*2^k ≤ hits A N*2^k + 263*N := by exact_mod_cast he
  have h0 : 0 < N := lt_of_lt_of_le (by positivity) hN
  change frequency (terminal t a r) N ≤ frequency A N + 263*(1/2:ℝ)^k
  rw [frequency,frequency,div_pow,one_pow]
  field_simp
  linarith

lemma terminal_transfer {r : ℝ} {t a : ℕ} (hr : 1 < r) (hs : 1 < r*stretch t a)
    {d : ℝ} (hd : Tendsto (frequency (aligned t a (r*stretch t a))) atTop (𝓝 d)) :
    Tendsto (frequency (terminal t a r)) atTop (𝓝 d) := by
  apply tendsto_order.2
  constructor
  · intro B hB
    filter_upwards [hd.eventually (lt_mem_nhds hB)] with N hN
    exact hN.trans_le (compare_frequency (aligned_terminal t a r) N)
  intro B hB
  obtain ⟨k,hk,he⟩ := ((eventually_ge_atTop 1).and
    ((half_limit.const_mul 263).eventually (gt_mem_nhds
      (show (263:ℝ)*0 < B-d by linarith)))).exists
  have hg : d + 263*(1/2:ℝ)^k < B := by linarith
  have ht := hd.add_const (263*(1/2:ℝ)^k)
  filter_upwards [terminal_approx hr hs hk,ht.eventually (gt_mem_nhds hg)] with N h1 h2
  exact h1.trans_lt h2
end Scales
end
end CollatzVisits

end TerminalTransfer

section Progression

/-
# Transferring natural densities along arithmetic progressions
-/
open Filter Finset
open scoped Classical Topology
namespace CollatzVisits
noncomputable section
namespace Scales

lemma shift_hits (P : ℕ → Prop) (N M d : ℕ) (h : N ≤ M+d) :
    hits P N ≤ hits P M + d := by
  have h1 : hits P N ≤ hits P (M+d) :=
    card_le_card (filter_subset_filter _ (range_mono h))
  apply h1.trans
  clear h1 h
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← add_assoc,hits_step]
    split <;> omega

lemma floor_scale (b : ℕ) (hb : 0 < b) :
    Tendsto (fun n : ℕ ↦ ((n/b:ℕ):ℝ)/n) atTop (𝓝 (1/(b:ℝ))) := by
  have hi : Tendsto (fun n : ℕ ↦ (n:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_natCast_atTop_atTop.inv_tendsto_atTop
  have hl := (tendsto_const_nhds (x:=1/(b:ℝ))).sub hi
  rw [sub_zero] at hl
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have h : (n:ℝ) ≤ ((n/b:ℕ):ℝ)*b+b := by
      have hu := (Nat.div_lt_iff_lt_mul hb).mp (show n/b < n/b+1 by omega)
      rw [Nat.succ_mul] at hu
      exact_mod_cast hu.le
    field_simp
    linarith
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact_mod_cast Nat.div_mul_le_self _ _

lemma progression_transfer {P Q : ℕ → Prop} {a b c : ℕ} (ha : 0 < a) (hb : 0 < b)
    (h : ∀ M, hits P (c+b*M) = hits Q (a*M))
    {d : ℝ} (hd : Tendsto (frequency Q) atTop (𝓝 d)) :
    Tendsto (frequency P) atTop (𝓝 (a*d*(1/b))) := by
  let K (n : ℕ) := c+b*(n/b)
  have ht : Tendsto (fun n : ℕ ↦ a*(n/b)) atTop atTop := by
    apply tendsto_atTop.2
    intro A
    filter_upwards [eventually_ge_atTop (A*b)] with n hn
    exact ((Nat.le_div_iff_mul_le hb).mpr hn).trans (Nat.le_mul_of_pos_left _ ha)
  have hu : Tendsto (fun n : ℕ ↦ (hits P (K n):ℝ)/n) atTop (𝓝 (a*d*(1/b))) := by
    apply (((hd.comp ht).const_mul (a:ℝ)).mul (floor_scale b hb)).congr'
    filter_upwards [eventually_ge_atTop b] with n hn
    have hn' := hb.trans_le hn
    have hm : 0 < n/b := (Nat.le_div_iff_mul_le hb).mpr (by simpa)
    dsimp only [Function.comp_apply,K]
    rw [h,frequency,Nat.cast_mul]
    field_simp
  have he : Tendsto (fun n : ℕ ↦ ((c+b:ℕ):ℝ)/n) atTop (𝓝 0) := by
    have hi : Tendsto (fun n : ℕ ↦ (n:ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_natCast_atTop_atTop.inv_tendsto_atTop
    simpa only [div_eq_mul_inv,mul_zero] using hi.const_mul ((c+b:ℕ):ℝ)
  have h1 := hu.sub he
  have h2 := hu.add he
  rw [sub_zero] at h1
  rw [add_zero] at h2
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 h2
  · apply Eventually.of_forall
    intro n
    rw [← sub_div,frequency]
    apply div_le_div_of_nonneg_right _ (by positivity)
    rw [sub_le_iff_le_add]
    have hh : K n ≤ n+(c+b) := by
      unfold K;rw [mul_comm b];have := Nat.div_mul_le_self n b;omega
    exact_mod_cast shift_hits P _ _ _ hh
  apply Eventually.of_forall
  intro n
  rw [← add_div,frequency]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hh : n ≤ K n+(c+b) := by
    have hv := (Nat.div_lt_iff_lt_mul hb).mp (show n/b < n/b+1 by omega)
    rw [Nat.succ_mul] at hv
    unfold K;rw [mul_comm b];omega
  exact_mod_cast shift_hits P _ _ _ hh
end Scales
end
end CollatzVisits

end Progression

section TerminalDensity

/-
# Exact density for one fixed final word
-/
open Filter Finset
open scoped Classical Topology
namespace CollatzVisits
noncomputable section
namespace Scales

def bits (t a n : ℕ) := n%2^t=a

lemma bits_density {t a : ℕ} (ha : a < 2^t) :
    Tendsto (frequency (bits t a)) atTop (𝓝 (1/(2:ℝ)^t)) := by
  have hf : ({a} : Finset ℕ) ⊆ range (2^t) := singleton_subset_iff.mpr (mem_range.mpr ha)
  have hh (n : ℕ) (_ : 0 ≤ n) : bits t a n ↔ n%2^t ∈ ({a} : Finset ℕ) := by
    rw [bits,mem_singleton]
  simpa using residue_frequency (by positivity) hf hh

lemma test_bits {s : ℝ} (hs : 1 < s) {t a : ℕ} (ha : a < 2^t) :
    Tendsto (frequency (fun n ↦ past s n ∧ bits t a n)) atTop
      (𝓝 (density s * (1/(2:ℝ)^t))) := by
  apply independence_limit (past_density hs) (bits_density ha) (attained s)
    (fun _ ↦ bits t a) (ratio s) (fun _ ↦ 1/(2:ℝ)^t) (ratio_limit s) tendsto_const_nhds
  · exact fun _ _ ↦ slope_implies_gain hs
  · exact fun _ _ h ↦ h
  · exact ratio_spec s
  · exact fun _ ↦ bits_density ha
  intro J
  exact coprime_independence (P:=attained s J) (Q:=bits t a) (p:=3^J) (q:=2^t)
    (B:=0) (C:=0) (by positivity) (by positivity)
    (((by decide : Nat.Coprime 3 2).pow_left _).pow_right _)
    (fun _ _ ↦ translate) (fun _ _ h ↦ by simpa [bits] using h)
    (ratio_spec _ _) (bits_density ha)

lemma fixed_image {t a z : ℕ} (hz : bits t a z) :
    T^[t] z = T^[t] a + 3^(odds t a)*(z/2^t) := by
  have hh := (lift_block t (z/2^t) a).2
  rw [bits] at hz
  rw [← hz,add_comm,Nat.mod_add_div,hz] at hh
  exact hh.trans (Nat.add_comm _ _)

lemma fixed_bound {t a z : ℕ} (hz : bits t a z) (N : ℕ) :
    T^[t] z < T^[t] a + 3^(odds t a)*N ↔ z < 2^t*N := by
  rw [fixed_image hz,Nat.add_lt_add_iff_left,
    Nat.mul_lt_mul_left (by positivity : 0 < 3^(odds t a)),
    Nat.div_lt_iff_lt_mul (by positivity),mul_comm N]

def pushEnd (t a : ℕ) (P : ℕ → Prop) (y : ℕ) :=
  ∃ z, bits t a z ∧ T^[t] z = y ∧ P z

lemma push_count (P : ℕ → Prop) (t a N : ℕ) :
    hits (pushEnd t a P) (T^[t] a + 3^(odds t a)*N) =
      hits (fun n ↦ P n ∧ bits t a n) (2^t*N) := by
  symm
  change (upto (fun n ↦ P n ∧ bits t a n) (2^t*N)).card =
    (upto (pushEnd t a P) (T^[t] a + 3^(odds t a)*N)).card
  apply card_bij (fun z _ ↦ T^[t] z)
  · intro z hz
    obtain ⟨hn,hm,ha⟩ := joint_mem.mp hz
    exact joint_mem.mpr ⟨mem_range.mpr ((fixed_bound ha N).mpr (mem_range.mp hn)),z,ha,rfl,hm⟩
  · intro z hz x hx he
    have h1 := (joint_mem.mp hz).2.2
    have h2 := (joint_mem.mp hx).2.2
    rw [fixed_image h1,fixed_image h2] at he
    have hh := Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 3^(odds t a))
      (Nat.add_left_cancel he)
    have hv := Nat.mod_add_div z (2^t)
    rw [bits] at h1 h2
    rw [hh,h1,←h2,Nat.mod_add_div] at hv
    exact hv.symm
  intro y hy
  obtain ⟨hy,z,hz,rfl,hm⟩ := joint_mem.mp hy
  exact ⟨z,joint_mem.mpr ⟨mem_range.mpr ((fixed_bound hz N).mp (mem_range.mp hy)),hm,hz⟩,rfl⟩

lemma aligned_count (s : ℝ) (t a N : ℕ) :
    hits (aligned t a s) (T^[t] a + 3^(odds t a)*N) =
      hits (fun n ↦ past s n ∧ bits t a n) (2^t*N) :=
  push_count (past s) t a N

lemma aligned_density {s : ℝ} (hs : 1 < s) {t a : ℕ} (ha : a < 2^t) :
    Tendsto (frequency (aligned t a s)) atTop (𝓝 (density s / (3:ℝ)^(odds t a))) := by
  have hh := progression_transfer (by positivity) (by positivity) (aligned_count s t a)
    (test_bits hs ha)
  push_cast at hh
  convert hh using 2
  field_simp

def wordRate (t a : ℕ) (r : ℝ) := density (r*stretch t a)/(3:ℝ)^(odds t a)

theorem terminal_density {r : ℝ} {t a : ℕ} (hr : 1 < r) (hs : 1 < r*stretch t a)
    (ha : a < 2^t) :
    Tendsto (frequency (terminal t a r)) atTop (𝓝 (wordRate t a r)) :=
  terminal_transfer hr hs (aligned_density hs ha)
end Scales
end
end CollatzVisits

end TerminalDensity

section WordLaw

/-
# The tilted distribution of final shortcut words

At very large gain, a prescribed length-t final block with q odd
departures receives limiting weight 3^q/4^t. We count targets, allowing
arbitrary witnesses and no prespecified length before the final block.
-/
open Filter Finset
open scoped Classical Topology
namespace CollatzVisits
noncomputable section
namespace Scales

def wordWeight (t a : ℕ) := (3:ℝ)^(odds t a)/4^t

def wordFraction (t a : ℕ) (r : ℝ) (N : ℕ) :=
  (hits (terminal t a r) N:ℝ)/hits (past r) N

lemma large_stretch {r : ℝ} {t : ℕ} (hr : 2^t < r) (a : ℕ) :
    1 < r * stretch t a := by
  have hh := pow_le_pow_right₀ (by norm_num : (1:ℝ)≤3) (odds_le t a)
  have hg := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤3) (by norm_num : (3:ℝ)≤4) t
  rw [stretch,← mul_div_assoc,one_lt_div (by positivity)]
  apply (hh.trans hg).trans_lt
  have he : (4:ℝ)^t = 2^t*2^t := by rw [← mul_pow];norm_num
  rw [he]
  exact mul_lt_mul_of_pos_right hr (by positivity)

lemma fraction_word {r : ℝ} {t a : ℕ} (hr : 2^t < r) (ha : a < 2^t) :
    Tendsto (wordFraction t a r) atTop (𝓝 (wordRate t a r/density r)) := by
  have h1 : 1 < r := (one_le_pow₀ (by norm_num : (1:ℝ)≤2)).trans_lt hr
  have hh := (terminal_density h1 (large_stretch hr a) ha).div (past_density h1) (density_pos h1).ne'
  apply hh.congr'
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hn : (N:ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  exact div_div_div_cancel_right₀ hn _ _

lemma word_limit (t a : ℕ) :
    Tendsto (fun r : ℝ ↦ wordRate t a r/density r) atTop (𝓝 (wordWeight t a)) := by
  have ht : Tendsto (fun r : ℝ ↦ r*stretch t a) atTop atTop :=
    tendsto_id.atTop_mul_const (stretch_pos t a)
  have hh := ((inverse_square_limit.comp ht).div inverse_square_limit constant_pos.ne').mul_const
    (wordWeight t a)
  rw [div_self constant_pos.ne',one_mul] at hh
  apply hh.congr'
  filter_upwards [eventually_gt_atTop (1:ℝ)] with r hr
  have h0 : 0 < r := by linarith
  have hd := density_pos hr
  dsimp only [Pi.div_apply,Function.comp_apply,wordWeight,wordRate]
  rw [mul_pow,stretch,div_pow,← pow_mul,←pow_mul,mul_comm t 2,pow_mul,
    show (2:ℝ)^2 = 4 by norm_num]
  field_simp
  ring

lemma weight_total (t : ℕ) : ∑ a ∈ range (2^t), wordWeight t a = 1 := by
  unfold wordWeight
  rw [← sum_div,div_eq_iff (by positivity),one_mul]
  have hv := multiplier_mass t 1 0 (by decide)
  simp only [level,one_mul,add_zero] at hv
  exact_mod_cast hv

theorem final_block_law {t a : ℕ} (ha : a < 2^t) :
    (∀ r : ℝ, 2^t < r → Tendsto (wordFraction t a r) atTop
      (𝓝 (wordRate t a r/density r))) ∧
    Tendsto (fun r : ℝ ↦ wordRate t a r/density r) atTop (𝓝 (wordWeight t a)) :=
  ⟨fun _ hr ↦ fraction_word hr ha,word_limit t a⟩

lemma sum_word_limit (t : ℕ) :
    Tendsto (fun r : ℝ ↦ ∑ a ∈ range (2^t), wordRate t a r/density r) atTop (𝓝 1) := by
  have hh := tendsto_finsetSum (range (2^t)) (fun a _ ↦ word_limit t a)
  rw [weight_total] at hh
  exact hh
end Scales
end
end CollatzVisits

end WordLaw

section Ambiguity

/-
# How often can different successful final words reach the same target?

All possible terminal words are allowed. Since their limiting weights
sum to one and every qualifying target has at least one of them, the
fraction of targets with multiple distinct terminal words tends to zero.
-/
open Filter Finset
open scoped Classical Topology
namespace CollatzVisits
noncomputable section
namespace Scales

def labels (t : ℕ) (r : ℝ) (y : ℕ) :=
  (range (2^t)).filter (fun a ↦ terminal t a r y)

def multiple (t : ℕ) (r : ℝ) (y : ℕ) : Prop := 2 ≤ (labels t r y).card

lemma growth_ceiling (m j : ℕ) : T^[j] m ≤ 2^j*m := by
  induction j with
  | zero => simp
  | succ j ih =>
    have ht (x : ℕ) : T x ≤ 2*x := by rw [T];split <;> omega
    rw [Function.iterate_succ_apply',pow_succ',mul_assoc]
    exact (ht _).trans (Nat.mul_le_mul_left 2 ih)

lemma labels_cover {t y : ℕ} {r : ℝ} (hr : 2^t < r) (hp : past r y) :
    1 ≤ (labels t r y).card := by
  obtain ⟨m,j,hm,rfl⟩ := hp
  have hj : t < j := by
    by_contra! hu
    have hg : T^[j] m ≤ 2^t*m :=
      (growth_ceiling m j).trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hu))
    have hv : r*m < (2:ℝ)^t * m := hm.trans_le (by exact_mod_cast hg)
    exact hv.not_ge (mul_le_mul_of_nonneg_right hr.le (by positivity))
  let z := T^[j-t] m
  exact card_pos.mpr ⟨z % 2^t,mem_filter.mpr
    ⟨mem_range.mpr (Nat.mod_lt _ (by positivity)),z,m,j-t,rfl,rfl,by
      unfold z; rw [← Function.iterate_add_apply,Nat.add_sub_of_le hj.le],hm⟩⟩

lemma excess_count {t : ℕ} {r : ℝ} (hr : 2^t < r) (N : ℕ) :
    hits (multiple t r) N + hits (past r) N ≤
      ∑ a ∈ range (2^t), hits (terminal t a r) N := by
  simp_rw [count_expand]
  rw [← sum_add_distrib,sum_comm (s:=range (2^t))]
  apply sum_le_sum
  intro y _
  have he : (∑ a ∈ range (2^t), if terminal t a r y then 1 else 0) =
      (labels t r y).card := by simp [labels]
  rw [he]
  by_cases hp : past r y
  · have hl := labels_cover hr hp
    rw [if_pos hp]
    split
    · rename_i h; unfold multiple at h;omega
    omega
  rw [if_neg hp]
  split
  · rename_i h;unfold multiple at h;omega
  omega

lemma excess_eventual {t : ℕ} {r : ℝ} (hr : 2^t < r) :
    ∀ᶠ N in atTop, (hits (multiple t r) N:ℝ)/hits (past r) N + 1 ≤
      ∑ a ∈ range (2^t), wordFraction t a r N := by
  have h1 : 1 < r := (one_le_pow₀ (by norm_num : (1:ℝ)≤2)).trans_lt hr
  filter_upwards [(past_density h1).eventually (lt_mem_nhds (density_pos h1))] with N hN
  have hh : (0:ℝ) < hits (past r) N := by
    by_contra! he
    exact hN.not_ge (div_nonpos_of_nonpos_of_nonneg he (by positivity))
  unfold wordFraction
  rw [← sum_div,← div_self hh.ne',← add_div,div_le_div_iff_of_pos_right hh]
  exact_mod_cast excess_count hr N

/-- Among all targets reached from below 1/r of their height, the
fraction with two distinct realizable final t-step words tends to zero,
first in the height limit and then as the gain threshold rises. -/
theorem negligible_ambiguity (t : ℕ) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ r : ℝ in atTop, ∀ᶠ N : ℕ in atTop,
      (hits (multiple t r) N:ℝ)/hits (past r) N < ε := by
  filter_upwards [eventually_gt_atTop ((2:ℝ)^t),
    (sum_word_limit t).eventually (gt_mem_nhds (show (1:ℝ)<1+ε by linarith))] with r hr hu
  have hh := tendsto_finsetSum (range (2^t)) (fun a ha ↦ fraction_word hr (mem_range.mp ha))
  filter_upwards [excess_eventual hr,hh.eventually (gt_mem_nhds hu)] with N h1 h2
  linarith
end Scales
end
end CollatzVisits

end Ambiguity

section TerminalJoint

/-
# Independence across a target marked by a particular arriving word

The final word on a successful incoming path has a tilted limit. A
prescribed binary word for the path beginning at the target still
has its uniform frequency. These statements hold jointly.
-/
open Filter Finset
open scoped Classical Topology
namespace CollatzVisits
noncomputable section
namespace Scales

lemma path_shift {s : ℝ} {t a J n : ℕ} (hh : pushEnd t a (attained s J) n) :
    pushEnd t a (attained s J) (n+3^(J+t)) := by
  obtain ⟨z,hz,rfl,h⟩ := hh
  let p := 3^(J+(t-odds t z))
  refine ⟨2^t*p+z,?_,?_,?_⟩
  · rw [bits,Nat.mul_add_mod]
    exact hz
  · rw [(lift_block _ _ _).2,add_comm]
    unfold p
    rw [← pow_add,show odds t z + (J + (t-odds t z))=J+t by have := odds_le t z;omega]
  have hh := translate_mul (A:=attained s J) (d:=3^J) (fun _ ↦ translate) z
    (2^t*3^(t-odds t z)) h
  unfold p
  rw [pow_add,mul_left_comm,add_comm]
  exact hh

lemma push_spec {t a : ℕ} (ha : a < 2^t) (s : ℝ) (J : ℕ) :
    Tendsto (frequency (pushEnd t a (attained s J))) atTop
      (𝓝 (ratio s J / (3:ℝ)^(odds t a))) := by
  have hs := coprime_independence (P:=attained s J) (Q:=bits t a) (p:=3^J) (q:=2^t)
    (B:=0) (C:=0) (by positivity) (by positivity)
    (((by decide : Nat.Coprime 3 2).pow_left _).pow_right _)
    (fun _ _ ↦ translate) (fun _ _ h ↦ by simpa [bits] using h)
    (ratio_spec _ _) (bits_density ha)
  have hh := progression_transfer (by positivity) (by positivity)
    (push_count (attained s J) t a) hs
  push_cast at hh
  convert hh using 2
  field_simp

lemma joint_density {r : ℝ} {t a u b : ℕ} (hr : 2^t < r) (ha : a < 2^t) (hb : b < 2^u) :
    Tendsto (frequency (fun n ↦ terminal t a r n ∧ bits u b n)) atTop
      (𝓝 (wordRate t a r * (1/(2:ℝ)^u))) := by
  have h1 : 1 < r := (one_le_pow₀ (by norm_num : (1:ℝ)≤2)).trans_lt hr
  let s := r*stretch t a
  have hs : 1 < s := large_stretch hr a
  apply independence_limit (terminal_density h1 hs ha) (bits_density hb)
    (fun J ↦ pushEnd t a (attained s J)) (fun _ ↦ bits u b)
    (fun J ↦ ratio s J / (3:ℝ)^(odds t a)) (fun _ ↦ 1/(2:ℝ)^u)
    ((ratio_limit s).div_const _) tendsto_const_nhds
  · rintro _ _ ⟨z,hz,he,h⟩
    exact aligned_terminal t a r _ ⟨z,hz,he,slope_implies_gain hs h⟩
  · exact fun _ _ h ↦ h
  · exact push_spec ha s
  · exact fun _ ↦ bits_density hb
  intro J
  exact coprime_independence (P:=pushEnd t a (attained s J)) (Q:=bits u b)
    (p:=3^(J+t)) (q:=2^u) (B:=0) (C:=0) (by positivity) (by positivity)
    (((by decide : Nat.Coprime 3 2).pow_left _).pow_right _)
    (fun _ _ ↦ path_shift) (fun _ _ h ↦ by simpa [bits] using h)
    (push_spec ha s J) (bits_density hb)

def twoWords (t a u b : ℕ) (r : ℝ) (N : ℕ) :=
  (hits (fun n ↦ terminal t a r n ∧ bits u b n) N:ℝ)/hits (past r) N

theorem two_word_law {t a u b : ℕ} (ha : a < 2^t) (hb : b < 2^u) :
    (∀ r : ℝ, 2^t < r → Tendsto (twoWords t a u b r) atTop
      (𝓝 (wordRate t a r/density r * (1/(2:ℝ)^u)))) ∧
    Tendsto (fun r : ℝ ↦ wordRate t a r/density r * (1/(2:ℝ)^u))
      atTop (𝓝 (wordWeight t a * (1/(2:ℝ)^u))) := by
  refine ⟨?_,(word_limit t a).mul_const _⟩
  intro r hr
  have h1 : 1 < r := (one_le_pow₀ (by norm_num : (1:ℝ)≤2)).trans_lt hr
  have hh := (joint_density hr ha hb).div (past_density h1) (density_pos h1).ne'
  rw [div_mul_eq_mul_div]
  apply hh.congr'
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hn : (N:ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  exact div_div_div_cancel_right₀ hn _ _
end Scales
end
end CollatzVisits

end TerminalJoint
