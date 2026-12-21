import Sparse
import BenfordLaw
import JointLaw
import EscapeTests

/-! A biased maximum principle and the asymptotic constant for dyadic Collatz gains. -/

section Drift

/-
# A maximum principle for a biased two-step mean inequality

A bounded function controlled by a weighted average with negative
drift never exceeds a bound on the first backward-step interval.
No continuity or attainment of the supremum is required.
-/
open Filter
open scoped Topology
namespace CollatzVisits
noncomputable section
namespace Scales

def Submean (f : ℝ → ℝ) (a b : ℝ) : Prop :=
  ∀ x ≥ b, 4*f x ≤ f (x+a)+3*f (x-b)

variable {f : ℝ → ℝ} {a b C S U : ℝ}

lemma tilted_maximum (ha : 0 < a) (hb : 0 < b) (hd : a < 3*b)
    (hm : Submean f a b) (hc : ∀ x ≥ 0, f x ≤ C)
    (hS : 0 ≤ S) (hu : ∀ x ≥ S, x ≤ S+b → f x ≤ U)
    {r : ℝ} (hr : 0 < r) (x : ℝ) (hx : S ≤ x) :
    f x - r*(x-S) ≤ U := by
  let g : ℝ → ℝ := fun y ↦ f y - r*(y-S)
  let R := g '' Set.Ici S
  let M := sSup R
  have hbdd : BddAbove R := by
    refine ⟨C,?_⟩
    rintro _ ⟨y,hy,rfl⟩
    exact (sub_le_self _ (mul_nonneg hr.le (sub_nonneg.mpr hy))).trans (hc y (hS.trans hy))
  have hle (y : ℝ) (hy : S ≤ y) : g y ≤ M := le_csSup hbdd ⟨y,hy,rfl⟩
  have hne : R.Nonempty := ⟨g S,S,(le_refl S),rfl⟩
  have hmax : M ≤ max U (M-r*(3*b-a)/4) := by
    apply csSup_le hne
    rintro _ ⟨y,hy,rfl⟩
    change S ≤ y at hy
    by_cases hh : y ≤ S+b
    · apply le_max_of_le_left
      exact (sub_le_self _ (mul_nonneg hr.le (sub_nonneg.mpr hy))).trans (hu _ hy hh)
    apply le_max_of_le_right
    have h1 := hle (y+a) (by linarith)
    have h2 := hle (y-b) (by linarith)
    have h3 := hm y (by linarith)
    unfold g at h1 h2 ⊢
    linarith
  apply (hle x hx).trans
  rcases le_max_iff.mp hmax with h|h
  · exact h
  have h0 := mul_pos hr (sub_pos.mpr hd)
  linarith

lemma maximum_principle (ha : 0 < a) (hb : 0 < b) (hd : a < 3*b)
    (hm : Submean f a b) (hc : ∀ x ≥ 0, f x ≤ C)
    (hS : 0 ≤ S) (hu : ∀ x ≥ S, x ≤ S+b → f x ≤ U)
    (x : ℝ) (hx : S ≤ x) : f x ≤ U := by
  by_contra! h
  let r := (f x-U)/(x-S+1)
  have hp : 0 < x-S+1 := by linarith
  have hr : 0 < r := div_pos (sub_pos.mpr h) hp
  have he : r*(x-S+1) = f x-U := div_mul_cancel₀ _ hp.ne'
  have hi := tilted_maximum ha hb hd hm hc hS hu hr x hx
  linarith

lemma deficit_forward (ha : 0 < a) (_hb : 0 < b) (hm : Submean f a b)
    (hS : 0 ≤ S) (hu : ∀ x ≥ S, f x ≤ U) {x : ℝ} (hx : S+b ≤ x) (m : ℕ) :
    U-f (x+m*a) ≤ 4^m * (U-f x) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hp : 0 ≤ (m:ℝ)*a := by positivity
    have h1 := hm (x+m*a) (by linarith)
    have h2 := hu (x+m*a-b) (by linarith)
    rw [Nat.cast_succ,add_mul,one_mul,← add_assoc,pow_succ]
    linarith

lemma deficit_backward (ha : 0 < a) (hb : 0 < b) (hm : Submean f a b)
    (hS : 0 ≤ S) (hu : ∀ x ≥ S, f x ≤ U) {x : ℝ} (hx : S+b ≤ x) (n : ℕ) :
    U-f x ≤ 4^n * (U-f (x+n*b)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hp : 0 ≤ (n:ℝ)*b := by positivity
    have h1 := hm (x+n*b+b) (by linarith)
    rw [add_sub_cancel_right] at h1
    have h2 := hu (x+n*b+b+a) (by linarith)
    have h3 := hu (x+n*b) (by linarith)
    have hh : U - f (x+n*b) ≤ 4*(U - f (x+n*b+b)) := by linarith
    rw [Nat.cast_succ,add_mul,one_mul,← add_assoc,pow_succ,mul_assoc]
    exact ih.trans (mul_le_mul_of_nonneg_left hh (by positivity))

lemma deficit_shift (ha : 0 < a) (hb : 0 < b) (hm : Submean f a b)
    (hS : 0 ≤ S) (hu : ∀ x ≥ S, f x ≤ U) {δ : ℝ} {m n : ℕ}
    (he : n*b-m*a = δ) (hδ : 0 < δ) {x : ℝ} (hx : S+b ≤ x) :
    U-f x ≤ 4^(n+m) * (U-f (x+δ)) := by
  have h1 := deficit_backward ha hb hm hS hu hx n
  have h2 := deficit_forward ha hb hm hS hu (x:=x+δ) (by linarith) m
  rw [show x+δ+m*a=x+n*b by linarith] at h2
  rw [pow_add,mul_assoc]
  exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
end Scales
end
end CollatzVisits

end Drift

section SmallShift

/-
# Arbitrarily short downward moves by combined Collatz logarithmic steps
-/
open Real
namespace CollatzVisits
noncomputable section
namespace Scales

/-- A forward move of size a and a backward move of size b. -/
def FineSteps (a b : ℝ) : Prop :=
  ∀ ε > 0, ∃ m n : ℕ, 0 < n*b-m*a ∧ n*b-m*a < ε

lemma approaching {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {ε : ℝ} (he : 0 < ε) (hea : ε ≤ a) :
    ∃ n m : ℕ, 0 < n ∧ |n*b-m*a| < ε := by
  obtain ⟨r,hr⟩ := exists_nat_gt (a/ε)
  have hr' : 0<r := Nat.cast_pos.mp ((div_pos ha he).trans hr)
  obtain ⟨n,hn,_,hv⟩ := Real.exists_nat_abs_mul_sub_round_le (b/a) hr'
  let z : ℤ := round (n*(b/a))
  have hh : |n*b-z*a| < ε := by
    have hi : 1 / ((r:ℝ)+1) < ε / a := by
      rw [div_lt_div_iff₀ (by positivity) ha]
      linarith [(div_lt_iff₀ he).mp hr]
    have h₁ : (n:ℝ)*b/a-(z:ℝ) = (n*b-z*a)/a := by field_simp
    change |(n:ℝ)*(b/a)-(z:ℝ)| ≤ 1/((r:ℝ)+1) at hv
    rw [← mul_div_assoc,h₁,abs_div,abs_of_pos ha] at hv
    exact (div_lt_div_iff_of_pos_right ha).mp (hv.trans_lt hi)
  have hz : 0 ≤ z := by
    by_contra! hl
    have hu : (z:ℝ) ≤ -1 := by exact_mod_cast (show z ≤ -1 by omega)
    have h1 := (abs_lt.mp hh).2
    have h2 : 0 ≤ (n:ℝ)*b := by positivity
    nlinarith
  have hz' : (z.toNat:ℝ) = z := by exact_mod_cast (Int.toNat_of_nonneg hz)
  exact ⟨n,z.toNat,hn,by rw [hz'];exact hh⟩

lemma fine_of_irrational {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hirr : ∀ n m : ℕ, 0 < n → n*b ≠ m*a) : FineSteps a b := by
  intro ε he
  obtain ⟨n,m,hn,hh⟩ := approaching ha hb (lt_min he ha) (min_le_right _ _)
  have hu := lt_min_iff.mp hh
  rcases lt_or_gt_of_ne (hirr n m hn) with h|h
  · let d := m*a-n*b
    have hd : 0 < d := sub_pos.mpr h
    rw [abs_of_neg (sub_neg.mpr h),neg_sub] at hu
    have hd' : d < a := hu.2
    have hm : 0 < m := by
      by_contra! hm0
      rw [show m=0 by omega,Nat.cast_zero,zero_mul] at h
      exact h.not_ge (by positivity)
    let k := ⌊a/d⌋₊
    have hk : 1 ≤ k := (Nat.le_floor (by simpa using ((one_lt_div hd).mpr hd').le))
    have hs : k*d ≤ a := (le_div_iff₀ hd).mp (Nat.floor_le (by positivity))
    have ht : a < (k+1:ℝ)*d := (div_lt_iff₀ hd).mp (Nat.lt_floor_add_one _)
    have hv : ((k*n:ℕ):ℝ)*b-((k*m-1:ℕ):ℝ)*a = a-k*d := by
      rw [Nat.cast_sub (show 1 ≤ k*m by exact Nat.mul_pos hk hm)]
      unfold d
      push_cast
      ring
    refine ⟨k*m-1,k*n,?_,?_⟩
    · exact lt_of_le_of_ne (by rw [hv]; exact sub_nonneg.mpr hs)
        (Ne.symm (sub_ne_zero.mpr (hirr _ _ (Nat.mul_pos hk hn))))
    rw [hv]
    change d < ε ∧ d < a at hu
    nlinarith
  exact ⟨m,n,sub_pos.mpr h,(le_abs_self _).trans_lt hu.1⟩

def up := Real.log 2
def down := Real.log (3/2)

lemma up_pos : 0 < up := Real.log_pos (by norm_num)
lemma down_pos : 0 < down := Real.log_pos (by norm_num)

lemma drift : up < 3*down := by
  have hh := Real.log_lt_log (by norm_num : (0:ℝ)<2) (by norm_num : (2:ℝ) < (3/2)^3)
  rw [Real.log_pow] at hh
  norm_num at hh
  exact hh

lemma fine : FineSteps up down := by
  apply fine_of_irrational up_pos down_pos
  intro n m hn he
  have h := incommensurable (b:=3) (by decide) (by decide)
    (m:=((n+m:ℕ):ℤ)) (by omega) n
  unfold up down at he
  rw [Real.log_div (by norm_num) (by norm_num)] at he
  push_cast at h
  apply h
  linarith
end Scales
end
end CollatzVisits

end SmallShift

section TailPrinciple

/-
# Convergence from an asymmetric submean inequality

Short positive combinations of the two shifts propagate any fixed dip
to a full backward-step interval. A maximum principle then prevents
future values from returning to the limiting upper bound.
-/
open Filter
open scoped Topology
namespace CollatzVisits
noncomputable section
namespace Scales

def SlowlyRising (f : ℝ → ℝ) := ∀ ε > 0, ∃ δ > 0, ∀ x ≥ 0, ∀ y ≥ x,
  y ≤ x+δ → f y ≤ f x+ε

def tailBounds (f : ℝ → ℝ) := {U : ℝ | ∃ S ≥ 0, ∀ x ≥ S, f x ≤ U}

variable {f : ℝ → ℝ} {a b C S U t η δ D : ℝ}

lemma push_interval (hd : 1 ≤ D) (_hδ : 0 < δ) (he : 0 < η)
    (hlo : ∀ y ≥ t, y ≤ t+δ → η ≤ U-f y)
    (hm : ∀ x ≥ t, U-f x ≤ D*(U-f (x+δ))) (k : ℕ)
    (y : ℝ) (hy : t ≤ y) (hu : y ≤ t+(k+1:ℝ)*δ) :
    η ≤ D^k * (U-f y) := by
  induction k generalizing y with
  | zero =>
    rw [pow_zero,one_mul]
    apply hlo _ hy
    simpa using hu
  | succ k ih =>
    by_cases hb : y ≤ t+δ
    · have ha := hlo _ hy hb
      exact ha.trans (le_mul_of_one_le_left (he.le.trans ha) (one_le_pow₀ hd))
    rw [Nat.cast_succ] at hu
    have hl := ih (y-δ) (by linarith) (by linarith)
    have hh := hm (y-δ) (by linarith)
    rw [sub_add_cancel] at hh
    rw [pow_succ,mul_assoc]
    exact hl.trans (mul_le_mul_of_nonneg_left hh (pow_nonneg (zero_le_one.trans hd) _))

lemma tail_of_interval (ha : 0<a) (hb : 0<b) (hd : a<3*b)
    (hm : Submean f a b) (hc : ∀ x ≥ 0, f x ≤ C)
    (hS : 0 ≤ S) (hu : ∀ x ≥ S, f x ≤ U) {m n : ℕ}
    (hq : n*b-m*a = δ) (hδ : 0 < δ) (ht : S+b ≤ t) (he : 0 < η)
    (hlo : ∀ y ≥ t, y ≤ t+δ → η ≤ U-f y)
    (k : ℕ) (hk : b ≤ (k+1:ℝ)*δ) :
    U-η/(4^(n+m))^k ∈ tailBounds f := by
  have ht' : 0 ≤ t := by linarith
  refine ⟨t,ht',maximum_principle ha hb hd hm hc ht' ?_⟩
  intro y hy hyt
  have h1 : 1 ≤ (4:ℝ)^(n+m) := one_le_pow₀ (by norm_num)
  have h2 (x : ℝ) (hx : t ≤ x) := deficit_shift ha hb hm hS hu hq hδ (ht.trans hx)
  have h3 := push_interval h1 hδ he hlo h2 k y hy (by linarith)
  have h4 : η/(4^(n+m))^k ≤ U-f y := (div_le_iff₀ (by positivity)).mpr
    (by rw [mul_comm];exact h3)
  linarith

lemma upper_near (hc : ∀ x ≥ 0, f x ≤ C) {u : ℝ} (hu : sInf (tailBounds f) < u) :
    ∃ S ≥ 0, ∀ x ≥ S, f x ≤ u := by
  have hne : (tailBounds f).Nonempty := ⟨C,0,le_rfl,hc⟩
  obtain ⟨v,⟨S,hS,hv⟩,hv'⟩ := exists_lt_of_csInf_lt hne hu
  exact ⟨S,hS,fun x hx ↦ (hv x hx).trans hv'.le⟩

theorem mean_converges (ha : 0<a) (hb : 0<b) (hd : a<3*b)
    (hf : FineSteps a b) (hm : Submean f a b) (hc : ∀ x ≥ 0, f x ≤ C)
    (hp : ∀ x ≥ 0, 0 ≤ f x) (hr : SlowlyRising f) :
    Tendsto f atTop (𝓝 (sInf (tailBounds f))) := by
  let M := sInf (tailBounds f)
  have hbd : BddBelow (tailBounds f) := by
    refine ⟨0,?_⟩
    rintro U ⟨S,hS,hU⟩
    exact (hp S hS).trans (hU _ le_rfl)
  apply tendsto_order.2
  constructor
  · intro B hB
    change B < M at hB
    let η := (M-B)/2
    have he : 0 < η := by unfold η;linarith
    obtain ⟨z,hz,hlo⟩ := hr η he
    obtain ⟨m,n,hq,hs⟩ := hf z hz
    let δ := n*b-m*a
    have hδ : 0 < δ := hq
    obtain ⟨k,hk⟩ := exists_nat_gt (b/δ)
    have hk' : b ≤ (k+1:ℝ)*δ := by linarith [(div_lt_iff₀ hδ).mp hk]
    let W : ℝ := η/(4^(n+m))^k
    have hw : 0 < W := by unfold W;positivity
    let U := M+W/2
    have hU : M < U := by unfold U;linarith
    obtain ⟨S,hS,hu⟩ := upper_near hc hU
    filter_upwards [eventually_ge_atTop (S+b)] with x hx
    by_contra! hx'
    have hl (y : ℝ) (hy : x ≤ y) (hy' : y ≤ x+δ) : η ≤ U-f y := by
      have hh := hlo x (by linarith) y hy (by change δ < z at hs;linarith)
      unfold η at hh ⊢
      linarith
    have hv : U-W ∈ tailBounds f :=
      tail_of_interval ha hb hd hm hc hS hu (m:=m) (n:=n) rfl hδ hx he hl k hk'
    have hg : M ≤ U-W := csInf_le hbd hv
    unfold U at hg
    linarith
  intro B hB
  change M < B at hB
  obtain ⟨S,_,hu⟩ := upper_near hc (show M < (M+B)/2 by linarith)
  filter_upwards [eventually_ge_atTop S] with x hx
  linarith [hu x hx]
end Scales
end
end CollatzVisits

end TailPrinciple

section ScaleDensity

/-
# Densities of targets realized by paths of a prescribed slope

At a fixed horizon the reachability test using only the linear multiplier
is eventually periodic with odd period. At dyadic thresholds greater
than one its limiting density is exactly the true gain density.
-/
open Finset Filter
open scoped Classical Topology
namespace CollatzVisits
noncomputable section
namespace Scales

def attained (r : ℝ) (J y : ℕ) : Prop :=
  ∃ m j : ℕ, j ≤ J ∧ T^[j] m = y ∧ r*2^j ≤ (3:ℝ)^(odds j m)

lemma translate {r : ℝ} {J y : ℕ} (hy : attained r J y) : attained r J (y+3^J) := by
  obtain ⟨m,j,hj,rfl,hs⟩ := hy
  let k := 3^(J-odds j m)
  obtain ⟨hp,hq⟩ := lift_block j k m
  refine ⟨2^j*k+m,j,hj,?_,by rw [hp];exact hs⟩
  rw [hq,add_comm]
  unfold k
  rw [← pow_add,Nat.add_sub_of_le ((odds_le _ _).trans hj)]

lemma has_density (r : ℝ) (J : ℕ) :
    ∃ d : ℝ, Tendsto (frequency (attained r J)) atTop (𝓝 d) :=
  translated_density (B:=0) (by positivity : 0 < 3^J) (fun _ _ ↦ translate)

def ratio (r : ℝ) (J : ℕ) := (has_density r J).choose

lemma ratio_spec (r : ℝ) (J : ℕ) :
    Tendsto (frequency (attained r J)) atTop (𝓝 (ratio r J)) :=
  (has_density r J).choose_spec

lemma ratio_nonneg (r : ℝ) (J : ℕ) : 0 ≤ ratio r J :=
  ge_of_tendsto (ratio_spec r J) (Eventually.of_forall (fun _ ↦ by unfold frequency; positivity))

lemma ratio_le (r : ℝ) (J : ℕ) : ratio r J ≤ 1 := by
  apply le_of_tendsto (ratio_spec r J)
  filter_upwards [eventually_ge_atTop 1] with N hN
  rw [frequency,div_le_iff₀ (by positivity),one_mul]
  exact_mod_cast hits_le _ _

def density (r : ℝ) := sSup (Set.range (ratio r))

lemma ratio_bounded (r : ℝ) : BddAbove (Set.range (ratio r)) := by
  refine ⟨1,?_⟩
  rintro _ ⟨k,rfl⟩
  exact ratio_le _ _

lemma ratio_le_density (r : ℝ) (J : ℕ) : ratio r J ≤ density r :=
  le_csSup (ratio_bounded r) ⟨J,rfl⟩

lemma density_nonneg (r : ℝ) : 0 ≤ density r := (ratio_nonneg r 0).trans (ratio_le_density _ _)

lemma density_le (r : ℝ) : density r ≤ 1 := by
  apply csSup_le (Set.range_nonempty _)
  rintro _ ⟨k,rfl⟩
  exact ratio_le _ _

lemma compare_frequency {P Q : ℕ → Prop} (hs : ∀ y, P y → Q y) (N : ℕ) :
    frequency P N ≤ frequency Q N := by
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro y hy
  exact mem_filter.mpr ⟨(mem_filter.mp hy).1,hs _ (mem_filter.mp hy).2⟩

lemma density_anti : Antitone density := by
  intro r s h
  apply csSup_le (Set.range_nonempty _)
  rintro _ ⟨k,rfl⟩
  apply le_trans _ (ratio_le_density r k)
  apply le_of_tendsto_of_tendsto' (ratio_spec s k) (ratio_spec r k)
  intro N
  apply compare_frequency
  rintro _ ⟨m,j,hj,he,hu⟩
  exact ⟨m,j,hj,he,(mul_le_mul_of_nonneg_right h (by positivity)).trans hu⟩

lemma equal_on_tail {P Q : ℕ → Prop} {d e : ℝ}
    (hd : Tendsto (frequency P) atTop (𝓝 d)) (he : Tendsto (frequency Q) atTop (𝓝 e))
    (B : ℕ) (hb : ∀ y ≥ B, P y ↔ Q y) : d = e := by
  apply tendsto_nhds_unique _ (shell_limit he 0)
  apply (shell_limit hd 0).congr'
  filter_upwards [eventually_ge_atTop B] with k hk
  have hh : B ≤ 2^(k+0+0+8) := hk.trans ((show k ≤ k+0+0+8 by omega).trans Nat.lt_two_pow_self.le)
  have heq : shell P (2^(k+0+0+8)) = shell Q (2^(k+0+0+8)) := by
    apply filter_congr
    intro i _
    exact hb _ (hh.trans (Nat.le_add_right _ i))
  rw [heq]

lemma dyadic_iff {h J y : ℕ} (hh : 0 < h) (hy : 2^h*3^J ≤ y) :
    attained ((2:ℝ)^h) J y ↔ accessBy false h J y := by
  constructor
  · rintro ⟨m,j,hj,rfl,hs⟩
    rw [← pow_add] at hs
    have hl : 2^(h+j) ≤ 3^(odds j m) := by exact_mod_cast hs
    have he : 2^(h+j) ≠ 3^(odds j m) := by
      intro he
      have hd : 2 ∣ 3^(odds j m) := he ▸ dvd_pow_self 2 (by omega : h+j ≠ 0)
      exact (by decide : ¬ 2 ∣ (3:ℕ)) (Nat.prime_two.dvd_of_dvd_pow hd)
    have hm : 0 < m := by
      by_contra! hn
      have he0 : T^[j] 0 = 0 := (ordinary j 0).symm.trans (zero_course _)
      rw [show m=0 by omega,he0] at hy
      exact (Nat.not_lt_of_ge hy) (by positivity)
    refine ⟨m,j,hj,?_,Or.inl rfl⟩
    apply Nat.lt_of_mul_lt_mul_left (a:=2^j)
    rw [← mul_assoc,mul_comm (2^j),← pow_add]
    exact (Nat.mul_lt_mul_of_pos_right (lt_of_le_of_ne hl he) hm).trans_le (lower _ _)
  rintro ⟨m,j,hj,hm,he|⟨he,_⟩⟩
  · refine ⟨m,j,hj,he,?_⟩
    rw [← pow_add]
    have h1 : 2^j*y ≤ 3^(odds j m)*m + 3^J := by
      rw [← he]
      have h2 := affine_cap j m
      rw [mul_add,mul_one] at h2
      exact (Nat.le_add_right _ _).trans (h2.trans
        (Nat.add_le_add_left (Nat.pow_le_pow_right (by decide) hj) _))
    exact_mod_cast global_slope hm hy h1
  cases he

theorem density_dyadic {h : ℕ} (hh : 0 < h) :
    density ((2:ℝ)^h) = gainDensity false h := by
  apply le_antisymm
  · apply csSup_le (Set.range_nonempty _)
    rintro _ ⟨J,rfl⟩
    obtain ⟨e,he⟩ := partial_density false h J
    rw [equal_on_tail (ratio_spec _ _) he (2^h*3^J) (fun _ hy ↦ dyadic_iff hh hy)]
    apply le_of_tendsto_of_tendsto' he (gainDensity_spec false h)
    intro N
    apply compare_frequency
    rintro _ ⟨m,j,_,hm,he⟩
    exact ⟨m,j,hm,he⟩
  apply le_of_tendsto (past_limit h)
  apply Eventually.of_forall
  intro k
  rw [← equal_on_tail (ratio_spec ((2:ℝ)^h) (64*(k+1))) (pastRatio_spec h k)
    (2^h*3^(64*(k+1))) (fun _ hy ↦ dyadic_iff hh hy)]
  exact ratio_le_density _ _
end Scales
end
end CollatzVisits

end ScaleDensity

section ScaleBranch

/-
# A mean inequality for the limiting density of targets

The last shortcut step is either a halving or an odd step. In the source
interval the two parity classes each receive exactly half the density of
the parent target event. The corresponding changes of interval length
and multiplier give the two terms in the inequality.
-/
open Finset Filter
open scoped Classical Topology
namespace CollatzVisits
noncomputable section
namespace Scales

def ev (r : ℝ) (J n : ℕ) := attained r J n ∧ Even n
def od (r : ℝ) (J n : ℕ) := attained r J n ∧ Odd n

lemma parity_density (r : ℝ) (J : ℕ) (P : ℕ → Prop)
    (hp : ∀ n, P n → P (n+2)) (hP : Tendsto (frequency P) atTop (𝓝 (1/2:ℝ))) :
    Tendsto (frequency (fun n ↦ attained r J n ∧ P n)) atTop
      (𝓝 (ratio r J * (1/2))) :=
  coprime_independence (P:=attained r J) (Q:=P) (p:=3^J) (q:=2) (B:=0) (C:=0)
    (by positivity) (by decide) ((by decide : Nat.Coprime 3 2).pow_left _)
    (fun _ _ ↦ translate) (fun n _ ↦ hp n) (ratio_spec r J) hP

lemma even_density (r : ℝ) (J : ℕ) :
    Tendsto (frequency (ev r J)) atTop (𝓝 (ratio r J * (1/2))) := by
  apply parity_density r J Even
  · intro n h; rw [Nat.even_iff] at h ⊢;omega
  have hh (n : ℕ) (_ : 0 ≤ n) : Even n ↔ n%2 ∈ ({0} : Finset ℕ) := by
    rw [Nat.even_iff,mem_singleton]
  simpa using residue_frequency (p:=2) (by decide) (by decide) hh

lemma odd_density (r : ℝ) (J : ℕ) :
    Tendsto (frequency (od r J)) atTop (𝓝 (ratio r J * (1/2))) := by
  apply parity_density r J Odd
  · intro n h;rw [Nat.odd_iff] at h ⊢;omega
  have hh (n : ℕ) (_ : 0 ≤ n) : Odd n ↔ n%2 ∈ ({1} : Finset ℕ) := by
    rw [Nat.odd_iff,mem_singleton]
  simpa using residue_frequency (p:=2) (by decide) (by decide) hh

lemma branch_count {r : ℝ} (hr : 1 < r) (J N : ℕ) :
    hits (attained r J) (3*N) ≤
      hits (ev (2*r) J) (6*N) + hits (od (2*r/3) J) (2*N) := by
  let E := upto (ev (2*r) J) (6*N)
  let O := upto (od (2*r/3) J) (2*N)
  have hs : upto (attained r J) (3*N) ⊆ E.image T ∪ O.image T := by
    intro y hy
    obtain ⟨hy,m,j,hj,rfl,hg⟩ := joint_mem.mp hy
    have hu := mem_range.mp hy
    cases j with
    | zero => simp at hg; linarith
    | succ j =>
      rw [Function.iterate_succ_apply'] at hu ⊢
      rw [odds_last] at hg
      by_cases he : Even (T^[j] m)
      · rw [if_pos he,add_zero,pow_succ] at hg
        have hw := peel_even he
        refine mem_union_left _ (mem_image.mpr ⟨T^[j] m,joint_mem.mpr
          ⟨mem_range.mpr (by omega),⟨m,j,by omega,rfl,?_⟩,he⟩,rfl⟩)
        linarith
      rw [if_neg he,pow_succ,pow_succ] at hg
      have hw := peel_odd he
      have ho : Odd (T^[j] m) := by rw [Nat.odd_iff];rw [Nat.even_iff] at he;omega
      refine mem_union_right _ (mem_image.mpr ⟨T^[j] m,joint_mem.mpr
        ⟨mem_range.mpr (by omega),⟨m,j,by omega,rfl,?_⟩,ho⟩,rfl⟩)
      linarith
  exact (card_le_card hs).trans ((card_union_le _ _).trans
    (Nat.add_le_add card_image_le card_image_le))

lemma at_scale (k : ℕ) (hk : 0 < k) : Tendsto (fun N : ℕ ↦ k*N) atTop atTop :=
  tendsto_atTop_mono (fun n ↦ Nat.le_mul_of_pos_left n hk) (tendsto_id (α:=ℕ))

lemma scale_frequency (P : ℕ → Prop) {k : ℕ} (hk : 0 < k) (N : ℕ) :
    (k:ℝ)*frequency P (k*N) = hits P (k*N)/(N:ℝ) := by
  rw [frequency,Nat.cast_mul]
  by_cases hn : N=0
  · simp [hn]
  field_simp

lemma ratio_step {r : ℝ} (hr : 1 < r) (J : ℕ) :
    ratio r J ≤ ratio (2*r) J + ratio (2*r/3) J / 3 := by
  have h0 := ((ratio_spec r J).comp (at_scale 3 (by decide))).const_mul 3
  have h1 := ((even_density (2*r) J).comp (at_scale 6 (by decide))).const_mul 6
  have h2 := ((odd_density (2*r/3) J).comp (at_scale 2 (by decide))).const_mul 2
  have hh (N : ℕ) : (3:ℝ)*frequency (attained r J) (3*N) ≤
      6*frequency (ev (2*r) J) (6*N) + 2*frequency (od (2*r/3) J) (2*N) := by
    have h3 := scale_frequency (attained r J) (k:=3) (by decide) N
    have h6 := scale_frequency (ev (2*r) J) (k:=6) (by decide) N
    have h2' := scale_frequency (od (2*r/3) J) (k:=2) (by decide) N
    norm_num only [Nat.cast_ofNat] at h3 h6 h2'
    rw [h3,h6,h2',← add_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast branch_count hr J N) (by positivity)
  have hle := le_of_tendsto_of_tendsto' h0 (h1.add h2) hh
  linarith

theorem density_step {r : ℝ} (hr : 1 < r) :
    density r ≤ density (2*r) + density (2*r/3) / 3 := by
  apply csSup_le (Set.range_nonempty _)
  rintro _ ⟨k,rfl⟩
  have h1 := ratio_le_density (2*r) k
  have h2 := ratio_le_density (2*r/3) k
  linarith [ratio_step hr k]
end Scales
end
end CollatzVisits

end ScaleBranch

section ScaleLimit

/-
# An asymptotic constant for the density of backward gains

The normalized slope density is bounded by the dyadic estimates. Its
two predecessor types give a biased submean inequality on log scale.
Monotonicity prevents fast increases. These facts force the existence
of a limit, without any assumption on convergence of Collatz orbits.
-/
open Filter Real
open scoped Topology
namespace CollatzVisits
noncomputable section
namespace Scales

def profile (x : ℝ) := (exp x)^2 * density (exp x)

lemma profile_nonneg (x : ℝ) : 0 ≤ profile x :=
  mul_nonneg (sq_nonneg _) (density_nonneg _)

lemma profile_bound (x : ℝ) (hx : 0 ≤ x) : profile x ≤ 5 := by
  obtain ⟨h,hh,hg⟩ := exists_nat_pow_near (show 1 ≤ exp x by simpa using exp_le_exp.mpr hx)
    (by norm_num : (1:ℝ)<2)
  have h1 := mul_le_mul (pow_le_pow_left₀ (exp_pos x).le hg.le 2)
    (density_anti hh) (density_nonneg (exp x)) (by positivity)
  apply le_trans h1
  cases h with
  | zero =>
    have h0 := density_le 1
    norm_num
    linarith
  | succ h =>
    rw [density_dyadic (Nat.succ_pos h),pow_succ (2:ℝ) (h.succ),mul_pow,
      ← pow_mul, mul_comm h.succ,pow_mul,show (2:ℝ)^2 = 4 by norm_num]
    linarith only [(shortcut_exact_bounds h.succ).2]

lemma profile_mean : Submean profile up down := by
  intro x hx
  have hx' : 1 < exp x := one_lt_exp_iff.mpr (down_pos.trans_le hx)
  have hh := mul_le_mul_of_nonneg_left (density_step hx') (sq_nonneg (exp x))
  have h1 : exp (x+up) = 2*exp x := by
    rw [exp_add,up,exp_log (by norm_num),mul_comm]
  have h2 : exp (x-down) = 2*exp x/3 := by
    rw [exp_sub,down,exp_log (by norm_num)]
    ring
  rw [profile,profile,profile,h1,h2]
  linarith

lemma profile_slow : SlowlyRising profile := by
  intro ε he
  let δ := log (1+ε/5)/2
  have hp : 1 < 1+ε/5 := by linarith
  have hδ : 0 < δ := half_pos (log_pos hp)
  refine ⟨δ,hδ,?_⟩
  intro x hx y hy hu
  have h1 : (exp y)^2 ≤ (1+ε/5)*(exp x)^2 := by
    rw [← exp_nat_mul,← exp_nat_mul,← exp_log (zero_lt_one.trans hp),← exp_add,exp_le_exp]
    norm_num
    unfold δ at hu
    linarith
  have h2 := density_anti (exp_le_exp.mpr hy)
  apply (mul_le_mul h1 h2 (density_nonneg _) (by positivity)).trans
  rw [mul_assoc]
  change (1+ε/5)*profile x ≤ profile x+ε
  nlinarith [profile_bound x hx]

def constant := sInf (tailBounds profile)

theorem profile_limit : Tendsto profile atTop (𝓝 constant) :=
  mean_converges up_pos down_pos drift fine profile_mean profile_bound
    (fun x _ ↦ profile_nonneg x) profile_slow

lemma profile_dyadic {h : ℕ} (hh : 0 < h) :
    profile (h*up) = 4^h*gainDensity false h := by
  rw [profile,up,exp_nat_mul,exp_log (by norm_num),density_dyadic hh,
      ← pow_mul,mul_comm h,pow_mul,show (2:ℝ)^2 = 4 by norm_num]

/-- For the shortcut map, the density of targets attained from m<y/2^h
multiplied by 4^h tends to a strictly positive finite constant. -/
theorem shortcut_asymptotic :
    Tendsto (fun h : ℕ ↦ 4^h*gainDensity false h) atTop (𝓝 constant) := by
  have ht : Tendsto (fun h : ℕ ↦ h*up) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const up_pos
  apply (profile_limit.comp ht).congr'
  filter_upwards [eventually_ge_atTop 1] with h hh
  exact profile_dyadic hh

theorem constant_bounds : 1 ≤ 6912*constant ∧ 12*constant ≤ 13 := by
  constructor
  · apply ge_of_tendsto (shortcut_asymptotic.const_mul 6912)
    exact Eventually.of_forall (fun h ↦ by rw [← mul_assoc]; exact (shortcut_exact_bounds h).1)
  apply le_of_tendsto (shortcut_asymptotic.const_mul 12)
  exact Eventually.of_forall (fun h ↦ by rw [← mul_assoc]; exact (shortcut_exact_bounds h).2)

lemma constant_pos : 0 < constant := by linarith [constant_bounds.1]

theorem ordinary_asymptotic :
    Tendsto (fun h : ℕ ↦ 4^h*gainDensity true h) atTop (𝓝 (5*constant/2)) := by
  apply (tendsto_add_atTop_iff_nat 1).mp
  have h1 := (tendsto_add_atTop_iff_nat 1).mpr shortcut_asymptotic
  have h2 := (h1.add (shortcut_asymptotic.const_mul 4)).div_const 2
  rw [show (constant+4*constant)/2=5*constant/2 by ring] at h2
  apply h2.congr'
  apply Eventually.of_forall
  intro h
  dsimp only
  rw [ordinary_density_identity,pow_succ]
  ring

theorem density_ratio :
    Tendsto (fun h : ℕ ↦ gainDensity true h/gainDensity false h) atTop (𝓝 (5/2:ℝ)) := by
  have hh := ordinary_asymptotic.div shortcut_asymptotic constant_pos.ne'
  rw [show 5*constant/2/constant=(5:ℝ)/2 by field_simp [constant_pos.ne']] at hh
  apply hh.congr'
  exact Eventually.of_forall (fun h ↦ mul_div_mul_left _ _ (by positivity : (4:ℝ)^h ≠ 0))
end Scales
end
end CollatzVisits

end ScaleLimit
