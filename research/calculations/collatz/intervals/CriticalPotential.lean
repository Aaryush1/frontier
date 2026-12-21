import TranslatedIntervals

/-! Uniform potential estimates centered at an arbitrary integer. -/

section RadialCost

/- Annuli around an arbitrary integer center at the square-root logarithmic endpoint. -/

open Finset Real
open scoped Classical
namespace CollatzVisits.Critical
noncomputable section
namespace Edge

def radius (z y : ℕ) := max 1 (Nat.dist z y)

def shellIndex (z y : ℕ) := Nat.log 2 (radius z y)

def groupIndex (n : ℕ) := Nat.log 2 (n+1)

def radial (a : ℝ) (z y : ℕ) :=
  let r : ℝ := radius z y
  √(1+log r) / (r^exponent * (1+log (1+log r))^a)

def shellPrice (a : ℝ) := 2*localAllowance*R^2 * (4:ℝ)^a

lemma shellPrice_pos (a : ℝ) : 0 < shellPrice a := by
  have := localAllowance_pos
  have := R_pos
  unfold shellPrice
  positivity

lemma radius_pos (z y : ℕ) : 0 < radius z y := by unfold radius;omega

lemma radial_nonneg (a : ℝ) (z y : ℕ) : 0 ≤ radial a z y := by
  have hr := radius_pos z y
  have h1 := log_nonneg (show (1:ℝ) ≤ radius z y by exact_mod_cast hr)
  have h2 := log_nonneg (show (1:ℝ) ≤ 1+log (radius z y) by linarith)
  unfold radial
  positivity

lemma annulus_close {n z : ℕ} {S : Finset ℕ} (h : ∀ y ∈ S, shellIndex z y=n) :
    close (n+2) S := by
  have hh (y : ℕ) (hy : y ∈ S) : Nat.dist z y < 2^(n+1) := by
    have hu := Nat.lt_pow_succ_log_self (by decide : 1<2) (radius z y)
    rw [←show n=Nat.log 2 (radius z y) from (h y hy).symm] at hu
    exact (le_max_right _ _).trans_lt hu
  intro y hy w hw
  have h1 := hh y hy
  have h2 := hh w hw
  unfold Nat.dist at h1 h2
  rw [pow_succ]
  omega

lemma log_first {n r : ℕ} (hr : 0 < r) (hn : Nat.log 2 r = n) :
    ((n:ℝ)+1)/2 ≤ 1+log (r:ℝ) ∧ 1+log (r:ℝ) ≤ n+10 := by
  have h1 : (2:ℝ)^n ≤ r := by rw [←hn];exact_mod_cast Nat.pow_log_le_self 2 hr.ne'
  have h2 : (r:ℝ) ≤ 2^(n+1) := by
    rw [←hn]
    exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1<2) r).le
  have hn1 := log_le_log (by positivity) h1
  have hn2 := log_le_log (by positivity) h2
  rw [log_pow] at hn1 hn2
  push_cast at hn2
  have hl := one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2)
  have hu := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
  have hv := Nat.cast_nonneg (α:=ℝ) n
  norm_num at hl
  constructor <;> nlinarith

lemma log_second {n r : ℕ} (hr : 0 < r) (hn : Nat.log 2 r = n) :
    ((groupIndex n:ℝ)+1)/4 ≤ 1+log (1+log (r:ℝ)) := by
  have h1 := (log_first hr hn).1
  have h2 := (log_first (Nat.succ_pos n) (show Nat.log 2 (n+1) = groupIndex n from rfl)).1
  push_cast at h2
  have h3 := log_le_log (by positivity) h1
  rw [log_div (by positivity) (by norm_num)] at h3
  have h4 := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
  have h5 := log_nonneg (show (1:ℝ) ≤ r by exact_mod_cast hr)
  have h6 := log_nonneg (show (1:ℝ) ≤ 1+log (r:ℝ) by linarith)
  linarith

lemma radial_bound {a : ℝ} (ha : 0 ≤ a) {z y n : ℕ} (hn : shellIndex z y=n) :
    radial a z y ≤ √((n:ℝ)+10) / (R^n * (((groupIndex n:ℝ)+1)/4)^a) := by
  have hr := radius_pos z y
  have hp := R_pos
  have hx : (2:ℝ)^n ≤ radius z y := by
    rw [←hn,shellIndex]
    exact_mod_cast Nat.pow_log_le_self 2 hr.ne'
  have hv : R^n ≤ (radius z y:ℝ)^exponent := by
    rw [←entropy_power,←Real.rpow_mul_natCast (by norm_num),mul_comm,
      Real.rpow_natCast_mul (by norm_num)]
    exact Real.rpow_le_rpow (by positivity) hx exponent_pos.le
  unfold radial
  apply div_le_div₀ (by positivity) (Real.sqrt_le_sqrt (log_first hr hn).2) (by positivity)
  exact mul_le_mul hv (Real.rpow_le_rpow (by positivity) (log_second hr hn) ha)
    (by positivity) (by positivity)

lemma radial_shell {a : ℝ} (ha : 0 ≤ a) {x n z : ℕ} {S : Finset ℕ}
    (h : ∀ y ∈ S, shellIndex z y=n) (hp : ∀ y ∈ S, linked x y) :
    ∑ y ∈ S, radial a z y ≤ shellPrice a / (2^(groupIndex n)*((groupIndex n:ℝ)+1)^a) := by
  have hr := R_pos
  have hv := local_dyadic (annulus_close h) hp
  rw [←weight,weight_sqrt] at hv
  push_cast at hv
  have hh : ((n:ℝ)+2)+8=n+10 := by ring
  rw [hh,pow_add] at hv
  have hg : (2:ℝ)^(groupIndex n) ≤ n+10 := by
    have h1 : (2:ℝ)^(groupIndex n) ≤ (n:ℝ)+1 := by
      exact_mod_cast Nat.pow_log_le_self 2 (Nat.succ_ne_zero n)
    linarith
  have hs : (S.card:ℝ)*√((n:ℝ)+10)*2^(groupIndex n) ≤ 2*localAllowance*(R^n*R^2) := by
    apply (mul_le_mul_of_nonneg_left hg (by positivity :
      0 ≤ (S.card:ℝ)*√((n:ℝ)+10))).trans
    apply le_trans _ hv
    rw [pow_succ (√ _),Real.sq_sqrt (by positivity)]
    exact le_of_eq (by ring)
  apply (sum_le_card_nsmul _ _ _ (fun y hy ↦ radial_bound ha (h y hy))).trans
  rw [nsmul_eq_mul,Real.div_rpow (by positivity) (by norm_num),shellPrice]
  field_simp
  linarith

end Edge
end
end CollatzVisits.Critical

end RadialCost

section RadialTail

/- Uniform convergence of the critical potential with a logarithmic square root and an iterated logarithm. -/

open Finset Real
open scoped Classical
namespace CollatzVisits.Critical
noncomputable section
namespace Edge

open CollatzConjecture

def side (a : ℝ) (n : ℕ) := 1 / ((n:ℝ)+1)^a

def radialBudget (a : ℝ) := 2*shellPrice a * ∑' j, side a j

lemma side_summable {a : ℝ} (ha : 1 < a) : Summable (side a) := by
  have hh := (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_rpow.mpr ha)
  unfold side
  simpa using hh

lemma block_price (a : ℝ) (K j : ℕ) :
    ∑ n ∈ (range K).filter (fun n ↦ groupIndex n=j),
        shellPrice a / (2^(groupIndex n)*((groupIndex n:ℝ)+1)^a)
      ≤ 2*shellPrice a * side a j := by
  let B := (range K).filter (fun n ↦ groupIndex n=j)
  have hb : B ⊆ range (2^(j+1)) := by
    intro n hn
    have hh : n+1 < 2^(groupIndex n+1) := Nat.lt_pow_succ_log_self (by decide : 1<2) _
    rw [(mem_filter.mp hn).2] at hh
    exact mem_range.mpr (by omega)
  have hh := card_le_card hb
  rw [card_range] at hh
  have hv : (B.card:ℝ) ≤ 2^(j+1) := by exact_mod_cast hh
  have hs := shellPrice_pos a
  apply (sum_le_card_nsmul _ _ (shellPrice a / (2^j*((j:ℝ)+1)^a))
    (fun n hn ↦ by rw [(mem_filter.mp hn).2])).trans
  rw [nsmul_eq_mul]
  apply (mul_le_mul_of_nonneg_right hv (by positivity)).trans_eq
  rw [pow_succ,side]
  field_simp

lemma all_shells {a : ℝ} (ha : 1 < a) (K : ℕ) :
    ∑ n ∈ range K, shellPrice a / (2^(groupIndex n)*((groupIndex n:ℝ)+1)^a)
      ≤ radialBudget a := by
  have hf : ∀ n ∈ range K, groupIndex n ∈ range (K+1) := by
    intro n hn
    have ht := mem_range.mp hn
    have hu : groupIndex n ≤ n+1 := Nat.log_le_self _ _
    exact mem_range.mpr (by omega)
  rw [←sum_fiberwise_of_maps_to hf]
  apply (sum_le_sum (fun j _ ↦ block_price a K j)).trans
  rw [←mul_sum,radialBudget]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by norm_num) (shellPrice_pos _).le)
  exact (side_summable ha).sum_le_tsum _ (fun i _ ↦ by unfold side;positivity)

theorem radial_uniform {a : ℝ} (ha : 1 < a) (z : ℕ) {x : ℕ} {S : Finset ℕ}
    (hp : ∀ y ∈ S, linked x y) : ∑ y ∈ S, radial a z y ≤ radialBudget a := by
  have hf : ∀ y ∈ S, shellIndex z y ∈ range (S.sup (shellIndex z)+1) :=
    fun _ hy ↦ mem_range.mpr (Nat.lt_succ_of_le (le_sup (f:=shellIndex z) hy))
  rw [←sum_fiberwise_of_maps_to hf]
  apply le_trans _ (all_shells ha (S.sup (shellIndex z)+1))
  apply sum_le_sum
  intro n _
  apply radial_shell (x:=x) (by linarith)
  · exact fun _ hy ↦ (mem_filter.mp hy).2
  exact fun _ hy ↦ hp _ (mem_filter.mp hy).1

theorem radial_tail {a b : ℝ} (hb : 1 < b) (hba : b < a) {z D x : ℕ} {S : Finset ℕ}
    (hD : 0 < D) (hd : ∀ y ∈ S, D ≤ radius z y) (hp : ∀ y ∈ S, linked x y) :
    ∑ y ∈ S, radial a z y ≤ radialBudget b / (1+log (1+log (D:ℝ)))^(a-b) := by
  have h1 := log_nonneg (show (1:ℝ) ≤ D by exact_mod_cast hD)
  have h2 := log_nonneg (show (1:ℝ) ≤ 1+log (D:ℝ) by linarith)
  rw [le_div_iff₀ (by positivity),sum_mul]
  apply le_trans _ (radial_uniform hb z hp)
  apply sum_le_sum
  intro y hy
  have hr := radius_pos z y
  have h3 := log_nonneg (show (1:ℝ) ≤ radius z y by exact_mod_cast hr)
  have h4 := log_nonneg (show (1:ℝ) ≤ 1+log (radius z y) by linarith)
  have ht : 1+log (1+log (D:ℝ)) ≤ 1+log (1+log (radius z y:ℝ)) := by
    have := hd y hy
    gcongr
  have hu := Real.rpow_le_rpow (by positivity) ht (sub_pos.mpr hba).le
  apply (mul_le_mul_of_nonneg_left hu (radial_nonneg _ _ _)).trans_eq
  simp only [radial]
  rw [Real.rpow_sub (by positivity)]
  field_simp

theorem radial_simple {a : ℝ} (ha : 1 < a) (z : ℕ) {x : ℕ} {f : ℕ → ℕ}
    (hp : ∀ i, linked x (f i)) (hf : Function.Injective f) :
    Summable (fun i ↦ radial a z (f i)) := by
  apply summable_of_sum_le (c:=radialBudget a) (fun i ↦ radial_nonneg _ _ _)
  intro A
  rw [←sum_image hf.injOn]
  apply radial_uniform ha z (x:=x)
  intro y hy
  obtain ⟨i,_,rfl⟩ := mem_image.mp hy
  exact hp i

theorem ordinary_radial {a : ℝ} (ha : 1 < a) (z : ℕ) {x : ℕ}
    (hf : Function.Injective (fun i : ℕ ↦ collatzStep^[i] x)) :
    Summable (fun i : ℕ ↦ radial a z (collatzStep^[i] x)) :=
  radial_simple ha z (x:=x) (fun i ↦ linked_ordinary ⟨i,rfl⟩) hf

theorem shortcut_radial {a : ℝ} (ha : 1 < a) (z : ℕ) {x : ℕ}
    (hf : Function.Injective (fun i : ℕ ↦ T^[i] x)) :
    Summable (fun i : ℕ ↦ radial a z (T^[i] x)) :=
  radial_simple ha z (x:=x) (fun i ↦ Or.inl ⟨i,rfl⟩) hf

end Edge
end
end CollatzVisits.Critical

end RadialTail
