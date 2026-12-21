import Submean

/-! Real thresholds, ternary restrictions and the asymptotic absence of overlap. -/

section Actual

/-
# Real thresholds and the exact distribution of backward gains

The analytic profile counts linear multipliers, using weak inequality.
Actual gains use strict inequality on integer paths. At threshold r>1,
a word of exactly the stated slope has a positive affine correction, so
these choices agree at large heights for any fixed word length.
-/
open Finset Filter
open scoped Classical Topology
namespace CollatzVisits
noncomputable section
namespace Scales

def past (r : ℝ) (y : ℕ) := ∃ m j : ℕ, r*m < y ∧ T^[j] m = y

lemma correction_positive {j m : ℕ} (h : 0 < odds j m) : 0 < liftError j m := by
  induction j generalizing m with
  | zero => simp at h
  | succ j ih =>
    by_cases he : Even m
    · rw [lift_error_even _ _ he]
      rw [odds_succ,if_pos he,add_zero] at h
      exact Nat.mul_pos (by decide) (ih h)
    rw [lift_error_odd _ _ he]
    positivity

lemma slope_implies_gain {r : ℝ} (hr : 1 < r) {J y : ℕ} (ha : attained r J y) :
    past r y := by
  obtain ⟨m,j,_,rfl,hq⟩ := ha
  have ho : 0 < odds j m := by
    by_contra! hn
    rw [show odds j m=0 by omega,pow_zero] at hq
    have hh : 1 ≤ (2:ℝ)^j := one_le_pow₀ (by norm_num)
    nlinarith
  have hh : 3^(odds j m)*m < 2^j*T^[j] m := by
    rw [← lift_error_id]
    exact Nat.lt_add_of_pos_left (correction_positive ho)
  have h1 : (3:ℝ)^(odds j m)*m < 2^j*T^[j] m := by exact_mod_cast hh
  refine ⟨m,j,?_,rfl⟩
  apply lt_of_mul_lt_mul_left _ (by positivity : (0:ℝ) ≤ 2^j)
  rw [←mul_assoc,mul_comm (2^j)]
  exact (mul_le_mul_of_nonneg_right hq (by positivity)).trans_lt h1

def edge (r : ℝ) (J j q : ℕ) := ⌈r*3^J/(r*2^j-3^q)⌉₊

def floorHeight (r : ℝ) (J : ℕ) :=
  max ⌈r*2^J⌉₊ (((range (J+1)) ×ˢ (range (J+1))).sup (fun p ↦ edge r J p.1 p.2))

lemma short_multiplier {r : ℝ} (hr : 1 < r) {J y m j : ℕ}
    (hy : floorHeight r J ≤ y) (hj : j ≤ J) (hm : r*m < y) (he : T^[j] m = y) :
    r*2^j ≤ (3:ℝ)^(odds j m) := by
  by_contra! hu
  let q := odds j m
  have hq : q ≤ J := (odds_le _ _).trans hj
  have he1 : edge r J j q ≤ y := by
    apply le_trans _ (max_le_iff.mp hy).2
    exact le_sup (b:=(j,q)) (s:=(range (J+1) ×ˢ range (J+1))) (f:=fun p : ℕ × ℕ ↦ edge r J p.1 p.2)
      (mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hj),mem_range.mpr (Nat.lt_succ_of_le hq)⟩)
  have hu' : r*3^J/(r*2^j-3^q) ≤ y := (Nat.le_ceil _).trans (Nat.cast_le.mpr he1)
  have hh : r*3^J ≤ (y:ℝ)*(r*2^j-3^q) := (div_le_iff₀ (sub_pos.mpr hu)).mp hu'
  have ht : 2^j*y ≤ 3^q*m+3^J := by
    rw [← he]
    have h2 := affine_cap j m
    rw [mul_add,mul_one] at h2
    exact (Nat.le_add_right _ _).trans (h2.trans
      (Nat.add_le_add_left (Nat.pow_le_pow_right (by decide) hj) _))
  have ht' : (2:ℝ)^j*y ≤ 3^q*m+3^J := by exact_mod_cast ht
  linarith only [hh,mul_le_mul_of_nonneg_left ht' (by linarith : 0 ≤ r),
    mul_lt_mul_of_pos_left hm (by positivity : (0:ℝ)<3^q)]

lemma short_slope {r : ℝ} (hr : 1 < r) {J y m j : ℕ}
    (hy : floorHeight r J ≤ y) (hj : j ≤ J) (hm : r*m < y) (he : T^[j] m = y) :
    attained r J y :=
  ⟨m,j,hj,he,short_multiplier hr hy hj hm he⟩

lemma long_origin {r : ℝ} (hr : 1 < r) {J y N x : ℕ}
    (hy : y < N) (h2 : r*2^J ≤ y) (hx' : r*x < y) (h1 : (y:ℝ) ≤ r*T^[J] x) :
    x ∈ denseTail N J 0 := by
  have hr' : 0 < r := by linarith
  have h3 : 2^J ≤ T^[J] x := by exact_mod_cast le_of_mul_le_mul_left (h2.trans h1) hr'
  have h4 : x < T^[J] x := by exact_mod_cast lt_of_mul_lt_mul_left (hx'.trans_le h1) hr'.le
  have h5 : x < y := by exact_mod_cast (le_mul_of_one_le_left (by positivity) hr.le).trans_lt hx'
  refine mem_filter.mpr ⟨mem_range.mpr (h5.trans hy),?_⟩
  apply Nat.lt_of_mul_lt_mul_right (a:=T^[J] x)
  refine lt_of_le_of_lt (upper J x) ?_
  rw [add_zero,mul_comm 2,mul_assoc]
  exact Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)

lemma past_long {r : ℝ} (hr : 1 < r) {J y N : ℕ}
    (hJ : 0 < J) (hy : y < N) (hl : floorHeight r J ≤ y) (hp : past r y)
    (hn : ¬ attained r J y) : y ∈ visited (denseTail N J 0) N := by
  have hr' : 0 < r := by linarith
  obtain ⟨m,j,hm,he⟩ := hp
  have hx : m < ⌈(y:ℝ)/r⌉₊ := Nat.lt_ceil.mpr ((lt_div_iff₀ hr').mpr (by rwa [mul_comm]))
  obtain ⟨x,k,hx,hk,hh⟩ := last_merge hx he
  have hx' : r*x < y := by
    rw [mul_comm]
    exact (lt_div_iff₀ hr').mp (Nat.lt_ceil.mp hx)
  have hk' : J < k := lt_of_not_ge (fun h ↦ hn (short_slope hr hl h hx' hk))
  have h1 : (y:ℝ) ≤ r*T^[J] x := by
    rw [mul_comm]
    exact (div_le_iff₀ hr').mp ((Nat.le_ceil _).trans (Nat.cast_le.mpr (hh J hJ hk'.le)))
  have h2 : r*2^J ≤ y := (Nat.le_ceil _).trans (Nat.cast_le.mpr (max_le_iff.mp hl).1)
  exact mem_visited.mpr ⟨hy,x,long_origin hr hy h2 hx' h1,k,hk⟩
end Scales
end
end CollatzVisits

end Actual

section RealLaw

/-
# Natural densities and an exact inverse square law at arbitrary ratios

For each real r>1, the proportion of targets y attained from any
shortcut input m with r·m<y converges to density r. As r grows through
all real values, the product r²·density r tends to a positive constant.
-/
open Filter Finset
open scoped Classical Topology
namespace CollatzVisits
noncomputable section
namespace Scales

lemma actual_cutoff {r : ℝ} (hr : 1 < r) {N a : ℕ} (ha : 0<a)
    (hN : 2^(a+64*a) ≤ N) (hB : floorHeight r (64*a)*2^a ≤ N) :
    hits (past r) N * 2^a ≤ hits (attained r (64*a)) N * 2^a + 263*N := by
  let J := 64*a
  have hs : upto (past r) N ⊆
      upto (attained r J) N ∪ (range (floorHeight r J) ∪ visited (denseTail N J 0) N) := by
    intro y hy
    obtain ⟨hy,hp⟩ := joint_mem.mp hy
    by_cases hj : attained r J y
    · exact mem_union_left _ (joint_mem.mpr ⟨hy,hj⟩)
    apply mem_union_right
    by_cases hl : y < floorHeight r J
    · exact mem_union_left _ (mem_range.mpr hl)
    exact mem_union_right _ (past_long hr (by unfold J; positivity) (mem_range.mp hy)
      (le_of_not_gt hl) hp hj)
  have hv := (card_le_card hs).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left (card_union_le _ _) _))
  rw [card_range] at hv
  have hh := Nat.mul_le_mul_right (2^a) hv
  rw [add_mul,add_mul] at hh
  exact hh.trans (Nat.add_le_add_left ((Nat.add_le_add hB (transfer_small hN)).trans
    (by omega)) _)

lemma actual_approx {r : ℝ} (hr : 1 < r) {a : ℕ} (ha : 0 < a) :
    ∀ᶠ N in atTop, frequency (past r) N ≤
      frequency (attained r (64*a)) N + 263*(1/2:ℝ)^a := by
  filter_upwards [eventually_ge_atTop (2^(a+64*a)),
    eventually_ge_atTop (floorHeight r (64*a)*2^a)] with N hN hB
  have hh : (hits (past r) N:ℝ) * 2^a ≤ hits (attained r (64*a)) N * 2^a + 263*N := by
    exact_mod_cast actual_cutoff hr ha hN hB
  have h0 : 0 < N := lt_of_lt_of_le (by positivity) hN
  rw [frequency,frequency,div_pow,one_pow]
  field_simp
  linarith

theorem past_density {r : ℝ} (hr : 1 < r) :
    Tendsto (frequency (past r)) atTop (𝓝 (density r)) := by
  apply tendsto_order.2
  constructor
  · intro B hB
    obtain ⟨_,⟨J,rfl⟩,hj⟩ := exists_lt_of_lt_csSup (Set.range_nonempty (ratio r)) hB
    filter_upwards [(ratio_spec r J).eventually (lt_mem_nhds hj)] with N hN
    exact hN.trans_le (compare_frequency (fun _ ↦ slope_implies_gain hr) N)
  intro B hB
  obtain ⟨a,ha,he⟩ := ((eventually_ge_atTop 1).and
    ((half_limit.const_mul 263).eventually (gt_mem_nhds
      (show (263:ℝ)*0 < B-density r by linarith)))).exists
  have hg : ratio r (64*a) + 263*(1/2:ℝ)^a < B := by
    have hh := ratio_le_density r (64*a)
    linarith
  have ht := (ratio_spec r (64*a)).add_const (263*(1/2:ℝ)^a)
  filter_upwards [actual_approx hr ha,ht.eventually (gt_mem_nhds hg)] with N h1 h2
  exact h1.trans_lt h2

theorem inverse_square_limit :
    Tendsto (fun r : ℝ ↦ r^2*density r) atTop (𝓝 constant) := by
  apply (profile_limit.comp Real.tendsto_log_atTop).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
  rw [Function.comp_apply,profile,Real.exp_log hr]

theorem shortcut_law :
    ∃ κ : ℝ, 0 < κ ∧ 1 ≤ 6912*κ ∧ 12*κ ≤ 13 ∧
      (∀ r : ℝ, 1 < r → Tendsto (frequency (past r)) atTop (𝓝 (density r))) ∧
      Tendsto (fun r : ℝ ↦ r^2*density r) atTop (𝓝 κ) :=
  ⟨constant,constant_pos,constant_bounds.1,constant_bounds.2,fun _ hr ↦ past_density hr,
    inverse_square_limit⟩
end Scales
end
end CollatzVisits

end RealLaw

section OrdinaryReal

/-
# The asymptotic density for ordinary Collatz gains

At each real threshold r>2 the ordinary density is the average of
the shortcut densities at r and r/2. This gives the factor 5/2 for
the limiting constant.
-/
open CollatzConjecture Filter Finset
open scoped Classical Topology
namespace CollatzVisits
noncomputable section
namespace Scales

lemma ratio_limit (r : ℝ) : Tendsto (ratio r) atTop (𝓝 (density r)) := by
  apply tendsto_order.2
  constructor
  · intro C hC
    obtain ⟨_,⟨J,rfl⟩,hj⟩ := exists_lt_of_lt_csSup (Set.range_nonempty (ratio r)) hC
    filter_upwards [eventually_ge_atTop J] with k hk
    apply hj.trans_le
    apply le_of_tendsto_of_tendsto' (ratio_spec r J) (ratio_spec r k)
    intro N
    apply compare_frequency
    rintro _ ⟨m,j,hj,he,hq⟩
    exact ⟨m,j,hj.trans hk,he,hq⟩
  intro C hC
  exact Eventually.of_forall (fun k ↦ (ratio_le_density r k).trans_lt hC)

lemma odd_limit : Tendsto (frequency Odd) atTop (𝓝 (1/2:ℝ)) := by
  have he : (excursion 0) = Odd := funext (fun n ↦ propext (excursion_zero n))
  rw [← he]
  exact excursion_half

lemma odd_past {r : ℝ} (hr : 1 < r) :
    Tendsto (frequency (fun n ↦ past r n ∧ Odd n)) atTop (𝓝 (density r*(1/2))) := by
  apply independence_limit (past_density hr) odd_limit (attained r)
    (fun _ ↦ Odd) (ratio r) (fun _ ↦ 1/2) (ratio_limit r) tendsto_const_nhds
  · exact fun _ _ ↦ slope_implies_gain hr
  · exact fun _ _ h ↦ h
  · exact ratio_spec r
  · exact fun _ ↦ odd_limit
  exact odd_density r

def usual (r : ℝ) (y : ℕ) := ∃ m j : ℕ, r*m < y ∧ collatzStep^[j] m = y

def ordinaryDensity (r : ℝ) := (density r + density (r/2))/2

lemma odd_target (r : ℝ) {n : ℕ} (hn : Odd n) : usual r n ↔ past r n := by
  constructor
  · rintro ⟨m,j,hm,hj⟩
    have he : ¬Even n := by rw [Nat.even_iff]; rw [Nat.odd_iff] at hn;omega
    obtain ⟨k,hk⟩ := odd_on_path ⟨j,hj⟩ he
    exact ⟨m,k,hm,hk⟩
  rintro ⟨m,j,hm,hj⟩
  exact ⟨m,j+odds j m,hm,by rw [ordinary,hj]⟩

lemma even_target {r : ℝ} (hr : 2 < r) (y : ℕ) :
    usual r (2*y) ↔ past (r/2) y := by
  constructor
  · rintro ⟨m,k,hm,he⟩
    push_cast at hm
    have hm' : r/2*m < y := by linarith
    obtain ⟨j,hj|⟨ht,hj⟩⟩ := ordinary_decomposition m k
    · refine ⟨m,j+1,hm',?_⟩
      rw [Function.iterate_succ_apply',← hj,he,T,if_pos (even_two_mul _)]
      omega
    refine ⟨m,j+1,hm',?_⟩
    rw [Function.iterate_succ_apply']
    have := peel_odd ht
    omega
  rintro ⟨m,j,hm,hj⟩
  have hh : r*m < ((2*y:ℕ):ℝ) := by push_cast;linarith
  cases j with
  | zero =>
    rw [Function.iterate_zero_apply] at hj
    subst y
    nlinarith [(show 0 ≤ (m:ℝ) by positivity)]
  | succ j =>
    rw [Function.iterate_succ_apply'] at hj
    by_cases he : Even (T^[j] m)
    · exact ⟨m,j+odds j m,hh,by rw [ordinary,← hj,peel_even he]⟩
    refine ⟨m,j+odds j m+1,hh,?_⟩
    rw [Function.iterate_succ_apply',ordinary,collatzStep,if_neg he,← hj,peel_odd he]

lemma ordinary_count {r : ℝ} (hr : 2 < r) (N : ℕ) :
    hits (usual r) (2*N) =
      hits (fun n ↦ past r n ∧ Odd n) (2*N) + hits (past (r/2)) N := by
  induction N with
  | zero => simp [hits]
  | succ N ih =>
    rw [Nat.mul_succ,show 2*N+2=2*N+1+1 by rfl,hits_step,hits_step,ih,hits_step,hits_step,
      hits_step,even_target hr,odd_target r (show Odd (2*N+1) from ⟨N,rfl⟩)]
    simp only [Nat.odd_iff]
    have h1 : 2*N%2 ≠ 1 := by omega
    have h2 : (2*N+1)%2 = 1 := by omega
    simp only [h2,and_true,h1,and_false,if_false]
    omega

def halves (N : ℕ) := (N+1)/2

lemma complete_count {r : ℝ} (hr : 2 < r) (N : ℕ) :
    hits (usual r) N =
      hits (fun n ↦ past r n ∧ Odd n) N + hits (past (r/2)) (halves N) := by
  obtain ⟨k,hk|hk⟩ : ∃ k : ℕ, N=2*k ∨ N=2*k+1 := ⟨N/2,by omega⟩
  · rw [hk,ordinary_count hr,show halves (2*k) = k by unfold halves;omega]
  rw [hk,hits_step,ordinary_count hr,hits_step,even_target hr,
    show halves (2*k+1) = k+1 by unfold halves;omega,hits_step]
  have he : ¬Odd (2*k) := by rw [Nat.odd_iff];omega
  simp [he,add_assoc]

lemma halves_top : Tendsto halves atTop atTop := by
  apply tendsto_atTop.2
  intro K
  filter_upwards [eventually_ge_atTop (2*K)] with N hN
  unfold halves
  omega

lemma halves_limit : Tendsto (fun N : ℕ ↦ (halves N:ℝ)/N) atTop (𝓝 (1/2)) := by
  have hh : Tendsto (fun N : ℕ ↦ (N:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_natCast_atTop_atTop.inv_tendsto_atTop
  have hl := hh.const_add (1/2)
  rw [add_zero] at hl
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hl
  · filter_upwards [eventually_ge_atTop 1] with N hN
    have h : (N:ℝ) ≤ 2*halves N := by exact_mod_cast (show N ≤ 2*halves N by unfold halves;omega)
    rw [le_div_iff₀ (by positivity)]
    linarith
  filter_upwards [eventually_ge_atTop 1] with N hN
  have h : 2*(halves N:ℝ) ≤ N+1 := by exact_mod_cast (show 2*halves N ≤ N+1 by unfold halves;omega)
  field_simp
  linarith

theorem ordinary_real_density {r : ℝ} (hr : 2 < r) :
    Tendsto (frequency (usual r)) atTop (𝓝 (ordinaryDensity r)) := by
  have h1 := odd_past (show 1 < r by linarith)
  have h2 := ((past_density (show 1 < r/2 by linarith)).comp halves_top).mul halves_limit
  have hh := h1.add h2
  rw [show density r * (1/2) + density (r/2)*(1/2) = ordinaryDensity r by
    unfold ordinaryDensity;ring] at hh
  apply hh.congr'
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hp : 0 < halves N := by unfold halves;omega
  dsimp only [Function.comp_apply]
  rw [frequency,frequency,frequency,complete_count hr,Nat.cast_add]
  field_simp

theorem ordinary_inverse_square_limit :
    Tendsto (fun r : ℝ ↦ r^2*ordinaryDensity r) atTop (𝓝 (5*constant/2)) := by
  have ht : Tendsto (fun r : ℝ ↦ r/2) atTop atTop := by
    apply tendsto_atTop.2
    intro x
    filter_upwards [eventually_ge_atTop (2*x)] with y hy
    linarith
  have hi := (inverse_square_limit.comp ht).const_mul 4
  have hh := (inverse_square_limit.add hi).div_const 2
  rw [show (constant + 4*constant)/2 = 5*constant/2 by ring] at hh
  apply hh.congr'
  apply Eventually.of_forall
  intro r
  dsimp only [Function.comp_apply,ordinaryDensity]
  ring

theorem ordinary_law :
    ∃ κ : ℝ, 0 < κ ∧ 1 ≤ 6912*κ ∧ 12*κ ≤ 13 ∧
      (∀ r : ℝ, 2 < r → Tendsto (frequency (usual r)) atTop (𝓝 (ordinaryDensity r))) ∧
      Tendsto (fun r : ℝ ↦ r^2*ordinaryDensity r) atTop (𝓝 (5*κ/2)) :=
  ⟨constant,constant_pos,constant_bounds.1,constant_bounds.2,fun _ hr ↦ ordinary_real_density hr,
    ordinary_inverse_square_limit⟩
end Scales
end
end CollatzVisits

end OrdinaryReal

section TernaryCells

/-
# Ternary cells of the finite slope law

The two nonzero residue classes have different backward transitions.
Keeping them separate sharpens the upper envelope to 15/16.
-/
open Filter Finset
open scoped Classical Topology
namespace CollatzVisits
noncomputable section
namespace Scales

def cell (r : ℝ) (J c y : ℕ) := attained r J y ∧ y%3 = c

lemma cell_translate {r : ℝ} {J c y : ℕ} (hy : cell r J c y) :
    cell r J c (y+3^(J+1)) := by
  obtain ⟨ha,hc⟩ := hy
  constructor
  · have hg := translate (translate (translate ha))
    rwa [show y+3^(J+1) = y+3^J+3^J+3^J by ring]
  rw [pow_succ',Nat.add_mul_mod_self_left,hc]

lemma cell_exists (r : ℝ) (J c : ℕ) :
    ∃ d : ℝ, Tendsto (frequency (cell r J c)) atTop (𝓝 d) :=
  translated_density (B:=0) (by positivity : 0 < 3^(J+1)) (fun _ _ ↦ cell_translate)

def cellRatio (r : ℝ) (J c : ℕ) := (cell_exists r J c).choose

lemma cell_spec (r : ℝ) (J c : ℕ) :
    Tendsto (frequency (cell r J c)) atTop (𝓝 (cellRatio r J c)) :=
  (cell_exists r J c).choose_spec

def evenCell (r : ℝ) (J c y : ℕ) := cell r J c y ∧ Even y

lemma even_cell_spec (r : ℝ) (J c : ℕ) :
    Tendsto (frequency (evenCell r J c)) atTop (𝓝 (cellRatio r J c * (1/2))) := by
  have hh (n : ℕ) (_ : 0 ≤ n) : Even n ↔ n%2 ∈ ({0} : Finset ℕ) := by
    rw [Nat.even_iff,mem_singleton]
  have he : Tendsto (frequency Even) atTop (𝓝 (1/2:ℝ)) := by
    simpa using residue_frequency (p:=2) (by decide) (by decide) hh
  exact coprime_independence (P:=cell r J c) (Q:=Even) (p:=3^(J+1)) (q:=2) (B:=0) (C:=0)
    (by positivity) (by decide) ((by decide : Nat.Coprime 3 2).pow_left _)
    (fun _ _ ↦ cell_translate) (fun _ _ hn ↦ hn.add (by decide : Even 2)) (cell_spec r J c) he

lemma cell_trivial (r : ℝ) (J : ℕ) : cellRatio r J 2 ≤ 1/3 := by
  have hh (n : ℕ) (_ : 0 ≤ n) : n%3=2 ↔ n%3 ∈ ({2} : Finset ℕ) := by rw [mem_singleton]
  have he : Tendsto (frequency (fun n ↦ n%3=2)) atTop (𝓝 (1/3:ℝ)) := by
    simpa using residue_frequency (p:=3) (by decide) (by decide) hh
  apply le_of_tendsto_of_tendsto' (cell_spec _ _ _) he
  exact fun N ↦ compare_frequency (fun _ h ↦ h.2) N

lemma split_step {r : ℝ} (hr : 1 < r) {J y : ℕ} (ha : attained r (J+1) y) :
    ev (2*r) J (2*y) ∨ ∃ x, od (2*r/3) J x ∧ 2*y = 3*x+1 := by
  obtain ⟨m,j,hj,rfl,hg⟩ := ha
  cases j with
  | zero => simp at hg;linarith
  | succ j =>
    rw [Function.iterate_succ_apply']
    rw [odds_last] at hg
    by_cases he : Even (T^[j] m)
    · rw [peel_even he]
      rw [if_pos he,add_zero,pow_succ] at hg
      exact Or.inl ⟨⟨m,j,by omega,rfl,by linarith⟩,he⟩
    rw [if_neg he,pow_succ,pow_succ] at hg
    have ho : Odd (T^[j] m) := by rw [Nat.odd_iff];rw [Nat.even_iff] at he;omega
    exact Or.inr ⟨T^[j] m,⟨⟨m,j,by omega,rfl,by linarith⟩,ho⟩,peel_odd he⟩

lemma attained_positive {r : ℝ} (hr : 1 < r) {y J : ℕ} (hy : attained r J y) :
    y%3 ≠ 0 := by
  induction J generalizing y r with
  | zero =>
    obtain ⟨m,j,hj,_,hg⟩ := hy
    rw [show j=0 by omega,odds_zero,pow_zero,pow_zero] at hg
    linarith
  | succ J ih =>
    rcases split_step hr hy with h|⟨x,h,he⟩
    · have hh := ih (r:=2*r) (by linarith) h.1
      omega
    omega

lemma partition_bound {r : ℝ} (hr : 1 < r) (J : ℕ) :
    ratio r J ≤ cellRatio r J 1 + cellRatio r J 2 := by
  apply le_of_tendsto_of_tendsto' (ratio_spec _ _) ((cell_spec _ _ _).add (cell_spec _ _ _))
  intro N
  have hs : upto (attained r J) N ⊆ upto (cell r J 1) N ∪ upto (cell r J 2) N := by
    intro y hy
    obtain ⟨hn,ha⟩ := joint_mem.mp hy
    have hh := attained_positive hr ha
    by_cases h1 : y%3=1
    · exact mem_union_left _ (joint_mem.mpr ⟨hn,ha,h1⟩)
    exact mem_union_right _ (joint_mem.mpr ⟨hn,ha,by omega⟩)
  rw [frequency,frequency,frequency,← add_div]
  exact div_le_div_of_nonneg_right (by exact_mod_cast (card_le_card hs).trans (card_union_le _ _))
    (by positivity)

lemma cell_zero {r : ℝ} (hr : 1 < r) (c : ℕ) : cellRatio r 0 c = 0 := by
  have hh : frequency (cell r 0 c) = fun _ ↦ 0 := by
    funext N
    have he : upto (cell r 0 c) N = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro y hy
      obtain ⟨_,⟨m,j,hj,_,hg⟩,_⟩ := joint_mem.mp hy
      rw [show j=0 by omega,odds_zero,pow_zero,pow_zero] at hg
      linarith
    change ((upto (cell r 0 c) N).card:ℝ)/N = 0
    simp [he]
  have ht := cell_spec r 0 c
  rw [hh] at ht
  exact tendsto_nhds_unique ht tendsto_const_nhds
end Scales
end
end CollatzVisits

end TernaryCells

section TernaryBound

/-
# A sharper inverse square bound from the ternary transition rules
-/
open Filter Finset
open scoped Classical Topology
namespace CollatzVisits
noncomputable section
namespace Scales

lemma one_count {r : ℝ} (hr : 1 < r) (J N : ℕ) :
    hits (cell r (J+1) 1) N ≤ hits (evenCell (2*r) J 2) (2*N) := by
  have hs : upto (cell r (J+1) 1) N ⊆ (upto (evenCell (2*r) J 2) (2*N)).image T := by
    intro y hy
    obtain ⟨hn,ha,hc⟩ := joint_mem.mp hy
    have hu := mem_range.mp hn
    rcases split_step hr ha with h|⟨x,hx,he⟩
    · refine mem_image.mpr ⟨2*y,joint_mem.mpr ⟨mem_range.mpr (by omega),⟨h.1,by omega⟩,h.2⟩,?_⟩
      rw [T,if_pos h.2]
      omega
    omega
  exact (card_le_card hs).trans card_image_le

lemma two_count {r : ℝ} (hr : 1 < r) (J N : ℕ) :
    hits (cell r (J+1) 2) (3*N) ≤
      hits (evenCell (2*r) J 1) (6*N) + hits (od (2*r/3) J) (2*N) := by
  let E := upto (evenCell (2*r) J 1) (6*N)
  let O := upto (od (2*r/3) J) (2*N)
  have hs : upto (cell r (J+1) 2) (3*N) ⊆ E.image T ∪ O.image T := by
    intro y hy
    obtain ⟨hn,ha,hc⟩ := joint_mem.mp hy
    have hu := mem_range.mp hn
    rcases split_step hr ha with h|⟨x,hx,he⟩
    · refine mem_union_left _ (mem_image.mpr
        ⟨2*y,joint_mem.mpr ⟨mem_range.mpr (by omega),⟨h.1,by omega⟩,h.2⟩,?_⟩)
      rw [T,if_pos h.2]
      omega
    refine mem_union_right _ (mem_image.mpr ⟨x,joint_mem.mpr ⟨mem_range.mpr (by omega),hx⟩,?_⟩)
    have h1 : ¬Even x := by
      have hh := hx.2
      rw [Nat.odd_iff] at hh
      rw [Nat.even_iff];omega
    have := peel_odd h1
    omega
  exact (card_le_card hs).trans ((card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le))

lemma one_ratio {r : ℝ} (hr : 1 < r) (J : ℕ) :
    cellRatio r (J+1) 1 ≤ cellRatio (2*r) J 2 := by
  have h1 := cell_spec r (J+1) 1
  have h2 := ((even_cell_spec (2*r) J 2).comp (at_scale 2 (by decide))).const_mul 2
  have hh (N : ℕ) : frequency (cell r (J+1) 1) N ≤
      2*frequency (evenCell (2*r) J 2) (2*N) := by
    have he := scale_frequency (evenCell (2*r) J 2) (k:=2) (by decide) N
    norm_num only [Nat.cast_ofNat] at he
    rw [he,frequency]
    exact div_le_div_of_nonneg_right (by exact_mod_cast one_count hr J N) (by positivity)
  linarith [le_of_tendsto_of_tendsto' h1 h2 hh]

lemma two_ratio {r : ℝ} (hr : 1 < r) (J : ℕ) :
    cellRatio r (J+1) 2 ≤ cellRatio (2*r) J 1 + ratio (2*r/3) J / 3 := by
  have h0 := ((cell_spec r (J+1) 2).comp (at_scale 3 (by decide))).const_mul 3
  have h1 := ((even_cell_spec (2*r) J 1).comp (at_scale 6 (by decide))).const_mul 6
  have h2 := ((odd_density (2*r/3) J).comp (at_scale 2 (by decide))).const_mul 2
  have hh (N : ℕ) : (3:ℝ)*frequency (cell r (J+1) 2) (3*N) ≤
      6*frequency (evenCell (2*r) J 1) (6*N) + 2*frequency (od (2*r/3) J) (2*N) := by
    have h3 := scale_frequency (cell r (J+1) 2) (k:=3) (by decide) N
    have h6 := scale_frequency (evenCell (2*r) J 1) (k:=6) (by decide) N
    have h2' := scale_frequency (od (2*r/3) J) (k:=2) (by decide) N
    norm_num only [Nat.cast_ofNat] at h3 h6 h2'
    rw [h3,h6,h2',← add_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast two_count hr J N) (by positivity)
  linarith [le_of_tendsto_of_tendsto' h0 (h1.add h2) hh]

lemma cell_bounds {r : ℝ} (hr : 1 < r) (J : ℕ) :
    16*r^2*cellRatio r J 1 ≤ 3 ∧ 4*r^2*cellRatio r J 2 ≤ 3 := by
  induction J generalizing r with
  | zero => rw [cell_zero hr,cell_zero hr]; norm_num
  | succ J ih =>
    obtain ⟨h1,h2⟩ := ih (r:=2*r) (by linarith)
    constructor
    · have hh := mul_le_mul_of_nonneg_left (one_ratio hr J) (sq_nonneg r)
      linarith
    by_cases he : r ≤ 3/2
    · have hh := mul_le_mul_of_nonneg_left (cell_trivial r (J+1)) (sq_nonneg r)
      have hv := pow_le_pow_left₀ (by linarith) he 2
      linarith
    have hv : 1 < 2*r/3 := by linarith
    obtain ⟨h3,h4⟩ := ih hv
    have hh := mul_le_mul_of_nonneg_left (two_ratio hr J) (sq_nonneg r)
    have hg := mul_le_mul_of_nonneg_left (partition_bound hv J) (sq_nonneg r)
    linarith

theorem improved_bound {r : ℝ} (hr : 1 < r) :
    16*r^2*density r ≤ 15 := by
  have hrp : 0 < r := by linarith
  have hp : 0 < 16*r^2 := by positivity
  rw [mul_comm,← le_div_iff₀ hp]
  apply csSup_le (Set.range_nonempty _)
  rintro _ ⟨k,rfl⟩
  rw [le_div_iff₀ hp]
  obtain ⟨h1,h2⟩ := cell_bounds hr k
  have h3 := mul_le_mul_of_nonneg_left (partition_bound hr k) (sq_nonneg r)
  linarith

theorem constant_sharp : 16*constant ≤ 15 := by
  apply le_of_tendsto (inverse_square_limit.const_mul 16)
  filter_upwards [eventually_gt_atTop (1:ℝ)] with r hr
  rw [← mul_assoc]
  exact improved_bound hr
end Scales
end
end CollatzVisits

end TernaryBound

section Trinary

/-
# Densities restricted by ternary conditions

Any union of residue classes modulo a power of three can be imposed on
the target. The bounded tests retain their exact parity balance.
-/
open Filter Finset
open scoped Classical Topology
namespace CollatzVisits
noncomputable section
namespace Scales

def Tri (k : ℕ) (P : ℕ → Prop) : Prop := ∀ x, P (x+3^k) ↔ P x

def neg (P : ℕ → Prop) := fun n ↦ ¬ P n

lemma Tri.negate {k : ℕ} {P : ℕ → Prop} (hP : Tri k P) : Tri k (neg P) :=
  fun x ↦ not_congr (hP x)

def screen (P : ℕ → Prop) (r : ℝ) (J n : ℕ) := attained r J n ∧ P n

def part (P : ℕ → Prop) (r : ℝ) (J : ℕ) := limUnder atTop (frequency (screen P r J))

def share (P : ℕ → Prop) (r : ℝ) := sSup (Set.range (part P r))

variable {P Q : ℕ → Prop} {k : ℕ}

lemma translate_mul {A : ℕ → Prop} {d : ℕ} (h : ∀ x, A x → A (x+d))
    (n m : ℕ) (hn : A n) : A (n+d*m) := by
  induction m with
  | zero => simpa
  | succ m ih => rw [Nat.mul_succ,←add_assoc];exact h _ ih

lemma screen_shift (hP : Tri k P) (r : ℝ) (J n : ℕ) (h : screen P r J n) :
    screen P r J (n+3^(J+k)) := by
  rw [pow_add]
  refine ⟨translate_mul (A:=attained r J) (d:=3^J) (fun _ ↦ translate) n _ h.1,?_⟩
  rw [mul_comm]
  exact translate_mul (fun x ↦ (hP x).mpr) _ _ h.2

lemma part_spec (hP : Tri k P) (r : ℝ) (J : ℕ) :
    Tendsto (frequency (screen P r J)) atTop (𝓝 (part P r J)) := by
  obtain ⟨d,hd⟩ := translated_density (P:=screen P r J) (B:=0) (p:=3^(J+k))
    (by positivity) (fun n _ ↦ screen_shift hP r J n)
  rw [part,hd.limUnder_eq]
  exact hd

lemma part_nonneg (hP : Tri k P) (r : ℝ) (J : ℕ) : 0 ≤ part P r J :=
  ge_of_tendsto (part_spec hP r J) (Eventually.of_forall (fun _ ↦ by unfold frequency; positivity))

lemma part_total (hP : Tri k P) (r : ℝ) (J : ℕ) : part P r J ≤ ratio r J := by
  apply le_of_tendsto_of_tendsto' (part_spec hP _ _) (ratio_spec _ _)
  exact fun N ↦ compare_frequency (fun _ h ↦ h.1) N

lemma part_le_share (hP : Tri k P) (r : ℝ) (J : ℕ) : part P r J ≤ share P r := by
  apply le_csSup _ (Set.mem_range_self J)
  refine ⟨1,?_⟩
  rintro _ ⟨t,rfl⟩
  exact (part_total hP _ t).trans (ratio_le _ _)

lemma share_nonneg (hP : Tri k P) (r : ℝ) : 0 ≤ share P r :=
  (part_nonneg hP r 0).trans (part_le_share hP r 0)

lemma share_total (hP : Tri k P) (r : ℝ) : share P r ≤ density r := by
  apply csSup_le (Set.range_nonempty _)
  rintro _ ⟨J,rfl⟩
  exact (part_total hP _ J).trans (ratio_le_density _ _)

lemma part_mono (hP : Tri k P) (r : ℝ) : Monotone (part P r) := by
  intro J L h
  apply le_of_tendsto_of_tendsto' (part_spec hP r J) (part_spec hP r L)
  intro N
  apply compare_frequency
  rintro n ⟨⟨m,j,hj,he,hq⟩,hn⟩
  exact ⟨⟨m,j,hj.trans h,he,hq⟩,hn⟩

lemma part_limit (hP : Tri k P) (r : ℝ) :
    Tendsto (part P r) atTop (𝓝 (share P r)) := by
  apply tendsto_order.2
  constructor
  · intro C hC
    obtain ⟨_,⟨J,rfl⟩,hj⟩ := exists_lt_of_lt_csSup (Set.range_nonempty (part P r)) hC
    filter_upwards [eventually_ge_atTop J] with j h
    exact hj.trans_le (part_mono hP _ h)
  intro C hC
  exact Eventually.of_forall (fun J ↦ (part_le_share hP _ J).trans_lt hC)

lemma freq_partition (A P : ℕ → Prop) (N : ℕ) :
    frequency (fun n ↦ A n ∧ P n) N + frequency (fun n ↦ A n ∧ neg P n) N =
    frequency A N := by
  rw [frequency,frequency,frequency,← add_div,← Nat.cast_add]
  have hh : hits (fun n ↦ A n ∧ P n) N + hits (fun n ↦ A n ∧ neg P n) N = hits A N := by
    rw [count_expand,count_expand,count_expand,← sum_add_distrib]
    apply sum_congr rfl
    intro n _
    by_cases hp : P n <;> simp [hp,neg]
  rw [hh]

lemma part_complement (hP : Tri k P) (r : ℝ) (J : ℕ) :
    part P r J + part (neg P) r J = ratio r J := by
  have h := (part_spec hP r J).add (part_spec hP.negate r J)
  exact tendsto_nhds_unique (h.congr' (Eventually.of_forall
    (freq_partition (attained r J) P))) (ratio_spec _ _)

lemma share_complement (hP : Tri k P) (r : ℝ) : share P r + share (neg P) r = density r := by
  have h := (part_limit hP r).add (part_limit hP.negate r)
  exact tendsto_nhds_unique (h.congr' (Eventually.of_forall (part_complement hP r))) (ratio_limit _)

lemma share_spec (hP : Tri k P) {r : ℝ} (hr : 1 < r) :
    Tendsto (frequency (fun n ↦ past r n ∧ P n)) atTop (𝓝 (share P r)) := by
  have hl {Q : ℕ → Prop} (hQ : Tri k Q) {B : ℝ} (hB : B < share Q r) :
      ∀ᶠ N in atTop, B < frequency (fun n ↦ past r n ∧ Q n) N := by
    obtain ⟨J,hJ⟩ := ((part_limit hQ r).eventually (lt_mem_nhds hB)).exists
    filter_upwards [(part_spec hQ r J).eventually (lt_mem_nhds hJ)] with N hN
    apply hN.trans_le
    exact compare_frequency (fun _ h ↦ ⟨slope_implies_gain hr h.1,h.2⟩) N
  apply tendsto_order.2
  refine ⟨fun _ h ↦ hl hP h,?_⟩
  intro B hB
  have hc := share_complement hP r
  let η := (B-share P r)/2
  have h1 : density r < density r+η := by unfold η;linarith
  have h2 : share (neg P) r-η < share (neg P) r := by unfold η;linarith
  filter_upwards [(past_density hr).eventually (gt_mem_nhds h1),hl hP.negate h2] with N hn hm
  unfold η at hn hm
  linarith [freq_partition (past r) P N]

lemma part_parity (hP : Tri k P) (r : ℝ) (J : ℕ) (A : ℕ → Prop)
    (hA : ∀ n, A n → A (n+2)) (ha : Tendsto (frequency A) atTop (𝓝 (1/2:ℝ))) :
    Tendsto (frequency (fun n ↦ screen P r J n ∧ A n)) atTop (𝓝 (part P r J*(1/2))) :=
  coprime_independence (P:=screen P r J) (Q:=A) (p:=3^(J+k)) (q:=2) (B:=0) (C:=0)
    (by positivity) (by decide) ((by decide : Nat.Coprime 3 2).pow_left _)
    (fun n _ ↦ screen_shift hP r J n) (fun n _ ↦ hA n) (part_spec hP r J) ha
end Scales
end
end CollatzVisits

end Trinary

section TriBranch

/-
# Pullback of ternary events under the two predecessor branches
-/
open Filter Finset
open scoped Classical Topology
namespace CollatzVisits
noncomputable section
namespace Scales

variable {P : ℕ → Prop} {k : ℕ}

/-- Inverse of doubling modulo 3^k. -/
def half (k n : ℕ) := if Even n then n/2 else (n+3^k)/2

def halve (k : ℕ) (P : ℕ → Prop) := fun n ↦ P (half k n)
def raise (k : ℕ) (P : ℕ → Prop) := fun n ↦ P (half k (3*n+1))

lemma Tri.halve (hP : Tri k P) : Tri k (halve k P) := by
  intro x
  have ho : Odd (3^k) := (by decide : Odd 3).pow
  rw [Nat.odd_iff] at ho
  unfold Scales.halve half
  by_cases he : Even x
  · have he' : ¬Even (x+3^k) := by rw [Nat.even_iff] at he ⊢;omega
    rw [if_neg he',if_pos he,show (x+3^k+3^k)/2=x/2+3^k by omega,hP]
  have he' : Even (x+3^k) := by rw [Nat.even_iff] at he ⊢;omega
  rw [if_pos he',if_neg he]

lemma Tri.raise (hP : Tri (k+1) P) : Tri k (raise (k+1) P) := by
  intro x
  unfold Scales.raise
  rw [show 3*(x+3^k)+1 = 3*x+1+3^(k+1) by ring]
  exact hP.halve _

lemma even_part (hP : Tri k P) (r : ℝ) (J : ℕ) :
    Tendsto (frequency (fun n ↦ screen P r J n ∧ Even n)) atTop (𝓝 (part P r J*(1/2))) := by
  have hh (n : ℕ) (_ : 0 ≤ n) : Even n ↔ n%2 ∈ ({0} : Finset ℕ) := by
    rw [Nat.even_iff,mem_singleton]
  apply part_parity hP r J Even (fun _ h ↦ h.add (by decide : Even 2))
  simpa using residue_frequency (p:=2) (by decide) (by decide) hh

lemma odd_part (hP : Tri k P) (r : ℝ) (J : ℕ) :
    Tendsto (frequency (fun n ↦ screen P r J n ∧ Odd n)) atTop (𝓝 (part P r J*(1/2))) :=
  part_parity hP r J Odd (fun _ h ↦ h.add_even (by decide : Even 2)) odd_limit

lemma tri_count {r : ℝ} (hr : 1 < r) (k : ℕ) (P : ℕ → Prop) (J N : ℕ) :
    hits (screen P r (J+1)) (3*N) ≤
      hits (fun n ↦ screen (halve k P) (2*r) J n ∧ Even n) (6*N) +
      hits (fun n ↦ screen (raise k P) (2*r/3) J n ∧ Odd n) (2*N) := by
  let E := upto (fun n ↦ screen (halve k P) (2*r) J n ∧ Even n) (6*N)
  let O := upto (fun n ↦ screen (raise k P) (2*r/3) J n ∧ Odd n) (2*N)
  have hs : upto (screen P r (J+1)) (3*N) ⊆ E.image T ∪ O.image T := by
    intro y hy
    obtain ⟨hn,ha,hc⟩ := joint_mem.mp hy
    have hu := mem_range.mp hn
    rcases split_step hr ha with h|⟨x,hx,he⟩
    · have h1 : halve k P (2*y) := by
        rw [halve,half,if_pos h.2,show 2*y/2=y by omega]
        exact hc
      refine mem_union_left _ (mem_image.mpr
        ⟨2*y,joint_mem.mpr ⟨mem_range.mpr (by omega),⟨h.1,h1⟩,h.2⟩,?_⟩)
      rw [T,if_pos h.2]
      omega
    have h1 : raise k P x := by
      rw [Scales.raise,half,←he,if_pos (even_two_mul _),show 2*y/2=y by omega]
      exact hc
    refine mem_union_right _ (mem_image.mpr
      ⟨x,joint_mem.mpr ⟨mem_range.mpr (by omega),⟨hx.1,h1⟩,hx.2⟩,?_⟩)
    have ht : ¬Even x := by
      have hh := hx.2
      rw [Nat.odd_iff] at hh
      rw [Nat.even_iff];omega
    have := peel_odd ht
    omega
  exact (card_le_card hs).trans ((card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le))

lemma tri_step {r : ℝ} (hr : 1 < r) (hP : Tri (k+1) P) (J : ℕ) :
    part P r (J+1) ≤ part (halve (k+1) P) (2*r) J + part (raise (k+1) P) (2*r/3) J / 3 := by
  let E := fun n ↦ screen (halve (k+1) P) (2*r) J n ∧ Even n
  let O := fun n ↦ screen (raise (k+1) P) (2*r/3) J n ∧ Odd n
  have h0 := ((part_spec hP r (J+1)).comp (at_scale 3 (by decide))).const_mul 3
  have h1 := ((even_part hP.halve (2*r) J).comp (at_scale 6 (by decide))).const_mul 6
  have h2 := ((odd_part hP.raise (2*r/3) J).comp (at_scale 2 (by decide))).const_mul 2
  have hh (N : ℕ) : (3:ℝ)*frequency (screen P r (J+1)) (3*N) ≤
      6*frequency E (6*N) + 2*frequency O (2*N) := by
    have h3 := scale_frequency (screen P r (J+1)) (k:=3) (by decide) N
    have h6 := scale_frequency E (k:=6) (by decide) N
    have h2' := scale_frequency O (k:=2) (by decide) N
    norm_num only [Nat.cast_ofNat] at h3 h6 h2'
    rw [h3,h6,h2',← add_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast tri_count hr (k+1) P J N) (by positivity)
  linarith [le_of_tendsto_of_tendsto' h0 (h1.add h2) hh]

lemma share_step {r : ℝ} (hr : 1 < r) (hP : Tri (k+1) P) :
    share P r ≤ share (halve (k+1) P) (2*r) + share (raise (k+1) P) (2*r/3) / 3 :=
  le_of_tendsto_of_tendsto' ((tendsto_add_atTop_iff_nat 1).mpr (part_limit hP r))
    ((part_limit hP.halve (2*r)).add ((part_limit hP.raise (2*r/3)).div_const 3))
    (tri_step hr hP)
end Scales
end
end CollatzVisits

end TriBranch

section Overlap

/-
# Vanishing overlap and contraction on ternary residue tests

The total normalized density has a limit. In its two-branch upper
bound the coefficients sum to one, so the normalized overlap tends
to zero. Every restricted overlap is at most this total overlap.
-/
open Filter Finset
open scoped Classical Topology
namespace CollatzVisits
noncomputable section
namespace Scales

variable {P : ℕ → Prop} {k : ℕ}

def mass (P : ℕ → Prop) (r : ℝ) := r^2*share P r
def allMass (r : ℝ) := r^2*density r

def overlap (k : ℕ) (P : ℕ → Prop) (r : ℝ) :=
  mass (halve k P) (2*r)/4 + 3*mass (raise k P) (2*r/3)/4 - mass P r

def allOverlap (r : ℝ) := allMass (2*r)/4 + 3*allMass (2*r/3)/4 - allMass r

lemma mass_complement (hP : Tri k P) (r : ℝ) : mass P r + mass (neg P) r = allMass r := by
  rw [mass,mass,allMass,← mul_add,share_complement hP]

lemma mass_range (hP : Tri k P) {r : ℝ} (hr : 1 < r) : 0 ≤ mass P r ∧ mass P r ≤ 1 := by
  refine ⟨mul_nonneg (sq_nonneg _) (share_nonneg hP r),?_⟩
  apply (mul_le_mul_of_nonneg_left (share_total hP r) (sq_nonneg r)).trans
  linarith [improved_bound hr]

lemma overlap_nonneg (hP : Tri (k+1) P) {r : ℝ} (hr : 1 < r) : 0 ≤ overlap (k+1) P r := by
  unfold overlap mass
  linarith [mul_le_mul_of_nonneg_left (share_step hr hP) (sq_nonneg r)]

lemma overlap_le (hP : Tri (k+1) P) {r : ℝ} (hr : 1 < r) :
    overlap (k+1) P r ≤ allOverlap r := by
  have hv := overlap_nonneg hP.negate hr
  have hh : overlap (k+1) P r + overlap (k+1) (neg P) r = allOverlap r := by
    unfold overlap allOverlap
    rw [show halve (k+1) (neg P) = neg (halve (k+1) P) by rfl,
      show raise (k+1) (neg P) = neg (raise (k+1) P) by rfl]
    linarith only [mass_complement hP r,mass_complement hP.halve (2*r),
      mass_complement hP.raise (2*r/3)]
  linarith

lemma twice_top : Tendsto (fun r : ℝ ↦ 2*r) atTop atTop := by
  apply tendsto_atTop.2
  intro v
  filter_upwards [eventually_ge_atTop (v/2)] with r hr
  linarith

lemma third_top : Tendsto (fun r : ℝ ↦ 2*r/3) atTop atTop := by
  apply tendsto_atTop.2
  intro v
  filter_upwards [eventually_ge_atTop (3*v/2)] with r hr
  linarith

lemma allOverlap_zero : Tendsto allOverlap atTop (𝓝 0) := by
  have ht : Tendsto allMass atTop (𝓝 constant) := inverse_square_limit
  have hh := (((ht.comp twice_top).div_const 4).add
    (((ht.comp third_top).const_mul 3).div_const 4)).sub ht
  rw [show constant/4+3*constant/4-constant=0 by ring] at hh
  exact hh

lemma overlap_zero (hP : Tri (k+1) P) : Tendsto (overlap (k+1) P) atTop (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds allOverlap_zero
  · filter_upwards [eventually_gt_atTop (1:ℝ)] with _ hr
    exact overlap_nonneg hP hr
  filter_upwards [eventually_gt_atTop (1:ℝ)] with _ hr
  exact overlap_le hP hr

def Spread (f : ℝ → ℝ) (d : ℝ) :=
  ∀ ε > 0, ∃ R : ℝ, ∀ r ≥ R, ∀ s ≥ R, f r-f s ≤ d+ε

lemma spread_zero {f : ℝ → ℝ} {c : ℝ} (hc : Tendsto f atTop (𝓝 c)) : Spread f 0 := by
  intro ε he
  obtain ⟨R,hR⟩ := eventually_atTop.1
    (Metric.tendsto_nhds.mp hc (ε/2) (by positivity))
  refine ⟨R,fun r hr s hs ↦ ?_⟩
  have h1 := hR r hr
  have h2 := hR s hs
  rw [Real.dist_eq,abs_lt] at h1 h2
  linarith

lemma spread_contract {u v w e : ℝ → ℝ} {d : ℝ}
    (hv : Spread v d) {c : ℝ} (hw : Tendsto w atTop (𝓝 c))
    (he : Tendsto e atTop (𝓝 0))
    (hu : ∀ r, e r = v (2*r)/4 + 3*w (2*r/3)/4 - u r) : Spread u (d/4) := by
  intro ε hε
  have hh : 0 < ε/2 := by positivity
  obtain ⟨A,hA⟩ := hv _ hh
  obtain ⟨B,hB⟩ := spread_zero hw _ hh
  obtain ⟨C,hC⟩ := spread_zero he _ hh
  obtain ⟨R,hR⟩ := eventually_atTop.1
    (((twice_top.eventually (eventually_ge_atTop A)).and
      (third_top.eventually (eventually_ge_atTop B))).and (eventually_ge_atTop C))
  refine ⟨R,fun r hr s hs ↦ ?_⟩
  obtain ⟨⟨hr1,hr2⟩,hr3⟩ := hR r hr
  obtain ⟨⟨hs1,hs2⟩,hs3⟩ := hR s hs
  have h1 := hA (2*r) hr1 (2*s) hs1
  have h2 := hB (2*r/3) hr2 (2*s/3) hs2
  have h3 := hC s hs3 r hr3
  linarith only [h1,h2,h3,hu r,hu s]

lemma spread_limit {f : ℝ → ℝ} (h : ∀ n : ℕ, Spread f ((1/4:ℝ)^n)) :
    ∃ c : ℝ, Tendsto f atTop (𝓝 c) := by
  apply (cauchy_iff_exists_le_nhds (l:=Filter.map f atTop)).mp
  apply Metric.cauchy_iff.mpr
  refine ⟨inferInstance,fun ε he ↦ ?_⟩
  have ht : Tendsto (fun n : ℕ ↦ (1/4:ℝ)^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  obtain ⟨n,hn⟩ := (ht.eventually (gt_mem_nhds (by positivity : 0 < ε/2))).exists
  obtain ⟨R,hR⟩ := h n (ε/2) (by positivity)
  refine ⟨f '' Set.Ici R, image_mem_map (Ici_mem_atTop R),?_⟩
  rintro _ ⟨r,hr,rfl⟩ _ ⟨s,hs,rfl⟩
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith [hR r hr s hs,hR s hs r hr]
end Scales
end
end CollatzVisits

end Overlap
