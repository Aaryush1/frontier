import TranslatedIntervals
import Backward

/-!
# Synchronous coalescence in every interval

For a set of integers in an interval of length 2^m, take one representative per
distinct endpoint under T^[m²/24]. Inside a first-failure packet, a shift of
at most m steps reduces the bit scale by at least 24. The smaller-scale
representatives are still separated at their (shorter) deadline.
-/

open Finset Real
open scoped Classical
namespace CollatzVisits.Critical.Edge.Synchronous
noncomputable section

def time (m : ℕ) := m^2 / 24

def splitAt (S : Finset ℕ) (d : ℕ) := Set.InjOn (T^[d]) S

variable {d n m t : ℕ} {S A : Finset ℕ}

lemma splitAt.earlier (h : splitAt S d) (hs : A ⊆ S) (ht : t ≤ d) :
    splitAt A t := by
  intro u hu v hv huv
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le ht
  apply h (hs hu) (hs hv)
  rw [Nat.add_comm,Function.iterate_add_apply,Function.iterate_add_apply,huv]

lemma splitAt.after (h : splitAt S d) (hs : A ⊆ S) (ht : n+t ≤ d) :
    splitAt (A.image (T^[t])) n := by
  intro u hu v hv huv
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hv
  have : x = y := h.earlier hs ht hx hy (by
    rwa [Function.iterate_add_apply, Function.iterate_add_apply])
  rw [this]

lemma reduced_time {j : ℕ} (ht : t ≤ m) (hl : lag j < m) :
    time (m-lag j)+t ≤ time m := by
  have ha : m - lag j + 24 ≤ m := by unfold lag depth at *; omega
  have hh := Nat.mul_le_mul_left m ha
  have hk := Nat.mul_le_mul_left (m-lag j) (Nat.sub_le m (lag j))
  have : (m-lag j)^2+24*t ≤ m^2 := by
    nlinarith
  unfold time
  omega

def inductionAt (m : ℕ) :=
  ∀ k < m, ∀ A : Finset ℕ, close k A → splitAt A (time k) → rate k*A.card ≤ localAllowance

lemma packet_bound (hc : close m S) (hp : splitAt S (time m)) (ih : inductionAt m)
    (ht : t ≤ m) (j b : ℕ) : rate m * (packet S t j b).card ≤ pricePerPacket j m := by
  have hr := (rate_pos m).le
  have hd := (penalty_pos j).le
  have ha := localAllowance_pos
  let G := packet S t j b
  let U := G.image (T^[t])
  have hg : G ⊆ S := filter_subset _ _
  by_cases he : G.Nonempty
  · obtain ⟨u,hu⟩ := he
    have hlag := lag_lt (mem_filter.mp hu).2.2 ht
    have hl : m-lag j < m := Nat.sub_lt (by omega) (by unfold lag;omega)
    have hx : close (m-lag j) U := by
      intro a ha' c hc'
      obtain ⟨y,hy,rfl⟩ := mem_image.mp ha'
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hc'
      obtain ⟨hy',hy1,hy2⟩ := mem_filter.mp hy
      obtain ⟨hz',hz1,_⟩ := mem_filter.mp hz
      exact image_close (hc _ hy' _ hz') ht (by omega) hy2
    have hm := reduced_time ht hlag
    have hu' := ih _ hl U hx (hp.after hg hm)
    have hu'' : U.card = G.card :=
      card_image_of_injOn (hp.earlier hg (show t ≤ time m by omega))
    rw [hu''] at hu'
    unfold pricePerPacket
    apply le_add_of_nonneg_of_le (by positivity)
    rw [le_div_iff₀ (by positivity),mul_right_comm]
    apply (mul_le_mul_of_nonneg_right (local_lag hlag.le) (Nat.cast_nonneg _)).trans
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hu' (by positivity)
  change rate m * G.card ≤ _
  rw [not_nonempty_iff_eq_empty.mp he,card_empty,Nat.cast_zero,mul_zero]
  unfold pricePerPacket
  positivity

lemma trays_bound (hc : close m S) (hp : splitAt S (time m)) (ih : inductionAt m) (j i : ℕ)
    (hi : i ≤ m) : rate m * (trays S m j i).card ≤ 36*pricePerPacket j m := by
  have hh (b : ℕ) : rate m * (pair S m j i b).card ≤ 2*pricePerPacket j m := by
    have h := (Nat.cast_le (α:=ℝ)).mpr (card_union_le (packet S i j b) (packet S (m-i) j b))
    rw [Nat.cast_add] at h
    apply (mul_le_mul_of_nonneg_left h (rate_pos m).le).trans
    linarith [packet_bound hc hp ih hi j b,packet_bound hc hp ih (Nat.sub_le m i) j b]
  have hu : ((trays S m j i).card:ℝ) ≤ ∑ b ∈ range 18, ((pair S m j i b).card:ℝ) := by
    rw [←Nat.cast_sum]
    exact_mod_cast card_biUnion_le
  apply (mul_le_mul_of_nonneg_left hu (rate_pos m).le).trans
  rw [mul_sum]
  apply (sum_le_sum (fun b _ ↦ hh b)).trans
  rw [sum_const,card_range,nsmul_eq_mul]
  push_cast
  linarith

lemma shelf_bound (hc : close m S) (hp : splitAt S (time m)) (ih : inductionAt m) (j : ℕ) :
    rate m * (shelf S m j).card ≤ 36*(rate m * (m+1:ℝ)^2 + penalty j/6*localAllowance) := by
  have hu : ((shelf S m j).card:ℝ) ≤
      ∑ i ∈ range (extent m j), ((trays S m j i).card:ℝ) := by
    rw [←Nat.cast_sum]
    exact_mod_cast card_biUnion_le
  have h0 : extent m j ≤ m+1 := min_le_left _ _
  have h1 : extent m j ≤ 4^(j+1) := min_le_right _ _
  apply (mul_le_mul_of_nonneg_left hu (rate_pos m).le).trans
  rw [mul_sum]
  apply (sum_le_sum (fun i hi ↦ trays_bound hc hp ih j i
    (Nat.le_of_lt_succ (lt_of_lt_of_le (mem_range.mp hi) h0)))).trans
  rw [sum_const,card_range,nsmul_eq_mul,pricePerPacket,mul_left_comm]
  have h2 : (extent m j:ℝ) ≤ m+1 := by exact_mod_cast h0
  have h3 : (extent m j:ℝ) ≤ 4^(j+1) := by exact_mod_cast h1
  have hd := penalty_pos j
  have ha := localAllowance_pos
  have hr := rate_pos m
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [mul_add]
  apply add_le_add
  · have hh := mul_le_mul_of_nonneg_right h2 (show 0 ≤ rate m * (m:ℝ) by positivity)
    have hz : 0 ≤ rate m * (m:ℝ) := by positivity
    linarith
  rw [←mul_div_assoc,div_le_iff₀ (by positivity),mul_comm]
  exact mul_le_mul_of_nonneg_left h3 (by positivity)

lemma rack_bound (hc : close m S) (hp : splitAt S (time m)) (ih : inductionAt m) :
    rate m * (rack S m).card ≤ 36*16^5 + 3/4*localAllowance := by
  have hu : ((rack S m).card:ℝ) ≤ ∑ j ∈ range (m+1), ((shelf S m j).card:ℝ) := by
    rw [←Nat.cast_sum]
    exact_mod_cast card_biUnion_le
  apply (mul_le_mul_of_nonneg_left hu (rate_pos m).le).trans
  rw [mul_sum]
  apply (sum_le_sum (fun j _ ↦ shelf_bound hc hp ih j)).trans
  rw [←mul_sum,sum_add_distrib,sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one,
    ←sum_mul,←sum_div]
  have hh := penalty_sum.1.sum_le_tsum (range (m+1)) (fun i _ ↦ (penalty_pos i).le)
  rw [penalty_sum.2] at hh
  linarith [rate_error m,mul_le_mul_of_nonneg_right hh localAllowance_pos.le]

theorem separated (m : ℕ) (S : Finset ℕ) (hc : close m S) (hp : splitAt S (time m)) :
    rate m * S.card ≤ localAllowance := by
  induction m using Nat.strong_induction_on generalizing S with
  | h m ih =>
    have hh := (card_le_card (local_cover S m)).trans
      ((card_union_le _ _).trans (Nat.add_le_add_right (local_safe hc) _))
    have hu := (Nat.cast_le (α:=ℝ)).mpr hh
    rw [Nat.cast_add] at hu
    apply (mul_le_mul_of_nonneg_left hu (rate_pos m).le).trans
    have he : localAllowance = 4*(125*bridgePrice + 1000 + 36*16^5) := rfl
    linarith [bridge_cost m,rack_bound hc hp ih]

/-- The endpoint count, for arbitrary starting sets of small diameter. -/
theorem image_bound (hc : close m S) (hd : time m ≤ d) :
    (((S.image (T^[d])).card):ℝ) * ((m:ℝ)+8)^(3/2:ℝ) ≤ localAllowance * R^m := by
  have hf : (S : Set ℕ).SurjOn (T^[d]) (↑(S.image (T^[d])) : Set ℕ) := by
    rw [coe_image]
    exact Set.surjOn_image _ _
  obtain ⟨A,ha,hi,he⟩ := exists_subset_injOn_image_eq_of_surjOn _ _ hf
  have h1 : A ⊆ S := ha
  have h2 : close m A := fun _ h _ k ↦ hc _ (h1 h) _ (h1 k)
  have hh := separated _ A h2 (splitAt.earlier hi (Subset.refl A) hd)
  have hr := R_pos
  rw [rate,weight,div_mul_eq_mul_div,div_le_iff₀ (by positivity)] at hh
  rw [←he,card_image_of_injOn hi,mul_comm]
  exact hh

/-- The number of starting orbits enters only in a separate additive term. -/
theorem several {X : Finset ℕ} (hc : close m S)
    (hpath : ∀ y ∈ S, ∃ x ∈ X, ∃ i : ℕ, T^[i] x = y) :
    (S.card:ℝ) ≤ localAllowance * R^m / ((m:ℝ)+8)^(3/2:ℝ) + X.card * (time m:ℝ) := by
  have hh := Nat.cast_le (α:=ℝ) |>.mpr (union_loss X S hpath (time m))
  rw [Nat.cast_add, Nat.cast_mul] at hh
  exact hh.trans (add_le_add_left ((le_div_iff₀ (by positivity)).mpr
    (image_bound hc (le_refl (time m)))) _)

theorem count {N : ℕ} {S : Finset ℕ} (hN : 0 < N)
    (hc : ∀ y ∈ S, ∀ z ∈ S, y < z+N) (hd : time (band N) ≤ d) :
    ((S.image (T^[d])).card:ℝ) * (1+log (N:ℝ))^(3/2:ℝ) ≤ localAllowance*R*(N:ℝ)^exponent := by
  have hr := R_pos
  have ha := localAllowance_pos
  have h1 : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hu : (N:ℝ) ≤ 2^(band N) := by exact_mod_cast (band_upper N).le
  have hv := log_le_log (by positivity) hu
  rw [log_pow] at hv
  have hw : 1+log (N:ℝ) ≤ band N+8 := by
    have h2 := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
    nlinarith [mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α:=ℝ) (band N))]
  have hlo : (2:ℝ)^(Nat.log 2 N) ≤ N := by exact_mod_cast Nat.pow_log_le_self 2 hN.ne'
  have bound_pow : R^(Nat.log 2 N) ≤ (N:ℝ)^exponent := by
    rw [←entropy_power,←Real.rpow_mul_natCast (by norm_num),mul_comm,
      Real.rpow_natCast_mul (by norm_num)]
    exact Real.rpow_le_rpow (by positivity) hlo exponent_pos.le
  have ht : close (band N) S := by
    intro y hy z hz
    exact lt_of_lt_of_le (hc _ hy _ hz) (Nat.add_le_add_left (band_upper N).le _)
  apply (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
    (add_nonneg zero_le_one (log_nonneg h1)) hw (by norm_num : (0:ℝ)≤3/2)) (Nat.cast_nonneg _)).trans
  apply (image_bound ht hd).trans
  rw [band,pow_succ]
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left bound_pow
    (by positivity : 0 ≤ localAllowance*R))

theorem translated (M : ℕ) {N : ℕ} (hN : 0 < N) (hd : time (band N) ≤ d) :
    (((Ico M (M+N)).image (T^[d])).card:ℝ) ≤
      localAllowance*R*(N:ℝ)^exponent / (1+log (N:ℝ))^(3/2:ℝ) := by
  have hh := log_nonneg (show (1:ℝ) ≤ N by exact_mod_cast hN)
  rw [le_div_iff₀ (by positivity)]
  apply count hN _ hd
  intro y hy z hz
  simp only [mem_Ico] at hy hz
  omega

end
end CollatzVisits.Critical.Edge.Synchronous

#print axioms CollatzVisits.Critical.Edge.Synchronous.image_bound
#print axioms CollatzVisits.Critical.Edge.Synchronous.translated
#print axioms CollatzVisits.Critical.Edge.Synchronous.several
