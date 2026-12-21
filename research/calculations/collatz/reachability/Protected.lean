import LongWindows
import ShiftedReach
import Backward

/-! Quantitative obstructions to merging with the trajectory of a smaller input. -/

section WideShift

/-
# Long-arm control on [L,2L) for arbitrary L by shifting

This is an adaptation of the quant track's ShiftBounds. A progression of
length at most 2^(R+11) is embedded in a whole parity block of that length.
The quant track's padding trick makes the 19(t+28)-step shift work at
every depth, including t=0. The low-side argument gains an extra factor
3^8 and the high-side argument gains (12/7)^20.
-/

open Finset
namespace CollatzVisits.Wide
noncomputable section

private lemma shift_low_power {t m : ℕ} (hm : 10*m ≤ 109*(t+28)+200) :
    6144*3^(m+t) ≤ 2^(19*(t+28)) := by
  calc
    _ ≤ 3^8*3^(m+t) := Nat.mul_le_mul_right _ (by decide)
    _ ≤ _ := by
      rw [← pow_add]
      apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 10 ≠ 0)).mp
      rw [← pow_mul,← pow_mul,show 19*(t+28)*10=190*(t+28) by omega]
      apply (Nat.pow_le_pow_right (by decide : 0<3)
        (by omega : (8+(m+t))*10 ≤ 119*(t+28))).trans
      rw [pow_mul,pow_mul]
      exact Nat.pow_le_pow_left (by norm_num) _

private lemma shift_high_power {t m : ℕ} (hm : 109*(t+28)+200 < 10*m) :
    (19/7:ℚ)^(19*(t+28)) ≤ (2^(19*(t+28))/2048)*(12/7)^m := by
  have hh : (19/7:ℚ)^(19*(t+28)) ≤ 2^(19*(t+28)) * (12/7)^(m-20) := by
    apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 10 ≠ 0)).mp
    rw [← pow_mul,show 19*(t+28)*10=190*(t+28) by omega,pow_mul (19/7:ℚ) 190]
    apply (pow_le_pow_left₀ (by positivity : (0:ℚ) ≤ (19/7)^190)
      (by norm_num : (19/7:ℚ)^190 ≤ 2^190*(12/7)^109) (t+28)).trans
    rw [mul_pow _ _ (t+28),mul_pow _ _ 10,← pow_mul 2 190,← pow_mul 2 (19*(t+28)),
      show 190*(t+28)=19*(t+28)*10 by omega,← pow_mul (12/7:ℚ),← pow_mul (12/7:ℚ)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity)
  apply hh.trans
  have hc : 2048*(12/7:ℚ)^(m-20) ≤ (12/7)^m := by
    apply (mul_le_mul_of_nonneg_right (by norm_num : (2048:ℚ) ≤ (12/7)^20)
      (by positivity : (0:ℚ) ≤ (12/7)^(m-20))).trans
    rw [← pow_add,show 20+(m-20)=m by omega]
  have hstep (a b c : ℚ) (ha : 0 ≤ a) (he : 2048*b ≤ c) : a*b ≤ a/2048*c := by
    linarith [mul_le_mul_of_nonneg_left he ha]
  exact hstep _ _ _ (by positivity) hc

/-- A pair of decay estimates for the low and high odd-count ranges. -/
structure ShiftEstimate (t s v : ℕ) : Prop where
  low : ∀ {m : ℕ}, 10*m ≤ v → 6144*3^(m+t) ≤ 2^(19*s)
  high : ∀ {m : ℕ}, v < 10*m → (19/7:ℚ)^(19*s) ≤ (2^(19*s)/2048)*(12/7)^m

private lemma shift_low {R t L i s v : ℕ} (hs : ShiftEstimate t s v)
    (hl : 0 < L) (hL : L ≤ 2^(R+11))
    (hr : 19*s ≤ R)
    (hi : i < 2^(R+11)) (hm : 10*odds (19*s) (destination t L i) ≤ v) :
    T^[19*s] (destination t L i) < 2^R := by
  let y := destination t L i
  have hx : y+1 = 3^t*(L+i) := dest_succ _ _ _ hl
  have hh : y < 3^t*(2*2^(R+11)) := by
    exact lt_of_lt_of_le (Nat.lt_succ_self _)
      (hx.le.trans (Nat.mul_le_mul_left _ (by omega)))
  have hk : 2^(19*s) ≤ 3^t*2^(R+11) :=
    (Nat.pow_le_pow_right (by decide) (by omega : 19*s ≤ R+11)).trans
      (Nat.le_mul_of_pos_left _ (by positivity))
  have hg : y+2^(19*s) < 3^t*(3*2^(R+11)) := by
    rw [mul_left_comm] at hh ⊢
    omega
  apply Nat.lt_of_mul_lt_mul_left (a:=2^(19*s))
  calc
    _ ≤ 3^odds (19*s) y * (y+2^(19*s)) := upper (19*s) y
    _ < 3^odds (19*s) y * (3^t*(3*2^(R+11))) :=
      Nat.mul_lt_mul_of_pos_left hg (by positivity)
    _ = 6144*3^(odds (19*s) y+t) * 2^R := by rw [pow_add,pow_add];ring
    _ ≤ _ := Nat.mul_le_mul_right _ (hs.low hm)

private lemma mass_blocks (k n a b : ℕ) (ha : Odd a) :
    ∑ i ∈ range (n*2^k), w k (a*i+b) = (n:ℚ)*(19/7:ℚ)^k := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.succ_mul,sum_range_add,ih]
    have hx := w_mass k a (a*(n*2^k)+b) ha
    simp only [show ∀ i, a*(n*2^k+i)+b = a*i+(a*(n*2^k)+b) by intro i;ring,hx]
    push_cast
    ring

private lemma target_mass {R t L s : ℕ} (hl : 0 < L) (hr : 19*s ≤ R) :
    ∑ i ∈ range (2^(R+11)), w (19*s) (destination t L i) =
      (2:ℚ)^(R+11-19*s)*(19/7:ℚ)^(19*s) := by
  have hm := mass_blocks (19*s) (2^(R+11-19*s)) (3^t) (3^t*L-1) (Odd.pow (by decide))
  rw [← pow_add,Nat.sub_add_cancel (by omega)] at hm
  push_cast at hm
  have hh (i : ℕ) : 3^t*i + (3^t*L-1) = destination t L i := by
    have hp : 0 < 3^t*L := by positivity
    change _ = 3^t*(L+i)-1
    rw [mul_add]
    omega
  simpa only [hh] using hm

def highIndices (R t L s v : ℕ) :=
  (range (2^(R+11))).filter fun i ↦ v < 10*odds (19*s) (destination t L i)

lemma high_indices_bound {R t L s v : ℕ} (hs : ShiftEstimate t s v)
    (hl : 0 < L) (hr : 19*s ≤ R) :
    (highIndices R t L s v).card ≤ 2^R := by
  have hu : ((highIndices R t L s v).card:ℚ) * (19/7)^(19*s) ≤
      2^R * (19/7:ℚ)^(19*s) := by
    calc
      _ = ∑ _ ∈ highIndices R t L s v, (19/7:ℚ)^(19*s) := by simp
      _ ≤ ∑ i ∈ highIndices R t L s v, ((2:ℚ)^(19*s)/2048)*w (19*s) (destination t L i) :=
        sum_le_sum (fun _ hi ↦ hs.high (mem_filter.mp hi).2)
      _ ≤ ∑ i ∈ range (2^(R+11)), ((2:ℚ)^(19*s)/2048)*w (19*s) (destination t L i) :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
          (fun _ _ _ ↦ mul_nonneg (by positivity) (w_nonneg _ _))
      _ = _ := by
        rw [← mul_sum,target_mass hl hr]
        have h : (2:ℚ)^(19*s)*2^(R+11-19*s) = 2^R*2048 := by
          rw [← pow_add,Nat.add_sub_of_le (by omega : 19*s ≤ R+11),pow_add]
          norm_num
        rw [← mul_assoc, div_mul_eq_mul_div,h,mul_div_cancel_right₀ _ (by norm_num)]
  exact_mod_cast le_of_mul_le_mul_right hu (by positivity)

/-- Long-root orbits that encounter a point of the target progression. -/
def lateIndices (R t L : ℕ) := (range (2^(R+11))).filter fun i ↦
  destination t L i ∈ longDest (R+3+t) t

lemma late_mono {R t L i : ℕ} (hi : i < 2^(R+11))
    (hd : destination t L i ∈ longDest (R+3+t) t) : i ∈ lateIndices R t L :=
  mem_filter.mpr ⟨mem_range.mpr hi, hd⟩

private lemma low_late_card {R t L s v : ℕ} (hshift : ShiftEstimate t s v)
    (hl : 0 < L) (hL : L ≤ 2^(R+11))
    (hr : 19*s ≤ R) :
    (lateIndices R t L \ highIndices R t L s v).card ≤
      2^R + (longRoots (R+3+t)).card * (19*s) := by
  let I := lateIndices R t L \ highIndices R t L s v
  let D := destination t L
  let S := I.image D
  have hs : ∀ y ∈ S, ∃ m ∈ longRoots (R+3+t), ∃ j : ℕ, T^[j] m = y := by
    intro y hy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
    exact (mem_visited.mp (mem_filter.mp (mem_sdiff.mp hi).1).2).2
  have sub : S.image (T^[19*s]) ⊆ range (2^R) := by
    intro z hz
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
    obtain ⟨hx,hb⟩ := mem_sdiff.mp hi
    have hu := (mem_filter.mp hx).1
    exact mem_range.mpr (shift_low hshift hl hL hr (mem_range.mp hu)
      (le_of_not_gt (fun he ↦ hb (mem_filter.mpr ⟨hu,he⟩))))
  have h := card_le_card sub
  rw [card_range] at h
  have hh : S.card = I.card := card_image_iff.mpr
    (dest_injective t L hl).injOn
  change I.card ≤ _
  rw [← hh]
  exact (union_loss _ S hs (19*s)).trans (Nat.add_le_add_right h _)

theorem shifted_late_general {R t L s v : ℕ} (hshift : ShiftEstimate t s v)
    (hl : 0 < L) (hL : L ≤ 2^(R+11))
    (hr : 19*s ≤ R)
    (hh : (longRoots (R+3+t)).card * (19*s) ≤ 2^(R+3)) :
    (lateIndices R t L).card ≤ 10 * 2^R := by
  have h : (lateIndices R t L).card ≤ (lateIndices R t L \ highIndices R t L s v).card +
      (highIndices R t L s v).card := card_le_card_sdiff_add_card
  have h₁ := low_late_card hshift hl hL hr
  have h₂ := high_indices_bound hshift hl hr
  rw [pow_add] at hh
  norm_num at hh
  omega

theorem shifted_late_card {R t L : ℕ} (hl : 0 < L) (hL : L ≤ 2^(R+11))
    (hr : 19*(t+28) ≤ R)
    (hh : (longRoots (R+3+t)).card * (19*(t+28)) ≤ 2^(R+3)) :
    (lateIndices R t L).card ≤ 10 * 2^R :=
  shifted_late_general (s:=t+28) (v:=109*(t+28)+200)
    ⟨shift_low_power,shift_high_power⟩ hl hL hr hh

end
end CollatzVisits.Wide

end WideShift

section WideDensity

/-
# Uniform estimates for all N, including depth proportional to log N

The last smaller merger splits into the improved short-arm cone and
a long arm controlled by shifting the destination progression.
-/
namespace CollatzVisits
noncomputable section
open Finset
open scoped Classical

lemma wide_cover {R t L : ℕ} (hl : 2^(R+10) < L) (hu : L ≤ 2^(R+11)) :
    L ≤ (mergerWindow t L).card + (narrowIndices (R+2) L t).card + (Wide.lateIndices R t L).card := by
  let W := mergerWindow t L
  let S := narrowIndices (R+2) L t
  let U := Wide.lateIndices R t L
  have sub : range L ⊆ W ∪ S ∪ U := by
    intro i hi
    by_cases h : i ∈ W
    · exact mem_union_left _ (mem_union_left _ h)
    by_cases hh : i ∈ S
    · exact mem_union_left _ (mem_union_right _ hh)
    have hb : ¬Unmet t (seed t L i) := fun hb ↦ h (mem_filter.mpr ⟨hi,hb⟩)
    unfold Unmet at hb
    push Not at hb
    obtain ⟨m,hm,j,he⟩ := hb
    rw [seed_to_dest t _ _ (Nat.zero_lt_of_lt hl)] at he
    obtain ⟨b,k,hb,he,hrest⟩ := last_merge hm he
    have hk : R+3+t ≤ k :=
      le_of_not_gt fun hk ↦ hh (window_short (R:=R+2) (mem_range.mp hi) hl hu hb hk he)
    obtain ⟨hv,hu',hd⟩ := window_range (R:=R+2) (t:=t) (mem_range.mp hi) hl hu
    have hm' : b ∈ longRoots (R+3+t) :=
      mem_filter.mpr ⟨mem_range.mpr (hb.trans hu'),hv.trans (hrest _ (by omega) hk)⟩
    exact mem_union_right _ (Wide.late_mono ((mem_range.mp hi).trans_le hu)
      (mem_visited.mpr ⟨hd,b,hm',k,he⟩))
  have h := (card_le_card sub).trans
    ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
  rwa [card_range] at h

set_option maxHeartbeats 650000 in
lemma windows_of_late {t k : ℕ} (hk : 11 ≤ k)
    (hcover : ∀ {R L : ℕ}, k ≤ R+10 → 0 < L → L ≤ 2^(R+11) →
      (Wide.lateIndices R t L).card ≤ 10 * 2^R) : WindowBound t k := by
  intro L hL
  have hh : 0 < 2^k := by positivity
  have hlog := Nat.le_log_of_pow_le (by decide : 1 < 2)
    (by omega : 2^k ≤ L-1)
  let R := Nat.log 2 (L-1) - 10
  have hR : k ≤ R+10 := by unfold R;omega
  have hK : Nat.log 2 (L-1) = R+10 := by unfold R;omega
  have hll := Nat.pow_log_le_self 2 (by omega : L-1 ≠ 0)
  have huu := Nat.lt_pow_succ_log_self (by decide : 1<2) (L-1)
  rw [hK] at hll huu
  change L-1 < 2^(R+11) at huu
  have hl : 2^(R+10) < L := by omega
  have hu : L ≤ 2^(R+11) := by omega
  have hp : 1024*2^R < L := by rw [pow_add,mul_comm] at hl;norm_num at hl;omega
  have hb : 256*2^(R+2) ≤ L := by rw [pow_add];norm_num;omega
  have h1 := narrow_indices_bound (t:=t) (by omega : 3 ≤ R+2) hb
  have hs : 48*(narrowIndices (R+2) L t).card ≤ 31*L := by
    have : 48*((narrowIndices (R+2) L t).card:ℚ) ≤ 31*L := by linarith
    exact_mod_cast this
  have h2 := hcover hR (by omega : 0 < L) hu
  have hc := wide_cover (t:=t) hl hu
  omega

theorem wide_bound {t : ℕ} : WindowBound t (19*t+551) := by
  apply windows_of_late (by omega)
  intro R L hR hl hu
  exact Wide.shifted_late_card hl hu (by omega) (scaled_roots_padded (by omega))

/-- For every t and all N ≥ 2^(20t+558), at least one in 3·2^t
starts resists merger with any smaller orbit through 2t ordinary steps. -/
theorem density_scaled {t N : ℕ} (hN : 2^(20*t+558) ≤ N) :
    N ≤ 3*2^t*(obstructed t N).card := by
  apply density_from_windows (by omega : 10 ≤ 19*t+551) wide_bound
  rwa [show 19*t+551+t+7=20*t+558 by omega]

end
end CollatzVisits

end WideDensity

section Intrinsic

/-
# Starts protected to logarithmic depth measured at the start itself

The cut-off N only counts starts. The property assigned to x never
depends on that cut-off. This corollary follows a suggestion from the
quant track.
-/

namespace CollatzVisits
open CollatzConjecture Finset
open scoped Classical
noncomputable section

def intrinsic (N : ℕ) := (range N).filter fun x ↦
  1 < x ∧ ∀ m < x, ∀ p : ℕ, 10*p+578 ≤ Nat.log 2 x →
    ∀ q : ℕ, collatzStep^[q] m ≠ collatzStep^[p] x

lemma intrinsic_subset {N t : ℕ} (ht : Nat.log 2 N < 20*t+578) :
    obstructed t N ⊆ intrinsic N := by
  intro x hx
  obtain ⟨hx,h1,hm⟩ := mem_filter.mp hx
  refine mem_filter.mpr ⟨hx,h1,fun m hmx p hp q ↦ hm m hmx p ?_ q⟩
  have := Nat.log_mono_right (b:=2) (mem_range.mp hx).le
  omega

private lemma power_transfer {M N t : ℕ} (hN : 2^(20*t+558) ≤ N)
    (hv : N ≤ 3*2^t*M) : 2^526*N^19 ≤ M^20 := by
  have hp : 0<N := lt_of_lt_of_le (by positivity) hN
  apply Nat.le_of_mul_le_mul_left _ hp
  calc
    _ = 2^526*N^20 := by rw [mul_left_comm,pow_succ' N 19]
    _ ≤ 2^526*(3*2^t*M)^20 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hv _)
    _ = (2^526*3^20*2^(20*t))*M^20 := by
      rw [mul_pow,mul_pow,← pow_mul,mul_comm t 20,← mul_assoc,← mul_assoc]
    _ ≤ 2^(20*t+558)*M^20 := by
      apply Nat.mul_le_mul_right
      have hs : 3^20 ≤ (2:ℕ)^32 := by decide
      rw [add_comm (20*t),show (558:ℕ)=526+32 by decide,pow_add,pow_add 2 526]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hs)
    _ ≤ _ := Nat.mul_le_mul_right _ hN

/-- At least a constant times N^(19/20) starts below N obstruct a
smaller merger until the indicated logarithmic depth. -/
theorem many_intrinsic {N : ℕ} (hN : 2^558 ≤ N) :
    2^526*N^19 ≤ (intrinsic N).card^20 := by
  have hlog := Nat.le_log_of_pow_le (by decide : 1 < 2) hN
  let t := (Nat.log 2 N-558)/20
  have hh : 20*t+558 ≤ Nat.log 2 N := by unfold t;omega
  have ht : Nat.log 2 N < 20*t+578 := by unfold t;omega
  have hp : 0 < N := lt_of_lt_of_le (by positivity) hN
  have he : 2^(20*t+558) ≤ N := (Nat.pow_le_pow_right (by decide) hh).trans
    (Nat.pow_log_le_self 2 hp.ne')
  exact power_transfer he ((density_scaled he).trans
    (Nat.mul_le_mul_left _ (card_le_card (intrinsic_subset ht))))

end
end CollatzVisits

end Intrinsic

section TightLoss

/-
# Paying for the shift below the 20t threshold

The estimates here refine the quant track's geometric root-loss argument.
We keep a spare factor of four, enough for 34 units below the default
long-arm cut-off because (85/88)^34 is larger than 1/4.
-/

namespace CollatzVisits.Wide

private lemma quarter_base :
    1600*(19*(40960:ℚ))*(1799/1800)^40960 ≤ 1/4 := by
  have h₁ : (1799/1800:ℚ)^128 ≤ 233/250 := by norm_num
  have h₂ : (1799/1800:ℚ)^(128*16) ≤ 13/40 := by
    rw [pow_mul]
    exact (pow_le_pow_left₀ (by positivity) h₁ 16).trans (by norm_num)
  have h₃ : (1799/1800:ℚ)^40960 ≤ (13/40)^20 := by
    rw [show (40960:ℕ) = 128*16*20 by decide,pow_mul]
    exact pow_le_pow_left₀ (by positivity) h₂ _
  exact (mul_le_mul_of_nonneg_left h₃
    (by norm_num : 0 ≤ 1600*(19*(40960:ℚ)))).trans (by norm_num)

private lemma quarter_linear {t : ℕ} (ht : 40960 ≤ t) :
    1600*(19*(t:ℚ))*(1799/1800)^t ≤ 1/4 := by
  induction t, ht using Nat.le_induction with
  | base => exact quarter_base
  | succ n hn ih =>
    have hh : ((n:ℚ)+1)*(1799/1800) ≤ n := by
      have hi : (40960:ℚ) ≤ n := by exact_mod_cast hn
      linarith
    rw [Nat.cast_succ,pow_succ]
    calc
      _ = 1600*(19*(((n:ℚ)+1)*(1799/1800)))*(1799/1800)^n := by ring
      _ ≤ 1600*(19*(n:ℚ))*(1799/1800)^n :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hh (by norm_num)) (by norm_num)) (by positivity)
      _ ≤ 1/4 := ih

private lemma quarter_power {S t : ℕ} (ht : 40960 ≤ t) (hS : 19*t ≤ S) :
    1600*rate^(S+t)*(19*(t:ℚ)) ≤ (1/4)*2^S := by
  let d := S-19*t
  have hh : 19*t+d = S := by unfold d;omega
  have hp := rate_pos
  have hr : rate^20 ≤ (1799/1800)*2^19 := by norm_num [rate]
  have hq : rate^d ≤ 2^d := pow_le_pow_left₀ hp.le (by norm_num [rate]) _
  rw [show S+t=20*t+d by omega,pow_add,pow_mul rate]
  calc
    _ ≤ 1600*(((1799/1800)*2^19)^t*2^d)*(19*(t:ℚ)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (mul_le_mul (pow_le_pow_left₀ (by positivity) hr _) hq
          (by positivity) (by positivity)) (by positivity)) (by positivity)
    _ = (1600*(19*(t:ℚ))*(1799/1800)^t)*2^S := by
      rw [mul_pow,← hh,pow_add,pow_mul 2]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (quarter_linear ht) (by positivity)

lemma tight_roots {R t : ℕ} (ht : 40960 ≤ t) (hR : 19*t ≤ R+34) :
    (longRoots (R+t)).card * (19*(t-2)) ≤ 2^R := by
  have hp := rate_pos
  have h1 := quarter_power ht hR
  rw [show R+34+t=R+t+34 by omega,pow_add rate,pow_add 2 R] at h1
  have hs : 1600*rate^(R+t)*(19*(t:ℚ)) ≤ 2^R := by
    apply le_of_mul_le_mul_right _ (show 0 < rate^34 by positivity)
    calc
      _ = 1600*(rate^(R+t)*rate^34)*(19*(t:ℚ)) := by ring
      _ ≤ (1/4)*(2^R*2^34) := h1
      _ = 2^R*((1/4)*2^34) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by norm_num [rate]) (by positivity)
  have h := (mul_le_mul_of_nonneg_right (roots_size (R+t))
    (by positivity : 0 ≤ 19*(t:ℚ))).trans hs
  have hb : (longRoots (R+t)).card * (19*t) ≤ 2^R := by exact_mod_cast h
  exact (Nat.mul_le_mul_left _ (by omega : 19*(t-2) ≤ 19*t)).trans hb

end CollatzVisits.Wide

end TightLoss

section TightShift

/-
# Logarithmic-depth estimates with no additive loss

Shortening the post-visit shift to 19(t−2) lets us bound all six
windows even one 20-step interval below the nominal 20t threshold.
-/

namespace CollatzVisits
namespace Wide

private lemma low_tight {t s m : ℕ} (hs : 224 ≤ s) (he : t = s+2)
    (hm : 10*m ≤ 109*s-100) :
    6144*3^(m+t) ≤ 2^(19*s) := by
  calc
    _ ≤ 3^8*3^(m+t) := Nat.mul_le_mul_right _ (by decide)
    _ ≤ _ := by
      rw [← pow_add]
      apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 10 ≠ 0)).mp
      rw [← pow_mul,← pow_mul,show 19*s*10=190*s by omega]
      apply (Nat.pow_le_pow_right (by decide : 0<3)
        (by omega : (8+(m+t))*10 ≤ 119*s)).trans
      rw [pow_mul,pow_mul]
      exact Nat.pow_le_pow_left (by norm_num) _

private lemma high_tight {s m : ℕ} (hs : 224 ≤ s) (hm : 109*s-100 < 10*m) :
    (19/7:ℚ)^(19*s) ≤ (2^(19*s)/2048)*(12/7)^m := by
  have hh : (19/7:ℚ)^(19*s) ≤ (15/16)^s * 2^(19*s) * (12/7)^(m+10) := by
    apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 10 ≠ 0)).mp
    rw [← pow_mul,show 19*s*10=190*s by omega,pow_mul (19/7:ℚ) 190]
    apply (pow_le_pow_left₀ (by positivity : (0:ℚ) ≤ (19/7)^190)
      (by norm_num : (19/7:ℚ)^190 ≤ (15/16)^10*2^190*(12/7)^109) s).trans
    rw [mul_pow _ _ s,mul_pow _ _ 10,mul_pow _ _ s,mul_pow _ _ 10,
      ← pow_mul (15/16:ℚ) 10,← pow_mul (15/16:ℚ) s,
      ← pow_mul 2 190,← pow_mul 2 (19*s),mul_comm 10 s,show 190*s=19*s*10 by omega]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [← pow_mul,← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hc : (15/16:ℚ)^s * (12/7)^10 ≤ 1/2048 := by
    have hv := pow_le_pow_of_le_one (by norm_num : (0:ℚ) ≤ 15/16) (by norm_num) hs
    apply (mul_le_mul_of_nonneg_right hv (by positivity : (0:ℚ) ≤ (12/7)^10)).trans
    norm_num
  apply hh.trans
  rw [pow_add]
  calc
    _ = 2^(19*s)*((15/16:ℚ)^s*(12/7)^10)*(12/7)^m := by ring
    _ ≤ 2^(19*s)*(1/2048:ℚ)*(12/7)^m :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc (by positivity)) (by positivity)
    _ = _ := by ring

lemma shift_tight {t : ℕ} (ht : 40960 ≤ t) :
    ShiftEstimate t (t-2) (109*(t-2)-100) :=
  ⟨low_tight (by omega) (by omega),high_tight (by omega)⟩

end Wide

theorem tight_bound {t : ℕ} (ht : 40960 ≤ t) : WindowBound t (19*t-27) := by
  apply windows_of_late (by omega)
  intro R L hR hl hu
  exact Wide.shifted_late_general (Wide.shift_tight ht)
    hl hu (by omega) (Wide.tight_roots ht (by omega))

/-- The all-N count becomes valid one full 20-step interval below
20t when t exceeds the stated threshold. -/
theorem density_tight {t N : ℕ} (ht : 40960 ≤ t) (hN : 2^(20*t-20) ≤ N) :
    N ≤ 3*2^t*(obstructed t N).card := by
  apply density_from_windows (by omega : 10 ≤ 19*t-27) (tight_bound ht)
  rwa [show 19*t-27+t+7=20*t-20 by omega]

end CollatzVisits

end TightShift

section TightDepth

/-
# At least order N^(19/20) fully protected starts to log₂(x)/10

Membership in the set below is intrinsic to the starting value, apart
from the simple counting cut-off. The time variable p counts individual
ordinary Collatz steps and the other arm has no time restriction.
-/

namespace CollatzVisits
open CollatzConjecture Finset
open scoped Classical
noncomputable section

def logProtected (N : ℕ) := (range N).filter fun x ↦
  1 < x ∧ ∀ m < x, ∀ p : ℕ, 10*p ≤ Nat.log 2 x →
    ∀ q : ℕ, collatzStep^[q] m ≠ collatzStep^[p] x

lemma log_protected_subset {N t : ℕ} (ht : Nat.log 2 N < 20*t) :
    obstructed t N ⊆ logProtected N := by
  intro x hx
  obtain ⟨hx,h1,hm⟩ := mem_filter.mp hx
  refine mem_filter.mpr ⟨hx,h1,fun m hmx p hp q ↦ hm m hmx p ?_ q⟩
  have := Nat.log_mono_right (b:=2) (mem_range.mp hx).le
  omega

private lemma transfer_tight {M N t : ℕ} (ht : 1 ≤ t) (hN : 2^(20*t-20) ≤ N)
    (hv : N ≤ 3*2^t*M) : N^19 ≤ (6*M)^20 := by
  have hp : 0<N := lt_of_lt_of_le (by positivity) hN
  have hh : 2^(20*t) ≤ 2^20*N := by
    rw [show 20*t=20+(20*t-20) by omega,pow_add]
    exact Nat.mul_le_mul_left _ hN
  apply Nat.le_of_mul_le_mul_left _ hp
  calc
    _ = N^20 := by rw [pow_succ' N 19]
    _ ≤ (3*2^t*M)^20 := Nat.pow_le_pow_left hv _
    _ = (3^20*2^(20*t))*M^20 := by rw [mul_pow,mul_pow,← pow_mul,mul_comm t 20]
    _ ≤ (3^20*(2^20*N))*M^20 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hh)
    _ = _ := by rw [mul_pow 6];ring

/-- For every N with at least 819181 binary digits, the number of
starts below N with no smaller merger at any ordinary time p satisfying
10p ≤ log₂ x is at least N^(19/20) / 6. -/
theorem many_log_protected {N : ℕ} (hN : 819180 ≤ Nat.log 2 N) :
    N^19 ≤ (6*(logProtected N).card)^20 := by
  let t := Nat.log 2 N / 20 + 1
  have ht : 40960 ≤ t := by unfold t;omega
  have hh : 20*t-20 ≤ Nat.log 2 N := by unfold t;omega
  have hu : Nat.log 2 N < 20*t := by unfold t;omega
  have hp : N ≠ 0 := by intro h;subst N;norm_num at hN
  have he : 2^(20*t-20) ≤ N := (Nat.pow_le_pow_right (by decide) hh).trans
    (Nat.pow_log_le_self 2 hp)
  exact transfer_tight (by omega : 1 ≤ t) he ((density_tight ht he).trans
    (Nat.mul_le_mul_left _ (card_le_card (log_protected_subset hu))))

end
end CollatzVisits

end TightDepth

section TightUpper

/-
# A polynomial upper bound for the intrinsic set

For j=20d shortcut steps the actual ordinary time is j+odds j x.
If this time exceeds 327d/10, the odd count alone pays the tilt cost.
Otherwise, when x ≥ 2^(327d), an absence of smaller meetings forces
T^[j] x ≥ x. Either way we obtain a polynomial saving on counting.
-/

namespace CollatzVisits
open CollatzConjecture Finset
open scoped Classical
noncomputable section

private lemma intrinsic_weight {x N d : ℕ} (hx : x ∈ logProtected N)
    (hl : 2^(327*d) ≤ x) :
    tilt^(20*d) ≤ (12/7:ℚ) * w (20*d) x := by
  obtain ⟨_,h1,hm⟩ := mem_filter.mp hx
  have hh : 306*(20*d) ≤ 485*(odds (20*d) x + 1) := by
    by_cases ht : 10*(20*d + odds (20*d) x) ≤ 327*d
    · have hp := ht.trans (Nat.le_log_of_pow_le (by decide) hl)
      have he : x ≤ T^[20*d] x := by
        by_contra! h
        apply hm _ h _ hp 0
        rw [Function.iterate_zero_apply,ordinary]
      have hb : 2^(20*d) < x := by
        rcases d.eq_zero_or_pos with rfl|hd
        · simpa using h1
        exact lt_of_lt_of_le (pow_lt_pow_right₀ (by decide : 1<2) (by omega)) hl
      apply cutoff
      apply Nat.lt_of_mul_lt_mul_right (a:=x)
      calc
        _ ≤ 3^odds (20*d) x * (x+2^(20*d)) :=
          (Nat.mul_le_mul_left _ he).trans (upper _ _)
        _ < 3^odds (20*d) x * (2*x) :=
          Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)
        _ = _ := by ring
    omega
  rw [w,← pow_succ']
  apply (pow_le_pow_iff_left₀ (pow_nonneg tilt_pos.le _) (by positivity)
    (by decide : 485 ≠ 0)).mp
  rw [← pow_mul,← pow_mul,mul_comm (20*d),mul_comm _ 485,pow_mul tilt]
  apply (pow_le_pow_left₀ (pow_nonneg tilt_pos.le _) tilt_upper (20*d)).trans
  rw [← pow_mul]
  exact pow_le_pow_right₀ (by norm_num) hh

private lemma upper_high {N d r : ℕ}
    (hu : N ≤ r*2^(20*d)) (hr : 8*(r*2^(20*d)) ≤ 9*N) :
    2^d*(logProtected N \ range (2^(327*d))).card ≤ 2*N := by
  let S := logProtected N \ range (2^(327*d))
  have sub : S ⊆ range (r*2^(20*d)) := by
    intro x hx
    exact mem_range.mpr ((mem_range.mp (mem_filter.mp (mem_sdiff.mp hx).1).1).trans_le hu)
  have h : (S.card:ℚ) ≤ 12/7*(r:ℚ)*rate^(20*d) := by
    apply le_of_mul_le_mul_right _ (pow_pos tilt_pos (20*d))
    calc
      _ = ∑ _x ∈ S, tilt^(20*d) := by simp
      _ ≤ ∑ x ∈ S, (12/7:ℚ)*w (20*d) x := by
        apply sum_le_sum
        intro x hx
        obtain ⟨hx,hh⟩ := mem_sdiff.mp hx
        exact intrinsic_weight hx (le_of_not_gt fun hv ↦ hh (mem_range.mpr hv))
      _ ≤ ∑ x ∈ range (r*2^(20*d)), (12/7:ℚ)*w (20*d) x :=
        sum_le_sum_of_subset_of_nonneg sub
          (fun _ _ _ ↦ mul_nonneg (by norm_num) (w_nonneg _ _))
      _ = _ := by
        rw [← mul_sum,weight_blocks,mul_assoc _ (rate^(20*d)),← mul_pow,
          show rate*tilt=19/7 by norm_num [rate,tilt]]
        ring
  have hd : (2:ℚ)^d*rate^(20*d) ≤ 2^(20*d) := by
    rw [pow_mul rate,← mul_pow,pow_mul 2 20]
    exact pow_le_pow_left₀ (by have := rate_pos;positivity) (by norm_num [rate]) _
  have hh : 8*((r:ℚ)*2^(20*d)) ≤ 9*N := by exact_mod_cast hr
  have hb : (2:ℚ)^d*S.card ≤ 2*N := by
    apply (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (2:ℚ)^d)).trans
    calc
      _ = (12/7:ℚ)*r*(2^d*rate^(20*d)) := by ring
      _ ≤ (12/7:ℚ)*r*2^(20*d) := mul_le_mul_of_nonneg_left hd (by positivity)
      _ ≤ _ := by linarith [show (0:ℚ) ≤ N by positivity]
  exact_mod_cast hb

lemma log_bound_scale {N d : ℕ} (hN : 2^(328*d) ≤ N) :
    2^d*(logProtected N).card ≤ 3*N := by
  rcases d.eq_zero_or_pos with rfl|hd
  · have h : (logProtected N).card ≤ N := (card_le_card (filter_subset _ _)).trans
      (card_range N).le
    simp only [pow_zero,one_mul]
    omega
  let r := N/2^(20*d)+1
  have hu : N ≤ r*2^(20*d) := by
    have hh := Nat.mod_add_div N (2^(20*d))
    have hv := Nat.mod_lt N (by positivity : 0<2^(20*d))
    unfold r
    rw [Nat.succ_mul,mul_comm (N/2^(20*d))]
    omega
  have hr : 8*(r*2^(20*d)) ≤ 9*N := by
    have h8 : 8*2^(20*d) ≤ N := by
      rw [show (8:ℕ)=2^3 by decide,← pow_add]
      exact (Nat.pow_le_pow_right (by decide) (by omega : 3+20*d ≤ 328*d)).trans hN
    have hv := Nat.div_mul_le_self N (2^(20*d))
    unfold r
    rw [Nat.succ_mul (N/2^(20*d))]
    omega
  have hb := upper_high hu hr
  have hh : (logProtected N).card ≤ (logProtected N \ range (2^(327*d))).card +
      (range (2^(327*d))).card := card_le_card_sdiff_add_card
  rw [card_range] at hh
  apply (Nat.mul_le_mul_left (2^d) hh).trans
  rw [mul_add,← pow_add,show d+327*d=328*d by omega]
  omega

private lemma transfer_upper {F N d k : ℕ} (hb : 2^d*F ≤ 3*N)
    (hu : N ≤ (2*2^d)^(k+1)) : F^(k+1) ≤ 6^(k+1)*N^k := by
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < (2^d)^(k+1))
  calc
    _ = (2^d*F)^(k+1) := (mul_pow _ _ _).symm
    _ ≤ (3*N)^(k+1) := Nat.pow_le_pow_left hb _
    _ = 3^(k+1)*(N*N^k) := by rw [mul_pow,pow_succ' N k]
    _ ≤ 3^(k+1)*((2*2^d)^(k+1)*N^k) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hu)
    _ = _ := by
      rw [show (6:ℕ)=3*2 by decide,mul_pow 3 2,mul_pow 2 (2^d)]
      have he (a b c z : ℕ) : a*(b*c*z) = c*(a*b*z) := by ring
      exact he _ _ _ _

set_option exponentiation.threshold 512 in
/-- Uniform upper bound #F(N) ≤ 6·N^(327/328). -/
theorem log_protected_upper (N : ℕ) :
    (logProtected N).card^328 ≤ 6^328*N^327 := by
  by_cases hp : N=0
  · subst N
    rw [show (logProtected 0).card=0 by simp [logProtected],zero_pow (by decide : 328 ≠ 0)]
    exact Nat.zero_le _
  let d := Nat.log 2 N / 328
  have hN : 2^(328*d) ≤ N := (Nat.pow_le_pow_right (by decide)
    (by unfold d;omega : 328*d ≤ Nat.log 2 N)).trans (Nat.pow_log_le_self _ hp)
  have hu : N ≤ (2*2^d)^328 := by
    rw [← pow_succ',← pow_mul]
    exact (Nat.lt_pow_succ_log_self (by decide : 1<2) N).le.trans
      (Nat.pow_le_pow_right (by decide) (by unfold d;omega))
  exact transfer_upper (k:=327) (log_bound_scale hN) hu

end
end CollatzVisits

end TightUpper
