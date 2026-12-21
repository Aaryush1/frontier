import Backward
import UnitBarrier
import ShiftedReach

/-! Merging suffixes, direct congruence counts and arbitrary windows of starts. -/

section OffsetCount

/-
# Each residual belongs to at most one level

The odd count and the backward residual determine the total length
of a prescribed suffix. Counting new residuals cumulatively excludes
double counting even when the competing starts vary.
-/

namespace CollatzVisits
noncomputable section
open Finset
open scoped Classical

/-- A suffix described by its odd count, even count, and initial offset. -/
def AdmitsOffset (t h A : ℕ) : Prop := ∃ x B : ℕ,
  x+A = 2^(t+h)*B ∧ odds (t+h) x = t ∧ T^[t+h] x + 1 = 3^t * B

/-- A longer competing suffix with the same initial offset would acquire
another odd input just after the end of the shorter suffix. -/
lemma offset_comparison {t h k A : ℕ} (hx : AdmitsOffset t h A)
    (hy : AdmitsOffset t k A) : k ≤ h := by
  by_contra! hlt
  obtain ⟨x,B,hx,hxo,hxe⟩ := hx
  obtain ⟨y,C,hy,hyo,_⟩ := hy
  let p := k-h
  have hp : 0 < p := by unfold p;omega
  have hk : t+k = t+h+p := by unfold p;omega
  rw [hk,pow_add,mul_assoc] at hy
  have he : 2^(t+h)*(2^p*C)+x = 2^(t+h)*B+y := by omega
  have ho : odds (t+h) y = t := by
    rw [← (lift_block (t+h) B y).1,← he,(lift_block (t+h) (2^p*C) x).1,hxo]
  have hf := congrArg (T^[t+h]) he
  rw [(lift_block (t+h) _ x).2,(lift_block (t+h) _ y).2,hxo,ho] at hf
  have hv : T^[t+h] y + 1 = 3^t * (2^p*C) := by omega
  have hd : 2 ∣ T^[t+h] y + 1 := by
    rw [hv]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_pow_self _ hp.ne') _) _
  have hn : ¬ Even (T^[t+h] y) := by rw [Nat.even_iff];omega
  obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le (show 1 ≤ p by omega)
  rw [hk,odds_cat,ho,hr,add_comm 1,odds_succ,if_neg hn] at hyo
  omega

theorem offset_unique {t h k A : ℕ} (hx : AdmitsOffset t h A)
    (hy : AdmitsOffset t k A) : h = k :=
  Nat.le_antisymm (offset_comparison hy hx) (offset_comparison hx hy)

/-- Index z represents offset 2z+3. -/
def choices (t h : ℕ) :=
  (range ((2^h-1)/3)).filter (fun z ↦ AdmitsOffset t h (2*z+3))

theorem offset_split {m j t B : ℕ} (ho : t < odds j m)
    (he : T^[j] m + 1 = 3^t * B) :
    ∃ u h A : ℕ, 0 < u ∧ j = u+(t+h) ∧ T^[u] m + A = 2^(t+h)*B ∧
      A ≤ 2^h ∧ ((h=0 ∧ A=1) ∨ (2 ≤ h ∧ ∃ z ∈ choices t h, A = 2*z+3)) := by
  obtain ⟨u,h,A,hu,hj,ha,hcount,hcase,hbound,hzero,hstart⟩ :=
    residual_split (by decide : 0 < 1) ho he
  rw [mul_one] at hbound
  refine ⟨u,h,A,hu,hj,ha,hbound,?_⟩
  rcases hcase with ⟨_,hv,hw⟩|h2
  · exact Or.inl ⟨hv,hw⟩
  have ht : 0 < t := by
    by_contra! hz
    obtain ⟨_,h1,_⟩ := hzero (by omega)
    omega
  obtain ⟨hod,hb⟩ := hstart ht
  rw [mul_one] at hb
  have hdiv : 2 ∣ T^[u] m + A := by
    rw [ha]
    exact dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _
  rw [Nat.even_iff] at hod
  have hm : AdmitsOffset t h A := by
    refine ⟨T^[u] m,B,ha,?_,?_⟩
    · rw [hj,odds_cat] at hcount
      omega
    rw [← Function.iterate_add_apply,add_comm (t+h) u,← hj]
    exact he
  have hh : 2 ≤ h := by
    by_contra! hl
    interval_cases h <;> norm_num at hb <;> omega
  let z := (A-3)/2
  refine Or.inr ⟨hh,z,mem_filter.mpr ⟨mem_range.mpr ?_,?_⟩,?_⟩
  · unfold z;omega
  · rw [show 2*z+3=A by unfold z;omega];exact hm
  unfold z;omega

lemma cumulative_choices (t R : ℕ) :
    3 * (∑ h ∈ Ico 2 (R+1), ((choices t h).card:ℚ)) ≤ (2:ℚ)^R - 1 := by
  have hd : (↑(Ico 2 (R+1)) : Set ℕ).PairwiseDisjoint (choices t) := by
    intro h _ k _ hh
    exact disjoint_left.mpr fun _ hu hv ↦ hh
      (offset_unique (mem_filter.mp hu).2 (mem_filter.mp hv).2)
  have hs : (Ico 2 (R+1)).biUnion (choices t) ⊆ range ((2^R-1)/3) := by
    intro z hz
    obtain ⟨h,hh,hz⟩ := mem_biUnion.mp hz
    have hor : h ≤ R := by have := (mem_Ico.mp hh).2;omega
    have hv := Nat.pow_le_pow_right (by decide : 0<2) hor
    have := mem_range.mp (mem_filter.mp hz).1
    apply mem_range.mpr
    omega
  have hm := card_le_card hs
  rw [card_biUnion hd,card_range] at hm
  have hp : 0 < 2^R := by positivity
  have hb : 3 * (∑ h ∈ Ico 2 (R+1), (choices t h).card) + 1 ≤ 2^R := by omega
  rw [le_sub_iff_add_le]
  exact_mod_cast hb

lemma weighted_choices_aux (t : ℕ) {R : ℕ} (hR : 1 ≤ R) :
    (∑ h ∈ Ico 2 (R+1), ((choices t h).card:ℚ)/4^h) ≤
      5/48 + ((∑ h ∈ Ico 2 (R+1), ((choices t h).card:ℚ)) - 2^R + 1/3) / 4^(R+1) := by
  induction R, hR using Nat.le_induction with
  | base => norm_num
  | succ R hR ih =>
    have hb := cumulative_choices t (R+1)
    have hr : 2 ≤ R+1 := by omega
    rw [sum_Ico_succ_top hr,pow_succ 2] at hb
    rw [sum_Ico_succ_top hr,sum_Ico_succ_top hr,pow_succ 2,pow_succ 4 (R+1)]
    refine (add_le_add_left ih _).trans ?_
    rw [add_assoc,← add_div]
    apply add_le_add le_rfl
    rw [div_mul_eq_div_div_swap,← div_mul_eq_div_div]
    field_simp
    linarith

theorem weighted_choices (t : ℕ) {R : ℕ} (hR : 1 ≤ R) :
    (∑ h ∈ Ico 2 (R+1), ((choices t h).card:ℚ)/4^h) ≤ 5/48 := by
  apply (weighted_choices_aux t hR).trans
  apply add_le_of_nonpos_right
  apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
  linarith [cumulative_choices t R,show 0 ≤ (2:ℚ)^R by positivity]

end
end CollatzVisits

end OffsetCount

section DirectCharge

/-
# Refining the direct inverse charge

In the first three levels, the branch with two even reversals followed
by an odd reversal imposes the very same congruence as the direct odd
reversal. Their simultaneous use would overcount the possible targets.
-/

namespace CollatzVisits
noncomputable section
open Finset
open scoped Classical

lemma cone_more (r L i d w A : ℕ) (hh : 65*3^d < 64*2^w) :
    cone (r+1) L i d w A ⊆
      cone r L (i+1) d (w+1) (2*A) ∪ cone r L (i+1) (d+1) (w+1) (2*A+3^d) := by
  apply Subset.trans _ (cone_split r L i d w A)
  intro a ha
  obtain ⟨ha,m,u,hu,he,hc⟩ := mem_filter.mp ha
  refine mem_filter.mpr ⟨ha,m,u,?_,hu,he,hc⟩
  by_contra! hz
  rw [show u=0 by omega,odds_zero,add_zero,add_zero] at hc
  omega

lemma cone_repeat (r L i A : ℕ) :
    cone r L (i+1+1+1) 1 3 (2*(2*(2*A))+3^0) ⊆
    cone (r+2) L (i+1) 1 1 (2*A+3^0) := by
  intro a ha
  obtain ⟨ha,m,u,_,he,_⟩ := mem_filter.mp ha
  have heq : 3*T^[u] m + (2*(2*(2*A))+1) = 4*(2^(i+1)*(L+a)) := by
    rw [pow_one,pow_zero,pow_succ' 2 (i+1+1),pow_succ' 2 (i+1),mul_assoc,mul_assoc] at he
    omega
  refine mem_filter.mpr ⟨ha,(T^[u] m-1)/4,0,by omega,?_,?_⟩
  · rw [Function.iterate_zero_apply,pow_one,pow_zero]
    omega
  rw [odds_zero]
  decide

lemma direct_four (r L i A : ℕ) :
    positiveCone (r+3) L i 0 0 A ⊆
      ((cone (r+2) L (i+1) 1 1 (2*A+3^0) ∪
        cone r L (i+1+1+1) 0 3 (2*(2*(2*A)))) ∪
        cone r L (i+1+1+1) 1 3 (2*(2*(2*A)+3^0))) ∪
        cone r L (i+1+1+1) 2 3 (2*(2*(2*A)+3^0)+3^1) := by
  intro a ha
  have odd :
      a ∈ cone (r+2) L (i+1) 1 1 (2*A+3^0) →
      a ∈ ((cone (r+2) L (i+1) 1 1 (2*A+3^0) ∪
        cone r L (i+1+1+1) 0 3 (2*(2*(2*A)))) ∪
        cone r L (i+1+1+1) 1 3 (2*(2*(2*A)+3^0))) ∪
        cone r L (i+1+1+1) 2 3 (2*(2*(2*A)+3^0)+3^1) :=
    fun h ↦ mem_union_left _ (mem_union_left _ (mem_union_left _ h))
  rcases mem_union.mp (cone_split (r+2) _ _ _ _ _ ha) with ha|ha
  · rcases mem_union.mp (cone_more (r+1) _ _ 0 1 _ (by decide) ha) with ha|ha
    · rcases mem_union.mp (cone_more r _ _ 0 2 _ (by decide) ha) with ha|ha
      · exact mem_union_left _ (mem_union_left _ (mem_union_right _ ha))
      exact odd (cone_repeat _ _ _ _ ha)
    rcases mem_union.mp (cone_more r _ _ 1 2 _ (by decide) ha) with ha|ha
    · exact mem_union_left _ (mem_union_right _ ha)
    exact mem_union_right _ ha
  exact odd ha

theorem direct_bound {R L i A : ℕ} (hR : 3 ≤ R) (hb : 256*2^R ≤ L) :
    ((positiveCone R L i 0 0 A).card:ℚ) ≤ 25/48 * L := by
  obtain ⟨r,h⟩ := Nat.exists_eq_add_of_le hR
  rw [add_comm] at h
  subst R
  have hh := card_le_card (direct_four r L i A)
  have hu := hh.trans ((card_union_le _ _).trans (Nat.add_le_add_right
    ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)) _))
  apply (Nat.cast_le (α:=ℚ)).mpr hu |>.trans
  simp only [Nat.cast_add]
  have hL : 2048 ≤ L := by
    have hl : 2^3 ≤ 2^(r+3) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hb' : 256*2^(3+r) ≤ L := by rwa [add_comm 3]
  have h0 := cone_class_bound (r:=r+2) (i:=i+1) (d:=1) (w:=1) (A:=2*A+3^0)
    (L:=L) (by norm_num;omega)
  have h1 := cone_size (i:=i+1+1+1) (d:=0) (A:=2*(2*(2*A))) hb' (by decide)
  have h2 := cone_size (i:=i+1+1+1) (d:=1) (A:=2*(2*(2*A)+3^0)) hb' (by decide)
  have h3 := cone_class_bound (r:=r) (i:=i+1+1+1) (d:=2) (w:=3)
    (A:=2*(2*(2*A)+3^0)+3^1) (L:=L) (by norm_num;omega)
  norm_num [price] at h0 h1 h2 h3 ⊢
  linarith

end
end CollatzVisits

end DirectCharge

section SharpUnmet

/-
# At least one third of the candidate starts exclude every early merger

Combines the sharper offset count with the nonduplicated direct charge.
The upper bound on the length of the other arm has been removed.
-/

namespace CollatzVisits
noncomputable section
open Finset
open scoped Classical

def narrowAlternatives (R L t h : ℕ) :=
  (choices t h).biUnion fun z ↦ cone (R-h) L (t+h) 0 h (2*z+3)

def narrowIndices (R L t : ℕ) :=
  positiveCone R L t 0 0 1 ∪ (Ico 2 (R+1)).biUnion (narrowAlternatives R L t)

lemma narrow_alternate_bound {R L t h : ℕ} (hL : 256*2^R ≤ L) (hh : h ∈ Ico 2 (R+1)) :
    ((narrowAlternatives R L t h).card:ℚ) ≤ 17/16 * L * ((choices t h).card/4^h) := by
  have hR : h ≤ R := by have := (mem_Ico.mp hh).2;omega
  have hb : 256*2^(h+(R-h)) ≤ L := by rwa [Nat.add_sub_of_le hR]
  have hs : ((narrowAlternatives R L t h).card:ℚ) ≤
      ∑ z ∈ choices t h, ((cone (R-h) L (t+h) 0 h (2*z+3)).card:ℚ) := by
    rw [← Nat.cast_sum]
    exact Nat.cast_le.mpr card_biUnion_le
  apply hs.trans
  calc
    _ ≤ ∑ _z ∈ choices t h, price L 0 h :=
      sum_le_sum fun _ _ ↦ cone_size hb (by rw [pow_zero];exact Nat.succ_le_of_lt (by positivity))
    _ = _ := by rw [sum_const,nsmul_eq_mul,price];ring

theorem narrow_indices_bound {R L t : ℕ} (hR : 3 ≤ R) (hL : 256*2^R ≤ L) :
    ((narrowIndices R L t).card:ℚ) ≤ 31/48 * L := by
  have hm : ((narrowIndices R L t).card:ℚ) ≤
      ((positiveCone R L t 0 0 1).card:ℚ) +
      ∑ h ∈ Ico 2 (R+1), ((narrowAlternatives R L t h).card:ℚ) := by
    rw [← Nat.cast_sum,← Nat.cast_add]
    exact Nat.cast_le.mpr ((card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _))
  apply hm.trans
  apply (add_le_add (direct_bound hR hL)
    (sum_le_sum (fun h hh ↦ narrow_alternate_bound hL hh))).trans
  rw [← mul_sum]
  have hu := mul_le_mul_of_nonneg_left (weighted_choices t (show 1 ≤ R by omega))
    (by positivity : 0 ≤ (17/16:ℚ)*L)
  linarith

lemma split_narrow {R t i j m : ℕ} (hi : i < 2^(R+8))
    (hm : m < seed t (2^(R+8)) i) (hj : j < R+t)
    (he : T^[j] m = destination t (2^(R+8)) i) :
    i ∈ narrowIndices R (2^(R+8)) t := by
  let L : ℕ := 2^(R+8)
  have hl : 0 < L := by unfold L;positivity
  have h0 : T^[j] m = T^[t] (seed t L i) := by rw [seed_to_dest _ _ _ hl];exact he
  have ho := more_ones (seed_div _ _ _ hl) hm h0
  obtain ⟨u,h,A,hu,hj',hy,hA,ha⟩ := offset_split ho (by rw [he];exact dest_succ t L i hl :
    T^[j] m + 1 = 3^t * (L+i))
  have hz : T^[u] m + A = 2^h * (seed t L i+1) := by
    rw [seed_succ _ _ _ hl,← mul_assoc,← pow_add,add_comm h t]
    exact hy
  have hc := upper_gap hm (by omega : u ≤ R+t) (seed_bounds (t:=t) hi).1 hz hA
  rcases ha with ⟨rfl,rfl⟩|⟨h2,z,hz',rfl⟩
  · apply mem_union_left
    refine mem_filter.mpr ⟨mem_range.mpr hi,m,u,hu,by omega,?_,?_⟩
    · simpa only [pow_zero,one_mul,add_zero] using hy
    simpa only [zero_add] using hc
  apply mem_union_right
  refine mem_biUnion.mpr ⟨h,mem_Ico.mpr ⟨h2,by omega⟩,mem_biUnion.mpr
    ⟨z,hz',mem_filter.mpr ⟨mem_range.mpr hi,m,u,by omega,?_,?_⟩⟩⟩
  · simpa only [pow_zero,one_mul] using hy
  simpa only [zero_add] using hc

lemma narrow_cover {R t i : ℕ} (hR : 3 ≤ R) (hi : i < 2^(R+8))
    (hbad : i ∉ protectedIndices R t)
    (hshort : i ∉ narrowIndices R (2^(R+8)) t) :
    destination t (2^(R+8)) i ∈ longDest (R+t) t := by
  have hb : ¬Unmet t (seed t (2^(R+8)) i) :=
    fun h ↦ hbad (mem_filter.mpr ⟨mem_range.mpr hi,h⟩)
  unfold Unmet at hb
  push Not at hb
  obtain ⟨m,hm,j,he⟩ := hb
  rw [seed_to_dest t _ _ (by positivity)] at he
  obtain ⟨b,k,hb,he,hrest⟩ := last_merge hm he
  have hk : R+t ≤ k := le_of_not_gt fun hh ↦ hshort (split_narrow hi hb hh he)
  obtain ⟨hv,hu,hd⟩ := seed_bounds (t:=t) hi
  have hm' : b ∈ longRoots (R+t) :=
    mem_filter.mpr ⟨mem_range.mpr (hb.trans hu),hv.trans (hrest _ (by omega) hk)⟩
  exact mem_visited.mpr ⟨hd,b,hm',k,he⟩

theorem sharp_protected_from_card {R t : ℕ} (hR : 3 ≤ R) {U : Finset ℕ}
    (hU : ∀ i < 2^(R+8), destination t (2^(R+8)) i ∈ longDest (R+t) t → i ∈ U)
    (hu : 48 * U.card ≤ 2^(R+8)) :
    2^(R+8) ≤ 3*(protectedIndices R t).card := by
  let L : ℕ := 2^(R+8)
  let P := protectedIndices R t
  let S := narrowIndices R L t
  have hL : 256*2^R ≤ L := by unfold L;rw [pow_add,mul_comm];norm_num
  have sub : range L ⊆ P ∪ S ∪ U := by
    intro i hi
    by_cases h : i ∈ P
    · exact mem_union_left _ (mem_union_left _ h)
    by_cases hh : i ∈ S
    · exact mem_union_left _ (mem_union_right _ hh)
    exact mem_union_right _ (hU i (mem_range.mp hi) (narrow_cover hR (mem_range.mp hi) h hh))
  have h := (card_le_card sub).trans
    ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
  rw [card_range] at h
  have hj := narrow_indices_bound (t:=t) hR hL
  have hm : 48*S.card ≤ 31*L := by
    have : 48 * (S.card:ℚ) ≤ 31 * L := by unfold S;linarith
    exact_mod_cast this
  change 48 * U.card ≤ L at hu
  change L ≤ 3*P.card
  omega

theorem sharp_protected_from_tail {R t : ℕ} (hR : 3 ≤ R)
    (hsmall : 7*rate^(R+t+9+t) + 1600*rate^(R+t)*((R:ℚ)+t+9+t)^2 ≤ (2:ℚ)^(R+8)/48) :
    2^(R+8) ≤ 3*(protectedIndices R t).card := by
  let U := (range (2^(R+8))).filter
    (fun i ↦ destination t (2^(R+8)) i ∈ longDest (R+t) t)
  apply sharp_protected_from_card hR (U:=U) (fun _ hi hy ↦ mem_filter.mpr ⟨mem_range.mpr hi,hy⟩)
  have h : U.image (destination t (2^(R+8))) ⊆ longDest (R+t) t := by
    intro y hy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
    exact (mem_filter.mp hi).2
  have hb := card_le_card h
  rw [card_image_iff.mpr (dest_injective _ _ (by positivity)).injOn] at hb
  have hc := long_dest_bound (R+t) t
  push_cast at hc
  have hu : (U.card:ℚ) ≤ (2:ℚ)^(R+8)/48 := (Nat.cast_le.mpr hb).trans (hc.trans hsmall)
  have : 48 * (U.card:ℚ) ≤ (2:ℚ)^(R+8) := by linarith
  exact_mod_cast this

/-- For every fixed t this gives a positive lower bound on the proportion
of starts without a smaller merger into the first 2t ordinary states. -/
theorem density_twelve {t N : ℕ} (hN : 2^(max 950 (50*t) + t + 9) ≤ N) :
    N ≤ 12*2^t*(obstructed t N).card := by
  have hlog := Nat.le_log_of_pow_le (by decide) hN
  let R := Nat.log 2 N - t - 9
  have hR : 950 ≤ R := by unfold R;omega
  have ht : 50*t ≤ R := by unfold R;omega
  have hK : Nat.log 2 N = R+t+9 := by unfold R;omega
  have hpos : 0 < N := lt_of_lt_of_le (by positivity) hN
  have hu := Nat.pow_log_le_self 2 hpos.ne'
  have hl := Nat.lt_pow_succ_log_self (by decide : 1 < 2) N
  rw [hK] at hl hu
  have hm := sharp_protected_from_tail (by omega : 3 ≤ R) (quantitative_tail_950 hR ht)
  have hc := hm.trans (Nat.mul_le_mul_left _ (embed_protected hu))
  calc
    _ ≤ 2^((R+t+9).succ) := hl.le
    _ = 4*2^t*2^(R+8) := by
      rw [show (R+t+9).succ = 2+t+(R+8) by omega,pow_add,pow_add 2 2,show (2:ℕ)^2 = 4 by decide]
    _ ≤ 4*2^t*(3*(obstructed t N).card) := Nat.mul_le_mul_left _ hc
    _ = _ := by ring

end
end CollatzVisits

end SharpUnmet

section SharpDepth

/-
# The one-third estimate at logarithmic height 32t+9
-/
namespace CollatzVisits
noncomputable section
open Finset
open scoped Classical

theorem third_depth_32 {t : ℕ} (ht : 230 ≤ t) :
    2^(31*t+8) ≤ 3*(protectedIndices (31*t) t).card := by
  let s := (17*t+28)/29
  have hc := width_to_power (show 17*t ≤ 29*s by unfold s;omega)
  have he := trim_tail ht (by unfold s;omega : 29*s ≤ 17*t+28)
  let L : ℕ := 2^(31*t+8)
  let U := (range L).filter (fun i ↦ destination t L i ∈ longDest (31*t+t) s)
  apply sharp_protected_from_card (by omega : 3 ≤ 31*t) (U:=U)
  · intro i hi hy
    exact mem_filter.mpr ⟨mem_range.mpr hi,mem_visited.mpr
      ⟨trim_destination hc hi,(mem_visited.mp hy).2⟩⟩
  have h : U.image (destination t L) ⊆ longDest (31*t+t) s := by
    intro y hy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
    exact (mem_filter.mp hi).2
  have hb := card_le_card h
  rw [card_image_iff.mpr (dest_injective _ _ (by unfold L;positivity)).injOn] at hb
  have hs := long_dest_bound (31*t+t) s
  push_cast at hs
  have hu : (U.card:ℚ) ≤ (2:ℚ)^(31*t+8)/48 := (Nat.cast_le.mpr hb).trans (hs.trans he)
  have : 48 * (U.card:ℚ) ≤ (2:ℚ)^(31*t+8) := by linarith
  exact_mod_cast this

theorem third_growing_32 {t : ℕ} (ht : 230 ≤ t) :
    2^(31*t+8) ≤ 3*(obstructed t (2^(32*t+9))).card := by
  have hk : 2^(31*t+t+9) ≤ (2:ℕ)^(32*t+9) := by rw [show 31*t+t=32*t by omega]
  exact (third_depth_32 ht).trans (Nat.mul_le_mul_left _ (embed_protected hk))

end
end CollatzVisits

end SharpDepth

section SharpShifted

/-
# One-third protected blocks at logarithmic heights 20t+9 and 21t+9

Use the shifted long-arm count from the quant track with the improved
short-arm charge from the suffix track.
-/
namespace CollatzVisits
noncomputable section

theorem third_depth_21 {t : ℕ} (ht : 512 ≤ t) :
    2^(20*t+8) ≤ 3*(protectedIndices (20*t) t).card :=
  sharp_protected_from_card (by omega) (U:=lateIndices (20*t) t)
    (fun _ hi hd ↦ late_mono hi hd) (late_class_21 ht)

theorem third_depth_20 {t : ℕ} (ht : 65536 ≤ t) :
    2^(19*t+8) ≤ 3*(protectedIndices (19*t) t).card :=
  sharp_protected_from_card (by omega) (U:=lateIndices (19*t) t)
    (fun _ hi hd ↦ late_mono hi hd) (late_class_20 ht)

theorem third_growing_21 {t : ℕ} (ht : 512 ≤ t) :
    2^(20*t+8) ≤ 3*(obstructed t (2^(21*t+9))).card := by
  have hk : 2^(20*t+t+9) ≤ (2:ℕ)^(21*t+9) := by rw [show 20*t+t=21*t by omega]
  exact (third_depth_21 ht).trans (Nat.mul_le_mul_left _ (embed_protected hk))

theorem third_growing_20 {t : ℕ} (ht : 65536 ≤ t) :
    2^(19*t+8) ≤ 3*(obstructed t (2^(20*t+9))).card := by
  have hk : 2^(19*t+t+9) ≤ (2:ℕ)^(20*t+9) := by rw [show 19*t+t=20*t by omega]
  exact (third_depth_20 ht).trans (Nat.mul_le_mul_left _ (embed_protected hk))

end
end CollatzVisits

end SharpShifted

section AllWindows

/-
# Arbitrary large intervals of candidate indices

For every sufficiently large L the index interval [L,2L) has at least
11L/32 protected candidates. Adding six disjoint consecutive intervals
then proves an all-initial-segments lower bound.
-/

namespace CollatzVisits
noncomputable section
open Finset
open scoped Classical

lemma extra_contraction {R t : ℕ} (hR : 950 ≤ R) (ht : 50*t ≤ R) :
    7*rate^(R+64+t+9+t) + 1600*rate^(R+64+t)*((R:ℚ)+64+t+9+t)^2 ≤
      (2:ℚ)^(R+64+8)/192 := by
  have hp := rate_pos
  have hr : rate^64 ≤ (2:ℚ)^64/8 := by norm_num [rate]
  have hi : 950 ≤ (R:ℚ) := by exact_mod_cast hR
  have hu : ((R:ℚ)+64+t+9+t)^2 ≤ 2*((R:ℚ)+t+9+t)^2 := by
    nlinarith [show 0 ≤ (t:ℚ) by positivity,sq_nonneg ((R:ℚ)+t+9+t-200)]
  rw [show R+64+t+9+t=64+(R+t+9+t) by omega,show R+64+t=64+(R+t) by omega,
    pow_add rate 64,pow_add rate 64]
  calc
    _ ≤ 2*rate^64 * (7*rate^(R+t+9+t)+1600*rate^(R+t)*((R:ℚ)+t+9+t)^2) := by
      rw [mul_add]
      apply add_le_add
      · have hh : 0 ≤ rate^64 * rate^(R+t+9+t) := by positivity
        linarith
      have hh := mul_le_mul_of_nonneg_left hu
        (by positivity : 0 ≤ 1600 * (rate^64 * rate^(R+t)))
      linarith
    _ ≤ 2 * ((2:ℚ)^64/8) * (2^(R+8)/48) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hr (by norm_num))
        (quantitative_tail_950 hR ht) (by positivity) (by positivity)
    _ = _ := by rw [show R+64+8=64+(R+8) by omega,pow_add 2 64];ring

def mergerWindow (t L : ℕ) : Finset ℕ :=
  (range L).filter fun i ↦ Unmet t (seed t L i)

lemma window_range {R t L i : ℕ} (hi : i < L) (hl : 2^(R+8) < L) (hu : L ≤ 2^(R+9)) :
    2^(R+1+t+7) ≤ seed t L i ∧ seed t L i < 2^(R+1+t+9) ∧
      destination t L i < 2^(R+1+t+9+t) := by
  have hs := seed_succ t L i (by omega)
  have hd := dest_succ t L i (by omega)
  have h1 := Nat.mul_lt_mul_of_pos_left (show 2^(R+8) < L+i by omega)
    (show 0<2^t by positivity)
  have h2 : L+i < 2^(R+10) := by rw [pow_succ 2 (R+9)];omega
  have h3 := Nat.mul_lt_mul_of_pos_left h2 (show 0<2^t by positivity)
  have h4 := (Nat.mul_lt_mul_of_pos_left h2 (show 0<3^t by positivity)).trans_le
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide : 3 ≤ 2^2) t))
  rw [← pow_add,show t+(R+8) = R+1+t+7 by omega] at h1
  rw [← pow_add,show t+(R+10) = R+1+t+9 by omega] at h3
  rw [← pow_mul,← pow_add,show 2*t+(R+10)=R+1+t+9+t by omega] at h4
  omega

lemma window_short {R t L i j m : ℕ} (hi : i < L) (hl : 2^(R+8) < L) (hu : L ≤ 2^(R+9))
    (hm : m < seed t L i) (hj : j < R+1+t) (he : T^[j] m = destination t L i) :
    i ∈ narrowIndices R L t := by
  have h0 : T^[j] m = T^[t] (seed t L i) := by rw [seed_to_dest _ _ _ (by omega)];exact he
  have ho := more_ones (seed_div _ _ _ (by omega)) hm h0
  obtain ⟨u,h,A,hup,hj',hy,hA,ha⟩ := offset_split ho (by rw [he];exact dest_succ t L i (by omega) :
    T^[j] m + 1 = 3^t * (L+i))
  have hz : T^[u] m + A = 2^h * (seed t L i+1) := by
    rw [seed_succ _ _ _ (by omega),← mul_assoc,← pow_add,add_comm h t]
    exact hy
  have hc := upper_gap hm (by omega : u ≤ R+1+t) (window_range (t:=t) hi hl hu).1 hz hA
  rcases ha with ⟨rfl,rfl⟩|⟨h2,z,hz',rfl⟩
  · apply mem_union_left
    refine mem_filter.mpr ⟨mem_range.mpr hi,m,u,hup,by omega,?_,?_⟩
    · simpa only [pow_zero,one_mul,add_zero] using hy
    simpa only [zero_add] using hc
  apply mem_union_right
  refine mem_biUnion.mpr ⟨h,mem_Ico.mpr ⟨h2,by omega⟩,mem_biUnion.mpr
    ⟨z,hz',mem_filter.mpr ⟨mem_range.mpr hi,m,u,by omega,?_,?_⟩⟩⟩
  · simpa only [pow_zero,one_mul] using hy
  simpa only [zero_add] using hc

lemma window_count {R t L : ℕ} (hl : 2^(R+8) < L) (hu : L ≤ 2^(R+9)) :
    L ≤ (mergerWindow t L).card + (narrowIndices R L t).card + (longDest (R+1+t) t).card := by
  have h : ((range L \ mergerWindow t L) \ narrowIndices R L t).image (destination t L) ⊆
      longDest (R+1+t) t := by
    intro y hy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
    obtain ⟨hi,hshort⟩ := mem_sdiff.mp hi
    obtain ⟨hi,hbad⟩ := mem_sdiff.mp hi
    have hb : ¬Unmet t (seed t L i) := fun h ↦ hbad (mem_filter.mpr ⟨hi,h⟩)
    unfold Unmet at hb
    push Not at hb
    obtain ⟨m,hm,j,he⟩ := hb
    rw [seed_to_dest t _ _ (Nat.zero_lt_of_lt hl)] at he
    obtain ⟨b,k,hb,he,hrest⟩ := last_merge hm he
    have hk : R+1+t ≤ k :=
      le_of_not_gt fun hh ↦ hshort (window_short (mem_range.mp hi) hl hu hb hh he)
    obtain ⟨hv,hu',hd⟩ := window_range (t:=t) (mem_range.mp hi) hl hu
    have hm' : b ∈ longRoots (R+1+t) :=
      mem_filter.mpr ⟨mem_range.mpr (hb.trans hu'),hv.trans (hrest _ (by omega) hk)⟩
    exact mem_visited.mpr ⟨hd,b,hm',k,he⟩
  have hb := card_le_card h
  rw [card_image_iff.mpr (dest_injective t L (Nat.zero_lt_of_lt hl)).injOn] at hb
  have h1 : (range L).card ≤ (range L \ mergerWindow t L).card + (mergerWindow t L).card :=
    card_le_card_sdiff_add_card
  have h2 : (range L \ mergerWindow t L).card ≤ ((range L \ mergerWindow t L) \ narrowIndices R L t).card
      + (narrowIndices R L t).card := card_le_card_sdiff_add_card
  rw [card_range] at h1
  omega

theorem window_bound {t L : ℕ} (hL : 2^(max 950 (50*t)+71) < L) :
    11 * L ≤ 32 * (mergerWindow t L).card := by
  have hh : 0 < 2^(max 950 (50*t)+71) := by positivity
  have hlog := Nat.le_log_of_pow_le (by decide : 1 < 2)
    (by omega : 2^(max 950 (50*t)+71) ≤ L-1)
  let R := Nat.log 2 (L-1) - 8
  have hR : max 950 (50*t) + 63 ≤ R := by unfold R;omega
  have hK : Nat.log 2 (L-1) = R+8 := by unfold R;omega
  have hll := Nat.pow_log_le_self 2 (by omega : L-1 ≠ 0)
  have huu := Nat.lt_pow_succ_log_self (by decide : 1<2) (L-1)
  rw [hK] at hll huu
  change L-1 < 2^(R+9) at huu
  have hl : 2^(R+8) < L := by omega
  have hu : L ≤ 2^(R+9) := by omega
  have hb : 256*2^R ≤ L := by rw [pow_add,mul_comm] at hl;norm_num at hl;omega
  have h1 := narrow_indices_bound (t:=t) (by omega : 3 ≤ R) hb
  have h2 := long_dest_bound (R+1+t) t
  have h3 : (L:ℚ) ≤ (mergerWindow t L).card + ((narrowIndices R L t).card:ℚ) +
      (longDest (R+1+t) t).card := by exact_mod_cast window_count hl hu
  have ht := extra_contraction (by omega : 950 ≤ R-63) (by omega : 50*t ≤ R-63)
  rw [show R-63+64 = R+1 by omega,show R+1+8 = R+8+1 by omega,pow_succ 2 (R+8)] at ht
  have hs : ((R-63:ℕ):ℚ) + 64 = (R:ℚ)+1 := by
    exact_mod_cast (show R-63+64=R+1 by omega)
  rw [hs] at ht
  push_cast at h2
  have hg : (2:ℚ)^(R+8) < L := by exact_mod_cast hl
  have : 11*(L:ℚ) ≤ 32*(mergerWindow t L).card := by linarith
  exact_mod_cast this

end
end CollatzVisits

end AllWindows

section DensityThree

/-
# Counting six disjoint windows of candidate starts

The windows can follow an arbitrary cutoff N. This avoids rounding
N to a power of two and losing the contributions of earlier windows.
-/

namespace CollatzVisits
noncomputable section
open Finset
open scoped Classical

def availableIndices (t N : ℕ) :=
  (range N).filter (fun i ↦ 1 < 2^t*i-1 ∧ Unmet t (2^t*i-1))

def WindowBound (t k : ℕ) := ∀ {L : ℕ}, 2^k < L → 11*L ≤ 32*(mergerWindow t L).card

lemma available_grow {H t k : ℕ} (hk : 10 ≤ k) (hw : WindowBound t k)
    (hh : 2^k < H/2) :
    11*(H/2) + 32*(availableIndices t (H/2)).card ≤ 32*(availableIndices t H).card := by
  let L := H/2
  let W := (mergerWindow t L).image (L+·)
  let V := availableIndices t L
  have hd : Disjoint V W := by
    apply disjoint_left.mpr
    intro i hi hi'
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi'
    have := mem_range.mp (mem_filter.mp hi).1
    omega
  have sub : V ∪ W ⊆ availableIndices t H := by
    intro i hi
    rcases mem_union.mp hi with h|h
    · obtain ⟨hi,hx⟩ := mem_filter.mp h
      have := mem_range.mp hi
      exact mem_filter.mpr ⟨mem_range.mpr (by unfold L at *;omega),hx⟩
    obtain ⟨j,hj,rfl⟩ := mem_image.mp h
    obtain ⟨hj,hx⟩ := mem_filter.mp hj
    have hv := mem_range.mp hj
    have hg : 2^2 ≤ (2:ℕ)^k :=
      Nat.pow_le_pow_right (by decide) (by omega)
    have hp : L+j ≤ 2^t*(L+j) := Nat.le_mul_of_pos_left _ (by positivity)
    exact mem_filter.mpr ⟨mem_range.mpr (by unfold L at *;omega),by unfold L at *;omega,hx⟩
  have hb := card_le_card sub
  rw [card_union_of_disjoint hd] at hb
  have hinj : Function.Injective (L+·) := fun _ _ e ↦ Nat.add_left_cancel e
  unfold W V L at hb
  rw [card_image_iff.mpr hinj.injOn] at hb
  have hv := hw hh
  omega

lemma available_lower {H t k : ℕ} (hk : 10 ≤ k) (hw : WindowBound t k)
    (hh : 128*2^k ≤ H) :
    H+1 ≤ 3*(availableIndices t H).card := by
  have hp : 2^10 ≤ (2:ℕ)^k :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have h1 := available_grow (H:=H) (t:=t) hk hw (by omega)
  have h2 := available_grow (H:=H/2) (t:=t) hk hw (by omega)
  have h3 := available_grow (H:=H/2/2) (t:=t) hk hw (by omega)
  have h4 := available_grow (H:=H/2/2/2) (t:=t) hk hw (by omega)
  have h5 := available_grow (H:=H/2/2/2/2) (t:=t) hk hw (by omega)
  have h6 := available_grow (H:=H/2/2/2/2/2) (t:=t) hk hw (by omega)
  omega

lemma available_embed (t N : ℕ) :
    (availableIndices t (N/2^t)).card ≤ (obstructed t N).card := by
  let S := availableIndices t (N/2^t)
  let f (i : ℕ) := 2^t*i - 1
  have hinj : Set.InjOn f ↑S := by
    intro i hi j hj he
    have := (mem_filter.mp hi).2.1
    have := (mem_filter.mp hj).2.1
    unfold f at he
    exact Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2^t) (by omega)
  have hsub : S.image f ⊆ obstructed t N := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨hi,hx,hu⟩ := mem_filter.mp hi
    have hb := Nat.mul_lt_mul_of_pos_left (mem_range.mp hi) (by positivity : 0<2^t)
    have hc := Nat.mul_div_le N (2^t)
    have hd : 2^t ∣ f i+1 := by
      rw [show f i+1 = 2^t*i by unfold f;omega]
      exact dvd_mul_right _ _
    exact mem_filter.mpr ⟨mem_range.mpr (by unfold f;omega),hx,
      fun m hm p hp q ↦ hu.ordinary hd hm hp q⟩
  have := card_le_card hsub
  rw [card_image_iff.mpr hinj] at this
  exact this

theorem density_from_windows {t N k : ℕ} (hk : 10 ≤ k) (hw : WindowBound t k)
    (hN : 2^(k+t+7) ≤ N) :
    N ≤ 3*2^t*(obstructed t N).card := by
  have hp : 0 < 2^t := by positivity
  have hh : 128*2^k ≤ N/2^t := by
    rw [Nat.le_div_iff_mul_le hp]
    rw [show k+t+7 = 7+k+t by omega,
      pow_add 2 _ t,pow_add 2 7,show (2:ℕ)^7=128 by decide] at hN
    exact hN
  have hb := (available_lower hk hw hh).trans (Nat.mul_le_mul_left _ (available_embed t N))
  have hl : N ≤ 2^t*(N/2^t+1) := by
    have hv := Nat.mod_add_div N (2^t)
    have hs := Nat.mod_lt N hp
    rw [mul_add,mul_one];omega
  exact hl.trans ((Nat.mul_le_mul_left (2^t) hb).trans (by ring_nf;exact le_rfl))

/-- For each fixed t, at least a 1/(3·2^t) fraction of all natural
starts below N exclude every smaller merger through their first 2t
ordinary departures, once N passes the displayed threshold. -/
theorem density_three {t N : ℕ} (hN : 2^(max 950 (50*t)+t+78) ≤ N) :
    N ≤ 3*2^t*(obstructed t N).card := by
  apply density_from_windows (k:=max 950 (50*t)+71) (by omega)
    (fun hh ↦ window_bound hh)
  rwa [show max 950 (50*t)+71+t+7=max 950 (50*t)+t+78 by omega]


end
end CollatzVisits

end DensityThree
