import Backward

/-! Long paths in arithmetic progressions after advancing their destination points. -/

section Trimmed

/-
# Smaller power of two covering the possible destinations

The target band grows like 3^t. Estimating 3^29 by 2^46 lets us work
with R=31t when counting starts whose first 2t ordinary iterates are
unattainable from smaller starts, even allowing those starts unlimited time.
-/

open Finset
namespace CollatzVisits
noncomputable section

lemma width_to_power {t s : ℕ} (h : 17*t ≤ 29*s) : 3^t ≤ 2^(t+s) := by
  apply (Nat.pow_le_pow_iff_left (by decide : 29 ≠ 0)).mp
  rw [← pow_mul,← pow_mul,mul_comm t,pow_mul]
  apply (Nat.pow_le_pow_left (by decide +kernel : 3^29 ≤ 2^46) t).trans
  rw [← pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by omega)

private lemma rate_comparison :
    rate^945 ≤ (97/100:ℚ)^29 * 2^899 := by
  rw [show 945 = 35*27 by decide,show 899 = 31*29 by decide,pow_mul,pow_mul]
  norm_num [rate]

private lemma first_contraction {t s : ℕ} (h : 29*s ≤ 17*t+28) :
    rate^(32*t+s) ≤ 2 * (97/100)^t * 2^(31*t) := by
  have hp := rate_pos
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 29 ≠ 0)).mp
  rw [← pow_mul]
  calc
    _ ≤ rate^(28+945*t) := pow_le_pow_right₀ (by norm_num [rate]) (by omega)
    _ = rate^28 * (rate^945)^t := by rw [pow_add,pow_mul]
    _ ≤ (2:ℚ)^29 * ((97/100)^29 * 2^899)^t :=
      mul_le_mul (by norm_num [rate]) (pow_le_pow_left₀ (by positivity) rate_comparison _)
        (by positivity) (by positivity)
    _ = _ := by
      rw [mul_pow _ _ t,← pow_mul (97/100:ℚ),← pow_mul 2 899,
        mul_pow _ _ 29, mul_pow _ _ 29,← pow_mul (97/100:ℚ),← pow_mul 2 (31*t),
        mul_assoc,show 899*t = 31*t*29 by omega, mul_comm 29 t]

private lemma second_contraction (t : ℕ) :
    rate^(32*t) ≤ (2/3:ℚ)^t * 2^(31*t) := by
  have hp := rate_pos
  rw [pow_mul, pow_mul 2 31, ← mul_pow]
  exact pow_le_pow_left₀ (by positivity) (by norm_num [rate]) t

private lemma trim_envelope {t : ℕ} (ht : 230 ≤ t) :
    14*rate^9 * (97/100)^t + 1600*(2/3)^t * (33*(t:ℚ)+9)^2 ≤ (2:ℚ)^8/48 := by
  induction t, ht using Nat.le_induction with
  | base =>
    rw [show 230=23*10 by decide,pow_mul (97/100:ℚ),pow_mul (2/3:ℚ)]
    norm_num [rate]
  | succ t ht ih =>
    have hp := rate_pos
    have hi : (230:ℚ) ≤ t := by exact_mod_cast ht
    have hq : 2/3*(33*((t:ℚ)+1)+9)^2 ≤ (33*(t:ℚ)+9)^2 := by
      nlinarith [sq_nonneg ((t:ℚ)-230)]
    rw [pow_succ (97/100:ℚ),pow_succ (2/3:ℚ),Nat.cast_succ]
    apply le_trans _ ih
    apply add_le_add
    · apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact mul_le_of_le_one_right (by positivity) (by norm_num)
    rw [← mul_assoc 1600, mul_assoc _ (2/3)]
    exact mul_le_mul_of_nonneg_left hq (by positivity)

lemma trim_tail {t s : ℕ} (ht : 230 ≤ t) (hs : 29*s ≤ 17*t+28) :
    7*rate^(31*t+t+9+s) + 1600*rate^(31*t+t)*((31:ℚ)*t+t+9+s)^2 ≤
      (2:ℚ)^(31*t+8)/48 := by
  have hp := rate_pos
  have h₁ := first_contraction hs
  have h₂ := second_contraction t
  have h₃ : (31:ℚ)*t+t+9+s ≤ 33*t+9 := by
    exact_mod_cast (show 31*t+t+9+s ≤ 33*t+9 by omega)
  rw [show 31*t+t+9+s=9+(32*t+s) by omega, pow_add rate 9,show 31*t+t=32*t by omega]
  calc
    _ ≤ 7*(rate^9*(2 * (97/100)^t * 2^(31*t))) +
        1600*((2/3)^t * 2^(31*t)) * (33*(t:ℚ)+9)^2 := by
      apply add_le_add
      · exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₁ (by positivity)) (by positivity)
      exact mul_le_mul (mul_le_mul_of_nonneg_left h₂ (by positivity))
        (pow_le_pow_left₀ (by positivity) h₃ _) (by positivity) (by positivity)
    _ = (14*rate^9 * (97/100)^t + 1600*(2/3)^t * (33*(t:ℚ)+9)^2) * 2^(31*t) := by ring
    _ ≤ (2:ℚ)^8/48 * 2^(31*t) := mul_le_mul_of_nonneg_right (trim_envelope ht) (by positivity)
    _ = _ := by rw [pow_add];ring

lemma trim_destination {t R s i : ℕ} (hc : 3^t ≤ 2^(t+s))
    (hi : i < 2^(R+8)) : destination t (2^(R+8)) i < 2^(R+t+9+s) := by
  have hh := Nat.mul_lt_mul_of_pos_left (show 2^(R+8)+i < 2^(R+8)*2 by omega)
    (show 0 < 3^t by positivity)
  have hu := hh.trans_le (Nat.mul_le_mul_right _ hc)
  rw [←pow_succ,←pow_add,show t+s+(R+8+1)=R+t+9+s by omega] at hu
  unfold destination
  omega

lemma trim_count {R t s : ℕ} (hR : 1 ≤ R) (hc : 3^t ≤ 2^(t+s)) :
    2^(R+8) ≤ (protectedIndices R t).card +
      (shortIndices R (2^(R+8)) t).card + (longDest (R+t) s).card := by
  let L : ℕ := 2^(R+8)
  let P := protectedIndices R t
  let S := shortIndices R L t
  have hs : HasSplit := fun ho he ↦ suffix_split ho he
  have sub : ((range L \ P) \ S).image (destination t L) ⊆ longDest (R+t) s := by
    intro y hy
    have hu := image_leftover hs (t:=t) hR hy
    refine mem_visited.mpr ⟨?_,(mem_visited.mp hu).2⟩
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
    exact trim_destination hc (mem_range.mp (mem_sdiff.mp (mem_sdiff.mp hi).1).1)
  have h := card_le_card sub
  rw [card_image_iff.mpr (dest_injective t L (by unfold L;positivity)).injOn] at h
  have h₁ : (range L).card ≤ (range L \ P).card + P.card := card_le_card_sdiff_add_card
  have h₂ : (range L \ P).card ≤ ((range L \ P) \ S).card + S.card := card_le_card_sdiff_add_card
  rw [card_range] at h₁
  change L ≤ P.card + S.card + (longDest (R+t) s).card
  omega

/-- A fixed positive fraction of the initial dyadic progression remains
unmet through time t when the height is of order 2^(32t). -/
theorem protected_depth_32 {t : ℕ} (ht : 230 ≤ t) :
    2^(31*t+8) ≤ 48*(protectedIndices (31*t) t).card := by
  let s := (17*t+28)/29
  have hc := width_to_power (show 17*t ≤ 29*s by unfold s;omega)
  have he := trim_tail ht (by unfold s;omega : 29*s ≤ 17*t+28)
  have hR : 1 ≤ 31*t := by omega
  have hL : 256*2^(31*t) ≤ 2^(31*t+8) := by rw [pow_add,mul_comm];norm_num
  have h₁ := short_indices_bound (t:=t) hR hL
  have h₂ := long_dest_bound (31*t+t) s
  have h₃ : (2:ℚ)^(31*t+8) ≤ (protectedIndices (31*t) t).card +
      ((shortIndices (31*t) (2^(31*t+8)) t).card:ℚ) + (longDest (31*t+t) s).card := by
    exact_mod_cast trim_count hR hc
  push_cast at h₁ h₂
  have : (2:ℚ)^(31*t+8) ≤ 48*(protectedIndices (31*t) t).card := by linarith
  exact_mod_cast this

/-- An unrestricted-depth obstruction on the smaller arm, with ordinary
search depth 2t at logarithmic height 32t+9. -/
theorem growing_depth_32 {t : ℕ} (ht : 230 ≤ t) :
    2^(31*t+8) ≤ 48*(obstructed t (2^(32*t+9))).card := by
  have hk : 2^(31*t+t+9) ≤ (2:ℕ)^(32*t+9) := by rw [show 31*t+t=32*t by omega]
  exact (protected_depth_32 ht).trans (Nat.mul_le_mul_left _ (embed_protected hk))

end
end CollatzVisits

end Trimmed

section ShiftBounds

/-
# Moving the actual destination progression forward

An extra block of 19t shortcut steps normally absorbs the 3^t width of
the target band. We use the exact weighted parity mean on the progression
of odd slope 3^t to control the exceptional destinations.
-/

open Finset
namespace CollatzVisits
noncomputable section

private lemma contraction_small {t : ℕ} (ht : 128 ≤ t) :
    (15/16:ℚ)^t ≤ 1/768 := by
  exact (pow_le_pow_of_le_one (by norm_num : (0:ℚ) ≤ 15/16) (by norm_num) ht).trans
    (by norm_num)

private lemma shift_low_power {t m : ℕ} (ht : 128 ≤ t) (hm : 10*m ≤ 109*t) :
    768*3^(m+t) ≤ 2^(19*t) := by
  have h : (3:ℚ)^(m+t) ≤ (15/16)^t * 2^(19*t) := by
    apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 10 ≠ 0)).mp
    rw [← pow_mul]
    calc
      _ ≤ (3:ℚ)^(119*t) := pow_le_pow_right₀ (by norm_num) (by omega)
      _ = ((3:ℚ)^119)^t := pow_mul _ _ _
      _ ≤ ((15/16)^10*2^190:ℚ)^t :=
        pow_le_pow_left₀ (by positivity) (by norm_num) _
      _ = _ := by
        rw [mul_pow _ _ t,mul_pow _ _ 10,← pow_mul (15/16:ℚ) 10,← pow_mul (15/16:ℚ) t,
          ← pow_mul 2 190,← pow_mul 2 (19*t),mul_comm 10 t,show 190*t=19*t*10 by omega]
  have h' := h.trans (mul_le_mul_of_nonneg_right (contraction_small ht) (by positivity))
  have hh : 768*(3:ℚ)^(m+t) ≤ 2^(19*t) := by linarith
  exact_mod_cast hh

private lemma shift_high_power {t m : ℕ} (ht : 128 ≤ t) (hm : 109*t < 10*m) :
    (19/7:ℚ)^(19*t) ≤ (2^(19*t)/256)*(12/7)^m := by
  have h : (19/7:ℚ)^(19*t) ≤ (15/16)^t * 2^(19*t) * (12/7)^m := by
    apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 10 ≠ 0)).mp
    rw [← pow_mul,show 19*t*10=190*t by omega,pow_mul (19/7:ℚ) 190]
    apply (pow_le_pow_left₀ (by positivity : (0:ℚ) ≤ (19/7)^190)
      (by norm_num : (19/7:ℚ)^190 ≤ (15/16)^10*2^190*(12/7)^109) t).trans
    rw [mul_pow _ _ t,mul_pow _ _ 10,mul_pow _ _ t,mul_pow _ _ 10,
      ← pow_mul (15/16:ℚ) 10,← pow_mul (15/16:ℚ) t,
      ← pow_mul 2 190,← pow_mul 2 (19*t),mul_comm 10 t,show 190*t=19*t*10 by omega]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [← pow_mul,← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  apply h.trans
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have hh := mul_le_mul_of_nonneg_right (contraction_small ht) (by positivity : (0:ℚ) ≤ 2^(19*t))
  linarith [show (0:ℚ) ≤ 2^(19*t) by positivity]

private lemma shift_low {R t i : ℕ} (ht : 128 ≤ t) (hr : 19*t ≤ R)
    (hi : i < 2^(R+8)) (hm : 10*odds (19*t) (destination t (2^(R+8)) i) ≤ 109*t) :
    T^[19*t] (destination t (2^(R+8)) i) < 2^R := by
  let y := destination t (2^(R+8)) i
  have hx : y+1 = 3^t*(2^(R+8)+i) := dest_succ _ _ _ (by positivity)
  have hh : y < 3^t*(2*2^(R+8)) := by
    exact lt_of_lt_of_le (Nat.lt_succ_self _)
      (hx.le.trans (Nat.mul_le_mul_left _ (by omega)))
  have hk : 2^(19*t) ≤ 3^t*2^(R+8) :=
    (Nat.pow_le_pow_right (by decide) (by omega : 19*t ≤ R+8)).trans
      (Nat.le_mul_of_pos_left _ (by positivity))
  have hg : y+2^(19*t) < 3^t*(3*2^(R+8)) := by
    rw [mul_left_comm] at hh ⊢
    omega
  apply Nat.lt_of_mul_lt_mul_left (a:=2^(19*t))
  calc
    _ ≤ 3^odds (19*t) y * (y+2^(19*t)) := upper (19*t) y
    _ < 3^odds (19*t) y * (3^t*(3*2^(R+8))) :=
      Nat.mul_lt_mul_of_pos_left hg (by positivity)
    _ = 768*3^(odds (19*t) y+t) * 2^R := by rw [pow_add,pow_add];ring
    _ ≤ _ := Nat.mul_le_mul_right _ (shift_low_power ht hm)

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

private lemma target_mass {R t : ℕ} (hr : 19*t ≤ R) :
    ∑ i ∈ range (2^(R+8)), w (19*t) (destination t (2^(R+8)) i) =
      (2:ℚ)^(R+8-19*t)*(19/7:ℚ)^(19*t) := by
  let L := 2^(R+8)
  have hm := mass_blocks (19*t) (2^(R+8-19*t)) (3^t) (3^t*L-1) (Odd.pow (by decide))
  rw [← pow_add,Nat.sub_add_cancel (by omega)] at hm
  push_cast at hm
  have hh (i : ℕ) : 3^t*i + (3^t*L-1) = destination t (2^(R+8)) i := by
    have hp : 0 < 3^t*L := by unfold L;positivity
    change _ = 3^t*(L+i)-1
    rw [mul_add]
    omega
  simpa only [hh] using hm

def highIndices (R t : ℕ) :=
  (range (2^(R+8))).filter fun i ↦ 109*t < 10*odds (19*t) (destination t (2^(R+8)) i)

lemma high_indices_bound {R t : ℕ} (ht : 128 ≤ t) (hr : 19*t ≤ R) :
    (highIndices R t).card ≤ 2^R := by
  have hu : ((highIndices R t).card:ℚ) * (19/7)^(19*t) ≤
      2^R * (19/7:ℚ)^(19*t) := by
    calc
      _ = ∑ _ ∈ highIndices R t, (19/7:ℚ)^(19*t) := by simp
      _ ≤ ∑ i ∈ highIndices R t, ((2:ℚ)^(19*t)/256)*w (19*t) (destination t (2^(R+8)) i) :=
        sum_le_sum (fun _ hi ↦ shift_high_power ht (mem_filter.mp hi).2)
      _ ≤ ∑ i ∈ range (2^(R+8)), ((2:ℚ)^(19*t)/256)*w (19*t) (destination t (2^(R+8)) i) :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
          (fun _ _ _ ↦ mul_nonneg (by positivity) (w_nonneg _ _))
      _ = _ := by
        rw [← mul_sum,target_mass hr]
        have h : (2:ℚ)^(19*t)*2^(R+8-19*t) = 2^R*256 := by
          rw [← pow_add,Nat.add_sub_of_le (by omega : 19*t ≤ R+8),pow_add]
          norm_num
        rw [← mul_assoc, div_mul_eq_mul_div,h,mul_div_cancel_right₀ _ (by norm_num)]
  exact_mod_cast le_of_mul_le_mul_right hu (by positivity)

/-- Long-root orbits that encounter a point of the target progression. -/
def lateIndices (R t : ℕ) := (range (2^(R+8))).filter fun i ↦
  destination t (2^(R+8)) i ∈ longDest (R+t) t

lemma late_mono {R t i : ℕ} (hi : i < 2^(R+8))
    (hd : destination t (2^(R+8)) i ∈ longDest (R+t) t) : i ∈ lateIndices R t :=
  mem_filter.mpr ⟨mem_range.mpr hi, hd⟩

private lemma low_late_card {R t : ℕ} (ht : 128 ≤ t) (hr : 19*t ≤ R) :
    (lateIndices R t \ highIndices R t).card ≤
      2^R + (longRoots (R+t)).card * (19*t) := by
  let I := lateIndices R t \ highIndices R t
  let D := destination t (2^(R+8))
  let S := I.image D
  have hs : ∀ y ∈ S, ∃ m ∈ longRoots (R+t), ∃ j : ℕ, T^[j] m = y := by
    intro y hy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
    exact (mem_visited.mp (mem_filter.mp (mem_sdiff.mp hi).1).2).2
  have sub : S.image (T^[19*t]) ⊆ range (2^R) := by
    intro z hz
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
    obtain ⟨hl,hb⟩ := mem_sdiff.mp hi
    have hu := (mem_filter.mp hl).1
    exact mem_range.mpr (shift_low ht hr (mem_range.mp hu)
      (le_of_not_gt (fun he ↦ hb (mem_filter.mpr ⟨hu,he⟩))))
  have h := card_le_card sub
  rw [card_range] at h
  have hh : S.card = I.card := card_image_iff.mpr
    (dest_injective t (2^(R+8)) (by positivity)).injOn
  change I.card ≤ _
  rw [← hh]
  exact (union_loss _ S hs (19*t)).trans (Nat.add_le_add_right h _)

theorem shifted_late_card {R t : ℕ} (ht : 128 ≤ t) (hr : 19*t ≤ R)
    (hl : (longRoots (R+t)).card * (19*t) ≤ 2^R) :
    (lateIndices R t).card ≤ 3 * 2^R := by
  have h : (lateIndices R t).card ≤ (lateIndices R t \ highIndices R t).card +
      (highIndices R t).card := card_le_card_sdiff_add_card
  have h₁ := low_late_card ht hr
  have h₂ := high_indices_bound ht hr
  omega

end
end CollatzVisits

end ShiftBounds

section ShiftLoss

/-
# Exact control on the number of collisions after a common time shift

The long roots cost 19t possible lost states each. At height 19t+8 or
20t+8 we absorb this loss into a 1/256 fraction of the index interval.
-/

namespace CollatzVisits

private lemma linear_contraction {M t : ℕ} {c : ℚ} (hc : 0 ≤ c) (hc' : c ≤ 1)
    (hM : ((M:ℚ)+1)*c ≤ M) (hbase : 1600*(19*(M:ℚ))*c^M ≤ 1) (ht : M ≤ t) :
    1600*(19*(t:ℚ))*c^t ≤ 1 := by
  induction t, ht using Nat.le_induction with
  | base => exact hbase
  | succ n hn ih =>
    have hh : ((n:ℚ)+1)*c ≤ n := by
      have hi : (M:ℚ) ≤ n := by exact_mod_cast hn
      linarith [mul_nonneg (sub_nonneg.mpr hi) (sub_nonneg.mpr hc')]
    rw [Nat.cast_succ,pow_succ]
    calc
      _ = 1600*(19*(((n:ℚ)+1)*c))*c^n := by ring
      _ ≤ 1600*(19*(n:ℚ))*c^n :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hh (by norm_num)) (by norm_num)) (by positivity)
      _ ≤ 1 := ih

private lemma few_roots {u t : ℕ} {c : ℚ} (hr : rate^(u+1) ≤ c*2^u)
    (hs : 1600*(19*(t:ℚ))*c^t ≤ 1) :
    (longRoots (u*t+t)).card * (19*t) ≤ 2^(u*t) := by
  have hp := rate_pos
  have h : ((longRoots (u*t+t)).card:ℚ) * (19*t) ≤ 2^(u*t) := by
    apply (mul_le_mul_of_nonneg_right (roots_size (u*t+t))
      (by positivity : 0 ≤ 19*(t:ℚ))).trans
    rw [show u*t+t=(u+1)*t by ring,pow_mul rate]
    calc
      _ ≤ 1600*(c*2^u)^t*(19*(t:ℚ)) := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by positivity) hr _) (by norm_num)) (by positivity)
      _ = (1600*(19*(t:ℚ))*c^t)*2^(u*t) := by rw [mul_pow,pow_mul];ring
      _ ≤ _ := mul_le_of_le_one_left (by positivity) hs
  exact_mod_cast h

private lemma base_21 : 1600*(19*(512:ℚ))*(29/30)^512 ≤ 1 := by
  have h₁ : (29/30:ℚ)^32 ≤ 17/50 := by norm_num
  have h₂ : (29/30:ℚ)^512 ≤ (17/50)^16 := by
    rw [show (512:ℕ) = 32*16 by decide,pow_mul]
    exact pow_le_pow_left₀ (by positivity) h₁ _
  exact (mul_le_mul_of_nonneg_left h₂ (by norm_num : 0 ≤ 1600*(19*(512:ℚ)))).trans (by norm_num)

private lemma base_20 : 1600*(19*(65536:ℚ))*(1999/2000)^65536 ≤ 1 := by
  have h₁ : (1999/2000:ℚ)^128 ≤ 47/50 := by norm_num
  have h₂ : (1999/2000:ℚ)^(128*16) ≤ 3/8 := by
    rw [pow_mul]
    exact (pow_le_pow_left₀ (by positivity) h₁ 16).trans (by norm_num)
  have h₃ : (1999/2000:ℚ)^65536 ≤ (3/8)^32 := by
    rw [show (65536:ℕ) = 128*16*32 by decide,pow_mul]
    exact pow_le_pow_left₀ (by positivity) h₂ _
  exact (mul_le_mul_of_nonneg_left h₃ (by norm_num : 0 ≤ 1600*(19*(65536:ℚ)))).trans (by norm_num)

lemma few_roots_21 {t : ℕ} (ht : 512 ≤ t) :
    (longRoots (20*t+t)).card * (19*t) ≤ 2^(20*t) :=
  few_roots (c:=29/30) (by norm_num [rate])
    (linear_contraction (by norm_num) (by norm_num) (by norm_num) base_21 ht)

lemma few_roots_20 {t : ℕ} (ht : 65536 ≤ t) :
    (longRoots (19*t+t)).card * (19*t) ≤ 2^(19*t) :=
  few_roots (c:=1999/2000) (by norm_num [rate])
    (linear_contraction (by norm_num) (by norm_num) (by norm_num) base_20 ht)

end CollatzVisits

end ShiftLoss

section Shifted

/-
# Positive fractions protected up to logarithmic ordinary time

The visit estimate is applied after moving only the possible destinations
along the progression. The smaller starting value has no time limit.
-/

open Finset
namespace CollatzVisits
noncomputable section

theorem late_class_21 {t : ℕ} (ht : 512 ≤ t) :
    48*(lateIndices (20*t) t).card ≤ 2^(20*t+8) := by
  have hh := shifted_late_card (by omega : 128 ≤ t) (by omega : 19*t ≤ 20*t) (few_roots_21 ht)
  rw [pow_add]
  norm_num
  omega

theorem late_class_20 {t : ℕ} (ht : 65536 ≤ t) :
    48*(lateIndices (19*t) t).card ≤ 2^(19*t+8) := by
  have hh := shifted_late_card (by omega : 128 ≤ t) (le_refl _) (few_roots_20 ht)
  rw [pow_add]
  norm_num
  omega

private lemma shifted_cover {R t : ℕ} (hR : 1 ≤ R) :
    2^(R+8) ≤ (protectedIndices R t).card +
      (shortIndices R (2^(R+8)) t).card + (lateIndices R t).card := by
  let L : ℕ := 2^(R+8)
  let P := protectedIndices R t
  let S := shortIndices R L t
  have hs : HasSplit := fun ho he ↦ suffix_split ho he
  have sub : (range L \ P) \ S ⊆ lateIndices R t := by
    intro i hi
    exact late_mono (mem_range.mp (mem_sdiff.mp (mem_sdiff.mp hi).1).1)
      (image_leftover hs (t:=t) hR (mem_image_of_mem _ hi))
  have h := card_le_card sub
  have h₁ : (range L).card ≤ (range L \ P).card + P.card := card_le_card_sdiff_add_card
  have h₂ : (range L \ P).card ≤ ((range L \ P) \ S).card + S.card := card_le_card_sdiff_add_card
  rw [card_range] at h₁
  change L ≤ P.card + S.card + (lateIndices R t).card
  omega

theorem shifted_protected {R t : ℕ} (hR : 1 ≤ R)
    (hl : 48*(lateIndices R t).card ≤ 2^(R+8)) :
    2^(R+8) ≤ 48*(protectedIndices R t).card := by
  have hL : 256*2^R ≤ 2^(R+8) := by rw [pow_add,mul_comm];norm_num
  have h₁ := short_indices_bound (t:=t) hR hL
  have h₂ : (48:ℚ)*(lateIndices R t).card ≤ 2^(R+8) := by exact_mod_cast hl
  have h₃ : (2:ℚ)^(R+8) ≤ (protectedIndices R t).card +
      ((shortIndices R (2^(R+8)) t).card:ℚ) + (lateIndices R t).card := by
    exact_mod_cast shifted_cover hR
  push_cast at h₁
  have : (2:ℚ)^(R+8) ≤ 48*(protectedIndices R t).card := by linarith
  exact_mod_cast this

theorem growing_depth_21 {t : ℕ} (ht : 512 ≤ t) :
    2^(20*t+8) ≤ 48*(obstructed t (2^(21*t+9))).card := by
  have hk : 2^(20*t+t+9) ≤ (2:ℕ)^(21*t+9) := by rw [show 20*t+t=21*t by omega]
  exact (shifted_protected (by omega) (late_class_21 ht)).trans
    (Nat.mul_le_mul_left _ (embed_protected hk))

theorem growing_depth_20 {t : ℕ} (ht : 65536 ≤ t) :
    2^(19*t+8) ≤ 48*(obstructed t (2^(20*t+9))).card := by
  have hk : 2^(19*t+t+9) ≤ (2:ℕ)^(20*t+9) := by rw [show 19*t+t=20*t by omega]
  exact (shifted_protected (by omega) (late_class_20 ht)).trans
    (Nat.mul_le_mul_left _ (embed_protected hk))

end
end CollatzVisits

end Shifted

section Scaled

/-
# A common estimate at every height beyond the 20t+553 threshold

The fixed 544 extra bits pay for the maximum over t of the linear
collision cost times its contraction. The final nine bits account
for the size of a shell of starts. The same estimate permits 28
extra units in the shift to absorb losses even at small t.
-/

namespace CollatzVisits

private lemma scaled_linear (t : ℕ) : ((t:ℚ)+28)*(1999/2000)^t ≤ 2000 := by
  suffices h : ((t:ℚ)+2000)*(1999/2000)^t ≤ 2000 by
    linarith [show (0:ℚ) ≤ (1999/2000)^t by positivity]
  induction t with
  | zero => norm_num
  | succ n ih =>
    rw [Nat.cast_succ,pow_succ]
    linarith [show (0:ℚ) ≤ n*(1999/2000:ℚ)^n by positivity]

private lemma fixed_loss {d : ℕ} (hd : 544 ≤ d) :
    60800000*(85/88:ℚ)^d ≤ 1 := by
  have h₁ := pow_le_pow_of_le_one (by positivity : (0:ℚ) ≤ 85/88) (by norm_num) hd
  rw [show (544:ℕ) = 32*17 by decide,pow_mul] at h₁
  have h₂ := h₁.trans (pow_le_pow_left₀ (by positivity)
    (by norm_num : (85/88:ℚ)^32 ≤ 1/3) _)
  exact (mul_le_mul_of_nonneg_left h₂ (by norm_num : (0:ℚ) ≤ 60800000)).trans (by norm_num)

private lemma scaled_power {R t : ℕ} (hR : 19*t+544 ≤ R) :
    1600*rate^(R+t)*(19*((t:ℚ)+28)) ≤ 2^R := by
  let d := R-19*t
  have hd : 544 ≤ d := by unfold d;omega
  have hh : 19*t+d = R := by unfold d;omega
  have hp := rate_pos
  have hr : rate^20 ≤ (1999/2000)*2^19 := by norm_num [rate]
  have hq : rate^d = (85/88:ℚ)^d*2^d := by rw [← mul_pow];norm_num [rate]
  have hc : 1600*19*(((t:ℚ)+28)*(1999/2000)^t)*(85/88)^d ≤ 1 := by
    apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (scaled_linear t) (by norm_num : (0:ℚ) ≤ 1600*19)) (by positivity : (0:ℚ) ≤ (85/88)^d)).trans
    norm_num
    exact fixed_loss hd
  rw [show R+t=20*t+d by omega,pow_add,pow_mul rate,hq]
  calc
    _ ≤ 1600*(((1999/2000)*2^19)^t*((85/88:ℚ)^d*2^d))*(19*((t:ℚ)+28)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hr _)
          (by positivity)) (by positivity)) (by positivity)
    _ = (1600*19*(((t:ℚ)+28)*(1999/2000)^t)*(85/88)^d)*2^R := by
      rw [mul_pow,← hh,pow_add,pow_mul 2]
      ring
    _ ≤ _ := mul_le_of_le_one_left (by positivity) hc

lemma scaled_roots_padded {R t : ℕ} (hR : 19*t+544 ≤ R) :
    (longRoots (R+t)).card*(19*(t+28)) ≤ 2^R := by
  have h := (mul_le_mul_of_nonneg_right (roots_size (R+t))
    (by positivity : 0 ≤ 19*((t:ℚ)+28))).trans (scaled_power hR)
  exact_mod_cast h

lemma scaled_roots {R t : ℕ} (hR : 19*t+544 ≤ R) :
    (longRoots (R+t)).card*(19*t) ≤ 2^R :=
  (Nat.mul_le_mul_left _ (by omega : 19*t ≤ 19*(t+28))).trans (scaled_roots_padded hR)

lemma late_near_20 {R t : ℕ} (ht : 128 ≤ t) (hR : 19*t+544 ≤ R) :
    48*(lateIndices R t).card ≤ 2^(R+8) := by
  have h := shifted_late_card ht (by omega) (scaled_roots hR)
  rw [pow_add]
  norm_num
  omega

theorem obstructed_from_lower {t N D : ℕ} (hN : 2^(t+9) ≤ N)
    (hl : ∀ R : ℕ, Nat.log 2 N = R+t+9 → 2^(R+8) ≤ D*(protectedIndices R t).card) :
    N ≤ 4*D*2^t*(obstructed t N).card := by
  let R := Nat.log 2 N - t - 9
  have hlog := Nat.le_log_of_pow_le (by decide) hN
  have hK : Nat.log 2 N = R+t+9 := by unfold R;omega
  have hpos : 0 < N := lt_of_lt_of_le (by positivity) hN
  have hu := Nat.pow_log_le_self 2 hpos.ne'
  have hh := Nat.lt_pow_succ_log_self (by decide : 1 < 2) N
  rw [hK] at hh hu
  have hc := (hl R hK).trans (Nat.mul_le_mul_left _ (embed_protected hu))
  calc
    _ ≤ 2^((R+t+9).succ) := hh.le
    _ = 4*2^t*2^(R+8) := by
      rw [show (R+t+9).succ = 2+t+(R+8) by omega,pow_add,pow_add 2 2,show (2:ℕ)^2 = 4 by decide]
    _ ≤ 4*2^t*(D*(obstructed t N).card) := Nat.mul_le_mul_left _ hc
    _ = _ := by ring

/-- From a threshold of 20t+553 bits onwards, at least one in
192·2^t starts resists merger in the first 2t ordinary states. -/
theorem merger_scaled {t N : ℕ} (ht : 128 ≤ t) (hN : 2^(20*t+553) ≤ N) :
    N ≤ 192*2^t*(obstructed t N).card := by
  have hlog := Nat.le_log_of_pow_le (by decide) hN
  have hN' : 2^(t+9) ≤ N := (Nat.pow_le_pow_right (by decide) (by omega)).trans hN
  apply obstructed_from_lower (D:=48) hN'
  intro R hR
  exact shifted_protected (by omega) (late_near_20 ht (by omega))

end CollatzVisits

end Scaled
