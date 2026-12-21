import Sparse
import MergeBarrier

/-! An unrestricted backward reachability bound from sparse visits and an inverse stopping rule. -/

section LongArms

/-
# Sparse visits for a union of finitely many Collatz trajectories

This controls all possible destinations of arbitrarily long successful
mergers by a power-saving upper bound. No assumption on maximal trajectory
length or height is required.
-/
open CollatzConjecture Finset
namespace CollatzVisits
noncomputable section

def tails (R : Finset ℕ) (N : ℕ) :=
  R.biUnion fun m ↦ (range N).image fun j ↦ T^[j] m

lemma mem_tails {R : Finset ℕ} {N y : ℕ} :
    y ∈ tails R N ↔ ∃ m ∈ R, ∃ j < N, T^[j] m = y := by
  simp [tails]

lemma tails_size (R : Finset ℕ) (N : ℕ) : (tails R N).card ≤ R.card * N := by
  calc
    _ ≤ ∑ m ∈ R, ((range N).image (fun j ↦ T^[j] m)).card := card_biUnion_le
    _ ≤ ∑ _ ∈ R, N := sum_le_sum (fun _ _ ↦ card_image_le.trans (card_range N).le)
    _ = _ := by simp

lemma tails_loss (R : Finset ℕ) (N d : ℕ) :
    (tails R N).card ≤ ((tails R N).image (T^[d])).card + R.card*d := by
  have sub : tails R N ⊆ (tails R N).image (T^[d]) ∪ tails R d := by
    intro y hy
    obtain ⟨m,hm,j,hj,rfl⟩ := mem_tails.mp hy
    rcases lt_or_ge j d with he|he
    · exact mem_union_right _ (mem_tails.mpr ⟨m,hm,j,he,rfl⟩)
    obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le he
    exact mem_union_left _ (mem_image.mpr ⟨T^[u] m,mem_tails.mpr
      ⟨m,hm,u,by omega,rfl⟩,(Function.iterate_add_apply T d u m).symm⟩)
  exact (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left (tails_size R d) _))

/-- Simultaneously advancing all points of a union of r orbits by d
steps loses at most r·d distinct values. This includes any mergers
between different orbits as well as repeated states inside an orbit. -/
lemma union_loss (R S : Finset ℕ) (hs : ∀ y ∈ S, ∃ m ∈ R, ∃ j : ℕ, T^[j] m = y)
    (d : ℕ) : S.card ≤ (S.image (T^[d])).card + R.card*d := by
  classical
  let hit (y : ℕ) := sInf {j : ℕ | ∃ m ∈ R, T^[j] m = y}
  let N := S.sup hit + 1
  have sub : S ⊆ tails R N := by
    intro y hy
    obtain ⟨m,hm,j,hj⟩ := hs y hy
    have he : ∃ a ∈ R, T^[hit y] a = y :=
      Nat.sInf_mem (s:={j : ℕ | ∃ m ∈ R, T^[j] m = y}) ⟨j,m,hm,hj⟩
    obtain ⟨a,ha,ha'⟩ := he
    exact mem_tails.mpr ⟨a,ha,hit y,Nat.lt_succ_of_le (le_sup hy),ha'⟩
  have sup : (tails R N).image (T^[d]) ⊆ S.image (T^[d]) ∪
      ((tails R N) \ S).image (T^[d]) := by
    rw [← image_union,union_sdiff_of_subset sub]
  have hm := (card_le_card sup).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left (card_image_le (f:=T^[d]) (s:=tails R N \ S)) _))
  have h := tails_loss R N d
  have := card_sdiff_add_card_eq_card sub
  omega

open scoped Classical in
def visited (R : Finset ℕ) (B : ℕ) :=
  (range B).filter fun y ↦ ∃ m ∈ R, ∃ j : ℕ, T^[j] m = y

lemma mem_visited {R : Finset ℕ} {B y : ℕ} :
    y ∈ visited R B ↔ y < B ∧ ∃ m ∈ R, ∃ j : ℕ, T^[j] m = y := by
  simp [visited]

lemma visited_step (R : Finset ℕ) (k : ℕ) :
    (visited R (2^(k+1))).card ≤ (visited R (2^k)).card + R.card*(k+1) +
      (exceptions k).card := by
  let S := visited R (2^(k+1)) \ exceptions k
  have hs (y : ℕ) (hy : y ∈ S) : ∃ m ∈ R, ∃ j : ℕ, T^[j] m = y :=
    (mem_visited.mp (mem_sdiff.mp hy).1).2
  have sub : S.image (T^[k+1]) ⊆ visited R (2^k) := by
    intro y hy
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hy
    obtain ⟨m,hm,j,hj⟩ := hs _ ha
    refine mem_visited.mpr ⟨lt_of_not_ge (fun h ↦ (mem_sdiff.mp ha).2 ?_),
      ⟨m,hm,k+1+j,by rw [Function.iterate_add_apply,hj]⟩⟩
    exact mem_filter.mpr ⟨mem_range.mpr (mem_visited.mp (mem_sdiff.mp ha).1).1,h⟩
  apply card_le_card_sdiff_add_card.trans
  exact Nat.add_le_add_right ((union_loss R S hs _).trans
    (Nat.add_le_add_right (card_le_card sub) _)) _

theorem visited_bound (R : Finset ℕ) (k : ℕ) :
    ((visited R (2^k)).card:ℚ) ≤ 7*rate^k + R.card*(k:ℚ)^2 := by
  induction k with
  | zero =>
    have h := card_le_card (show visited R (2^0) ⊆ range (2^0) from
      fun _ hy ↦ mem_range.mpr (mem_visited.mp hy).1)
    simp at h
    norm_num
    exact_mod_cast h.trans (by decide : (1:ℕ) ≤ 7)
  | succ k ih =>
    have hq : ((visited R (2^(k+1))).card:ℚ) ≤
        (visited R (2^k)).card + R.card*((k:ℚ)+1) + (exceptions k).card := by
      exact_mod_cast visited_step R k
    apply hq.trans
    push_cast
    rw [pow_succ]
    have hr := pow_nonneg rate_pos.le k
    have he := exceptional_count k
    unfold rate at ih hr he ⊢
    linarith [show 0 ≤ (R.card:ℚ)*k by positivity]

lemma weight_blocks (J r : ℕ) :
    ∑ m ∈ range (r*2^J), w J m = (r:ℚ)*(19/7:ℚ)^J := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Nat.succ_mul, sum_range_add, ih]
    have hh := w_mass J 1 (r*2^J) (by decide)
    simp only [one_mul,add_comm _ (r*2^J)] at hh
    rw [hh]
    push_cast
    ring

lemma root_weight {J m : ℕ} (h : m < 2^(J+9)) (he : 2^(J+7) ≤ T^[J] m) :
    tilt^J ≤ (12/7:ℚ)^2 * w J m := by
  have hc : 2^J < 2*3^(odds J m + 1) := by
    apply Nat.lt_of_mul_lt_mul_right (a:=2^(J+7))
    refine lt_of_le_of_lt ((Nat.mul_le_mul_left _ he).trans (upper _ _)) ?_
    rw [pow_succ,mul_assoc 2, mul_left_comm, mul_assoc]
    apply Nat.mul_lt_mul_of_pos_left _ (by positivity)
    rw [pow_add] at h ⊢
    have : 0 < 2^J := by positivity
    norm_num at h ⊢
    omega
  have hh := cutoff _ _ hc
  rw [w,← pow_add,add_comm 2]
  apply (pow_le_pow_iff_left₀ (pow_nonneg tilt_pos.le _) (by positivity) (by decide : 485 ≠ 0)).mp
  rw [← pow_mul,← pow_mul,mul_comm J,mul_comm _ 485,pow_mul tilt]
  apply (pow_le_pow_left₀ (pow_nonneg tilt_pos.le _) tilt_upper J).trans
  rw [← pow_mul]
  exact pow_le_pow_right₀ (by norm_num) hh

def longRoots (J : ℕ) := (range (2^(J+9))).filter (fun m ↦ 2^(J+7) ≤ T^[J] m)

lemma roots_size (J : ℕ) : ((longRoots J).card:ℚ) ≤ 1600*rate^J := by
  apply le_of_mul_le_mul_right _ (pow_pos tilt_pos J)
  calc
    _ = ∑ _ ∈ longRoots J, tilt^J := by simp
    _ ≤ ∑ m ∈ longRoots J, (12/7:ℚ)^2*w J m := by
      refine sum_le_sum (fun m hm ↦ ?_)
      obtain ⟨h,e⟩ := mem_filter.mp hm
      exact root_weight (mem_range.mp h) e
    _ ≤ ∑ m ∈ range (2^(J+9)), (12/7:ℚ)^2*w J m :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        (fun m _ _ ↦ mul_nonneg (by norm_num) (w_nonneg _ _))
    _ = ((12/7:ℚ)^2*512)*(19/7:ℚ)^J := by
      rw [← mul_sum,pow_add,mul_comm (2^J),weight_blocks]
      norm_num
      ring
    _ ≤ _ := by
      rw [mul_assoc 1600,← mul_pow,show rate * tilt = 19/7 by norm_num [rate,tilt]]
      exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

def longDest (J t : ℕ) := visited (longRoots J) (2^(J+9+t))

theorem long_dest_bound (J t : ℕ) :
    ((longDest J t).card:ℚ) ≤ 7*rate^(J+9+t) + 1600*rate^J*((J:ℚ)+9+t)^2 := by
  apply (visited_bound _ _).trans
  push_cast
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (roots_size _) (by positivity))

end
end CollatzVisits

end LongArms

section Cone

/-
# Counting affine targets reachable via large inverse gains

The weighting 3^d / 4^w splits into 1/4 and 3/4 on the two inverse
branches. The estimate stops at the first crossing. Arithmetic spacing
of the target index gives a uniform bound at every stopped branch.
-/
open Finset
namespace CollatzVisits
noncomputable section
open scoped Classical

open scoped Classical in
def cone (r L i d w A : ℕ) : Finset ℕ :=
  (range L).filter fun a ↦ ∃ m u : ℕ, u ≤ r ∧
    3^d * T^[u] m + A = 2^i*(L+a) ∧ 64*2^(w+u) ≤ 65*3^(d+odds u m)

open scoped Classical in
def positiveCone (r L i d w A : ℕ) : Finset ℕ :=
  (range L).filter fun a ↦ ∃ m u : ℕ, 0 < u ∧ u ≤ r ∧
    3^d * T^[u] m + A = 2^i*(L+a) ∧ 64*2^(w+u) ≤ 65*3^(d+odds u m)

lemma cone_mod {r L i d w A a : ℕ} (ha : a ∈ cone r L i d w A) :
    2^i*(L+a) ≡ A [MOD 3^d] := by
  obtain ⟨m,u,_,he,_⟩ := (mem_filter.mp ha).2
  rw [← he,Nat.ModEq,Nat.add_mod]
  simp

lemma cone_spacing (r L i d w A : ℕ) : (cone r L i d w A).card * 3^d ≤ L + 3^d := by
  have hu : Set.InjOn (fun a ↦ a / 3^d) ↑(cone r L i d w A) := by
    intro a ha b hb he
    have hc := Nat.Coprime.pow d i (by decide : Nat.Coprime 3 2)
    have hm : a % 3^d = b % 3^d :=
      Nat.ModEq.add_left_cancel' L (Nat.ModEq.cancel_left_of_coprime hc
        ((cone_mod ha).trans (cone_mod hb).symm))
    change a / 3^d = b / 3^d at he
    calc
      _ = a % 3^d + 3^d * (a/3^d) := (Nat.mod_add_div _ _).symm
      _ = _ := by rw [he,hm,Nat.mod_add_div]
  have sub : (cone r L i d w A).image (fun a ↦ a / 3^d) ⊆ range (L/3^d+1) := by
    intro y hy
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hy
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right
      (mem_range.mp (mem_filter.mp ha).1).le))
  have hb := card_le_card sub
  rw [card_image_iff.mpr hu,card_range] at hb
  apply (Nat.mul_le_mul_right _ hb).trans
  rw [Nat.succ_mul]
  exact Nat.add_le_add_right (Nat.div_mul_le_self _ _) _

lemma cone_class_bound {r L i d w A : ℕ} (hb : 64*3^d ≤ L) :
    ((cone r L i d w A).card:ℚ) * 3^d ≤ 65/64*(L:ℚ) := by
  have hu : ((cone r L i d w A).card:ℚ) * 3^d ≤ (L:ℚ) + 3^d := by
    exact_mod_cast cone_spacing r L i d w A
  have hv : 64*(3:ℚ)^d ≤ L := by exact_mod_cast hb
  linarith

lemma cone_split (r L i d w A : ℕ) :
    positiveCone (r+1) L i d w A ⊆
      cone r L (i+1) d (w+1) (2*A) ∪ cone r L (i+1) (d+1) (w+1) (2*A+3^d) := by
  intro a ha
  obtain ⟨ha,m,u,hu,hr,he,hc⟩ := mem_filter.mp ha
  cases u with
  | zero => omega
  | succ u =>
    rw [Function.iterate_succ_apply'] at he
    rw [odds_last] at hc
    by_cases hh : Even (T^[u] m)
    · refine mem_union_left _ (mem_filter.mpr ⟨ha,m,u,by omega,?_,?_⟩)
      · rw [pow_succ' 2,mul_assoc,← he,mul_add,mul_left_comm 2,peel_even hh]
      rw [if_pos hh,add_zero,show w+u.succ=w+1+u by omega] at hc
      exact hc
    refine mem_union_right _ (mem_filter.mpr ⟨ha,m,u,by omega,?_,?_⟩)
    · rw [pow_succ' 2,mul_assoc,← he,mul_add,mul_left_comm 2,peel_odd hh,pow_succ]
      ring
    rw [if_neg hh,show w+u.succ=w+1+u by omega,show d+(odds u m+1)=d+1+odds u m by omega] at hc
    exact hc

def price (L d w : ℕ) : ℚ := (17/16)*(L:ℚ)*3^d/4^w

lemma price_nonneg (L d w : ℕ) : 0 ≤ price L d w := by unfold price;positivity

lemma price_split (L d w : ℕ) :
    price L d (w+1) + price L (d+1) (w+1) = price L d w := by
  unfold price
  rw [pow_succ,pow_succ]
  ring

lemma cone_cross {r L i d w A : ℕ} (hb : 64*3^d ≤ L)
    (hc : 64*2^w ≤ 65*3^d) : ((cone r L i d w A).card:ℚ) ≤ price L d w := by
  have hq := cone_class_bound (r:=r) (i:=i) (w:=w) (A:=A) hb
  have hs : ((4:ℚ)^w) ≤ ((65/64)*(3:ℚ)^d)^2 := by
    rw [show (4:ℚ)^w=((2:ℚ)^w)^2 by rw [← pow_mul,mul_comm,pow_mul];norm_num]
    apply pow_le_pow_left₀ (by positivity) _ _
    have h : 64*(2:ℚ)^w ≤ 65*(3:ℚ)^d := by exact_mod_cast hc
    linarith
  rw [price,le_div_iff₀ (by positivity)]
  calc
    _ ≤ ((cone r L i d w A).card:ℚ)*((65/64)*(3:ℚ)^d)^2 :=
      mul_le_mul_of_nonneg_left hs (by positivity)
    _ = (((cone r L i d w A).card:ℚ) * 3^d) * ((65/64:ℚ)^2*3^d) := by ring
    _ ≤ 65/64*L * ((65/64:ℚ)^2*3^d) := mul_le_mul_of_nonneg_right hq (by positivity)
    _ = ((65/64:ℚ)^3*L)*3^d := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)) (by positivity)

lemma cone_size {r L i d w A : ℕ} (hb : 256*2^(w+r) ≤ L) (hs : 3^d ≤ 2*2^w) :
    ((cone r L i d w A).card:ℚ) ≤ price L d w := by
  induction r generalizing i d w A with
  | zero =>
    by_cases hc : 64*2^w ≤ 65*3^d
    · apply cone_cross _ hc
      rw [add_zero] at hb
      omega
    have he : cone 0 L i d w A = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro a ha
      obtain ⟨m,u,hu,_,hl⟩ := (mem_filter.mp ha).2
      rw [show u=0 by omega,odds_zero,add_zero,add_zero] at hl
      exact hc hl
    rw [he,card_empty,Nat.cast_zero]
    exact price_nonneg _ _ _
  | succ r ih =>
    by_cases hc : 64*2^w ≤ 65*3^d
    · have hp := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_add_right w (r+1))
      exact cone_cross (by omega) hc
    have hh : cone (r+1) L i d w A ⊆ positiveCone (r+1) L i d w A := by
      intro a ha
      obtain ⟨ha,m,u,hu,he,hl⟩ := mem_filter.mp ha
      refine mem_filter.mpr ⟨ha,m,u,?_,hu,he,hl⟩
      by_contra! hz
      rw [show u=0 by omega,odds_zero,add_zero,add_zero] at hl
      exact hc hl
    have hb' : 256*2^(w+1+r) ≤ L := by rwa [show w+1+r=w+r.succ by omega]
    have he : 3^d ≤ 2*2^(w+1) := by rw [pow_succ]; omega
    have ho : 3^(d+1) ≤ 2*2^(w+1) := by rw [pow_succ,pow_succ];omega
    have hu := (card_le_card (hh.trans (cone_split _ _ _ _ _ _))).trans (card_union_le _ _)
    apply (Nat.cast_le (α:=ℚ)).mpr hu |>.trans
    rw [Nat.cast_add,← price_split L d w]
    exact add_le_add (ih hb' he) (ih hb' ho)

lemma cone_direct {L r i A : ℕ} (hb : 256*2^r ≤ L) :
    ((positiveCone r L i 0 0 A).card:ℚ) ≤ 29/48 * L := by
  cases r with
  | zero =>
    have hh : positiveCone 0 L i 0 0 A = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro a ha
      obtain ⟨m,u,hu,hr,_⟩ := (mem_filter.mp ha).2
      omega
    rw [hh,card_empty,Nat.cast_zero]
    positivity
  | succ r =>
    have hu := (card_le_card (cone_split r L i 0 0 A)).trans (card_union_le _ _)
    apply (Nat.cast_le (α:=ℚ)).mpr hu |>.trans
    rw [Nat.cast_add]
    have h1 : 256*2^(0+1+r) ≤ L := by rwa [show 0+1+r=r.succ by omega]
    have he := cone_size (i:=i+1) (d:=0) (A:=2*A) h1 (by decide)
    have h2 : 64*3^(0+1) ≤ L := by
      have : 0 < 2^(r+1) := by positivity
      norm_num
      omega
    have ho := cone_class_bound (r:=r) (i:=i+1) (w:=0+1) (A:=2*A+3^0) h2
    norm_num [price] at he ho ⊢
    linarith

/-- Weight of all admissible residuals at levels ≥h, up to a common
factor. The bound is needed only for h≥2. -/
def spare (h : ℕ) : ℚ := (2*2^h - 8/3) / 4^h

lemma spare_nonneg {h : ℕ} (hh : 2 ≤ h) : 0 ≤ spare h := by
  have hu := pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 2) hh
  exact div_nonneg (by linarith) (by positivity)

lemma spare_step (h : ℕ) :
    spare h - spare (h+1) = (2^h-2)/(4:ℚ)^h := by
  unfold spare
  rw [pow_succ,pow_succ]
  ring

def alternate (R L t h : ℕ) : Finset ℕ :=
  (Ico 2 (2^h)).biUnion fun A ↦ cone (R-h) L (t+h) 0 h A

lemma alternate_bound {R L t h : ℕ} (hL : 256*2^R ≤ L) (hh : h ∈ Ico 2 (R+1)) :
    ((alternate R L t h).card:ℚ) ≤ 17/16 * L * (spare h - spare (h+1)) := by
  obtain ⟨h2,hr⟩ := mem_Ico.mp hh
  have hb : 256*2^(h+(R-h)) ≤ L := by rwa [Nat.add_sub_of_le (by omega : h ≤ R)]
  have hc : 2 ≤ (2:ℕ)^h := (Nat.pow_le_pow_right (by decide : 0<2)
    (show 1 ≤ h by omega)).trans' (by decide)
  have hs : ((alternate R L t h).card:ℚ) ≤
      ∑ A ∈ Ico 2 (2^h), ((cone (R-h) L (t+h) 0 h A).card:ℚ) := by
    rw [← Nat.cast_sum]
    exact Nat.cast_le.mpr card_biUnion_le
  apply hs.trans
  calc
    _ ≤ ∑ _A ∈ Ico 2 (2^h), price L 0 h :=
      sum_le_sum fun _ _ ↦ cone_size hb (by rw [pow_zero];exact Nat.succ_le_of_lt (by positivity))
    _ = _ := by
      rw [sum_const,nsmul_eq_mul,Nat.card_Ico,Nat.cast_sub hc,price,spare_step]
      push_cast
      ring

def shortIndices (R L t : ℕ) :=
  positiveCone R L t 0 0 1 ∪ (Ico 2 (R+1)).biUnion (alternate R L t)

theorem short_indices_bound {R L t : ℕ} (hR : 1 ≤ R) (hL : 256*2^R ≤ L) :
    ((shortIndices R L t).card:ℚ) ≤ 23/24 * L := by
  have htel (n : ℕ) :
      ∑ h ∈ range n, (spare h - spare (h+1)) = spare 0 - spare n := by
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ,ih];ring
  have htail : ∑ h ∈ Ico 2 (R+1), (spare h - spare (h+1)) ≤ (1/3:ℚ) := by
    rw [sum_Ico_eq_sub _ (show 2 ≤ R+1 by omega),htel,htel]
    have hs : spare 2 = 1/3 := by norm_num [spare]
    linarith [spare_nonneg (show 2 ≤ R+1 by omega)]
  have hm : ((shortIndices R L t).card:ℚ) ≤
      ((positiveCone R L t 0 0 1).card:ℚ) +
      ∑ h ∈ Ico 2 (R+1), ((alternate R L t h).card:ℚ) := by
    rw [← Nat.cast_sum,← Nat.cast_add]
    exact Nat.cast_le.mpr ((card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _))
  apply hm.trans
  apply (add_le_add (cone_direct hL) (sum_le_sum (fun h hh ↦ alternate_bound hL hh))).trans
  rw [← mul_sum]
  have hu := mul_le_mul_of_nonneg_left htail (by positivity : 0 ≤ (17/16:ℚ)*L)
  linarith

end
end CollatzVisits

end Cone

section Unmet

/-
# Counting starts with no early merger into any smaller trajectory
-/
open CollatzConjecture Finset
open scoped Classical
namespace CollatzVisits
noncomputable section

lemma last_merge {x m j y : ℕ} (hm : m<x) (he : T^[j] m = y) :
    ∃ b k : ℕ, b<x ∧ T^[k] b = y ∧ (∀ u, 0 < u → u ≤ k → x ≤ T^[u] b) := by
  induction j using Nat.strong_induction_on generalizing m with
  | h j ih =>
    by_cases h : ∀ u, 0 < u → u ≤ j → x ≤ T^[u] m
    · exact ⟨m,j,hm,he,h⟩
    push Not at h
    obtain ⟨u,hu,hj,ha⟩ := h
    exact ih (j-u) (by omega) ha (by
      rw [← Function.iterate_add_apply,Nat.sub_add_cancel hj,he])

lemma upper_gap {u m A h x J : ℕ} (hm : m < x) (hu : u ≤ J) (hx : 2^(J+7) ≤ x)
    (he : T^[u] m + A = 2^h * (x+1)) (ha : A ≤ 2^h) :
    64*2^(h+u) ≤ 65*3^(odds u m) := by
  have hl : 2^h*x ≤ T^[u] m := by rw [mul_add,mul_one] at he; omega
  have hx' : 64*2^u ≤ x := by
    apply le_trans _ hx
    rw [pow_add,mul_comm (2^J)]
    exact Nat.mul_le_mul (by decide) (Nat.pow_le_pow_right (by decide) hu)
  have hp : 0 < x := lt_of_lt_of_le (by positivity) hx
  have hh := (Nat.mul_le_mul_left (2^u) hl).trans (upper u m)
  apply Nat.le_of_mul_le_mul_right _ hp
  rw [pow_add, mul_assoc 64,mul_comm (2^h),mul_assoc (2^u)]
  apply (Nat.mul_le_mul_left 64 hh).trans
  rw [mul_left_comm _ (3^_), mul_comm 65, mul_assoc]
  apply Nat.mul_le_mul_left
  omega

def seed (t L i : ℕ) := 2^t*(L+i)-1

def destination (t L i : ℕ) := 3^t*(L+i)-1

lemma seed_succ (t L i : ℕ) (hl : 0 < L) : seed t L i + 1 = 2^t*(L+i) :=
  Nat.sub_add_cancel (Nat.succ_le_of_lt (by positivity))

lemma dest_succ (t L i : ℕ) (hl : 0 < L) : destination t L i + 1 = 3^t*(L+i) :=
  Nat.sub_add_cancel (Nat.succ_le_of_lt (by positivity))

lemma seed_to_dest (t L i : ℕ) (hl : 0 < L) :
    T^[t] (seed t L i) = destination t L i := by
  have h2 : 2^t ∣ seed t L i + 1 := by rw [seed_succ _ _ _ hl];exact dvd_mul_right _ _
  have he := forced_odd h2
  rw [seed_succ _ _ _ hl,mul_left_comm (3^t),← dest_succ _ _ _ hl] at he
  have := Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2^t) he
  omega

lemma seed_bounds {R t i : ℕ} (hi : i < 2^(R+8)) :
    2^(R+t+7) ≤ seed t (2^(R+8)) i ∧ seed t (2^(R+8)) i < 2^(R+t+9) ∧
      destination t (2^(R+8)) i < 2^(R+t+9+t) := by
  let L := 2^(R+8)
  have hv : L+i < 2*L := by unfold L;omega
  have hh := Nat.mul_le_mul_left (2^t) (Nat.le_add_right L i)
  have hu := Nat.mul_lt_mul_of_pos_left hv (by positivity : 0<2^t)
  have ht := Nat.mul_lt_mul_of_pos_left hv (by positivity : 0< (2^2)^t)
  have he : 3^t*(L+i) ≤ (2^2)^t*(L+i) :=
    Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) _)
  have hs := seed_succ t L i (by unfold L;positivity)
  have hd := dest_succ t L i (by unfold L;positivity)
  change 2^(R+t+7) ≤ seed t L i ∧ seed t L i < 2^(R+t+9) ∧
      destination t L i < 2^(R+t+9+t)
  have h1 : 2^t*L = 2*2^(R+t+7) := by
    unfold L
    rw [← pow_add,← pow_succ',show t+(R+8)=R+t+7+1 by omega]
  have h2 : 2^t*(2*L) = 2^(R+t+9) := by
    unfold L
    rw [← pow_succ',← pow_add,show t+(R+8+1)=R+t+9 by omega]
  have h3 : (2^2)^t*(2*L) = 2^(R+t+9+t) := by
    unfold L
    rw [← pow_mul,← pow_succ',← pow_add,show 2*t+(R+8+1)=R+t+9+t by omega]
  have hp : 0 < 2^(R+t+7) := by positivity
  omega

/-- No smaller start ever reaches the state at shortcut time t. -/
def Unmet (t x : ℕ) : Prop := ∀ m : ℕ, m < x → ∀ j : ℕ, T^[j] m ≠ T^[t] x

lemma Unmet.earlier {t x : ℕ} (hu : Unmet t x) {p : ℕ} (hp : p ≤ t) : Unmet p x := by
  intro m hm j he
  apply hu m hm (t-p+j)
  rw [Function.iterate_add_apply,he,← Function.iterate_add_apply,Nat.sub_add_cancel hp]

lemma Unmet.ordinary {t x : ℕ} (hu : Unmet t x) (h2 : 2^t ∣ x+1)
    {m : ℕ} (hm : m<x) {p : ℕ} (hp : p < 2*t) (q : ℕ) :
    collatzStep^[q] m ≠ collatzStep^[p] x := by
  intro he
  obtain ⟨j,_,hj,hm'⟩ := ordinary_reduce m q
  obtain ⟨s,_,hs,hx'⟩ := ordinary_reduce x p
  rw [he,← hx'] at hm'
  have hst : s ≤ t := by
    by_contra! hh
    obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le hh.le
    rw [hr,odds_cat,forced_odds h2] at hs
    omega
  exact hu.earlier hst m hm j hm'

def protectedIndices (R t : ℕ) : Finset ℕ :=
  (range (2^(R+8))).filter (fun i ↦ Unmet t (seed t (2^(R+8)) i))

lemma seed_div (t L i : ℕ) (hl : 0 < L) : 2^t ∣ seed t L i + 1 := by
  rw [seed_succ _ _ _ hl]
  exact dvd_mul_right _ _

lemma seed_injective (t L : ℕ) (hl : 0 < L) : Function.Injective (seed t L) := by
  intro i j he
  have hh := congrArg (·+1) he
  rw [seed_succ _ _ _ hl,seed_succ _ _ _ hl] at hh
  exact Nat.add_left_cancel (Nat.eq_of_mul_eq_mul_left (by positivity) hh)

lemma dest_injective (t L : ℕ) (hl : 0 < L) : Function.Injective (destination t L) := by
  intro i j he
  have hh := congrArg (·+1) he
  rw [dest_succ _ _ _ hl,dest_succ _ _ _ hl] at hh
  exact Nat.add_left_cancel (Nat.eq_of_mul_eq_mul_left (by positivity) hh)

lemma split_short {R t i j m : ℕ} (hi : i < 2^(R+8))
    (hm : m < seed t (2^(R+8)) i) (hj : j < R+t)
    (he : T^[j] m = destination t (2^(R+8)) i)
    (hs : ∀ {m j t B : ℕ}, t < odds j m → T^[j] m + 1 = 3^t * B →
      ∃ u h A : ℕ, 0 < u ∧ j = u+(t+h) ∧ T^[u] m + A = 2^(t+h)*B ∧
        ((h=0 ∧ A=1) ∨ (2 ≤ A ∧ A < 2^h))) :
    i ∈ shortIndices R (2^(R+8)) t := by
  let L : ℕ := 2^(R+8)
  have hl : 0 < L := by unfold L;positivity
  have h0 : T^[j] m = T^[t] (seed t L i) := by rw [seed_to_dest _ _ _ hl];exact he
  have ho := more_ones (seed_div _ _ _ hl) hm h0
  obtain ⟨u,h,A,hu,hj',hy,ha⟩ := hs ho (by rw [he];exact dest_succ t L i hl :
    T^[j] m + 1 = 3^t * (L+i))
  have hA : A ≤ 2^h := by
    rcases ha with ⟨rfl,rfl⟩|ha
    · simp
    exact ha.2.le
  have hz : T^[u] m + A = 2^h * (seed t L i+1) := by
    rw [seed_succ _ _ _ hl,← mul_assoc,← pow_add,add_comm h t]
    exact hy
  have hc := upper_gap hm (by omega : u ≤ R+t) (seed_bounds (t:=t) hi).1 hz hA
  rcases ha with ⟨rfl,rfl⟩|⟨h2,hA'⟩
  · apply mem_union_left
    refine mem_filter.mpr ⟨mem_range.mpr hi,m,u,hu,by omega,?_,?_⟩
    · simpa only [pow_zero,one_mul,add_zero] using hy
    simpa only [zero_add] using hc
  apply mem_union_right
  refine mem_biUnion.mpr ⟨h,mem_Ico.mpr ⟨?_,by omega⟩,?_⟩
  · by_contra! hh
    interval_cases h <;> norm_num at hA' <;> omega
  refine mem_biUnion.mpr ⟨A,mem_Ico.mpr ⟨h2,hA'⟩,mem_filter.mpr
    ⟨mem_range.mpr hi,m,u,by omega,?_,?_⟩⟩
  · simpa only [pow_zero,one_mul] using hy
  simpa only [zero_add] using hc

/-- Prefix and suffix information used to trim the shorter arms. -/
def HasSplit : Prop := ∀ {m j t B : ℕ}, t < odds j m → T^[j] m + 1 = 3^t * B →
  ∃ u h A : ℕ, 0 < u ∧ j = u+(t+h) ∧ T^[u] m + A = 2^(t+h)*B ∧
    ((h=0 ∧ A=1) ∨ (2 ≤ A ∧ A < 2^h))

theorem image_leftover (hs : HasSplit) {R t : ℕ} (hR : 1 ≤ R) :
    ((range (2^(R+8)) \ protectedIndices R t) \ shortIndices R (2^(R+8)) t).image
      (destination t (2^(R+8))) ⊆ longDest (R+t) t := by
  intro y hy
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
  obtain ⟨hi,hshort⟩ := mem_sdiff.mp hi
  obtain ⟨hi,hbad⟩ := mem_sdiff.mp hi
  have hb : ¬Unmet t (seed t (2^(R+8)) i) :=
    fun h ↦ hbad (mem_filter.mpr ⟨hi,h⟩)
  unfold Unmet at hb
  push Not at hb
  obtain ⟨m,hm,j,he⟩ := hb
  rw [seed_to_dest t _ _ (by positivity)] at he
  obtain ⟨b,k,hb,he,hrest⟩ := last_merge hm he
  have hk : R+t ≤ k :=
    le_of_not_gt fun hh ↦ hshort (split_short (mem_range.mp hi) hb hh he hs)
  obtain ⟨hv,hu,hd⟩ := seed_bounds (t:=t) (mem_range.mp hi)
  have hm' : b ∈ longRoots (R+t) :=
    mem_filter.mpr ⟨mem_range.mpr (hb.trans hu),hv.trans (hrest _ (by omega) hk)⟩
  exact mem_visited.mpr ⟨hd,b,hm',k,he⟩

lemma protected_lower (hs : HasSplit) {R t : ℕ} (hR : 1 ≤ R) :
    2^(R+8) ≤ (protectedIndices R t).card +
      (shortIndices R (2^(R+8)) t).card + (longDest (R+t) t).card := by
  let L : ℕ := 2^(R+8)
  let P := protectedIndices R t
  let S := shortIndices R L t
  have h := card_le_card (image_leftover hs (t:=t) hR)
  rw [card_image_iff.mpr (dest_injective _ _ (by positivity)).injOn] at h
  have h1 : (range L).card ≤ (range L \ P).card + P.card := card_le_card_sdiff_add_card
  have h2 : (range L \ P).card ≤ ((range L \ P) \ S).card + S.card := card_le_card_sdiff_add_card
  rw [card_range] at h1
  change ((range L \ P) \ S).card ≤ (longDest (R+t) t).card at h
  change L ≤ P.card + S.card + (longDest (R+t) t).card
  omega

theorem many_unmet_aux (hs : HasSplit) {R t : ℕ} (hR : 1 ≤ R)
    (hsmall : 7*rate^(R+t+9+t) + 1600*rate^(R+t)*((R:ℚ)+t+9+t)^2 ≤ (2:ℚ)^(R+8)/48) :
    2^(R+8) ≤ 48*(protectedIndices R t).card := by
  have hL : 256*2^R ≤ 2^(R+8) := by rw [pow_add,mul_comm];norm_num
  have h1 := short_indices_bound (t:=t) hR hL
  have h2 := long_dest_bound (R+t) t
  have h3 : (2:ℚ)^(R+8) ≤ (protectedIndices R t).card +
      ((shortIndices R (2^(R+8)) t).card:ℚ) + (longDest (R+t) t).card := by
    exact_mod_cast protected_lower hs hR
  push_cast at h1 h2
  have : (2:ℚ)^(R+8) ≤ 48*(protectedIndices R t).card := by linarith
  exact_mod_cast this

/-- For each scale, starts in this finite set have no smaller arm of
any length merging into their first 2t ordinary states. -/
def obstructed (t N : ℕ) := (range N).filter fun x ↦
  1 < x ∧ ∀ m < x, ∀ p < 2*t, ∀ q : ℕ, collatzStep^[q] m ≠ collatzStep^[p] x

lemma embed_protected {R t N : ℕ} (hu : 2^(R+t+9) ≤ N) :
    (protectedIndices R t).card ≤ (obstructed t N).card := by
  let L : ℕ := 2^(R+8)
  have hl : 0 < L := by unfold L;positivity
  have sub : (protectedIndices R t).image (seed t L) ⊆ obstructed t N := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨hi,hp⟩ := mem_filter.mp hi
    obtain ⟨hlo,hhi,_⟩ := seed_bounds (t:=t) (mem_range.mp hi)
    refine mem_filter.mpr ⟨mem_range.mpr (hhi.trans_le hu),?_,fun m hm p hp' q ↦ ?_⟩
    · exact lt_of_lt_of_le (one_lt_pow₀ (by decide) (by omega)) hlo
    exact hp.ordinary (seed_div _ _ _ hl) hm hp' q
  have hc := card_le_card sub
  rw [card_image_iff.mpr (seed_injective t L hl).injOn] at hc
  exact hc

def TailSmall : Prop :=
  ∀ {R t : ℕ}, 1000 ≤ R → 50*t ≤ R →
    7*rate^(R+t+9+t) + 1600*rate^(R+t)*((R:ℚ)+t+9+t)^2 ≤ (2:ℚ)^(R+8)/48

lemma positive_density_aux (hs : HasSplit) (he : TailSmall)
    {t N : ℕ} (hN : 2^(max 1000 (50*t) + t + 9) ≤ N) :
    N ≤ 192*2^t*(obstructed t N).card := by
  have hlog := Nat.le_log_of_pow_le (by decide) hN
  let R := Nat.log 2 N - t - 9
  have hR : 1000 ≤ R := by unfold R;omega
  have ht : 50*t ≤ R := by unfold R;omega
  have hK : Nat.log 2 N = R+t+9 := by unfold R;omega
  have hpos : 0 < N := lt_of_lt_of_le (by positivity) hN
  have hu := Nat.pow_log_le_self 2 hpos.ne'
  have hl := Nat.lt_pow_succ_log_self (by decide : 1 < 2) N
  rw [hK] at hl hu
  have hm := many_unmet_aux hs (by omega : 1 ≤ R) (he hR ht)
  have hc := hm.trans (Nat.mul_le_mul_left _ (embed_protected hu))
  calc
    _ ≤ 2^((R+t+9).succ) := hl.le
    _ = 4*2^t*2^(R+8) := by
      rw [show (R+t+9).succ = 2+t+(R+8) by omega,pow_add,pow_add 2 2,show (2:ℕ)^2 = 4 by decide]
    _ ≤ 4*2^t*(48*(obstructed t N).card) := Nat.mul_le_mul_left _ hc
    _ = _ := by ring

/-- An equivalent growing-depth consequence at superlinear scales. -/
lemma growing_depth_aux (hs : HasSplit) (he : TailSmall)
    {t : ℕ} (ht : 20 ≤ t) :
    2^(50*t+8) ≤ 48*(obstructed t (2^(51*t+9))).card := by
  have h := many_unmet_aux hs (by omega : 1 ≤ 50*t) (he (by omega : 1000 ≤ 50*t) (le_refl _))
  have hk : 2^(50*t+t+9) ≤ (2:ℕ)^(51*t+9) := by rw [show 50*t+t=51*t by omega]
  exact h.trans (Nat.mul_le_mul_left _ (embed_protected hk))

end
end CollatzVisits

end Unmet

section GainUpper

/-
# How often can a Collatz orbit have a much smaller ancestor?

The upper bound applies without a horizon. Origins at scaled height
1/G cost O(1/G²) as a fraction of all target heights on a dyadic shell.
-/
open Finset
open scoped Classical
namespace CollatzVisits
noncomputable section

/-- Some shortcut trajectory starting strictly below y/2^h hits y. -/
def gained (h y : ℕ) : Prop :=
  ∃ m j : ℕ, 2^h*m < y ∧ T^[j] m = y

def gainSet (h L : ℕ) :=
  (range L).filter fun i ↦ gained h (L+i)

lemma below_iff {y m h : ℕ} (hy : 0 < y) :
    2^h * m < y ↔ m < (y-1)/2^h + 1 := by
  rw [Nat.lt_succ_iff,Nat.le_div_iff_mul_le (by positivity),mul_comm m]
  omega

lemma dyadic_band {R h i : ℕ} (hi : i < 2^(R+h+8)) :
    2^h*2^(R+8) ≤ 2^(R+h+8)+i ∧ 2^(R+h+8)+i < 2^h*2^(R+9) := by
  have h0 : 2^h*2^(R+8) = 2^(R+h+8) := by rw [← pow_add,show h+(R+8)=R+h+8 by omega]
  have h1 : 2^h*2^(R+9) = 2^(R+h+8)*2 := by
    rw [← pow_add,← pow_succ,show h+(R+9)=R+h+8+1 by omega]
  omega

lemma gain_short {R h i m j : ℕ} (hi : i < 2^(R+h+8)) (hj : j < R)
    (hm : 2^h*m < 2^(R+h+8)+i) (he : T^[j] m = 2^(R+h+8)+i) :
    i ∈ cone R (2^(R+h+8)) 0 0 h 0 := by
  refine mem_filter.mpr ⟨mem_range.mpr hi,m,j,hj.le,by simpa using he,?_⟩
  let y : ℕ := 2^(R+h+8)+i
  have hy : 0<y := by unfold y;positivity
  have hh : 64*2^(h+j) ≤ y := by
    apply le_trans _ (dyadic_band hi).1
    rw [pow_add,mul_left_comm]
    apply Nat.mul_le_mul_left
    rw [pow_add,mul_comm (2^R)]
    exact Nat.mul_le_mul (by decide) (Nat.pow_le_pow_right (by decide) hj.le)
  have hu0 := upper j m
  rw [he] at hu0
  have hk : 64 * (2^h * (m+2^j)) ≤ 65*y := by
    rw [mul_add,← pow_add]
    change 2^h*m < y at hm
    omega
  rw [zero_add,pow_add]
  apply Nat.le_of_mul_le_mul_right _ hy
  rw [mul_assoc 64,mul_assoc (2^_),mul_assoc 65]
  apply (Nat.mul_le_mul_left 64 (Nat.mul_le_mul_left _ hu0)).trans
  rw [mul_left_comm (2^_) (3^_),mul_left_comm 64,mul_left_comm 65]
  exact Nat.mul_le_mul_left _ hk

lemma gain_cover {R h : ℕ} (hR : 0 < R) :
    (gainSet h (2^(R+h+8)) \ cone R (2^(R+h+8)) 0 0 h 0).image
      (fun i ↦ 2^(R+h+8)+i) ⊆ longDest R h := by
  intro y hy
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
  obtain ⟨hi,hout⟩ := mem_sdiff.mp hi
  obtain ⟨hi,m,j,hm,he⟩ := mem_filter.mp hi
  have hp : 0 < 2^(R+h+8)+i := by positivity
  obtain ⟨m,j,hm,he,hrest⟩ := last_merge ((below_iff hp).mp hm) he
  have hb := (below_iff hp).mpr hm
  have hj : R ≤ j := le_of_not_gt fun hu ↦ hout (gain_short (mem_range.mp hi) hu hb he)
  obtain ⟨hl,hu⟩ := dyadic_band (mem_range.mp hi)
  have hm' : m < 2^(R+9) := Nat.lt_of_mul_lt_mul_left (hb.trans hu)
  have hy' : 2^h*(T^[R] m) ≥ 2^(R+h+8)+i := by
    exact le_of_not_gt (fun hr ↦ (hrest _ hR hj).not_gt ((below_iff hp).mp hr))
  have hs : 2^(R+8) ≤ T^[R] m :=
    Nat.le_of_mul_le_mul_left (hl.trans hy') (by positivity)
  have hr : m ∈ longRoots R := mem_filter.mpr
    ⟨mem_range.mpr hm',(Nat.pow_le_pow_right (by decide) (by omega : R+7 ≤ R+8)).trans hs⟩
  rw [← pow_add,show h+(R+9)=R+9+h by omega] at hu
  exact mem_visited.mpr ⟨hu,m,hr,j,he⟩

lemma gain_card {R h : ℕ} (hR : 0 < R) :
    ((gainSet h (2^(R+h+8))).card:ℚ) ≤
      (17/16)*(2:ℚ)^(R+h+8)/4^h + 7*rate^(R+9+h) + 1600*rate^R*((R:ℚ)+9+h)^2 := by
  have hinj : Function.Injective (fun i : ℕ ↦ 2^(R+h+8)+i) :=
    fun _ _ he ↦ Nat.add_left_cancel he
  have he := card_le_card (gain_cover (h:=h) hR)
  rw [card_image_iff.mpr hinj.injOn] at he
  have hu : (gainSet h (2^(R+h+8))).card ≤
      (longDest R h).card + (cone R (2^(R+h+8)) 0 0 h 0).card :=
    card_le_card_sdiff_add_card.trans (Nat.add_le_add_right he _)
  have hb : 256*2^(h+R) ≤ 2^(R+h+8) := by rw [add_comm h,pow_add 2 (R+h) 8,mul_comm 256];norm_num
  have hs : 3^0 ≤ 2*2^h := Nat.succ_le_of_lt (by positivity)
  have hc := cone_size (i:=0) (A:=0) hb hs
  rw [price,pow_zero,mul_one] at hc
  push_cast at hc
  rw [add_assoc _ (7*rate^_) _,add_comm _ (7*rate^_ + _)]
  apply (Nat.cast_le (α:=ℚ)).mpr hu |>.trans
  rw [Nat.cast_add]
  exact add_le_add (long_dest_bound R h) hc

theorem gain_upper_aux (hs : TailSmall) {Q h : ℕ} (hQ : 1000 ≤ Q) (ht : 50*h ≤ Q) :
    12*4^h*(gainSet h (2^(Q+h+h+8))).card ≤ 13 * 2^(Q+h+h+8) := by
  have hc := gain_card (h:=h) (by omega : 0<Q+h)
  push_cast at hc
  have he := hs hQ ht
  have hg : (2:ℚ)^(Q+h+h+8) = 2^(Q+8)*4^h := by
    rw [show Q+h+h+8=Q+8+2*h by omega,pow_add 2 (Q+8),pow_mul];norm_num
  rw [hg,mul_div_assoc, mul_div_cancel_right₀ _ (by positivity)] at hc
  have hh : 12*((gainSet h (2^(Q+h+h+8))).card:ℚ) ≤ 13*2^(Q+8) := by linarith
  have hu := mul_le_mul_of_nonneg_right hh (by positivity : (0:ℚ) ≤ 4^h)
  rw [mul_right_comm, mul_assoc 13,← hg] at hu
  exact_mod_cast hu

end
end CollatzVisits

end GainUpper

section Suffix

/-
# Splitting a Collatz merger at the last prescribed odd inputs

An integral residual can be transported backwards along the observed parity
word. The first odd input in the removed suffix compresses the residual. This
rules out most large offsets even without any bound on the length of the path.
-/

namespace CollatzVisits

/-- Split immediately before the last t odd departures. Under reversal,
an even step doubles the residual and an odd step sends r to (2r+1)/3.
The last reversed step is odd when t is positive. -/
theorem residual_split {m j t r B : ℕ} (hr : 0 < r) (ho : t < odds j m)
    (he : T^[j] m + r = 3^t * B) :
    ∃ u h A : ℕ, 0 < u ∧ j = u+(t+h) ∧ T^[u] m + A = 2^(t+h)*B ∧
      odds j m = odds u m + t ∧ ((r=1 ∧ h=0 ∧ A=1) ∨ 2 ≤ A) ∧ A ≤ 2^h*r ∧
      (t=0 → h=0 ∧ A=r ∧ u=j) ∧
      (0<t → ¬Even (T^[u] m) ∧ 3*A ≤ 2*(2^h*r)+1) := by
  induction j generalizing t r B with
  | zero => simp at ho
  | succ j ih =>
    cases t with
    | zero =>
      refine ⟨j+1,0,r,by omega,by omega,?_,by omega,?_,?_,?_,?_⟩
      · simpa using he
      · omega
      · simp
      · simp
      · simp
    | succ t =>
      rw [odds_last] at ho ⊢
      rw [Function.iterate_succ_apply'] at he
      by_cases hp : Even (T^[j] m)
      · rw [if_pos hp,add_zero] at ho ⊢
        have hprev : T^[j] m + 2*r = 3^(t+1)*(2*B) := by
          rw [mul_left_comm (3^(t+1)) 2]
          have := peel_even hp
          omega
        obtain ⟨u,h,A,hu,hj,ha,hcount,hcase,hub,_,hstart⟩ :=
          ih (by omega : 0 < 2*r) ho hprev
        obtain ⟨hodd,hsharp⟩ := hstart (by omega)
        rw [← mul_assoc,← pow_succ] at ha
        refine ⟨u,h+1,A,hu,by omega,?_,hcount,Or.inr ?_,?_,by omega,fun _ ↦ ⟨hodd,?_⟩⟩
        · rw [show t.succ+(h+1) = t.succ+h+1 by omega]
          exact ha
        · omega
        · rw [pow_succ,mul_assoc];exact hub
        · rw [pow_succ,mul_assoc];exact hsharp
      rw [if_neg hp] at ho ⊢
      let q := (2*r+1)/3
      rw [pow_succ' 3,mul_assoc] at he
      have hstep := peel_odd hp
      have hprev : T^[j] m + q = 3^t*(2*B) := by
        rw [mul_left_comm (3^t) 2]
        unfold q
        omega
      have hq : 3*q = 2*r+1 := by unfold q;omega
      obtain ⟨u,h,A,hu,hj,ha,hcount,hcase,hub,hzero,hstart⟩ :=
        ih (by omega : 0 < q) (by omega : t < odds j m) hprev
      rw [← mul_assoc,← pow_succ] at ha
      have heq : 2^h*q ≤ 2^h*r := Nat.mul_le_mul_left _ (by omega)
      refine ⟨u,h,A,hu,by omega,?_,by omega,?_,hub.trans heq,by omega,fun _ ↦ ?_⟩
      · rw [show t.succ+h=t+h+1 by omega]
        exact ha
      · omega
      rcases t.eq_zero_or_pos with ht|ht
      · obtain ⟨rfl,rfl,rfl⟩ := hzero ht
        exact ⟨hp,by simpa using hq.le⟩
      obtain ⟨hov,hh⟩ := hstart ht
      exact ⟨hov,by omega⟩

/-- With residual 1 the split keeps its exact offset if every removed
departure is odd. Otherwise the offset lies strictly between 1 and 2^h. -/
theorem suffix_split {m j t B : ℕ} (ho : t < odds j m)
    (he : T^[j] m + 1 = 3^t * B) :
    ∃ u h A : ℕ, 0 < u ∧ j = u+(t+h) ∧
      T^[u] m + A = 2^(t+h)*B ∧
      ((h=0 ∧ A=1) ∨ (2 ≤ A ∧ A < 2^h)) := by
  obtain ⟨u,h,A,hu,hj,ha,_,hcase,_,hzero,hstart⟩ :=
    residual_split (by decide : 0 < 1) ho he
  refine ⟨u,h,A,hu,hj,ha,?_⟩
  rcases hcase with ⟨_,hv,hw⟩|h2
  · exact Or.inl ⟨hv,hw⟩
  have ht : 0 < t := by
    by_contra! hz
    obtain ⟨_,h1,_⟩ := hzero (by omega)
    omega
  obtain ⟨_,hb⟩ := hstart ht
  rw [mul_one] at hb
  exact Or.inr ⟨h2,by omega⟩

end CollatzVisits

end Suffix

section Quant

/-
# Explicit bound for the union of all long merger trajectories

Grouping the exponent into blocks of 50 isolates two contracting
geometric ratios. The second ratio absorbs a quadratic factor.
-/

namespace CollatzVisits

private lemma rate_block {R k u r d : ℕ} {c : ℚ} (hR : R = 50*u+r)
    (hk : k ≤ d*u+r) (hc : rate^d ≤ c*2^50) :
    rate^k ≤ c^u * 2^R := by
  have hp := rate_pos
  calc
    _ ≤ rate^(d*u+r) := pow_le_pow_right₀ (by norm_num [rate]) hk
    _ = (rate^d)^u * rate^r := by rw [pow_add,pow_mul]
    _ ≤ (c*2^50)^u * 2^r :=
      mul_le_mul (pow_le_pow_left₀ (by positivity) hc _)
        (pow_le_pow_left₀ hp.le (by norm_num [rate]) _) (by positivity)
        (pow_nonneg (le_trans (pow_nonneg hp.le _) hc) _)
    _ = _ := by rw [mul_pow,← pow_mul,mul_assoc,← pow_add,hR]

private lemma rate_envelope {u : ℕ} (hu : 19 ≤ u) :
    7*rate^9 * (2/3)^u + 1600*(7/20)^u * (52*(u:ℚ)+58)^2 ≤ (2:ℚ)^8/48 := by
  induction u, hu using Nat.le_induction with
  | base => norm_num [rate]
  | succ u hu ih =>
    have hp := rate_pos
    have hi : (19:ℚ) ≤ u := by exact_mod_cast hu
    have hq : 7/20*(52*((u:ℚ)+1)+58)^2 ≤ (52*(u:ℚ)+58)^2 := by
      nlinarith [sq_nonneg (u:ℚ)]
    rw [pow_succ (2/3:ℚ),pow_succ (7/20:ℚ),Nat.cast_succ]
    apply le_trans _ ih
    apply add_le_add
    · apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact mul_le_of_le_one_right (by positivity) (by norm_num)
    rw [← mul_assoc 1600, mul_assoc _ (7/20)]
    exact mul_le_mul_of_nonneg_left hq (by positivity)

/-- The long-path contribution fits within a 1/48 fraction even starting
at R = 950, for all t at most R/50. -/
theorem quantitative_tail_950 {R t : ℕ} (hR : 950 ≤ R) (ht : 50*t ≤ R) :
    7*rate^(R+t+9+t) + 1600*rate^(R+t)*((R:ℚ)+t+9+t)^2 ≤ (2:ℚ)^(R+8)/48 := by
  let u := R / 50
  let r := R % 50
  have hv : R = 50*u+r := by unfold u r;omega
  have hu : 19 ≤ u := by unfold u;omega
  have hr : r < 50 := by unfold r;omega
  have ht' : t ≤ u := by unfold u;omega
  have a : rate^(R+t+t) ≤ (2/3:ℚ)^u * 2^R :=
    rate_block (d:=52) hv (by omega) (by norm_num [rate])
  have b : rate^(R+t) ≤ (7/20:ℚ)^u * 2^R :=
    rate_block (d:=51) hv (by omega) (by norm_num [rate])
  have c : (R:ℚ)+t+9+t ≤ 52*u+58 := by
    exact_mod_cast (show R+t+9+t ≤ 52*u+58 by omega)
  have hp := rate_pos
  rw [show R+t+9+t=9+(R+t+t) by omega, pow_add rate 9]
  calc
    _ ≤ 7*(rate^9*((2/3)^u * 2^R)) + 1600*((7/20)^u * 2^R) * (52*(u:ℚ)+58)^2 := by
      apply add_le_add
      · exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left a (by positivity)) (by positivity)
      exact mul_le_mul (mul_le_mul_of_nonneg_left b (by positivity))
        (pow_le_pow_left₀ (by positivity) c _) (by positivity) (by positivity)
    _ = (7*rate^9 * (2/3)^u + 1600*(7/20)^u * (52*(u:ℚ)+58)^2) * 2^R := by ring
    _ ≤ (2:ℚ)^8/48 * 2^R := mul_le_mul_of_nonneg_right (rate_envelope hu) (by positivity)
    _ = _ := by rw [pow_add];ring

theorem quantitative_tail {R t : ℕ} (hR : 1000 ≤ R) (ht : 50*t ≤ R) :
    7*rate^(R+t+9+t) + 1600*rate^(R+t)*((R:ℚ)+t+9+t)^2 ≤ (2:ℚ)^(R+8)/48 :=
  quantitative_tail_950 (by omega) ht

end CollatzVisits

end Quant

section Density

/-
# Uniform explicit density bounds on whole orbits

The obstruction allows an arbitrary number of iterates on the smaller arm.
The height-gain upper bound similarly includes arbitrarily late visits.
-/
namespace CollatzVisits

lemma complete_split : HasSplit := by
  intro m j t B ho he
  exact suffix_split ho he

lemma complete_tail : TailSmall := by
  intro R t hR ht
  exact quantitative_tail hR ht

/-- For any fixed t, a positive proportion of arbitrary large starts
cannot meet any smaller trajectory in their first 2t ordinary states.
The smaller trajectory may run for an unlimited number of steps. -/
theorem merger_density {t N : ℕ} (hN : 2^(max 1000 (50*t)+t+9) ≤ N) :
    N ≤ 192*2^t*(obstructed t N).card :=
  positive_density_aux complete_split complete_tail hN

/-- At logarithmic search depth there are still power-many obstructed starts. -/
theorem merger_growing {t : ℕ} (ht : 20 ≤ t) :
    2^(50*t+8) ≤ 48*(obstructed t (2^(51*t+9))).card :=
  growing_depth_aux complete_split complete_tail ht

/-- In a dyadic shell [L,2L), at most a fraction (13/12)·4^(-h)
of the states are ever reached by a shortcut path starting below
the state divided by 2^h. -/
theorem inverse_square_upper {Q h : ℕ} (hQ : 1000 ≤ Q) (ht : 50*h ≤ Q) :
    12*4^h*(gainSet h (2^(Q+h+h+8))).card ≤ 13 * 2^(Q+h+h+8) :=
  gain_upper_aux complete_tail hQ ht
end CollatzVisits

end Density
