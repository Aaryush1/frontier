import FormalConjectures.Wikipedia.CollatzConjecture
/-!
# Sparse visits and multiplicative approximation on simple Collatz trajectories

An unconditional finite-horizon count. Arguments use shortcut parity
weights and a recurrence on the dyadic height threshold.
-/
open CollatzConjecture Finset Filter
namespace CollatzVisits
noncomputable section


/-- Shortcut Collatz counts the forced halving following an odd step as part
of the same step. -/
def T (n : ℕ) := if Even n then n/2 else (3*n+1)/2

lemma peel_even {n : ℕ} (h : Even n) : 2*T n = n := by
  rw [T,if_pos h]
  rw [Nat.even_iff] at h
  omega

lemma peel_odd {n : ℕ} (h : ¬Even n) : 2*T n = 3*n+1 := by
  rw [T,if_neg h]
  rw [Nat.even_iff] at h
  omega

lemma T_pos {n : ℕ} (h : 0 < n) : 0 < T n := by
  by_cases he : Even n
  · have := peel_even he; omega
  have := peel_odd he; omega

lemma orbit_pos {n : ℕ} (h : 0 < n) (t : ℕ) : 0 < T^[t] n := by
  induction t with
  | zero => exact h
  | succ t ih => rw [Function.iterate_succ_apply']; exact T_pos ih

def odds (t n : ℕ) := ∑ j ∈ range t, if Even (T^[j] n) then 0 else 1

@[simp] lemma odds_zero (n : ℕ) : odds 0 n = 0 := by simp [odds]

lemma odds_succ (t n : ℕ) :
    odds (t+1) n = odds t (T n) + (if Even n then 0 else 1) := by
  simp [odds, Finset.sum_range_succ', Function.iterate_succ_apply]
  rfl

lemma odds_last (t n : ℕ) :
    odds (t+1) n = odds t n + (if Even (T^[t] n) then 0 else 1) :=
  Finset.sum_range_succ _ _

lemma ordinary (t n : ℕ) : collatzStep^[t+odds t n] n = T^[t] n := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply',odds_last]
    by_cases h : Even (T^[t] n)
    · rw [if_pos h,show t+1+(odds t n+0)=t+odds t n+1 by omega,
        Function.iterate_succ_apply',ih,collatzStep,T,if_pos h,if_pos h]
    · rw [if_neg h,show t+1+(odds t n+1)=t+odds t n+1+1 by omega,
        Function.iterate_succ_apply',Function.iterate_succ_apply',ih]
      have h2 : Even (3*T^[t] n+1) := by
        rw [Nat.even_iff] at h ⊢
        omega
      simp only [collatzStep,T,if_neg h,if_pos h2]

lemma upper (t n : ℕ) : 2^t * T^[t] n ≤ 3^(odds t n) * (n+2^t) := by
  induction t generalizing n with
  | zero => simp
  | succ t ih =>
    have h := Nat.mul_le_mul_left 2 (ih (T n))
    rw [Function.iterate_succ_apply,odds_succ,pow_succ',mul_assoc]
    apply h.trans
    by_cases he : Even n
    · rw [if_pos he,add_zero]
      have hl : 2*(T n + 2^t) ≤ n + 2*2^t := by have := peel_even he;omega
      rw [mul_left_comm]
      exact Nat.mul_le_mul_left _ hl
    rw [if_neg he,pow_succ,mul_assoc, mul_left_comm 2]
    have hh : 0 < 2^t := by positivity
    apply Nat.mul_le_mul_left
    have := peel_odd he
    omega

lemma low_or_odd {k n : ℕ} (h : n < 2^(k+1))
    (e : 2^k ≤ T^[k+1] n) : 2^k < 2*3^(odds (k+1) n) := by
  apply lt_of_mul_lt_mul_left _ (Nat.zero_le (2^(k+1)))
  refine lt_of_le_of_lt ((Nat.mul_le_mul_left _ e).trans (upper _ _)) ?_
  calc
    _ < 3^(odds (k+1) n) * (2*2^(k+1)) := Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)
    _ = _ := by ring


/-- The biased weight has odd/even ratio 12/7, nearly the exponential
tilt for the threshold log(2)/log(3). -/
def w (t n : ℕ) : ℚ := (12/7)^(odds t n)

lemma w_nonneg (t n : ℕ) : 0 ≤ w t n := by unfold w; positivity

lemma w_succ (t n : ℕ) :
    w (t+1) n = (if Even n then 1 else (12:ℚ)/7) * w t (T n) := by
  unfold w
  rw [odds_succ,pow_add,mul_comm]
  split <;> simp

lemma pair_sum (f : ℕ → ℚ) (N : ℕ) :
    ∑ n ∈ range (2*N), f n = ∑ n ∈ range N, (f (2*n)+f (2*n+1)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Nat.mul_succ,show 2*N+2=2*N+1+1 by omega,sum_range_succ,sum_range_succ _ (2*N),
      ih,sum_range_succ,add_assoc]

lemma w_mass (t a b : ℕ) (ha : Odd a) :
    ∑ n ∈ range (2^t), w t (a*n+b) = (19/7:ℚ)^t := by
  induction t generalizing a b with
  | zero => simp [w]
  | succ t ih =>
    have aux (d : ℕ) : ∑ n ∈ range (2^t), w (t+1) (2*(a*n)+d) =
        (if Even d then 1 else (12:ℚ)/7) * (19/7:ℚ)^t := by
      by_cases hd : Even d
      · rw [if_pos hd, ← ih a (T d) ha,mul_sum]
        refine sum_congr rfl (fun i _ ↦ ?_)
        have he : Even (2*(a*i)+d) := by rw [Nat.even_iff] at hd ⊢; omega
        rw [w_succ,if_pos he,show T (2*(a*i)+d) = a*i+T d by
          have := peel_even hd;have := peel_even he;omega]
      · rw [if_neg hd,← ih (3*a) (T d) (Odd.mul (by decide) ha),mul_sum]
        refine sum_congr rfl (fun i _ ↦ ?_)
        have he : ¬Even (2*(a*i)+d) := by rw [Nat.even_iff] at hd ⊢;omega
        rw [w_succ,if_neg he,show T (2*(a*i)+d)=3*a*i+T d by
          rw [mul_assoc];have := peel_odd hd;have := peel_odd he;omega]
    rw [pow_succ' 2,pair_sum, sum_add_distrib]
    simp only [show ∀ i, a*(2*i)+b=2*(a*i)+b by intro i; ring,
      show ∀ i, a*(2*i+1)+b=2*(a*i)+(a+b) by intro i;ring,aux]
    rw [pow_succ]
    rw [Nat.odd_iff] at ha
    by_cases hb : Even b
    · rw [if_pos hb,if_neg (show ¬ Even (a+b) by rw [Nat.even_iff] at hb ⊢;omega)]
      ring
    · rw [if_neg hb,if_pos (show Even (a+b) by rw [Nat.even_iff] at hb ⊢;omega)]
      ring


def rate : ℚ := 85/44

lemma rate_pos : 0 < rate := by norm_num [rate]

def tilt : ℚ := (19/7)/rate

lemma tilt_pos : 0 < tilt := by norm_num [tilt,rate]

set_option exponentiation.threshold 1024 in
lemma cutoff (m k : ℕ) (h : 2^k < 2*3^m) : 306*k ≤ 485*(m+1) := by
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  rw [mul_comm 306,pow_mul]
  apply (Nat.pow_le_pow_left h.le 306).trans
  rw [mul_pow,← pow_mul 3,mul_comm m,pow_mul, Nat.mul_succ,pow_add,mul_comm _ (2^485),pow_mul 2 485 m]
  exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by decide))
    (Nat.pow_le_pow_left (by decide +kernel : (3:ℕ)^306 ≤ 2^485) m)

set_option exponentiation.threshold 1024 in
lemma tilt_upper : tilt^485 ≤ (12/7:ℚ)^306 := by
  norm_num [tilt,rate]

lemma big_weight {n k : ℕ} (h : n < 2^(k+1)) (e : 2^k ≤ T^[k+1] n) :
    tilt^k ≤ 12/7 * w (k+1) n := by
  unfold w
  rw [← pow_succ']
  have hc := cutoff _ _ (low_or_odd h e)
  apply (pow_le_pow_iff_left₀ (pow_nonneg tilt_pos.le _) (by positivity) (by decide : 485 ≠ 0)).mp
  rw [← pow_mul,← pow_mul,mul_comm k,mul_comm _ 485,pow_mul tilt]
  apply (pow_le_pow_left₀ (pow_nonneg tilt_pos.le _) tilt_upper k).trans
  rw [← pow_mul]
  exact pow_le_pow_right₀ (by norm_num) hc

def exceptions (k : ℕ) := (range (2^(k+1))).filter fun n ↦ 2^k ≤ T^[k+1] n

lemma exceptional_count (k : ℕ) : ((exceptions k).card:ℚ) ≤ 228/49*rate^k := by
  apply le_of_mul_le_mul_right _ (pow_pos tilt_pos k)
  calc
    _ = ∑ _ ∈ exceptions k, tilt^k := by simp
    _ ≤ ∑ n ∈ exceptions k, 12/7*w (k+1) n := by
      refine sum_le_sum (fun n hn ↦ ?_)
      obtain ⟨h,e⟩ := mem_filter.mp hn
      exact big_weight (mem_range.mp h) e
    _ ≤ ∑ n ∈ range (2^(k+1)), 12/7*w (k+1) n :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        (fun n _ _ ↦ mul_nonneg (by norm_num) (w_nonneg _ _))
    _ = 12/7*(19/7:ℚ)^(k+1) := by
      rw [← mul_sum]
      have hx := w_mass (k+1) 1 0 (by decide)
      simpa only [one_mul, add_zero] using congrArg (fun x:ℚ ↦ 12/7*x) hx
    _ = _ := by
      rw [pow_succ,mul_assoc (228/49:ℚ),← mul_pow, show rate * tilt = 19/7 by norm_num [rate,tilt]]
      ring


/-- Every finite collection of distinct points on a single trajectory
loses at most one point after moving them all one step forward.
The potential collision is between the transitory and periodic parts. -/
lemma one_loss {α : Type} [DecidableEq α] (f : α → α) (x : α)
    (S : Finset α) (hs : ∀ a ∈ S, ∃ i : ℕ, f^[i] x = a) :
    S.card ≤ (S.image f).card + 1 := by
  classical
  rcases eq_empty_or_nonempty S with rfl|hne
  · simp
  let hit (a : α) := sInf {i : ℕ | f^[i] x = a}
  have hi (a) (ha : a ∈ S) : f^[hit a] x = a := Nat.sInf_mem (hs a ha)
  obtain ⟨z,hz,hmax⟩ := S.exists_max_image hit hne
  have lt (a) (ha : a ∈ S.erase z) : hit a < hit z := by
    obtain ⟨ne,ha⟩ := mem_erase.mp ha
    refine lt_of_le_of_ne (hmax _ ha) (fun he ↦ ne ?_)
    rw [← hi a ha,← hi z hz,he]
  have mono (a b) (ha : a ∈ S.erase z) (hb : b ∈ S.erase z)
      (hab : f a = f b) : hit b ≤ hit a := by
    have hb' := lt b hb
    obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le (show hit b+1 ≤ hit z from hb')
    have hstep : f^[hit a+1] x = f^[hit b+1] x := by
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply',hi _ (mem_erase.mp ha).2,
        hi _ (mem_erase.mp hb).2,hab]
    have found : f^[d+(hit a+1)] x = z := by
      rw [Function.iterate_add_apply,hstep,← Function.iterate_add_apply,add_comm,← hd,hi z hz]
    have he : hit z ≤ d+(hit a+1) := Nat.sInf_le (s:={i : ℕ | f^[i] x = z}) found
    omega
  have inj : Set.InjOn f (↑(S.erase z)) := by
    intro a ha b hb h
    have he := le_antisymm (mono b a hb ha h.symm) (mono a b ha hb h)
    rw [← hi _ (mem_erase.mp ha).2,← hi _ (mem_erase.mp hb).2,he]
  have h := card_le_card (image_mono (f:=f) (erase_subset z S))
  rw [card_image_iff.mpr inj,card_erase_of_mem hz] at h
  omega

lemma path_loss {α : Type} [DecidableEq α] (f : α → α) (x : α)
    (S : Finset α) (hs : ∀ a ∈ S, ∃ i : ℕ, f^[i] x = a) (d : ℕ) :
    S.card ≤ (S.image (f^[d])).card + d := by
  induction d with
  | zero => simp
  | succ d ih =>
    have ho : ∀ y ∈ S.image f^[d], ∃ i : ℕ, f^[i] x = y := by
      intro y hy
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hy
      obtain ⟨j,hj⟩ := hs _ ha
      exact ⟨d+j,by rw [Function.iterate_add_apply,hj]⟩
    have h := one_loss f x _ ho
    rw [image_image] at h
    rw [← Function.iterate_succ'] at h
    change _ ≤ (S.image (f^[d+1])).card + 1 at h
    omega

open scoped Classical in
def visits (x b : ℕ) := (range b).filter fun y ↦ ∃ j : ℕ, T^[j] x = y

lemma mem_visits {x b y : ℕ} : y ∈ visits x b ↔ y < b ∧ ∃ j : ℕ, T^[j] x = y := by
  simp [visits]

lemma visits_step (x k : ℕ) :
    (visits x (2^(k+1))).card ≤ (visits x (2^k)).card + (k+1) + (exceptions k).card := by
  let S := visits x (2^(k+1)) \ exceptions k
  have hs (a : ℕ) (ha : a ∈ S) : ∃ i : ℕ, T^[i] x = a :=
    (mem_visits.mp (mem_sdiff.mp ha).1).2
  have sub : S.image (T^[k+1]) ⊆ visits x (2^k) := by
    intro y hy
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hy
    obtain ⟨j,hj⟩ := hs _ ha
    refine mem_visits.mpr ⟨lt_of_not_ge (fun h ↦ (mem_sdiff.mp ha).2 ?_),
      ⟨k+1+j,by rw [Function.iterate_add_apply,hj]⟩⟩
    exact mem_filter.mpr ⟨mem_range.mpr (mem_visits.mp (mem_sdiff.mp ha).1).1,h⟩
  apply card_le_card_sdiff_add_card.trans
  exact Nat.add_le_add_right ((path_loss T x S hs _).trans
    (Nat.add_le_add_right (card_le_card sub) _)) _

lemma cost (k : ℕ) : (k:ℚ)+1 ≤ 3/2*rate^k := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [pow_succ,mul_left_comm,mul_comm (rate^k),mul_assoc]
    push_cast
    have h : 1 ≤ rate^k := one_le_pow₀ (by norm_num [rate])
    unfold rate at ih h ⊢
    linarith

/-- A uniform bound on the number of distinct visited points below 2^k.
No condition on the orbit, its lifetime, or the starting value is needed. -/
theorem visits_bound (x k : ℕ) :
    ((visits x (2^k)).card:ℚ) ≤ 7*rate^k := by
  classical
  induction k with
  | zero =>
    have h := card_le_card (show visits x (2^0) ⊆ range 1 by simpa [visits] using
      (show visits x 1 ⊆ range 1 from filter_subset _ _))
    simp at h
    norm_num
    exact_mod_cast h.trans (by decide : (1:ℕ) ≤ 7)
  | succ k ih =>
    have h := visits_step x k
    have hq : ((visits x (2^(k+1))).card:ℚ) ≤
        (visits x (2^k)).card + ((k:ℚ)+1) + (exceptions k).card := by exact_mod_cast h
    apply (hq.trans (add_le_add (add_le_add ih (cost k)) (exceptional_count k))).trans
    rw [pow_succ,← add_mul,← add_mul,mul_comm _ rate,← mul_assoc 7]
    exact mul_le_mul_of_nonneg_right (by norm_num [rate]) (pow_nonneg rate_pos.le _)

end
end CollatzVisits

