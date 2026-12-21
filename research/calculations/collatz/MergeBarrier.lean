import Sparse
/-!
# A lower bound for any search for a smaller starting point in the same orbit

A block of forced odd steps and a power of 3 dividing the start combine
to obstruct all attempts to merge a smaller point within a bounded search
depth. The two arms of the proposed merge can have different lengths.
-/
open CollatzConjecture Finset
namespace CollatzVisits
noncomputable section

lemma odds_le (t n : ℕ) : odds t n ≤ t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [odds_last]
    split <;> omega

lemma odds_cat (k t m : ℕ) : odds (k+t) m = odds k m + odds t (T^[k] m) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [← add_assoc, odds_last, ih, odds_last, Function.iterate_add_apply, add_assoc,
      show T^[k] (T^[t] m) = T^[t] (T^[k] m) by
        rw [← Function.iterate_add_apply,add_comm,Function.iterate_add_apply]]

lemma lower (t n : ℕ) : 3^(odds t n) * n ≤ 2^t * T^[t] n := by
  induction t generalizing n with
  | zero => simp
  | succ t ih =>
    rw [pow_succ',mul_assoc,Function.iterate_succ_apply,odds_succ]
    refine le_trans ?_ (Nat.mul_le_mul_left 2 (ih (T n)))
    by_cases he : Even n
    · rw [if_pos he,add_zero,mul_left_comm 2,peel_even he]
    rw [if_neg he,pow_succ,mul_assoc,mul_left_comm 2,peel_odd he]
    exact Nat.mul_le_mul_left _ (by omega)

/-- Sharp additive envelope. A prescribed all-odd string attains equality. -/
lemma affine_cap (t n : ℕ) : 2^t * (T^[t] n + 1) ≤ 3^(odds t n)*n + 3^t := by
  induction t generalizing n with
  | zero => simp
  | succ t ih =>
    rw [pow_succ',mul_assoc,Function.iterate_succ_apply,odds_succ]
    apply (Nat.mul_le_mul_left 2 (ih (T n))).trans
    rw [mul_add,mul_left_comm 2,pow_succ 3]
    by_cases he : Even n
    · rw [if_pos he,add_zero,peel_even he]
      omega
    rw [if_neg he,peel_odd he,mul_add,pow_succ,mul_assoc]
    have h : 3^(odds t (T n)) ≤ 3^t :=
      Nat.pow_le_pow_right (by decide) (odds_le t _)
    omega

lemma odd_cap (t n : ℕ) : 2^(odds t n) * (T^[t] n + 1) ≤ 3^(odds t n)*(n+1) := by
  induction t generalizing n with
  | zero => simp
  | succ t ih =>
    rw [odds_succ,Function.iterate_succ_apply]
    by_cases he : Even n
    · rw [if_pos he,add_zero]
      exact (ih _).trans (Nat.mul_le_mul_left _ (by have := peel_even he;omega))
    rw [if_neg he,pow_succ',mul_assoc,pow_succ,mul_assoc]
    apply (Nat.mul_le_mul_left 2 (ih _)).trans
    rw [mul_left_comm]
    exact Nat.mul_le_mul_left _ (by have := peel_odd he; omega)

lemma forced_odd {n t : ℕ} (h2 : 2^t ∣ n+1) :
    2^t * (T^[t] n + 1) = 3^t * (n+1) := by
  induction t generalizing n with
  | zero => simp
  | succ t ih =>
    have h : 2 ∣ n+1 := dvd_trans (dvd_pow_self _ (by omega)) h2
    have he : ¬Even n := by rw [Nat.even_iff];omega
    have heq : 2*(T n+1) = 3*(n+1) := by have := peel_odd he;omega
    have hnext : 2^t ∣ T n + 1 := by
      apply Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2)
      rw [heq,← pow_succ' 2]
      exact dvd_mul_of_dvd_right h2 _
    rw [Function.iterate_succ_apply,pow_succ' 2,mul_assoc,ih hnext,mul_left_comm,heq,
      pow_succ 3,mul_assoc]

lemma dyadic_cap {m k N : ℕ} (hm : m < 2^k*N) : T^[k] m < 3^(odds k m)*N := by
  induction k generalizing m N with
  | zero => simpa using hm
  | succ k ih =>
    rw [pow_succ',mul_assoc] at hm
    rw [Function.iterate_succ_apply,odds_succ]
    by_cases he : Even m
    · rw [if_pos he,add_zero]
      exact ih (by have := peel_even he; omega)
    rw [if_neg he,pow_succ,mul_assoc]
    apply ih
    rw [mul_left_comm]
    have := peel_odd he
    omega

lemma dyadic_zero (k N : ℕ) : odds k (2^k*N) = 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ',mul_assoc,odds_succ,if_pos (even_two_mul _),add_zero]
    rw [T,if_pos (even_two_mul _),Nat.mul_div_cancel_left _ (by decide : 0<2)]
    exact ih

lemma more_ones {m n t j : ℕ} (h2 : 2^t ∣ n+1) (hm : m<n)
    (hf : T^[j] m = T^[t] n) : t < odds j m := by
  by_contra! h
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le h
  have hu := odd_cap j m
  rw [hf] at hu
  have hv := forced_odd h2
  rw [hk, pow_add,pow_add,← hk] at hv
  have hg : 2^k * (m+1) < 3^k * (n+1) :=
    Nat.mul_lt_mul_of_le_of_lt (Nat.pow_le_pow_left (by decide) _)
      (by omega) (by positivity)
  have hx := Nat.mul_lt_mul_of_pos_left hg (show 0 < 3^(odds j m) by positivity)
  have hy := Nat.mul_le_mul_left (2^k) hu
  rw [mul_left_comm _ _ (m+1),← mul_assoc _ _ (n+1)] at hx
  rw [← mul_assoc, mul_comm (2^k)] at hy
  exact (hx.trans_eq hv.symm).not_ge hy

/-- The affine contribution of a putative smaller merger is controlled by
the initial k-step dyadic block, where k is the surplus length of its arm. -/
lemma merge_cap {m n t k d N : ℕ} (h2 : 2^t ∣ n+1)
    (he : T^[k+t] m = T^[t] n) (hn : n = 3^d * N)
    (hq : odds (k+t) m = t+d) : 2^k*N ≤ m := by
  by_contra! hm
  have hv := forced_odd h2
  have hc := affine_cap t (T^[k] m)
  rw [← Function.iterate_add_apply,add_comm t k,he,hv] at hc
  have hu := Nat.mul_lt_mul_of_pos_left (dyadic_cap hm)
    (show 0 < 3^(odds t (T^[k] m)) by positivity)
  rw [← mul_assoc,← pow_add,add_comm (odds t (T^[k] m)),← odds_cat,hq,pow_add,
    mul_assoc,← hn] at hu
  rw [mul_add, mul_one] at hc
  omega

lemma merge_strict {m n t k d N : ℕ} (hm : m < n)
    (h2 : 2^t ∣ n+1) (he : T^[k+t] m = T^[t] n) (hn : n = 3^d * N)
    (hq : odds (k+t) m = t+d) : m ≤ 2^k*N := by
  by_contra! hm'
  have hc : 2^k < 3^d := Nat.lt_of_mul_lt_mul_right (by rw [← hn];exact hm'.trans hm)
  have hs := Nat.mul_lt_mul_of_pos_left hc (show 0<3^t by positivity)
  have hlo := lower (k+t) m
  rw [he,hq,pow_add,pow_add] at hlo
  have hy := Nat.mul_le_mul_left (3^t*3^d) (show 2^k*N+1 ≤ m from hm')
  have hb := hy.trans hlo
  rw [mul_add, mul_one, show 3^t*3^d*(2^k*N) = 2^k*(3^t*n) by rw [hn];ring] at hb
  have hv := Nat.mul_le_mul_left (2^k) (le_of_eq (forced_odd h2))
  rw [← mul_assoc,mul_add,mul_one,mul_add (3^t),mul_one,mul_add] at hv
  rw [mul_comm (3^t) (2^k)] at hs
  omega

/-- For a start whose first t shortcut steps are forced odd, a smaller
start can merge at its t-th state only after *strictly more* than t+b
odd departures, where 3^b divides the original start. -/
theorem merge_barrier {m n t j b : ℕ} (h2 : 2^t ∣ n+1) (h3 : 3^b ∣ n)
    (hm : m < n) (he : T^[j] m = T^[t] n) : t+b < odds j m := by
  have h := more_ones h2 hm he
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (h.le.trans (odds_le _ _))
  rw [hk,add_comm t k] at he h ⊢
  by_contra! hu
  obtain ⟨d,hq⟩ := Nat.exists_eq_add_of_le h.le
  obtain ⟨N,hn⟩ := (Nat.pow_dvd_pow 3 (show d ≤ b by omega)).trans h3
  have eq : m = 2^k*N := (merge_strict hm h2 he hn hq).antisymm (merge_cap h2 he hn hq)
  rw [odds_cat,eq,dyadic_zero,zero_add] at h
  exact h.not_ge (odds_le _ _)

/-- Congruence witnesses are explicit and can be repeated at spacing 6^d. -/
theorem barrier_residue {d : ℕ} (hd : 0 < d) :
    ∃ n : ℕ, 1 < n ∧ n < 6^d ∧ 2^d ∣ n+1 ∧ 3^d ∣ n := by
  have hc := Nat.Coprime.pow d d (by decide : Nat.Coprime 2 3)
  let v := Nat.chineseRemainder hc (2^d - 1) 0
  have hv : 2^d ∣ v.val+1 := by
    refine ((v.property.1.add_right 1).dvd_iff (dvd_refl _)).mpr ?_
    rw [Nat.sub_add_cancel (Nat.succ_le_of_lt (by positivity : 0 < (2:ℕ)^d))]
  have hu := Nat.modEq_zero_iff_dvd.mp v.property.2
  refine ⟨v.val,?_,?_,hv,hu⟩
  · have h2 : 2 ∣ v.val + 1 := (dvd_pow_self _ hd.ne').trans hv
    have h3 : 3 ∣ v.val := (dvd_pow_self _ hd.ne').trans hu
    omega
  rw [show (6:ℕ) = 2*3 by decide,mul_pow]
  exact Nat.chineseRemainder_lt_mul hc _ _ (by positivity) (by positivity)

theorem no_shortcut_merge {d n : ℕ} (h2 : 2^d ∣ n+1) (h3 : 3^d ∣ n)
    {m : ℕ} (hm : m < n) {t j : ℕ} (ht : t ≤ d) (hj : j ≤ t+d) :
    T^[j] m ≠ T^[t] n := by
  intro he
  exact (merge_barrier ((Nat.pow_dvd_pow 2 ht).trans h2) h3 hm he).not_ge
    ((odds_le _ _).trans hj)

/-- Normalize a proposed meeting point, stepping through a forced halving
when necessary, so the two ordinary arms become shortcut arms. -/
def reduced (y : ℕ) := if Even y then y/2 else y

lemma ordinary_represent (x p : ℕ) :
    ∃ j : ℕ, (p = j+odds j x ∧ collatzStep^[p] x = T^[j] x) ∨
      (p+1 = j+odds j x ∧ Even (collatzStep^[p] x) ∧ collatzStep^[p] x / 2 = T^[j] x) := by
  induction p with
  | zero => exact ⟨0, Or.inl ⟨by simp,rfl⟩⟩
  | succ p ih =>
    obtain ⟨j,⟨hp,hj⟩|⟨hp,he,hj⟩⟩ := ih
    · by_cases he : Even (T^[j] x)
      · refine ⟨j+1,Or.inl ⟨?_,?_⟩⟩
        · rw [odds_last,if_pos he];omega
        rw [Function.iterate_succ_apply',Function.iterate_succ_apply',hj,collatzStep,T,
          if_pos he,if_pos he]
      · refine ⟨j+1,Or.inr ⟨?_,?_,?_⟩⟩
        · rw [odds_last,if_neg he];omega
        · rw [Function.iterate_succ_apply',hj,collatzStep,if_neg he]
          rw [Nat.even_iff] at he ⊢;omega
        rw [Function.iterate_succ_apply',Function.iterate_succ_apply',hj,collatzStep,T,
          if_neg he,if_neg he]
    · exact ⟨j,Or.inl ⟨hp,by rw [Function.iterate_succ_apply',collatzStep,if_pos he,hj]⟩⟩

lemma ordinary_reduce (x p : ℕ) :
    ∃ j : ℕ, p ≤ j + odds j x ∧ j + odds j x ≤ p+1 ∧ T^[j] x = reduced (collatzStep^[p] x) := by
  obtain ⟨j,⟨hp,hj⟩|⟨hp,he,hj⟩⟩ := ordinary_represent x p
  · rw [hj,reduced]
    split
    next he =>
      refine ⟨j+1,?_,?_,?_⟩
      · rw [odds_last,if_pos he];omega
      · rw [odds_last,if_pos he];omega
      rw [Function.iterate_succ_apply',T,if_pos he]
    exact ⟨j,by omega,by omega,rfl⟩
  exact ⟨j,by omega,by omega,by rw [reduced,if_pos he,hj]⟩

lemma forced_odds {n d : ℕ} (h2 : 2^d ∣ n+1) : odds d n = d := by
  induction d generalizing n with
  | zero => simp
  | succ d ih =>
    have h : 2 ∣ n+1 := dvd_trans (dvd_pow_self _ (by omega)) h2
    have he : ¬Even n := by rw [Nat.even_iff];omega
    have heq : 2*(T n+1) = 3*(n+1) := by have := peel_odd he;omega
    have hnext : 2^d ∣ T n + 1 := by
      apply Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2)
      rw [heq,← pow_succ' 2]
      exact dvd_mul_of_dvd_right h2 _
    rw [odds_succ,if_neg he,ih hnext]

theorem no_ordinary_merge {d b n : ℕ} (h2 : 2^d ∣ n+1) (h3 : 3^b ∣ n)
    {m : ℕ} (hm : m < n) {p q : ℕ} (hp : p < 2*d) (hq : q ≤ p + 2*b) :
    collatzStep^[q] m ≠ collatzStep^[p] n := by
  intro he
  obtain ⟨j,_,hj,hm'⟩ := ordinary_reduce m q
  obtain ⟨t,ht',ht,hn'⟩ := ordinary_reduce n p
  rw [he,← hn'] at hm'
  have htd : t ≤ d := by
    by_contra! hh
    obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le hh.le
    rw [hr,odds_cat,forced_odds h2] at ht
    omega
  have hg := merge_barrier ((Nat.pow_dvd_pow 2 htd).trans h2) h3 hm hm'
  have := odds_le j m
  have := odds_le t n
  omega

/-- At every positive depth d an entire progression obstructs *all*
ordinary meetings at depths below 2d with smaller starting values,
including those where the smaller arm has up to 2d extra steps. -/
theorem hard_progression {d : ℕ} (hd : 0 < d) :
    ∃ n : ℕ, 1 < n ∧ n < 6^d ∧ ∀ k m : ℕ, m < n + 6^d*k →
      ∀ p q : ℕ, p < 2*d → q ≤ p + 2*d →
      collatzStep^[q] m ≠ collatzStep^[p] (n + 6^d*k) := by
  obtain ⟨n,h,h',h2,h3⟩ := barrier_residue hd
  refine ⟨n,h,h',fun k m hm p q hp hq ↦ no_ordinary_merge (d:=d) (b:=d) ?_ ?_ hm hp hq⟩
  · rw [add_right_comm]
    exact dvd_add h2 (dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd (by decide) _) _)
  exact dvd_add h3 (dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd (by decide) _) _)

end
end CollatzVisits

