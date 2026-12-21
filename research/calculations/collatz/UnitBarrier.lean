import MergeBarrier
/-!
# Lifting a proposed smaller merger to a prescribed 3-adic residue

Even a start coprime to 6 can obstruct all searches of bounded radius.
In the class 1 modulo a large power of 3, any sufficiently short putative
smaller merger would lift from the ordinary 1 ↔ 2 shortcut cycle.
-/
open CollatzConjecture Finset
namespace CollatzVisits
noncomputable section

lemma lift_block (k U z : ℕ) :
    odds k (2^k * U + z) = odds k z ∧
    T^[k] (2^k * U + z) = 3^(odds k z)*U + T^[k] z := by
  induction k generalizing U z with
  | zero => simp
  | succ k ih =>
    rw [pow_succ' 2,mul_assoc,odds_succ,odds_succ,Function.iterate_succ_apply,
      Function.iterate_succ_apply]
    by_cases hz : Even z
    · have h : Even (2*(2^k*U)+z) := by rw [Nat.even_iff] at hz ⊢;omega
      rw [if_pos h,if_pos hz,add_zero,add_zero,show T (2*(2^k*U)+z) = 2^k*U + T z by
        have := peel_even h;have := peel_even hz;omega]
      exact ih _ _
    have h : ¬Even (2*(2^k*U)+z) := by rw [Nat.even_iff] at hz ⊢;omega
    rw [if_neg h,if_neg hz,show T (2*(2^k*U)+z) = 2^k*(3*U) + T z by
      rw [mul_left_comm (2^k) 3]; have := peel_odd h;have := peel_odd hz;omega,
      (ih (3*U) _).1,(ih (3*U) _).2,pow_succ,mul_assoc]
    exact ⟨rfl,rfl⟩

/-- Any successful merger carries a smaller positive residue z≤r, where
r is the original start modulo the excess power of 3. -/
lemma lift_merge {m n t k d U r : ℕ} (hd : 0 < d) (hm : m<n) (h2 : 2^t ∣ n+1)
    (he : T^[k+t] m = T^[t] n) (hn : n = 3^d * U+r)
    (hq : odds (k+t) m = t+d) :
    ∃ z : ℕ, 0 < z ∧ z ≤ r ∧ m = 2^k*U+z := by
  have hv := forced_odd h2
  have hpos : 2^k*U < m := by
    rcases lt_trichotomy m (2^k*U) with h|h|h
    · have hc := affine_cap t (T^[k] m)
      rw [← Function.iterate_add_apply,add_comm t k,he,hv,mul_add,mul_one] at hc
      have hu := Nat.mul_lt_mul_of_pos_left (dyadic_cap h)
        (show 0 < 3^(odds t (T^[k] m)) by positivity)
      rw [← mul_assoc,← pow_add,add_comm (odds t (T^[k] m)),← odds_cat,hq,pow_add,
        mul_assoc] at hu
      have hh := Nat.mul_le_mul_left (3^t) (show 3^d*U ≤ n by omega)
      omega
    · rw [odds_cat,h,dyadic_zero,zero_add] at hq
      have := odds_le t (T^[k] (2^k*U))
      omega
    exact h
  obtain ⟨z,hz⟩ := Nat.exists_eq_add_of_le hpos.le
  refine ⟨z,by omega,?_,hz⟩
  by_contra! hr
  have hc : 2^k < 3^d := Nat.lt_of_mul_lt_mul_right (show 2^k*U < 3^d*U by omega)
  have hs := Nat.mul_lt_mul_of_pos_left hc (show 0<3^t by positivity)
  have hlo := lower (k+t) m
  rw [he,hq,pow_add,pow_add] at hlo
  have hy := Nat.mul_le_mul_left (3^t*3^d) (show 2^k*U+(r+1) ≤ m by omega)
  have hb := hy.trans hlo
  rw [mul_add,show 3^t*3^d*(2^k*U) = 2^k*3^t*(3^d*U) by ring] at hb
  have hi := Nat.mul_le_mul_left (2^k) (le_of_eq hv)
  rw [← mul_assoc,mul_add,mul_one,← mul_assoc,show n+1=3^d*U+(r+1) by omega,mul_add] at hi
  rw [mul_comm (3^t) (2^k)] at hs
  have hh := Nat.mul_lt_mul_of_pos_right hs (show 0 < r+1 by omega)
  omega

lemma one_profile (k : ℕ) :
    (T^[k] 1 = 1 ∧ 2*odds k 1 = k) ∨ (T^[k] 1 = 2 ∧ 2*odds k 1 = k+1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply',odds_last]
    rcases ih with ⟨hh,h⟩|⟨hh,h⟩
    · rw [hh,if_neg (by decide : ¬Even 1)]
      exact Or.inr ⟨by decide,by omega⟩
    rw [hh,if_pos (by decide : Even 2)]
    exact Or.inl ⟨by decide,by omega⟩

/-- A 3-adic unit has the same obstruction if its residue is 1. -/
theorem unit_merge_barrier {m n t j b : ℕ} (h2 : 2^t ∣ n+1) (h3 : 3^b ∣ n-1)
    (hm : m < n) (he : T^[j] m = T^[t] n) : t+b < odds j m := by
  have h := more_ones h2 hm he
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (h.le.trans (odds_le _ _))
  rw [hk,add_comm t k] at he h ⊢
  by_contra! hu
  obtain ⟨d,hq⟩ := Nat.exists_eq_add_of_le h.le
  obtain ⟨U,hU⟩ := (Nat.pow_dvd_pow 3 (show d ≤ b by omega)).trans h3
  have hn : n = 3^d*U+1 := by omega
  obtain ⟨z,hz,hz',hm'⟩ := lift_merge (by omega : 0 < d) hm h2 he hn hq
  rw [show z=1 by omega] at hm'
  have hsl : 2^k < 3^d := Nat.lt_of_mul_lt_mul_right (show 2^k*U < 3^d*U by omega)
  have hk' : k < 2*d := by
    by_contra! hge
    have hh : 3^d ≤ (2^2)^d := Nat.pow_le_pow_left (by decide) _
    rw [← pow_mul] at hh
    exact hsl.not_ge (hh.trans (Nat.pow_le_pow_right (by decide) hge))
  obtain ⟨ho,ht⟩ := lift_block k U 1
  rw [← hm'] at ho ht
  rw [odds_cat,ho] at hq
  have hl := odds_le t (T^[k] m)
  rcases one_profile k with ⟨_,hw⟩|⟨hw,hd⟩
  · omega
  have heq : odds k 1 = d := by omega
  have hx : odds t (T^[k] m) = t := by omega
  rw [heq,hw] at ht
  have hb := lower t (T^[k] m)
  rw [hx,← Function.iterate_add_apply,add_comm t k,he,show T^[k] m = n+1 by omega,
    ← forced_odd h2,mul_add,mul_one] at hb
  have hp : 0 < 2^t := by positivity
  omega

theorem no_unit_ordinary_merge {d b n : ℕ} (h2 : 2^d ∣ n+1) (h3 : 3^b ∣ n-1)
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
  have hg := unit_merge_barrier ((Nat.pow_dvd_pow 2 htd).trans h2) h3 hm hm'
  have := odds_le j m
  have := odds_le t n
  omega

/-- For d≥2 the obstructing starts may all be chosen 1 modulo 3^d.
In particular they are odd and are coprime to 3. -/
theorem hard_unit_progression {d : ℕ} (hd : 2 ≤ d) :
    ∃ n : ℕ, 1 < n ∧ n < 6^d ∧ 2^d ∣ n+1 ∧ 3^d ∣ n-1 ∧
      ∀ k m : ℕ, m < n + 6^d*k → ∀ p q : ℕ, p < 2*d → q ≤ p + 2*d →
      collatzStep^[q] m ≠ collatzStep^[p] (n + 6^d*k) := by
  have hc := Nat.Coprime.pow d d (by decide : Nat.Coprime 2 3)
  let v := Nat.chineseRemainder hc (2^d - 1) 1
  have hv : 2^d ∣ v.val+1 := by
    refine ((v.property.1.add_right 1).dvd_iff (dvd_refl _)).mpr ?_
    rw [Nat.sub_add_cancel (Nat.succ_le_of_lt (by positivity : 0 < (2:ℕ)^d))]
  have hs : 1 < v.val := by
    have h : 4 ∣ v.val + 1 := (Nat.pow_dvd_pow 2 hd).trans hv
    omega
  have hu : 3^d ∣ v.val-1 := (Nat.modEq_iff_dvd' hs.le).mp v.property.2.symm
  refine ⟨v.val,hs,?_,hv,hu,fun k m hm p q hp hq ↦
    no_unit_ordinary_merge (d:=d) (b:=d) ?_ ?_ hm hp hq⟩
  · rw [show (6:ℕ) = 2*3 by decide,mul_pow]
    exact Nat.chineseRemainder_lt_mul hc _ _ (by positivity) (by positivity)
  · rw [add_right_comm]
    exact dvd_add hv (dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd (by decide) _) _)
  rw [show v.val+6^d*k-1=v.val-1 + 6^d*k by omega]
  exact dvd_add hu (dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd (by decide) _) _)

end
end CollatzVisits

