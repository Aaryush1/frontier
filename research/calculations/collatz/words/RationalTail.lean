import EscapeDigits

/-!
# An explicit tail estimate under exponential growth

In blocks of J steps the relative correction is bounded by a geometric
series. Retaining the remainder of the current block gives a telescoping
rational upper bound with no need to interchange infinite sums.
-/

namespace CollatzAlphabet.Digits
open Filter CollatzVisits
open scoped Topology

def HasRatio (x : ℕ) (L : ℝ) : Prop :=
  Tendsto (fun n => (scaled x n:ℝ)) atTop (𝓝 L)

noncomputable def reserve (J t : ℕ) : ℝ := (2*(J:ℝ) - (t%J:ℕ)) / 2^(t/J)

variable {x t J : ℕ} {q : ℝ}

lemma reserve_nonneg (hJ : 0 < J) (t : ℕ) : 0 ≤ reserve J t := by
  have hm : (t%J:ℕ) ≤ 2*J := by have := Nat.mod_lt t hJ; omega
  exact div_nonneg (sub_nonneg.mpr (by exact_mod_cast hm)) (by positivity)

lemma reserve_step (hJ : 0 < J) (t : ℕ) :
    1/(2:ℝ)^(t/J) + reserve J (t+1) = reserve J t := by
  have he := Nat.div_add_mod' t J
  have he' := Nat.div_add_mod' (t+1) J
  have hm := Nat.mod_lt t hJ
  unfold reserve
  by_cases hl : t%J+1 < J
  · have hd : (t+1)/J = t/J := Nat.div_eq_of_lt_le (by omega) (by rw [Nat.succ_mul];omega)
    rw [hd] at he'
    rw [hd,show (t+1)%J = t%J+1 by omega]
    push_cast
    ring
  have hd : (t+1)/J = t/J+1 :=
    Nat.div_eq_of_lt_le (by rw [Nat.succ_mul];omega) (by rw [Nat.succ_mul,Nat.succ_mul];omega)
  rw [hd,Nat.succ_mul] at he'
  rw [hd,pow_succ,show (t+1)%J=0 by omega]
  have hj : (J:ℝ)=(t%J:ℕ)+1 := by exact_mod_cast (show J=t%J+1 by omega)
  rw [hj]
  push_cast
  ring

lemma scaled_cap (h : HasRatio x q) (t : ℕ) : (scaled x t:ℝ) ≤ q := by
  have hl : (scaled x t:ℝ) ≤ q := by
    apply ge_of_tendsto h
    filter_upwards [eventually_ge_atTop t] with n hn
    exact_mod_cast scaled_mono x hn
  exact hl

lemma ratio_error (h : HasRatio x q) (hq : 0 < q) (hJ : 0 < J)
    (hf : ∀ n ≥ t, 2^(n/J) ≤ T^[n] x) :
    (2:ℝ)^(t/J) * |q - scaled x t| ≤ (2*J)*q := by
  have telescope (m : ℕ) (hm : t ≤ m) :
      scaled x m + q*reserve J m ≤ scaled x t + q*reserve J t := by
    induction m,hm using Nat.le_induction with
    | base => exact le_rfl
    | succ m hm ih =>
      have hx : (2:ℝ)^(m/J) * ((scaled x (m+1):ℝ) - scaled x m) ≤ (scaled x m:ℝ) := by
        exact_mod_cast scaled_high (hf m hm)
      have hp : (scaled x (m+1):ℝ) - scaled x m ≤ q / (2:ℝ)^(m/J) :=
        (le_div_iff₀' (by positivity)).mpr (hx.trans (scaled_cap h m))
      apply le_trans _ ih
      rw [← reserve_step hJ m,mul_add,mul_one_div]
      linarith only [hp]
  have hh : q ≤ scaled x t + q*reserve J t := by
    apply le_of_tendsto h
    filter_upwards [eventually_ge_atTop t] with m hm
    exact (le_add_of_nonneg_right (mul_nonneg hq.le (reserve_nonneg hJ m))).trans
      (telescope m hm)
  rw [abs_of_nonneg (sub_nonneg.mpr (scaled_cap h t))]
  apply (mul_le_mul_of_nonneg_left (sub_le_iff_le_add'.mpr hh)
    (by positivity : (0:ℝ) ≤ 2^(t/J))).trans
  have he : (2:ℝ)^(t/J) * (q * reserve J t) = (2*J - (t%J:ℕ))*q := by
    rw [reserve]
    field_simp
  rw [he]
  exact mul_le_mul_of_nonneg_right (sub_le_self _ (by positivity)) hq.le

end CollatzAlphabet.Digits
