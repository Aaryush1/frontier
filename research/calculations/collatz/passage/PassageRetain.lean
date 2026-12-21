import PassageAlive
/-!
# Quantitative survival for the stopped gap process

Use a cubic polynomial combining the first and third moments. A second
test gives an exponential bound for closing a large gap quickly.
-/
open Finset Real
namespace CollatzVisits.Passage
noncomputable section

def cubic (R : ℝ) (k d : ℕ) := (d:ℝ) * (d^2 + 3*k - 3*R^2)

def live (d : ℕ) := if d=0 then (0:ℝ) else 1

def tilt (z : ℝ) (k d : ℕ) := exp ((k:ℝ)*(z^2/2)-z*d)

def retain (d k : ℕ) :=
  max ((d:ℝ)/√((d:ℝ)^2+3*k)) (1-exp (-(d:ℝ)^2/(2*k)))

variable {u v : ℕ → ℕ} {R : ℝ} {d k : ℕ}

lemma cubic_probe (R : ℝ) (k d : ℕ) (u v : ℕ → ℕ) (hu : Twins.line u) (hv : Twins.line v) :
    probe (cubic R 0) k d u v ≤ 2^k * cubic R k d := by
  induction k generalizing d u v with
  | zero => simp [probe,stopped]
  | succ k ih =>
    cases d with
    | zero => simp [probe,stopped_zero,cubic]
    | succ d =>
      apply probe_step hu hv ih
      · unfold cubic
        push_cast
        linarith [Nat.cast_nonneg (α:=ℝ) d]
      unfold cubic
      push_cast
      exact le_of_eq (by ring)

lemma cubic_low (hr : 0 ≤ R) (d : ℕ) : -(2*R^3) * live d ≤ cubic R 0 d := by
  by_cases hd : d = 0
  · simp [hd,live,cubic]
  rw [live,if_neg hd,cubic,Nat.cast_zero]
  linarith [mul_nonneg (sq_nonneg ((d:ℝ)-R)) (by positivity : 0 ≤ (d:ℝ)+2*R)]

lemma survival_linear (hk : 0 < k) (hu : Twins.line u) (hv : Twins.line v) (d : ℕ) :
    2^k * ((d:ℝ)/√((d:ℝ)^2+3*k)) ≤ probe live k d u v := by
  let R := √((d:ℝ)^2+3*k)
  have hr : 0 < R := by unfold R;positivity
  have hh : R^2 = (d:ℝ)^2+3*k := sq_sqrt (by positivity)
  have ht : -(2*R^3)*probe live k d u v ≤ 2^k*cubic R k d := by
    apply le_trans _ (cubic_probe R k d u v hu hv)
    rw [probe,probe,mul_sum]
    exact sum_le_sum (fun _ _ => cubic_low hr.le _)
  change 2^k * ((d:ℝ)/R) ≤ _
  rw [←mul_div_assoc,div_le_iff₀ hr]
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 2*R^2)
  rw [cubic,←hh] at ht
  linarith

lemma tilt_probe (z : ℝ) (k d : ℕ) (u v : ℕ → ℕ) (hu : Twins.line u) (hv : Twins.line v) :
    probe (tilt z 0) k d u v ≤ 2^k * tilt z k d := by
  induction k generalizing d u v with
  | zero => simp [probe,stopped]
  | succ k ih =>
    cases d with
    | zero =>
      simp only [probe,stopped_zero,tilt,Nat.cast_zero,zero_mul,mul_zero,sub_zero,
                 exp_zero,sum_const,card_range,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat,mul_one]
      exact le_mul_of_one_le_right (by positivity) (one_le_exp_iff.mpr (by positivity))
    | succ d =>
      apply probe_step hu hv ih
      · rw [tilt,tilt,exp_le_exp,Nat.cast_succ k]
        nlinarith
      let a := (k:ℝ)*(z^2/2)-z*(d+1)
      unfold tilt
      push_cast
      rw [show (k:ℝ)*(z^2/2)-z*d = a+z by unfold a;ring,
          show (k:ℝ)*(z^2/2)-z*(d+2) = a+ -z by unfold a;ring,
          show ((k:ℝ)+1)*(z^2/2)-z*(d+1) = a+z^2/2 by unfold a;ring,
          exp_add a z,exp_add a (-z),exp_add a (z^2/2)]
      have he := mul_le_mul_of_nonneg_left (cosh_le_exp_half_sq z) (exp_pos a).le
      rw [cosh_eq] at he
      linarith

lemma survival_exp (hk : 0 < k) (hu : Twins.line u) (hv : Twins.line v) (d : ℕ) :
    2^k * (1-exp (-(d:ℝ)^2/(2*k))) ≤ probe live k d u v := by
  let z := (d:ℝ)/k
  have he : tilt z k d = exp (-(d:ℝ)^2/(2*k)) := by
    unfold tilt z
    congr 1
    field_simp
    ring
  have h (x : ℕ) : (1:ℝ) ≤ live x + tilt z 0 x := by
    by_cases hx : x=0
    · simp [hx,live,tilt]
    rw [live,if_neg hx]
    exact le_add_of_nonneg_right (exp_pos _).le
  have hh : 2^k ≤ probe live k d u v + probe (tilt z 0) k d u v := by
    rw [probe,probe,←sum_add_distrib]
    exact le_trans (by simp) (sum_le_sum (fun _ _ => h _))
  rw [←he]
  linarith [tilt_probe z k d u v hu hv]

theorem survival (hk : 0 < k) (hu : Twins.line u) (hv : Twins.line v) (d : ℕ) :
    2^k * retain d k ≤ probe live k d u v := by
  rw [retain,mul_max_of_nonneg _ _ (by positivity : 0 ≤ (2:ℝ)^k)]
  exact max_le (survival_linear hk hu hv d) (survival_exp hk hu hv d)

end
end CollatzVisits.Passage
