import PhaseSums

/-!
# A quadratic penalty for changing the logarithmic time

On the two outgoing edges the deviation changes by +1 and -1.
One odd departure is spent on just one edge. The factor 4 leaves
enough slack to pay for replacing harmonic weights on both edges.
-/
open Finset Real CollatzConjecture
namespace CollatzVisits.Transfer
open CollatzVisits.Twins
noncomputable section


def charge (Q m t j l : ℕ) : ℝ :=
  (((l:ℝ)-m+2*j)^2 + 4*((t:ℝ)-j))/(Q:ℝ)^2

lemma charge_balance (Q m t j l : ℕ) :
    charge Q m t j l + charge Q m t (j+1) l + 2*(1/(Q:ℝ)^2) =
    2*charge Q m t j (l+1) := by
  unfold charge
  push_cast
  ring

variable {Q m t j l : ℕ}

lemma charge_near_zero (hq : 0 < Q) (hm : 8*Q^4 ≤ m) (ht : t ≤ Q^4)
    (hj : j ≤ t) (hl : l ≤ 4*Q^4) : (Q:ℝ)^3 ≤ charge Q m t j l := by
  have e : (l:ℝ) + 2*j + Q^4 ≤ m := by
    exact_mod_cast (show l + 2*j + Q^4 ≤ m by omega)
  have le : (j:ℝ) ≤ t := by exact_mod_cast hj
  have h : (Q:ℝ)^4 ≤ -((l:ℝ)-m+2*j) := by linarith
  have h2 : (Q:ℝ)^3 ≤ (Q:ℝ)^4 :=
    pow_le_pow_right₀ (by exact_mod_cast hq) (by decide)
  have h3 : (Q:ℝ)^2 ≤ (Q:ℝ)^4 :=
    pow_le_pow_right₀ (by exact_mod_cast hq) (by decide)
  have hh := mul_self_le_mul_self (by positivity) h
  unfold charge
  rw [le_div_iff₀ (by positivity)]
  apply (mul_le_mul h2 h3 (by positivity) (by positivity)).trans
  linarith

lemma charge_initial (hq : 0 < Q) (ht : t ≤ Q^4) :
    charge Q m t 0 m ≤ 4*(Q:ℝ)^2 := by
  unfold charge
  rw [div_le_iff₀ (by positivity)]
  push_cast
  have hh : (t:ℝ) ≤ Q^4 := by exact_mod_cast ht
  linarith

lemma charge_terminal (hq : 0 < Q) (ht : 2*t ≤ m) (l : ℕ) :
    |(l:ℝ)-↑(m-2*t)| ≤ charge Q m t t l + (Q:ℝ)^2 := by
  unfold charge
  rw [Nat.cast_sub ht,Nat.cast_mul,Nat.cast_ofNat,sub_self,mul_zero,add_zero,
    show (l:ℝ)-(m-2*t) = (l:ℝ)-m+2*t by ring]
  apply le_of_mul_le_mul_right _ (pow_pos (by positivity : (0:ℝ) < Q) 2)
  rw [add_mul,div_mul_cancel₀ _ (by positivity)]
  set z := (l:ℝ) - m + 2*t
  rcases le_total 0 z with h|h
  · rw [abs_of_nonneg h]
    nlinarith [sq_nonneg (z-(Q:ℝ)^2),sq_nonneg z,sq_nonneg ((Q:ℝ)^2)]
  rw [abs_of_nonpos h]
  nlinarith [sq_nonneg (z+(Q:ℝ)^2),sq_nonneg z,sq_nonneg ((Q:ℝ)^2)]

def envelope (F : Process) (Q m t j : ℕ) (v : R3 j) :=
  max 0 ((range (m+1)).sup' ⟨0,mem_range.mpr (by omega)⟩
    (fun l ↦ F j v l - charge Q m t j l))

lemma envelope_pos (F : Process) (Q m t j : ℕ) (v : R3 j) :
    0 ≤ envelope F Q m t j v := le_max_left _ _

lemma le_envelope (F : Process) (Q m t j : ℕ) (v : R3 j) (hl : l ≤ m) :
    F j v l - charge Q m t j l ≤ envelope F Q m t j v :=
  (le_sup' (s:=range (m+1)) (fun k ↦ F j v k - charge Q m t j k)
    (mem_range.mpr (Nat.lt_succ_of_le hl))).trans (le_max_right _ _)

lemma envelope_le {F : Process} {v : R3 j} {b : ℝ} (hb : 0 ≤ b)
    (hl : ∀ l ≤ m, F j v l - charge Q m t j l ≤ b) :
    envelope F Q m t j v ≤ b :=
  max_le hb (sup'_le _ _ (fun l h ↦ hl l (Nat.lt_succ_iff.mp (mem_range.mp h))))

variable {F : Process}

lemma Dynamics.start (hq : 0 < Q) (ht : t ≤ Q^4) (F : Process) (m : ℕ) :
    F 0 0 m ≤ envelope F Q m t 0 0 + 4*(Q:ℝ)^2 := by
  linarith [le_envelope F Q m t 0 0 (le_refl m),charge_initial (m:=m) hq ht]

lemma Dynamics.finish (d : Dynamics Q F) (hq : 0 < Q) (ht : 2*t ≤ m) (v : R3 t) :
    envelope F Q m t t v ≤ F t v (m-2*t) + (Q:ℝ)^2 := by
  apply envelope_le (add_nonneg (d.size _ _ _).1 (by positivity))
  intro l _
  have h := (le_abs_self _).trans ((d.lip t v l (m-2*t)).trans (charge_terminal hq ht l))
  linarith

lemma Dynamics.advance (d : Dynamics Q F) (hq : 0 < Q)
    (hm : 8*Q^4 ≤ m) (ht : t ≤ Q^4) (hj : j < t) (v : R3 j) :
    2*envelope F Q m t j v - envelope F Q m t j (halve v) ≤
      envelope F Q m t (j+1) (grow v) := by
  have p₀ := envelope_pos F Q m t j (halve v)
  have p₁ := envelope_pos F Q m t (j+1) (grow v)
  suffices envelope F Q m t j v ≤
      (envelope F Q m t j (halve v) + envelope F Q m t (j+1) (grow v))/2 by linarith
  apply envelope_le (by linarith)
  intro l hl
  by_cases low : l ≤ 4*Q^4
  · linarith [(d.size j v l).2,charge_near_zero hq hm ht hj.le low]
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : l ≠ 0)
  have e := (abs_le.mp (d.evolve j v k (by omega))).1
  have h₀ := le_envelope F Q m t j (halve v) (l:=k) (by omega)
  have h₁ := le_envelope F Q m t (j+1) (grow v) (l:=k) (by omega)
  linarith [charge_balance Q m t j k]

end
end CollatzVisits.Transfer
