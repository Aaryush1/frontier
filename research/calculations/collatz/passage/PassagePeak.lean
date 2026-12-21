import PassageBounds
/-!
# A maximal Gaussian inequality for shortcut parity counts

A dyadic block of an odd progression has the fair parity law. Starting
from score s, give +z to an odd bit and −z to an even one. Induct on the
deadline to bound the chance of ever attaining the score b.
-/
open Finset Real
namespace CollatzVisits.Passage
noncomputable section
open scoped Classical

def walk (j x : ℕ) : ℝ := 2 * (odds j x:ℝ) - j

def point (x : ℕ) : ℝ := if Even x then -1 else 1

def peak (k : ℕ) (s z b : ℝ) (x : ℕ) : Prop := ∃ j ≤ k, b ≤ s + z * walk j x

def charge (k : ℕ) (s z b : ℝ) (x : ℕ) : ℝ := if peak k s z b x then 1 else 0

variable {x k r : ℕ} {s z b : ℝ}

lemma walk_step (j x : ℕ) : walk (j+1) x = point x + walk j (T x) := by
  rw [walk,walk,odds_succ,point]
  split <;> push_cast <;> ring

lemma charge_step (hs : s < b) (k x : ℕ) (z : ℝ) :
    charge (k+1) s z b x ≤ charge k (s+z*point x) z b (T x) := by
  rw [charge,charge]
  split
  · rename_i h
    obtain ⟨j,hj,hb⟩ := h
    cases j with
    | zero =>
      simp [walk] at hb
      exact False.elim (not_le_of_gt hs hb)
    | succ j =>
      rw [if_pos (show peak k (s+z*point x) z b (T x) from
        ⟨j,by omega,by rw [walk_step] at hb;linarith⟩)]
  split <;> norm_num

lemma fair_exp (s z b : ℝ) (k r : ℕ) :
    2^r * exp (s-z-b+k*(z^2/2)) + 2^r * exp (s+z-b+k*(z^2/2)) ≤
    2^(r+1) * exp (s-b+((k:ℝ)+1)*(z^2/2)) := by
  let a := s-b+k*(z^2/2)
  rw [show s-z-b+k*(z^2/2) = a+ -z by unfold a;ring,
      show s+z-b+k*(z^2/2) = a+z by unfold a;ring,
      show s-b+((k:ℝ)+1)*(z^2/2) = a+z^2/2 by unfold a;ring,
      exp_add a (-z),exp_add a z,exp_add a (z^2/2),pow_succ (2:ℝ) r]
  have h := mul_le_mul_of_nonneg_left (cosh_le_exp_half_sq z)
    (by positivity : 0 ≤ (2:ℝ)^r * exp a)
  rw [cosh_eq] at h
  linarith

lemma charge_block (k : ℕ) (s z b : ℝ) (hr : k ≤ r)
    {u : ℕ → ℕ} (hu : Twins.line u) :
    ∑ i ∈ range (2^r), charge k s z b (u i) ≤ 2^r * exp (s-b+k*(z^2/2)) := by
  induction k generalizing r s u with
  | zero =>
    by_cases hs : s < b
    · have he (x : ℕ) : charge 0 s z b x = 0 := by
        rw [charge,if_neg]
        simp [peak,walk,hs]
      simp only [he,sum_const_zero]
      positivity
    apply (sum_le_sum (g:=fun _ => (1:ℝ)) (fun i _ => by rw [charge];split <;> norm_num)).trans
    simp only [sum_const,card_range,nsmul_eq_mul,mul_one,Nat.cast_pow,Nat.cast_ofNat]
    exact le_mul_of_one_le_right (by positivity) (one_le_exp_iff.mpr (by push_cast;linarith))
  | succ k ih =>
    by_cases hs : s < b
    · obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
      let bill (d : ℕ) := ∑ i ∈ range (2^r), charge (k+1) s z b (u (2*i+d))
      have hd (d : ℕ) : bill d ≤ 2^r * exp (s+z*point (u d)-b+k*(z^2/2)) := by
        apply le_trans _ (ih _ (by omega : k ≤ r) (hu.step d))
        apply sum_le_sum
        intro i _
        have hp : point (u (2*i+d)) = point (u d) := by
          simp only [point,show Even (u (2*i+d)) ↔ Even (u d) from hu.parity d i]
        exact (charge_step hs k _ z).trans (by rw [hp];exact le_rfl)
      rw [pow_succ' (2:ℕ),Twins.pair_split,Nat.cast_succ]
      apply (add_le_add (hd 0) (hd 1)).trans
      by_cases he : Even (u 0)
      · simp only [point,he,hu.split.mp he,if_true,if_false,mul_neg,mul_one,
                   ←sub_eq_add_neg]
        exact fair_exp s z b k r
      have ho : Even (u 1) := by by_contra h; exact he (hu.split.mpr h)
      simp only [point,he,ho,if_true,if_false,mul_neg,mul_one,←sub_eq_add_neg]
      rw [add_comm]
      exact fair_exp s z b k r
    apply (sum_le_sum (g:=fun _ => (1:ℝ)) (fun i _ => by rw [charge];split <;> norm_num)).trans
    simp only [sum_const,card_range,nsmul_eq_mul,mul_one,Nat.cast_pow,Nat.cast_ofNat]
    exact le_mul_of_one_le_right (by positivity)
      (one_le_exp_iff.mpr (add_nonneg (by linarith) (by positivity)))

end
end CollatzVisits.Passage
