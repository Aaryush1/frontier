import WindowSurvival
/-!
# A Gaussian bound on early simultaneous meetings

At an active step the difference of heights changes by ±1 with
reflection at zero. The function exp(-z × height) gains a factor of
at most cosh z in expectation. Apply this to two labels whose
heights initially differ by m.
-/
open Real
namespace CollatzVisits.Twins
noncomputable section

lemma exp_step {z : ℝ} (hz : 0 ≤ z) (w : ℝ) (s : S) :
    (exp (w - z * height (left s)) + exp (w - z * height (right s))) / 2 ≤
      exp (w + z^2/2 - z * height s) := by
  obtain ⟨m,k⟩ := s
  by_cases hk : k % 2 = 0
  · simp only [height,left,right,hk,if_true,add_self_div_two]
    exact exp_le_exp.mpr (by nlinarith)
  cases m with
  | zero =>
    simp only [height,left,right,hk,if_false,if_true,Nat.zero_add,Nat.cast_one,Nat.cast_zero,add_self_div_two]
    exact exp_le_exp.mpr (by nlinarith)
  | succ m =>
    simp only [height,left,right,hk,if_false,Nat.succ_ne_zero,Nat.succ_sub_one,Nat.cast_succ]
    let y := w - z*((m:ℝ)+1)
    rw [show w - z*((m:ℝ)+1+1) = y + -z by unfold y;ring,
        show w - z*(m:ℝ) = y + z by unfold y;ring,
        show w + z^2/2 - z*((m:ℝ)+1) = y + z^2/2 by unfold y;ring]
    simp only [exp_add]
    have h := mul_le_mul_of_nonneg_left (cosh_le_exp_half_sq z) (exp_pos y).le
    rw [cosh_eq] at h
    linarith

lemma exponential {z : ℝ} (hz : 0 ≤ z) (n : ℕ) (s : S) :
    1 - exp ((n:ℝ)*(z^2/2) - z * height s) ≤ run n live s := by
  induction n generalizing s with
  | zero =>
    by_cases hs : s = (0,0)
    · simp [hs,height]
    rw [run_zero,live_of_ne hs]
    linarith [exp_pos (((0:ℕ):ℝ)*(z^2/2) - z*height s)]
  | succ n ih =>
    rw [run_succ,Nat.cast_succ,add_mul,one_mul]
    linarith [ih (left s),ih (right s),exp_step hz (n*(z^2/2)) s]

theorem early {n : ℕ} (hn : 0 < n) (s : S) :
    1 - exp (-(height s)^2 / (2*n)) ≤ run n live s := by
  have he : 0 < (n:ℝ) := by positivity
  have h := exponential (div_nonneg (height_nonneg s) he.le) n s
  rwa [show (n:ℝ)*((height s/n)^2/2) - (height s/n)*height s =
    -(height s)^2 / (2*n) by field_simp;ring] at h

end
end CollatzVisits.Twins
namespace CollatzVisits.Windows
noncomputable section

theorem early {m n H : ℕ} (hh : 2^m ≤ H) (hn : 0 < n) :
    1 - exp (-(m:ℝ)^2 / (2*n)) ≤ batch (m+n) (seen multiple) (window H) := by
  apply window.propagate hh
  intro D hd
  obtain ⟨p,hp,h0⟩ := hd.point 0 (by omega)
  obtain ⟨q,hq,h1⟩ := hd.point m (by omega)
  have hx : Twins.height (link p q) = m := by simp [Twins.height,link,h0,h1]
  have h := (Twins.early hn _).trans (chance_gap hp hq (by omega) n)
  rwa [hx] at h

end
end CollatzVisits.Windows
