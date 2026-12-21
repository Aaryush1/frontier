import JointSlope

/-!
# Elementary control of the rational denominators
-/
open Finset Real CollatzConjecture
namespace CollatzVisits.Clocks
open CollatzVisits.Twins CollatzVisits.Transfer
noncomputable section

variable {p q N H : ℕ}

lemma step_separation {x y W : ℕ} (h : 0 < y) (g : y < x) (hW : x ≤ W) :
    1 / (W:ℝ) ≤ log x - log y := by
  have xp : (0:ℝ) < x := by exact_mod_cast h.trans g
  apply (one_div_le_one_div_of_le xp (Nat.cast_le.mpr hW)).trans
  rw [← log_div (by positivity) (by positivity)]
  apply le_trans _ (one_sub_inv_le_log_of_pos (by positivity : 0 < (x:ℝ)/y))
  rw [inv_div,le_sub_iff_add_le,← add_div,div_le_iff₀ xp]
  have : (y:ℝ)+1 ≤ x := by exact_mod_cast (show y+1 ≤ x by omega)
  linarith

lemma denominator_bound (hq : 0 < q) (hp : p ≤ 2*q)
    (near : |(p:ℝ)-slope*q| ≤ 1/((N:ℝ)+1)) :
    N < 4^q := by
  have a : 2^p ≤ 4^q := by
    apply (Nat.pow_le_pow_right (by decide : 0 < 2) hp).trans
    rw [pow_mul];exact le_rfl
  have b : 3^q ≤ 4^q := Nat.pow_le_pow_left (by decide) _
  have hne : 2^p ≠ 3^q := by
    intro e
    apply ratio_ne_one p q hq
    rw [ratio,div_eq_one_iff_eq (by positivity : (3:ℝ)^q ≠ 0)]
    exact_mod_cast e
  have sep : 1/((4:ℝ)^q) ≤ |log (ratio p q)| := by
    rw [ratio,log_div (by positivity) (by positivity)]
    rcases lt_or_gt_of_ne hne with h|h
    · rw [abs_sub_comm]
      apply le_trans _ (le_abs_self _)
      exact_mod_cast step_separation (by positivity) h b
    · apply le_trans _ (le_abs_self _)
      exact_mod_cast step_separation (by positivity) h a
  have low : 1/((4:ℝ)^q) ≤ 1/((N:ℝ)+1) := by
    rw [log_ratio,abs_mul,abs_of_pos (log_pos (by norm_num : (1:ℝ)<2))] at sep
    exact sep.trans ((mul_le_of_le_one_right (abs_nonneg _)
      (by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)] : log 2 ≤ 1)).trans near)
  have := (one_div_le_one_div (by positivity) (by positivity)).mp low
  exact (show N+1 ≤ 4^q by exact_mod_cast this)

lemma near_rat {r : ℚ} (hp : 0 < N)
    (h : |slope - (r:ℝ)| ≤ 1/(((N:ℝ)+1)*r.den)) :
    r.den ≤ r.num.natAbs ∧ r.num.natAbs ≤ 2*r.den ∧
    |(r.num.natAbs:ℝ)-slope*r.den| ≤ 1/((N:ℝ)+1) := by
  have hd : (0:ℝ) < r.den := by exact_mod_cast r.den_pos
  have h' := mul_le_mul_of_nonneg_right h hd.le
  have he : (r:ℝ)*r.den = r.num := by rw [Rat.cast_def,div_mul_cancel₀ _ hd.ne']
  conv_lhs at h' => rw [←abs_of_pos hd,←abs_mul,sub_mul,he]
  rw [←div_div,div_mul_cancel₀ _ hd.ne'] at h'
  have h0 : (1:ℝ)/((N:ℝ)+1) < 1 := by rw [div_lt_one (by positivity)];simp [hp]
  have hq : (r.den:ℝ) < slope*r.den := lt_mul_of_one_lt_left hd slope_strict.1
  have h2 : slope*r.den < 2*r.den := mul_lt_mul_of_pos_right slope_strict.2 hd
  obtain ⟨hlo,hhi⟩ := abs_lt.mp (lt_of_le_of_lt h' h0)
  have ha : (r.den:ℤ) < r.num + 1 := by
    exact_mod_cast (show (r.den:ℝ) < r.num+1 by linarith)
  have hb : r.num < 2*(r.den:ℤ)+1 := by
    exact_mod_cast (show (r.num:ℝ) < 2*r.den+1 by linarith)
  refine ⟨by omega, by omega,?_⟩
  have hn : (r.num.natAbs:ℤ) = r.num := by omega
  rw [←Int.cast_natCast,hn,abs_sub_comm]
  exact h'

theorem approximation (hh : 4 ≤ H) :
    ∃ p q : ℕ, Approx p q ∧ H ≤ q ∧ q ≤ 4^H := by
  obtain ⟨r,hr,hr'⟩ := exists_rat_abs_sub_le_and_den_le slope (by positivity : 0 < 4^H)
  obtain ⟨h1,h2,h3⟩ := near_rat (by positivity) hr
  have hi := denominator_bound r.den_pos h2 h3
  have hq : H < r.den := (Nat.pow_lt_pow_iff_right (by decide : 1 < 4)).mp hi
  refine ⟨_,_,⟨hh.trans hq.le,h1,h2,r.reduced,h3.trans ?_⟩,hq.le,hr'⟩
  apply one_div_le_one_div_of_le (by exact_mod_cast r.den_pos)
  exact Nat.cast_le.mpr hr' |>.trans (le_add_of_nonneg_right (by norm_num))

end
end CollatzVisits.Clocks

#print axioms CollatzVisits.Clocks.approximation
