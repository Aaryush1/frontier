import WindowWarm
/-!
# Upper bounds for the expected excess population

Starting from H≤2^m consecutive labels, 200 m initial turns suffice to
make the remaining cost O(m). The average number of additional endpoints
after n turns is then O(m/√n) for n at least 400 m.
-/
open Real
namespace CollatzVisits.Windows
noncomputable section

theorem reduced : ∃ C : ℝ, 1 ≤ C ∧ ∀ (m H n : ℕ), 0 < H → H ≤ 2^m →
    √((n:ℝ)+1) * batch (200*m+n) (seen excess) (window H) ≤ C * ((m:ℝ)+1) := by
  obtain ⟨C,hc,hC⟩ := Twins.walk_tail
  have hc' : 0 ≤ C := by linarith
  refine ⟨1100000000*C,by linarith,fun m H n hp hh => ?_⟩
  have he := charge_after (200*m) n hc' (hC n) (valid_window H) (window_nonempty hp)
  exact he.trans ((mul_le_mul_of_nonneg_left (tariff_window hh) hc').trans
    (by exact le_of_eq (by ring)))

theorem population_upper : ∃ C : ℝ, 1 ≤ C ∧ ∀ m H n : ℕ, 0 < m → 0 < H →
    H ≤ 2^m → 400*m ≤ n →
    √((n:ℝ)+1) * batch n (seen excess) (window H) ≤ C * m := by
  obtain ⟨C,hc,hC⟩ := reduced
  refine ⟨4*C,by linarith,fun m H n hm hp hh hn => ?_⟩
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show 200*m ≤ n by omega)
  have hj : 200*(m:ℝ) ≤ j := by exact_mod_cast (show 200*m ≤ j by omega)
  have hx : √(((200*m+j:ℕ):ℝ)+1) ≤ 2 * √((j:ℝ)+1) := by
    rw [sqrt_le_iff,mul_pow,sq_sqrt (by positivity : (0:ℝ) ≤ j+1)]
    push_cast
    exact ⟨by positivity,by linarith [Nat.cast_nonneg (α:=ℝ) j]⟩
  have hm' : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  have hcm := mul_le_mul_of_nonneg_left hm' (show 0 ≤ C by linarith)
  by_cases hy : 0 ≤ batch (200*m+j) (seen excess) (window H)
  · linarith [mul_le_mul_of_nonneg_right hx hy,hC m H j hp hh]
  exact (mul_nonpos_of_nonneg_of_nonpos (sqrt_nonneg _) (le_of_not_ge hy)).trans
    (mul_nonneg (by linarith) (Nat.cast_nonneg m))

theorem failure_upper : ∃ C : ℝ, 1 ≤ C ∧ ∀ m H n : ℕ, 0 < m → 0 < H → H ≤ 2^m →
    √((n:ℝ)+1) * batch n (seen multiple) (window H) ≤ C * m := by
  obtain ⟨C,hc,hC⟩ := population_upper
  refine ⟨21+C,by linarith,fun m H n hm hp hh => ?_⟩
  have hcm := mul_nonneg (by linarith : 0 ≤ C) (Nat.cast_nonneg (α:=ℝ) m)
  have hm' : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  by_cases hn : 400*m ≤ n
  · apply (mul_le_mul_of_nonneg_left (multiple_to_excess _ (window_nonempty hp))
      (sqrt_nonneg _)).trans
    linarith [hC m H n hm hp hh hn]
  have hj : (n:ℝ) ≤ 400*m := by exact_mod_cast (show n ≤ 400*m by omega)
  have hx : √((n:ℝ)+1) ≤ 21*m := by
    rw [sqrt_le_iff]
    exact ⟨by positivity,by nlinarith⟩
  have h := mul_le_mul_of_nonneg_left (multiple_le_one n (window H)) (sqrt_nonneg ((n:ℝ)+1))
  linarith

end
end CollatzVisits.Windows
