import TwinCapital
import TwinMoments
/-!
# A uniform inverse square-root upper tail

A single averaging argument combines the cost up to height M with
the first-moment bound on higher states. The scale M is then chosen
proportional to the square root of the elapsed time.
-/
open Real
namespace CollatzVisits.Twins
noncomputable section

variable {F : S → ℝ} {C : ℝ} {M : ℕ}

lemma Good.mono (h : Good M C F) (n : ℕ) (s : S) : run n F s ≤ F s := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [run_add_time]
    exact (run_mono n h.drops s).trans ih

lemma Good.invoice (h : Good M C F) (n : ℕ) (s : S) :
    M * run n live s + (100 * (M:ℝ)^2)*run (n+1) F s ≤ F s + (100 * (M:ℝ)^2)*run n F s := by
  have a := run_mono n h.pays s
  rw [run_add n (fun z => M * live z) (fun z => (100 * (M:ℝ)^2) * run 1 F z),
    run_scale n live,run_scale n (run 1 F),run_add n F (fun z => (100 * (M:ℝ)^2)*F z),
    run_scale n F] at a
  rw [run_add_time]
  linarith [h.mono n s]

lemma Good.count (h : Good M C F) (n : ℕ) (s : S) :
    n * (M:ℝ) * run n live s + (100 * (M:ℝ)^2)*run n F s ≤ (n + 100 * (M:ℝ)^2)*F s := by
  induction n with
  | zero => simp
  | succ n ih =>
    have a := mul_le_mul_of_nonneg_left (alive_anti (show n ≤ n+1 by omega) s)
      (show 0 ≤ ((n:ℝ)+1)*M by positivity)
    rw [Nat.cast_succ]
    linarith [h.invoice n s]

lemma Good.square (h : Good M C F) (hM : 0 < M) (s : S) :
    M * run (M*M) live s ≤ 101 * F s := by
  have hv := run_nonneg (M*M) (fun z => (height_nonneg z).trans (h.lower z)) s
  have h1 := h.count (M*M) s
  rw [Nat.cast_mul] at h1
  apply le_of_mul_le_mul_left _ (show 0 < (M:ℝ)^2 by positivity)
  linarith [mul_nonneg (sq_nonneg (M:ℝ)) hv]

lemma bulk_nonneg (s : S) : 0 ≤ bulk s := by
  unfold bulk
  linarith [weight_nonneg s,height_nonneg s]

lemma bulk_ge (s : S) : 1 ≤ bulk s := by
  unfold bulk
  linarith [weight_nonneg s,height_nonneg s]

lemma time_scale {n : ℕ} (hn : 0 < n) :
    ∃ M : ℕ, 0 < M ∧ M*M ≤ n ∧ √((n:ℝ)+1) ≤ 2*M := by
  let M := Nat.sqrt n
  refine ⟨M,Nat.sqrt_pos.mpr hn,Nat.sqrt_le n,?_⟩
  have ha : n < (M+1)*(M+1) := Nat.lt_succ_sqrt n
  have hb : 1 ≤ M := Nat.sqrt_pos.mpr hn
  have hc : (n:ℝ)+1 ≤ ((M:ℝ)+1)*(M+1) := by exact_mod_cast (show n+1 ≤ (M+1)*(M+1) by omega)
  rw [sqrt_le_iff]
  have hd : 1 ≤ (M:ℝ) := by exact_mod_cast hb
  exact ⟨by positivity,by nlinarith⟩

lemma tail_at (hC : 1 ≤ C) (hh : ∀ M : ℕ, 0 < M → ∃ F, Good M C F)
    (n : ℕ) (s : S) : √((n:ℝ)+1) * run n live s ≤ 202*C*bulk s := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [Nat.cast_zero,zero_add,sqrt_one,one_mul,run_zero]
    have h := mul_le_mul hC (bulk_ge s) zero_le_one (by linarith)
    linarith [live_le_one s]
  obtain ⟨M,hM,hm,hv⟩ := time_scale hn
  obtain ⟨F,hF⟩ := hh M hM
  have ha := mul_le_mul_of_nonneg_right hv (run_nonneg n live_nonneg s)
  have hb := mul_le_mul_of_nonneg_left (alive_anti hm s) (Nat.cast_nonneg (α:=ℝ) M)
  linarith [hF.square hM s,hF.upper s]

theorem walk_tail : ∃ C : ℝ, 1 ≤ C ∧
    ∀ (n : ℕ) (s : S), √((n:ℝ)+1) * run n live s ≤ C * bulk s := by
  obtain ⟨C,hC,h⟩ := capital_exists
  exact ⟨202*C,by linarith,tail_at hC h⟩

end
end CollatzVisits.Twins
