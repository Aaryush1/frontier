import LatticeBridge
/-!
# Two limits and the full-convergence criterion

The first expectation detects unbounded trajectories. In the absence
of a nontrivial cycle the second expectation detects the same trajectories
with the opposite distortion correction. A single nontrivial cycle forces
the second expectation to tend to infinity.
-/
open CollatzVisits Finset Real Filter
open scoped Topology Classical
namespace CollatzLattice
noncomputable section

def survivor (s : ℝ) (x : ℕ) : ℝ :=
  if Escapes x then exp (s * ∑' i, fee (T^[i] x)) / (x:ℝ)^2 else 0

def residual (s : ℝ) : ℝ := ∑' x, survivor s x

lemma cut_limit (F : ℕ → ℕ → ℝ) (G : ℕ → ℝ) (A : ℝ)
    (hA : 0 ≤ A) (hG : G 0 = 0)
    (h : ∀ x > 0, Tendsto (fun k ↦ F k x) atTop (𝓝 (G x)))
    (hb : ∀ k, ∀ x > 0, 0 ≤ F k x ∧ F k x ≤ A / (x:ℝ)^2) :
    Tendsto (fun k ↦ ∑ x ∈ Icc 1 (2^k), F k x) atTop (𝓝 (∑' x, G x)) := by
  let H (k x : ℕ) := if x ∈ Icc 1 (2^k) then F k x else 0
  have hi (k : ℕ) : ∑' x, H k x = ∑ x ∈ Icc 1 (2^k), F k x := by
    rw [tsum_eq_sum (s:=Icc 1 (2^k)) (fun i hi ↦ if_neg hi)]
    exact sum_congr rfl fun i hi ↦ if_pos hi
  refine Filter.Tendsto.congr' (Eventually.of_forall hi) ?_
  apply tendsto_tsum_of_dominated_convergence
    ((Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)).mul_left A)
  · intro x
    by_cases hx : x = 0
    · simp [hx,H,hG]
    refine (h x (by omega)).congr' ((eventually_ge_atTop x).mono fun k hk ↦ ?_)
    exact (if_pos (mem_Icc.mpr ⟨by omega,hk.trans Nat.lt_two_pow_self.le⟩)).symm
  refine Eventually.of_forall fun k x ↦ ?_
  simp only [H,Real.norm_eq_abs,mul_one_div]
  split
  · rename_i hx
    obtain ⟨h0,h1⟩ := hb k x (mem_Icc.mp hx).1
    rwa [abs_of_nonneg h0]
  rw [abs_zero]
  positivity

lemma survivor_zero (s : ℝ) : survivor s 0 = 0 := by simp [survivor]

lemma survivor_nonneg (s : ℝ) (x : ℕ) : 0 ≤ survivor s x := by
  rw [survivor]
  split <;> positivity

lemma survivor_limit {x : ℕ} (hx : 0 < x) (h : Escapes x) (s : ℝ) :
    Tendsto (fun k ↦ exp (s * cost k x) / (x:ℝ)^2) atTop (𝓝 (survivor s x)) := by
  rw [survivor,if_pos h]
  have ht := (shortcutDynamics.summable_fee hx h).hasSum.tendsto_sum_nat
  exact (((ht.const_mul s).rexp).div_const _)

lemma survivor_bound {s : ℝ} (hs : s ≤ 2) (x : ℕ) :
    survivor s x ≤ exp 266 * (1 / (x:ℝ)^2) := by
  by_cases hx : x = 0
  · simp [hx,survivor_zero]
  by_cases h : Escapes x
  · apply le_of_tendsto (survivor_limit (by omega) h s)
    refine Eventually.of_forall (fun k ↦ ?_)
    rw [mul_one_div]
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    apply exp_le_exp.mpr
    exact (mul_le_mul_of_nonneg_right hs (cost_nonneg _ _)).trans
      (by linarith [cost_simple (k:=k) (x:=x) (by omega) (Function.Injective.injOn h)])
  rw [survivor,if_neg h]
  positivity

lemma survivor_summable {s : ℝ} (hs : s ≤ 2) : Summable (survivor s) :=
  Summable.of_nonneg_of_le (survivor_nonneg s) (survivor_bound hs)
    ((Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)).mul_left _)

lemma residual_eq_zero {s : ℝ} (h : ¬Escape) : residual s = 0 := by
  have hz (x : ℕ) : survivor s x = 0 := by
    by_cases hx : x = 0
    · rw [hx,survivor_zero]
    exact if_neg fun he ↦ h ⟨x,by omega,he⟩
  simp [residual,hz]

lemma residual_pos {s : ℝ} (hs : s ≤ 2) (h : Escape) : 0 < residual s := by
  obtain ⟨x,hx,he⟩ := h
  apply lt_of_lt_of_le _ ((survivor_summable hs).le_tsum x (fun i _ ↦ survivor_nonneg _ _))
  rw [survivor,if_pos he]
  positivity

theorem U_limit : Tendsto U atTop (𝓝 (residual (-2))) := by
  rw [funext U_exact]
  refine cut_limit (fun k x ↦ exp (-2 * cost k x) / (x:ℝ)^2) (survivor (-2)) 1
    zero_le_one (survivor_zero _) ?_ ?_
  · intro x hx
    by_cases h : Escapes x
    · exact survivor_limit hx h _
    obtain ⟨i,hi⟩ := not_escapes h
    have ht := tendsto_neg_atTop_atBot.comp ((cost_atTop hx hi).const_mul_atTop (by norm_num : (0:ℝ)<2))
    rw [survivor,if_neg h]
    simpa only [Function.comp_def,← neg_mul,zero_div] using
      (Real.tendsto_exp_atBot.comp ht).div_const ((x:ℝ)^2)
  intro k x _
  exact ⟨by positivity,div_le_div_of_nonneg_right
    (exp_le_one_iff.mpr (by linarith [cost_nonneg k x])) (sq_nonneg _)⟩

theorem U_zero_iff : Tendsto U atTop (𝓝 0) ↔ ¬Escape := by
  constructor
  · exact fun h he ↦ (residual_pos (by norm_num : (-2:ℝ) ≤ 2) he).ne'
      (tendsto_nhds_unique U_limit h)
  intro h
  simpa only [residual_eq_zero h] using U_limit

lemma cost_upper {x k : ℕ} (hx : 0 < x) (hl : ¬Nontrivial) (hk : 2 < T^[k] x) :
    cost k x ≤ 133 := by
  apply cost_simple hx
  by_contra he
  obtain ⟨i,j,hij,hjk,hij'⟩ := repeats he
  exact hl ⟨_,hk,(loop_of_repeat hij' hij).extend (by omega)⟩

theorem V_limit (hl : ¬Nontrivial) : Tendsto V atTop (𝓝 (residual 2)) := by
  rw [funext V_exact]
  refine cut_limit (fun k x ↦ if 2 < T^[k] x then exp (2 * cost k x) / (x:ℝ)^2 else 0)
    (survivor 2) (exp 266) (exp_pos _).le (survivor_zero _) ?_ ?_
  · intro x hx
    by_cases h : Escapes x
    · exact (survivor_limit hx h 2).congr' (Eventually.of_forall (fun k ↦ (if_pos (h.large k)).symm))
    obtain ⟨i,hi⟩ := not_escapes h
    rw [survivor,if_neg h]
    exact tendsto_const_nhds.congr' ((eventually_ge_atTop i).mono
      (fun k hk ↦ (if_neg (fun he ↦ hl ⟨_,he,hi.extend hk⟩)).symm))
  intro k x hx
  split
  · rename_i hk
    exact ⟨by positivity,div_le_div_of_nonneg_right
      (exp_le_exp.mpr (by linarith [cost_upper hx hl hk])) (sq_nonneg _)⟩
  exact ⟨le_rfl,by positivity⟩

lemma V_lower {x k : ℕ} (hx : 0 < x) (hk : x ≤ 2^k) (hy : 2 < T^[k] x) :
    exp (2 * cost k x) / (x:ℝ)^2 ≤ V k := by
  rw [V_exact]
  apply (le_of_eq (if_pos hy).symm).trans
  exact single_le_sum (f:=fun z ↦ if 2 < T^[k] z then exp (2 * cost k z) / (z:ℝ)^2 else 0)
    (fun _ _ ↦ by split <;> positivity) (mem_Icc.mpr ⟨hx,hk⟩)

theorem V_infinite (hl : Nontrivial) : Tendsto V atTop atTop := by
  obtain ⟨x,hx,p,hp,he⟩ := hl
  have hh : 0 < x := by omega
  have htop := cost_atTop (i:=0) hh ⟨p,hp,he⟩
  have ht := Real.tendsto_exp_atTop.comp (htop.const_mul_atTop (by norm_num : (0:ℝ) < 2))
  apply tendsto_atTop_mono' _ _ (ht.atTop_div_const (by positivity : (0:ℝ) < (x:ℝ)^2))
  exact (eventually_ge_atTop x).mono (fun k hk ↦
    V_lower hh (hk.trans Nat.lt_two_pow_self.le) (loop_large hx hp he k))

theorem V_zero_iff : Tendsto V atTop (𝓝 0) ↔ Converges := by
  rw [convergence_iff]
  constructor
  · intro h
    have hl : ¬ Nontrivial := fun hl ↦ not_tendsto_atTop_of_tendsto_nhds h (V_infinite hl)
    exact ⟨hl, fun he ↦ (residual_pos le_rfl he).ne' (tendsto_nhds_unique (V_limit hl) h)⟩
  rintro ⟨hl,he⟩
  simpa only [residual_eq_zero he] using V_limit hl

end
end CollatzLattice
