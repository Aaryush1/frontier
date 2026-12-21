import LatticeSpectrum
/-!
# Successive recovery of all periodic coefficients

For each a>0 there are finitely many larger rates. Subtract just the
contributions of those larger rates, then normalize by exp(2ka). What
remains differs from the periodic coefficient at a by a quantity tending
to zero. This also detects missing rates.
-/
open CollatzVisits Finset Real Filter
open scoped Topology Classical
namespace CollatzLattice
noncomputable section

def rest (S : Finset ℝ) (k x : ℕ) : ℝ :=
  if h : Basin x then (if h.rate ∈ S then 0 else exp (2*k*h.rate) * h.coeff k) else 0

lemma rest_bounds (S : Finset ℝ) (k x : ℕ) :
    0 ≤ rest S k x ∧ rest S k x ≤ seriesTerm k x := by
  by_cases h : Basin x
  · rw [rest,seriesTerm,dif_pos h,dif_pos h]
    have hp := mul_nonneg (exp_pos (2*k*h.rate)).le (h.coeff_pos k).le
    split
    · exact ⟨le_rfl,hp⟩
    exact ⟨hp,le_rfl⟩
  rw [rest,seriesTerm,dif_neg h,dif_neg h]
  exact ⟨le_rfl,le_rfl⟩

lemma rest_summable (S : Finset ℝ) (k : ℕ) : Summable (rest S k) :=
  Summable.of_nonneg_of_le (fun x ↦ (rest_bounds S k x).1) (fun x ↦ (rest_bounds S k x).2)
    (series_bound k)

lemma rest_insert {S : Finset ℝ} {a : ℝ} (ha : a ∉ S) (k x : ℕ) :
    rest (insert a S) k x = rest S k x - component k x a := by
  by_cases h : Basin x
  · by_cases ht : h.rate = a
    · simp [rest,component,atom,h,ht,ha]
    simp [rest,component,atom,h,ht]
  simp [rest,component,atom,h]

lemma rest_exact (S : Finset ℝ) (k : ℕ) :
    ∑' x, rest S k x = spectrum k - ∑ a ∈ S, exp (2*k*a) * line a k := by
  induction S using Finset.induction_on with
  | empty =>
    have he (x : ℕ) : rest ∅ k x = seriesTerm k x := by simp [rest,seriesTerm]
    simp [he,spectrum]
  | @insert a S ha ih =>
    simp_rw [rest_insert ha]
    have hc : Summable (fun x ↦ component k x a) := (component_summable k).prod_symm.prod_factor a
    rw [(rest_summable S k).tsum_sub hc,ih,sum_insert ha,line_component]
    ring

lemma rest_estimate {S : Finset ℝ} {b : ℝ} (hb : ∀ t, Mean t → b < t → t ∈ S) (k : ℕ) :
    ∑' x, rest S k x ≤ exp (2*k*b) * (exp 532 * zeta2) := by
  have hs := ((Real.summable_one_div_nat_pow.mpr (by decide : 1<2)).mul_left (exp 532)).mul_left
    (exp (2*k*b))
  rw [zeta2,← tsum_mul_left,← tsum_mul_left]
  apply (rest_summable S k).tsum_le_tsum _ hs
  intro x
  rw [rest]
  split
  · rename_i h
    split
    · positivity
    rename_i ht
    exact mul_le_mul
      (exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_of_not_gt (mt (hb _ h.mean) ht))
        (by positivity))) (h.coeff_le k) (h.coeff_pos k).le (exp_pos _).le
  positivity

lemma lower_gap {a : ℝ} (ha : 0 < a) :
    ∃ b : ℝ, b < a ∧ ∀ t, Mean t → b < t → a ≤ t := by
  have hf : (insert (a/2) ({t | Mean t ∧ a/2 < t} ∩ Set.Iio a)).Finite :=
    ((finite_above (half_pos ha)).inter_of_left _).insert _
  obtain ⟨b,hb,hmax⟩ := Set.exists_max_image _ id hf ⟨_,Set.mem_insert _ _⟩
  have hh : b < a := by
    rcases hb with rfl|hb
    · exact half_lt_self ha
    exact hb.2
  have hu : a/2 ≤ b := hmax _ (Set.mem_insert _ _)
  refine ⟨b,hh,fun t ht hbt ↦ le_of_not_gt ?_⟩
  exact fun h ↦ hbt.not_ge (hmax _ (Set.mem_insert_of_mem _ ⟨⟨ht,hu.trans_lt hbt⟩,h⟩))

def larger (a : ℝ) (ha : 0 < a) := (finite_above ha).toFinset

lemma exp_decay {a b : ℝ} (hab : b < a) :
    Tendsto (fun k : ℕ ↦ exp (2*k*b) / exp (2*k*a)) atTop (𝓝 0) := by
  have hp : 0 < 2*(a-b) := by linarith
  have ht := tendsto_neg_atTop_atBot.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hp)
  refine (Real.tendsto_exp_atBot.comp ht).congr' (Eventually.of_forall fun k ↦ ?_)
  dsimp only [Function.comp_apply]
  rw [←exp_sub]
  ring_nf

lemma rest_small {a : ℝ} (ha : 0 < a) :
    Tendsto (fun k : ℕ ↦ (∑' x, rest (insert a (larger a ha)) k x) / exp (2*k*a)) atTop (𝓝 0) := by
  obtain ⟨b,hba,hb⟩ := lower_gap ha
  have hm (t : ℝ) (ht : Mean t) (hbt : b < t) : t ∈ insert a (larger a ha) := by
    rcases (hb t ht hbt).eq_or_lt with h|h
    · exact mem_insert.mpr (.inl h.symm)
    exact mem_insert.mpr (.inr ((finite_above ha).mem_toFinset.mpr ⟨ht,h⟩))
  have hlim := (exp_decay hba).mul_const (exp 532 * zeta2)
  rw [zero_mul] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim ?_ ?_
  · intro k
    exact div_nonneg (tsum_nonneg fun x ↦ (rest_bounds _ k x).1) (exp_pos _).le
  intro k
  dsimp only
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (rest_estimate hm k) (exp_pos _).le

def normalized (a : ℝ) (ha : 0 < a) (k : ℕ) : ℝ :=
  (V k - ∑ t ∈ larger a ha, exp (2*k*t) * line t k) / exp (2*k*a)

theorem recovery {a : ℝ} (ha : 0 < a) :
    Tendsto (fun k ↦ normalized a ha k - line a k) atTop (𝓝 0) := by
  have hp : Tendsto (fun k : ℕ ↦ exp (2*k*a)) atTop atTop := by
    have ht := tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity : 0 < 2*a)
    exact (Real.tendsto_exp_atTop.comp ht).congr' (Eventually.of_forall fun k ↦
      by dsimp only [Function.comp_apply]; ring_nf)
  have hh := (expansion.div_atTop hp).add (rest_small ha)
  rw [zero_add] at hh
  have hne : a ∉ larger a ha := by
    simp [larger]
  refine hh.congr' (Eventually.of_forall (fun k ↦ ?_))
  dsimp only
  rw [normalized,rest_exact,sum_insert hne]
  field_simp
  ring

end
end CollatzLattice
