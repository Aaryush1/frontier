import LatticeExpansion
/-!
# Periodic coefficients for distinct cycle rates

Group the positive series by logarithmic cycle rate. A coefficient occurs
precisely for a realized rate, and each such sequence is strictly positive
and periodic. The family is summable at every time.
-/
open CollatzVisits Finset Real Filter
open scoped Topology Classical
namespace CollatzLattice
noncomputable section

def atom (k x : ℕ) (a : ℝ) : ℝ :=
  if h : Basin x then (if h.rate = a then h.coeff k else 0) else 0

def line (a : ℝ) (k : ℕ) := ∑' x, atom k x a

lemma atom_nonneg (k x : ℕ) (a : ℝ) : 0 ≤ atom k x a := by
  rw [atom]
  split
  · rename_i h
    split
    · exact (h.coeff_pos k).le
    exact le_rfl
  exact le_rfl

lemma atom_sum (k : ℕ) (a : ℝ) : Summable (fun x ↦ atom k x a) := by
  refine Summable.of_nonneg_of_le (fun x ↦ atom_nonneg k x a) ?_
    ((Real.summable_one_div_nat_pow.mpr (by decide : 1<2)).mul_left (exp 532))
  intro x
  rw [atom]
  split
  · rename_i h
    split
    · exact h.coeff_le _
    positivity
  positivity

lemma line_zero {a : ℝ} (h : ¬Mean a) (k : ℕ) : line a k = 0 := by
  have hz (x : ℕ) : atom k x a = 0 := by
    rw [atom]
    split
    · rename_i he
      exact if_neg (fun hh : he.rate = a ↦ h (hh ▸ he.mean))
    rfl
  simp [line,hz]

lemma Mean.basin {a : ℝ} (ha : Mean a) : ∃ x : ℕ, ∃ h : Basin x, h.rate = a := by
  obtain ⟨y,p,hy,hp,he,hc⟩ := ha
  have h : Basin y := ⟨0,hy,p,hp,he⟩
  have hz : h.entry = 0 :=
    Nat.eq_zero_of_le_zero (Nat.find_min' h (show 2 < T^[0] y ∧ OnLoop (T^[0] y)
      from ⟨hy,p,hp,he⟩))
  have hh := h.closes
  rw [hz,Function.iterate_zero_apply] at hh
  have hq := equal_period_rate hp he hh hc
  have hu : cost h.period y = h.period * h.rate := by
    have ht := h.base_eq
    rw [Basin.base,hz,Function.iterate_zero_apply] at ht
    exact ht
  have hd := h.pos
  exact ⟨y,h,mul_left_cancel₀ (by positivity : (h.period:ℝ) ≠ 0) (hu.symm.trans hq)⟩

theorem line_pos_iff (a : ℝ) (k : ℕ) : 0 < line a k ↔ Mean a := by
  constructor
  · exact fun ht ↦ by_contra fun hn ↦ ht.ne' (line_zero hn k)
  intro ha
  obtain ⟨x,h,rfl⟩ := ha.basin
  have he := (atom_sum k h.rate).le_tsum x (fun i _ ↦ atom_nonneg _ _ _)
  rw [atom,dif_pos h,if_pos rfl] at he
  exact (h.coeff_pos _).trans_le he

theorem line_periodic (a : ℝ) : ∃ p : ℕ, 0 < p ∧ ∀ k, line a (k+p) = line a k := by
  by_cases ha : Mean a
  · obtain ⟨N,hN⟩ := exists_nat_gt (133/a)
    refine ⟨N.factorial,Nat.factorial_pos _,fun k ↦ tsum_congr fun x ↦ ?_⟩
    by_cases h : Basin x
    · rw [atom,atom,dif_pos h,dif_pos h]
      by_cases ht : h.rate = a
      · rw [if_pos ht,if_pos ht]
        have hd : h.period ≤ N := by
          have hf := h.base_le
          rw [h.base_eq,ht] at hf
          exact_mod_cast ((le_div_iff₀ ha.pos).mpr hf).trans hN.le
        have hp := Nat.dvd_factorial h.pos hd
        rw [Basin.coeff,Basin.coeff,Nat.add_mod,Nat.mod_eq_zero_of_dvd hp,add_zero,Nat.mod_mod]
      rw [if_neg ht,if_neg ht]
    rw [atom,atom,dif_neg h,dif_neg h]
  exact ⟨1,by decide,fun k ↦ by rw [line_zero ha,line_zero ha]⟩

def component (k x : ℕ) (a : ℝ) : ℝ := exp (2 * k * a) * atom k x a

lemma component_sum (k x : ℕ) : ∑' a, component k x a = seriesTerm k x := by
  by_cases h : Basin x
  · have ht (a : ℝ) : component k x a =
        if h.rate = a then exp (2*k*a) * h.coeff k else 0 := by
      rw [component,atom,dif_pos h,mul_ite,mul_zero]
    simp_rw [ht]
    rw [tsum_ite_eq',seriesTerm,dif_pos h]
  simp [component,atom,seriesTerm,h]

lemma component_summable (k : ℕ) : Summable (Function.uncurry (component k)) := by
  have hp : 0 ≤ Function.uncurry (component k) := fun z ↦
    mul_nonneg (exp_pos _).le (atom_nonneg _ _ _)
  rw [summable_prod_of_nonneg hp]
  constructor
  · intro x
    by_cases h : Basin x
    · apply summable_of_ne_finset_zero (s:={h.rate})
      intro a ha
      simp only [Function.uncurry_apply_pair,component,atom,dif_pos h]
      rw [if_neg (fun he ↦ ha (mem_singleton.mpr he.symm)),mul_zero]
    simp [component,atom,h]
  exact (series_bound k).congr (fun x ↦ (component_sum k x).symm)

lemma line_component (k : ℕ) (a : ℝ) :
    exp (2*k*a) * line a k = ∑' x, component k x a := by
  rw [line,← tsum_mul_left]
  rfl

theorem line_sum (k : ℕ) : Summable (fun a : ℝ ↦ exp (2*k*a) * line a k) := by
  simp_rw [line_component]
  exact (component_summable k).prod_symm.prod

theorem grouped (k : ℕ) :
    ∑' a : ℝ, exp (2*k*a) * line a k = spectrum k := by
  simp_rw [line_component]
  rw [(component_summable k).tsum_comm]
  exact tsum_congr fun x ↦ component_sum k x

theorem spectral_expansion :
    Tendsto (fun k : ℕ ↦ V k - ∑' a : ℝ, exp (2*k*a) * line a k) atTop (𝓝 (residual 2)) := by
  simp_rw [grouped]
  exact expansion

end
end CollatzLattice
