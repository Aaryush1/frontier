import LatticeRates
import LatticeLimit
/-!
# Exact growth rate of the walk expectation

The pressure of the positive score is twice the largest mean logarithmic
cost over nontrivial cycles, or zero if no such cycle exists.
-/
open CollatzVisits Finset Real Filter
open scoped Topology Classical
namespace CollatzLattice
noncomputable section

def dominant : ℝ := if h : Nontrivial then (top_mean h).choose else 0

lemma spectral_gap (h : Nontrivial) :
    ∃ b : ℝ, Mean dominant ∧ 0 < b ∧ b < dominant ∧ ∀ t, Mean t → b < t → t = dominant := by
  rw [dominant,dif_pos h]
  exact (top_mean h).choose_spec

lemma dominant_mean (h : Nontrivial) : Mean dominant := (spectral_gap h).choose_spec.1

lemma dominant_nonneg : 0 ≤ dominant := by
  by_cases h : Nontrivial
  · exact (dominant_mean h).pos.le
  rw [dominant,dif_neg h]

lemma dominant_pos_iff : 0 < dominant ↔ Nontrivial := by
  constructor
  · intro h
    by_contra hh
    rw [dominant,dif_neg hh] at h
    exact lt_irrefl _ h
  exact fun h ↦ (dominant_mean h).pos

lemma Mean.le {a : ℝ} (ha : Mean a) : a ≤ dominant := by
  have h : Nontrivial := by
    obtain ⟨y,p,hy,hp,he,_⟩ := ha
    exact ⟨y,hy,p,hp,he⟩
  obtain ⟨b,_,_,hbd,hb⟩ := spectral_gap h
  exact (le_or_gt a b).elim (fun h ↦ h.trans hbd.le) (fun h ↦ (hb a ha h).le)

lemma cost_global {x k : ℕ} (hx : 0 < x) (hk : 2 < T^[k] x) :
    cost k x ≤ 133 + k*dominant := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases hi : Set.InjOn (fun i ↦ T^[i] x) ↑(range k)
    · exact (cost_simple hx hi).trans (le_add_of_nonneg_right
        (mul_nonneg (Nat.cast_nonneg _) dominant_nonneg))
    obtain ⟨i,j,hij,hjk,he⟩ := repeats hi
    obtain ⟨p,hp⟩ := Nat.exists_eq_add_of_le hij.le
    obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le hjk.le
    have hp' : 0 < p := by omega
    have hh : T^[p] (T^[i] x) = T^[i] x := by
      rw [←Function.iterate_add_apply,add_comm,←hp,←he]
    have hg : T^[i+r] x = T^[k] x := by
      rw [hr,add_comm i r,add_comm j r,Function.iterate_add_apply,
        Function.iterate_add_apply,he]
    have hy : 2 < T^[i] x := by
      by_contra! h
      have ht := tiny h r
      rw [←Function.iterate_add_apply,add_comm,hg] at ht
      exact hk.not_ge ht
    have hl : Mean (cost p (T^[i] x) / p) := ⟨_,_,hy,hp',hh,by field_simp⟩
    have hm := (div_le_iff₀ (by positivity : (0:ℝ)<p)).mp hl.le
    have hi' := ih (i+r) (by omega) (by rw [hg];exact hk)
    rw [cost_add] at hi'
    rw [hr,hp,cost_add,cost_add,show T^[i+p] x = T^[i] x by rw [←hp,←he]]
    push_cast at *
    linarith

lemma cost_lower {y p : ℕ} (hp : 0 < p) (he : T^[p] y = y)
    {a : ℝ} (ha : 0 < a) (hc : cost p y = p*a) (k : ℕ) :
    (k:ℝ)*a - cost p y ≤ cost k y := by
  have hr := Nat.mod_lt k hp
  have hq := Nat.mod_add_div k p
  have hm : (k:ℝ) ≤ p*(k/p:ℕ) + (p:ℝ) := by
    exact_mod_cast (by omega : k ≤ p*(k/p)+p)
  have hs : cost (p*(k/p)) y ≤ cost k y := cost_mono y (by omega)
  rw [cost_blocks he,hc] at hs
  rw [hc]
  nlinarith [mul_le_mul_of_nonneg_right hm ha.le]

lemma V_nonneg (k : ℕ) : 0 ≤ V k := by
  rw [V_exact]
  exact sum_nonneg fun _ _ ↦ by split <;> positivity

def zeta2 : ℝ := ∑' x : ℕ, 1 / (x:ℝ)^2

lemma zeta2_nonneg : 0 ≤ zeta2 := tsum_nonneg (fun _ ↦ by positivity)

lemma V_upper (k : ℕ) : V k ≤ exp (266 + 2 * k * dominant) * zeta2 := by
  rw [V_exact]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    ((Real.summable_one_div_nat_pow.mpr (by decide : 1<2)).sum_le_tsum (Icc 1 (2^k))
      (fun _ _ ↦ by positivity)) (exp_pos (266 + 2 * k * dominant)).le)
  rw [mul_sum]
  refine sum_le_sum (fun x hx ↦ ?_)
  split
  · rename_i ht
    rw [mul_one_div]
    exact div_le_div_of_nonneg_right (exp_le_exp.mpr (by
      linarith [cost_global (mem_Icc.mp hx).1 ht])) (sq_nonneg _)
  positivity

lemma log_upper (k : ℕ) :
    log (1+V k) ≤ 2 * dominant * k + (266 + log (1 + zeta2)) := by
  have hh := dominant_nonneg
  have hz := zeta2_nonneg
  have hv := V_nonneg k
  have h1 : 1 ≤ exp (266 + 2 * k * dominant) := one_le_exp_iff.mpr (by positivity)
  calc
    _ ≤ log (exp (266 + 2 * k * dominant) * (1+zeta2)) :=
      log_le_log (by positivity) (by rw [mul_add,mul_one];exact add_le_add h1 (V_upper k))
    _ = _ := by rw [log_mul (by positivity) (by positivity),log_exp];ring

lemma log_lower :
    ∃ C : ℝ, ∀ᶠ k : ℕ in atTop, 2 * dominant * k + C ≤ log (1+V k) := by
  by_cases h : Nontrivial
  · obtain ⟨y,p,hy,hp,he,hc⟩ := dominant_mean h
    have hh : 0 < y := by omega
    refine ⟨-2*cost p y - log ((y:ℝ)^2),(eventually_ge_atTop y).mono (fun k hk ↦ ?_)⟩
    have ht := V_lower hh (hk.trans Nat.lt_two_pow_self.le) (loop_large hy hp he k)
    refine le_trans ?_ (log_le_log (by positivity)
      (ht.trans (le_add_of_nonneg_left zero_le_one)))
    rw [log_div (by positivity) (by positivity),log_exp]
    linarith [cost_lower hp he (dominant_pos_iff.mpr h) hc k]
  refine ⟨0,Eventually.of_forall (fun k ↦ ?_)⟩
  rw [dominant,dif_neg h,mul_zero,zero_mul,add_zero]
  exact log_nonneg (le_add_of_nonneg_right (V_nonneg k))

lemma linear (a b : ℝ) :
    Tendsto (fun k : ℕ ↦ (a*k + b)/k) atTop (𝓝 a) := by
  have ht : Tendsto (fun k : ℕ ↦ b/k) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hx := ht.const_add a
  rw [add_zero] at hx
  refine hx.congr' ((eventually_ge_atTop 1).mono (fun k hk ↦ ?_))
  field_simp

theorem pressure :
    Tendsto (fun k : ℕ ↦ log (1 + V k) / k) atTop (𝓝 (2 * dominant)) := by
  obtain ⟨C,hC⟩ := log_lower
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (linear _ C) (linear _ (266 + log (1+zeta2)))
    (hC.mono (fun k hk ↦ div_le_div_of_nonneg_right hk (Nat.cast_nonneg _)))
    (Eventually.of_forall fun k ↦ div_le_div_of_nonneg_right (log_upper k) (Nat.cast_nonneg _))

end
end CollatzLattice
