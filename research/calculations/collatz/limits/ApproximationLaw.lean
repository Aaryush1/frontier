import MissingMass

/-!
# Approximating general observations by observations at first entry
-/
open Finset Real CollatzConjecture
namespace CollatzVisits.Transfer
open CollatzVisits.Twins
noncomputable section


open Filter Topology
open scoped Classical
variable {α : Type*} {g : ℕ → α} {M : ℕ}

lemma average_comparison {f h d : ℕ → ℝ} (le : ∀ x, |f x - h x| ≤ d x) (a X : ℕ) :
    |average f a X - average h a X| ≤ average d a X := by
  unfold average block
  rw [←sub_div,abs_div,abs_of_nonneg (by positivity : (0:ℝ) ≤ X),←sum_sub_distrib]
  exact div_le_div_of_nonneg_right ((abs_sum_le_sum_abs _ _).trans
    (sum_le_sum fun i _ ↦ le (a+i))) (by positivity)

lemma converges_of_centers (h : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ E : Set α, ∃ z : ℝ, ∀ X, N ≤ X →
    |average (observes g E) 0 X - z| ≤ ε ∧ |frequency g E X - z| ≤ ε) :
    Converges g := by
  have ht (E : Set α) : Tendsto (average (observes g E) 0) atTop (𝓝 (law g E)) := by
    have hc : CauchySeq (average (observes g E) 0) := by
      rw [Metric.cauchySeq_iff]
      intro ε he
      obtain ⟨N,hN⟩ := h (ε/3) (by positivity)
      obtain ⟨z,hz⟩ := hN E
      refine ⟨N,fun X hx Y hy ↦ ?_⟩
      rw [Real.dist_eq]
      have t := (hz Y hy).1
      rw [abs_sub_comm] at t
      exact ((abs_sub_le _ _ _).trans (add_le_add (hz X hx).1 t)).trans_lt (by linarith)
    obtain ⟨l,hl⟩ := cauchySeq_tendsto_of_complete hc
    rw [law,density,hl.limUnder_eq]
    exact hl
  intro ε he
  obtain ⟨N,hN⟩ := h (ε/2) (by positivity)
  refine ⟨N,fun X hx E ↦ ?_⟩
  obtain ⟨z,hz⟩ := hN E
  have e : |law g E - z| ≤ ε/2 := by
    apply le_of_tendsto ((ht E).sub tendsto_const_nhds).abs
    exact eventually_atTop.mpr ⟨N,fun Y hy ↦ (hz Y hy).1⟩
  rw [abs_sub_comm] at e
  exact ((abs_sub_le _ _ _).trans (add_le_add (hz X hx).2 e)).trans (by linarith)

lemma small_missing (ε : ℝ) (he : 0 < ε) : ∃ M, missing M ≤ ε := by
  obtain ⟨C,_,hc⟩ := quantitative_missing
  obtain ⟨q,hq⟩ := exists_nat_gt (C/ε)
  let Q := q+2
  have hp : 2 ≤ Q := by unfold Q;omega
  have hQ : 0 < Q := by omega
  have e : C/ε ≤ Q := hq.le.trans (by exact_mod_cast (show q ≤ Q by unfold Q;omega))
  rw [div_le_iff₀ he,mul_comm] at e
  exact ⟨_,(hc Q hp).trans ((div_le_iff₀ (by positivity)).mpr e)⟩

lemma both_starts (M : ℕ) (ε : ℝ) (he : 0 < ε) : ∃ N : ℕ, ∀ X, N ≤ X →
    ∀ f, Test M f → |average f 0 X - density f| ≤ ε ∧ |average f 1 X - density f| ≤ ε := by
  obtain ⟨q,hq⟩ := uniform_density ε he
  obtain ⟨R,_,hR⟩ := relative_density ε he
  let Q := M+q
  have hm : M ≤ 2^(Q^4) := (show M ≤ Q by unfold Q;omega).trans
    ((Nat.le_self_pow (by decide) _).trans (Nat.lt_two_pow_self (n:=Q^4)).le)
  refine ⟨max (2^(8*Q^4)) ((M+1)*R),fun X hx f p ↦ ?_⟩
  exact ⟨hq Q M X (by unfold Q;omega) hm ((max_le_iff.mp hx).1) f p,
    hR M X (max_le_iff.mp hx).2 f p⟩

lemma approximable_law
    (h : ∀ M, ∀ E : Set α, ∃ f, Test M f ∧ ∀ x, |observes g E x - f x| ≤ avoids M x) :
    Converges g := by
  apply converges_of_centers
  intro ε he
  obtain ⟨M,hm⟩ := small_missing (ε/3) (by positivity)
  obtain ⟨N,hN⟩ := both_starts M (ε/3) (by positivity)
  refine ⟨N,fun E ↦ ?_⟩
  obtain ⟨f,p,hf⟩ := h M E
  refine ⟨density f,fun X hx ↦ ?_⟩
  rw [frequency_eq]
  have d : density (avoids M) ≤ ε/3 := hm
  have t := hN X hx f p
  have u := hN X hx _ (avoids_test M)
  have aux (a : ℕ) (ht : |average f a X - density f| ≤ ε/3)
      (hu : |average (avoids M) a X - density (avoids M)| ≤ ε/3) :
      |average (observes g E) a X - density f| ≤ ε := by
    exact ((abs_sub_le _ _ _).trans (add_le_add (average_comparison hf a X) ht)).trans
      (by linarith [(abs_le.mp hu).2])
  exact ⟨aux 0 t.1 u.1,aux 1 t.2 u.2⟩

theorem seen_law
    (h : ∀ M, ∃ r : Option ℕ → α,
      ∀ x, entry collatzStep M x ≠ none → g x = r (entry collatzStep M x)) :
    Converges g := by
  apply approximable_law
  intro M E
  obtain ⟨r,hr⟩ := h M
  refine ⟨_,(entry_stable M).test (r ⁻¹' E),fun x ↦ ?_⟩
  by_cases e : entry collatzStep M x = none
  · rw [show avoids M x = 1 by simp [avoids,observes,e]]
    have a := observes_bounds g E x
    have b := observes_bounds (entry collatzStep M) (r ⁻¹' E) x
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have eq : observes g E x = observes (entry collatzStep M) (r ⁻¹' E) x := by
    simp [observes,hr x e]
  rw [eq,sub_self,abs_zero]
  exact (avoids_test M).lo x

end
end CollatzVisits.Transfer
