import ThirdTest

/-!
# Complete modular criterion for the limiting law
-/
open Finset Real CollatzConjecture
namespace CollatzVisits.Transfer
open CollatzVisits.Twins
noncomputable section


open Filter Topology
open scoped Classical
variable {M X x y z j k d n R : ℕ}

variable {b p q : ℕ → ℕ}

lemma thin_bound (t : Thin p q b) (K : ℕ) (hk : 1 ≤ K) :
    ∃ N : ℕ, ∀ M ≥ N, K * (b M * (3^p M * q M)) ≤ M := by
  have kp : (0:ℝ) < K := Nat.cast_pos.mpr hk
  obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp t (1/K) (by positivity)
  refine ⟨N+1,fun M hm ↦ ?_⟩
  have mp : (0:ℝ) < M := Nat.cast_pos.mpr (by omega)
  have a := hN M (by omega)
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (by positivity),div_lt_div_iff₀ mp kp,one_mul,
    mul_comm] at a
  exact_mod_cast a.le

lemma missed_small (ε : ℝ) (he : 0 < ε) :
    ∃ L : ℕ, 1 ≤ L ∧ ∀ M ≥ L, ∀ μ, FirstLaw M μ → μ {none} ≤ ε := by
  obtain ⟨n,L,lp,h⟩ := entry_smoothing ε he
  exact ⟨L,lp,fun M hm μ s ↦ (h M 1 hm (by omega) μ s).1⟩

theorem entrance_independence_iff (hq : ∀ M, 2 ≤ q M) (hb : ∀ M, 0 < b M) :
    IndependentAsymptotic entrance p q b ↔ Thin p q b ∧ ∀ᶠ M in atTop, ¬3 ∣ q M := by
  constructor
  · intro h
    refine ⟨necessary_scale (fun M ↦ limit_first M) hq h,?_⟩
    obtain ⟨L,lp,r⟩ := missed_small (1/2) (by norm_num)
    obtain ⟨N,e⟩ := h (1/8) (by norm_num)
    refine eventually_atTop.mpr ⟨L+N,fun M hm hd ↦ ?_⟩
    have hp : 0 < q M := lt_of_lt_of_le (by decide) (hq M)
    have a := (e M (by omega)).limit_conflict (by omega) hp hd
    have c := r M (by omega) (entrance M) (limit_first M)
    linarith
  rintro ⟨t,u⟩ ε he
  obtain ⟨K,hK,h⟩ := bin_independence ε he
  obtain ⟨N,hN⟩ := thin_bound t K hK
  obtain ⟨A,hA⟩ := eventually_atTop.mp u
  refine ⟨N+A,fun M hm ↦ h M _ _ _ (by have := hq M;omega) ?_ (hb M) (hN M (by omega)) _
    (limit_first M)⟩
  exact (Nat.prime_three.coprime_iff_not_dvd.mpr (hA M (by omega))).symm


end
end CollatzVisits.Transfer

#print axioms CollatzVisits.Transfer.entrance_independence_iff
