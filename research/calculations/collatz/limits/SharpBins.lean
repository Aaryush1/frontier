import BinObstruction

/-!
# Sharp information threshold for uniform residues after first entry
-/
open Finset Real CollatzConjecture
namespace CollatzVisits.Transfer
open CollatzVisits.Twins
noncomputable section


open Filter Topology
open scoped Classical
variable {M X x y z j k d n R : ℕ}

variable {μ : ℕ → BarrierLaw} {b p q : ℕ → ℕ}

def IndependentAsymptotic (μ : ℕ → BarrierLaw) (p q b : ℕ → ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ M ≥ N, Balanced M (p M) (q M) (b M) (μ M) ε

def Thin (p q b : ℕ → ℕ) : Prop :=
  Tendsto (fun M : ℕ ↦ (↑(b M * (3^p M * q M)):ℝ)/M) atTop (𝓝 0)

lemma predicted_independence (s : ∀ M, FirstLaw M (μ M)) (hq : ∀ M, 2 ≤ q M)
    (hc : ∀ M, (q M).Coprime 3) (hb : ∀ M, 0 < b M) (t : Thin p q b) :
    IndependentAsymptotic μ p q b := by
  intro ε he
  obtain ⟨K,hK,h⟩ := bin_independence ε he
  have kp : (0:ℝ) < K := Nat.cast_pos.mpr hK
  obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp t (1/K) (by positivity)
  refine ⟨N+1,fun M hm ↦ h M _ _ _ (by have := hq M;omega) (hc M) (hb M) ?_ _ (s M)⟩
  have mp : (0:ℝ) < M := Nat.cast_pos.mpr (by omega)
  have a := hN M (by omega)
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (by positivity),div_lt_div_iff₀ mp kp,one_mul,
    mul_comm] at a
  exact_mod_cast a.le

lemma necessary_scale (s : ∀ M, FirstLaw M (μ M)) (hq : ∀ M, 2 ≤ q M)
    (h : IndependentAsymptotic μ p q b) : Thin p q b := by
  rw [Thin,Metric.tendsto_atTop]
  intro ε he
  obtain ⟨R,hR⟩ := exists_nat_gt (1/ε)
  have rp : (0:ℝ) < R := lt_trans (by positivity) hR
  obtain ⟨n,L,lp,m⟩ := entry_smoothing (1/2) (by norm_num)
  let δ : ℝ := 1/(8*(6*R+1))
  have cp : (0:ℝ) < 6*R+1 := by positivity
  have hd : 0 < δ := by unfold δ;positivity
  have hh : (6*R+1)*δ = 1/8 := by unfold δ;field_simp
  obtain ⟨N,hN⟩ := h δ hd
  refine ⟨N+L,fun M hm ↦ ?_⟩
  have mp : 0 < M := by omega
  have a : R * (b M * (3^p M * q M)) < M := by
    by_contra! hc
    have ho := bias_obstruction (s M) mp (hN M (by omega)) (hq M) hc
    have e := (m M 1 (by omega) (by omega) _ (s M)).1
    linarith
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (by positivity)]
  refine lt_trans (b:=1/(R:ℝ)) ?_ ?_
  · rw [div_lt_div_iff₀ (by positivity) rp,one_mul,mul_comm]
    exact_mod_cast a
  rw [div_lt_iff₀ rp,mul_comm ε]
  exact (div_lt_iff₀ he).mp hR

/-- The criterion holds separately for any sequence of natural prefixes X(M) ≥ M,
for the limiting probabilities, and for any mixture of those choices across M. -/
theorem independence_iff (s : ∀ M, FirstLaw M (μ M)) (hq : ∀ M, 2 ≤ q M)
    (hc : ∀ M, (q M).Coprime 3) (hb : ∀ M, 0 < b M) :
    IndependentAsymptotic μ p q b ↔ Thin p q b :=
  ⟨necessary_scale s hq,predicted_independence s hq hc hb⟩


end
end CollatzVisits.Transfer

#print axioms CollatzVisits.Transfer.independence_iff
