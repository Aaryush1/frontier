import GrowthDefs

/-!
# Elementary limits for growth rates
-/
noncomputable section
namespace Vocabulary
open Filter Topology

abbrev horizon := (hyperfilter ℕ : Filter ℕ)

variable {N : ℕ → ℕ} {f : ℕ → ℚ}

lemma germ_nz (h : (↑f : BoundaryField) ≠ 0) : ∀ᶠ n in horizon, f n ≠ 0 := by
  apply Ultrafilter.eventually_not.mpr
  intro h'
  exact h (Germ.coe_eq.mpr (show f =ᶠ[horizon] (fun _ => (0:ℚ)) from h'))

lemma speed_eq (v : Fin 3) {x : ℝ} (h : Tendsto (growth N v f) horizon (𝓝 x)) :
    speed N v (↑f) = x :=
  h.limUnder_eq

lemma compact_tendsto {f : ℕ → ℝ} {a b : ℝ}
    (h : ∀ᶠ n in horizon, f n ∈ Set.Icc a b) :
    ∃ x, Tendsto f horizon (𝓝 x) := by
  obtain ⟨x,_,hx⟩ := (isCompact_Icc (a:=a) (b:=b)).ultrafilter_le_nhds'
    (Ultrafilter.map f (hyperfilter ℕ)) h
  exact ⟨x,hx⟩

lemma small_const (hN : Tendsto N horizon atTop) (a : ℝ) :
    Tendsto (fun n => a/(N n:ℝ)) horizon (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hN)

lemma speed_rat (hN : Tendsto N horizon atTop) (v : Fin 3) (q : ℚ) :
    speed N v (algebraMap ℚ BoundaryField q) = 0 := by
  have hρ : algebraMap ℚ BoundaryField =
      (Germ.coeRingHom horizon).comp (Pi.constRingHom ℕ ℚ) := Subsingleton.elim _ _
  rw [hρ]
  exact speed_eq (f:=fun _ => q) v (small_const hN (Real.logb 2 (localMag v q)))

end Vocabulary
