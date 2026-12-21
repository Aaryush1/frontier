import RelativeDensity

/-!
# Laws of observations on uniformly sampled positive starts
-/
open Finset Real CollatzConjecture
namespace CollatzVisits.Transfer
open CollatzVisits.Twins
noncomputable section


open Filter Topology
open scoped Classical
variable {α : Type*} {M X : ℕ} {g : ℕ → α}

/-- Indicator of a specified set of outcomes. -/
def observes (g : ℕ → α) (E : Set α) (x : ℕ) : ℝ :=
  if g x ∈ E then 1 else 0

def frequency (g : ℕ → α) (E : Set α) (X : ℕ) :=
  ((#((Icc 1 X).filter fun x ↦ g x ∈ E)):ℝ) / X

def law (g : ℕ → α) (E : Set α) := density (observes g E)

/-- Total variation convergence with the supremum-over-events convention. -/
def Converges (g : ℕ → α) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ X, N ≤ X → ∀ E, |frequency g E X - law g E| ≤ ε

/-- Observations which are unchanged by a shortcut step above M. -/
def Stable (M : ℕ) (g : ℕ → α) : Prop := ∀ x, M < x → g x = g (T x)

lemma observes_bounds (g : ℕ → α) (E : Set α) (x : ℕ) :
    0 ≤ observes g E x ∧ observes g E x ≤ 1 := by
  unfold observes
  split <;> norm_num

lemma Stable.test (s : Stable M g) (E : Set α) : Test M (observes g E) where
  lo x := (observes_bounds g E x).1
  hi x := (observes_bounds g E x).2
  step x hx := by unfold observes;rw [s x hx]

lemma frequency_eq (g : ℕ → α) (E : Set α) (X : ℕ) :
    frequency g E X = average (observes g E) 1 X := by
  unfold frequency average block observes
  rw [←sum_boole,←Ico_add_one_right_eq_Icc,sum_Ico_eq_sum_range]
  simp

lemma frequency_univ (g : ℕ → α) (hX : 0 < X) : frequency g Set.univ X = 1 := by
  rw [frequency_eq]
  simp [average,block,observes,div_self (by positivity : (X:ℝ) ≠ 0)]

lemma frequency_mem (g : ℕ → α) (E : Set α) (X : ℕ) :
    0 ≤ frequency g E X ∧ frequency g E X ≤ 1 := by
  unfold frequency
  refine ⟨by positivity,?_⟩
  by_cases he : X = 0
  · simp [he]
  apply (div_le_one (by positivity)).mpr
  apply Nat.cast_le.mpr
  exact (card_filter_le _ _).trans (by simp)

lemma frequency_congr {E F : Set α} (h : ∀ x ∈ Icc 1 X, g x ∈ E ↔ g x ∈ F) :
    frequency g E X = frequency g F X := by
  unfold frequency
  rw [filter_congr h]

theorem relative_law (ε : ℝ) (he : 0 < ε) :
    ∃ R : ℕ, 1 ≤ R ∧ ∀ M X, (M+1)*R ≤ X →
    ∀ g : ℕ → α, Stable M g → ∀ E, |frequency g E X - law g E| ≤ ε := by
  obtain ⟨R,hr,h⟩ := relative_density ε he
  refine ⟨R,hr,fun M X hx g s E ↦ ?_⟩
  rw [frequency_eq]
  exact h M X hx _ (s.test E)

theorem Stable.converges (s : Stable M g) : Converges g := by
  intro ε he
  obtain ⟨R,_,h⟩ := relative_law (α:=α) ε he
  exact ⟨(M+1)*R,fun X hx ↦ h M X hx g s⟩

lemma Converges.limit (s : Converges g) (E : Set α) :
    Tendsto (frequency g E) atTop (𝓝 (law g E)) := by
  rw [Metric.tendsto_atTop]
  intro ε he
  obtain ⟨N,hN⟩ := s (ε/2) (by positivity)
  exact ⟨N,fun X hx ↦ by rw [Real.dist_eq];exact (hN X hx E).trans_lt (by linarith)⟩

lemma Converges.mem (s : Converges g) (E : Set α) : 0 ≤ law g E ∧ law g E ≤ 1 :=
  ⟨ge_of_tendsto (s.limit E) (Eventually.of_forall fun i ↦ (frequency_mem g E i).1),
    le_of_tendsto' (s.limit E) (fun i ↦ (frequency_mem g E i).2)⟩

lemma Converges.univ (s : Converges g) : law g Set.univ = 1 := by
  apply tendsto_nhds_unique (s.limit _)
  apply tendsto_const_nhds.congr'
  exact eventually_atTop.mpr ⟨1,fun X hx ↦ (frequency_univ g hx).symm⟩

end
end CollatzVisits.Transfer

#print axioms CollatzVisits.Transfer.relative_law
