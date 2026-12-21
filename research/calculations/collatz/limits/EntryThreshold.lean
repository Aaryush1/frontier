import NaturalBounds

/-!
# A sharp criterion for moving first-entry thresholds
-/
open Finset Real CollatzConjecture
namespace CollatzVisits.Transfer
open CollatzVisits.Twins
noncomputable section


open Filter Topology
open scoped Classical
variable {M x X : ℕ}

/-- Low states can be seen at first entry only when the start itself is low. -/
def lowHalf (M : ℕ) : Set (Option ℕ) := {o | ∃ y, o = some y ∧ 2*y ≤ M}

lemma lowHalf_iff (M x : ℕ) : entry collatzStep M x ∈ lowHalf M ↔ 2*x ≤ M := by
  constructor
  · rintro ⟨y,h,hy⟩
    obtain ⟨_,n,hn,he⟩ := entry_some h
    cases n with
    | zero =>
      rw [Function.iterate_zero_apply] at hn
      omega
    | succ n =>
      rw [Function.iterate_succ_apply'] at hn
      have e := he n (by omega)
      let z := collatzStep^[n] x
      have hz : z ≤ 2*collatzStep z := by
        unfold collatzStep
        split
        next e => rw [Nat.even_iff] at e;omega
        omega
      change collatzStep z = y at hn
      change M < z at e
      omega
  intro h
  exact ⟨x,entry_now _ (by omega),h⟩

lemma lowHalf_count (M X : ℕ) :
    frequency (entry collatzStep M) (lowHalf M) X = (↑(min X (M/2)) : ℝ)/X := by
  unfold frequency
  have eq : #((Icc 1 X).filter fun x ↦ entry collatzStep M x ∈ lowHalf M) = min X (M/2) := by
    have h : ((Icc 1 X).filter fun x ↦ entry collatzStep M x ∈ lowHalf M) =
        Icc 1 (min X (M/2)) := by
      ext x
      simp only [mem_filter,mem_Icc,lowHalf_iff]
      omega
    rw [h,Nat.card_Icc]
    omega
  rw [eq]

lemma lowHalf_null (M : ℕ) : law (entry collatzStep M) (lowHalf M) = 0 := by
  apply tendsto_nhds_unique ((entry_stable M).converges.limit _)
  rw [Metric.tendsto_atTop]
  intro ε he
  obtain ⟨n,hn⟩ := exists_nat_gt (M/ε)
  refine ⟨n+1,fun X hx ↦ ?_⟩
  have hp : 0 < X := by omega
  have ht := hn.trans (show (n:ℝ) < X by exact_mod_cast (show n < X by omega))
  rw [div_lt_iff₀ he] at ht
  rw [Real.dist_eq,sub_zero,lowHalf_count,abs_of_nonneg (by positivity),div_lt_iff₀ (by positivity)]
  have h : ((min X (M/2) : ℕ) : ℝ) ≤ M := by exact_mod_cast (show min X (M/2) ≤ M by omega)
  linarith

def MovingEntry (b : ℕ → ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ X ≥ N, ∀ E,
    |frequency (entry collatzStep (b X)) E X - law (entry collatzStep (b X)) E| ≤ ε

lemma moving_sufficient {b : ℕ → ℕ} (h : Tendsto (fun X ↦ (b X : ℝ)/X) atTop (𝓝 0)) :
    MovingEntry b := by
  intro ε he
  obtain ⟨R,hr,e⟩ := uniform_entry ε he
  have rp : (0:ℝ) < R := by exact_mod_cast (show 0 < R from hr)
  obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp h (1/(2*R)) (by positivity)
  refine ⟨N+2*R,fun X hx ↦ e _ X ?_⟩
  have xp : 0 < X := by omega
  have d := hN X (by omega)
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (by positivity),div_lt_div_iff₀
    (by positivity) (by positivity)] at d
  have h1 : 2*(R:ℝ) ≤ X := by exact_mod_cast (show 2*R ≤ X by omega)
  exact_mod_cast (show ((b X:ℝ)+1)*R ≤ X by linarith)

lemma moving_necessary {b : ℕ → ℕ} (h : MovingEntry b) :
    Tendsto (fun X ↦ (b X : ℝ)/X) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε he
  obtain ⟨N,hN⟩ := h (min (ε/4) (1/2)) (lt_min (by positivity) (by norm_num))
  obtain ⟨k,hk⟩ := exists_nat_gt (2/ε)
  refine ⟨N+k+1,fun X hx ↦ ?_⟩
  have xp : 0 < X := by omega
  have h1 := hN X (by omega) (lowHalf (b X))
  rw [lowHalf_null,lowHalf_count,sub_zero,abs_of_nonneg (by positivity)] at h1
  obtain ⟨e₁,e₂⟩ := le_min_iff.mp h1
  rw [div_le_iff₀ (by positivity)] at e₁ e₂
  have hl : min X (b X / 2) < X := by
    have hp : (0:ℝ) < X := by positivity
    exact_mod_cast (show (↑(min X (b X/2)) : ℝ) < X by linarith)
  rw [min_eq_right (by omega)] at e₁
  have h2 : (b X:ℝ) ≤ 2*↑(b X/2:ℕ) + 1 := by
    exact_mod_cast (show b X ≤ 2*(b X/2)+1 by omega)
  have hh := hk.trans (show (k:ℝ) < X by exact_mod_cast (show k < X by omega))
  rw [div_lt_iff₀ he] at hh
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (by positivity),div_lt_iff₀ (by positivity)]
  linarith

theorem moving_iff (b : ℕ → ℕ) :
    MovingEntry b ↔ Tendsto (fun X ↦ (b X : ℝ)/X) atTop (𝓝 0) :=
  ⟨moving_necessary,moving_sufficient⟩

end
end CollatzVisits.Transfer

#print axioms CollatzVisits.Transfer.moving_iff
