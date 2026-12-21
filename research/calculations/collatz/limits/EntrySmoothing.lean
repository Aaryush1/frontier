import LandingCount

/-!
# Uniform control under small translations by a power of three
-/
open Finset Real CollatzConjecture
namespace CollatzVisits.Transfer
open CollatzVisits.Twins
noncomputable section


open Filter Topology
open scoped Classical
variable {M X x y z j k d n R : ℕ}

variable {ε : ℝ}

abbrev BarrierLaw := Set (Option ℕ) → ℝ

def sampleLaw (M X : ℕ) : BarrierLaw := fun E ↦ frequency (entry collatzStep M) E X

def Smoothing (μ : BarrierLaw) (n D : ℕ) (ε : ℝ) : Prop :=
  μ {none} ≤ ε ∧ ∀ d ≤ D, ∀ E, |μ (shiftedEvent (3^n*d) E) - μ E| ≤ ε

lemma missed_le_late (M X n : ℕ) : sampleLaw M X {none} ≤ (#(late M n X):ℝ)/X := by
  generalize he : ({none} : Set (Option ℕ)) = E
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro x hx
  obtain ⟨hi,h⟩ := mem_filter.mp hx
  rw [←he] at h
  exact mem_filter.mpr ⟨hi,avoids_high h n⟩

lemma cutoff_size (he : 0 < ε) (R : ℕ) :
    ∃ n L : ℕ, 1 ≤ L ∧ ∀ M X D, L ≤ M → M ≤ X → X ≤ (M+1)*R → L*D ≤ M →
      Smoothing (sampleLaw M X) n D ε := by
  obtain ⟨n,hn⟩ := early_landing R (ε/2) (by positivity)
  obtain ⟨k,hk⟩ := exists_nat_gt (surface n / (ε/2))
  let L := 2^n+k
  have lp : 1 ≤ L := by unfold L;exact (show 0 < 2^n by positivity).trans_le (Nat.le_add_right ..)
  have ls : (surface n:ℝ) ≤ (ε/2) * L := by
    have e := (div_lt_iff₀ (by positivity)).mp hk
    have l : (k:ℝ) ≤ L := by exact_mod_cast (Nat.le_add_left k (2^n))
    linarith [mul_le_mul_of_nonneg_left l he.le]
  refine ⟨n,L,lp,fun M X D hm hx hX hd ↦ ?_⟩
  have xp := (lp.trans hm).trans hx
  have h₁ := hn M X ((Nat.le_add_right _ _).trans hm) hx hX
  have h₂ := missed_le_late M X n
  refine ⟨by linarith,fun d h E ↦ (translate_error M n d E xp).trans ?_⟩
  have h₃ : (L:ℝ)*d ≤ X := by exact_mod_cast ((Nat.mul_le_mul_left L h).trans (hd.trans hx))
  have h₄ : surface n * (d:ℝ) / X ≤ ε/2 := by
    rw [div_le_iff₀ (by positivity)]
    refine (mul_le_mul_of_nonneg_right ls (by positivity : (0:ℝ) ≤ d)).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left h₃ (by positivity)
  linarith

/-- The samples include all X ≥ M, even with no prescribed upper bound on X/M. -/
theorem sample_smoothing (ε : ℝ) (he : 0 < ε) :
    ∃ n L : ℕ, 1 ≤ L ∧ ∀ M X D, L ≤ M → M ≤ X → L*D ≤ M →
      Smoothing (sampleLaw M X) n D ε := by
  obtain ⟨R,hr,hR⟩ := uniform_entry (ε/8) (by positivity)
  obtain ⟨n,L,lp,h⟩ := cutoff_size (by positivity : 0 < ε/2) R
  refine ⟨n,L,lp,fun M X D hm hx hd ↦ ?_⟩
  rcases le_total X ((M+1)*R) with hi|hi
  · obtain ⟨p,q⟩ := h M X D hm hx hi hd
    exact ⟨p.trans (by linarith),fun d hd' E ↦ (q d hd' E).trans (by linarith)⟩
  let Y := (M+1)*R
  have hy : M ≤ Y := Nat.le_trans (Nat.le_succ M) (Nat.le_mul_of_pos_right _ hr)
  have close (E : Set (Option ℕ)) : |sampleLaw M X E - sampleLaw M Y E| ≤ ε/4 := by
    have b := hR M Y le_rfl E
    rw [abs_sub_comm] at b
    exact ((abs_sub_le _ _ _).trans (add_le_add (hR M X hi E) b)).trans (by linarith)
  obtain ⟨p,q⟩ := h M Y D hm hy le_rfl hd
  refine ⟨by linarith [(abs_le.mp (close {none})).2],fun d hd' E ↦ ?_⟩
  have a := abs_le.mp (close (shiftedEvent (3^n*d) E))
  have b := abs_le.mp (close E)
  have c := abs_le.mp (q d hd' E)
  exact abs_le.mpr ⟨by linarith,by linarith⟩

def FirstLaw (M : ℕ) (μ : BarrierLaw) : Prop :=
  μ = law (entry collatzStep M) ∨ ∃ X ≥ M, μ = sampleLaw M X

lemma sample_first (hx : M ≤ X) : FirstLaw M (sampleLaw M X) := .inr ⟨X,hx,rfl⟩

lemma limit_first (M : ℕ) : FirstLaw M (law (entry collatzStep M)) := .inl rfl

theorem entry_smoothing (ε : ℝ) (he : 0 < ε) :
    ∃ n L : ℕ, 1 ≤ L ∧ ∀ M D, L ≤ M → L*D ≤ M →
    ∀ μ, FirstLaw M μ → Smoothing μ n D ε := by
  obtain ⟨n,L,lp,h⟩ := sample_smoothing ε he
  refine ⟨n,L,lp,fun M D hm hd μ hμ ↦ ?_⟩
  rcases hμ with rfl|⟨X,hX,rfl⟩
  · have c := (entry_stable M).converges
    refine ⟨le_of_tendsto (c.limit _) (eventually_atTop.mpr ⟨M,fun X hX ↦
      (h M X D hm hX hd).1⟩),fun d hd' E ↦ ?_⟩
    apply le_of_tendsto ((c.limit _).sub (c.limit E)).abs
    exact eventually_atTop.mpr ⟨M,fun X hX ↦ (h M X D hm hX hd).2 d hd' E⟩
  exact h M X D hm hX hd


end
end CollatzVisits.Transfer

#print axioms CollatzVisits.Transfer.entry_smoothing
