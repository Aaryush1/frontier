import ApproximationLaw

/-!
# Global minima of individual orbits have a limiting probability distribution
-/
open Finset Real CollatzConjecture
namespace CollatzVisits.Transfer
open CollatzVisits.Twins
noncomputable section


open Filter Topology
open scoped Classical

variable {F : ℕ → ℕ} {x y M : ℕ}

lemma has_state (F : ℕ → ℕ) (x : ℕ) : ∃ y, ∃ n : ℕ, F^[n] x = y :=
  ⟨x,0,rfl⟩

def leastState (F : ℕ → ℕ) (x : ℕ) := Nat.find (has_state F x)

def minimumState := leastState collatzStep

lemma least_attained (F : ℕ → ℕ) (x : ℕ) : ∃ n : ℕ, F^[n] x = leastState F x :=
  Nat.find_spec (has_state F x)

lemma least_le (F : ℕ → ℕ) (x n : ℕ) : leastState F x ≤ F^[n] x :=
  Nat.find_min' (has_state F x) ⟨n,rfl⟩

lemma least_avoids : M < leastState F x ↔ entry F M x = none := by
  rw [entry_none]
  constructor
  · exact fun h n ↦ h.trans_le (least_le _ _ _)
  intro h
  obtain ⟨n,e⟩ := least_attained F x
  rw [←e]
  exact h n

theorem minimum_shortcut : minimumState = leastState T := by
  funext x
  have h (b : ℕ) : b < minimumState x ↔ b < leastState T x := by
    rw [minimumState,least_avoids,same_entry,least_avoids]
  exact le_antisymm (le_of_not_gt fun h' ↦ (lt_irrefl _ ((h _).mp h')))
    (le_of_not_gt fun h' ↦ lt_irrefl _ ((h _).mpr h'))

lemma least_on_entry (h : entry F M x = some y) : leastState F x = leastState F y := by
  obtain ⟨hy,n,hn,he⟩ := entry_some h
  apply le_antisymm
  · obtain ⟨k,hk⟩ := least_attained F y
    rw [←hk,←hn,←Function.iterate_add_apply]
    exact least_le _ _ _
  obtain ⟨k,hk⟩ := least_attained F x
  have a : leastState F x ≤ M := (least_le _ _ n).trans (hn.le.trans hy)
  have nk : n ≤ k := le_of_not_gt fun e ↦ (he k e).not_ge (hk.le.trans a)
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le' nk
  rw [Function.iterate_add_apply,hn] at hk
  exact (least_le F y l).trans_eq hk

theorem minimum_converges : Converges minimumState := by
  apply seen_law
  intro M
  refine ⟨fun v ↦ minimumState (v.getD 0),fun x h ↦ ?_⟩
  cases he : entry collatzStep M x with
  | none => exact False.elim (h he)
  | some y => exact least_on_entry he

theorem minimum_distribution :
    (∀ y, 0 ≤ law minimumState {y}) ∧
    (∑' y, law minimumState {y}) = 1 ∧
    ∀ E : Set ℕ, law minimumState E =
      ∑' y, if y ∈ E then law minimumState {y} else 0 :=
  minimum_converges.probability

lemma minimum_tail (M : ℕ) : law minimumState (Set.Ioi M) = missing M := by
  unfold law missing
  apply congrArg density
  funext x
  simp only [observes,Set.mem_Ioi,minimumState,least_avoids,Set.mem_singleton_iff]

lemma minimum_pos (hx : 0 < x) : 0 < minimumState x := by
  rw [minimum_shortcut]
  obtain ⟨k,hk⟩ := least_attained T x
  rw [←hk]
  exact orbit_pos hx _

lemma minimum_one (hx : 0 < x) : minimumState x = 1 ↔ ∃ n, collatzStep^[n] x = 1 := by
  constructor
  · intro h
    rw [←h]
    exact least_attained _ _
  rintro ⟨n,hn⟩
  exact le_antisymm ((least_le _ _ n).trans hn.le) (minimum_pos hx)

/-- The proportion reaching 1 has a natural density. This leaves its value open. -/
theorem density_to_one :
    ∃ d ∈ Set.Icc (0:ℝ) 1, Tendsto
      (fun X : ℕ ↦ ((#((Icc 1 X).filter fun x ↦ ∃ n, collatzStep^[n] x = 1)):ℝ) / X)
      atTop (𝓝 d) := by
  refine ⟨law minimumState {1},minimum_converges.mem _,?_⟩
  apply (minimum_converges.limit {1}).congr'
  apply Eventually.of_forall
  intro X
  unfold frequency
  have he : ∀ x ∈ Icc 1 X, minimumState x ∈ ({1}:Set ℕ) ↔ ∃ n, collatzStep^[n] x = 1 :=
    fun _ hx ↦ minimum_one (mem_Icc.mp hx).1
  have e := filter_congr he
  apply congrArg (fun A : Finset ℕ ↦ (#A:ℝ)/X)
  exact (by congr! : _ = ((Icc 1 X).filter fun x ↦ minimumState x ∈ ({1}:Set ℕ))).trans e

end
end CollatzVisits.Transfer

#print axioms CollatzVisits.Transfer.minimum_converges
#print axioms CollatzVisits.Transfer.minimum_distribution
#print axioms CollatzVisits.Transfer.minimum_shortcut
#print axioms CollatzVisits.Transfer.density_to_one
