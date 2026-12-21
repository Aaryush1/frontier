import Padded

/-!
# Locating the first crossing of the relaxed barrier

At level j use packets at level j+L, without increasing the number of
times at which they are used. This yields a geometric saving.
-/
open Finset Real
open scoped Classical
namespace CollatzVisits.Critical.Edge.Synchronous
noncomputable section

def sectionAt (S : Finset ℕ) (m L j : ℕ) :=
  (range (extent m j)).biUnion (trays S m (j+L))

def failures (S : Finset ℕ) (m L : ℕ) := (range (m+1)).biUnion (sectionAt S m L)

lemma level_add (j L : ℕ) : level (j+L) = level j + 16*(L:ℝ) := by
  unfold level depth
  push_cast
  ring

variable {L : ℕ}

lemma assign {m i t y : ℕ} {S : Finset ℕ} (hy : y ∈ S) (hi : i ≤ m)
    (he : t=i ∨ t=m-i) (hs : position t y + 16*(L:ℝ) < -wall i)
    (hl : -wall i-17 ≤ position t y + 16*(L:ℝ)) : y ∈ failures S m L := by
  let j := Nat.log 4 i
  let a := odds t y + depth (j+L) + 1
  let b := ⌊p*t⌋₊ - a
  have hh : position t y < -level (j+L) := by
    rw [level_add]
    change position t y + 16*(L:ℝ) < -level j at hs
    linarith
  have hu : -level (j+L)-17 ≤ position t y := by
    rw [level_add]
    change -level j-17 ≤ position t y + 16*(L:ℝ) at hl
    linarith
  have ha : a ≤ ⌊p*t⌋₊ := by
    apply Nat.le_floor
    unfold a
    push_cast
    unfold position level at hh
    linarith
  have hb : ⌊p*t⌋₊ ≤ a + 17 := by
    have hp := p_pos
    have hx := Nat.floor_le (by positivity : 0 ≤ p*t)
    suffices (⌊p*t⌋₊:ℝ) ≤ (a:ℝ) + 17 by exact_mod_cast this
    unfold a
    push_cast
    unfold position level at hu
    linarith
  have hj : j ≤ m := (Nat.log_le_self _ _).trans hi
  have hx : i < extent m j := lt_min (Nat.lt_succ_of_le hi)
    (Nat.lt_pow_succ_log_self (by decide) i)
  have hv : y ∈ packet S t (j+L) b := mem_filter.mpr ⟨hy,show a+b = _ by unfold b;omega,hh⟩
  refine mem_biUnion.mpr ⟨j,mem_range.mpr (Nat.lt_succ_of_le hj),
    mem_biUnion.mpr ⟨i,mem_range.mpr hx,mem_biUnion.mpr ⟨b,mem_range.mpr (by unfold b;omega),?_⟩⟩⟩
  rcases he with he|he
  · rw [he] at hv;exact mem_union_left _ hv
  rw [he] at hv
  exact mem_union_right _ hv

lemma breach {m y : ℕ} {S : Finset ℕ} (hy : y ∈ S) {t : ℕ} (ht : t+1 ≤ m)
    (hg : fence m t (position t y + 16*(L:ℝ)))
    (hb : ¬ fence m (t+1) (position (t+1) y + 16*(L:ℝ))) :
    y ∈ failures S m L := by
  have h1 : -wall t ≤ position t y + 16*(L:ℝ) := hg.1
  have h2 : -wall (m-t) ≤ position t y + 16*(L:ℝ) := hg.2
  have hp := position_next t y
  by_cases h : wing (t+1) (position (t+1) y + 16*(L:ℝ))
  · have hu : position (t+1) y + 16*(L:ℝ) < -wall (m-(t+1)) := lt_of_not_ge (fun h' ↦ hb ⟨h,h'⟩)
    apply assign hy (Nat.sub_le m (t+1)) (Or.inr (by omega)) hu
    have hr := wall_step (m-(t+1))
    rw [show m-(t+1)+1=m-t by omega] at hr
    linarith
  apply assign hy ht (Or.inl rfl) (lt_of_not_ge h)
  linarith [wall_mono (Nat.le_succ t)]

lemma cover_relaxed (S : Finset ℕ) (m L : ℕ) :
    S ⊆ S.filter (relaxed L m) ∪ failures S m L := by
  intro y hy
  by_cases hs : relaxed L m y
  · exact mem_union_left _ (mem_filter.mpr ⟨hy,hs⟩)
  apply mem_union_right
  unfold relaxed at hs
  push Not at hs
  have hz : fence m 0 (position 0 y + 16*(L:ℝ)) := by
    have h (i : ℕ) : wing i (position 0 y + 16*(L:ℝ)) := by
      simp only [wing,position,odds_zero,Nat.cast_zero,mul_zero,sub_zero]
      linarith [wall_pos i,Nat.cast_nonneg (α:=ℝ) L]
    exact ⟨h _,h _⟩
  have he := Nat.find_spec hs
  cases h : Nat.find hs with
  | zero => rw [h] at he;exact False.elim (he.2 hz)
  | succ t =>
    rw [h] at he
    exact breach hy he.1 (by
      by_contra ha
      exact Nat.find_min hs (m:=t) (by omega) ⟨by omega,ha⟩) he.2

end
end CollatzVisits.Critical.Edge.Synchronous
