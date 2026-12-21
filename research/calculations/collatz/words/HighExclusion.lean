import ArchRigidity
import ScaledStates
import IndexedDependence

/-!
# No long chain of widely separated high endpoints of bounded height

For a given vocabulary size, the number of endpoints is fixed before
the bound on the number of pieces. The whole argument takes place
on one unbounded sequence of scales.
-/
noncomputable section
namespace CollatzAlphabet
open Vocabulary Filter Finset CollatzVisits

variable {N x : ℕ → ℕ} {q H r m R L D : ℕ}

theorem high_exclusion (hN : Tendsto N horizon atTop) (h1 : ∀ n, 1 ≤ N n)
    (hg : m*L < D) (hm : 2*q+2 < m)
    (V : ℕ → Finset Letter) (hq : ∀ n, #(V n) ≤ q)
    (hH : ∀ n, ∀ v ∈ V n, v.1 ≤ H*N n)
    (t : Fin m → ℕ → ℕ) (ht : ∀ i n, t i n ≤ R*N n)
    (hp : ∀ i n, ∃ s ≤ r, Parses (bits (x n)) (V n) 0 (t i n) s)
    (hu : ∀ i n, T^[t i n] (x n) ≤ 2^(L*N n))
    (hs : ∀ i j, i < j → ∀ n, t i n + D*N n ≤ t j n)
    (hh : ∀ i j n u, t i n ≤ u → u ≤ t j n → 2^(N n) ≤ T^[u] (x n)) :
    False := by
  let g := actualScale hN
  let k (i : Fin m) := ticks x (t i)
  obtain ⟨s,φ,w,E,d,c,Q,U,hc,hclock,hq',he⟩ := parsed_dependence_seq x N h1 g
    (fun _ ha => ha) V hq hH t k ht (fun i => ticks_le _ _) hp (by simpa using hm)
  let z (i : Fin m) := (↑(corrected x (t i)) : BoundaryField)
  have hclear (i : Fin m) : mv φ (d i) * (↑(ratio (t i) (k i)) : BoundaryField) =
      algebraMap ℚ BoundaryField (c i) * mv φ E := clear_ratio (hclock i)
  have hstate (i : Fin m) : mv φ (d i) * z i =
      algebraMap ℚ BoundaryField (c i) * mv φ E * state x (t i) := by
    unfold z
    rw [corrected_eq,← mul_assoc,hclear]
  have hrate (i : Fin m) : w 1 E = w 1 (d i) + speed N 1 (↑(ratio (t i) (k i))) :=
    U.shift_rates (moderate_ratio (ht i) (ticks_le _ _)) (hc i) (hclear i) 1
  have hdist (i j : Fin m) (hij : i < j) :
      (Fintype.card (Fin m):ℝ)*L < w 1 (d j) - w 1 (d i) := by
    have hl : (Fintype.card (Fin m):ℝ)*L < (D:ℝ) := by
      rw [Fintype.card_fin]
      exact_mod_cast hg
    have hz := time_separation hN (ht i) (ticks_le x (t i)) (ht j) (ticks_le x (t j))
      (hs i j hij)
    unfold k at *
    linarith only [hrate i,hrate j,hz,hl]
  have hgap (i j : Fin m) (hij : i ≠ j) :
      (Fintype.card (Fin m):ℝ)*L < |w 1 (d i) - w 1 (d j)| := by
    rcases lt_or_gt_of_ne hij with h|h
    · rw [abs_sub_comm]
      exact (hdist i j h).trans_le (le_abs_self _)
    · exact (hdist j i h).trans_le (le_abs_self _)
  have hpos (i : Fin m) (n : ℕ) : 0 < T^[t i n] (x n) :=
    lt_of_lt_of_le (by positivity) (hh i i n _ le_rfl le_rfl)
  let last : Fin m := ⟨m-1,by omega⟩
  have hlast (i : Fin m) (n : ℕ) : t i n ≤ t last n := by
    by_cases h : i = last
    · rw [h]
    have h' : i < last := lt_of_le_of_ne (by change i.val ≤ m-1; omega) h
    exact (Nat.le_add_right _ _).trans (hs i last h' n)
  exact clock_independence (x:=fun i => state x (t i)) (z:=z) (Z:=z last)
    U (Nat.cast_nonneg L) (fun i => state_moderate (hu i)) (fun i => state_nz (hpos i))
    (fun v i => state_allowance hN (hpos i) (hu i) v) hc hstate
    (corrected_moderate (ht last) (hu last)) (corrected_ne (hpos last))
    (fun i => corrected_close hN (ht last) (hlast i) (hu last) (hu i) (hh i last))
    hgap ⟨Q,hq',he⟩

end CollatzAlphabet
