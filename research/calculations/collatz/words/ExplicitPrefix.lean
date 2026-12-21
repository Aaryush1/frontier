import ExplicitHeight
import HighExclusion
import FiniteMarks
import PrefixDef

/-!
# A polynomial observation horizon

The proof specializes the finite marked-prefix argument of PrefixFour.
In this form the numerical observation radius is visible, allowing the
separation of many observation windows on a geometric sequence of scales.
-/

namespace CollatzAlphabet.Novel
open CollatzVisits Finset Filter Vocabulary

def radius (C : ℕ) : ℕ :=
  let q := 6*(C+5)+1
  let H := 4*(C+5)+1
  let m := 2*q+3
  cutoff C m (m*budget q H+1)

theorem explicit_four (C : ℕ) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ x ≤ 2^n,
      Set.InjOn (fun i : ℕ => T^[i] x) (Set.Iic (radius C*n)) →
      C*(4*n) < prefixCount (bits x) (4*n) (radius C*n) := by
  let q := 6*(C+5)+1
  let H := 4*(C+5)+1
  let m := 2*q+3
  let L := budget q H
  let D := m*L+1
  let R := marksRadius (C+5) m D
  let r := 4*(C+5)*R+1
  obtain ⟨n₀,hu⟩ := endpoint_height q H r R
  by_contra! hf
  choose N hN x hx hi hc using fun n ↦ hf (max n₀ (n+1))
  have hlong : Tendsto N horizon atTop :=
    tendsto_atTop_mono (f:=id) (fun n ↦ (Nat.le_succ n).trans
      ((max_le_iff.mp (hN n)).2)) Nat.hyperfilter_le_atTop
  have h1 (n : ℕ) : 1 ≤ N n := (Nat.le_add_left 1 n).trans (max_le_iff.mp (hN n)).2
  choose V t a b hq hH hb ht hs hp hh using fun n ↦
    finite_marks (x:=x n) (C:=C) (n:=N n) (m:=m) (D:=D) (hi n) (hc n) (h1 n)
  have htime (i : Fin m) (n : ℕ) : t n i ≤ R*N n :=
    (ht n i).2.trans (hb n)
  have small (i : Fin m) (n : ℕ) : T^[t n i] (x n) ≤ 2^(L*N n) := by
    obtain ⟨s,hl,he⟩ := hp n i
    exact hu _ (max_le_iff.mp (hN n)).1 _ (hx n) _ _ s (hq n) (hH n) hl he (htime i n)
  exact high_exclusion (x:=x) (m:=m) (q:=q) (H:=H) (D:=D) (r:=r) hlong h1
    (Nat.lt_succ_self _) (Nat.lt_succ_self _) V hq hH (fun i n ↦ t n i)
    htime (fun i n ↦ hp n i) small (fun i j hij n ↦ hs n i j hij)
    (fun i j n u hi hj ↦ hh n u ((ht n i).1.trans hi) (hj.trans (ht n j).2))

end CollatzAlphabet.Novel
