import HighExclusion
import UniformCoding
import FiniteMarks
import PrefixDef

/-!
# A uniform finite-prefix theorem at widths divisible by four

Choose the vocabulary bound before the number of endpoints, then
the height bound, and only then their separation. A hypothetical
failure at arbitrarily large scales contradicts high_exclusion.
-/
namespace CollatzAlphabet
open Filter Vocabulary Finset CollatzVisits

theorem prefix_four (C J : ℕ) :
    ∃ R n₀ : ℕ, 1 ≤ R ∧ ∀ n ≥ n₀, ∀ x ≤ 2^(J*n),
      Set.InjOn (fun t : ℕ => T^[t] x) (Set.Iic (R*n)) →
      C*(4*n) < prefixCount (bits x) (4*n) (R*n) := by
  let q := 6*(C+5)+1
  let H := 4*(C+5)+1
  let m := 2*q+3
  obtain ⟨L,hL⟩ := uniform_height J q H
  let D := m*L+1
  let R := marksRadius (C+5) m D
  let B := cutoff C m D
  let r := 4*(C+5)*R+1
  obtain ⟨n₀,hu⟩ := hL r R
  refine ⟨B,?_⟩
  have hB : 1 ≤ B := by unfold B cutoff; omega
  by_contra! hf
  have hbad (n : ℕ) : ∃ k ≥ max n₀ (n+1), ∃ x ≤ 2^(J*k),
      Set.InjOn (fun t : ℕ => T^[t] x) (Set.Iic (B*k)) ∧
      prefixCount (bits x) (4*k) (B*k) ≤ C*(4*k) :=
    hf (max n₀ (n+1)) hB
  choose N hN x hx hi hc using hbad
  have hlong : Tendsto N horizon atTop :=
    tendsto_atTop_mono (f:=id) (fun n => (Nat.le_succ n).trans
      ((max_le_iff.mp (hN n)).2)) Nat.hyperfilter_le_atTop
  have h1 (n : ℕ) : 1 ≤ N n := (Nat.le_add_left 1 n).trans (max_le_iff.mp (hN n)).2
  choose V t a b hq hH hb ht hs hp hh using fun n =>
    finite_marks (x:=x n) (C:=C) (n:=N n) (m:=m) (D:=D) (hi n) (hc n) (h1 n)
  have htime (i : Fin m) (n : ℕ) : t n i ≤ R*N n :=
    (ht n i).2.trans (hb n)
  have small (i : Fin m) (n : ℕ) : T^[t n i] (x n) ≤ 2^(L*N n) := by
    obtain ⟨s,hl,he⟩ := hp n i
    exact hu _ (max_le_iff.mp (hN n)).1 _ (hx n) _ _ s (hq n) (hH n) hl he (htime i n)
  exact high_exclusion (x:=x) (m:=m) (q:=q) (H:=H) (D:=D) (r:=r) hlong h1
    (Nat.lt_succ_self _) (Nat.lt_succ_self _) V hq hH (fun i n => t n i)
    htime (fun i n => hp n i) small (fun i j hij n => hs n i j hij)
    (fun i j n u hi hj => hh n u ((ht n i).1.trans hi) (hj.trans (ht n j).2))

end CollatzAlphabet
