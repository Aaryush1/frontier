import RampIntercept
import RampUniform
/-!
# The harmonic limit of expected heights

The height is a submartingale. Its expectation has a finite limit
for every starting state. This gives a harmonic function of the
affine pair, zero exactly at a joint meeting.
-/
open Real Filter
open scoped Topology
namespace CollatzVisits.Twins
noncomputable section

def heightLimit (s : S) : ℝ := ⨆ n : ℕ, run n height s

lemma height_bdd (s : S) : BddAbove (Set.range (fun n : ℕ => run n height s)) := by
  obtain ⟨K,_,h⟩ := additive_bound
  refine ⟨height s+K*live s+weight s,?_⟩
  rintro _ ⟨n,rfl⟩
  exact h n s

lemma le_limit (n : ℕ) (s : S) : run n height s ≤ heightLimit s :=
  le_ciSup (height_bdd s) n

lemma floor_limit (s : S) : height s ≤ heightLimit s := le_limit 0 s

lemma limit_nonneg (s : S) : 0 ≤ heightLimit s := (height_nonneg s).trans (floor_limit s)

lemma converge_height (s : S) :
    Tendsto (fun n : ℕ => run n height s) atTop (𝓝 (heightLimit s)) :=
  tendsto_atTop_ciSup (fun _ _ h => height_times h s) (height_bdd s)

lemma limit_harmonic (s : S) :
    heightLimit s = (heightLimit (left s) + heightLimit (right s))/2 := by
  have h := (converge_height s).comp (tendsto_add_atTop_nat 1)
  simp only [Function.comp_def,run_succ] at h
  exact tendsto_nhds_unique h
    (((converge_height (left s)).add (converge_height (right s))).div_const 2)

lemma limit_fixed (t : ℕ) (s : S) : run t heightLimit s = heightLimit s := by
  induction t generalizing s with
  | zero => rfl
  | succ t ih =>
    rw [run_succ,ih,ih]
    exact (limit_harmonic s).symm

@[simp] lemma limit_absorbed : heightLimit (0,0) = 0 := by
  simp [heightLimit,height]

lemma pause_terminal (r : ℕ) {k : ℤ} (hk : Odd k) :
    run (r+1) height (0,2^r*k) = 1 := by
  induction r generalizing k with
  | zero =>
    have h : k%2 ≠ 0 := by have := Int.odd_iff.mp hk;omega
    norm_num [run_one,left,right,h,height]
  | succ r ih =>
    rw [run_succ,(pause r _).1,(pause r _).2,ih hk,ih (hk.mul (by decide : Odd (3:ℤ)))]
    norm_num

lemma limit_unit {s : S} (hs : s ≠ (0,0)) : 1 ≤ heightLimit s := by
  obtain ⟨m,k⟩ := s
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have hk : k ≠ 0 := by simpa using hs
    have h : sound k.natAbs (0,k) := by
      simp only [sound,extent,pow_zero]
      constructor
      · omega
      exact le_trans (by omega : 1+k.natAbs ≤ 2*k.natAbs+2) Nat.lt_two_pow_self.le
    obtain ⟨r,_,u,hu,hk'⟩ := extract_pause h
    rw [hk']
    exact (pause_terminal r hu).ge.trans (le_limit _ _)
  apply le_trans _ (floor_limit _)
  change (1:ℝ) ≤ (m:ℝ)
  exact_mod_cast (show 1 ≤ m by omega)

lemma limit_majorant : ∃ K : ℝ, 1 ≤ K ∧ ∀ s : S,
    heightLimit s ≤ height s + K*live s + weight s := by
  obtain ⟨K,hk,h⟩ := additive_bound
  exact ⟨K,hk,fun s => ciSup_le (fun n => h n s)⟩

end
end CollatzVisits.Twins
