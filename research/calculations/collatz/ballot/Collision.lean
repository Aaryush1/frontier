import SharpTail

/-!
# Two positive words with the same endpoint

This kernel-computed example explains why we control multiplicities.
-/
open Finset Real CollatzConjecture
open scoped Classical
namespace CollatzVisits.Critical.Edge.Ballot
noncomputable section

def verifyPath : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0,y,_,q,z,r => y == z && q == r
  | m+1,y,i,q,z,r =>
    let a := q + (if y%2 = 0 then 0 else 1)
    decide (2^(i+1) < 3^a) && verifyPath m
      (if y%2 = 0 then y/2 else (3*y+1)/2) (i+1) a z r

lemma verified {i m x z r : ℕ} (hp : stays i x)
    (h : verifyPath m (T^[i] x) i (odds i x) z r) :
    stays (m+i) x ∧ T^[m+i] x = z ∧ odds (m+i) x = r := by
  induction m generalizing i with
  | zero =>
    simp only [verifyPath,Bool.and_eq_true,beq_iff_eq] at h
    rw [zero_add]
    exact ⟨hp,h⟩
  | succ m ih =>
    rw [verifyPath,Bool.and_eq_true,decide_eq_true_eq] at h
    simp only [←Nat.even_iff] at h
    rw [←odds_last,←T,
      ←Function.iterate_succ_apply' T i x] at h
    have hh : p*↑(i+1:ℕ) < odds (i+1) x := by
      have hu : (2:ℝ)^(i+1) < 3^(odds (i+1) x) := by exact_mod_cast h.1
      rw [←log_lt_log_iff (by positivity) (by positivity),log_pow,log_pow] at hu
      rw [p,div_mul_eq_mul_div,div_lt_iff₀ (log_pos (by norm_num)),mul_comm]
      exact hu
    rw [show m+1+i=m+(i+1) by omega]
    exact ih ((stays_extend i x).mpr ⟨hp,hh⟩) h.2

lemma sample1 : verifyPath 35 32411320059 0 0 88804654685 23 := by decide +kernel
lemma sample2 : verifyPath 35 32411320063 0 0 88804654685 23 := by decide +kernel

lemma target_35 : target 35 = 23 := by
  suffices h : central 35 = 22 by rw [target,h]
  have ht : (3:ℝ)^22 ≤ 2^36 := by norm_num
  have hu : (2:ℝ)^36 < 3^23 := by norm_num
  rw [←log_le_log_iff (by positivity) (by positivity),log_pow,log_pow] at ht
  rw [←log_lt_log_iff (by positivity) (by positivity),log_pow,log_pow] at hu
  rw [central,Nat.floor_eq_iff (by have := p_pos;positivity),p,←mul_div_assoc,
    le_div_iff₀ (log_pos (by norm_num)),div_lt_iff₀ (log_pos (by norm_num))]
  norm_num at ht hu ⊢
  exact ⟨ht,hu⟩

def samplePath (k x : ℕ) :=
  let y := 2^35*k+x
  stays 35 y ∧ rising T 35 y ∧ rising collatzStep 58 y ∧ odds 35 y = target 35 ∧
    T^[35] y = 3^23*k+88804654685 ∧ collatzStep^[58] y = 3^23*k+88804654685

lemma sample_lift {x : ℕ} (h : verifyPath 35 x 0 0 88804654685 23) (k : ℕ) :
    samplePath k x := by
  have hz : stays 0 x := fun _ _ _ ↦ by omega
  obtain ⟨hs,he,hq⟩ := verified hz (by simpa using h :
    verifyPath 35 (T^[0] x) 0 (odds 0 x) 88804654685 23)
  rw [Nat.add_zero] at hs he hq
  have hu : stays 35 (2^35*k+x) := by
    intro i hi ht
    obtain ⟨a,ha⟩ := Nat.pow_dvd_pow 2 ht
    rw [ha,mul_assoc,(lift_block _ _ _).1]
    exact hs i hi ht
  have hb := (lift_block 35 k x).1.trans hq
  have hv := (lift_block 35 k x).2
  rw [he,hq] at hv
  have hr := rising.ordinary_clock (show rising T 35 (2^35*k+x) from hu.grows)
  have hg := ordinary 35 (2^35*k+x)
  rw [hb] at hr hg
  exact ⟨hu,hu.grows,hr,hb.trans target_35.symm,hv,hg.trans hv⟩

theorem collision (k : ℕ) :
    samplePath k 32411320059 ∧ samplePath k 32411320063 :=
  ⟨sample_lift sample1 k,sample_lift sample2 k⟩

end
end CollatzVisits.Critical.Edge.Ballot

#print axioms CollatzVisits.Critical.Edge.Ballot.collision
