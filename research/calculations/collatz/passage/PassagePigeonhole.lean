import PassageCrossing
/-!
# Pigeonholing binary powers by their base-p mantissas

The pigeonhole argument needs only the obvious divisibility obstruction
to an equality of powers, since the error is allowed to depend on m.
-/
open Finset
namespace CollatzVisits.Passage
noncomputable section

variable {K m p x y u v i j : ℕ}

lemma same_bin (hy : v ≤ y) (hu : 0 < u) (hv : 0 < v)
    (h : K*x/u = K*y/v) : K*(x*v) ≤ (K+1)*(y*u) := by
  have h₁ := Nat.mul_lt_mul_of_pos_right
    ((Nat.div_lt_iff_lt_mul hu).mp (Nat.lt_succ_self (K*x/u))) hv
  have h₂ := Nat.mul_le_mul_right u (Nat.div_mul_le_self (K*y) v)
  rw [h] at h₁
  linarith [Nat.mul_le_mul_right u hy]

lemma close_pair (hk : 0 < K) (m : ℕ) (hp : 2 ≤ p) (hq : p ≤ 6) :
    ∃ a b, 0 < a ∧ a ≤ 6*K ∧ b ≤ m*a+1 ∧
      K*2^(m*a) ≤ (K+1)*p^b ∧ K*p^b ≤ (K+1)*2^(m*a) := by
  let d (i : ℕ) := Nat.log p (2^(m*i))
  let f (i : ℕ) := K*2^(m*i)/(p^d i)
  have hn : 1 < p := hp
  have hl (i : ℕ) : p^d i ≤ 2^(m*i) := Nat.pow_log_le_self _ (by positivity)
  have hu (i : ℕ) : 2^(m*i) < p^d i*p := by
    rw [←pow_succ]
    exact Nat.lt_pow_succ_log_self hn _
  have hv (i : ℕ) : 0 < p^d i := by positivity
  have hf (i : ℕ) : f i < 6*K := by
    unfold f
    rw [Nat.div_lt_iff_lt_mul (hv i)]
    have h₁ := Nat.mul_lt_mul_of_pos_left (hu i) hk
    have h₂ := Nat.mul_le_mul_left (K*p^d i) hq
    linarith
  have hh : ∃ i j : ℕ, i < j ∧ j ≤ 6*K ∧ f i = f j := by
    obtain ⟨i,hi,j,hj,he,hef⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
      (s:=range (6*K+1)) (t:=range (6*K)) (f:=f) (by simp)
      (fun i _ => mem_range.mpr (hf i))
    rw [mem_range] at hi hj
    rcases lt_or_gt_of_ne he with h|h
    · exact ⟨i,j,h,by omega,hef⟩
    exact ⟨j,i,h,by omega,hef.symm⟩
  obtain ⟨i,j,hij,hj,he⟩ := hh
  let a := j-i
  let b := d j-d i
  have hm' : d i ≤ d j := Nat.log_mono_right
    (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left m hij.le))
  have e₂ : 2^(m*j) = 2^(m*a) * 2^(m*i) := by
    rw [←pow_add,←mul_add,show a+i=j by unfold a;omega]
  have ep : p^d j = p^b * p^d i := by
    rw [←pow_add,show b+d i=d j by unfold b;omega]
  have h₁ := same_bin (hl i) (hv j) (hv i) he.symm
  have h₂ := same_bin (hl j) (hv i) (hv j) he
  rw [e₂,ep] at h₁ h₂
  have ha : K*2^(m*a) ≤ (K+1)*p^b := by
    apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < 2^(m*i)*p^d i)
    linarith
  have hb : K*p^b ≤ (K+1)*2^(m*a) := by
    apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < 2^(m*i)*p^d i)
    linarith
  have h₃ : 2^b ≤ 2^(m*a+1) := by
    apply le_trans (Nat.pow_le_pow_left hp b)
    apply Nat.le_of_mul_le_mul_left _ hk
    rw [pow_succ]
    linarith [Nat.mul_le_mul_right (2^(m*a)) hk]
  exact ⟨a,b,by unfold a;omega,by unfold a;omega,
    (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h₃,ha,hb⟩

end
end CollatzVisits.Passage
