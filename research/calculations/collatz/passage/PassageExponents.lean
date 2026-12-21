import PassagePigeonhole
/-!
# Explicit exponents producing any prescribed time shift modulo m
-/
open Finset
namespace CollatzVisits.Passage
noncomputable section

variable {F : ℕ → ℕ} {K m p r a b j x y : ℕ}

lemma clock.three (hf : clock F p) : 3 ∣ p := by
  rcases hf with ⟨_,rfl⟩|⟨_,rfl⟩ <;> decide

lemma clock.distinct (hf : clock F p) (ha : 0 < a) : 2^a ≠ p^b := by
  intro he
  by_cases hb : b = 0
  · rw [hb,pow_zero] at he
    have h : (1:ℕ) < 2^a := one_lt_pow₀ (by decide) ha.ne'
    omega
  have h : 3 ∣ 2^a := by rw [he];exact hf.three.trans (dvd_pow_self _ hb)
  exact (by decide : ¬3 ∣ (2:ℕ)) (Nat.prime_three.dvd_of_dvd_pow h)

lemma cost (hk : 0 < K) (hr : r < m) (ha : a ≤ 6*K) (hb : b ≤ m*a+1)
    (hx : x ≤ 2^(m*a)) (hy : y ≤ 6^r) (hj : j ≤ x*y) :
    (m*a+b)*(j+1)+2*r ≤ 2^(25*(m*K)) := by
  let d := m*K
  have hm : m ≤ d := le_mul_of_one_le_right (Nat.zero_le _) hk
  have ha' : m*a ≤ 6*d := by unfold d;linarith [Nat.mul_le_mul_left m ha]
  have hy' : y ≤ 2^(3*d) := by
    rw [pow_mul]
    exact hy.trans ((Nat.pow_le_pow_left (by decide : 6 ≤ 2^3) r).trans
      (Nat.pow_le_pow_right (by decide) (by omega)))
  have hx' := hx.trans (Nat.pow_le_pow_right (by decide) ha')
  have ht : j ≤ 2^(9*d) := by
    apply (hj.trans (Nat.mul_le_mul hx' hy')).trans
    rw [←pow_add,show 6*d+3*d=9*d by omega]
  have ht' : j+1 ≤ 2^(10*d) := by
    have hl := Nat.pow_le_pow_right (by decide : 0 < 2) (show 9*d+1 ≤ 10*d by omega)
    rw [pow_succ] at hl
    have hu : (1:ℕ) ≤ 2^(9*d) := one_le_pow₀ (by decide)
    omega
  have hc : m*a+b+2*r ≤ 2^(15*d) :=
    le_trans (by omega) (Nat.lt_two_pow_self (n:=15*d)).le
  calc
    _ ≤ (m*a+b+2*r)*(j+1) := by nlinarith
    _ ≤ 2^(15*d)*2^(10*d) := Nat.mul_le_mul hc ht'
    _ = 2^(25*(m*K)) := by rw [←pow_add,show 15*d+10*d=25*(m*K) by unfold d;omega]

theorem exponents (hf : clock F p) (hk : 0 < K) (hr : r < m) :
    ∃ i j, Near K (2^(m*i+r)) (p^j) ∧ m*i+r+j ≤ 2^(25*(m*K)) := by
  obtain ⟨hp,hq,_⟩ := hf.bound
  obtain ⟨a,b,h₀,ha,hb,h₁,h₂⟩ := close_pair hk m hp hq
  rcases lt_or_gt_of_ne (hf.distinct (b:=b) (Nat.mul_pos (by omega : 0 < m) h₀)) with h|h
  · obtain ⟨j,hj,_,hn⟩ := crossing (by decide : 0 < 1) (one_le_pow₀ (by decide : 1 ≤ (2:ℕ)) (n:=r))
      (by positivity) h h₂
    refine ⟨a*j,b*j,?_,?_⟩
    · rw [pow_add,←mul_assoc,pow_mul 2 (m*a) _,pow_mul p b _]
      simpa using hn
    have hc := cost hk hr ha hb le_rfl (Nat.pow_le_pow_left (by decide : 2 ≤ 6) r) hj
    linarith [Nat.zero_le (m*a)]
  obtain ⟨j,hj,hn,_⟩ := crossing (by positivity : 0 < 2^r) (Nat.pow_le_pow_left hp r)
    (by positivity) h h₁
  refine ⟨a*(j+1),b*(j+1)+r,?_,?_⟩
  · rw [pow_add 2 _ r,pow_add p _ r,←mul_assoc,pow_mul 2 (m*a) _,pow_mul p b _]
    exact hn
  have hc := cost hk hr ha hb h.le (Nat.pow_le_pow_left hq r) hj
  linarith

end
end CollatzVisits.Passage
