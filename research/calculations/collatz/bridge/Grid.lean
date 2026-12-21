import SmallRatio

/-!
# Approximation by two clocks with bounded extra delay
-/
open Finset Real CollatzConjecture
namespace CollatzVisits.Transfer
open CollatzVisits.Twins
noncomputable section


def fit (R k a b : ℕ) : Prop :=
  a ≤ 6*k + R ∧ b ≤ 3*k + R ∧ |(a:ℝ) - 2*b| ≤ R

lemma grid (ε : ℝ) (he : 0 < ε) :
    ∃ R : ℕ, ∀ (k : ℕ) (x : ℝ), 1 ≤ x → x ≤ 2^k →
    ∃ a b, fit R k a b ∧ ratio a b ≤ x ∧ x < (1+ε) * ratio a b := by
  obtain ⟨u,v,hq,hq'⟩ := small_ratio ε he
  let q := ratio u v
  have hq1 : 1 < q := hq
  obtain ⟨J,hJ⟩ := pow_unbounded_of_one_lt (4/3:ℝ) hq1
  refine ⟨u*J + 2*(v*J),fun k x hx hk ↦ ?_⟩
  let y : ℝ := 4/3
  have hy : 1 < y := by unfold y; norm_num
  obtain ⟨n,hn,hn'⟩ := exists_nat_pow_near hx hy
  have hn3 : n ≤ 3*k := by
    apply (pow_le_pow_iff_right₀ hy).mp
    rw [pow_mul]
    exact hn.trans (hk.trans (pow_le_pow_left₀ (by norm_num) (by unfold y; norm_num) k))
  have l : 1 ≤ x / y^n := (one_le_div (pow_pos (by linarith) _)).mpr hn
  have h : x / y^n < y := by
    rw [div_lt_iff₀ (pow_pos (by linarith : 0 < y) n),←pow_succ']
    exact hn'
  obtain ⟨j,hj,hj'⟩ := exists_nat_pow_near l hq1
  have hjJ : j ≤ J := (pow_le_pow_iff_right₀ hq1).mp (hj.trans (h.trans hJ).le)
  have hu := Nat.mul_le_mul_left u hjJ
  have hv := Nat.mul_le_mul_left v hjJ
  refine ⟨2*n+u*j,n+v*j,⟨by omega,by omega,?_⟩,?_⟩
  · have h₁ : ((u*j:ℕ):ℝ) ≤ ↑(u*J) := by exact_mod_cast hu
    have h₂ : ((v*j:ℕ):ℝ) ≤ ↑(v*J) := by exact_mod_cast hv
    push_cast at *
    have a := Nat.cast_nonneg (α:=ℝ) (u*j)
    have b := Nat.cast_nonneg (α:=ℝ) (v*j)
    push_cast at a b
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have eq : ratio (2*n) n = y^n := by
    unfold ratio y
    rw [pow_mul,div_pow]
    norm_num
  rw [ratio_add,eq,ratio_pows]
  have hn0 : 0 < y^n := pow_pos (by linarith) _
  rw [le_div_iff₀ hn0] at hj
  rw [div_lt_iff₀ hn0,pow_succ] at hj'
  have hq0 : q < 1+ε := hq'
  have hq2 := mul_lt_mul_of_pos_left hq0
    (mul_pos (pow_pos (by linarith : 0 < q) j) hn0)
  change y^n * q^j ≤ x ∧ x < (1+ε) * (y^n * q^j)
  exact ⟨by linarith,by linarith⟩

end
end CollatzVisits.Transfer
