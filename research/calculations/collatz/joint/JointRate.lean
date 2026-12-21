import JointScale

/-!
# A bound uniform in both clock increments and the landing threshold
-/
open Finset Real CollatzConjecture
namespace CollatzVisits.Clocks
open CollatzVisits.Twins CollatzVisits.Transfer
noncomputable section

variable {M a b X K D n L : ℕ} {f g : ℕ → ℝ} {C δ : ℝ}

lemma UnitBound.change_start (p : UnitBound f) (X : ℕ) :
    |average f 1 X - average f 0 X| ≤ 1/(X:ℝ) := by
  have he : block f 0 X + f X = f 0 + block f 1 X := by
    have h := block_add f 0 1 X
    rw [add_comm 1] at h
    simpa [block,sum_range_succ] using h
  unfold average
  rw [← sub_div,abs_div,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) X)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact abs_le.mpr ⟨by linarith [p.lo X,p.hi 0],by linarith [p.hi X,p.lo 0]⟩

lemma clock_cost (hc : 1 ≤ C) (hk : 1 ≤ K) (hd : 1 ≤ D) (ha : a ≤ K) (hb : b ≤ K) :
    scaled C a b ((D*K)^2) ≤ 5*C/D := by
  have hp : (0:ℝ) < D := by exact_mod_cast hd
  have hK : (1:ℝ) ≤ K := by exact_mod_cast hk
  have hA : (a:ℝ) ≤ K := by exact_mod_cast ha
  have hB : (b:ℝ) ≤ K := by exact_mod_cast hb
  have h1 : √(a:ℝ) ≤ K := sqrt_le_iff.mpr ⟨by positivity,by nlinarith⟩
  have h2 : √(2*(b:ℝ)+1) ≤ 2*K := sqrt_le_iff.mpr ⟨by positivity,by nlinarith⟩
  have h3 : |(a:ℝ)-2*b| ≤ 2*K :=
    abs_le.mpr ⟨by linarith [Nat.cast_nonneg (α:=ℝ) a],by linarith [Nat.cast_nonneg (α:=ℝ) b]⟩
  have h4 : (D:ℝ)*K ≤ √((↑((D*K)^2:ℕ):ℝ)+1) :=
    le_sqrt_of_sq_le (by push_cast;linarith)
  unfold scaled
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have cl : 0 ≤ C := by linarith
  apply le_trans _ (mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ 5*C))
  calc
    _ ≤ C * (5*(K:ℝ)) * D := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by linarith) cl) hp.le
    _ = _ := by ring

lemma length_bound (hb : b ≤ n) (hx : 2^(4*n)*(M+1) ≤ X) :
    2^(2*n)*(M+1) ≤ X / 3^b := by
  apply (Nat.le_div_iff_mul_le (by positivity)).mpr
  apply le_trans _ hx
  rw [mul_right_comm]
  apply Nat.mul_le_mul_right
  have hb' : 3^b ≤ 2^(2*n) :=
    le_trans (Nat.pow_le_pow_right (by decide) hb)
      (by rw [pow_mul];exact Nat.pow_le_pow_left (by decide) _)
  apply (Nat.mul_le_mul_left _ hb').trans
  rw [←pow_add,show 2*n+2*n=4*n by omega]

lemma charge_bound (hd : 1 ≤ D) (hn : D ≤ n) (hl : 2^(2*n)*(M+1) ≤ L) :
    (2^n*(M+2:ℝ)+3)/L ≤ 5/(D:ℝ) := by
  have hl' : 0 < L := lt_of_lt_of_le (by positivity) hl
  have hD : (D:ℝ) ≤ 2^n := by exact_mod_cast hn.trans (Nat.lt_two_pow_self).le
  have h : (2:ℝ)^n*(M+1)*D ≤ L := by
    apply (mul_le_mul_of_nonneg_left hD (by positivity : (0:ℝ) ≤ 2^n*(M+1))).trans
    rw [mul_right_comm,←pow_add,←two_mul]
    exact_mod_cast hl
  have h0 : (1:ℝ) ≤ 2^n := one_le_pow₀ (by norm_num)
  have hm : 0 ≤ (2:ℝ)^n*M := by positivity
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  apply le_trans _ (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 5))
  rw [←mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  linarith

theorem Compare.rate (hc : 1 ≤ C) (bound : WalkBound C)
    (p : Compare M a b f g) (hk : 1 ≤ K) (hd : 1 ≤ D) (ha : a ≤ K) (hb : b ≤ K)
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (low : ratio a b ≤ 1) (high : 1 < (1+δ)*ratio a b)
    (hx : 2^(4*(D*K)^2)*(M+1) ≤ X) :
    |average f 1 X - average g 1 X| ≤ δ + (5*C+7)/D := by
  let n := (D*K)^2
  have kn : K ≤ n := (Nat.le_mul_of_pos_left _ hd).trans (Nat.le_self_pow (by decide) _)
  have dn : D ≤ n := (Nat.le_mul_of_pos_right _ hk).trans (Nat.le_self_pow (by decide) _)
  have xp : 0 < X := lt_of_lt_of_le (by positivity) hx
  let L := X/3^b
  have hl : 2^(2*n)*(M+1) ≤ L := length_bound (hb.trans kn) hx
  have lp : 0 < L := lt_of_lt_of_le (by positivity) hl
  have hdX : D ≤ X := dn.trans ((Nat.lt_two_pow_self (n:=n)).le.trans
    ((Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : n ≤ 2*n)).trans
      ((Nat.le_mul_of_pos_right _ (by omega : 0 < M+1)).trans (hl.trans (Nat.div_le_self _ _)))))
  have div : (1:ℝ)/X ≤ 1/D := one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hdX)
  have corr := p.grid_bound hc bound n lp xp xp hδ hδ' (Nat.mul_div_le X _)
    (Nat.lt_mul_div_succ X (by positivity)).le
    (by rwa [div_self (by positivity : (X:ℝ) ≠ 0)]) (by rwa [div_self (by positivity : (X:ℝ) ≠ 0)])
  have ca : scaled C a b n ≤ 5*C/D := clock_cost hc hk hd ha hb
  have cb := charge_bound hd dn hl
  have h1 := p.left.change_start X
  have h2 := p.right.change_start X
  rw [add_div]
  linarith [abs_sub_le (average f 1 X) (average f 0 X) (average g 1 X),
    abs_sub_le (average f 0 X) (average g 0 X) (average g 1 X),
    abs_sub_comm (average g 0 X) (average g 1 X),
    show (7:ℝ)/D = 5/D + 2*(1/D) by ring]

end
end CollatzVisits.Clocks

#print axioms CollatzVisits.Clocks.Compare.rate
