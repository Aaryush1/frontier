import ComponentLaw

/-!
# Uniformly early landing at bounded sampling ratios
-/
open Finset Real CollatzConjecture
namespace CollatzVisits.Transfer
open CollatzVisits.Twins
noncomputable section


open Filter Topology
open scoped Classical
variable {M X x y z j k d n R : ℕ}

lemma variance_repeat (n D : ℕ) :
    ∑ x ∈ range (2^n*D), dev n x ^ 2 = (2^n * D:ℝ) * n := by
  induction D with
  | zero => simp
  | succ D ih =>
    have h (a : ℕ) : dev n (2^n*D+a) = dev n a := by
      unfold dev
      rw [(separate n a D).1]
    rw [Nat.mul_succ,sum_range_add,ih]
    simp_rw [h]
    rw [variance]
    push_cast
    ring

lemma variance_prefix (h : 2^n ≤ X) :
    ∑ x ∈ Icc 1 X, dev n x ^ 2 ≤ 2*(X:ℝ)*n := by
  let D := X / 2^n + 1
  have hp : 0 < 2^n := by positivity
  have hu : X < 2^n*D := by
    unfold D
    rw [Nat.mul_succ]
    have := Nat.mod_add_div X (2^n)
    have := Nat.mod_lt X hp
    omega
  have hl : 2^n*D ≤ 2*X := by
    unfold D
    rw [Nat.mul_succ]
    have := Nat.mul_div_le X (2^n)
    omega
  refine (sum_le_sum_of_subset_of_nonneg (t:=range (2^n*D)) ?_ (fun _ _ _ ↦ sq_nonneg _)).trans ?_
  · exact fun x hx ↦ mem_range.mpr ((mem_Icc.mp hx).2.trans_lt hu)
  rw [variance_repeat]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hl) (by positivity)

lemma late_dev (hR : 2*R+1 ≤ 2^(2*k)) (hM : 2^(20*k) ≤ M) (hx : x ≤ (M+1)*R)
    (ht : M < T^[20*k] x) : 2*(k:ℝ) ≤ dev (20*k) x := by
  have mp : 0 < M := lt_of_lt_of_le (by positivity) hM
  have h1 : 11*k < odds (20*k) x := by
    by_contra! e
    have q : 3^odds (20*k) x ≤ 2^(18*k) := by
      refine (Nat.pow_le_pow_right (by decide) e).trans ?_
      rw [pow_mul,pow_mul]
      exact Nat.pow_le_pow_left (by decide) _
    have xq : x + 2^(20*k) ≤ 2^(2*k) * M := by
      calc
        _ ≤ (M+1)*R + M := Nat.add_le_add hx hM
        _ ≤ (2*R+1)*M := by nlinarith [Nat.mul_le_mul_right R mp]
        _ ≤ _ := Nat.mul_le_mul_right _ hR
    have z := (upper (20*k) x).trans (Nat.mul_le_mul q xq)
    rw [←mul_assoc,←pow_add,show 18*k+2*k = 20*k by omega] at z
    exact ht.not_ge (Nat.le_of_mul_le_mul_left z (by positivity))
  unfold dev
  rw [le_sub_iff_add_le]
  exact_mod_cast (show 2*k+20*k ≤ 2*odds (20*k) x by omega)

def late (M n X : ℕ) := (Icc 1 X).filter fun x ↦ M < T^[n] x

lemma late_bound (hk : 0 < k) (hR : 2*R+1 ≤ 2^(2*k))
    (hM : 2^(20*k) ≤ M) (hl : M ≤ X) (hx : X ≤ (M+1)*R) :
    (#(late M (20*k) X):ℝ) / X ≤ 10 / (k:ℝ) := by
  have hp : 0 < X := lt_of_lt_of_le (by positivity) (hM.trans hl)
  have h : (#(late M (20*k) X):ℝ) * (2*k:ℝ)^2 ≤ 2*X*(↑(20*k:ℕ):ℝ) := by
    refine le_trans ?_ (variance_prefix (hM.trans hl))
    rw [←nsmul_eq_mul,←sum_const]
    refine (sum_le_sum (s:=late M (20*k) X) (g:=fun x ↦ dev (20*k) x ^ 2) ?_).trans ?_
    · intro x h
      obtain ⟨hs,ht⟩ := mem_filter.mp h
      exact pow_le_pow_left₀ (by positivity) (late_dev hR hM ((mem_Icc.mp hs).2.trans hx) ht) _
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ ↦ sq_nonneg _)
  push_cast at h
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < 4*k)
  linarith

theorem early_landing (R : ℕ) (ε : ℝ) (he : 0 < ε) :
    ∃ n : ℕ, ∀ M X, 2^n ≤ M → M ≤ X → X ≤ (M+1)*R →
    (#(late M n X):ℝ) / X ≤ ε := by
  obtain ⟨k,hk⟩ := exists_nat_gt (10/ε)
  let q := k+R+1
  have hq : 0 < q := by unfold q;omega
  have h : 2*R+1 ≤ 2^(2*q) := by
    have := Nat.lt_two_pow_self (n:=2*q)
    unfold q at *
    omega
  refine ⟨20*q,fun M X hM hl hx ↦ (late_bound hq h hM hl hx).trans ?_⟩
  rw [div_le_iff₀ (by positivity),mul_comm ε]
  exact le_trans (div_lt_iff₀ he |>.mp hk).le (mul_le_mul_of_nonneg_right
    (by exact_mod_cast (show k ≤ q by unfold q;omega)) he.le)


end
end CollatzVisits.Transfer
