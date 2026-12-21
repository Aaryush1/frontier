import FiniteDifference

/-!
# Archimedean estimates for the first difference table

For R ≥ max(P,Q), use (R/P)^tri(i) to accommodate growth in the
original sequence, plus R^tri(n) from the n differences.
-/

namespace AffineGap

def tri : ℕ → ℕ
  | 0 => 0
  | n+1 => tri n + n

lemma tri_succ (n : ℕ) : tri (n+1) = tri n+n := rfl

lemma twice_tri (n : ℕ) : 2*tri (n+1) = n*(n+1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [tri_succ (n+1),mul_add,ih]
    ring

namespace Window

variable (X : Window)

def size (i : ℕ) := (X.d i).natAbs + (X.A.natAbs + 1)
def cost := X.V.natAbs + 1

lemma cost_pos : 0 < X.cost := by unfold cost; omega

lemma size_step {L : ℕ} (hL : X.Valid L) (i : ℕ) (hi : i ≤ L) : X.size (i+1) * X.P^i ≤ X.cost * X.R^i * X.size i := by
  have he := congrArg Int.natAbs (hL i hi)
  simp only [Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast] at he
  have h₁ : (X.d (i+1)).natAbs * X.P^i ≤ X.V.natAbs * X.R^i * X.size i := by
    calc
      _ ≤ X.U.natAbs * ((X.d (i+1)).natAbs * X.P^i) :=
        Nat.le_mul_of_pos_left _ (Int.natAbs_pos.mpr X.hu)
      _ = X.U.natAbs * X.P^i * (X.d (i+1)).natAbs := by ring
      _ = X.V.natAbs * X.Q^i * (X.d i-X.A).natAbs := he.symm
      _ ≤ X.V.natAbs * X.R^i * (X.d i-X.A).natAbs :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left X.leQ _))
      _ ≤ _ := Nat.mul_le_mul_left _ ((Int.natAbs_sub_le _ _).trans (by unfold size;omega))
  have h₂ : (X.A.natAbs+1) * X.P^i ≤ X.R^i * X.size i := by
    rw [mul_comm]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left X.leP _) (Nat.le_add_left _ _)
  rw [size,add_mul]
  refine (Nat.add_le_add h₁ h₂).trans ?_
  calc
    _ = (X.V.natAbs+1)*X.R^i*X.size i := by ring
    _ ≤ _ := le_rfl

lemma size_bound {L : ℕ} (hL : X.Valid L) (i : ℕ) (hi : i ≤ L+1) :
    X.size i * X.P^tri i ≤ X.size 0 * X.cost^i * X.R^tri i := by
  induction i with
  | zero => simp [tri]
  | succ i ih =>
    calc
      _ = (X.size (i+1)*X.P^i) * X.P^tri i := by rw [tri_succ];ring
      _ ≤ (X.cost*X.R^i*X.size i) * X.P^tri i :=
        Nat.mul_le_mul_right _ (X.size_step hL i (by omega))
      _ = (X.cost*X.R^i) * (X.size i * X.P^tri i) := mul_assoc _ _ _
      _ ≤ (X.cost*X.R^i) * (X.size 0 * X.cost^i*X.R^tri i) :=
        Nat.mul_le_mul_left _ (ih (by omega))
      _ = _ := by rw [tri_succ]; ring

private lemma lift_bound {n M a : ℕ}
    (h : a * X.P^tri M ≤ X.size 0 * 2^n * X.cost^M * X.R^(tri n + tri M)) :
    a * X.P^tri (M+1) ≤ X.size 0 * 2^n * X.cost^(M+1) * X.R^(tri n + tri (M+1)) := by
  calc
    _ = (a*X.P^tri M) * X.P^M := by rw [tri_succ,pow_add,mul_assoc]
    _ ≤ (X.size 0 * 2^n * X.cost^M * X.R^(tri n + tri M)) * X.R^M :=
      Nat.mul_le_mul h (Nat.pow_le_pow_left X.leP _)
    _ = X.size 0 * 2^n * X.cost^M * X.R^(tri n + tri (M+1)) := by rw [tri_succ];ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right X.cost_pos (by omega)))

theorem arch_bound {L : ℕ} (hL : X.Valid L) (n m : ℕ) (hn : m+n ≤ L) :
    (X.F n m).natAbs * X.P^tri (m+n+1) ≤
      X.size 0 * 2^n * X.cost^(m+n+1) * X.R^(tri n + tri (m+n+1)) := by
  induction n generalizing m with
  | zero =>
    change (X.d (m+1)).natAbs * X.P^tri (m+1) ≤
      X.size 0 * 2^0 * X.cost^(m+1) * X.R^(0 + tri (m+1))
    rw [pow_zero,mul_one,zero_add]
    exact (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)).trans (X.size_bound hL _ (by omega))
  | succ n ih =>
    have h₁ := ih (m+1) (by omega)
    rw [show m+1+n = m+n+1 by omega] at h₁
    have h₂ := X.lift_bound (ih m (by omega))
    have h : (X.F (n+1) m).natAbs ≤
        X.R^n * (X.F n (m+1)).natAbs + X.R^n * (X.F n m).natAbs := by
      rw [F]
      refine (Int.natAbs_sub_le _ _).trans ?_
      simp only [Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast]
      exact Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left X.leQ _))
        (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left X.leP _))
    rw [←Nat.add_assoc m n 1]
    refine (Nat.mul_le_mul_right _ h).trans ?_
    rw [add_mul,mul_assoc,mul_assoc (X.R^n) (X.F n m).natAbs]
    refine (Nat.add_le_add (Nat.mul_le_mul_left _ h₁) (Nat.mul_le_mul_left _ h₂)).trans_eq ?_
    rw [tri_succ n]
    ring

end Window
end AffineGap
