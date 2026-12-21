import Sparse

/-!
# Compressed pieces of a shortcut Collatz trajectory

The equation below includes arbitrary repetitions of a finite parity word.
The complexity parameter L bounds the coefficients in bits. It may vary with
the trajectory. Actual parities and their description by pieces are treated
separately from the Diophantine estimates.
-/

namespace CollatzPieces
open CollatzVisits

/-- A nonstationary affine description of a segment. The endpoint must be the
actual shortcut iterate. For a parity word of length p repeated h times we can
take L = 2p, regardless of h. -/
structure Piece (L x y t : ℕ) where
  hit : T^[t] x = y
  k : ℕ
  k_le : k ≤ t
  d : ℕ
  d_pos : 0 < d
  d_le : d ≤ 2^L
  c : ℤ
  c_le : c.natAbs ≤ 2^L
  nz : (d:ℤ) * x + c ≠ 0
  eqn : (2:ℤ)^t * (d*y + c) = 3^k * (d*x + c)

/-- A chain of n pieces of total length t. All its boundary values are at least B. -/
inductive Chain (L B : ℕ) : (n x y t : ℕ) → Prop
  | nil {x} (hx : B ≤ x) : Chain L B 0 x x 0
  | cons {x y z t n s} (hx : B ≤ x) (p : Piece L x y t) (q : Chain L B n y z s) :
      Chain L B (n+1) x z (t+s)

variable {L B n x y z t s N : ℕ}

lemma t_le_double (x : ℕ) : T x ≤ 2*x := by
  unfold T
  split
  · omega
  · rename_i hn
    have : x ≠ 0 := fun h => hn (by simp [h])
    omega

lemma orbit_le_pow (x t : ℕ) : T^[t] x ≤ 2^t*x := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply',pow_succ',mul_assoc]
    exact (t_le_double _).trans (Nat.mul_le_mul_left _ ih)

lemma Piece.upper (p : Piece L x y t) (hx : x ≤ 2^N) : y ≤ 2^(N+t) := by
  rw [← p.hit, Nat.add_comm N, pow_add]
  exact (orbit_le_pow _ _).trans (Nat.mul_le_mul_left _ hx)

/-- One long repetition already needs many bits in its input or template.
This bound alone costs an exponential factor for each piece. -/
lemma Piece.length (p : Piece L x y t) (hx : x ≤ 2^N) : t ≤ N + L + 1 := by
  have hd : 2^t ∣ ((p.d:ℤ)*x + p.c).natAbs := by
    have h := congrArg Int.natAbs p.eqn
    simp only [Int.natAbs_mul, Int.natAbs_pow] at h
    refine (Nat.Coprime.pow t p.k (by decide : Nat.Coprime 2 3)).dvd_of_dvd_mul_left ?_
    exact ⟨((p.d:ℤ)*y + p.c).natAbs, h.symm⟩
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  calc
    2^t ≤ ((p.d:ℤ)*x + p.c).natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr p.nz) hd
    _ ≤ ((p.d:ℤ)*x).natAbs + p.c.natAbs := Int.natAbs_add_le _ _
    _ ≤ 2^L*2^N + 2^L := by
        simp only [Int.natAbs_mul, Int.natAbs_natCast]
        exact Nat.add_le_add (Nat.mul_le_mul p.d_le hx) p.c_le
    _ ≤ 2^(N+L+1) := by
        rw [pow_succ, Nat.add_comm N L, pow_add]
        have := Nat.le_mul_of_pos_right (2^L) (show 0 < 2^N by positivity)
        omega

lemma Chain.start (q : Chain L B n x y t) : B ≤ x := by
  cases q with
  | nil h => exact h
  | cons h _ _ => exact h

lemma Chain.hit (q : Chain L B n x y t) : T^[t] x = y := by
  induction q with
  | nil => rfl
  | @cons x y z t n s _ p _ ih =>
    rw [Nat.add_comm t, Function.iterate_add_apply, p.hit, ih]

lemma Chain.upper (q : Chain L B n x y t) (hx : x ≤ 2^N) : y ≤ 2^(N+t) := by
  rw [← q.hit, Nat.add_comm N, pow_add]
  exact (orbit_le_pow _ _).trans (Nat.mul_le_mul_left _ hx)

lemma Chain.append {m : ℕ} (a : Chain L B n x y t) (b : Chain L B m y z s) :
    Chain L B (n+m) x z (t+s) := by
  induction a with
  | nil => simpa only [Nat.zero_add] using b
  | cons hx p _ ih =>
    rw [Nat.succ_add, Nat.add_assoc]
    exact .cons hx p (ih b)

lemma Chain.split (a : Chain L B n x z t) {j : ℕ} (hj : j ≤ n) :
    ∃ y u v, t = u + v ∧ Chain L B j x y u ∧ Chain L B (n-j) y z v := by
  induction a generalizing j with
  | @nil x h =>
    obtain rfl : j = 0 := by omega
    exact ⟨x,0,0,rfl,.nil h,.nil h⟩
  | @cons x y z t n s h p q ih =>
    cases j with
    | zero => exact ⟨x,0,t+s, by omega, .nil h, .cons h p q⟩
    | succ j =>
      obtain ⟨w,u,v,hu,ha,hb⟩ := ih (j:=j) (by omega)
      exact ⟨w,t+u,v, by omega,.cons h p ha, by simpa using hb⟩

lemma Chain.crude (q : Chain L B n x y t) (hx : x ≤ 2^N) :
    N + t + L + 1 ≤ 2^n * (N+L+1) := by
  induction q generalizing N with
  | nil => simp
  | @cons x y z t n s _ p _ ih =>
    have ht := p.length hx
    have hy := ih (p.upper hx)
    rw [pow_succ,mul_assoc]
    have h := Nat.mul_le_mul_left (2^n) (show N+t+L+1 ≤ 2*(N+L+1) by omega)
    omega

/-- The first time a chain with high start drops below B, or a chain whose
boundaries all satisfy the floor. -/
lemma Chain.firstLow (q : Chain L 0 n x y t) (hx : B ≤ x) :
    Chain L B n x y t ∨
    ∃ i j u v w a b, n = i+1+j ∧ t = u+v+w ∧ Chain L B i x a u ∧
      Nonempty (Piece L a b v) ∧ b < B ∧ Chain L 0 j b y w := by
  induction q with
  | nil => exact .inl (.nil hx)
  | @cons x y z t n s _ p q ih =>
    by_cases h : B ≤ y
    · rcases ih h with hq | ⟨i,j,u,v,w,a,b,hn,hs,qa,pa,hb,qb⟩
      · exact .inl (.cons hx p hq)
      · exact .inr ⟨i+1,j,t+u,v,w,a,b, by omega, by omega, .cons hx p qa,pa,hb,qb⟩
    · exact .inr ⟨0,n,0,t,s,x,y,by omega,by omega,.nil hx,⟨p⟩,by omega,q⟩

end CollatzPieces
