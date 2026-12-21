import Pieces

/-!
# Short affine descriptions as sums with small nonsmooth parts

Composing r pieces gives at most 2r error terms. We keep powers of 2 and
3 separate from their small coefficients. Above an explicit floor the
leading term dominates the sum of all absolute errors, including when a
template has a positive rational fixed point.
-/
namespace CollatzPieces

/-- A multiple of powers of 2 and 3 with a signed coefficient of at most e bits
(up to inclusion of the endpoint). -/
def Small (e : ℕ) (z : ℤ) : Prop :=
  ∃ i j : ℕ, ∃ c : ℤ, z = 2^i * 3^j * c ∧ c.natAbs ≤ 2^e

def mass (l : List ℤ) : ℕ := (l.map Int.natAbs).sum

variable {L B n x y z t s N : ℕ}

lemma mass_cons (a : ℤ) (l : List ℤ) : mass (a :: l) = a.natAbs + mass l := by
  simp [mass]

lemma mass_smul (r : ℤ) (l : List ℤ) :
    mass (l.map (fun a => r * a)) = r.natAbs * mass l := by
  induction l with
  | nil => simp [mass]
  | cons a l ih => rw [List.map_cons, mass_cons, ih, mass_cons, Int.natAbs_mul, mul_add]

lemma sum_smul (r : ℤ) (l : List ℤ) :
    (l.map (fun a => r * a)).sum = r * l.sum := by
  induction l with
  | nil => simp
  | cons a l ih => rw [List.map_cons, List.sum_cons, ih, List.sum_cons, mul_add]

lemma Small.scale {a : ℤ} {d b : ℕ} (h : Small b a) (hd : d ≤ 2^L) (t : ℕ) :
    Small (b+L) ((2:ℤ)^t * d * a) := by
  obtain ⟨i,j,c,rfl,hc⟩ := h
  refine ⟨t+i,j,d*c, by rw [pow_add]; ring, ?_⟩
  rw [Int.natAbs_mul,Int.natAbs_natCast,pow_add,mul_comm d]
  exact Nat.mul_le_mul hc hd

lemma Piece.high (p : Piece L x y t) (hB : 4 * 2^L ≤ B) (hx : B ≤ x) (hy : B ≤ y) :
    2^t*y ≤ 2 * (3^p.k * x) := by
  have h1 : 4 * p.c.natAbs ≤ p.d*x :=
    (Nat.mul_le_mul_left 4 p.c_le).trans (hB.trans (hx.trans (Nat.le_mul_of_pos_left _ p.d_pos)))
  have h2 : 4 * p.c.natAbs ≤ p.d*y :=
    (Nat.mul_le_mul_left 4 p.c_le).trans (hB.trans (hy.trans (Nat.le_mul_of_pos_left _ p.d_pos)))
  have cx : 4*p.c ≤ (p.d:ℤ)*x := by
    rw [← Nat.cast_mul]; omega
  have cy : -4*p.c ≤ (p.d:ℤ)*y := by
    rw [← Nat.cast_mul]; omega
  apply Nat.le_of_mul_le_mul_left _ p.d_pos
  have h : (p.d:ℤ)*(2^t*y) ≤ (p.d:ℤ)*(2*(3^p.k*x)) := by
    linarith only [p.eqn, mul_le_mul_of_nonneg_left cx (show (0:ℤ) ≤ 3^p.k by positivity),
      mul_le_mul_of_nonneg_left cy (show (0:ℤ) ≤ 2^t by positivity),
      show (0:ℤ) ≤ 3^p.k*p.d*x by positivity]
  exact_mod_cast h

private lemma prepend_mass (p : Piece L x y t) {D k M : ℕ} 
    (hB : 4 * 2^L ≤ B) (hx : B ≤ x) (hy : B ≤ y)
    (hm : B*M ≤ 8^n * 2^L * (3^k * D * y)) :
    B * (3^(p.k+k)*D*p.c.natAbs + (2^t*3^k*D*p.c.natAbs + 2^t*p.d*M))
      ≤ 8^(n+1) * 2^L * (3^(p.k+k) * (p.d*D) * x) := by
  let A := 2^L * (3^(p.k+k) * (p.d*D) * x)
  have hty := p.high hB hx hy
  have ha : B * (3^(p.k+k)*D*p.c.natAbs) ≤ A := by
    calc
      _ ≤ (p.d*x) * (3^(p.k+k)*D*2^L) := by
        exact Nat.mul_le_mul (hx.trans (Nat.le_mul_of_pos_left _ p.d_pos))
          (Nat.mul_le_mul_left _ p.c_le)
      _ = A := by unfold A; ring
  have hb : B * (2^t*3^k*D*p.c.natAbs) ≤ 2*A := by
    calc
      _ = (2^t*B) * (3^k*D*p.c.natAbs) := by ring
      _ ≤ (2*(3^p.k*x)) * (3^k*D*2^L) := by
        exact Nat.mul_le_mul ((Nat.mul_le_mul_left _ hy).trans hty)
          (Nat.mul_le_mul_left _ p.c_le)
      _ ≤ (2*(3^p.k*x)) * (3^k*D*2^L)*p.d := Nat.le_mul_of_pos_right _ p.d_pos
      _ = 2*A := by unfold A; rw [pow_add]; ring
  have hc : B * (2^t*p.d*M) ≤ 2 * 8^n * A := by
    calc
      _ = (2^t*p.d) * (B*M) := by ring
      _ ≤ (2^t*p.d) * (8^n * 2^L * (3^k * D * y)) := Nat.mul_le_mul_left _ hm
      _ = (2^t*y) * (p.d * 8^n * 2^L * 3^k * D) := by ring
      _ ≤ (2*(3^p.k*x)) * (p.d * 8^n * 2^L * 3^k * D) := Nat.mul_le_mul_right _ hty
      _ = 2 * 8^n * A := by unfold A; rw [pow_add]; ring
  rw [mul_add B, mul_add B]
  have hd : A ≤ 8^n * A := Nat.le_mul_of_pos_left _ (by positivity)
  calc
    _ ≤ A + (2*A + 2 * 8^n * A) := Nat.add_le_add ha (Nat.add_le_add hb hc)
    _ ≤ 8^(n+1) * A := by rw [pow_succ]; linarith
    _ = _ := by unfold A; ring


/-- The simultaneous integer identity and size estimates on a high chain. -/
lemma Chain.expansion (q : Chain L B n x y t) (hB : 4 * 2^L ≤ B) :
    ∃ k D : ℕ, ∃ l : List ℤ,
      k ≤ t ∧ 0 < D ∧ D ≤ 2^(n*L) ∧ l.length ≤ 2*n ∧
      (∀ z ∈ l, Small (n*L) z) ∧
      (2:ℤ)^t * D * y = 3^k * D * x + l.sum ∧
      B * mass l ≤ 8^n * 2^L * (3^k * D * x) := by
  induction q with
  | nil => exact ⟨0,1,[],by simp [mass]⟩
  | @cons x y z t n s hx p q ih =>
    obtain ⟨k,D,l,hk,hD,hDl,hlen,hsmall,heq,hm⟩ := ih
    let a : ℤ := 3^(p.k+k)*D*p.c
    let b : ℤ := -(2^t*3^k*D*p.c)
    let r : ℤ := 2^t*p.d
    refine ⟨p.k+k,p.d*D,a :: b :: l.map (fun w => r*w),
      Nat.add_le_add p.k_le hk, Nat.mul_pos p.d_pos hD, ?_, ?_, ?_, ?_, ?_⟩
    · rw [Nat.succ_mul, pow_add, mul_comm p.d]
      exact Nat.mul_le_mul hDl p.d_le
    · simp only [List.length_cons, List.length_map]
      omega
    · intro w hw
      rw [Nat.succ_mul]
      have hcd : ((D:ℤ)*p.c).natAbs ≤ 2^(n*L+L) := by
        rw [Int.natAbs_mul,Int.natAbs_natCast,pow_add]
        exact Nat.mul_le_mul hDl p.c_le
      simp only [List.mem_cons,List.mem_map] at hw
      rcases hw with h | h | ⟨v,hv,h⟩
      · exact ⟨0,p.k+k,D*p.c, by rw [h]; unfold a; ring,hcd⟩
      · exact ⟨t,k,-(D*p.c), by rw [h]; unfold b; ring, by rwa [Int.natAbs_neg]⟩
      · rw [← h]
        exact (hsmall v hv).scale p.d_le t
    · rw [List.sum_cons,List.sum_cons,sum_smul]
      unfold a b r
      push_cast
      rw [pow_add,pow_add]
      linear_combination (2:ℤ)^t*p.d * heq + (3:ℤ)^k*D * p.eqn
    · rw [mass_cons,mass_cons,mass_smul]
      simp only [a, b, r, Int.natAbs_mul, Int.natAbs_neg, Int.natAbs_pow,
        Int.natAbs_natCast]
      exact prepend_mass p hB hx q.start hm

/-- Dyadic threshold for a window of at most r pieces. -/
def floorExp (r L : ℕ) : ℕ := 3*r + L + 2

lemma floor_ge (r L : ℕ) : 4 * 2^L ≤ 2^(floorExp r L) := by
  unfold floorExp
  rw [pow_add, mul_comm 4]
  exact Nat.mul_le_mul_right 4
    (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : L ≤ 3*r+L))

lemma floor_gt {r : ℕ} (h : n ≤ r) : 8^n*2^L < 2^(floorExp r L) := by
  rw [show (8:ℕ)=2^3 by decide, ← pow_mul, ← pow_add]
  apply Nat.pow_lt_pow_right (by decide)
  unfold floorExp
  omega

/-- The leading summand strictly dominates every possible collection of errors. -/
lemma Chain.dominant {r : ℕ} (q : Chain L (2^(floorExp r L)) n x y t)
    (hn : n ≤ r) :
    ∃ k D : ℕ, ∃ l : List ℤ,
      k ≤ t ∧ 0 < D ∧ D ≤ 2^(n*L) ∧ l.length ≤ 2*n ∧
      (∀ z ∈ l, Small (n*L) z) ∧
      (2:ℤ)^t * D * y = 3^k * D * x + l.sum ∧
      mass l < 3^k * D * x := by
  obtain ⟨k,D,l,hk,hD,hDl,hlen,hsmall,heq,hm⟩ := q.expansion (floor_ge _ _)
  refine ⟨k,D,l,hk,hD,hDl,hlen,hsmall,heq,?_⟩
  have hx : 0 < x := lt_of_lt_of_le (by positivity) q.start
  have hh := Nat.mul_lt_mul_of_pos_right (floor_gt (L:=L) hn)
    (show 0 < 3^k*D*x by positivity)
  exact Nat.lt_of_mul_lt_mul_left (hm.trans_lt hh)

end CollatzPieces
