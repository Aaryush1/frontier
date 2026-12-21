import Window

/-!
# Including the last descent below the cutoff

When the final endpoint of a segment is small, absorbing the translation
at that endpoint into the left side avoids paying a second time for the
bit length of the initial value. This is needed to get coefficient 1+ε.
-/
namespace CollatzPieces
variable {L n x y z t v r : ℕ}

lemma Piece.divides (p : Piece L y z v) : (2:ℤ)^v ∣ (p.d:ℤ)*y + p.c := by
  rw [← Int.natAbs_dvd_natAbs, Int.natAbs_pow]
  have h := congrArg Int.natAbs p.eqn
  simp only [Int.natAbs_mul,Int.natAbs_pow] at h
  refine (Nat.Coprime.pow v p.k (by decide : Nat.Coprime 2 3)).dvd_of_dvd_mul_left ?_
  exact ⟨((p.d:ℤ)*z + p.c).natAbs,h.symm⟩

private lemma abs_sum (l : List ℤ) : l.sum.natAbs ≤ mass l := by
  induction l with
  | nil => simp [mass]
  | cons a l ih =>
    rw [List.sum_cons, mass_cons]
    exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add_left ih a.natAbs)

lemma Chain.finish {B : ℕ} (q : Chain L B n x y t) : B ≤ y := by
  induction q with
  | nil h => exact h
  | cons _ _ _ ih => exact ih

private lemma last_mass {D k : ℕ} (l : List ℤ)
    (p : Piece L y z v) (hn : n ≤ r) (hx : 0 < x)
    (hy : 2^(floorExp r L) ≤ y) (hD : 0 < D)
    (heq : (2:ℤ)^t * D * y = 3^k * D * x + l.sum)
    (hm : 2^(floorExp r L) * mass l ≤ 8^n * 2^L * (3^k * D * x)) :
    2^t * D * p.c.natAbs + p.d * mass l < 3^k * (D * p.d * x) := by
  let A := 3^k * D * x
  have he : 4*mass l ≤ A := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 8^n * 2^L by positivity)
    apply le_trans _ hm
    rw [← Nat.mul_assoc]
    apply Nat.mul_le_mul_right
    rw [show (8:ℕ) = 2^3 by decide,← pow_mul,← pow_add,
      show (4:ℕ) = 2^2 by decide,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by unfold floorExp; omega)
  have ht : 2^t * D * y ≤ A + mass l := by
    have hi := congrArg Int.natAbs heq
    simp only [Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast] at hi
    rw [show 2^t * D * y = (3^k * (D:ℤ) * x + l.sum).natAbs from hi]
    apply (Int.natAbs_add_le _ _).trans
    simpa only [Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast,show (3:ℤ).natAbs = 3 by decide,A] using
      (Nat.add_le_add_left (abs_sum l) A)
  have hs : 4*(2^t * D * p.c.natAbs) ≤ A + mass l := by
    apply le_trans _ ht
    rw [mul_left_comm 4]
    exact Nat.mul_le_mul_left _ ((Nat.mul_le_mul_left 4 p.c_le).trans ((floor_ge r L).trans hy))
  have ha : 0 < A := by unfold A; positivity
  have hb : 2^t * D * p.c.natAbs + mass l < A := by omega
  calc
    _ ≤ p.d * (2^t * D * p.c.natAbs + mass l) := by
      rw [mul_add]
      exact Nat.add_le_add_right (Nat.le_mul_of_pos_left _ p.d_pos) _
    _ < p.d * A := Nat.mul_lt_mul_of_pos_left hb p.d_pos
    _ = _ := by unfold A; ring

/-- Only the first n segments and the start of the final piece must
stay high at their boundaries. The last value z may be arbitrary. -/
lemma Chain.landing (q : Chain L (2^(floorExp r L)) n x y t)
    (p : Piece L y z v) (hn : n ≤ r) :
    ∃ k D : ℕ, ∃ l : List ℤ,
      k ≤ t+v ∧ 0 < D ∧ D ≤ 2^((n+1)*L) ∧ l.length ≤ 2*n+1 ∧
      (∀ a ∈ l, Small ((n+1)*L) a) ∧
      (2:ℤ)^(t+v) ∣ 3^k * D * x + l.sum ∧
      mass l < 3^k * D * x := by
  obtain ⟨k,D,l,hk,hD,hDl,hlen,hsmall,heq,hm⟩ := q.expansion (floor_ge _ _)
  let a : ℤ := 2^t * D * p.c
  let u := l.map (fun b => (p.d:ℤ) * b)
  refine ⟨k, D*p.d, a::u, by omega,Nat.mul_pos hD p.d_pos,?_,?_,?_,?_,?_⟩
  · rw [Nat.succ_mul, pow_add]
    exact Nat.mul_le_mul hDl p.d_le
  · simp only [u,List.length_cons,List.length_map]; omega
  · intro b hb
    rw [Nat.succ_mul]
    rcases List.mem_cons.mp hb with rfl|hu
    · refine ⟨t,0,(D:ℤ)*p.c,by unfold a; ring,?_⟩
      rw [Int.natAbs_mul,Int.natAbs_natCast,pow_add]
      exact Nat.mul_le_mul hDl p.c_le
    · obtain ⟨b,hbl,rfl⟩ := List.mem_map.mp hu
      simpa using (hsmall b hbl).scale p.d_le 0
  · obtain ⟨w,hw⟩ := p.divides
    refine ⟨D*w,?_⟩
    rw [List.sum_cons, sum_smul (p.d:ℤ) l, pow_add,Nat.cast_mul]
    unfold a
    linear_combination -(p.d:ℤ)*heq + (2:ℤ)^t*D*hw
  · rw [mass_cons,mass_smul (p.d:ℤ) l]
    simp only [a,Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast]
    rw [mul_assoc (3^k)]
    exact last_mass l p hn (lt_of_lt_of_le (by positivity) q.start) q.finish hD heq hm

end CollatzPieces
