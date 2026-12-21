import Landing
import Adic23
import Parity

/-!
# A sharp bit cost for boundedly many segments

For each fixed number of segments and positive integer d, their combined
length is at most (1+1/d) times the initial bit length plus a constant
times the maximum template length plus one. This applies to prefixes
and to segments cut from the middle of any trajectory. The number of
initial bits and the template lengths may grow simultaneously.
-/
namespace CollatzPieces
open CollatzVisits

private def idle (L y : ℕ) : Piece L y y 0 where
  hit := rfl
  k := 0
  k_le := le_rfl
  d := 1
  d_pos := by decide
  d_le := Nat.one_le_pow _ _ (by decide)
  c := 1
  c_le := Nat.one_le_pow _ _ (by decide)
  nz := by omega
  eqn := by simp

private lemma ValuationCost.landing {d : ℕ} (h : ValuationCost (3*d+2)) (r : ℕ) :
    ∃ C : ℕ, ∀ {n L x y z t v N : ℕ},
      Chain L (2^(floorExp r L)) n x y t → Piece L y z v → n ≤ r → x ≤ 2^N →
        d*(t+v) ≤ (d+1)*N + C*(L+1) := by
  let p := 3*d+2
  let m := 2*r+1
  let K := (p+1+p*m)*(r+1)
  obtain ⟨C,hC⟩ := h m
  refine ⟨K+C,?_⟩
  intro n L x y z t v N q a hn hx
  obtain ⟨k,D,l,hk,hD,hDl,hl,hs,hd,hm⟩ := q.landing a hn
  have hx₀ : 0 < x := lt_of_lt_of_le (by positivity) q.start
  have hA : D*x ≤ 2^((n+1)*L+N) := by rw [pow_add]; exact Nat.mul_le_mul hDl hx
  have hh := hC l (t+v) k (D*x) ((n+1)*L+N) ((n+1)*L) (by unfold m; omega)
    hk (Nat.mul_pos hD hx₀) hA hs (by rwa [← mul_assoc]) (by push_cast; rwa [← mul_assoc])
  have hK : (p+1+p*m)*((n+1)*L)+C ≤ (K+C)*(L+1) := by
    calc
      _ ≤ (p+1+p*m)*((r+1)*(L+1)) + C*(L+1) := by
        apply Nat.add_le_add
        · gcongr; omega
        · exact Nat.le_mul_of_pos_right _ (by omega)
      _ = _ := by unfold K; ring
  unfold p at hK
  have hp : 3*(d*(t+v)) ≤ 3*((d+1)*N) + ((3*d+2+1+(3*d+2)*m)*((n+1)*L)+C) := by
    linarith
  omega

/-- An arbitrarily small loss on the initial bit length. -/
lemma ValuationCost.sharp {d : ℕ} (h : ValuationCost (3*d+2)) (r : ℕ) :
    ∃ G : ℕ, ∀ {L n x y t N : ℕ}, Chain L 0 n x y t → n ≤ r → x ≤ 2^N →
      d*t ≤ (d+1)*N + G*(L+1) := by
  let J := 2^r*(3*r+3)
  obtain ⟨C,hC⟩ := h.landing r
  refine ⟨C+d*J,?_⟩
  intro L n x y t N q hn hx
  have low {n x y t : ℕ} (q : Chain L 0 n x y t) (hn : n ≤ r) (hl : x ≤ 2^(floorExp r L)) :
      d*t ≤ d*J*(L+1) := by
    rw [Nat.mul_assoc]
    apply Nat.mul_le_mul_left
    have hh := q.crude hl
    calc
      t ≤ 2^n * (floorExp r L + L+1) := by omega
      _ ≤ 2^r * ((3*r+3) * (L+1)) := by
        apply Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hn)
        unfold floorExp
        nlinarith
      _ = _ := (Nat.mul_assoc _ _ _).symm
  rw [Nat.add_mul C (d*J)]
  by_cases hx₀ : 2^(floorExp r L) ≤ x
  · rcases q.firstLow hx₀ with hq | ⟨i,j,u,v,w,a,b,hi,ht,qa,⟨p⟩,hb,qb⟩
    · have hh := hC hq (idle L y) hn hx
      rw [Nat.add_zero] at hh
      omega
    · have hu := hC qa p (by omega) hx
      have hw := low qb (by omega) hb.le
      rw [ht,Nat.mul_add]
      omega
  · have ht := low q hn (le_of_not_ge hx₀)
    omega

/-- Even allowing different periods at every boundary, a prefix with
boundedly many segments cannot be much longer than its initial bit length
unless its template sizes are themselves large. -/
lemma ValuationCost.sharp_templates {d : ℕ} (h : ValuationCost (3*d+2)) (r : ℕ) :
    ∃ G : ℕ, ∀ {P n x t N : ℕ}, Tiling P n x t → NoLocal P x t → n ≤ r → x ≤ 2^N →
      d*t ≤ (d+1)*N + G*(P+1) := by
  obtain ⟨G,hG⟩ := h.sharp (2*r)
  refine ⟨G*2,?_⟩
  intro P n x t N q hs hn hx
  apply (hG (q.local_chain hs) (Nat.mul_le_mul_left _ hn) hx).trans
  rw [Nat.mul_assoc]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _

end CollatzPieces
