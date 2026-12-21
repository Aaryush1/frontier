import Window

/-!
# From short windows to a lower bound on parity complexity

The cost per window is uniform in the number of pieces except for a
constant multiplying the description length L. This makes it possible to
group pieces in arbitrarily wide windows before taking a limit. The
Diophantine estimate used here is proved separately from Evertse's theorem.
-/

namespace CollatzPieces

/-- Integer interface to Evertse's theorem. All powers of 2 and 3 in
individual errors are free. The large leading coefficient is paid for once. -/
def ValuationBound : Prop :=
  ∀ M : ℕ, ∃ C : ℕ, ∀ (l : List ℤ) (t k A N e : ℕ),
    l.length ≤ M → k ≤ t → 0 < A → A ≤ 2^N → (∀ z ∈ l, Small e z) →
    mass l < 3^k*A → (2:ℤ)^t ∣ 3^k*A + l.sum →
    t ≤ 5*N + 4*M*e + C

variable {L B n x y z t s N r : ℕ}

lemma ValuationBound.high (h : ValuationBound) (r : ℕ) :
    ∃ C : ℕ, ∀ {L n x y t N : ℕ}, Chain L (2^(floorExp r L)) n x y t →
      n ≤ r → x ≤ 2^N → t ≤ 5*N + C*(L+1) := by
  obtain ⟨C,hC⟩ := h (2*r)
  refine ⟨5*r + 4*(2*r)*r + C, ?_⟩
  intro L n x y t N q hn hx
  obtain ⟨k,D,l,hk,hD,hDl,hlen,hsmall,heq,hm⟩ := q.dominant hn
  have hx₀ : 0 < x := lt_of_lt_of_le (by positivity) q.start
  have hA : D*x ≤ 2^(n*L+N) := by rw [pow_add]; exact Nat.mul_le_mul hDl hx
  have hd : (2:ℤ)^t ∣ 3^k*↑(D*x) + l.sum := by
    refine ⟨D*(y:ℤ),?_⟩
    rw [Nat.cast_mul,← mul_assoc,← heq,mul_assoc]
  have u := hC l t k (D*x) (n*L+N) (n*L) (hlen.trans (Nat.mul_le_mul_left _ hn))
    hk (Nat.mul_pos hD hx₀) hA hsmall (by rwa [← mul_assoc]) hd
  apply u.trans
  calc
    _ ≤ 5*(r*L+N) + 4*(2*r)*(r*L) + C := by gcongr
    _ ≤ _ := by nlinarith [Nat.zero_le (r*r),Nat.zero_le (C*L)]

private lemma low_crude (q : Chain L 0 n x y t) (hn : n ≤ r) (hx : x ≤ 2^(floorExp r L)) :
    t ≤ 2^r * (3*r+3) * (L+1) := by
  have hh := q.crude hx
  calc
    t ≤ 2^n * (floorExp r L + L+1) := by omega
    _ ≤ 2^r * ((3*r+3) * (L+1)) := by
      apply Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hn)
      unfold floorExp
      nlinarith
    _ = _ := (Nat.mul_assoc _ _ _).symm

/-- Cutting at the first low boundary keeps the coefficient of the initial
bit length independent of the window width r. -/
lemma ValuationBound.window (h : ValuationBound) (r : ℕ) :
    ∃ G : ℕ, ∀ {L n x y t N : ℕ}, Chain L 0 n x y t →
      n ≤ r → x ≤ 2^N → t ≤ 11*N + G*(L+1) := by
  obtain ⟨C,hC⟩ := h.high r
  refine ⟨2*C+1+2^r*(3*r+3), ?_⟩
  intro L n x y t N q hn hx
  rw [add_mul,add_mul,one_mul,mul_assoc 2 C]
  by_cases hx₀ : 2^(floorExp r L) ≤ x
  · rcases q.firstLow hx₀ with hq | ⟨i,j,u,v,w,a,b,hi,ht,qa,⟨p⟩,hb,qb⟩
    · have := hC hq hn hx
      omega
    · have hu := hC qa (by omega) hx
      have hv := p.length (qa.upper hx)
      have hw := low_crude qb (r:=r) (by omega) hb.le
      omega
  · have hh := low_crude q hn (le_of_not_ge hx₀)
    omega

lemma ValuationBound.groups (h : ValuationBound) (r : ℕ) :
    ∃ G : ℕ, ∀ {L n x y t N j : ℕ}, Chain L 0 n x y t → n ≤ r*j → x ≤ 2^N →
      N + t + G*(L+1) ≤ 16^j * (N+G*(L+1)) := by
  obtain ⟨G,hG⟩ := h.window r
  refine ⟨G,?_⟩
  intro L n x y t N j
  induction j generalizing n x t N with
  | zero =>
    intro q hn _
    have : n = 0 := by simpa using hn
    subst n
    cases q
    simp
  | succ j ih =>
    intro q hn hx
    rw [Nat.mul_succ] at hn
    obtain ⟨w,u,v,hu,qa,qb⟩ := q.split (min_le_right r n)
    have ha := hG qa (min_le_left _ _) hx
    have hb := ih qb (by omega) (qa.upper hx)
    rw [hu, ← Nat.add_assoc N,pow_succ,mul_assoc]
    refine hb.trans (Nat.mul_le_mul_left _ ?_)
    omega

/-- Dyadic floor division without changing the exponent to real numbers. -/
private lemma block_div (m k : ℕ) (hk : 0 < k) :
    m+1 ≤ k*(m/k+1) := by
  have := Nat.mod_lt m hk
  have := Nat.mod_add_div m k
  rw [Nat.mul_succ]
  omega

/-- Tradeoff in integer form. It applies to actual trajectories with no
assumption that they stay above their start. -/
lemma ValuationBound.trade (h : ValuationBound) (A b : ℕ) :
    ∃ C : ℕ, ∀ {L n x y t N : ℕ}, Chain L 0 n x y t → 0 < t →
      n ≤ A*Nat.log 2 t → x ≤ 2^N →
      t^(b+1) ≤ (C*(N+L+1))^(b+2) := by
  let d := 4*(b+2)
  have hd : 0 < d := by unfold d; omega
  obtain ⟨G,hG⟩ := h.groups (A*d)
  refine ⟨16*(G+1),?_⟩
  intro L n x y t N q ht hn hx
  let j := Nat.log 2 t / d
  have hn' : n ≤ A*d*(j+1) := by
    rw [Nat.mul_assoc]
    exact hn.trans (Nat.mul_le_mul_left A
      ((Nat.le_succ _).trans (block_div _ d hd)))
  have hh := hG q hn' hx
  have ht' : t ≤ 16^j * (16*(G+1)*(N+L+1)) := by
    rw [pow_succ, Nat.mul_assoc] at hh
    refine (show t ≤ N+t+G*(L+1) by omega).trans (hh.trans ?_)
    apply Nat.mul_le_mul_left
    nlinarith
  have hp : (16^j)^(b+2) ≤ t := by
    rw [← pow_mul,show (16:ℕ)=2^4 by decide,← pow_mul,
      show 4*(j*(b+2))=d*j by unfold d; ring]
    exact (Nat.pow_le_pow_right (by decide) (Nat.mul_div_le (Nat.log 2 t) d)).trans
      (Nat.pow_log_le_self 2 ht.ne')
  apply Nat.le_of_mul_le_mul_left _ ht
  calc
    t * t^(b+1) = t^(b+2) := (pow_succ' t (b+1)).symm
    _ ≤ (16^j * (16*(G+1)*(N+L+1)))^(b+2) := Nat.pow_le_pow_left ht' _
    _ ≤ _ := by rw [mul_pow]; exact Nat.mul_le_mul_right _ hp

end CollatzPieces
