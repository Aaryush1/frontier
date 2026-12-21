import Grouping
/-!
# The two finite places

This file isolates an elementary specialisation of the product estimates
needed for the parity argument. In particular, powers of 3 are free even
in the leading term, and its entire 2-adic factor cancels.
-/
namespace CollatzPieces

open Finset
noncomputable section

/-- Real-valued p-adic norm of an integer. -/
def nu (p : ℕ) (z : ℤ) : ℝ := (padicNorm p (z:ℚ) : ℝ)

/-- The product over the archimedean place and the primes 2 and 3. -/
def weight (z : ℤ) : ℝ := (z.natAbs:ℝ) * nu 2 z * nu 3 z

lemma nu_nonneg (p : ℕ) (z : ℤ) : 0 ≤ nu p z := by
  unfold nu
  exact_mod_cast padicNorm.nonneg (p:=p) (z:ℚ)

lemma weight_nonneg (z : ℤ) : 0 ≤ weight z :=
  mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (nu_nonneg _ _)) (nu_nonneg _ _)

lemma nu_pos {z : ℤ} (hz : z ≠ 0) : 0 < nu 2 z := by
  have hn : (z:ℚ) ≠ 0 := by exact_mod_cast hz
  unfold nu
  rw [padicNorm.eq_zpow_of_nonzero hn]
  positivity

lemma nu_dvd {p : ℕ} [Fact (Nat.Prime p)] {z : ℤ} {n : ℕ}
    (h : (p:ℤ)^n ∣ z) : nu p z ≤ ((p:ℝ)^n)⁻¹ := by
  have h' : (↑(p^n:ℕ) : ℤ) ∣ z := by simpa only [Nat.cast_pow] using h
  have e := padicNorm.dvd_iff_norm_le.mp h'
  rw [zpow_neg, zpow_natCast] at e
  unfold nu
  have hi : (padicNorm p z : ℝ) ≤ (↑(((p:ℚ)^n)⁻¹) : ℝ) := Rat.cast_le.mpr e
  simpa only [Rat.cast_inv,Rat.cast_pow,Rat.cast_natCast] using hi

lemma Small.weight_le {z : ℤ} {e : ℕ} (ht : Small e z) :
    weight z ≤ (2:ℝ)^e := by
  obtain ⟨i,j,c,rfl,hc⟩ := ht
  let w := (2:ℤ)^i * 3^j * c
  have h2 : nu 2 w ≤ ((2:ℝ)^i)⁻¹ := by
    simpa using nu_dvd (p:=2) (n:=i) (z:=w) ⟨3^j*c,by unfold w; push_cast; ring⟩
  have h3 : nu 3 w ≤ ((3:ℝ)^j)⁻¹ := by
    simpa using nu_dvd (p:=3) (n:=j) (z:=w) ⟨2^i*c,by unfold w; push_cast; ring⟩
  have hw : (w.natAbs:ℝ) = 2^i * 3^j * c.natAbs := by
    simp [w,Int.natAbs_mul,Int.natAbs_pow]
  calc
    weight w ≤ (w.natAbs:ℝ) * ((2:ℝ)^i)⁻¹ * ((3:ℝ)^j)⁻¹ :=
      mul_le_mul (mul_le_mul_of_nonneg_left h2 (by positivity)) h3
        (nu_nonneg _ _) (by positivity)
    _ = c.natAbs := by rw [hw]; field_simp
    _ ≤ _ := by exact_mod_cast hc

lemma weight_lead (k A : ℕ) : weight (↑(3^k*A:ℕ)) ≤ A * nu 2 (↑(3^k*A:ℕ)) := by
  let w : ℤ := ↑(3^k*A:ℕ)
  have h3 : nu 3 w ≤ ((3:ℝ)^k)⁻¹ := by
    simpa using nu_dvd (p:=3) (n:=k) (z:=w) ⟨A,by simp [w]⟩
  have hw : (w.natAbs:ℝ) = 3^k * (A:ℝ) := by simp [w]
  calc
    weight w ≤ (w.natAbs:ℝ) * nu 2 w * ((3:ℝ)^k)⁻¹ :=
      mul_le_mul_of_nonneg_left h3 (mul_nonneg (Nat.cast_nonneg _) (nu_nonneg _ _))
    _ = _ := by rw [hw]; field_simp; rfl

/-- Rational power form of Evertse's Theorem 2 for T consisting of
the place 2, with uniformity in all subtuples of the first M positions.
The application always pays for a largest archimedean coordinate at 0. -/
def PowerEstimate (p : ℕ) : Prop :=
  ∀ M : ℕ, ∃ C : ℕ, ∀ s : Finset ℕ, s ⊆ range M → 0 ∈ s → ∀ f : ℕ → ℤ,
    (∀ i ∈ s, (f i).natAbs ≤ (f 0).natAbs) →
    (∀ u ⊆ s, u.Nonempty → ∑ i ∈ u, f i ≠ 0) →
    (nu 2 (f 0))^p ≤ (2:ℝ)^C *
      ((∏ i ∈ s, weight (f i)) * nu 2 (∑ i ∈ s, f i))^p * (f 0).natAbs

private lemma prune (S : Finset ℕ) (f : ℕ → ℤ) (h0 : 0 ∈ S)
    (h : ∑ i ∈ S.erase 0, (f i).natAbs < (f 0).natAbs) :
    ∃ s ⊆ S, 0 ∈ s ∧ ∑ i ∈ s, f i = ∑ i ∈ S, f i ∧
      ∀ u ⊆ s, u.Nonempty → ∑ i ∈ u, f i ≠ 0 := by
  let B := S.powerset.filter fun b => 0 ∈ b ∧ ∑ i ∈ b, f i = ∑ i ∈ S, f i
  have hB : S ∈ B := mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _), h0, rfl⟩
  obtain ⟨s,hs,hmin⟩ := exists_min_image B card ⟨S,hB⟩
  obtain ⟨hsS,hs0,hsum⟩ := mem_filter.mp hs
  have sub := mem_powerset.mp hsS
  refine ⟨s,sub,hs0,hsum,?_⟩
  intro u hu hne hzero
  by_cases hz : 0 ∈ u
  · have h1 := sum_erase_add _ f hz
    rw [hzero] at h1
    have h2 : ∑ i ∈ u.erase 0, f i = -f 0 := by omega
    have h3 := Int.natAbs_sum_le (u.erase 0) f
    rw [h2,Int.natAbs_neg] at h3
    exact h.not_ge (h3.trans (sum_le_sum_of_subset
      (erase_subset_erase 0 (Subset.trans hu sub))))
  · have he : s \ u ∈ B := by
      refine mem_filter.mpr ⟨mem_powerset.mpr (Subset.trans sdiff_subset sub),
        mem_sdiff.mpr ⟨hs0,hz⟩, ?_⟩
      simpa only [hzero,add_zero,hsum] using sum_sdiff hu (f:=f)
    have hm := hmin _ he
    have hcard := card_sdiff_add_card_eq_card hu
    have := card_pos.mpr hne
    omega

private lemma sum_getD {R : Type} [AddCommMonoid R] (g : ℤ → R) (l : List ℤ) :
    ∑ i ∈ range l.length, g (l.getD i 0) = (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.length_cons,sum_range_succ']
    simp only [List.getD_cons_succ,List.getD_cons_zero,ih,List.map_cons,List.sum_cons,add_comm]


/-- Translate a dominant sum to an integer-indexed nondegenerate one, with a
bound on the product of its nonsmooth parts. -/
private lemma product_bound {M k A e : ℕ} (l : List ℤ) (hl : l.length ≤ M)
    (hsmall : ∀ z ∈ l, Small e z) (hm : mass l < 3^k*A) :
    ∃ s ⊆ range (M+1), ∃ f : ℕ → ℤ, 0 ∈ s ∧ f 0 = ↑(3^k*A:ℕ) ∧
      ∑ i ∈ s, f i = ↑(3^k*A:ℕ) + l.sum ∧
      (∀ u ⊆ s, u.Nonempty → ∑ i ∈ u, f i ≠ 0) ∧
      (∀ i ∈ s, (f i).natAbs ≤ (f 0).natAbs) ∧
      (∏ i ∈ s, weight (f i)) ≤ A * nu 2 (f 0) * 2^(M*e) := by
  let a : ℤ := ↑(3^k*A:ℕ)
  let f := fun i => (a :: l).getD i 0
  let S := range (l.length+1)
  have h0 : 0 ∈ S := mem_range.mpr (Nat.zero_lt_succ _)
  have hf : f 0 = a := List.getD_cons_zero
  have ha : (f 0).natAbs = 3^k*A := by rw [hf]; exact Int.natAbs_natCast _
  have hsum : ∑ i ∈ S, f i = a + l.sum := by
    simpa [S,f] using sum_getD id (a :: l)
  have herr : ∑ i ∈ S.erase 0, (f i).natAbs < (f 0).natAbs := by
    have he := sum_erase_add S (fun i => (f i).natAbs) h0
    have ht : ∑ i ∈ S, (f i).natAbs = a.natAbs + mass l := by
      simpa [S,f,mass] using sum_getD Int.natAbs (a :: l)
    rw [ht,← hf] at he
    omega
  obtain ⟨s,hsub,hs0,heq,hnv⟩ := prune S f h0 herr
  refine ⟨s,Subset.trans hsub (range_mono (by omega)),f,hs0,hf,heq.trans hsum,hnv,?_,?_⟩
  · intro i hi
    by_cases h : i = 0
    · simp [h]
    exact (single_le_sum (f:= fun i => (f i).natAbs) (fun i _ => Nat.zero_le _)
      (mem_erase.mpr ⟨h,hsub hi⟩)).trans herr.le
  have hw : ∏ i ∈ s.erase 0, weight (f i) ≤ (2:ℝ)^(M*e) := by
    calc
      _ ≤ ∏ _ ∈ s.erase 0, (2:ℝ)^e := by
        apply prod_le_prod (fun i _ => weight_nonneg _)
        intro i hi
        apply Small.weight_le
        apply hsmall
        obtain ⟨hn,hmem⟩ := mem_erase.mp hi
        have hi' : i < l.length+1 := mem_range.mp (hsub hmem)
        cases i with
        | zero => exact (hn rfl).elim
        | succ i =>
          have hit : i < l.length := by omega
          simp [f, List.getD_eq_getElem?_getD, hit]
      _ ≤ _ := by
        rw [prod_const, ← pow_mul, mul_comm e]
        have hc := card_le_card hsub
        rw [show S = range (l.length+1) from rfl,card_range] at hc
        have hn := card_erase_of_mem hs0
        exact pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_right e (by omega))
  rw [← mul_prod_erase s (fun i => weight (f i)) hs0]
  have her : weight (f 0) ≤ A * nu 2 (f 0) := by rw [hf]; exact weight_lead _ _
  exact mul_le_mul her hw (prod_nonneg fun _ _ => weight_nonneg _)
    (mul_nonneg (Nat.cast_nonneg _) (nu_nonneg _ _))


/-- An integer estimate with a variable exponent. -/
def ValuationCost (p : ℕ) : Prop :=
  ∀ M : ℕ, ∃ C : ℕ, ∀ (l : List ℤ) (t k A N e : ℕ),
    l.length ≤ M → k ≤ t → 0 < A → A ≤ 2^N → (∀ z ∈ l, Small e z) →
    mass l < 3^k*A → (2:ℤ)^t ∣ 3^k*A + l.sum →
    p*t ≤ 2*t + (p+1)*N + p*M*e + C

private lemma dyadic {A k N t m C p : ℕ} (hA : A ≤ 2^N) (hk : k ≤ t)
    (h : ((2:ℝ)^t)^p ≤ 2^C * ((A:ℝ)*2^m)^p * (3^k * A)) :
    p*t ≤ 2*t + (p+1)*N + p*m + C := by
  have ha : (2^t)^p ≤ 2^C * (A*2^m)^p * (3^k * A) := by exact_mod_cast h
  have h3 : 3^k ≤ 2^(2*t) := by
    rw [pow_mul]
    exact (Nat.pow_le_pow_left (by decide : 3 ≤ 2^2) k).trans
      (Nat.pow_le_pow_right (by decide) hk)
  have hh : (2^t)^p ≤ 2^C * (2^N*2^m)^p * (2^(2*t) * 2^N) := by
    apply ha.trans
    gcongr
  rw [← pow_mul, ← pow_add 2 N m, ← pow_mul, ← pow_add, ← pow_add, ← pow_add] at hh
  have hle := (Nat.pow_le_pow_iff_right (by decide : 1 < (2:ℕ))).mp hh
  linarith

/-- Removing vanishing subsums, cancelling the leading 2-adic factor,
and returning to dyadic lengths. -/
theorem PowerEstimate.valuation {p : ℕ} (h : PowerEstimate p) : ValuationCost p := by
  intro M
  obtain ⟨C,hC⟩ := h (M+1)
  refine ⟨C, ?_⟩
  intro l t k A N e hl hk hA hN hsmall hm hd
  obtain ⟨s,hsub,f,h0,hf,hsum,hnv,hmax,hprod⟩ := product_bound l hl hsmall hm
  have hp := hC s hsub h0 f hmax hnv
  have hf0 : 0 < nu 2 (f 0) := nu_pos (by rw [hf]; positivity)
  have he : nu 2 (∑ i ∈ s, f i) ≤ ((2:ℝ)^t)⁻¹ := by
    have hd' : (↑(2:ℕ):ℤ)^t ∣ ∑ i ∈ s, f i := by
      rw [hsum]
      push_cast
      exact hd
    simpa only [Nat.cast_ofNat] using nu_dvd hd'
  have hb := mul_le_mul hprod he (nu_nonneg _ _)
    (by have : 0 ≤ nu 2 (f 0) := hf0.le; positivity)
  have hb0 : 0 ≤ (∏ i ∈ s, weight (f i)) * nu 2 (∑ i ∈ s, f i) :=
    mul_nonneg (prod_nonneg fun _ _ => weight_nonneg _) (nu_nonneg _ _)
  have hc : ((2:ℝ)^t)^p ≤ 2^C * ((A:ℝ)*2^(M*e))^p * (3^k * A) := by
    apply le_of_mul_le_mul_left _ (show 0 < (nu 2 (f 0))^p by positivity)
    have hval : ((f 0).natAbs:ℝ) = 3^k * (A:ℝ) := by
      rw [hf, Int.natAbs_natCast, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    rw [hval] at hp
    calc
      _ ≤ ((2:ℝ)^C * ((A * nu 2 (f 0) * 2^(M*e)) * (2^t)⁻¹)^p *
          (3^k*A)) * (2^t)^p := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        apply hp.trans
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb0 hb p) (by positivity)) (by positivity)
      _ = _ := by
        field_simp
        rw [← mul_pow,← mul_pow]
        congr 1
        field_simp
  have := dyadic hN hk hc
  rw [← mul_assoc p M e] at this
  exact this

lemma ValuationCost.simple (h : ValuationCost 4) : ValuationBound := by
  intro M
  obtain ⟨C,hC⟩ := h M
  refine ⟨C,?_⟩
  intro l t k A N e hl hk hA hN hsmall hm hd
  have := hC l t k A N e hl hk hA hN hsmall hm hd
  omega

end
end CollatzPieces
