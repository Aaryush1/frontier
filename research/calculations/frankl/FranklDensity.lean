import FormalConjectures.Wikipedia.UnionClosed

/-!
# Density restrictions for a Frankl counterexample

We combine a separating-family argument in the tradition of Falgas-Ravry
with the independent union-entropy inequality of Gilmer, Sawin and Boppana.
We use the pinned Frontier definition and no open theorem.
See the end for the exact restriction and three explicit numerical cases.
-/

/-
# The sharp entropy inequality for independent bits

We give a calculus proof of the one-variable inequality associated to the
Gilmer, Sawin and Boppana bounds. The function below is normalized by x².
Its derivative, after multiplication by x³, has second derivative whose
sign is the opposite of a convex cubic on the positive half-line.
-/

noncomputable section
open Real Set goldenRatio

namespace FranklEntropy

private def τ := φ - 1

private lemma tpos : 0 < τ := sub_pos.mpr one_lt_goldenRatio
private lemma tlt : τ < 1 := by unfold τ; linarith [goldenRatio_lt_two]
private lemma tsq : τ ^ 2 = 1 - τ := by unfold τ; nlinarith [goldenRatio_sq]
private lemma tmul : φ * τ = 1 := by unfold τ; nlinarith [goldenRatio_sq]

private def F (x : ℝ) := binEntropy (x ^ 2) / x ^ 2 - φ * (binEntropy x / x)
private def G (x : ℝ) := 2 * log (1 - x ^ 2) - φ * x * log (1 - x)
private def G₁ (x : ℝ) := -4*x / (1 - x^2) - φ * log (1 - x) + φ*x / (1 - x)
private def P (x : ℝ) := φ * (x^3 - 3*x - 2) + 4*x^2 + 4
private def G₂ (x : ℝ) := - P x / (1 - x^2)^2

private lemma d_ratio {x : ℝ} (hx : 0 < x) (hx' : x < 1) :
    HasDerivAt (fun x => binEntropy x / x) (log (1-x) / x^2) x := by
  convert (hasDerivAt_binEntropy hx.ne' hx'.ne).div (hasDerivAt_id' x) hx.ne' using 1 <;> try rfl
  simp only [binEntropy, log_inv]
  ring

private lemma dF {x : ℝ} (hx : 0 < x) (hx' : x < 1) :
    HasDerivAt F (G x / x^3) x := by
  have hl : x^2 < 1 := by nlinarith
  convert ((d_ratio (sq_pos_of_pos hx) hl).comp (h := fun x : ℝ => x^2) x (hasDerivAt_pow 2 x)).sub
    ((d_ratio hx hx').const_mul φ) using 1 <;> try rfl
  simp only [G, Nat.cast_ofNat, show 2 - 1 = (1 : ℕ) by rfl, pow_one]
  field_simp

private lemma dG {x : ℝ} (hx : 0 ≤ x) (hx' : x < 1) :
    HasDerivAt G (G₁ x) x := by
  have h₁ : 1 - x ≠ 0 := by linarith
  have h₂ : 1 - x^2 ≠ 0 := by nlinarith
  convert ((((hasDerivAt_pow 2 x).const_sub 1).log h₂).const_mul 2).sub
    (((hasDerivAt_id' x).const_mul φ).mul (((hasDerivAt_id' x).const_sub 1).log h₁))
    using 1 <;> try rfl
  simp only [G₁, Nat.cast_ofNat, show 2 - 1 = (1 : ℕ) by rfl, pow_one]
  ring

private lemma dG₁ {x : ℝ} (hx : 0 ≤ x) (hx' : x < 1) :
    HasDerivAt G₁ (G₂ x) x := by
  have h₁ : 1 - x ≠ 0 := by linarith
  have h₂ : 1 - x^2 ≠ 0 := by nlinarith
  have dl := (hasDerivAt_id' x).const_sub 1
  have dq := (hasDerivAt_pow 2 x).const_sub 1
  convert ((((hasDerivAt_id' x).const_mul (-4)).div dq h₂).sub
    ((dl.log h₁).const_mul φ)).add (((hasDerivAt_id' x).const_mul φ).div dl h₁)
    using 1 <;> try rfl
  simp only [G₂, P, Nat.cast_ofNat, show 2 - 1 = (1 : ℕ) by rfl, pow_one]
  field_simp
  ring

private lemma badCubic {x y z : ℝ} (hx : 0 < x) (hxy : x < y) (hyz : y < z)
    (hu : P x < 0) (hv : 0 < P y) (hw : P z < 0) : False := by
  let L (u v : ℝ) := φ * (u ^ 2 + u*v + v^2 - 3) + 4 * (u+v)
  have h (u v : ℝ) : P v - P u = (v-u) * L u v := by unfold L P; ring
  have h₁ : 0 < (y-x) * L x y := by rw [← h]; linarith
  have h₂ : (z-y) * L y z < 0 := by rw [← h]; linarith
  have h₃ : 0 < L x y := pos_of_mul_pos_right h₁ (sub_nonneg.mpr hxy.le)
  have h₄ : L x y ≤ L y z := by
    have hφ := goldenRatio_pos
    have hy := hx.trans hxy
    unfold L
    gcongr
  exact (not_lt_of_ge (mul_nonneg (sub_nonneg.mpr hyz.le) (h₃.le.trans h₄))) h₂

private lemma G₁_at : 0 < G₁ τ := by
  have h := tpos
  have hp := goldenRatio_pos
  have he : G₁ τ = -4 - 2 * φ * log τ + φ ^ 2 := by
    unfold G₁
    rw [show 1 - τ ^ 2 = τ by linarith [tsq], ← tsq, log_pow, tmul]
    rw [Nat.cast_ofNat]
    have heq : 1 / τ ^ 2 = φ ^ 2 := by
      rw [div_eq_iff (sq_pos_of_pos h).ne', ← mul_pow, tmul, one_pow]
    rw [heq, mul_div_assoc, div_self h.ne']
    ring
  have hsmall : 21 * φ < 34 := by
    by_contra! hh
    nlinarith [goldenRatio_sq, one_lt_goldenRatio,
      mul_nonneg (show 0 ≤ 21 * φ - 34 by linarith) (show 0 ≤ 21 * φ + 13 by positivity)]
  have hh : 4 * φ * √τ < 5 * φ - 3 := by
    have ee : (4 * φ * √τ)^2 = 16 * φ := by
      rw [mul_pow, sq_sqrt h.le]
      linear_combination 16 * φ * tmul
    nlinarith [one_lt_goldenRatio, goldenRatio_sq]
  have hs := log_le_sub_one_of_pos (sqrt_pos_of_pos h)
  rw [log_sqrt h.le] at hs
  rw [he]
  nlinarith [goldenRatio_sq, mul_le_mul_of_nonneg_left hs hp.le]

private lemma mvt {f f' : ℝ → ℝ} (hd : ∀ {x}, 0 ≤ x → x < 1 → HasDerivAt f (f' x) x)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b < 1) :
    ∃ c ∈ Ioo a b, f' c = (f b - f a) / (b-a) := by
  apply exists_hasDerivAt_eq_slope _ _ hab
  · exact fun _ hx => (hd (ha.trans hx.1) (hx.2.trans_lt hb)).continuousAt.continuousWithinAt
  · exact fun _ hx => hd (ha.trans hx.1.le) (hx.2.trans hb)

private lemma mvtF {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b ≤ 1) :
    ∃ c ∈ Ioo a b, G c / c^3 = (F b - F a) / (b-a) := by
  apply exists_hasDerivAt_eq_slope F (fun x => G x / x^3) hab
  · intro x hx
    have hx' : x ≠ 0 := (ha.trans_le hx.1).ne'
    unfold F
    fun_prop (disch := positivity)
  · exact fun _ hx => dF (ha.trans hx.1) (hx.2.trans_le hb)

private lemma badSlope {u v w : ℝ} (hu : 0 < u) (huv : u < v) (hvw : v < w)
    (hw : w < 1) (h₁ : 0 < G₁ u) (h₂ : G₁ v < 0) (h₃ : 0 < G₁ w) : False := by
  have e : G₁ 0 = 0 := by simp [G₁]
  obtain ⟨x, hx, ex⟩ := mvt dG₁ le_rfl hu (huv.trans (hvw.trans hw))
  obtain ⟨y, hy, ey⟩ := mvt dG₁ hu.le huv (hvw.trans hw)
  obtain ⟨z, hz, ez⟩ := mvt dG₁ (hu.trans huv).le hvw hw
  have xx : 0 < G₂ x := ex.symm ▸ div_pos (sub_pos.mpr (e.symm ▸ h₁)) (sub_pos.mpr hu)
  have yy : G₂ y < 0 := by
    rw [ey]
    exact div_neg_of_neg_of_pos (sub_neg.mpr (h₂.trans h₁)) (sub_pos.mpr huv)
  have zz : 0 < G₂ z := by
    rw [ez]
    exact div_pos (sub_pos.mpr (h₂.trans h₃)) (sub_pos.mpr hvw)
  refine badCubic hx.1 (hx.2.trans hy.1) (hy.2.trans hz.1) ?_ ?_ ?_
  · by_contra! h
    exact xx.not_ge (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr h) (sq_nonneg _))
  · by_contra! h
    exact yy.not_ge (div_nonneg (neg_nonneg.mpr h) (sq_nonneg _))
  · by_contra! h
    exact zz.not_ge (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr h) (sq_nonneg _))

private lemma numeratorPos {a b : ℝ} (hab : 0 < a / b) (hb : 0 ≤ b) : 0 < a := by
  by_contra! h
  exact hab.not_ge (div_nonpos_of_nonpos_of_nonneg h hb)

private lemma F_nonneg {x : ℝ} (hx : 0 < x) (hx' : x < 1) : 0 ≤ F x := by
  have e : F τ = 0 := by
    unfold F
    rw [tsq, binEntropy_one_sub, ← tsq]
    have h := tpos
    rw [sub_eq_zero, ← mul_div_assoc, div_eq_div_iff (sq_pos_of_pos h).ne' h.ne']
    linear_combination -binEntropy τ * τ * tmul
  have e' : F 1 = 0 := by simp [F]
  have e₀ : G 0 = 0 := by simp [G]
  have eg : G τ = 0 := by
    unfold G
    rw [show 1 - τ ^ 2 = τ by linarith [tsq], ← tsq, log_pow, tmul, Nat.cast_ofNat]
    ring
  by_contra! hf
  rcases lt_trichotomy x τ with hl | rfl | hr
  · obtain ⟨c, hc, ec⟩ := mvtF hx hl tlt.le
    have hc₀ := hx.trans hc.1
    have hu : 0 < G c := by
      apply numeratorPos _ (pow_nonneg hc₀.le 3)
      rw [ec, e]
      exact div_pos (sub_pos.mpr hf) (sub_pos.mpr hl)
    obtain ⟨u, hu', eu⟩ := mvt dG le_rfl hc₀ (hc.2.trans tlt)
    obtain ⟨v, hv, ev⟩ := mvt dG hc₀.le hc.2 tlt
    refine badSlope hu'.1 (hu'.2.trans hv.1) hv.2 tlt ?_ ?_ G₁_at
    · rw [eu, e₀]
      exact div_pos (sub_pos.mpr hu) (sub_pos.mpr hc₀)
    · rw [ev, eg]
      exact div_neg_of_neg_of_pos (sub_neg.mpr hu) (sub_pos.mpr hc.2)
  · exact hf.ne e
  · obtain ⟨c, hc, ec⟩ := mvtF tpos hr hx'.le
    obtain ⟨d, hd, ed⟩ := mvtF hx hx' le_rfl
    have hc₀ := tpos.trans hc.1
    have hd₀ := hx.trans hd.1
    have hu : G c < 0 := by
      by_contra! h
      have h' := div_nonneg h (pow_nonneg hc₀.le 3)
      rw [ec, e] at h'
      exact h'.not_gt (div_neg_of_neg_of_pos (sub_neg.mpr hf) (sub_pos.mpr hr))
    have hv : 0 < G d := by
      apply numeratorPos _ (pow_nonneg hd₀.le 3)
      rw [ed, e']
      exact div_pos (sub_pos.mpr hf) (sub_pos.mpr hx')
    obtain ⟨v, hv', ev⟩ := mvt dG tpos.le hc.1 (hc.2.trans hx')
    obtain ⟨w, hw, ew⟩ := mvt dG hc₀.le (hc.2.trans hd.1) hd.2
    refine badSlope tpos hv'.1 (hv'.2.trans hw.1) (hw.2.trans hd.2) G₁_at ?_ ?_
    · rw [ev, eg]
      exact div_neg_of_neg_of_pos (sub_neg.mpr hu) (sub_pos.mpr hc.1)
    · rw [ew]
      exact div_pos (sub_pos.mpr (hu.trans hv)) (sub_pos.mpr (hc.2.trans hd.1))

/-- Sharp one-variable inequality for the entropy of two independent bits. -/
theorem entropySquare {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) :
    φ * x * binEntropy x ≤ binEntropy (x ^ 2) := by
  rcases hx.eq_or_lt with rfl | h
  · simp
  rcases hx'.eq_or_lt with rfl | h'
  · simp
  have e := F_nonneg h h'
  rw [F, sub_nonneg, ← mul_div_assoc, div_le_div_iff₀ h (sq_pos_of_pos h)] at e
  apply le_of_mul_le_mul_right _ h
  convert e using 1
  ring


private lemma secant {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hy : y < 1) :
    x * log (1-y) ≤ y * log (1-x) := by
  have hy₀ := hx.trans_le hxy
  have h₁ : 1-y ∈ Ioi (0:ℝ) := sub_pos.mpr hy
  have h₂ : (1:ℝ) ∈ Ioi (0:ℝ) := mem_Ioi.mpr zero_lt_one
  have h := strictConcaveOn_log_Ioi.concaveOn.2 h₁ h₂ (div_nonneg hx.le hy₀.le)
    (sub_nonneg.mpr ((div_le_one hy₀).mpr hxy)) (add_sub_cancel _ _)
  simp only [smul_eq_mul, log_one, mul_zero, add_zero] at h
  rw [show x / y * (1-y) + (1-x/y) * 1 = 1-x by field_simp; ring] at h
  rw [div_mul_eq_mul_div, div_le_iff₀ hy₀] at h
  exact h.trans_eq (mul_comm _ _)

private def line (p t : ℝ) := binEntropy t / t + binEntropy (p/t) / (p/t)

private lemma dLine {p t : ℝ} (hp : 0 < p) (ht : 0 < t) (ht' : t < 1)
    (htp : p < t) :
    HasDerivAt (line p) (log (1-t) / t^2 - log (1-p/t) / p) t := by
  have h := d_ratio (div_pos hp ht) ((div_lt_one ht).mpr htp)
  convert (d_ratio ht ht').add (h.comp (h := fun t : ℝ => p/t) t
    ((hasDerivAt_const t p).div (hasDerivAt_id' t) ht.ne')) using 1 <;> try rfl
  field_simp
  ring

private lemma midpoint {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hy : y ≤ 1) :
    binEntropy x / x + binEntropy y / y ≤ 2 * (binEntropy (√(x*y)) / √(x*y)) := by
  have hy₀ := hx.trans_le hxy
  let p := x*y
  have hp : 0 < p := mul_pos hx hy₀
  have hs : 0 < √p := sqrt_pos_of_pos hp
  have hl : x ≤ √p := (le_sqrt hx.le hp.le).mpr (by unfold p; nlinarith)
  have hu : √p ≤ y := (sqrt_le_iff).mpr ⟨hy₀.le, by unfold p; nlinarith⟩
  have h : line p x ≤ line p (√p) := by
    rcases hl.eq_or_lt with heq | hlt
    · exact le_of_eq (congrArg (line p) heq)
    apply monotoneOn_of_deriv_nonneg (convex_Icc x (√p)) _ _ _ (left_mem_Icc.mpr hl)
      (right_mem_Icc.mpr hl) hl
    · intro z hz
      have hz₀ : 0 < z := hx.trans_le hz.1
      have hc : ContinuousAt (fun t : ℝ => p/t) z := continuousAt_const.div continuousAt_id hz₀.ne'
      exact ((binEntropy_continuous.continuousAt.div continuousAt_id hz₀.ne').add
        ((binEntropy_continuous.continuousAt.comp hc).div hc (div_pos hp hz₀).ne')).continuousWithinAt
    · rw [interior_Icc]
      intro t ht
      exact (dLine hp (hx.trans ht.1) (ht.2.trans_le (hu.trans hy))
        ((mul_le_of_le_one_right hx.le hy).trans_lt ht.1)).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro t ht
      have ht₀ := hx.trans ht.1
      have htp : p < t := (mul_le_of_le_one_right hx.le hy).trans_lt ht.1
      have ht₁ := ht.2.trans_le (hu.trans hy)
      have hty : t ≤ p/t := by
        rw [le_div_iff₀ ht₀, ← sq]
        nlinarith [sq_sqrt hp.le, ht.2]
      have hs' := secant ht₀ hty ((div_lt_one ht₀).mpr htp)
      rw [(dLine hp ht₀ ht₁ htp).deriv, sub_nonneg]
      field_simp at hs' ⊢
      exact hs'
  unfold line at h
  rw [show p/x = y by unfold p; field_simp,
    show p / √p = √p from (div_eq_iff hs.ne').mpr (mul_self_sqrt hp.le).symm,
    ← two_mul] at h
  exact h

/-- The independent-bit inequality used in the sharp entropy bound. -/
theorem entropyProduct {x y : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) (hy : 0 ≤ y) (hy' : y ≤ 1) :
    φ / 2 * (x * binEntropy y + y * binEntropy x) ≤ binEntropy (x*y) := by
  wlog h : x ≤ y generalizing x y
  · rw [add_comm, mul_comm x y]
    exact this hy hy' hx hx' (le_of_not_ge h)
  rcases hx.eq_or_lt with rfl | hx₀
  · simp
  have hy₀ := hx₀.trans_le h
  have hp := mul_pos hx₀ hy₀
  have hs := sqrt_pos_of_pos hp
  have hu : √(x*y) ≤ 1 := (sqrt_le_iff).mpr ⟨zero_le_one, by nlinarith⟩
  have ht := entropySquare hs.le hu
  rw [sq_sqrt hp.le] at ht
  refine le_trans ?_ ht
  rw [mul_assoc φ, div_mul_eq_mul_div, mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ goldenRatio_pos.le
  have hm := midpoint hx₀ h hy'
  field_simp at hm ⊢
  nlinarith [congrArg (fun z : ℝ => z * binEntropy (√(x*y))) (sq_sqrt hp.le)]

end FranklEntropy
end


/-
# Binary splitting on finite families

The proofs use natural logarithms and unnormalized counts. A predicted
output cell pays the logarithmic cost of the actual cell plus the entropy
of its next binary split. Zero counts are allowed throughout.
-/
noncomputable section
open Real Finset goldenRatio
namespace FranklEntropy.Labelled

private lemma times_log {x t : ℝ} (hx : 0 ≤ x) (ht : 0 < t) :
    x * log ((x/t)⁻¹) = x * (log t - log x) := by
  obtain rfl | h := hx.eq_or_lt
  · simp
  rw [log_inv, log_div h.ne' ht.ne']
  ring

theorem splitEntropy {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (x+y) * binEntropy (x/(x+y)) = (x+y) * log (x+y) - x * log x - y * log y := by
  rcases (add_nonneg hx hy).eq_or_lt with heq | h
  · have he : x = 0 := by linarith
    have he' : y = 0 := by linarith
    simp [he, he']
  rw [binEntropy, show 1 - x/(x+y) = y/(x+y) by field_simp; ring,
    mul_add, ← mul_assoc, ← mul_assoc, mul_div_cancel₀ _ h.ne', mul_div_cancel₀ _ h.ne',
    times_log hx h, times_log hy h]
  ring

private lemma logCharge {x a t u : ℝ} (hx : 0 ≤ x) (ha : 0 ≤ a)
    (ht : 0 < t) (hu : 0 < u) (h : 0 < x → 0 < a) :
    x * log a - x * log x + x * log t - x * log u ≤ a * t / u - x := by
  obtain rfl | h₀ := hx.eq_or_lt
  · simp only [zero_mul, sub_zero, add_zero]
    positivity
  have h₁ := h h₀
  have hh := log_le_sub_one_of_pos (div_pos (mul_pos h₁ ht) (mul_pos h₀ hu))
  rw [log_div (by positivity) (by positivity), log_mul h₁.ne' ht.ne',
    log_mul h₀.ne' hu.ne'] at hh
  calc
    _ = x * (log a + log t - (log x + log u)) := by ring
    _ ≤ x * (a*t / (x*u) - 1) := mul_le_mul_of_nonneg_left hh h₀.le
    _ = _ := by field_simp

private lemma crossSplit {x y a b : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (h₁ : 0 < x → 0 < a) (h₂ : 0 < y → 0 < b) :
    x * log a + y * log b + (x+y) * binEntropy (x/(x+y)) ≤ (x+y) * log (a+b) := by
  rcases (add_nonneg hx hy).eq_or_lt with heq | h
  · have he : x = 0 := by linarith
    have he' : y = 0 := by linarith
    simp [he, he']
  have hu : 0 < a + b := by
    rcases hx.eq_or_lt with h' | h'
    · exact add_pos_of_nonneg_of_pos ha (h₂ (by linarith))
    · exact add_pos_of_pos_of_nonneg (h₁ h') hb
  have ht : a * (x+y) / (a+b) + b * (x+y) / (a+b) = x+y := by field_simp
  rw [splitEntropy hx hy]
  linarith [logCharge hx ha h hu h₁, logCharge hy hb h hu h₂]

variable {n β : Type*} [DecidableEq n]

variable (row : β → Finset n)

/-- The true bit is absence, making union of rows conjunction of bits. -/
def slice (i : n) (u : Bool) (A : Finset β) :=
  if u then A.filter fun x => i ∉ row x else A.filter fun x => i ∈ row x

def mass (A : Finset β) : ℝ := A.card

omit [DecidableEq n] in
theorem mass_nn (A : Finset β) : 0 ≤ mass A := Nat.cast_nonneg _

omit [DecidableEq n] in
theorem mass_pos {A : Finset β} : 0 < mass A ↔ A.Nonempty := by
  unfold mass
  exact Nat.cast_pos.trans card_pos

theorem slice_sum (i : n) (A : Finset β) :
    mass (slice row i true A) + mass (slice row i false A) = mass A := by
  simp only [slice, ↓reduceIte, Bool.false_eq_true, mass, ← Nat.cast_add]
  rw [add_comm, card_filter_add_card_filter_not]

theorem slice_mem {i : n} {u : Bool} {x : β} {A : Finset β}
    (hx : x ∈ slice row i u A) : x ∈ A ∧ (i ∉ row x ↔ u = true) := by
  cases u <;> simp [slice] at * <;> tauto

theorem slice_union {i : n} {A : Finset (Finset n)} {B C : Finset β}
    (h : ∀ s ∈ B, ∀ t ∈ C, row s ∪ row t ∈ A) (u v : Bool) :
    ∀ s ∈ slice row i u B, ∀ t ∈ slice row i v C, row s ∪ row t ∈ slice id i (u && v) A := by
  intro s hs t ht
  have ⟨hs', hu⟩ := slice_mem row hs
  have ⟨ht', hv⟩ := slice_mem row ht
  have hst := h s hs' t ht'
  cases u <;> cases v <;> simp [slice, hst] at * <;> tauto

def entropyLoss (i : n) (A : Finset β) :=
  mass A * binEntropy (mass (slice row i true A) / mass A)

theorem split_loss (i : n) (A : Finset β) :
    (∑ u : Bool, mass (slice row i u A) * log (mass (slice row i u A))) + entropyLoss row i A =
      mass A * log (mass A) := by
  have h := splitEntropy (mass_nn (slice row i true A)) (mass_nn (slice row i false A))
  rw [slice_sum row] at h
  rw [Fintype.sum_bool, entropyLoss, h]
  ring

theorem ratio_le (i : n) (A : Finset β) :
    mass (slice row i true A) / mass A ≤ 1 := by
  rcases (mass_nn A).eq_or_lt with h | h
  · simp [← h]
  exact (div_le_one h).mpr (by linarith [mass_nn (slice row i false A), slice_sum row i A])

theorem loss_nn (i : n) (A : Finset β) : 0 ≤ entropyLoss row i A :=
  mul_nonneg (mass_nn A) (binEntropy_nonneg (div_nonneg (mass_nn _) (mass_nn _)) (ratio_le row i A))

private lemma ratio_eq (i : n) (A : Finset β) :
    mass A * (mass (slice row i true A) / mass A) = mass (slice row i true A) := by
  rcases (mass_nn A).eq_or_lt with h | h
  · rw [← h, zero_mul]
    linarith [mass_nn (slice row i true A), mass_nn (slice row i false A), slice_sum row i A]
  exact mul_div_cancel₀ _ h.ne'


/-- A two-bit entropy lower bound feeding the family argument. -/
def ProductBound (c : ℝ) : Prop :=
  ∀ {x y : ℝ}, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
    c / 2 * (x * binEntropy y + y * binEntropy x) ≤ binEntropy (x*y)

private lemma scaledBits {c : ℝ} (hc : ProductBound c)
    (i : n) (B C : Finset β) :
    c / 2 * (mass (slice row i true B) * entropyLoss row i C +
      mass (slice row i true C) * entropyLoss row i B) ≤
      mass B * mass C * binEntropy
        (mass (slice row i true B) * mass (slice row i true C) / (mass B * mass C)) := by
  have bound := hc (div_nonneg (mass_nn _) (mass_nn _)) (ratio_le row i B)
    (div_nonneg (mass_nn _) (mass_nn _)) (ratio_le row i C)
  rw [← div_mul_div_comm]
  have he := mul_le_mul_of_nonneg_left bound (mul_nonneg (mass_nn B) (mass_nn C))
  refine le_trans (le_of_eq ?_) he
  unfold entropyLoss
  linear_combination
    -(c / 2 * (mass C * binEntropy (mass (slice row i true C) / mass C))) * ratio_eq row i B
    - (c / 2 * (mass B * binEntropy (mass (slice row i true B) / mass B))) * ratio_eq row i C

/-- Conditional entropy cost for one pair of cells of the input partition. -/
theorem cellSplit (i : n) {A : Finset (Finset n)} {B C : Finset β}
    (h : ∀ s ∈ B, ∀ t ∈ C, row s ∪ row t ∈ A) :
    (∑ u : Bool, ∑ v : Bool,
      mass (slice row i u B) * mass (slice row i v C) * log (mass (slice id i (u && v) A))) +
    mass B * mass C * binEntropy
      (mass (slice row i true B) * mass (slice row i true C) / (mass B * mass C)) ≤
    mass B * mass C * log (mass A) := by
  let w (u v : Bool) := mass (slice row i u B) * mass (slice row i v C)
  have wn (u v) : 0 ≤ w u v := mul_nonneg (mass_nn _) (mass_nn _)
  have wp (u v) (hw : 0 < w u v) : 0 < mass (slice id i (u && v) A) := by
    have hb := pos_of_mul_pos_left hw (mass_nn _)
    have hc := pos_of_mul_pos_right hw (mass_nn _)
    obtain ⟨s, hs⟩ := mass_pos.mp hb
    obtain ⟨t, ht⟩ := mass_pos.mp hc
    exact mass_pos.mpr ⟨row s ∪ row t, slice_union row h u v s hs t ht⟩
  have hw : 0 < w true false + w false true + w false false →
      0 < mass (slice id i false A) := by
    intro hw
    by_cases h₁ : 0 < w true false
    · exact wp true false h₁
    by_cases h₂ : 0 < w false true
    · exact wp false true h₂
    exact wp false false (by linarith)
  have he : w true true + (w true false + w false true + w false false) =
      mass B * mass C := by
    calc
      _ = (mass (slice row i true B) + mass (slice row i false B)) *
        (mass (slice row i true C) + mass (slice row i false C)) := by unfold w; ring
      _ = _ := by rw [slice_sum, slice_sum]
  have hcross := crossSplit (wn true true)
    (add_nonneg (add_nonneg (wn true false) (wn false true)) (wn false false))
    (mass_nn (slice id i true A)) (mass_nn (slice id i false A)) (wp true true) hw
  rw [he, slice_sum] at hcross
  simp only [Fintype.sum_bool, Bool.true_and, Bool.false_and]
  unfold w at hcross
  linarith

theorem cellGrowth {c : ℝ} (hc : ProductBound c) (i : n) {A : Finset (Finset n)} {B C : Finset β}
    (h : ∀ s ∈ B, ∀ t ∈ C, row s ∪ row t ∈ A) :
    (∑ u : Bool, ∑ v : Bool,
      mass (slice row i u B) * mass (slice row i v C) * log (mass (slice id i (u && v) A))) +
    c / 2 * (mass (slice row i true B) * entropyLoss row i C +
      mass (slice row i true C) * entropyLoss row i B) ≤ mass B * mass C * log (mass A) :=
  (add_le_add_right (scaledBits row hc i B C) _).trans (cellSplit row i h)

end FranklEntropy.Labelled
end


/-
# Growth of the union set via the entropy of independent bits

We prove a quantitative form of the Gilmer–Sawin–Boppana independent-sampling
bound. No closure assumption is imposed on the input. We write the chain rule
as induction on a finite set of coordinates and split a partition of the
input by the next coordinate. The argument works for arbitrary ambient types.
-/
noncomputable section
open Real Finset goldenRatio
namespace FranklEntropy
namespace Labelled

variable {n β : Type*} [DecidableEq n] {R : Type}
variable (row : β → Finset n)

private abbrev Rows (n : Type*) := Finset (Finset n)

omit [DecidableEq n] in
private def cost (I : Finset R) (A : R → R → Rows n) (B : R → Finset β) : ℝ :=
  ∑ r ∈ I, ∑ s ∈ I, mass (B r) * mass (B s) * log (mass (A r s))

private def duplicates (B : Finset β) :=
  ∑ x ∈ B, log (mass (B.filter fun y => row x = row y))

private lemma duplicate_split (B : Finset β) (i : n) :
    (∑ u : Bool, duplicates row (slice row i u B)) = duplicates row B := by
  unfold duplicates
  have hf (u) (x) (hx : x ∈ slice row i u B) :
      ((slice row i u B).filter fun y => row x = row y) =
      (B.filter fun y => row x = row y) := by
    ext y
    by_cases he : row x = row y
    · cases u <;> simp [slice, he] at *
      all_goals tauto
    · simp [he]
  calc
    _ = ∑ u : Bool, ∑ x ∈ slice row i u B, log (mass (B.filter fun y => row x = row y)) := by
      exact sum_congr rfl (fun u _ => sum_congr rfl (fun x hx => by rw [hf u x hx]))
    _ = _ := by
      rw [Fintype.sum_bool, add_comm]
      exact sum_filter_add_sum_filter_not _ (fun x => i ∈ row x) _

private def info (I : Finset R) (B : R → Finset β) : ℝ :=
  ∑ r ∈ I, (mass (B r) * log (mass (B r)) - duplicates row (B r))

private def branches (i : n) (B : R → Finset β) (r : R × Bool) :=
  slice row i r.2 (B r.1)

private def targets (i : n) (A : R → R → Rows n) (r s : R × Bool) :=
  slice id i (r.2 && s.2) (A r.1 s.1)

private lemma commute (i j : n) (u : Bool) (B : Finset β) :
    slice row j true (slice row i u B) = slice row i u (slice row j true B) := by
  cases u <;> ext <;> simp [slice] <;> tauto

private lemma total_omit (I : Finset R) (B : R → Finset β) (i j : n) :
    (∑ r ∈ I ×ˢ (univ : Finset Bool), mass (slice row j true (branches row i B r))) =
    ∑ r ∈ I, mass (slice row j true (B r)) := by
  rw [sum_product]
  apply sum_congr rfl
  intro r _
  simp only [branches, Fintype.sum_bool, commute row i j, slice_sum]

private lemma total_loss (I : Finset R) (B : R → Finset β) (i : n) :
    info row (I ×ˢ univ) (branches row i B) + (∑ r ∈ I, entropyLoss row i (B r)) = info row I B := by
  unfold info
  rw [sum_product, ← sum_add_distrib]
  simp only [branches]
  apply sum_congr rfl
  intro r _
  rw [sum_sub_distrib, duplicate_split]
  linarith [split_loss row i (B r)]

omit [DecidableEq n] in
private lemma exchange (I : Finset R) (f g : R → ℝ) (c : ℝ) :
    (∑ r ∈ I, ∑ s ∈ I, c / 2 * (f r * g s + f s * g r)) =
    c * (∑ r ∈ I, f r) * (∑ r ∈ I, g r) := by
  simp only [← mul_sum, sum_add_distrib, ← sum_mul]
  ring

private lemma budget (I : Finset R) (A : R → R → Rows n) (B : R → Finset β)
    (h : ∀ r ∈ I, ∀ s ∈ I, ∀ x ∈ B r, ∀ y ∈ B s, row x ∪ row y ∈ A r s)
    {c d : ℝ} (hc : ProductBound c) (hnn : 0 ≤ c) (i : n)
    (hf : d ≤ ∑ r ∈ I, mass (slice row i true (B r))) :
    cost (I ×ˢ univ) (targets i A) (branches row i B) +
      c * d * (∑ r ∈ I, entropyLoss row i (B r)) ≤ cost I A B := by
  have ht : 0 ≤ ∑ r ∈ I, entropyLoss row i (B r) := sum_nonneg (fun _ _ => loss_nn row _ _)
  refine le_trans (add_le_add_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hf hnn) ht) _) ?_
  rw [← exchange I (fun r => mass (slice row i true (B r))) (fun r => entropyLoss row i (B r)) c]
  unfold cost
  rw [sum_product, ← sum_add_distrib]
  apply sum_le_sum
  intro r hr
  simp only [sum_product]
  rw [sum_comm (s := univ) (t := I), ← sum_add_distrib]
  simp only [branches, targets]
  apply sum_le_sum
  intro s hs
  exact cellGrowth row hc i (h r hr s hs)

private def separates (S : Finset n) (B : Finset β) :=
  ∀ x ∈ B, ∀ y ∈ B, (∀ i ∈ S, i ∈ row x ↔ i ∈ row y) → row x = row y

private lemma branch_separates {i : n} {S : Finset n} {B : Finset β} (u : Bool)
    (h : separates row (insert i S) B) : separates row S (slice row i u B) := by
  intro x hx y hy he
  have ⟨hx',h₁⟩ := slice_mem row hx
  have ⟨hy',h₂⟩ := slice_mem row hy
  apply h _ hx' _ hy'
  intro j hj
  rcases mem_insert.mp hj with rfl | hh
  · tauto
  exact he j hh

private lemma empty_info (I : Finset R) (B : R → Finset β)
    (h : ∀ r ∈ I, separates row ∅ (B r)) : info row I B = 0 := by
  apply sum_eq_zero
  intro r hr
  have hh : duplicates row (B r) = mass (B r) * log (mass (B r)) := by
    calc
      _ = ∑ _ ∈ B r, log (mass (B r)) := by
        apply sum_congr rfl
        intro x hx
        have he : ((B r).filter fun y => row x = row y) = B r :=
          filter_eq_self.mpr (fun y hy => h r hr x hx y hy (by simp))
        rw [he]
      _ = _ := by rw [sum_const, nsmul_eq_mul]; rfl
  exact sub_eq_zero.mpr hh.symm

omit [DecidableEq n] in
private lemma cost_nn (I : Finset R) (A : R → R → Rows n) (B : R → Finset β) :
    0 ≤ cost I A B := by
  apply sum_nonneg
  intro r _
  apply sum_nonneg
  intro s _
  apply mul_nonneg (mul_nonneg (mass_nn _) (mass_nn _))
  by_cases he : (A r s).card = 0
  · simp [mass, he]
  exact log_nonneg (by unfold mass; exact_mod_cast Nat.one_le_iff_ne_zero.mpr he)

private theorem partition_bound {c d : ℝ} (hc : ProductBound c) (hnn : 0 ≤ c)
    (S : Finset n) (I : Finset R) (A : R → R → Rows n) (B : R → Finset β)
    (h : ∀ r ∈ I, ∀ s ∈ I, ∀ x ∈ B r, ∀ y ∈ B s, row x ∪ row y ∈ A r s)
    (hsep : ∀ r ∈ I, separates row S (B r))
    (hf : ∀ i ∈ S, d ≤ ∑ r ∈ I, mass (slice row i true (B r))) :
    c * d * info row I B ≤ cost I A B := by
  induction S using Finset.induction_on generalizing R with
  | empty =>
    rw [empty_info row I B hsep, mul_zero]
    exact cost_nn I A B
  | @insert i S _ ih =>
    have hh := ih (I ×ˢ univ) (targets i A) (branches row i B)
    have h' : ∀ r ∈ I ×ˢ univ, ∀ s ∈ I ×ˢ univ, ∀ x ∈ branches row i B r,
        ∀ y ∈ branches row i B s, row x ∪ row y ∈ targets i A r s := by
      intro r hr s hs
      exact slice_union row (h _ (mem_product.mp hr).1 _ (mem_product.mp hs).1) _ _
    have hs : ∀ r ∈ I ×ˢ univ, separates row S (branches row i B r) :=
      fun _ hr => branch_separates row _ (hsep _ (mem_product.mp hr).1)
    have hm : ∀ j ∈ S, d ≤ ∑ r ∈ I ×ˢ univ, mass (slice row j true (branches row i B r)) := by
      intro j hj
      rw [total_omit]
      exact hf j (mem_insert_of_mem hj)
    rw [← total_loss row I B i, mul_add]
    exact (add_le_add_left (hh h' hs hm) _).trans (budget row I A B h hc hnn i (hf i (mem_insert_self ..)))


end Labelled

open Labelled
variable {n β : Type*} [DecidableEq n]

/-- Entropy growth for a sample with arbitrary finite multiplicities. -/
theorem weightedGrowth (A : Finset (Finset n)) (I : Finset β) (row : β → Finset n)
    (h : ∀ i ∈ I, ∀ j ∈ I, row i ∪ row j ∈ A) (hne : I.Nonempty) (p : ℝ)
    (hf : ∀ x : n, ((I.filter fun i => x ∈ row i).card : ℝ) ≤ p * I.card) :
    (1-p) * φ * ((I.card : ℝ) * log I.card -
      (∑ i ∈ I, log ((I.filter fun j => row i = row j).card))) ≤ I.card * log A.card := by
  let S := I.biUnion row
  have hsep : separates row S I := by
    intro x hx y hy he
    ext i
    exact ⟨fun hi => (he i (mem_biUnion.mpr ⟨x, hx, hi⟩)).mp hi,
      fun hi => (he i (mem_biUnion.mpr ⟨y, hy, hi⟩)).mpr hi⟩
  have hd (i : n) : (1-p) * mass I ≤ mass (slice row i true I) := by
    have hg : mass (slice row i false I) ≤ p * mass I := hf i
    linarith [slice_sum row i I]
  have hw := partition_bound row (d := (1-p) * mass I) entropyProduct goldenRatio_pos.le S
    ({()} : Finset Unit) (fun _ _ => A) (fun _ => I)
    (fun _ _ _ _ => h) (fun _ _ => hsep) (fun i _ => by simpa using hd i)
  simp only [info, cost, sum_singleton] at hw
  have hm := mass_pos.mpr hne
  change (1-p) * φ * (mass I * log (mass I) - duplicates row I) ≤ mass I * log (mass A)
  apply le_of_mul_le_mul_left _ hm
  convert hw using 1 <;> try rfl
  all_goals ring

end FranklEntropy
end

/-
# Ordinary finite families

Specialize the counting result to the uniform law on a family. The classical
golden-ratio frequency bound follows, with strictness by irrationality.
-/
open Real Finset goldenRatio UnionClosed
namespace FranklEntropy

variable {n : Type*} [DecidableEq n]

/-- Unions of pairs from a low-frequency family occupy many distinct rows. -/
theorem unionGrowth (A B : Finset (Finset n))
    (h : ∀ s ∈ B, ∀ t ∈ B, s ∪ t ∈ A) (hne : B.Nonempty) (p : ℝ)
    (hf : ∀ i : n, ((B.filter fun s => i ∈ s).card : ℝ) ≤ p * B.card) :
    (1-p) * φ * log B.card ≤ log A.card := by
  have hw := weightedGrowth A B id h hne p hf
  have he : (∑ i ∈ B, log ((B.filter fun j => id i = id j).card)) = 0 := by
    apply sum_eq_zero
    intro i hi
    have hh : (B.filter fun j => id i = id j) = {i} := by
      ext j
      simp only [mem_filter, id_eq, mem_singleton]
      grind
    rw [hh]
    simp
  rw [he, sub_zero] at hw
  have hm : 0 < (B.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr hne)
  apply le_of_mul_le_mul_left _ hm
  convert hw using 1 <;> try rfl
  all_goals ring

/-- The independent-sampling threshold for a nontrivial family. -/
theorem frequencyBound (A : Finset (Finset n)) (hsize : 1 < A.card)
    (h : IsUnionClosed A) :
    ∃ i : n, (2 - φ) * A.card < ((A.filter fun s => i ∈ s).card : ℝ) := by
  let T := A.biUnion id
  have hT : T.Nonempty := by
    by_contra hT
    apply hsize.not_ge
    apply card_le_one.mpr
    intro s hs t ht
    ext i
    exact ⟨fun hi => (hT ⟨i, mem_biUnion.mpr ⟨s, hs, hi⟩⟩).elim,
      fun hi => (hT ⟨i, mem_biUnion.mpr ⟨t, ht, hi⟩⟩).elim⟩
  let deg (i : n) := (A.filter fun s => i ∈ s).card
  obtain ⟨i, _, hmax⟩ := exists_max_image T deg hT
  have ha : (1 : ℝ) < A.card := by exact_mod_cast hsize
  have ha' : (0 : ℝ) < A.card := zero_lt_one.trans ha
  let p := (deg i : ℝ) / A.card
  have he : p * A.card = deg i := div_mul_cancel₀ _ ha'.ne'
  have hf (j : n) : (deg j : ℝ) ≤ p * A.card := by
    rw [he]
    by_cases hj : j ∈ T
    · exact_mod_cast hmax j hj
    have eq : A.filter (fun s => j ∈ s) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro s hs
      obtain ⟨hs, hjs⟩ := mem_filter.mp hs
      exact hj (mem_biUnion.mpr ⟨s, hs, hjs⟩)
    simp [deg, eq]
  have hg := unionGrowth A A h (card_pos.mp (by omega)) p hf
  have hb : (1-p) * φ ≤ 1 := by
    exact le_of_mul_le_mul_right (hg.trans_eq (one_mul _).symm) (log_pos ha)
  have hp : 2 - φ ≤ p := by
    apply le_of_mul_le_mul_right _ goldenRatio_pos
    nlinarith [goldenRatio_sq]
  refine ⟨i, lt_of_le_of_ne ((mul_le_mul_of_nonneg_right hp ha'.le).trans_eq he) ?_⟩
  intro heq
  have hn := goldenRatio_irrational.ne_rational (2 * (A.card : ℤ) - deg i) A.card
  push_cast at hn
  apply hn
  rw [eq_div_iff ha'.ne']
  linarith

end FranklEntropy
/- Structural reduction on deleting canonical rows. -/
namespace FranklTrace
open Finset UnionClosed
variable {n : Type*} [DecidableEq n] {A : Finset (Finset n)} {U : Finset n}
def support (A : Finset (Finset n)) := A.biUnion id

def Separates (A : Finset (Finset n)) : Prop :=
  ∀ i ∈ support A, ∀ j ∈ support A, i ≠ j → A.filter (i ∈ ·) ≠ A.filter (j ∈ ·)

def degree (A : Finset (Finset n)) (i : n) := (A.filter (i ∈ ·)).card

lemma support_mem (uc : IsUnionClosed A) (he : ∅ ∈ A)
    {B : Finset (Finset n)} (h : B ⊆ A) : support B ∈ A := by
  unfold support
  induction B using Finset.induction_on with
  | empty => simpa
  | @insert s B hs ih =>
    rw [Finset.biUnion_insert]
    exact uc _ (h (mem_insert_self _ _)) _ (ih (Subset.trans (subset_insert _ _) h))

def floorRow (A : Finset (Finset n)) (x : n) := support (A.filter (x ∉ ·))

lemma missed (x : n) : x ∉ floorRow A x := by
  intro hx
  obtain ⟨s,hs,h⟩ := mem_biUnion.mp hx
  exact (mem_filter.mp hs).2 h

lemma floor_le {s : Finset n} (hs : s ∈ A) {x : n} (h : x ∉ s) : s ⊆ floorRow A x :=
  fun _ hi ↦ mem_biUnion.mpr ⟨s,mem_filter.mpr ⟨hs,h⟩,hi⟩

lemma Separates.inj (sp : Separates A) : Set.InjOn (floorRow A) (↑(support A)) := by
    intro x hx y hy hxy
    by_contra hn
    apply sp x hx y hy hn
    ext s
    simp only [mem_filter]
    constructor
    · rintro ⟨hs,hx⟩
      refine ⟨hs,?_⟩
      by_contra ns
      have xmem := floor_le hs ns hx
      rw [← hxy] at xmem
      exact missed _ xmem
    · rintro ⟨hs,hy⟩
      refine ⟨hs,?_⟩
      by_contra ns
      have ymem := floor_le hs ns hy
      rw [hxy] at ymem
      exact missed _ ymem


/-- The canonical maximal row missing each point, plus the top row. -/
def canonical (A : Finset (Finset n)) :=
  insert (support A) ((support A).image (floorRow A))

def remainder (A : Finset (Finset n)) := A \ canonical A

lemma canonical_subset (uc : IsUnionClosed A) (he : ∅ ∈ A) : canonical A ⊆ A := by
  intro s hs
  rcases mem_insert.mp hs with rfl|hs
  · exact support_mem uc he Subset.rfl
  obtain ⟨x,_,rfl⟩ := mem_image.mp hs
  exact support_mem uc he (filter_subset _ _)

lemma top_fresh : support A ∉ (support A).image (floorRow A) := by
  intro hmem
  obtain ⟨x,hx,hx'⟩ := mem_image.mp hmem
  apply missed (A:=A) x
  rwa [hx']

lemma canonical_card (sp : Separates A) : (canonical A).card = (support A).card + 1 := by
  rw [canonical,card_insert_of_notMem top_fresh,card_image_of_injOn sp.inj]

lemma remainder_card (uc : IsUnionClosed A) (he : ∅ ∈ A) (sp : Separates A) :
    (remainder A).card + ((support A).card+1) = A.card := by
  rw [← canonical_card sp]
  exact card_sdiff_add_card_eq_card (canonical_subset uc he)

lemma remainder_degree (uc : IsUnionClosed A) (he : ∅ ∈ A) (x : n) :
    degree (remainder A) x + degree (canonical A) x = degree A x := by
  have e : (remainder A).filter (x ∈ ·) = A.filter (x ∈ ·) \ (canonical A).filter (x ∈ ·) := by
    ext s
    simp only [mem_filter,remainder,mem_sdiff]
    tauto
  unfold degree
  rw [e]
  exact card_sdiff_add_card_eq_card (filter_subset_filter _ (canonical_subset uc he))

/-- Every column is contained in an inclusion-maximal column. -/
lemma Separates.maxCol (sp : Separates A) {i : n} (hi : i ∈ support A) :
    ∃ y ∈ support A, A.filter (i ∈ ·) ⊆ A.filter (y ∈ ·) ∧
      ∀ x ∈ support A, x ≠ y → y ∈ floorRow A x := by
  let D := (support A).filter fun x ↦ A.filter (i ∈ ·) ⊆ A.filter (x ∈ ·)
  have di : i ∈ D := mem_filter.mpr ⟨hi,Subset.rfl⟩
  obtain ⟨y,hy,hm⟩ := exists_max_image D (degree A) ⟨i,di⟩
  obtain ⟨hy,le⟩ := mem_filter.mp hy
  refine ⟨y,hy,le,?_⟩
  intro x hx hn
  by_contra hh
  have sub : A.filter (y ∈ ·) ⊆ A.filter (x ∈ ·) := by
    intro s hs
    obtain ⟨ha,hs⟩ := mem_filter.mp hs
    refine mem_filter.mpr ⟨ha,?_⟩
    by_contra nx
    exact hh (floor_le ha nx hs)
  have lt : degree A y < degree A x := by
    exact card_lt_card ⟨sub,fun h ↦ sp _ hy _ hx hn.symm (Subset.antisymm sub h)⟩
  exact lt.not_ge (hm _ (mem_filter.mpr ⟨hx,le.trans sub⟩))

/-- Every residual frequency loses the whole support size relative to a
suitable larger original column. -/
theorem Separates.peel (sp : Separates A) (uc : IsUnionClosed A) (he : ∅ ∈ A)
    {i : n} (hi : i ∈ support A) :
    ∃ y ∈ support A, degree (remainder A) i + (support A).card ≤ degree A y := by
  obtain ⟨y,hy,le,hdom⟩ := sp.maxCol hi
  have ss : (canonical A).erase (floorRow A y) ⊆ (canonical A).filter (y ∈ ·) := by
    intro s hs
    obtain ⟨hne,hs⟩ := mem_erase.mp hs
    refine mem_filter.mpr ⟨hs,?_⟩
    rcases mem_insert.mp hs with rfl|hs
    · exact hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hs
    exact hdom _ hx (fun e ↦ hne (congrArg (floorRow A) e))
  have hf : floorRow A y ∈ canonical A :=
    mem_insert_of_mem (mem_image_of_mem _ hy)
  have lb : (support A).card ≤ degree (canonical A) y := by
    have h := card_le_card ss
    rwa [card_erase_of_mem hf,canonical_card sp,Nat.add_sub_cancel] at h
  have ub : degree (remainder A) i ≤ degree (remainder A) y := by
    apply card_le_card
    intro s hs
    obtain ⟨ha,hi⟩ := mem_filter.mp hs
    exact mem_filter.mpr ⟨ha,(mem_filter.mp (le (mem_filter.mpr ⟨(mem_sdiff.mp ha).1,hi⟩))).2⟩
  exact ⟨y,hy,(Nat.add_le_add ub lb).trans_eq (remainder_degree uc he y)⟩

def Rare (A : Finset (Finset n)) : Prop := ∀ i : n, 2 * degree A i < A.card

theorem peel_bound (sp : Separates A) (uc : IsUnionClosed A) (he : ∅ ∈ A)
    (hr : Rare A) (hne : (support A).Nonempty) :
    ∀ i : n, 2 * (degree (remainder A) i + (support A).card) < A.card := by
  intro i
  by_cases hi : i ∈ support A
  · obtain ⟨y,_,le⟩ := sp.peel uc he hi
    exact lt_of_le_of_lt (Nat.mul_le_mul_left _ le) (hr y)
  obtain ⟨j,hj⟩ := hne
  obtain ⟨y,_,le⟩ := sp.peel uc he hj
  have hz : degree (remainder A) i = 0 := by
    apply card_eq_zero.mpr
    refine eq_empty_of_forall_notMem ?_
    intro s hs
    obtain ⟨ha,his⟩ := mem_filter.mp hs
    exact hi (mem_biUnion.mpr ⟨s,(mem_sdiff.mp ha).1,his⟩)
  have h := hr y
  omega

lemma remainder_nonempty (sp : Separates A) (uc : IsUnionClosed A) (he : ∅ ∈ A)
    (hr : Rare A) (hne : (support A).Nonempty) :
    (remainder A).Nonempty := by
  have hn := card_pos.mpr hne
  obtain ⟨x,hx⟩ := hne
  have hf := peel_bound sp uc he hr ⟨x,hx⟩ x
  have hc := remainder_card uc he sp
  apply card_pos.mp
  omega

/-- A union growth estimate, in a form that can be supplied independently. -/
def UnionGrowth (n : Type*) [DecidableEq n] (c : ℝ) : Prop :=
  ∀ (A B : Finset (Finset n)), (∀ s ∈ B, ∀ t ∈ B, s ∪ t ∈ A) → B.Nonempty →
    ∀ p : ℝ, (∀ i : n, ((B.filter fun s ↦ i ∈ s).card : ℝ) ≤ p * B.card) →
       (1 - p) * c * Real.log B.card ≤ Real.log A.card

/-- Apply union growth to the rows left over after deleting the canonical
rows. The logarithmic loss is bounded by log 3, independently of A. -/
theorem peeled_growth {c : ℝ} (growth : UnionGrowth n c) (sp : Separates A)
    (uc : IsUnionClosed A) (he : ∅ ∈ A) (hr : Rare A) (hne : (support A).Nonempty) :
    ((A.card : ℝ) - 1) * c * Real.log (remainder A).card ≤
      2 * (remainder A).card * Real.log A.card := by
  let B := remainder A
  have hb : B.Nonempty := remainder_nonempty sp uc he hr hne
  have bpos : (0:ℝ) < B.card := by exact_mod_cast card_pos.mpr hb
  have hB : B ⊆ A := sdiff_subset
  have hc : (B.card : ℝ) + ((support A).card + 1) = A.card := by
    exact_mod_cast remainder_card uc he sp
  let p : ℝ := 1 - ((A.card : ℝ)-1)/(2*B.card)
  have hd : ∀ i, (degree B i : ℝ) ≤ p * B.card := by
    intro i
    have hf : (2:ℝ) * (degree B i + (support A).card) + 1 ≤ A.card := by
      exact_mod_cast Nat.succ_le_of_lt (peel_bound sp uc he hr hne i)
    dsimp [p]
    field_simp
    nlinarith only [hc,hf,bpos]
  have gr := growth A B (fun _ hs _ ht ↦ uc _ (hB hs) _ (hB ht)) hb p hd
  change ((A.card : ℝ) - 1) * c * Real.log B.card ≤ 2 * B.card * Real.log A.card
  have mult := mul_le_mul_of_nonneg_left gr (show (0:ℝ) ≤ 2 * B.card by positivity)
  rw [show (2:ℝ) * B.card * ((1-p) * c * Real.log B.card) =
      ((A.card:ℝ)-1) * c * Real.log B.card by dsimp [p]; field_simp; ring] at mult
  exact mult

theorem support_fraction {c : ℝ} (hc : 0 ≤ c) (growth : UnionGrowth n c) (sp : Separates A)
    (uc : IsUnionClosed A) (he : ∅ ∈ A) (hr : Rare A) (hne : (support A).Nonempty) :
    ((support A).card : ℝ) / (A.card - 1 : ℝ) ≤
      1 - c/2 + c/2 * Real.log 3 / Real.log A.card := by
  have hB := remainder_nonempty sp uc he hr hne
  have hb := card_pos.mpr hB
  have hcard := remainder_card uc he sp
  obtain ⟨i,hi⟩ := hne
  have hs := peel_bound sp uc he hr ⟨i,hi⟩ i
  have hm : (1:ℝ) < A.card := by exact_mod_cast (show 1 < A.card by omega)
  have hb' : (0:ℝ) < (remainder A).card := by exact_mod_cast hb
  have lmp := Real.log_pos hm
  have hn : (0:ℝ) < A.card - 1 := by linarith
  have htr : (A.card : ℝ) ≤ 3 * (remainder A).card := by
    exact_mod_cast (show A.card ≤ 3 * (remainder A).card by omega)
  have hlog := Real.log_le_log (zero_lt_one.trans hm) htr
  rw [Real.log_mul (by norm_num : (3:ℝ) ≠ 0) hb'.ne'] at hlog
  have hl := mul_le_mul_of_nonneg_left hlog (mul_nonneg hn.le hc)
  have h := peeled_growth growth sp uc he hr ⟨i,hi⟩
  have heq : (((remainder A).card : ℝ) + ((support A).card + 1)) = A.card := by
    exact_mod_cast hcard
  field_simp
  nlinarith only [h,hl,congrArg (fun x : ℝ ↦ x * Real.log A.card) heq]

def columns (A : Finset (Finset n)) :=
  (support A).image fun i ↦ A.filter (i ∈ ·)

/-- Project onto one representative of each nonzero column. The projection
preserves all rows, and each projected degree is bounded by its old degree. -/
theorem separating_quotient (uc : IsUnionClosed A) (he : ∅ ∈ A)
    (hr : Rare A) (hne : (support A).Nonempty) :
    ∃ B : Finset (Finset n), IsUnionClosed B ∧ ∅ ∈ B ∧ Rare B ∧ Separates B ∧
       B.card = A.card ∧ (support B).Nonempty ∧ (support B).card = (columns A).card := by
  obtain ⟨i,hi⟩ := hne
  let _ : Nonempty n := ⟨i⟩
  let col := fun j : n ↦ A.filter (j ∈ ·)
  let pick := fun c : Finset (Finset n) ↦ Classical.epsilon fun x ↦ x ∈ support A ∧ col x = c
  have hpick : ∀ c ∈ columns A, pick c ∈ support A ∧ col (pick c) = c := by
    intro c hc
    exact Classical.epsilon_spec (mem_image.mp hc)
  let T := (columns A).image pick
  let proj := fun s : Finset n ↦ s ∩ T
  let B := A.image proj
  have pickin : ∀ x ∈ support A, pick (col x) ∈ T := by
    intro x hx
    exact mem_image_of_mem pick (mem_image_of_mem _ hx)
  have lift : ∀ s ∈ A, ∀ t ∈ A, proj s = proj t → s ⊆ t := by
    intro s hs t ht e x hx
    have xs : x ∈ support A := mem_biUnion.mpr ⟨s,hs,hx⟩
    have ce := (hpick (col x) (mem_image_of_mem _ xs)).2
    have sm : s ∈ col (pick (col x)) := ce.symm ▸ (show s ∈ col x from mem_filter.mpr ⟨hs,hx⟩)
    have st : pick (col x) ∈ proj t := by
      rw [← e]
      exact mem_inter.mpr ⟨(mem_filter.mp sm).2,pickin x xs⟩
    have tm : t ∈ col (pick (col x)) := mem_filter.mpr ⟨ht,(mem_inter.mp st).1⟩
    rw [ce] at tm
    exact (mem_filter.mp tm).2
  have inj : Set.InjOn proj ↑A := fun _ hs _ ht e ↦
    Subset.antisymm (lift _ hs _ ht e) (lift _ ht _ hs e.symm)
  have cb : B.card = A.card := card_image_of_injOn inj
  have st : support B = T := by
    ext j
    constructor
    · intro hj
      obtain ⟨s,hs,h⟩ := mem_biUnion.mp hj
      obtain ⟨s,_,rfl⟩ := mem_image.mp hs
      exact (mem_inter.mp h).2
    · intro hj
      obtain ⟨c,hc,rfl⟩ := mem_image.mp hj
      obtain ⟨s,hs,h⟩ := mem_biUnion.mp (hpick c hc).1
      exact mem_biUnion.mpr ⟨proj s,mem_image_of_mem _ hs,mem_inter.mpr ⟨h,hj⟩⟩
  refine ⟨B,?_,?_,?_,?_,cb,?_,?_⟩
  · intro s hs t ht
    obtain ⟨s,hsA,rfl⟩ := mem_image.mp hs
    obtain ⟨t,htA,rfl⟩ := mem_image.mp ht
    exact mem_image.mpr ⟨s∪t,uc _ hsA _ htA,union_inter_distrib_right _ _ _⟩
  · exact mem_image.mpr ⟨∅,he,empty_inter _⟩
  · intro j
    have dd : degree B j ≤ degree A j := by
      refine le_trans (card_le_card (t := (col j).image proj) ?_) card_image_le
      intro s hs
      obtain ⟨ha,hj⟩ := mem_filter.mp hs
      obtain ⟨s,hsA,rfl⟩ := mem_image.mp ha
      exact mem_image_of_mem _ (mem_filter.mpr ⟨hsA,(mem_inter.mp hj).1⟩)
    rw [cb]
    exact lt_of_le_of_lt (Nat.mul_le_mul_left _ dd) (hr j)
  · intro x hx y hy hn eq
    rw [st] at hx hy
    have le : ∀ a ∈ T, ∀ b, B.filter (a ∈ ·) = B.filter (b ∈ ·) → col a ⊆ col b := by
      intro a ha b e s hs
      obtain ⟨hs,hsa⟩ := mem_filter.mp hs
      have h : proj s ∈ B.filter (b ∈ ·) := by
        rw [← e]
        exact mem_filter.mpr ⟨mem_image_of_mem _ hs,mem_inter.mpr ⟨hsa,ha⟩⟩
      exact mem_filter.mpr ⟨hs,(mem_inter.mp (mem_filter.mp h).2).1⟩
    have cxy := Subset.antisymm (le _ hx _ eq) (le _ hy _ eq.symm)
    obtain ⟨c,hc,rfl⟩ := mem_image.mp hx
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hy
    rw [(hpick c hc).2,(hpick d hd).2] at cxy
    exact hn (congrArg pick cxy)
  · rw [st]
    exact ⟨_,pickin _ hi⟩
  · rw [st]
    exact card_image_of_injOn fun c hc d hd e ↦
      (hpick _ hc).2.symm.trans ((congrArg col e).trans (hpick _ hd).2)

/-- Any strict counterexample provides a separating one with the empty row.
The number of rows of the result is exactly that of the original after
adjoining the empty row. -/
theorem reduce [Nonempty n] (uc : IsUnionClosed A) (hA : A ≠ {∅})
    (bad : ¬ ∃ i : n, (1 / 2 : ℚ) * #A ≤ #{x ∈ A | i ∈ x}) :
    ∃ B : Finset (Finset n), IsUnionClosed B ∧ ∅ ∈ B ∧ Rare B ∧ Separates B ∧
       B.card = (insert ∅ A).card ∧ (support B).Nonempty ∧
       (support B).card = (columns (insert ∅ A)).card := by
  push Not at bad
  have rare : Rare A := by
    intro i
    have h : 2 * ((A.filter (i ∈ ·)).card : ℚ) < A.card := by linarith [bad i]
    exact_mod_cast h
  refine separating_quotient ?_ (mem_insert_self _ _) ?_ ?_
  · intro s hs t ht
    rcases mem_insert.mp hs with rfl|hs
    · simpa using ht
    rcases mem_insert.mp ht with rfl|ht
    · simp [hs]
    exact mem_insert_of_mem (uc _ hs _ ht)
  · intro i
    have eq : degree (insert ∅ A) i = degree A i := by
      unfold degree
      rw [filter_insert]
      simp
    rw [eq]
    exact lt_of_lt_of_le (rare i) (card_le_card (subset_insert _ _))
  · by_contra emp
    have sub : A ⊆ {∅} := by
      intro s hs
      apply mem_singleton.mpr
      refine eq_empty_of_forall_notMem ?_
      exact fun i hi ↦ emp ⟨i,mem_biUnion.mpr ⟨s,mem_insert_of_mem hs,hi⟩⟩
    have none : A = ∅ := by
      refine eq_empty_of_forall_notMem ?_
      intro s hs
      have : s = ∅ := mem_singleton.mp (sub hs)
      subst s
      exact hA (Subset.antisymm sub (singleton_subset_iff.mpr hs))
    obtain ⟨i⟩ := ‹Nonempty n›
    have h := rare i
    simp [none] at h

end FranklTrace
/- Exact quantitative criteria for arbitrary union-closed families. -/
namespace FranklTrace
open Finset UnionClosed Real
variable {n : Type*} [DecidableEq n] {A : Finset (Finset n)}

lemma no_pair (uc : IsUnionClosed A) (hr : Rare A) (x y : n) : ({x,y} : Finset n) ∉ A := by
  intro pair
  let X := A.filter (x ∈ ·)
  let Y := A.filter (y ∈ ·)
  have count : (A \ (X ∪ Y)).card ≤ (X ∩ Y).card := by
    apply card_le_card_of_injOn (fun s ↦ s ∪ {x,y})
    · intro s hs
      have g := uc _ (mem_sdiff.mp hs).1 _ pair
      exact mem_inter.mpr ⟨mem_filter.mpr ⟨g,by simp⟩,mem_filter.mpr ⟨g,by simp⟩⟩
    intro s hs t ht e
    have absent : ∀ r ∈ A \ (X ∪ Y), x ∉ r ∧ y ∉ r := by
      intro r h
      obtain ⟨ha,hn⟩ := mem_sdiff.mp h
      exact ⟨fun z ↦ hn (mem_union_left _ (mem_filter.mpr ⟨ha,z⟩)),
        fun z ↦ hn (mem_union_right _ (mem_filter.mpr ⟨ha,z⟩))⟩
    ext z
    by_cases zx : z = x
    · subst z
      simp [(absent _ hs).1,(absent _ ht).1]
    by_cases zy : z = y
    · subst z
      simp [(absent _ hs).2,(absent _ ht).2]
    change s ∪ ({x,y}:Finset n) = t ∪ {x,y} at e
    simpa [zx,zy] using (show z ∈ s ∪ ({x,y}:Finset n) ↔ z ∈ t ∪ {x,y} by rw [e])
  have eq := card_sdiff_add_card_eq_card
    (show X ∪ Y ⊆ A from union_subset (filter_subset _ _) (filter_subset _ _))
  have ie := card_union_add_card_inter X Y
  have hx : 2*X.card < A.card := hr x
  have hy : 2*Y.card < A.card := hr y
  omega

lemma min_three (uc : IsUnionClosed A) (hr : Rare A) {s : Finset n} (hs : s ∈ A)
    (ne : s ≠ ∅) : 3 ≤ s.card := by
  have hp := card_pos.mpr (nonempty_iff_ne_empty.mpr ne)
  by_contra! lt
  rcases (show s.card = 1 ∨ s.card = 2 by omega) with h|h
  · obtain ⟨x,rfl⟩ := card_eq_one.mp h
    exact no_pair uc hr x x (by simpa)
  · obtain ⟨x,y,_,rfl⟩ := card_eq_two.mp h
    exact no_pair uc hr _ _ hs

lemma incidence (A : Finset (Finset n)) :
    ∑ s ∈ A, s.card = ∑ i ∈ support A, degree A i := by
  have eq : ∀ s ∈ A, s.card = ∑ i ∈ support A, if i ∈ s then (1:ℕ) else 0 := by
    intro s hs
    have sub : s ⊆ support A := fun x hx ↦ mem_biUnion.mpr ⟨s,hs,hx⟩
    rw [← sum_filter]
    have te : (support A).filter (· ∈ s) = s := by
      ext x
      exact mem_filter.trans ⟨fun h ↦ h.2, fun h ↦ ⟨sub h,h⟩⟩
    simp [te]
  rw [sum_congr rfl eq,sum_comm]
  apply sum_congr rfl
  intro i _
  rw [← sum_filter]
  simp [degree]

lemma at_least_seven (uc : IsUnionClosed A) (he : ∅ ∈ A) (hr : Rare A)
    (hn : (support A).Nonempty) : 7 ≤ (support A).card := by
  have tip : support A ∈ A := support_mem uc he Subset.rfl
  have ht : support A ∈ A.erase ∅ := mem_erase.mpr ⟨nonempty_iff_ne_empty.mp hn,tip⟩
  let G := (A.erase ∅).erase (support A)
  have eq : A.card = G.card + 2 := by
    have h₁ := card_erase_add_one he
    have h₂ := card_erase_add_one ht
    unfold G
    omega
  have growth : 3*G.card ≤ ∑ s ∈ G, s.card := by
    rw [mul_comm]
    calc
      _ = ∑ _ ∈ G, (3:ℕ) := by simp
      _ ≤ _ := by
        apply sum_le_sum
        intro s hs
        obtain ⟨ne,ha⟩ := mem_erase.mp (mem_erase.mp hs).2
        exact min_three uc hr ha ne
  have hi : 2 * ∑ s ∈ A, s.card < A.card * (support A).card := by
    rw [incidence,mul_sum,mul_comm A.card]
    have h := sum_lt_sum_of_nonempty hn (fun i _ ↦ hr i)
    simpa using h
  rw [← sum_erase_add _ _ he,← sum_erase_add _ _ ht,card_empty] at hi
  change 2 * ((∑ s ∈ G, s.card) + (support A).card + 0) < A.card * (support A).card at hi
  rw [eq] at hi
  by_contra! hh
  nlinarith [Nat.mul_le_mul_left G.card (show (support A).card ≤ 6 by omega)]

lemma lower_tangent {x t : ℝ} (hx : 0 < x) (ht : 0 < t) :
    (1+log t)*x - t ≤ x*log x := by
  have h := Real.log_le_sub_one_of_pos (div_pos ht hx)
  rw [Real.log_div ht.ne' hx.ne'] at h
  have h' := (le_div_iff₀ hx).mp (show log t - log x + 1 ≤ t / x by linarith)
  linarith

lemma upper_tangent {b m : ℝ} (hb : 0 < b) (hm : 0 < m) :
    2*b^2*log m ≤ 2*b^2*log b + 1.5*b*m - 1.424*b^2 := by
  have h := Real.log_le_sub_one_of_pos (div_pos hm (show (0:ℝ)<4/3*b by positivity))
  rw [Real.log_div hm.ne' (by positivity),Real.log_mul (by norm_num) hb.ne',
      Real.log_div (by norm_num) (by norm_num),Real.log_four_eq] at h
  have aux := (le_div_iff₀ (show (0:ℝ) < 4/3*b by positivity)).mp
    (show log m - log b + 0.712 ≤ m / (4/3*b) by
      linarith [Real.log_two_lt_d9,Real.log_three_gt_d9])
  linarith [mul_le_mul_of_nonneg_left aux hb.le]

lemma log_b_low {b : ℝ} (hb : 10 ≤ b) : 3.197*b - 9 ≤ b*log b := by
  have p : 0 < b := by linarith
  have g := lower_tangent p (by norm_num : (0:ℝ)<9)
  rw [show (9:ℝ)=3*3 by norm_num,Real.log_mul (by norm_num) (by norm_num)] at g
  linarith [mul_lt_mul_of_pos_left Real.log_three_gt_d9 p]

lemma log_b_high {b : ℝ} (hb : 10 ≤ b) : 4.178*b - 24 ≤ b*log b := by
  have p : 0 < b := by linarith
  have g := lower_tangent p (by norm_num : (0:ℝ)<24)
  rw [show (24:ℝ)=3*2^3 by norm_num,Real.log_mul (by norm_num) (by norm_num),
    Real.log_pow] at g
  norm_num at g
  linarith [mul_lt_mul_of_pos_left Real.log_three_gt_d9 p,mul_lt_mul_of_pos_left Real.log_two_gt_d9 p]

/-- The numerical core. With b = m − d + 2, all three lower bounds hold
if d ≥ 7, 2d < m ≤ 4d+1. The final inequality is incompatible with them. -/
lemma tilted_impossible {b m : ℝ} (hb : 10 ≤ b) (hm : b+5 ≤ m) (hd : 4*b ≤ 3*m+9)
    (g : goldenRatio*(m+5)*(b*log b - 4*log 4) ≤ 2*b^2*log m) : False := by
  have pb : 0 < b := by linarith
  have pm : 0 < m := by linarith
  have lo := log_b_low hb
  have phi : (1.618 : ℝ) ≤ goldenRatio := by nlinarith [goldenRatio_sq,goldenRatio_pos]
  have l4 : 4 * log 4 ≤ 5.546 := by rw [Real.log_four_eq]; linarith [Real.log_two_lt_d9]
  have h : 1.618*(m+5)*(b*log b - 5.546) ≤
      2*b^2*log b + 1.5*b*m - 1.424*b^2 := by
    refine le_trans ?_ (g.trans (upper_tangent pb pm))
    exact mul_le_mul (mul_le_mul_of_nonneg_right phi (by linarith))
      (by linarith) (by linarith) (mul_nonneg goldenRatio_pos.le (by linarith))
  have hcoef : 0 ≤ 1.618*(m+5)-2*b := by linarith
  by_cases e : b ≤ 17
  · have c := mul_nonneg (show 0 ≤ m-b-5 by linarith)
      (show 0 ≤ 3.672746*b-23.535428 by linarith)
    have k := mul_nonneg (show 0 ≤ b-10 by linarith) (show 0 ≤ 17-b by linarith)
    nlinarith only [hb,e,h,c,k,mul_le_mul_of_nonneg_left lo hcoef]
  have ha := mul_le_mul_of_nonneg_left (log_b_high hb) hcoef
  have cc : 0 ≤ 5.260004*b-47.805428 := by linarith
  by_cases f : b ≤ 24
  · have c := mul_nonneg (show 0 ≤ m-b-5 by linarith) cc
    have k := mul_nonneg (show 0 ≤ b-17 by linarith) (show 0 ≤ 24-b by linarith)
    nlinarith only [e,f,h,c,k,ha]
  have c := mul_nonneg (show 0 ≤ 3*m+9-4*b by linarith) cc
  nlinarith only [f,h,c,ha,sq_nonneg (b-24)]

/-- No support point can be absent only in the empty row. -/
lemma empty_survives (he : ∅ ∈ A) (hr : Rare A) (hn : (support A).Nonempty)
    (hm : 3 ≤ A.card) : ∅ ∈ remainder A := by
  refine mem_sdiff.mpr ⟨he,?_⟩
  intro hc
  rcases mem_insert.mp hc with e|h
  · exact nonempty_iff_ne_empty.mp hn e.symm
  obtain ⟨i,_,hi⟩ := mem_image.mp h
  have le : (A.filter fun s ↦ i ∉ s).card ≤ 1 := by
    have ee : ∀ s ∈ A.filter (fun s ↦ i ∉ s), s = ∅ := by
      intro s hs
      obtain ⟨ha,hx⟩ := mem_filter.mp hs
      have sub := floor_le ha hx
      rw [hi] at sub
      exact subset_empty.mp sub
    exact card_le_one.mpr fun s hs t ht ↦ (ee _ hs).trans (ee _ ht).symm
  have hsum := card_filter_add_card_filter_not (s := A) (fun s ↦ i ∈ s)
  have hf := hr i
  unfold degree at hf
  omega

/-- Tilt a subfamily toward the empty row. This holds for any integral
choice of the empty-row multiplicity. -/
theorem tilt {B : Finset (Finset n)} (uc : IsUnionClosed A)
    (hB : B ⊆ A) (hb : ∅ ∈ B) (w : ℕ) (p : ℝ)
    (hf : ∀ i, (degree B i : ℝ) ≤ p * ((B.card : ℝ)+w)) :
    (1-p) * goldenRatio * (((B.card : ℝ)+w) * log ((B.card : ℝ)+w)
      - ((w:ℝ)+1)*log ((w:ℝ)+1)) ≤ ((B.card : ℝ)+w)*log A.card := by
  let C := B.erase ∅
  let I := C.disjSum (univ : Finset (Fin (w+1)))
  let row : Finset n ⊕ Fin (w+1) → Finset n := Sum.elim id (fun _ ↦ ∅)
  have ic : I.card = B.card + w := by
    simp only [I,C,card_disjSum,card_univ,Fintype.card_fin]
    have := card_erase_add_one hb
    omega
  have ip : I.Nonempty :=
    ⟨Sum.inr ⟨0,Nat.zero_lt_succ w⟩,inr_mem_disjSum.mpr (mem_univ _)⟩
  have valid : ∀ i ∈ I, row i ∈ A := by
    rintro (s|j) h
    · exact hB (mem_erase.mp (inl_mem_disjSum.mp h)).2
    · exact hB hb
  have IF : ∀ x, ((I.filter fun i ↦ x ∈ row i).card : ℝ) ≤ p * I.card := by
    intro x
    have e : I.filter (fun i ↦ x ∈ row i) =
        (B.filter (x ∈ ·)).disjSum (∅ : Finset (Fin (w+1))) := by
      ext i
      cases i with
      | inr j => simp [I,row]
      | inl s =>
        simp only [mem_filter,I,C,inl_mem_disjSum,mem_erase,row,Sum.elim_inl,id_eq]
        exact ⟨fun h ↦ ⟨h.1.2,h.2⟩,fun h ↦ ⟨⟨nonempty_iff_ne_empty.mp ⟨x,h.2⟩,h.1⟩,h.2⟩⟩
    rw [e,card_disjSum,card_empty,Nat.add_zero,ic,Nat.cast_add]
    exact hf x
  have hw := FranklEntropy.weightedGrowth A I row
    (fun _ hi _ hj ↦ uc _ (valid _ hi) _ (valid _ hj)) ip p IF
  have loss : (∑ i ∈ I, log ((I.filter fun j ↦ row i = row j).card)) =
      ((w:ℝ)+1)*log ((w:ℝ)+1) := by
    unfold I
    rw [sum_disjSum]
    have left : (∑ s ∈ C, log ((I.filter fun j ↦ row (.inl s) = row j).card)) = 0 := by
      apply sum_eq_zero
      intro s hs
      have eq : I.filter (fun j ↦ row (.inl s) = row j) = {Sum.inl s} := by
        ext j
        cases j with
        | inl t =>
          rw [mem_filter,mem_singleton,Sum.inl.injEq]
          exact ⟨fun h ↦ Eq.symm (show s = t from h.2),
            fun e ↦ e.symm ▸ ⟨inl_mem_disjSum.mpr hs,rfl⟩⟩
        | inr t =>
          rw [mem_filter,mem_singleton]
          exact iff_of_false (fun h ↦ (mem_erase.mp hs).1 h.2) (by simp)
      simp [eq]
    have right (j : Fin (w+1)) : I.filter (fun i ↦ row (.inr j) = row i) =
        (∅ : Finset (Finset n)).disjSum (univ : Finset (Fin (w+1))) := by
      ext i
      cases i with
      | inl t =>
        rw [mem_filter,inl_mem_disjSum,inl_mem_disjSum]
        refine iff_of_false (fun h ↦ ?_) (notMem_empty _)
        exact (mem_erase.mp h.1).1 (Eq.symm h.2)
      | inr t =>
        rw [mem_filter,inr_mem_disjSum,inr_mem_disjSum]
        exact iff_of_true ⟨mem_univ _,rfl⟩ (mem_univ _)
    change (∑ s ∈ C, log ((I.filter fun j ↦ row (.inl s) = row j).card)) +
        (∑ s : Fin (w+1), log ((I.filter fun j ↦ row (.inr s) = row j).card)) = _
    rw [left]
    simp [right]
  rwa [loss,ic,Nat.cast_add] at hw

/-- The full one-parameter family of necessary inequalities. -/
theorem weighted_restriction (sp : Separates A) (uc : IsUnionClosed A) (he : ∅ ∈ A)
    (hr : Rare A) (hne : (support A).Nonempty) (w : ℕ) :
    let b : ℝ := (remainder A).card + (w:ℝ)
    goldenRatio * ((A.card:ℝ)-1+2*w) * (b * log b - ((w:ℝ)+1) * log ((w:ℝ)+1)) ≤
      2 * b^2 * log A.card := by
  let B := remainder A
  have hb : B.Nonempty := remainder_nonempty sp uc he hr hne
  have hc : (B.card : ℝ) + ((support A).card + 1) = A.card := by
    exact_mod_cast remainder_card uc he sp
  have se := at_least_seven uc he hr hne
  have m3 : 3 ≤ A.card := by have := remainder_card uc he sp; omega
  let b : ℝ := (B.card:ℝ)+w
  have bpos : 0 < b := by
    have hp : (0:ℝ) < B.card := by exact_mod_cast card_pos.mpr hb
    unfold b
    positivity
  let p : ℝ := 1 - ((A.card:ℝ)-1+2*w)/(2*b)
  have hd : ∀ i, (degree B i : ℝ) ≤ p*b := by
    intro i
    have hf : (2:ℝ) * (degree B i + (support A).card) + 1 ≤ A.card := by
      exact_mod_cast Nat.succ_le_of_lt (peel_bound sp uc he hr hne i)
    dsimp [p]
    field_simp
    unfold b
    nlinarith only [hc,hf]
  have g := tilt (B:=B) uc sdiff_subset (empty_survives he hr hne m3) w p hd
  let L : ℝ := b * log b - ((w:ℝ)+1) * log ((w:ℝ)+1)
  change (1-p)*goldenRatio*L ≤ b * log A.card at g
  change goldenRatio * ((A.card:ℝ)-1+2*w) * L ≤ 2*b^2*log A.card
  have h := mul_le_mul_of_nonneg_left g (show 0 ≤ 2*b by positivity)
  rw [show 2*b*((1-p)*goldenRatio*L) = goldenRatio*((A.card:ℝ)-1+2*w)*L by
    dsimp [p]; field_simp; ring] at h
  linarith only [h]

theorem separating_four (sp : Separates A) (uc : IsUnionClosed A) (he : ∅ ∈ A)
    (hr : Rare A) (hne : (support A).Nonempty) : 4*(support A).card+1 < A.card := by
  have h7 := at_least_seven uc he hr hne
  obtain ⟨i,hi⟩ := hne
  have h2 := peel_bound sp uc he hr ⟨i,hi⟩ i
  have eq := remainder_card uc he sp
  have g := weighted_restriction sp uc he hr ⟨i,hi⟩ 3
  dsimp only at g
  norm_num at g
  rw [show (A.card:ℝ)-1+6 = A.card + 5 by ring] at g
  by_contra! hh
  refine tilted_impossible ?_ ?_ ?_ g
  · exact_mod_cast (show 10 ≤ (remainder A).card + 3 by omega)
  · exact_mod_cast (show (remainder A).card + 3 + 5 ≤ A.card by omega)
  · exact_mod_cast (show 4*((remainder A).card + 3) ≤ 3*A.card+9 by omega)

lemma columns_insert_empty : columns (insert ∅ A) = columns A := by
  have sup : support (insert ∅ A) = support A := by simp [support]
  have eq : (fun i : n ↦ (insert ∅ A).filter (i ∈ ·)) = (fun i ↦ A.filter (i ∈ ·)) := by
    funext i
    rw [filter_insert]
    simp
  rw [columns,sup,eq]
  rfl

/-- The exact logarithmic restriction on the number of distinct nonzero
columns in a counterexample. The number m of rows counts the empty row. -/
theorem counterexample_bound [Nonempty n] (uc : IsUnionClosed A) (ha : A ≠ {∅})
    (bad : ¬ ∃ i : n, (1 / 2 : ℚ) * #A ≤ #{x ∈ A | i ∈ x}) :
    let m := (insert ∅ A).card
    let d := (columns A).card
    let r := m-(d+1)
    2*d < m ∧ ((m : ℝ) - 1) * goldenRatio * log r ≤ 2 * r * log m := by
  obtain ⟨B,buc,be,br,bsp,bc,bn,bd⟩ := reduce uc ha bad
  rw [columns_insert_empty] at bd
  obtain ⟨i,hi⟩ := bn
  have h := peel_bound bsp buc be br ⟨i,hi⟩ i
  have hu : UnionGrowth n goldenRatio := FranklEntropy.unionGrowth
  have g := peeled_growth hu bsp buc be br ⟨i,hi⟩
  have hr := remainder_card buc be bsp
  rw [bd,bc] at hr h
  have eq : (remainder B).card = (insert ∅ A).card - ((columns A).card + 1) := by omega
  rw [eq,bc] at g
  exact ⟨by omega,g⟩

/-- The coefficient of m−1 tends to 1−φ/2. -/
theorem union_closed_of_many_columns [Nonempty n] (uc : IsUnionClosed A) (ha : A ≠ {∅})
    (hcol : let m := (insert ∅ A).card
            1 - goldenRatio/2 + goldenRatio/2*log 3/log m <
              ((columns A).card : ℝ) / ((m:ℝ)-1)) :
    ∃ i : n, (1 / 2 : ℚ) * #A ≤ #{x ∈ A | i ∈ x} := by
  by_contra bad
  obtain ⟨B,buc,be,br,bsp,bc,bn,bd⟩ := reduce uc ha bad
  rw [columns_insert_empty] at bd
  have hu : UnionGrowth n goldenRatio := FranklEntropy.unionGrowth
  have h := support_fraction goldenRatio_pos.le hu bsp buc be br bn
  rw [bc,bd] at h
  exact hcol.not_ge h

/-- Increasing the hypothesized residual size in the entropy estimate
preserves the inequality once the actual residual contains three rows. -/
lemma lift_log_bound {r R m : ℝ} (hm : 1 < m) (hr : 3 ≤ r) (hR : r ≤ R)
    (g : (m-1)*goldenRatio*log r ≤ 2*r*log m) :
    (m-1)*goldenRatio*log R ≤ 2*R*log m := by
  have rp : 0 < r := by linarith
  have Rp := rp.trans_le hR
  have hl : 1 ≤ log r := by
    apply (Real.le_log_iff_exp_le rp).mpr
    exact (Real.exp_one_lt_d9.le.trans (by linarith))
  have hratio := Real.log_le_sub_one_of_pos (div_pos Rp rp)
  rw [Real.log_div Rp.ne' rp.ne'] at hratio
  have l : log R ≤ R / r * log r := by
    nlinarith [one_le_div rp |>.mpr hR]
  have pos : 0 ≤ (m-1)*goldenRatio := mul_nonneg (by linarith) goldenRatio_pos.le
  calc
    _ ≤ (m-1)*goldenRatio*(R/r*log r) := mul_le_mul_of_nonneg_left l pos
    _ = R/r*((m-1)*goldenRatio*log r) := by ring
    _ ≤ R/r*(2*r*log m) := mul_le_mul_of_nonneg_left g (div_pos Rp rp).le
    _ = 2*R*log m := by field_simp

lemma phi_lb : (1618:ℝ)/1000 < goldenRatio := by
  nlinarith [goldenRatio_sq,goldenRatio_pos]

/-- A rational power certificate converts the exact entropy inequality
into a uniform linear estimate above a prescribed minimum family size. -/
lemma ratio_certificate {m d : ℕ} {b c : ℝ} {k : ℕ}
    (hm : 7 ≤ m) (hd : 2*d < m)
    (g : ((m:ℝ)-1)*goldenRatio*log (m-(d+1) : ℕ) ≤
        2 * ((m-(d+1) : ℕ) : ℝ) * log m)
    (hk : 1 < k) (hp : 2*k*b ≤ ((k:ℝ)-1)*(1618/1000))
    (hc : 0 < c) (hcb : c*m ≤ b*((m:ℝ)-1)) (hpow : 1 ≤ c^k*m) :
    (d:ℝ) < (1-b)*((m:ℝ)-1) := by
  by_contra! ge
  have hmr : (1:ℝ) < m := by exact_mod_cast (show 1 < m by omega)
  have hkr : (1:ℝ) < k := by exact_mod_cast hk
  have hmp : (0:ℝ) < m := by linarith
  have hkp : (0:ℝ) < k := by linarith
  have hr : (3:ℝ) ≤ (m-(d+1) : ℕ) := by exact_mod_cast (show 3 ≤ m-(d+1) by omega)
  have hR : ((m-(d+1) : ℕ) : ℝ) ≤ b*((m:ℝ)-1) := by
    rw [Nat.cast_sub (show d+1 ≤ m by omega), Nat.cast_add,Nat.cast_one]
    linarith
  have bound := lift_log_bound hmr hr hR g
  have a : goldenRatio * log (b*((m:ℝ)-1)) ≤ 2*b*log m := by
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < m-1 by linarith)
    nlinarith only [bound]
  have hl := Real.log_nonneg hpow
  rw [Real.log_mul (pow_pos hc k).ne' hmp.ne',Real.log_pow] at hl
  have hl' := Real.log_le_log (mul_pos hc hmp) hcb
  rw [Real.log_mul hc.ne' hmp.ne'] at hl'
  have bell : ((k:ℝ)-1)*log m ≤ k * log (b*((m:ℝ)-1)) := by
    nlinarith only [hl,mul_le_mul_of_nonneg_left hl' hkp.le]
  have coef : 2*k*b < ((k:ℝ)-1)*goldenRatio :=
    hp.trans_lt (mul_lt_mul_of_pos_left phi_lb (by linarith))
  have delta := mul_lt_mul_of_pos_right coef (Real.log_pos hmr)
  nlinarith only [delta,mul_le_mul_of_nonneg_left bell goldenRatio_pos.le,
    mul_le_mul_of_nonneg_left a hkp.le]

theorem counterexample_4 [Nonempty n] (uc : IsUnionClosed A) (ha : A ≠ {∅})
    (bad : ¬ ∃ i : n, (1 / 2 : ℚ) * #A ≤ #{x ∈ A | i ∈ x})
    (hm : 75 ≤ (insert ∅ A).card) : 4 * (columns A).card + 1 < (insert ∅ A).card := by
  have hr : (75:ℝ) ≤ (insert ∅ A).card := by exact_mod_cast hm
  obtain ⟨hd,g⟩ := counterexample_bound uc ha bad
  have h := ratio_certificate (b:=3/4) (c:=74/100) (k:=14)
    (by omega) hd g (by decide) (by norm_num) (by norm_num) (by linarith)
    (by norm_num; linarith)
  have h' : (4:ℝ) * (columns A).card + 1 < (insert ∅ A).card := by linarith
  exact_mod_cast h'

theorem counterexample_nine_halves [Nonempty n] (uc : IsUnionClosed A) (ha : A ≠ {∅})
    (bad : ¬ ∃ i : n, (1 / 2 : ℚ) * #A ≤ #{x ∈ A | i ∈ x})
    (hm : 1000 ≤ (insert ∅ A).card) :
    9 * (columns A).card + 2 < 2 * (insert ∅ A).card := by
  have hr : (1000:ℝ) ≤ (insert ∅ A).card := by exact_mod_cast hm
  obtain ⟨hd,g⟩ := counterexample_bound uc ha bad
  have h := ratio_certificate (b:=7/9) (c:=777/1000) (k:=26)
    (by omega) hd g (by decide) (by norm_num) (by norm_num) (by linarith)
    (by norm_num; linarith)
  have h' : (9:ℝ) * (columns A).card + 2 < 2 * (insert ∅ A).card := by linarith
  exact_mod_cast h'

theorem counterexample_5 [Nonempty n] (uc : IsUnionClosed A) (ha : A ≠ {∅})
    (bad : ¬ ∃ i : n, (1 / 2 : ℚ) * #A ≤ #{x ∈ A | i ∈ x})
    (hm : 1000000000 ≤ (insert ∅ A).card) :
    5 * (columns A).card + 1 < (insert ∅ A).card := by
  have hr : (1000000000:ℝ) ≤ (insert ∅ A).card := by exact_mod_cast hm
  obtain ⟨hd,g⟩ := counterexample_bound uc ha bad
  have h := ratio_certificate (b:=4/5) (c:=799/1000) (k:=90)
    (by omega) hd g (by decide) (by norm_num) (by norm_num) (by linarith)
    (by norm_num; linarith)
  have h' : (5:ℝ) * (columns A).card + 1 < (insert ∅ A).card := by linarith
  exact_mod_cast h'

/-- Frontier's half-frequency conclusion for families satisfying any of
the three explicit column-count bounds. Here m includes the empty row. -/
theorem union_closed_of_density [Nonempty n] (ha : A ≠ {∅}) (uc : IsUnionClosed A)
    (dense : let m := (insert ∅ A).card
             let d := (columns A).card
             (75 ≤ m ∧ m ≤ 4*d+1) ∨
             (1000 ≤ m ∧ 2*m ≤ 9*d+2) ∨
             (1000000000 ≤ m ∧ m ≤ 5*d+1)) :
    ∃ i : n, (1 / 2 : ℚ) * #A ≤ #{x ∈ A | i ∈ x} := by
  by_contra bad
  rcases dense with ⟨hm,hd⟩ | ⟨hm,hd⟩ | ⟨hm,hd⟩
  · exact (counterexample_4 uc ha bad hm).not_ge hd
  · exact (counterexample_nine_halves uc ha bad hm).not_ge hd
  · exact (counterexample_5 uc ha bad hm).not_ge hd

/-- Every strict counterexample requires more than four times as many
nonempty rows as distinct nonempty columns. -/
theorem uniform_four [Nonempty n] (uc : IsUnionClosed A) (ha : A ≠ {∅})
    (bad : ¬ ∃ i : n, (1 / 2 : ℚ) * #A ≤ #{x ∈ A | i ∈ x}) :
    4 * (columns A).card + 1 < (insert ∅ A).card := by
  obtain ⟨B,buc,be,br,bsp,bc,bn,bd⟩ := reduce uc ha bad
  have h := separating_four bsp buc be br bn
  rwa [bc,bd,columns_insert_empty] at h

/-- An unconditional linear-size verified case of the original statement. -/
theorem union_closed_four [Nonempty n] (ha : A ≠ {∅}) (uc : IsUnionClosed A)
    (hsize : (insert ∅ A).card ≤ 4 * (columns A).card + 1) :
    ∃ i : n, (1 / 2 : ℚ) * #A ≤ #{x ∈ A | i ∈ x} := by
  by_contra bad
  exact (uniform_four uc ha bad).not_ge hsize

/-- Index the rows, other than the top, containing more than half of A
as subsets. Each such row generates a nonzero rare OR-column. -/
def heavy (A : Finset (Finset n)) :=
  A.filter fun r ↦ r ≠ support A ∧ 2 * (A.filter fun t ↦ ¬ t ⊆ r).card < A.card

def embedRows (A : Finset (Finset n)) (s : Finset n) :=
  (heavy A).filter fun r ↦ ¬ s ⊆ r

def saturation (A : Finset (Finset n)) :=
  A.image (embedRows A)

lemma saturation_uc (uc : IsUnionClosed A) : IsUnionClosed (saturation A) := by
  intro s hs t ht
  obtain ⟨s,hsA,rfl⟩ := mem_image.mp hs
  obtain ⟨t,htA,rfl⟩ := mem_image.mp ht
  refine mem_image.mpr ⟨s∪t,uc _ hsA _ htA,?_⟩
  ext r
  simp only [embedRows,mem_filter,mem_union,union_subset_iff]
  tauto

lemma saturation_support (uc : IsUnionClosed A) (he : ∅ ∈ A) :
    support (saturation A) = heavy A := by
  ext r
  constructor
  · intro hr
    obtain ⟨s,hs,h⟩ := mem_biUnion.mp hr
    obtain ⟨s,_,rfl⟩ := mem_image.mp hs
    exact (mem_filter.mp h).1
  · intro hr
    have ha := support_mem uc he (show A ⊆ A from Subset.rfl)
    refine mem_biUnion.mpr ⟨embedRows A (support A),mem_image_of_mem _ ha,mem_filter.mpr ⟨hr,?_⟩⟩
    intro sub
    obtain ⟨h,ne,_⟩ := mem_filter.mp hr
    exact ne (Subset.antisymm (fun x hx ↦ mem_biUnion.mpr ⟨r,h,hx⟩) sub)

lemma saturation_sep (uc : IsUnionClosed A) (he : ∅ ∈ A) : Separates (saturation A) := by
  have le : ∀ r ∈ heavy A, ∀ t ∈ heavy A, (saturation A).filter (t ∈ ·) =
      (saturation A).filter (r ∈ ·) → r ⊆ t := by
    intro r hr t ht e
    by_contra hno
    have h : embedRows A r ∈ (saturation A).filter (t ∈ ·) :=
      mem_filter.mpr ⟨mem_image_of_mem _ (mem_filter.mp hr).1,mem_filter.mpr ⟨ht,hno⟩⟩
    rw [e] at h
    exact (mem_filter.mp (mem_filter.mp h).2).2 Subset.rfl
  intro r hr t ht ne e
  rw [saturation_support uc he] at hr ht
  exact ne (Subset.antisymm (le _ hr _ ht e.symm) (le _ ht _ hr e))

lemma saturation_injective (uc : IsUnionClosed A) (he : ∅ ∈ A) (hr : Rare A) :
    Set.InjOn (embedRows A) ↑A := by
  have le : ∀ s ∈ A, ∀ t ∈ A, embedRows A s = embedRows A t → s ⊆ t := by
    intro s hs t ht e x hx
    by_contra nx
    have hf : floorRow A x ∈ heavy A := by
      refine mem_filter.mpr ⟨support_mem uc he (filter_subset _ _),?_,?_⟩
      · intro heq
        apply missed (A:=A) x
        rw [heq]
        exact mem_biUnion.mpr ⟨s,hs,hx⟩
      · refine lt_of_le_of_lt (Nat.mul_le_mul_left _ (card_le_card ?_)) (hr x)
        intro r hr
        obtain ⟨ha,hns⟩ := mem_filter.mp hr
        exact mem_filter.mpr ⟨ha,Classical.byContradiction (fun h ↦ hns (floor_le ha h))⟩
    have hm : floorRow A x ∈ embedRows A s :=
      mem_filter.mpr ⟨hf,fun sub ↦ missed _ (sub hx)⟩
    rw [e] at hm
    exact (mem_filter.mp hm).2 (floor_le ht nx)
  exact fun _ hs _ ht e ↦ Subset.antisymm (le _ hs _ ht e) (le _ ht _ hs e.symm)

lemma saturation_rare (uc : IsUnionClosed A) (he : ∅ ∈ A) (hr : Rare A) : Rare (saturation A) := by
  intro r
  have eq : (saturation A).card = A.card := card_image_of_injOn (saturation_injective uc he hr)
  rw [eq]
  by_cases hm : r ∈ heavy A
  · have le : degree (saturation A) r ≤ (A.filter fun s ↦ ¬ s ⊆ r).card := by
      refine le_trans (card_le_card (t := (A.filter fun s ↦ ¬ s ⊆ r).image (embedRows A)) ?_) card_image_le
      intro s hs
      obtain ⟨ha,h⟩ := mem_filter.mp hs
      obtain ⟨s,hsA,rfl⟩ := mem_image.mp ha
      exact mem_image_of_mem _ (mem_filter.mpr ⟨hsA,(mem_filter.mp h).2⟩)
    exact lt_of_le_of_lt (Nat.mul_le_mul_left _ le) (mem_filter.mp hm).2.2
  have ez : degree (saturation A) r = 0 := by
    apply card_eq_zero.mpr
    refine eq_empty_of_forall_notMem ?_
    intro s hs
    obtain ⟨ha,h⟩ := mem_filter.mp hs
    obtain ⟨s,_,rfl⟩ := mem_image.mp ha
    exact hm (mem_filter.mp h).1
  rw [ez,mul_zero]
  exact card_pos.mpr ⟨_,he⟩

theorem saturated_four (uc : IsUnionClosed A) (he : ∅ ∈ A) (hr : Rare A) (hm : 2 ≤ A.card) :
    4*(heavy A).card + 1 < A.card := by
  rcases eq_empty_or_nonempty (heavy A) with e|hn
  · rw [e,card_empty]
    omega
  have hne : (support (saturation A)).Nonempty := (saturation_support uc he).symm ▸ hn
  have be : ∅ ∈ saturation A := mem_image.mpr ⟨∅,he,by simp [embedRows]⟩
  have g := separating_four (saturation_sep uc he) (saturation_uc uc) be
    (saturation_rare uc he hr) hne
  have sz : (saturation A).card = A.card := card_image_of_injOn (saturation_injective uc he hr)
  rwa [saturation_support uc he,sz] at g

/-- If there are enough proper members covering a strict majority of all
members, Frankl's exact conclusion follows. -/
theorem union_closed_many_heavy [Nonempty n] (ha : A ≠ {∅}) (uc : IsUnionClosed A)
    (hsize : (insert ∅ A).card ≤ 4*(heavy (insert ∅ A)).card + 1) :
    ∃ i : n, (1 / 2 : ℚ) * #A ≤ #{x ∈ A | i ∈ x} := by
  by_contra bad
  have m2 : 2 ≤ (insert ∅ A).card := by
    have h := uniform_four uc ha bad
    omega
  push Not at bad
  have rare : Rare (insert ∅ A) := by
    intro i
    have h : 2 * ((A.filter (i ∈ ·)).card : ℚ) < A.card := by linarith [bad i]
    have h' : 2 * (A.filter (i ∈ ·)).card < A.card := by exact_mod_cast h
    unfold degree
    rw [filter_insert]
    simpa using lt_of_lt_of_le h' (card_le_card (subset_insert (∅:Finset n) A))
  have ua : IsUnionClosed (insert ∅ A) := by
    intro s hs t ht
    rcases mem_insert.mp hs with rfl|hs
    · simpa using ht
    rcases mem_insert.mp ht with rfl|ht
    · simp [hs]
    exact mem_insert_of_mem (uc _ hs _ ht)
  exact (saturated_four ua (mem_insert_self _ _) rare m2).not_ge hsize

end FranklTrace
#print axioms FranklTrace.weighted_restriction
#print axioms FranklTrace.union_closed_four
#print axioms FranklTrace.union_closed_many_heavy
#print axioms FranklTrace.counterexample_bound
#print axioms FranklTrace.union_closed_of_many_columns
#print axioms FranklTrace.union_closed_of_density
