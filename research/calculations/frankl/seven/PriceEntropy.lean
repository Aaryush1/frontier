import FormalConjectures.Wikipedia.UnionClosed

/-!
# Independent cross entropy with arbitrary positive prices

Author: OpenAI GPT-6, December 2026.
The sharp independent entropy bound is due to work of Gilmer,
Sawin, Boppana, Chase and Lovett, and others. This file adapts
our scalar and partition proofs for arbitrary target prices.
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

namespace FranklPrice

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

end FranklPrice
#print axioms FranklPrice.entropyProduct
end

/-
# Binary splitting on finite families

The proofs use natural logarithms and unnormalized counts. A predicted
output cell pays the logarithmic cost of the actual cell plus the entropy
of its next binary split. Zero counts are allowed throughout.
-/
noncomputable section
open Real Finset goldenRatio
namespace FranklPrice.Labelled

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

def weight (w : Finset n → ℝ) (A : Finset (Finset n)) := ∑ X ∈ A, w X

variable (w : Finset n → ℝ) (hw : ∀ X, 0 < w X)

omit [DecidableEq n] in
lemma weight_nonneg (A : Finset (Finset n)) (hp : ∀ X, 0 < w X) : 0 ≤ weight w A :=
  sum_nonneg (fun _ _ => (hp _).le)

omit [DecidableEq n] in
lemma weight_contains {A : Finset (Finset n)} (hp : ∀ X, 0 < w X)
    {X} (hx : X ∈ A) : w X ≤ weight w A :=
  single_le_sum (fun Y _ => (hp Y).le) hx

lemma weight_sum (i : n) (A : Finset (Finset n)) :
    weight w (slice id i true A) + weight w (slice id i false A) = weight w A := by
  simp only [slice, ↓reduceIte, Bool.false_eq_true, weight, id_eq]
  rw [add_comm]
  exact sum_filter_add_sum_filter_not _ (fun X => i ∈ X) _

include hw in
/-- Conditional entropy cost for one pair of cells of the input partition. -/
theorem cellSplit (i : n) {A : Finset (Finset n)} {B C : Finset β}
    (h : ∀ s ∈ B, ∀ t ∈ C, row s ∪ row t ∈ A) :
    (∑ u : Bool, ∑ v : Bool,
      mass (slice row i u B) * mass (slice row i v C) * log (weight w (slice id i (u && v) A))) +
    mass B * mass C * binEntropy
      (mass (slice row i true B) * mass (slice row i true C) / (mass B * mass C)) ≤
    mass B * mass C * log (weight w A) := by
  let m (u v : Bool) := mass (slice row i u B) * mass (slice row i v C)
  have wn (u v) : 0 ≤ m u v := mul_nonneg (mass_nn _) (mass_nn _)
  have wp (u v) (hm : 0 < m u v) : 0 < weight w (slice id i (u && v) A) := by
    have hb := pos_of_mul_pos_left hm (mass_nn _)
    have hc := pos_of_mul_pos_right hm (mass_nn _)
    obtain ⟨s, hs⟩ := mass_pos.mp hb
    obtain ⟨t, ht⟩ := mass_pos.mp hc
    exact (hw _).trans_le (weight_contains w hw (slice_union row h u v s hs t ht))
  have hw' : 0 < m true false + m false true + m false false →
      0 < weight w (slice id i false A) := by
    intro hw
    by_cases h₁ : 0 < m true false
    · exact wp true false h₁
    by_cases h₂ : 0 < m false true
    · exact wp false true h₂
    exact wp false false (by linarith)
  have he : m true true + (m true false + m false true + m false false) =
      mass B * mass C := by
    calc
      _ = (mass (slice row i true B) + mass (slice row i false B)) *
        (mass (slice row i true C) + mass (slice row i false C)) := by unfold m; ring
      _ = _ := by rw [slice_sum, slice_sum]
  have hcross := crossSplit (wn true true)
    (add_nonneg (add_nonneg (wn true false) (wn false true)) (wn false false))
    (weight_nonneg w _ hw) (weight_nonneg w _ hw) (wp true true) hw'
  rw [he, Bool.true_and, weight_sum] at hcross
  simp only [Fintype.sum_bool, Bool.true_and, Bool.false_and]
  unfold m at hcross
  linarith

include hw in
theorem cellGrowth {c : ℝ} (hc : ProductBound c) (i : n) {A : Finset (Finset n)} {B C : Finset β}
    (h : ∀ s ∈ B, ∀ t ∈ C, row s ∪ row t ∈ A) :
    (∑ u : Bool, ∑ v : Bool,
      mass (slice row i u B) * mass (slice row i v C) * log (weight w (slice id i (u && v) A))) +
    c / 2 * (mass (slice row i true B) * entropyLoss row i C +
      mass (slice row i true C) * entropyLoss row i B) ≤ mass B * mass C * log (weight w A) :=
  (add_le_add_right (scaledBits row hc i B C) _).trans (cellSplit row w hw i h)

end FranklPrice.Labelled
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
namespace FranklPrice
namespace Labelled

variable {n β : Type*} [DecidableEq n] {R : Type}
variable (row : β → Finset n)
variable (w : Finset n → ℝ) (hw : ∀ X, 0 < w X)

private abbrev Rows (n : Type*) := Finset (Finset n)

omit [DecidableEq n] in
private def cost (I : Finset R) (A : R → R → Rows n) (B : R → Finset β) : ℝ :=
  ∑ r ∈ I, ∑ s ∈ I, mass (B r) * mass (B s) * log (weight w (A r s))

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

include hw in
private lemma budget (I : Finset R) (A : R → R → Rows n) (B : R → Finset β)
    (h : ∀ r ∈ I, ∀ s ∈ I, ∀ x ∈ B r, ∀ y ∈ B s, row x ∪ row y ∈ A r s)
    {c d : ℝ} (hc : ProductBound c) (hnn : 0 ≤ c) (i : n)
    (hf : d ≤ ∑ r ∈ I, mass (slice row i true (B r))) :
    cost w (I ×ˢ univ) (targets i A) (branches row i B) +
      c * d * (∑ r ∈ I, entropyLoss row i (B r)) ≤ cost w I A B := by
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
  exact cellGrowth row w hw hc i (h r hr s hs)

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

private def paid (I : Finset R) (B : R → Finset β) :=
  ∑ r ∈ I, ∑ x ∈ B r, ∑ s ∈ I, ∑ y ∈ B s, log (w (row x ∪ row y))

private lemma branch_sum (I : Finset R) (B : R → Finset β) (i : n) (f : β → ℝ) :
    (∑ t ∈ I ×ˢ univ, ∑ x ∈ branches row i B t, f x) =
      ∑ t ∈ I, ∑ x ∈ B t, f x := by
  rw [sum_product]
  apply sum_congr rfl
  intro t _
  simp only [Fintype.sum_bool,branches,slice,↓reduceIte,Bool.false_eq_true]
  rw [add_comm]
  exact sum_filter_add_sum_filter_not _ _ _

private lemma paid_refine (I : Finset R) (B : R → Finset β) (i : n) :
    paid row w (I ×ˢ univ) (branches row i B) = paid row w I B := by
  unfold paid
  rw [branch_sum row I B i]
  exact sum_congr rfl (fun _ _ => sum_congr rfl (fun _ _ => branch_sum row I B i _))

include hw in
private lemma paid_bound (I : Finset R) (A : R → R → Rows n) (B : R → Finset β)
    (h : ∀ r ∈ I, ∀ s ∈ I, ∀ x ∈ B r, ∀ y ∈ B s, row x ∪ row y ∈ A r s) :
    paid row w I B ≤ cost w I A B := by
  apply sum_le_sum
  intro r hr
  rw [sum_comm]
  apply sum_le_sum
  intro s hs
  calc
    _ ≤ ∑ _x ∈ B r, ∑ _y ∈ B s, log (weight w (A r s)) := by
      exact sum_le_sum (fun x hx => sum_le_sum (fun y hy =>
        log_le_log (hw _) (weight_contains w hw (h r hr s hs x hx y hy))))
    _ = _ := by simp only [sum_const,nsmul_eq_mul,mass]; ring

include hw in
private theorem partition_bound {c d : ℝ} (hc : ProductBound c) (hnn : 0 ≤ c)
    (S : Finset n) (I : Finset R) (A : R → R → Rows n) (B : R → Finset β)
    (h : ∀ r ∈ I, ∀ s ∈ I, ∀ x ∈ B r, ∀ y ∈ B s, row x ∪ row y ∈ A r s)
    (hsep : ∀ r ∈ I, separates row S (B r))
    (hf : ∀ i ∈ S, d ≤ ∑ r ∈ I, mass (slice row i true (B r))) :
    c * d * info row I B + paid row w I B ≤ cost w I A B := by
  induction S using Finset.induction_on generalizing R with
  | empty =>
    rw [empty_info row I B hsep, mul_zero,zero_add]
    exact paid_bound row w hw I A B h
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
    have hnext := hh h' hs hm
    rw [paid_refine row w I B i] at hnext
    rw [← total_loss row I B i, mul_add]
    linarith [budget row w hw I A B h hc hnn i (hf i (mem_insert_self ..))]


end Labelled

open Labelled
variable {n β : Type*} [DecidableEq n]

/-- Weighted cross entropy of the union for arbitrary positive output prices. -/
theorem pricedGrowth (A : Finset (Finset n)) (I : Finset β) (row : β → Finset n)
    (w : Finset n → ℝ) (hw : ∀ X, 0 < w X)
    (h : ∀ i ∈ I, ∀ j ∈ I, row i ∪ row j ∈ A)
    (hf : ∀ x : n, ((I.filter fun i => x ∈ row i).card : ℝ) ≤ (I.card : ℝ) / 2) :
    φ / 2 * I.card * ((I.card : ℝ) * log I.card -
      (∑ i ∈ I, log ((I.filter fun j => row i = row j).card))) +
      (∑ i ∈ I, ∑ j ∈ I, log (w (row i ∪ row j))) ≤
      (I.card : ℝ) * I.card * log (weight w A) := by
  let S := I.biUnion row
  have hsep : separates row S I := by
    intro x hx y hy he
    ext i
    exact ⟨fun hi => (he i (mem_biUnion.mpr ⟨x, hx, hi⟩)).mp hi,
      fun hi => (he i (mem_biUnion.mpr ⟨y, hy, hi⟩)).mpr hi⟩
  have hd (i : n) : mass I / 2 ≤ mass (slice row i true I) := by
    have hg : mass (slice row i false I) ≤ mass I / 2 := hf i
    linarith [slice_sum row i I]
  have hp := partition_bound row w hw (d := mass I / 2) entropyProduct goldenRatio_pos.le S
    ({()} : Finset Unit) (fun _ _ => A) (fun _ => I)
    (fun _ _ _ _ => h) (fun _ _ => hsep) (fun i _ => by simpa using hd i)
  simp only [info, cost, paid, sum_singleton] at hp
  change φ / 2 * mass I * (mass I * log (mass I) - duplicates row I) + _ ≤
    mass I * mass I * log (weight w A)
  linarith

end FranklPrice
#print axioms FranklPrice.pricedGrowth
end
