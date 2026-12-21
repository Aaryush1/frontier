import FormalConjectures.Wikipedia.UnionClosed

/-!
# Frankl’s half-frequency conclusion through 54 members or nine columns

We combine a separating-family argument in the tradition of Falgas-Ravry
with the independent union-entropy inequality of Gilmer, Sawin and Boppana.
We use the pinned Frontier definition and no open theorem.
A triple in a small separating counterexample gives two incidence
inequalities on the residual family. Counting the proper rows avoiding
the triple rules out the last possible size. The intermediate theorem family_card has the
same type as the pinned family_card variant and has its own proof.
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

/-
# A triple and the exterior bases

The pure/impure budget and the full-cube observation are based on the
public December 2026 draft of Long Mathematics, research/feedback/triple-support.md.
Their combination with the incidence bounds below uses the residual
family left after removing the canonical rows.
-/
namespace FranklTrace
open Finset UnionClosed
variable {n : Type*} [DecidableEq n] {A : Finset (Finset n)} {S : Finset n}
def band (A : Finset (Finset n)) (S : Finset n) (j : ℕ) :=
  A.filter fun r ↦ (r ∩ S).card = j

def exterior (A : Finset (Finset n)) (S : Finset n) := support (band A S 0)

lemma mem_zero {r : Finset n} : r ∈ band A S 0 ↔ r ∈ A ∧ r ∩ S = ∅ := by
  simp [band]

lemma zero_sub {r : Finset n} (hr : r ∈ band A S 0) : r ⊆ exterior A S :=
  fun _ hx ↦ mem_biUnion.mpr ⟨_,hr,hx⟩

lemma exterior_disjoint : Disjoint (exterior A S) S := by
  rw [disjoint_left]
  intro x hx hs
  obtain ⟨s,hr,h⟩ := mem_biUnion.mp hx
  exact (nonempty_iff_ne_empty.mp ⟨x,mem_inter.mpr ⟨h,hs⟩⟩) (mem_zero.mp hr).2

lemma exterior_mem (uc : IsUnionClosed A) (he : ∅ ∈ A) : exterior A S ∈ A :=
  support_mem uc he (filter_subset _ _)

lemma exterior_sub : exterior A S ⊆ support A := by
  intro x hx
  obtain ⟨s,hr,h⟩ := mem_biUnion.mp hx
  exact mem_biUnion.mpr ⟨s,(mem_zero.mp hr).1,h⟩

lemma tail_split (r S : Finset n) : r \ S ∪ (r ∩ S) = r := by
  ext x
  simp only [mem_union,mem_sdiff,mem_inter]
  tauto

lemma equal_parts {r t : Finset n} (ht : r \ S = t \ S) (hi : r ∩ S = t ∩ S) :
    r = t := by
  calc
    r = r \ S ∪ (r ∩ S) := (tail_split _ _).symm
    _ = t := by rw [ht,hi,tail_split]

lemma exterior_tail {b : Finset n} (hb : b ⊆ S) :
    (exterior A S ∪ b) \ S = exterior A S := by
  ext x
  have d : x ∈ exterior A S → x ∉ S := fun h ↦ disjoint_left.mp exterior_disjoint h
  simp only [mem_sdiff,mem_union]
  exact ⟨fun h ↦ h.1.resolve_right (fun e ↦ h.2 (hb e)), fun h ↦ ⟨Or.inl h,d h⟩⟩

lemma exterior_trace {b : Finset n} (hb : b ⊆ S) :
    (exterior A S ∪ b) ∩ S = b := by
  rw [union_inter_distrib_right,disjoint_iff_inter_eq_empty.mp exterior_disjoint,
      empty_union,inter_eq_left.mpr hb]

/-- Each point of a triple occurs alone on the triple in a row whose
remaining part is also a member. -/
lemma pure_witness (uc : IsUnionClosed A) (hr : Rare A) (hs : S ∈ A) (h3 : S.card = 3)
    {x : n} (hx : x ∈ S) :
    ∃ r ∈ band A S 0, insert x r ∈ A := by
  obtain ⟨y,z,_,eq⟩ := card_eq_two.mp
    (show (S.erase x).card = 2 by rw [card_erase_of_mem hx,h3])
  let X := A.filter (y ∈ ·)
  let Y := A.filter (z ∈ ·)
  let Z := A \ (X ∪ Y)
  have e := card_sdiff_add_card_eq_card
    (show X ∪ Y ⊆ A from union_subset (filter_subset _ _) (filter_subset _ _))
  have ie := card_union_add_card_inter X Y
  have hy : 2*X.card < A.card := hr y
  have hz : 2*Y.card < A.card := hr z
  have strict : (X ∩ Y).card < Z.card := by unfold Z; omega
  have forced : ∀ r ∈ Z, x ∉ r → r ∈ band A S 0 := by
    intro r h nx
    obtain ⟨ha,nh⟩ := mem_sdiff.mp h
    refine mem_zero.mpr ⟨ha,eq_empty_of_forall_notMem ?_⟩
    intro i hi
    obtain ⟨ir,is⟩ := mem_inter.mp hi
    have a : i ∈ S.erase x := mem_erase.mpr ⟨by rintro rfl; exact nx ir,is⟩
    rw [eq] at a
    rcases mem_insert.mp a with rfl|a
    · exact nh (mem_union_left _ (mem_filter.mpr ⟨ha,ir⟩))
    obtain rfl := mem_singleton.mp a
    exact nh (mem_union_right _ (mem_filter.mpr ⟨ha,ir⟩))
  have only : ∀ s ∈ Z, ∀ i ∈ s, i ∈ S → i = x := by
    intro r h i ir is
    obtain ⟨ha,nh⟩ := mem_sdiff.mp h
    by_contra ne
    have a : i ∈ S.erase x := mem_erase.mpr ⟨ne,is⟩
    rw [eq] at a
    rcases mem_insert.mp a with rfl|a
    · exact nh (mem_union_left _ (mem_filter.mpr ⟨ha,ir⟩))
    obtain rfl := mem_singleton.mp a
    exact nh (mem_union_right _ (mem_filter.mpr ⟨ha,ir⟩))
  have si : Z.image (· ∪ S) ⊆ X ∩ Y := by
    intro u hu
    obtain ⟨r,h,rfl⟩ := mem_image.mp hu
    have a := uc _ (mem_sdiff.mp h).1 _ hs
    have sub : ({y,z} : Finset n) ⊆ S := eq ▸ erase_subset _ _
    exact mem_inter.mpr ⟨mem_filter.mpr ⟨a,mem_union_right _ (sub (by simp))⟩,
      mem_filter.mpr ⟨a,mem_union_right _ (sub (by simp))⟩⟩
  obtain ⟨s,hs',t,ht,ne,e⟩ := exists_ne_map_eq_of_card_image_lt
    ((card_le_card si).trans_lt strict)
  change s ∪ S = t ∪ S at e
  have one : ∀ s ∈ Z, ∀ t ∈ Z, s ∪ S = t ∪ S → ∀ i ∈ s, i ∉ t → i = x := by
    intro s h t _ e i hi nt
    have g : i ∈ t ∪ S := e ▸ mem_union_left _ hi
    exact only _ h _ hi ((mem_union.mp g).resolve_left nt)
  obtain ⟨r,h,u,k,f,xi,xr⟩ :
      ∃ r ∈ Z, ∃ u ∈ Z, r ∪ S = u ∪ S ∧ x ∈ u ∧ x ∉ r := by
    by_contra! hn
    apply ne
    apply Subset.antisymm
    · intro i hi
      by_contra q
      have ix := one _ hs' _ ht e _ hi q
      subst i
      exact q (hn _ ht _ hs' e.symm hi)
    · intro i hi
      by_contra q
      have ix := one _ ht _ hs' e.symm _ hi q
      subst i
      exact q (hn _ hs' _ ht e hi)
  refine ⟨r,forced _ h xr,?_⟩
  have g : insert x r = u := by
    ext i
    rw [mem_insert]
    constructor
    · rintro (rfl|hi)
      · exact xi
      by_contra nt
      exact xr ((one _ h _ k f _ hi nt) ▸ hi)
    · intro hi
      by_cases w : i ∈ r
      · exact Or.inr w
      exact Or.inl (one _ k _ h f.symm _ hi w)
  rw [g]
  exact (mem_sdiff.mp k).1

lemma exterior_single (uc : IsUnionClosed A) (he : ∅ ∈ A) (hr : Rare A)
    (hs : S ∈ A) (h3 : S.card = 3) {x : n} (hx : x ∈ S) :
    exterior A S ∪ {x} ∈ A := by
  obtain ⟨r,h,ha⟩ := pure_witness uc hr hs h3 hx
  have g := uc _ (exterior_mem (S:=S) uc he) _ ha
  rw [union_insert,union_eq_left.mpr (zero_sub h)] at g
  simpa using g

lemma exterior_cube (uc : IsUnionClosed A) (he : ∅ ∈ A) (hr : Rare A)
    (hs : S ∈ A) (h3 : S.card = 3) {b : Finset n} (hb : b ⊆ S) :
    exterior A S ∪ b ∈ A := by
  induction b using Finset.induction_on with
  | empty => simpa using (exterior_mem (S:=S) uc he)
  | @insert x b _ ih =>
    have a := exterior_single uc he hr hs h3 (hb (mem_insert_self _ _))
    have c := ih ((subset_insert _ _).trans hb)
    have g := uc _ a _ c
    have e : exterior A S ∪ {x} ∪ (exterior A S ∪ b) = exterior A S ∪ insert x b := by
      ext i
      simp only [mem_union,mem_insert,mem_singleton]
      tauto
    rwa [e] at g

lemma exterior_large (uc : IsUnionClosed A) (hr : Rare A)
    (hs : S ∈ A) (h3 : S.card = 3) : 3 ≤ (exterior A S).card := by
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < S.card by omega)
  obtain ⟨r,h,ha⟩ := pure_witness uc hr hs h3 hx
  have ne : r ≠ ∅ := by
    rintro rfl
    have := min_three uc hr ha (by simp)
    simp at this
  exact (min_three uc hr (mem_zero.mp h).1 ne).trans (card_le_card (zero_sub h))

def bases (A : Finset (Finset n)) (S : Finset n) := A.image (· \ S)
def singles (A : Finset (Finset n)) (S : Finset n) :=
  (band A S 1).filter fun r ↦ r \ S ∈ A
def sectionAt (A : Finset (Finset n)) (S : Finset n) (j : ℕ) (D : Finset n) :=
  (band A S j).filter fun r ↦ r \ S = D

lemma unit_split {r D : Finset n} (hr : r ∈ sectionAt A S 1 D) :
    ∃ x ∈ S, r ∩ S = {x} ∧ r = insert x D := by
  obtain ⟨⟨_,sz⟩,et⟩ := (show (r ∈ A ∧ (r ∩ S).card = 1) ∧ r \ S = D by
    simpa only [sectionAt,band,mem_filter] using hr)
  obtain ⟨x,ex⟩ := card_eq_one.mp sz
  have xm : x ∈ r ∩ S := by rw [ex]; simp
  refine ⟨x,(mem_inter.mp xm).2,ex,?_⟩
  have g := tail_split r S
  rw [et,ex,union_comm,singleton_union] at g
  exact g.symm

lemma section_one (uc : IsUnionClosed A) (D : Finset n) :
    (sectionAt A S 1 D).card ≤ (sectionAt A S 2 D).card + 1 := by
  rcases eq_empty_or_nonempty (sectionAt A S 1 D) with e|⟨r,hr⟩
  · simp [e]
  obtain ⟨x,hx,rx,er⟩ := unit_split hr
  rw [← card_erase_add_one hr]
  apply Nat.add_le_add_right
  have only : ∀ t ∈ (sectionAt A S 1 D).erase r, x ∉ t := by
    intro t ht hxt
    obtain ⟨ne,ht⟩ := mem_erase.mp ht
    obtain ⟨y,_,ty,et⟩ := unit_split ht
    have e : x = y := mem_singleton.mp (ty ▸ mem_inter.mpr ⟨hxt,hx⟩)
    exact ne (by rw [er,et,e])
  apply card_le_card_of_injOn (insert x)
  · intro t ht
    have nx := only _ ht
    have ht := (mem_erase.mp ht).2
    obtain ⟨y,_,ty,et⟩ := unit_split ht
    have xy : x ≠ y := by rintro rfl; exact nx (by rw [et]; simp)
    have eq : insert x t = r ∪ t := by rw [er,et]; ext i; simp; tauto
    rw [eq]
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨uc _ (mem_filter.mp (mem_filter.mp hr).1).1
      _ (mem_filter.mp (mem_filter.mp ht).1).1,?_⟩,?_⟩
    · rw [union_inter_distrib_right,rx,ty,singleton_union]
      simp [xy]
    · rw [union_sdiff_distrib,(mem_filter.mp hr).2,(mem_filter.mp ht).2,union_idempotent]
  intro s hs t ht e
  change insert x s = insert x t at e
  have z := congrArg (fun u : Finset n ↦ u.erase x) e
  simpa only [erase_insert (only _ hs), erase_insert (only _ ht)] using z

lemma section_cube (uc : IsUnionClosed A) (he : ∅ ∈ A) (hr : Rare A)
    (hs : S ∈ A) (h3 : S.card = 3) :
    (sectionAt A S 1 (exterior A S)).card ≤ (sectionAt A S 2 (exterior A S)).card := by
  apply card_le_card_of_injOn (fun r ↦ exterior A S ∪ (S \ r))
  · intro s h
    have sub : S \ s ⊆ S := sdiff_subset
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨exterior_cube uc he hr hs h3 sub,?_⟩,
      exterior_tail sub⟩
    have g : (s ∩ S).card = 1 := (mem_filter.mp (mem_filter.mp h).1).2
    rw [exterior_trace sub]
    have v := card_sdiff_add_card_inter S s
    rw [inter_comm] at v
    omega
  intro s h t k eq
  change exterior A S ∪ (S \ s) = exterior A S ∪ (S \ t) at eq
  have e := congrArg (· ∩ S) eq
  rw [exterior_trace sdiff_subset, exterior_trace sdiff_subset] at e
  apply equal_parts ((mem_filter.mp h).2.trans (mem_filter.mp k).2.symm)
  ext i
  have g : i ∈ S \ s ↔ i ∈ S \ t := by rw [e]
  simp only [mem_sdiff,mem_inter] at *
  tauto

lemma section_sum (A : Finset (Finset n)) (S : Finset n) (j : ℕ) :
    ∑ D ∈ bases A S, (sectionAt A S j D).card = (band A S j).card := by
  exact (card_eq_sum_card_fiberwise (t:=bases A S) (f:=(· \ S))
    (s:=band A S j) (fun _ hr ↦ mem_image_of_mem _ (mem_filter.mp hr).1)).symm

lemma section_budget (uc : IsUnionClosed A) (he : ∅ ∈ A) (hr : Rare A)
    (hs : S ∈ A) (h3 : S.card = 3) :
    (band A S 1).card+2 ≤ (band A S 2).card+(bases A S).card := by
  let C := exterior A S
  have cn : C ≠ ∅ := nonempty_iff_ne_empty.mp
    (card_pos.mp (lt_of_lt_of_le (by decide) (exterior_large uc hr hs h3)))
  have cm : C ∈ bases A S := mem_image.mpr ⟨C,exterior_mem uc he,
    sdiff_eq_self_of_disjoint exterior_disjoint⟩
  have em : ∅ ∈ bases A S := mem_image.mpr ⟨∅,he,empty_sdiff _⟩
  have point (D : Finset n) (_ : D ∈ bases A S) :
      (sectionAt A S 1 D).card+(if D=∅ then 1 else 0)+(if D=C then 1 else 0)
      ≤ (sectionAt A S 2 D).card+1 := by
    by_cases z : D = ∅
    · subst D
      have e : sectionAt A S 1 ∅ = ∅ := by
        refine eq_empty_of_forall_notMem ?_
        intro r h
        obtain ⟨x,_,_,rfl⟩ := unit_split h
        have p := min_three uc hr (mem_filter.mp (mem_filter.mp h).1).1 (by simp)
        simp at p
      simp [e,cn.symm]
    by_cases q : D = C
    · subst D
      simpa [z] using section_cube uc he hr hs h3
    simpa [z,q] using (section_one (S:=S) uc D)
  have g := sum_le_sum point
  simp only [sum_add_distrib,section_sum] at g
  simp [cm,em] at g
  omega

lemma is_full {r : Finset n} (h3 : S.card = 3) :
    r ∈ band A S 3 ↔ r ∈ A ∧ S ⊆ r := by
  rw [band,mem_filter]
  constructor
  · rintro ⟨ha,h⟩
    have eq : r ∩ S = S := eq_of_subset_of_card_le inter_subset_right (by omega)
    exact ⟨ha,inter_eq_right.mp eq⟩
  rintro ⟨ha,h⟩
  exact ⟨ha,by rw [inter_eq_right.mpr h,h3]⟩

lemma tail_image {r : Finset n} : (r ∪ S) \ S = r \ S := by simp [union_sdiff_distrib]

lemma bases_count (uc : IsUnionClosed A) (hs : S ∈ A) (h3 : S.card = 3) :
    (band A S 3).card = (bases A S).card := by
  have im : (band A S 3).image (· \ S) = bases A S := by
    apply Subset.antisymm (image_mono _ (filter_subset _ A))
    intro D hd
    obtain ⟨r,ha,rfl⟩ := mem_image.mp hd
    exact mem_image.mpr ⟨r∪S,(is_full h3).mpr ⟨uc _ ha _ hs,subset_union_right⟩,tail_image⟩
  rw [← im]
  symm
  apply card_image_of_injOn
  intro s h t k e
  apply equal_parts e
  rw [inter_eq_right.mpr ((is_full h3).mp h).2,inter_eq_right.mpr ((is_full h3).mp k).2]

lemma zero_le_bases (A : Finset (Finset n)) (S : Finset n) : band A S 0 ⊆ bases A S := by
  intro r h
  obtain ⟨ha,he⟩ := mem_zero.mp h
  exact mem_image.mpr ⟨r,ha,sdiff_eq_self_of_disjoint (disjoint_iff_inter_eq_empty.mpr he)⟩

lemma missing_singles (A : Finset (Finset n)) (h3 : S.card = 3) :
    (band A S 1).card ≤ (singles A S).card + 3*((bases A S).card - (band A S 0).card) := by
  have mk : (band A S 1 \ singles A S).card ≤ (S ×ˢ (bases A S \ band A S 0)).card := by
    apply card_le_card_of_surjOn (fun p ↦ insert p.1 p.2)
    intro r h
    obtain ⟨ha,hn⟩ := mem_sdiff.mp h
    obtain ⟨x,hx,_,er⟩ := unit_split (show r ∈ sectionAt A S 1 (r \ S)
      from mem_filter.mpr ⟨ha,rfl⟩)
    refine ⟨(x,r \ S), mem_product.mpr ⟨hx,mem_sdiff.mpr
       ⟨mem_image_of_mem _ (mem_filter.mp ha).1,?_⟩⟩,er.symm⟩
    exact fun h ↦ hn (mem_filter.mpr ⟨ha,(mem_zero.mp h).1⟩)
  rw [card_product,h3,card_sdiff_of_subset (zero_le_bases A S)] at mk
  have h := card_sdiff_add_card_eq_card (show singles A S ⊆ band A S 1 from filter_subset _ _)
  omega

lemma incidence_slice (A : Finset (Finset n)) (S : Finset n) :
    ∑ r ∈ A, (r ∩ S).card = ∑ i ∈ S, degree A i := by
  have eq : ∀ r ∈ A, (r ∩ S).card = ∑ i ∈ S, if i ∈ r then (1:ℕ) else 0 := by
    intro r _
    rw [← sum_filter]
    have te : S.filter (· ∈ r) = r ∩ S := by ext; simp [and_comm]
    simp [te]
  rw [sum_congr rfl eq,sum_comm]
  apply sum_congr rfl
  intro i _
  rw [← sum_filter]
  simp [degree]

lemma band_indicator (j : ℕ) :
    (band A S j).card = ∑ r ∈ A, (if (r ∩ S).card = j then 1 else 0) := by
  rw [← sum_filter]
  simp [band]

lemma band_totals (A : Finset (Finset n)) (h3 : S.card = 3) :
    (band A S 0).card + (band A S 1).card + (band A S 2).card + (band A S 3).card = A.card ∧
    (band A S 1).card + 2*(band A S 2).card + 3*(band A S 3).card = ∑ i ∈ S, degree A i := by
  rw [← incidence_slice]
  simp only [band_indicator,mul_sum,← sum_add_distrib]
  constructor
  · conv => rhs; rw [card_eq_sum_ones]
    apply sum_congr rfl
    intro r _
    have h := card_le_card (inter_subset_right (s₁:=r) (s₂:=S))
    rw [h3] at h
    interval_cases hz : (r ∩ S).card <;> norm_num [hz]
  · apply sum_congr rfl
    intro r _
    have h := card_le_card (inter_subset_right (s₁:=r) (s₂:=S))
    rw [h3] at h
    interval_cases hz : (r ∩ S).card <;> norm_num [hz]

lemma pure_counts (uc : IsUnionClosed A) (he : ∅ ∈ A) (hr : Rare A)
    (hs : S ∈ A) (h3 : S.card = 3) :
    ∃ t : ℕ, 5+2*t ≤ (band A S 0).card ∧
      (A.card-1)/2+2 ≤ (singles A S).card+(band A S 0).card+2*t := by
  refine ⟨(bases A S).card - (band A S 0).card,?_⟩
  have ab := section_budget uc he hr hs h3
  have low := missing_singles A h3
  have le := card_le_card (zero_le_bases A S)
  have eq := bases_count uc hs h3
  obtain ⟨cnt,deg⟩ := band_totals A h3
  have caps : (∑ i ∈ S, degree A i) ≤ 3*((A.card-1)/2) := by
    have ub : (∑ i ∈ S, degree A i) ≤ ∑ _ ∈ S, (A.card-1)/2 := by
      apply sum_le_sum
      intro i _
      have := hr i
      omega
    simpa [h3] using ub
  omega

/-- Residual rows containing the full triple and having a nonempty
exterior part that is itself a family member. -/
def mature (A : Finset (Finset n)) (S : Finset n) :=
  (band (remainder A) S 3).filter fun r ↦ r \ S ∈ A ∧ r \ S ≠ ∅

lemma mature_count (uc : IsUnionClosed A) (he : ∅ ∈ A) (hs : S ∈ A)
    (h3 : S.card = 3) :
    (band A S 0).card ≤ (mature A S).card + (exterior A S).card + 2 := by
  let C := exterior A S
  let F := mature A S ∪ C.image (floorRow A)
  have inc : (band A S 0).image (· ∪ S) ⊆ insert S (insert (C ∪ S) F) := by
    intro r hr
    obtain ⟨D,hd,rfl⟩ := mem_image.mp hr
    have dg : Disjoint D S := disjoint_iff_inter_eq_empty.mpr (mem_zero.mp hd).2
    have ha := (mem_zero.mp hd).1
    have hd' : D ⊆ C := zero_sub hd
    by_cases de : D = ∅
    · simp [de]
    refine mem_insert_of_mem ?_
    by_cases eq : D = C
    · exact mem_insert.mpr (Or.inl (by rw [eq]))
    have nc : ¬ C ⊆ D ∪ S := by
      intro sub
      apply eq
      exact Subset.antisymm hd' (fun i hi ↦
        (mem_union.mp (sub hi)).resolve_right (disjoint_left.mp exterior_disjoint hi))
    refine mem_insert_of_mem ?_
    by_cases u : D ∪ S ∈ canonical A
    · rcases mem_insert.mp u with e|u
      · exact False.elim (nc (e.symm ▸ exterior_sub))
      obtain ⟨x,_,h⟩ := mem_image.mp u
      have hm : x ∈ C := by
        by_contra nx
        apply nc
        rw [← h]
        exact floor_le (exterior_mem uc he) nx
      exact mem_union_right _ (mem_image.mpr ⟨_,hm,h⟩)
    refine mem_union_left _ (mem_filter.mpr ⟨(is_full h3).mpr
      ⟨mem_sdiff.mpr ⟨uc _ ha _ hs,u⟩,subset_union_right⟩,?_⟩)
    rw [tail_image,sdiff_eq_self_of_disjoint dg]
    exact ⟨ha,de⟩
  have inj : Set.InjOn (· ∪ S) (↑(band A S 0)) := by
    intro r hr t ht e
    change r ∪ S = t ∪ S at e
    have g := congrArg (· \ S) e
    rwa [tail_image,tail_image,sdiff_eq_self_of_disjoint
      (disjoint_iff_inter_eq_empty.mpr (mem_zero.mp hr).2),
      sdiff_eq_self_of_disjoint (disjoint_iff_inter_eq_empty.mpr (mem_zero.mp ht).2)] at g
  have h := card_le_card inc
  rw [card_image_of_injOn inj] at h
  have b : F.card ≤ (mature A S).card + C.card :=
    (card_union_le _ _).trans (Nat.add_le_add_left card_image_le _)
  have b₁ := card_insert_le S (insert (C ∪ S) F)
  have b₂ := card_insert_le (C ∪ S) F
  change _ ≤ (mature A S).card + C.card + 2
  omega

lemma floor_contains (uc : IsUnionClosed A) (he : ∅ ∈ A) (hr : Rare A)
    (hs : S ∈ A) (h3 : S.card = 3) (x : n) : S.erase x ⊆ floorRow A x := by
  intro y hy
  obtain ⟨ne,h⟩ := mem_erase.mp hy
  by_cases hx : x ∈ S
  · have g := exterior_single uc he hr hs h3 h
    have nx : x ∉ exterior A S := fun hg ↦ disjoint_left.mp exterior_disjoint hg hx
    exact floor_le g (by simp [nx,ne.symm]) (by simp)
  exact floor_le hs hx h

lemma thin_survives (uc : IsUnionClosed A) (he : ∅ ∈ A) (hr : Rare A)
    (hs : S ∈ A) (h3 : S.card = 3) {r : Finset n} (ha : r ∈ A)
    (h : (r ∩ S).card ≤ 1) : r ∈ remainder A := by
  refine mem_sdiff.mpr ⟨ha,?_⟩
  intro g
  rcases mem_insert.mp g with rfl|g
  · have sub : S ⊆ support A := fun _ hi ↦ mem_biUnion.mpr ⟨_,hs,hi⟩
    rw [inter_eq_right.mpr sub,h3] at h
    omega
  obtain ⟨x,_,rfl⟩ := mem_image.mp g
  have v := card_le_card (subset_inter (floor_contains uc he hr hs h3 x) (erase_subset _ _))
  have l : 2 ≤ (S.erase x).card := by
    by_cases w : x ∈ S
    · rw [card_erase_of_mem w,h3]
    rw [erase_eq_of_notMem w,h3]
    omega
  omega

lemma zero_survives (uc : IsUnionClosed A) (he : ∅ ∈ A) (hr : Rare A)
    (hs : S ∈ A) (h3 : S.card = 3) : band A S 0 ⊆ remainder A := by
  intro r ha
  obtain ⟨ha,e⟩ := mem_filter.mp ha
  exact thin_survives uc he hr hs h3 ha (by omega)

lemma single_survives (uc : IsUnionClosed A) (he : ∅ ∈ A) (hr : Rare A)
    (hs : S ∈ A) (h3 : S.card = 3) : singles A S ⊆ remainder A := by
  intro r ha
  obtain ⟨ha,e⟩ := mem_filter.mp (mem_filter.mp ha).1
  exact thin_survives uc he hr hs h3 ha e.le

lemma mature_sub : mature A S ⊆ remainder A :=
  fun _ h ↦ (mem_filter.mp (mem_filter.mp h).1).1

/-- The pure exterior bases, their single-trace lifts and the nontrivial
full-trace lifts left among the residual rows. -/
def core (A : Finset (Finset n)) (S : Finset n) :=
  (band A S 0 ∪ singles A S) ∪ mature A S

lemma core_sub (uc : IsUnionClosed A) (he : ∅ ∈ A) (hr : Rare A)
    (hs : S ∈ A) (h3 : S.card = 3) : core A S ⊆ remainder A :=
  union_subset (union_subset (zero_survives uc he hr hs h3)
    (single_survives uc he hr hs h3)) mature_sub

lemma empty_core (he : ∅ ∈ A) : ∅ ∈ core A S :=
  mem_union_left _ (mem_union_left _ (mem_zero.mpr ⟨he,empty_inter _⟩))

lemma core_parts : Disjoint (band A S 0) (singles A S) ∧
    Disjoint (band A S 0 ∪ singles A S) (mature A S) := by
  constructor
  · apply disjoint_left.mpr
    intro r h k
    have a : (r ∩ S).card = 0 := (mem_filter.mp h).2
    have b : (r ∩ S).card = 1 := (mem_filter.mp (mem_filter.mp k).1).2
    omega
  apply disjoint_left.mpr
  intro r h k
  have b : (r ∩ S).card = 3 := (mem_filter.mp (mem_filter.mp k).1).2
  rcases mem_union.mp h with h|h
  · have a : (r ∩ S).card = 0 := (mem_filter.mp h).2
    omega
  have a : (r ∩ S).card = 1 := (mem_filter.mp (mem_filter.mp h).1).2
  omega

lemma core_count (A : Finset (Finset n)) (S : Finset n) :
    (core A S).card = (band A S 0).card + (singles A S).card + (mature A S).card := by
  rw [core,card_union_of_disjoint core_parts.2,card_union_of_disjoint core_parts.1]

lemma core_trace (A : Finset (Finset n)) (S : Finset n) :
    (∑ r ∈ core A S, (r ∩ S).card) = (singles A S).card + 3*(mature A S).card := by
  have a : ∀ r ∈ band A S 0, (r ∩ S).card = 0 := fun _ h ↦ (mem_filter.mp h).2
  have b : ∀ r ∈ singles A S, (r ∩ S).card = 1 :=
    fun _ h ↦ (mem_filter.mp (mem_filter.mp h).1).2
  have c : ∀ r ∈ mature A S, (r ∩ S).card = 3 :=
    fun _ h ↦ (mem_filter.mp (mem_filter.mp h).1).2
  rw [core,sum_union core_parts.2,sum_union core_parts.1,
    sum_congr rfl a,sum_congr rfl b,sum_congr rfl c]
  simp [mul_comm]

lemma core_tail {r : Finset n} (ha : r ∈ core A S) : r \ S ∈ band A S 0 ∧
    (r ∩ S).card ≠ 2 ∧ ((r ∩ S).card = 3 → r \ S ≠ ∅) := by
  have mk : r \ S ∈ A → r \ S ∈ band A S 0 :=
    fun h ↦ mem_zero.mpr ⟨h,disjoint_iff_inter_eq_empty.mp sdiff_disjoint⟩
  rcases mem_union.mp ha with h|h
  · rcases mem_union.mp h with g|g
    · rw [sdiff_eq_self_of_disjoint (disjoint_iff_inter_eq_empty.mpr (mem_zero.mp g).2),
        (mem_zero.mp g).2]
      simp [g]
    obtain ⟨hh,h⟩ := mem_filter.mp g
    have z : (r ∩ S).card = 1 := (mem_filter.mp hh).2
    exact ⟨mk h,by omega,by omega⟩
  obtain ⟨hh,h,ne⟩ := mem_filter.mp h
  have z : (r ∩ S).card = 3 := (mem_filter.mp hh).2
  exact ⟨mk h,by omega,fun _ ↦ ne⟩

lemma core_view {r : Finset n} (ha : r ∈ core A S) :
    r ∩ exterior A S = r \ S ∧ r ⊆ exterior A S ∪ S := by
  have sub := zero_sub (core_tail ha).1
  constructor
  · ext i
    exact ⟨fun h ↦ mem_sdiff.mpr ⟨(mem_inter.mp h).1,disjoint_left.mp exterior_disjoint
      (mem_inter.mp h).2⟩, fun h ↦ mem_inter.mpr ⟨(mem_sdiff.mp h).1,sub h⟩⟩
  intro i hi
  by_cases h : i ∈ S
  · exact mem_union_right _ h
  exact mem_union_left _ (sub (mem_sdiff.mpr ⟨hi,h⟩))

lemma core_weight (A : Finset (Finset n)) (S : Finset n) :
    (∑ r ∈ core A S, r.card) =
    (∑ r ∈ core A S, (r ∩ exterior A S).card) + ((singles A S).card+3*(mature A S).card) := by
  rw [← core_trace,← sum_add_distrib]
  apply sum_congr rfl
  intro r h
  rw [(core_view h).1,card_sdiff_add_card_inter]

lemma core_min (uc : IsUnionClosed A) (he : ∅ ∈ A) (hr : Rare A)
    (hs : S ∈ A) (h3 : S.card = 3) {r : Finset n} (ha : r ∈ (core A S).erase ∅) :
    3 ≤ (r ∩ exterior A S).card := by
  obtain ⟨ne,ha⟩ := mem_erase.mp ha
  obtain ⟨h,_,hn⟩ := core_tail ha
  rw [(core_view ha).1]
  apply min_three uc hr (mem_zero.mp h).1
  intro z
  have g := (mem_sdiff.mp (core_sub uc he hr hs h3 ha)).1
  have p := min_three uc hr g ne
  have q := card_sdiff_add_card_inter r S
  have t := card_le_card (inter_subset_right (s₁:=r) (s₂:=S))
  rw [z,card_empty] at q
  exact hn (by omega) z
lemma sum_two_levels {B P : Finset (Finset n)} {f : Finset n → ℕ}
    {k K : ℕ} (hp : P ⊆ B) (hk : ∀ r ∈ B, k ≤ f r) (hK : ∀ r ∈ P, K ≤ f r) :
    k*B.card + K*P.card ≤ (∑ r ∈ B, f r) + k*P.card := by
  calc
    _ = (∑ _ ∈ B, k) + ∑ _ ∈ P, K := by simp [mul_comm]
    _ ≤ _ := by
      rw [← sum_sdiff hp (f:=fun _ ↦ k),← sum_sdiff hp (f:=f)]
      have h₁ := sum_le_sum (s:=B \ P) (f:=fun _ ↦ k) (g:=f)
        (fun _ h ↦ hk _ (mem_sdiff.mp h).1)
      have h₂ := sum_le_sum hK
      simp only [sum_const,smul_eq_mul] at *
      nlinarith only [h₁,h₂]

lemma residual_cap (sp : Separates A) (uc : IsUnionClosed A) (he : ∅ ∈ A)
    (hr : Rare A) (hn : (support A).Nonempty) {R : ℕ}
    (hR : R + (support A).card = (A.card-1)/2)
    {B : Finset (Finset n)} (hb : B ⊆ remainder A) (J : Finset n) :
    (∑ r ∈ B, (r ∩ J).card) ≤ J.card*R := by
  rw [incidence_slice]
  have h : (∑ i ∈ J, degree B i) ≤ ∑ _ ∈ J, R := by
    apply sum_le_sum
    intro i _
    have ld : degree B i ≤ degree (remainder A) i := card_le_card (filter_subset_filter _ hb)
    have p := peel_bound sp uc he hr hn i
    omega
  simpa using h

lemma residual_mass (sp : Separates A) (uc : IsUnionClosed A) (he : ∅ ∈ A)
    (hr : Rare A) (hn : (support A).Nonempty) {R : ℕ}
    (hR : R + (support A).card = (A.card-1)/2) :
    (∑ r ∈ remainder A, r.card) ≤ (support A).card*R := by
  have h := residual_cap sp uc he hr hn hR (B:=remainder A) Subset.rfl (support A)
  have eq : ∀ r ∈ remainder A, (r ∩ support A).card = r.card := by
    intro r hc
    have sub : r ⊆ support A :=
      fun _ hx ↦ mem_biUnion.mpr ⟨_,(mem_sdiff.mp hc).1,hx⟩
    rw [inter_eq_left.mpr sub]
  rwa [sum_congr rfl eq] at h


lemma support_split (hs : S ∈ A) (h3 : S.card = 3) :
    (exterior A S).card+3 ≤ (support A).card := by
  have sub : exterior A S ∪ S ⊆ support A :=
    union_subset exterior_sub (fun _ h ↦ mem_biUnion.mpr ⟨_,hs,h⟩)
  have h := card_le_card sub
  rwa [card_union_of_disjoint exterior_disjoint,h3] at h

/-- A row with fewer than three points seen on the triple plus its
disjoint support forces an additional large two-point lift. -/
lemma find_bonus (uc : IsUnionClosed A) (he : ∅ ∈ A) (hr : Rare A)
    (hs : S ∈ A) (h3 : S.card = 3) {r : Finset n} (ha : r ∈ A)
    (ne : r ≠ ∅) (low : (r ∩ (exterior A S ∪ S)).card < 3) :
    ∃ s ∈ remainder A \ core A S, s.card = (exterior A S).card+2 := by
  have g := min_three uc hr ha ne
  have miss : ¬ S ⊆ r := by
    intro ss
    have := card_le_card (subset_inter ss (subset_union_right (s₁:=exterior A S)))
    omega
  have out : ¬ r ⊆ exterior A S ∪ S := by
    intro sub
    rw [inter_eq_left.mpr sub] at low
    omega
  obtain ⟨i,hi,ni⟩ := not_subset.mp miss
  obtain ⟨z,hz,nz⟩ := not_subset.mp out
  let s := exterior A S ∪ S.erase i
  have hz' : z ∉ s := fun h ↦ nz (union_subset_union Subset.rfl (erase_subset _ _) h)
  have ni' : i ∉ s := by
    intro h
    rcases mem_union.mp h with e|e
    · exact disjoint_left.mp exterior_disjoint e hi
    exact notMem_erase _ _ e
  have hc : (S.erase i).card = 2 := by rw [card_erase_of_mem hi,h3]
  have cnt : s.card = (exterior A S).card + 2 := by
    rw [show s = exterior A S ∪ S.erase i by rfl,
      card_union_of_disjoint (Disjoint.mono_right (erase_subset _ _) exterior_disjoint),hc]
  refine ⟨s,mem_sdiff.mpr ⟨mem_sdiff.mpr
    ⟨exterior_cube uc he hr hs h3 (erase_subset _ _),?_⟩,?_⟩,cnt⟩
  · intro h
    rcases mem_insert.mp h with e|h
    · apply ni'
      rw [e]
      exact mem_biUnion.mpr ⟨_,hs,hi⟩
    obtain ⟨x,_,e⟩ := mem_image.mp h
    by_cases xeq : x = i
    · subst x
      apply hz'
      rw [← e]
      exact floor_le ha ni hz
    apply ni'
    rw [← e]
    exact floor_contains uc he hr hs h3 _ (mem_erase.mpr ⟨Ne.symm xeq,hi⟩)
  intro h
  apply (core_tail h).2.1
  rw [show s = exterior A S ∪ S.erase i by rfl,exterior_trace (erase_subset _ _),hc]

omit [DecidableEq n] in
lemma floor_sum {B : Finset (Finset n)} {f : Finset n → ℕ} {k : ℕ}
    (h : ∀ r ∈ B, k ≤ f r) : k*B.card ≤ ∑ r ∈ B, f r := by
  simpa [mul_comm] using sum_le_sum h

lemma outside_cost (sp : Separates A) (uc : IsUnionClosed A) (he : ∅ ∈ A)
    (hr : Rare A) (hn : (support A).Nonempty) (hs : S ∈ A) (h3 : S.card = 3)
    {R : ℕ} (hR : R + (support A).card = (A.card-1)/2) (u : (support A).card ≤ R) :
    let c := (exterior A S).card
    let d := (support A).card
    (∑ r ∈ core A S, r.card) + 3*(remainder A \ core A S).card +
      (if c+3<d then c-1 else 0) ≤ d*R := by
  let G := remainder A \ core A S
  let J := exterior A S ∪ S
  have inc := core_sub uc he hr hs h3
  have sub : G ⊆ A := fun _ h ↦ (mem_sdiff.mp (mem_sdiff.mp h).1).1
  have ne : ∀ r ∈ G, r ≠ ∅ :=
    fun _ h e ↦ (mem_sdiff.mp h).2 (e.symm ▸ empty_core he)
  have cd := support_split hs h3
  have co := exterior_large uc hr hs h3
  dsimp only
  by_cases low : ∀ r ∈ G, 3 ≤ (r ∩ J).card
  · have cap := residual_cap sp uc he hr hn hR (B:=remainder A) Subset.rfl J
    have sz : J.card = (exterior A S).card + 3 := by
      unfold J
      rw [card_union_of_disjoint exterior_disjoint,h3]
    have eq : ∀ r ∈ core A S, (r ∩ J).card = r.card :=
      fun _ h ↦ congrArg card (inter_eq_left.mpr (core_view h).2)
    rw [← sum_sdiff inc,sum_congr rfl eq,sz] at cap
    change (∑ r ∈ remainder A \ core A S, (r ∩ J).card) + (∑ r ∈ core A S, r.card) ≤ ((exterior A S).card+3)*R at cap
    have bound := floor_sum low
    unfold G at bound
    by_cases more : (exterior A S).card+3 < (support A).card
    · rw [if_pos more]
      have a := Nat.mul_le_mul_right R more
      rw [Nat.succ_mul] at a
      omega
    rw [if_neg more]
    have p := Nat.mul_le_mul_right R cd
    omega
  push Not at low
  obtain ⟨r,h,low⟩ := low
  obtain ⟨s,hm,sz⟩ := find_bonus uc he hr hs h3 (sub h) (ne _ h) low
  have ge : ∀ t ∈ G, 3 ≤ t.card := fun _ h ↦ min_three uc hr (sub h) (ne _ h)
  have v := sum_two_levels (singleton_subset_iff.mpr hm) ge
    (K:= (exterior A S).card+2) (by intro t ht; obtain rfl := mem_singleton.mp ht; exact sz.ge)
  rw [card_singleton] at v
  have cap := residual_mass sp uc he hr hn hR
  rw [← sum_sdiff inc] at cap
  split <;> omega

def rowExcess (P : Finset (Finset n)) := ∑ r ∈ P, (r.card-3)

/-- If every other triple has the same union with a fixed triple, the
family has at most four members. Only one level of the three-cube is used. -/
lemma common_small {T : Finset (Finset n)} (h : ∀ r ∈ T, r.card = 3)
    {r : Finset n} (hr : r ∈ T)
    (same : ∀ s ∈ T.erase r, ∀ t ∈ T.erase r, r ∪ s = r ∪ t) :
    T.card ≤ 4 := by
  rcases eq_empty_or_nonempty (T.erase r) with e|⟨s,hs⟩
  · have h := card_erase_add_one hr
    rw [e,card_empty] at h
    omega
  let k := 6 - (r ∪ s).card
  have le : (T.erase r).card ≤ (r.powersetCard k).card := by
    apply card_le_card_of_injOn (fun t ↦ t ∩ r)
    · intro t ht
      refine mem_powersetCard.mpr ⟨inter_subset_right,?_⟩
      have z := card_union_add_card_inter r t
      rw [h _ hr,h _ (mem_erase.mp ht).2,same _ ht _ hs, inter_comm] at z
      change (t ∩ r).card = 6 - (r ∪ s).card
      omega
    intro a ha b hb e
    apply equal_parts (S:=r) _ e
    rw [← tail_image,← tail_image (r:=b),union_comm a,union_comm b,same _ ha _ hb]
  rw [card_powersetCard,h _ hr] at le
  have c : Nat.choose 3 k ≤ 3 := (Nat.choose_le_middle k 3).trans (by decide)
  have z := card_erase_add_one hr
  omega

lemma larger_union {r s : Finset n} (hr : r.card = 3) (hs : s.card = 3)
    (ne : r ≠ s) : 4 ≤ (r ∪ s).card := by
  by_contra! low
  have a : r = r ∪ s := eq_of_subset_of_card_le subset_union_left (by omega)
  have b : s = r ∪ s := eq_of_subset_of_card_le subset_union_right (by omega)
  exact ne (a.trans b.symm)

lemma rowExcess_one {P : Finset (Finset n)} {C : Finset n}
    (hu : ∀ r ∈ P, ∀ s ∈ P, r ∪ s ∈ P ∨ r ∪ s = C)
    (hm : ∀ r ∈ P, 3 ≤ r.card) (hp : 5 ≤ P.card) : 1 ≤ rowExcess P := by
  by_contra! e
  have three : ∀ r ∈ P, r.card = 3 := by
    intro r hr
    have a : r.card-3 ≤ rowExcess P := single_le_sum (f := fun r : Finset n ↦ r.card-3)
      (fun _ _ ↦ Nat.zero_le _) hr
    have := hm _ hr
    omega
  obtain ⟨r,hr⟩ := card_pos.mp (show 0 < P.card by omega)
  have all : ∀ s ∈ P.erase r, r ∪ s = C := by
    intro s hs
    obtain ⟨ne,hs⟩ := mem_erase.mp hs
    refine (hu _ hr _ hs).resolve_left ?_
    intro z
    have v := larger_union (three _ hr) (three _ hs) (Ne.symm ne)
    have := three _ z
    omega
  have := common_small three hr (fun s h t k ↦ (all _ h).trans (all _ k).symm)
  omega

/-- A family of seven or more proper, nonempty rows on at least eight
points pays four units of excess above three per row in total. -/
lemma rowExcess_four {P : Finset (Finset n)} {C : Finset n}
    (hu : ∀ r ∈ P, ∀ s ∈ P, r ∪ s ∈ P ∨ r ∪ s = C)
    (hm : ∀ r ∈ P, 3 ≤ r.card) (hp : 7 ≤ P.card) (hc : 8 ≤ C.card) :
    4 ≤ rowExcess P := by
  by_contra! bad
  let Q := P.filter fun r ↦ 4 ≤ r.card
  let T := P \ Q
  have three : ∀ r ∈ T, r.card = 3 := by
    intro r hr
    obtain ⟨ha,hn⟩ := mem_sdiff.mp hr
    have := hm _ ha
    have g : ¬ 4 ≤ r.card := fun e ↦ hn (mem_filter.mpr ⟨ha,e⟩)
    omega
  have floor : ∀ r ∈ Q, 1 ≤ r.card-3 := by
    intro r h
    have g : 4 ≤ r.card := (mem_filter.mp h).2
    omega
  have caps : rowExcess Q ≤ 3 :=
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ ↦ Nat.zero_le _)).trans
      (Nat.le_of_lt_succ bad)
  have tight : Q.card ≤ 3 := by
    have lo : 1*Q.card ≤ rowExcess Q := floor_sum floor
    omega
  have cnt : T.card + Q.card = P.card := card_sdiff_add_card_eq_card (filter_subset _ _)
  have step : ∀ r ∈ P, ∀ s ∈ P, r.card + s.card ≤ 7 → r ∪ s ∈ P := by
    intro r hr s hs ub
    refine (hu _ hr _ hs).resolve_right ?_
    intro eq
    have a := card_union_le r s
    rw [eq] at a
    omega
  have into : ∀ r ∈ T, ∀ s ∈ T.erase r, r ∪ s ∈ Q := by
    intro r hr s hs
    obtain ⟨ne,hs⟩ := mem_erase.mp hs
    refine mem_filter.mpr ⟨step _ (mem_sdiff.mp hr).1 _ (mem_sdiff.mp hs).1
      (by rw [three _ hr,three _ hs]; omega),larger_union (three _ hr) (three _ hs) (Ne.symm ne)⟩
  have sparse : Q.card ≤ 2 := by
    by_contra! tiny
    have all : ∀ q ∈ Q, q.card = 4 := by
      intro q hq
      have h := floor_sum (B:=Q.erase q) (f:=fun r ↦ r.card-3)
        (fun r h ↦ floor _ (mem_erase.mp h).2)
      have he := card_erase_add_one hq
      have v : 4 ≤ q.card := (mem_filter.mp hq).2
      unfold rowExcess at caps
      rw [← sum_erase_add _ _ hq] at caps
      omega
    have inc : ∀ r ∈ T, ∀ q ∈ Q, r ⊆ q := by
      intro r hr q hq
      have ha := all _ hq
      have hm : r ∪ q ∈ Q := mem_filter.mpr ⟨step _ (mem_sdiff.mp hr).1
        _ (mem_filter.mp hq).1 (by rw [three _ hr,ha]),
        ha.ge.trans (card_le_card subset_union_right)⟩
      have eq := eq_of_subset_of_card_le subset_union_right
        (show (r ∪ q).card ≤ q.card by rw [ha,all _ hm])
      exact union_eq_right.mp eq.symm
    obtain ⟨r,hr,s,hs,ne⟩ := one_lt_card.mp (show 1 < T.card by omega)
    have ub : Q.card ≤ 1 := by
      have fixed : ∀ q ∈ Q, r ∪ s = q := by
        intro q hq
        exact eq_of_subset_of_card_le (union_subset (inc _ hr _ hq) (inc _ hs _ hq))
          ((all _ hq).le.trans (larger_union (three _ hr) (three _ hs) ne))
      exact card_le_one.mpr fun _ h _ k ↦ (fixed _ h).symm.trans (fixed _ k)
    omega
  have enough : 5 ≤ T.card := by omega
  have fixed : ∀ r ∈ T, ∀ q ∈ Q, r ⊆ q := by
    intro r hr q hq
    by_contra no
    have one : (Q.erase q).card ≤ 1 := by rw [card_erase_of_mem hq]; omega
    have hit : ∀ s ∈ T.erase r, r ∪ s ∈ Q.erase q :=
      fun s h ↦ mem_erase.mpr ⟨fun e ↦ no (e ▸ subset_union_left),into _ hr _ h⟩
    have v := common_small three hr
      (fun _ h _ k ↦ card_le_one.mp one _ (hit _ h) _ (hit _ k))
    omega
  obtain ⟨r,hr⟩ := card_pos.mp (show 0 < T.card by omega)
  have v := common_small three hr (by
    intro s hs t ht
    apply Subset.antisymm
    · exact union_subset (fixed _ hr _ (into _ hr _ ht))
        (fixed _ (mem_erase.mp hs).2 _ (into _ hr _ ht))
    · exact union_subset (fixed _ hr _ (into _ hr _ hs))
        (fixed _ (mem_erase.mp ht).2 _ (into _ hr _ hs)))
  omega

/-- The proper nonempty rows that avoid the triple. -/
def innerRows (A : Finset (Finset n)) (S : Finset n) :=
  ((band A S 0).erase ∅).erase (exterior A S)

lemma inner_estimate (uc : IsUnionClosed A) (he : ∅ ∈ A) (hr : Rare A)
    (hs : S ∈ A) (h3 : S.card = 3) :
    let P := innerRows A S
    (7 ≤ (band A S 0).card → 1 ≤ rowExcess P) ∧
    (9 ≤ (band A S 0).card → 8 ≤ (exterior A S).card → 4 ≤ rowExcess P) := by
  let P := innerRows A S
  have hm : ∀ r ∈ P, 3 ≤ r.card := by
    intro r h
    obtain ⟨ne,ha⟩ := mem_erase.mp (mem_erase.mp h).2
    exact min_three uc hr (mem_zero.mp ha).1 ne
  have hu : ∀ r ∈ P, ∀ s ∈ P, r ∪ s ∈ P ∨ r ∪ s = exterior A S := by
    intro r h s k
    obtain ⟨ne,ha⟩ := mem_erase.mp (mem_erase.mp h).2
    obtain ⟨_,ka⟩ := mem_erase.mp (mem_erase.mp k).2
    by_cases e : r ∪ s = exterior A S
    · exact Or.inr e
    refine Or.inl (mem_erase.mpr ⟨e,mem_erase.mpr ⟨?_,mem_zero.mpr
      ⟨uc _ (mem_zero.mp ha).1 _ (mem_zero.mp ka).1,?_⟩⟩⟩)
    · intro a
      exact ne (subset_empty.mp (a ▸ subset_union_left))
    rw [union_inter_distrib_right,(mem_zero.mp ha).2,(mem_zero.mp ka).2,empty_union]
  have z : ∅ ∈ band A S 0 := mem_zero.mpr ⟨he,empty_inter _⟩
  have cn := exterior_large uc hr hs h3
  have cm : exterior A S ∈ (band A S 0).erase ∅ :=
    mem_erase.mpr ⟨nonempty_iff_ne_empty.mp (card_pos.mp (by omega)),
      mem_zero.mpr ⟨exterior_mem uc he,disjoint_iff_inter_eq_empty.mp exterior_disjoint⟩⟩
  have e : P.card+2 = (band A S 0).card := by
    unfold P innerRows
    rw [card_erase_of_mem cm,card_erase_of_mem z]
    have := card_erase_add_one z
    have := card_erase_add_one cm
    omega
  unfold P at e
  exact ⟨fun _ ↦ rowExcess_one hu hm (by omega),fun _ hc ↦ rowExcess_four hu hm (by omega) hc⟩

lemma core_lower_refined (uc : IsUnionClosed A) (he : ∅ ∈ A) (hr : Rare A)
    (hs : S ∈ A) (h3 : S.card = 3) :
    3*(core A S).card + 4*(exterior A S).card + rowExcess (innerRows A S) ≤
      (∑ r ∈ core A S, (r ∩ exterior A S).card)+15 := by
  let C := exterior A S
  let Q := insert C (S.image fun x ↦ C ∪ {x})
  have ne : C ≠ ∅ := nonempty_iff_ne_empty.mp
    (card_pos.mp (lt_of_lt_of_le (by decide) (exterior_large uc hr hs h3)))
  have ca : C ∈ A := exterior_mem uc he
  have tr : ∀ x ∈ S, (C ∪ {x}) ∩ S = {x} :=
    fun _ hx ↦ exterior_trace (singleton_subset_iff.mpr hx)
  have size : Q.card = 4 := by
    have inj : Set.InjOn (fun x ↦ C ∪ {x}) ↑S := by
      intro x hx y hy e
      have eq : ({x} : Finset n) = {y} := by
        rw [← tr x hx,← tr y hy]
        exact congrArg (· ∩ S) e
      simpa using eq
    have fresh : C ∉ S.image (fun x ↦ C ∪ {x}) := by
      intro h
      obtain ⟨x,hx,e⟩ := mem_image.mp h
      have h := tr _ hx
      rw [e,disjoint_iff_inter_eq_empty.mp exterior_disjoint] at h
      simp at h
    unfold Q
    rw [card_insert_of_notMem fresh,card_image_of_injOn inj,h3]
  have sub : Q ⊆ (core A S).erase ∅ := by
    intro r h
    rcases mem_insert.mp h with rfl|h
    · exact mem_erase.mpr ⟨ne,mem_union_left _ (mem_union_left _
        (mem_zero.mpr ⟨ca,disjoint_iff_inter_eq_empty.mp exterior_disjoint⟩))⟩
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    refine mem_erase.mpr ⟨by simp,mem_union_left _ (mem_union_right _ ?_)⟩
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨exterior_single uc he hr hs h3 hx,?_⟩,?_⟩
    · rw [tr x hx,card_singleton]
    · rw [exterior_tail (singleton_subset_iff.mpr hx)]
      exact ca
  have exact_C : ∀ r ∈ Q, C.card ≤ (r ∩ C).card := by
    intro r h
    apply card_le_card
    refine subset_inter ?_ Subset.rfl
    rcases mem_insert.mp h with rfl|h
    · exact Subset.rfl
    obtain ⟨x,_,rfl⟩ := mem_image.mp h
    exact subset_union_left
  let P := innerRows A S
  let B := (core A S).erase ∅
  have pc : ∀ r ∈ P, r ⊆ C :=
    fun _ h ↦ zero_sub (mem_erase.mp (mem_erase.mp h).2).2
  have pin : P ⊆ B := by
    intro r h
    obtain ⟨n,h⟩ := mem_erase.mp (mem_erase.mp h).2
    exact mem_erase.mpr ⟨n,mem_union_left _ (mem_union_left _ h)⟩
  have gap : Q ⊆ B \ P := by
    intro r h
    refine mem_sdiff.mpr ⟨sub h,?_⟩
    intro p
    have eq : r = C := eq_of_subset_of_card_le (pc _ p)
      ((exact_C _ h).trans (card_le_card inter_subset_left))
    exact (mem_erase.mp p).1 eq
  have ev : 3*P.card+rowExcess P = ∑ r ∈ P, (r ∩ C).card := by
    rw [show 3*P.card = ∑ _ ∈ P, (3:ℕ) by simp [mul_comm],rowExcess,← sum_add_distrib]
    apply sum_congr rfl
    intro r h
    obtain ⟨n,h₀⟩ := mem_erase.mp (mem_erase.mp h).2
    have p := min_three uc hr (mem_zero.mp h₀).1 n
    rw [inter_eq_left.mpr (pc _ h)]
    omega
  have wa := sum_two_levels gap (f:=fun r ↦ (r ∩ C).card)
    (fun _ h ↦ core_min uc he hr hs h3 (mem_sdiff.mp h).1) exact_C
  have ez : ∅ ∈ core A S := empty_core he
  have ec := card_erase_add_one ez
  rw [size] at wa
  have eq := card_sdiff_add_card_eq_card pin
  rw [← sum_erase_add _ _ ez,empty_inter,card_empty,← sum_sdiff pin,← ev]
  change B.card + 1 = (core A S).card at ec
  change 3*(core A S).card + 4*C.card + rowExcess P ≤
    (∑ r ∈ B \ P, (r ∩ C).card) + (3*P.card+rowExcess P) + 0 + 15
  omega

lemma budget_impossible {m d R c h t a f : ℕ}
    (hd : 7 ≤ d) (hm : m ≤ 48) (hsize : 4*d+1 < m)
    (r : R+d = (m-1)/2) (hc : 3 ≤ c) (hc' : c+3 ≤ d)
    (hh : 5+2*t ≤ h) (ha : (m-1)/2+2 ≤ a+h+2*t)
    (hf : h ≤ f+c+2)
    (hC : 3*(h+a+f)+4*c ≤ c*R+15)
    (hT : 3*(m-d-2)+4*c+a+3*f+(if c+3 < d then c-1 else 0) ≤ d*R+12) :
    False := by
  have : d ≤ 11 := by omega
  have u : c*R ≤ c*(23-d) := Nat.mul_le_mul_left c (by omega)
  interval_cases d <;> split at hT <;> omega
lemma strengthened_numeric {m d R c h t a f u : ℕ}
    (hd : 7 ≤ d) (hm : m = 49) (hsize : 4*d+1 < m)
    (r : R+d = (m-1)/2) (hc : 3 ≤ c) (hc' : c+3 ≤ d)
    (hh : 5+2*t ≤ h) (ha : (m-1)/2+2 ≤ a+h+2*t)
    (hf : h ≤ f+c+2)
    (hC : 3*(h+a+f)+4*c+u ≤ c*R+15)
    (hT : 3*(m-d-2)+4*c+a+3*f+u+(if c+3 < d then c-1 else 0) ≤ d*R+12)
    (h₁ : 7 ≤ h → 1 ≤ u) (h₄ : 9 ≤ h → 8 ≤ c → 4 ≤ u) : False := by
  have : d ≤ 11 := by omega
  have v : c*R ≤ c*(24-d) := Nat.mul_le_mul_left c (by omega)
  interval_cases d <;> split at hT <;> omega

lemma needs_triple49 {m d R : ℕ} (hd : 7 ≤ d) (hm : m ≤ 49) (h : 4*d+1 < m)
    (r : R+d = (m-1)/2) (a : 4*(m-d-2) ≤ d*R) : False := by
  have : d ≤ 11 := by omega
  interval_cases d <;> omega


lemma triple_necessary49 (sp : Separates A) (uc : IsUnionClosed A) (he : ∅ ∈ A)
    (hr : Rare A) (hn : (support A).Nonempty) {R : ℕ}
    (hR : R + (support A).card = (A.card-1)/2) (hm : A.card ≤ 49) :
    ∃ S ∈ A, S.card = 3 := by
  by_contra! no
  have hd := at_least_seven uc he hr hn
  have four := separating_four sp uc he hr hn
  have e := empty_survives he hr hn (by omega)
  have mass := residual_mass sp uc he hr hn hR
  have a := remainder_card uc he sp
  have eq : ((remainder A).erase ∅).card = A.card - (support A).card - 2 := by
    rw [card_erase_of_mem e]
    omega
  have b : ∀ r ∈ (remainder A).erase ∅, 4 ≤ r.card := by
    intro r h
    obtain ⟨ne,h⟩ := mem_erase.mp h
    have hr' := (mem_sdiff.mp h).1
    have := min_three uc hr hr' ne
    have := no _ hr'
    omega
  have bound := floor_sum b
  rw [eq] at bound
  rw [← sum_erase_add _ _ e,card_empty,Nat.add_zero] at mass
  exact needs_triple49 hd hm four hR (bound.trans mass)

/-- The exterior incidence inequalities for any triple in a separating
counterexample. -/
theorem refined_restrictions (sp : Separates A) (uc : IsUnionClosed A) (he : ∅ ∈ A)
    (hr : Rare A) (hn : (support A).Nonempty) (hs : S ∈ A) (h3 : S.card = 3)
    {R : ℕ} (hR : R + (support A).card = (A.card-1)/2) :
    let c := (exterior A S).card
    let d := (support A).card
    let a := (singles A S).card
    let f := (mature A S).card
    let h := (band A S 0).card
    let u := rowExcess (innerRows A S)
    3*(h+a+f)+4*c+u ≤ c*R+15 ∧
      3*(A.card-d-2)+4*c+a+3*f+u+(if c+3 < d then c-1 else 0) ≤ d*R+12 := by
  have hd := separating_four sp uc he hr hn
  have cu := core_sub uc he hr hs h3
  have c := core_lower_refined uc he hr hs h3
  have co := core_count A S
  have top := residual_cap sp uc he hr hn hR cu (exterior A S)
  have cnt := remainder_card uc he sp
  have g := outside_cost sp uc he hr hn hs h3 hR (by omega)
  dsimp only at g ⊢
  rw [core_weight] at g
  have gap := card_sdiff_add_card_eq_card cu
  constructor <;> omega

/-- A separating family with the empty row and no abundant point must
have at least fifty rows. -/
theorem through_forty_nine (sp : Separates A) (uc : IsUnionClosed A) (he : ∅ ∈ A)
    (hr : Rare A) (hn : (support A).Nonempty) : 50 ≤ A.card := by
  by_contra! small
  have hd := at_least_seven uc he hr hn
  have four := separating_four sp uc he hr hn
  let R := (A.card-1)/2 - (support A).card
  have hr' : R + (support A).card = (A.card-1)/2 := by unfold R; omega
  have hm : A.card ≤ 49 := by omega
  obtain ⟨S,hs,h3⟩ := triple_necessary49 sp uc he hr hn hr' hm
  obtain ⟨t,hh,ha⟩ := pure_counts uc he hr hs h3
  obtain ⟨hC,hT⟩ := refined_restrictions sp uc he hr hn hs h3 hr'
  obtain ⟨h₁,h₄⟩ := inner_estimate uc he hr hs h3
  by_cases e : A.card = 49
  · exact strengthened_numeric hd e four hr' (exterior_large uc hr hs h3) (support_split hs h3)
      hh ha (mature_count uc he hs h3) hC hT h₁ h₄
  exact budget_impossible hd (by omega) four hr' (exterior_large uc hr hs h3) (support_split hs h3)
    hh ha (mature_count uc he hs h3) (by omega) (by omega)

theorem augmented49 [Nonempty n] (ha : A ≠ {∅}) (uc : IsUnionClosed A)
    (hm : (insert ∅ A).card ≤ 49) :
    ∃ i : n, (1 / 2 : ℚ) * #A ≤ #{x ∈ A | i ∈ x} := by
  by_contra bad
  obtain ⟨B,buc,be,br,bsp,bc,bn,_⟩ := reduce uc ha bad
  have big := through_forty_nine bsp buc be br bn
  omega

lemma min_erase_closed (uc : IsUnionClosed A) {r : Finset n}
    (mi : ∀ s ∈ A, r.card ≤ s.card) : IsUnionClosed (A.erase r) := by
  intro s hs t ht
  obtain ⟨ne,hs⟩ := mem_erase.mp hs
  refine mem_erase.mpr ⟨?_,uc _ hs _ (mem_erase.mp ht).2⟩
  intro e
  apply ne
  exact eq_of_subset_of_card_le (e ▸ subset_union_left) (mi _ hs)

lemma case49 [Nonempty n] (ha : A ≠ {∅}) (uc : IsUnionClosed A)
    (hm : A.card ≤ 49) :
    ∃ i : n, (1 / 2 : ℚ) * #A ≤ #{x ∈ A | i ∈ x} := by
  by_cases h : A.card ≤ 48
  · exact augmented49 ha uc ((card_insert_le _ _).trans (by omega))
  have sz : A.card = 49 := by omega
  by_cases he : ∅ ∈ A
  · exact augmented49 ha uc (by rw [insert_eq_of_mem he,sz])
  obtain ⟨r,hr,mi⟩ := exists_min_image A card (card_pos.mp (by omega))
  let B := A.erase r
  let C := insert ∅ B
  have bc := min_erase_closed uc mi
  have eq : C.card = A.card := by
    have ne : ∅ ∉ B := fun h ↦ he (mem_erase.mp h).2
    rw [show C = insert ∅ B from rfl,card_insert_of_notMem ne]
    exact card_erase_add_one hr
  have cc : IsUnionClosed C := by
    intro s hs t ht
    rcases mem_insert.mp hs with rfl|hs
    · simpa using ht
    rcases mem_insert.mp ht with rfl|ht
    · rw [union_empty]; exact mem_insert_of_mem hs
    exact mem_insert_of_mem (bc _ hs _ ht)
  have ce : C ≠ {∅} := by intro e; rw [e,card_singleton] at eq; omega
  obtain ⟨i,hi⟩ := augmented49 ce cc (by
    rw [insert_eq_of_mem (show ∅ ∈ C from mem_insert_self _ _),eq,sz])
  have sub : C.filter (i ∈ ·) ⊆ A.filter (i ∈ ·) := by
    intro s hs
    obtain ⟨hc,hi⟩ := mem_filter.mp hs
    rcases mem_insert.mp hc with rfl|hb
    · simp at hi
    exact mem_filter.mpr ⟨(mem_erase.mp hb).2,hi⟩
  rw [eq] at hi
  exact ⟨i,hi.trans (by exact_mod_cast card_le_card sub)⟩

/-- Frankl's half-frequency conclusion through 50 rows. -/
theorem union_closed_50 [Nonempty n] (ha : A ≠ {∅}) (uc : IsUnionClosed A)
    (hm : A.card ≤ 50) :
    ∃ i : n, (1 / 2 : ℚ) * #A ≤ #{x ∈ A | i ∈ x} := by
  by_cases h : A.card < 50
  · exact case49 ha uc (by omega)
  have eq : A.card = 50 := by omega
  obtain ⟨r,hr,mi⟩ := exists_min_image A card (card_pos.mp (by omega))
  have sz : (A.erase r).card = 49 := by rw [card_erase_of_mem hr,eq]
  have nc : A.erase r ≠ {∅} := by
    intro e
    rw [e,card_singleton] at sz
    omega
  have uc' := min_erase_closed uc mi
  obtain ⟨i,hi⟩ := case49 nc uc' sz.le
  rw [sz] at hi
  have z : (49:ℚ) ≤ 2 * (((A.erase r).filter (i ∈ ·)).card:ℚ) := by linarith
  have z' : 49 ≤ 2 * ((A.erase r).filter (i ∈ ·)).card := by exact_mod_cast z
  have le := card_le_card (filter_subset_filter (i ∈ ·) (erase_subset r A))
  have q : (25:ℚ) ≤ ((A.filter (i ∈ ·)).card:ℚ) := by
    exact_mod_cast (show 25 ≤ (A.filter (i ∈ ·)).card by omega)
  exact ⟨i,by rw [eq]; linarith⟩

/-- The solved 50-row variant of the Frontier statement. -/
theorem family_card [Nonempty n]
    (h_ne_singleton_empty : A ≠ {∅})
    (h_union_closed : IsUnionClosed A)
    (hA : #A ≤ 50) :
    ∃ i : n, (1 / 2 : ℚ) * #A ≤ #{x ∈ A | i ∈ x} :=
  union_closed_50 h_ne_singleton_empty h_union_closed hA

end FranklTrace

/-
# The case of nine distinct nonzero columns

Triple fibres and rank incidences yield a proof through nine columns with
no limit on the number of rows. The fifty-row result is used when ruling
out triple-free families.
-/
namespace FranklTrace
open Finset UnionClosed
variable {n : Type*} [DecidableEq n] {A : Finset (Finset n)} {S : Finset n}

lemma fibre_eight (uc : IsUnionClosed A) (hr : Rare A)
    (hs : S ∈ A) (h3 : S.card = 3) (D : Finset n) (hd : D ∈ bases A S) :
    7*(A.filter (fun r ↦ r \ S = D)).card ≤
       (∑ r ∈ A.filter (fun r ↦ r \ S = D), (r.card + 2*(r ∩ S).card)) +
       (if D = ∅ then 5 else 0) := by
  let F := A.filter fun r ↦ r \ S = D
  have eq (j : ℕ) : band F S j = sectionAt A S j D := by
    ext r
    simp only [F,band,sectionAt,mem_filter]
    tauto
  have unit := section_one (S:=S) uc D
  rw [← eq,← eq] at unit
  have cap : (band F S 1).card ≤ 3 := by
    rw [eq,← h3]
    apply card_le_card_of_surjOn (fun x ↦ insert x D)
    intro r h
    obtain ⟨x,hx,_,e⟩ := unit_split (show r ∈ sectionAt A S 1 D from h)
    exact ⟨x,hx,e.symm⟩
  have top : 1 ≤ (band F S 3).card := by
    obtain ⟨r,ha,e⟩ := mem_image.mp hd
    exact card_pos.mpr ⟨r∪S,(is_full h3).mpr
      ⟨mem_filter.mpr ⟨uc _ ha _ hs,(tail_image (r:=r) (S:=S)).trans e⟩,subset_union_right⟩⟩
  have bottom : (band F S 0).card ≤ 1 := by
    apply card_le_one.mpr
    intro r h t k
    exact equal_parts ((mem_filter.mp (mem_zero.mp h).1).2.trans
      (mem_filter.mp (mem_zero.mp k).1).2.symm) ((mem_zero.mp h).2.trans (mem_zero.mp k).2.symm)
  have rank : ∀ r ∈ F, r.card = D.card+(r ∩ S).card := by
    intro r h
    have e : r \ S = D := (mem_filter.mp h).2
    rw [← e,card_sdiff_add_card_inter]
  have lower : 0 < (band F S 0).card → D ≠ ∅ → 3 ≤ D.card := by
    intro h ne
    obtain ⟨r,g⟩ := card_pos.mp h
    obtain ⟨ha,h₀⟩ := mem_zero.mp g
    obtain ⟨ha,e⟩ := mem_filter.mp ha
    rw [sdiff_eq_self_of_disjoint (disjoint_iff_inter_eq_empty.mpr h₀)] at e
    exact min_three uc hr (e ▸ ha) ne
  have nonempty : 0 < (band F S 1).card → 2 ≤ D.card := by
    intro h
    obtain ⟨r,g⟩ := card_pos.mp h
    obtain ⟨ha,z⟩ := mem_filter.mp g
    have a := rank _ ha
    have b := min_three uc hr (mem_filter.mp ha).1
      (by intro e; rw [e,empty_inter,card_empty] at z; omega)
    omega
  have pair : D = ∅ → (band F S 2).card = 0 := by
    intro h
    apply card_eq_zero.mpr
    refine eq_empty_of_forall_notMem ?_
    intro r g
    obtain ⟨ha,z⟩ := mem_filter.mp g
    have a := rank _ ha
    have b := min_three uc hr (mem_filter.mp ha).1
      (by intro e; rw [e,empty_inter,card_empty] at z; omega)
    rw [h,card_empty] at a
    omega
  have score : (∑ r ∈ F, (r.card + 2*(r ∩ S).card)) =
      D.card*F.card + 3*(∑ i ∈ S, degree F i) := by
    rw [sum_add_distrib,sum_congr rfl rank,sum_add_distrib,← mul_sum,incidence_slice]
    simp only [sum_const,smul_eq_mul]
    ring
  obtain ⟨cnt,deg⟩ := band_totals F h3
  change 7*F.card ≤ (∑ r ∈ F, (r.card + 2*(r ∩ S).card)) + _
  rw [score]
  split
  next e =>
    have := pair e
    rw [e,card_empty,zero_mul]
    rw [e,card_empty] at nonempty
    omega
  next e =>
    have p := card_pos.mpr (nonempty_iff_ne_empty.mpr e)
    by_cases h : 3 ≤ D.card
    · have := Nat.mul_le_mul_right F.card h
      omega
    have z₀ : (band F S 0).card = 0 := Nat.eq_zero_of_not_pos (fun g ↦ h (lower g e))
    by_cases q : 2 ≤ D.card
    · have := Nat.mul_le_mul_right F.card q
      omega
    have z₁ : (band F S 1).card = 0 := Nat.eq_zero_of_not_pos (fun g ↦ q (nonempty g))
    have := Nat.mul_le_mul_right F.card (show 1 ≤ D.card by omega)
    omega

lemma triple_weight (uc : IsUnionClosed A) (he : ∅ ∈ A) (hr : Rare A)
    (hs : S ∈ A) (h3 : S.card = 3) :
    7*A.card ≤ (∑ i ∈ support A, degree A i) + 2*(∑ i ∈ S, degree A i) + 5 := by
  have h := sum_le_sum (fibre_eight uc hr hs h3)
  have incl : ∀ r ∈ A, r \ S ∈ bases A S := fun r h ↦ mem_image_of_mem _ h
  have e : ∅ ∈ bases A S := mem_image.mpr ⟨∅,he,empty_sdiff _⟩
  have c := card_eq_sum_card_fiberwise (s:=A) (t:=bases A S) (f:=(· \ S)) incl
  rw [← mul_sum,← c,sum_add_distrib, sum_fiberwise_of_maps_to incl] at h
  rw [sum_add_distrib,← mul_sum, incidence_slice,incidence] at h
  simpa [e] using h

lemma cap_sum (hr : Rare A) (J : Finset n) :
    (∑ i ∈ J, degree A i) ≤ J.card*((A.card-1)/2) := by
  have h : (∑ i ∈ J, degree A i) ≤ ∑ _ ∈ J, (A.card-1)/2 := by
    apply sum_le_sum
    intro i _
    have := hr i
    omega
  simpa using h

lemma eight_columns (sp : Separates A) (uc : IsUnionClosed A) (he : ∅ ∈ A)
    (hr : Rare A) (hn : (support A).Nonempty) : 9 ≤ (support A).card := by
  by_contra! small
  have hd := at_least_seven uc he hr hn
  have four := separating_four sp uc he hr hn
  let R := (A.card-1)/2 - (support A).card
  have hr' : R + (support A).card = (A.card-1)/2 := by unfold R; omega
  have triple : ∃ S ∈ A, S.card = 3 := by
    by_contra! no
    have e := empty_survives he hr hn (by omega)
    have mass := residual_mass sp uc he hr hn hr'
    have a := remainder_card uc he sp
    have eq : ((remainder A).erase ∅).card = A.card - (support A).card - 2 := by
      rw [card_erase_of_mem e]
      omega
    have b : ∀ r ∈ (remainder A).erase ∅, 4 ≤ r.card := by
      intro r h
      obtain ⟨ne,h⟩ := mem_erase.mp h
      have hr' := (mem_sdiff.mp h).1
      have := min_three uc hr hr' ne
      have := no _ hr'
      omega
    have bound := floor_sum b
    rw [eq] at bound
    rw [← sum_erase_add _ _ e,card_empty,Nat.add_zero] at mass
    have up := Nat.mul_le_mul_right R (show (support A).card ≤ 8 by omega)
    omega
  obtain ⟨S,hs,h3⟩ := triple
  have w := triple_weight uc he hr hs h3
  have hi := (cap_sum hr (support A)).trans
    (Nat.mul_le_mul_right _ (show (support A).card ≤ 8 by omega))
  have ht := cap_sum hr S
  rw [h3] at ht
  omega

theorem union_closed_eight [Nonempty n] (ha : A ≠ {∅}) (uc : IsUnionClosed A)
    (small : (columns A).card ≤ 8) :
    ∃ i : n, (1 / 2 : ℚ) * #A ≤ #{x ∈ A | i ∈ x} := by
  by_contra bad
  obtain ⟨B,buc,be,br,bsp,_,bn,bd⟩ := reduce uc ha bad
  have high := eight_columns bsp buc be br bn
  rw [bd,columns_insert_empty] at high
  omega

def layer (A : Finset (Finset n)) (k : ℕ) := A.filter fun r ↦ r.card = k

lemma subset_support {r : Finset n} (hr : r ∈ A) : r ⊆ support A :=
  fun _ h ↦ mem_biUnion.mpr ⟨_,hr,h⟩

lemma layer_incidence {J : Finset n} {k r : ℕ} (h : k ≤ r)
    (sub : ∀ s ∈ A, s ⊆ J) :
    (layer A k).card * (J.card-k).choose (r-k) =
      ∑ t ∈ J.powersetCard r, ((layer A k).filter (· ⊆ t)).card := by
  have eq : ∀ s ∈ layer A k, (J.card-k).choose (r-k) =
      ∑ t ∈ J.powersetCard r, if s ⊆ t then (1:ℕ) else 0 := by
    intro s hs
    obtain ⟨ha,hk⟩ := mem_filter.mp hs
    rw [← sum_filter]
    simp only [sum_const,smul_eq_mul,mul_one, card_filter_powersetCard_subset s J r (sub _ ha)
      (hk.le.trans h),hk]
  have g := sum_congr rfl eq
  rw [sum_comm] at g
  simp only [← sum_filter,sum_const,smul_eq_mul,mul_one] at g
  exact g

/-- A missing r-set contains at most (r−1 choose k) rows of size k,
because the union of all those rows must be a proper subset. -/
lemma rank_inequality (uc : IsUnionClosed A) (he : ∅ ∈ A)
    {J : Finset n} (sub : ∀ s ∈ A, s ⊆ J) {k r : ℕ} (kr : k ≤ r) :
    (layer A k).card * (J.card-k).choose (r-k) ≤
      J.card.choose r * (r-1).choose k + (layer A r).card * (r.choose k-(r-1).choose k) := by
  rw [layer_incidence kr sub]
  let c := r.choose k-(r-1).choose k
  have each : ∀ t ∈ J.powersetCard r, ((layer A k).filter (· ⊆ t)).card ≤
      (r-1).choose k + if t ∈ A then c else 0 := by
    intro t ht
    let B := (layer A k).filter (· ⊆ t)
    have hb : B ⊆ A := (filter_subset _ _).trans (filter_subset _ _)
    have low : B.card ≤ (support B).card.choose k := by
      rw [← card_powersetCard]
      apply card_le_card
      intro s hs
      exact mem_powersetCard.mpr ⟨subset_support hs,(mem_filter.mp (mem_filter.mp hs).1).2⟩
    have sb : support B ⊆ t := by
      intro x hx
      obtain ⟨s,hs,hx⟩ := mem_biUnion.mp hx
      exact (mem_filter.mp hs).2 hx
    have hcard := (mem_powersetCard.mp ht).2
    split
    next h =>
      have hi := (card_le_card sb).trans_eq hcard
      have z := low.trans (Nat.choose_le_choose k hi)
      change B.card ≤ _
      unfold c
      omega
    next h =>
      have hi : (support B).card < r := by
        by_contra! g
        have e := eq_of_subset_of_card_le sb (hcard.le.trans g)
        exact h (e ▸ support_mem uc he hb)
      rw [add_zero]
      exact low.trans (Nat.choose_le_choose k (by omega))
  have eq : (J.powersetCard r).filter (· ∈ A) = layer A r := by
    ext s
    simp only [mem_filter,mem_powersetCard,layer]
    exact ⟨fun h ↦ ⟨h.2,h.1.2⟩,fun h ↦ ⟨⟨sub _ h.1,h.2⟩,h.1⟩⟩
  have g := sum_le_sum each
  rw [sum_add_distrib,← sum_filter,eq] at g
  simpa only [sum_const,smul_eq_mul,card_powersetCard] using g

lemma bound_four {B : Finset (Finset n)} {J : Finset n}
    (sub : ∀ s ∈ B, s ⊆ J) (low : ∀ s ∈ B, 4 ≤ s.card) (hj : J.card ≤ 6) :
    B.card ≤ 22 := by
  let T := J.powersetCard 0 ∪ J.powersetCard 1 ∪ J.powersetCard 2
  have h : B.card ≤ T.card := by
    apply card_le_card_of_injOn (J \ ·)
    · intro s hs
      have si := sub _ hs
      have g := low _ hs
      have eq := card_sdiff_of_subset si
      have le : (J \ s).card ≤ 2 := by omega
      change J \ s ∈ T
      simp only [T,mem_union,mem_powersetCard,sdiff_subset,true_and]
      omega
    intro s hs t ht e
    change J \ s = J \ t at e
    have h := congrArg (J \ ·) e
    simpa only [Finset.sdiff_sdiff_eq_self (sub _ hs),Finset.sdiff_sdiff_eq_self (sub _ ht)] using h
  have a : T.card ≤ (J.powersetCard 0).card+(J.powersetCard 1).card+(J.powersetCard 2).card :=
    (card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)
  rw [card_powersetCard,card_powersetCard,card_powersetCard] at a
  have v := Nat.choose_le_choose 2 hj
  norm_num [Nat.choose] at a v
  omega

lemma canonical_high (uc : IsUnionClosed A) (he : ∅ ∈ A) (hr : Rare A)
    (hd : (support A).card = 9) (big : 50 ≤ A.card)
    (no : ∀ r ∈ A, r.card ≠ 3) : ∀ s ∈ canonical A, 7 ≤ s.card := by
  intro s hs
  rcases mem_insert.mp hs with rfl|h
  · omega
  obtain ⟨x,_,rfl⟩ := mem_image.mp h
  by_contra! low
  let B := A.filter (x ∉ ·)
  have h : (B.erase ∅).card ≤ 22 := by
    apply bound_four (J:=floorRow A x) _ _ (by omega)
    · intro t ht
      obtain ⟨ha,hx⟩ := mem_filter.mp (mem_erase.mp ht).2
      exact floor_le ha hx
    intro t ht
    obtain ⟨ne,h⟩ := mem_erase.mp ht
    have ha := (mem_filter.mp h).1
    have := min_three uc hr ha ne
    have := no _ ha
    omega
  have e : ∅ ∈ B := mem_filter.mpr ⟨he,by simp⟩
  have eq : degree A x + B.card = A.card := card_filter_add_card_filter_not (s:=A) (x ∈ ·)
  have g := hr x
  have := card_erase_add_one e
  omega

lemma sum_bits {B : Finset (Finset n)} (hb : B ⊆ A) :
    (∑ r ∈ A, if r ∈ B then (1:ℕ) else 0) = B.card := by
  rw [← sum_filter]
  have eq : A.filter (· ∈ B) = B := by
    ext r
    exact mem_filter.trans ⟨fun h ↦ h.2,fun h ↦ ⟨hb h,h⟩⟩
  simp [eq]

lemma nine_forces_triple (sp : Separates A) (uc : IsUnionClosed A) (he : ∅ ∈ A)
    (hr : Rare A) (hd : (support A).card = 9) (big : 50 ≤ A.card) :
    ∃ s ∈ A, s.card = 3 := by
  by_contra! no
  have card := rank_inequality uc he (J:=support A) (fun _ h ↦ subset_support h)
    (by decide : 4 ≤ 6)
  rw [hd] at card
  norm_num [Nat.choose] at card
  have cap := cap_sum hr (support A)
  rw [hd] at cap
  have each : ∀ s ∈ A,
      9 + 5*(if s ∈ canonical A then 1 else 0) + (if s ∈ layer A 6 then 1 else 0) ≤
      2*s.card + 9*(if s ∈ ({∅}:Finset (Finset n)) then 1 else 0) +
        (if s ∈ layer A 4 then 1 else 0) := by
    intro s hs
    have ci := canonical_high uc he hr hd big no s
    simp only [layer,mem_filter,hs,true_and,mem_singleton]
    by_cases e : s = ∅
    · have a : s.card = 0 := by simp [e]
      have z : s ∉ canonical A := by intro h; have := ci h; omega
      rw [if_neg z]
      simp [e]
    have a := min_three uc hr hs e
    have b := no _ hs
    have f := show 4 ≤ s.card by omega
    rw [if_neg e]
    by_cases u : s ∈ canonical A
    · have g := ci u
      rw [if_pos u]
      split_ifs <;> omega
    rw [if_neg u]
    split_ifs <;> omega
  have g := sum_le_sum each
  simp only [sum_add_distrib,← mul_sum] at g
  rw [sum_bits (canonical_subset uc he),canonical_card sp,hd,
    sum_bits (show layer A 6 ⊆ A from filter_subset _ _),
    sum_bits (singleton_subset_iff.mpr he),sum_bits (show layer A 4 ⊆ A from filter_subset _ _),
    card_singleton,incidence] at g
  simp only [sum_const,smul_eq_mul] at g
  omega

/-- The contribution of one base of size d for the weights 14 on
the triple and 3 elsewhere, with denominator accounted for. -/
lemma local_nine {d c a j p : ℕ}
    (hc : 4 ≤ c) (hc' : c ≤ 6) (hd : d ≤ 6)
    (ha : a ≤ 1) (hj : j ≤ 3) (hp : j ≤ p+1)
    (hall : j=3 → 3 ≤ p)
    (h₁ : 1 ≤ d → d ≤ 2 → a = 0)
    (h₂ : d ≤ 1 → j = 0)
    (h₃ : d = 0 → p = 0)
    (h₀ : d = 0 → a = 1)
    (h₆ : d = 6 → a = 1 → c = 6)
    (hC : d = c → a = 1 → j = 3) :
    60*(a+j+p+1) + (if d=5 ∧ a=1 then 22 else 0)
      + (if d=6 then 60 else 0)
      + (if d=c ∧ a=1 then (if c=4 then 48 else if c=5 then 74 else 84) else 0)
    ≤ 6*d*(a+j+p+1) + 28*(j+2*p+3)
      + (if d=0 then 36 else 0) + (if d=3 ∧ a=1 then 14 else 0) := by
  interval_cases d <;> by_cases z : a = 1 <;> simp [z] <;> (try split_ifs) <;> omega

lemma trace_ceiling (uc : IsUnionClosed A) (h3 : S.card = 3) (D : Finset n)
    (dis : Disjoint D S) :
    let F := A.filter fun r ↦ r \ S = D
    (band F S 1).card ≤ 3 ∧
      ((band F S 1).card = 3 → 3 ≤ (band F S 2).card) := by
  let F := A.filter fun r ↦ r \ S = D
  have eq (j : ℕ) : band F S j = sectionAt A S j D := by
    ext r
    simp only [F,band,sectionAt,mem_filter]
    tauto
  have inc : band F S 1 ⊆ S.image (insert · D) := by
    intro r h
    rw [eq] at h
    obtain ⟨x,hx,_,e⟩ := unit_split h
    exact mem_image.mpr ⟨_,hx,e.symm⟩
  have mx : (S.image (insert · D)).card ≤ 3 := (card_image_le.trans_eq h3)
  refine ⟨(card_le_card inc).trans mx,?_⟩
  intro sat
  have full : ∀ x ∈ S, insert x D ∈ A := by
    intro x h
    have eq' : band F S 1 = S.image (insert · D) := eq_of_subset_of_card_le inc (mx.trans sat.ge)
    have hm : insert x D ∈ band F S 1 := eq'.symm ▸ mem_image_of_mem _ h
    exact (mem_filter.mp (mem_filter.mp hm).1).1
  have sub : S.powersetCard 2 ⊆ (band F S 2).image (· ∩ S) := by
    intro t ht
    obtain ⟨le,hc⟩ := mem_powersetCard.mp ht
    obtain ⟨x,y,ne,rfl⟩ := card_eq_two.mp hc
    have u := uc _ (full x (le (by simp))) _ (full y (le (by simp)))
    rw [show insert x D ∪ insert y D = D ∪ {x,y} by ext i; simp; tauto] at u
    have trace : (D ∪ {x,y}) ∩ S = {x,y} := by
      rw [union_inter_distrib_right,disjoint_iff_inter_eq_empty.mp dis,empty_union,
        inter_eq_left.mpr le]
    refine mem_image.mpr ⟨_,mem_filter.mpr ⟨mem_filter.mpr ⟨u,?_⟩,?_⟩,trace⟩
    · rw [union_sdiff_distrib,sdiff_eq_self_of_disjoint dis,sdiff_eq_empty_iff_subset.mpr le,union_empty]
    rw [trace]
    simp [ne]
  have count := (card_le_card sub).trans card_image_le
  rw [card_powersetCard,h3] at count
  exact count

lemma exterior_four (uc : IsUnionClosed A) (he : ∅ ∈ A) (hr : Rare A)
    (hs : S ∈ A) (h3 : S.card = 3) : 4 ≤ (exterior A S).card := by
  obtain ⟨t,h,_⟩ := pure_counts uc he hr hs h3
  by_contra! e
  have sub : band A S 0 ⊆ {∅,exterior A S} := by
    intro r h
    by_cases z : r = ∅
    · exact mem_insert.mpr (Or.inl z)
    have p := min_three uc hr (mem_zero.mp h).1 z
    exact mem_insert.mpr (Or.inr (mem_singleton.mpr
      (eq_of_subset_of_card_le (zero_sub h) (by omega))))
  have l := (card_le_card sub).trans card_le_two
  omega

lemma tail_sub {D : Finset n} (hd : D ∈ bases A S) : D ⊆ support A \ S := by
  obtain ⟨r,ha,rfl⟩ := mem_image.mp hd
  intro i h
  exact mem_sdiff.mpr ⟨subset_support ha (mem_sdiff.mp h).1,(mem_sdiff.mp h).2⟩

lemma local_d9 (uc : IsUnionClosed A) (he : ∅ ∈ A) (hr : Rare A)
    (hs : S ∈ A) (h3 : S.card = 3) (h6 : (support A \ S).card = 6)
    (D : Finset n) (hd : D ∈ bases A S) :
    let F := A.filter fun r ↦ r \ S = D
    let C := exterior A S
    60*F.card + (if D ∈ layer (band A S 0) 5 then 22 else 0)
      + (if D = support A \ S then 60 else 0)
      + (if D=C then (if C.card=4 then 48 else if C.card=5 then 74 else 84) else 0)
    ≤ 6 * (∑ r ∈ F, r.card) + 22 * (∑ r ∈ F, (r ∩ S).card)
      + (if D=∅ then 36 else 0) + (if D ∈ layer (band A S 0) 3 then 14 else 0) := by
  let F := A.filter fun r ↦ r \ S = D
  let C := exterior A S
  have hd6 := (card_le_card (tail_sub hd)).trans_eq h6
  have dd : Disjoint D S := Disjoint.mono_left (tail_sub hd) sdiff_disjoint
  have cm : C ∈ band A S 0 := mem_zero.mpr
    ⟨exterior_mem uc he,disjoint_iff_inter_eq_empty.mp exterior_disjoint⟩
  have hc6 : C.card ≤ 6 := (card_le_card (tail_sub (zero_le_bases _ _ cm))).trans_eq h6
  have eq (j : ℕ) : band F S j = sectionAt A S j D := by
    ext r
    simp only [F,band,sectionAt,mem_filter]
    tauto
  have u := section_one (S:=S) uc D
  rw [← eq,← eq] at u
  obtain ⟨cap,maxi⟩ := trace_ceiling uc h3 D dd
  have lo : ∀ r ∈ band F S 0, r = D := by
    intro r g
    obtain ⟨ha,h⟩ := mem_zero.mp g
    have e : r \ S = D := (mem_filter.mp ha).2
    rwa [sdiff_eq_self_of_disjoint (disjoint_iff_inter_eq_empty.mpr h)] at e
  have bot : (band F S 0).card ≤ 1 :=
    card_le_one.mpr (fun _ h _ k ↦ (lo _ h).trans (lo _ k).symm)
  have pure : (band F S 0).card = 1 ↔ D ∈ band A S 0 := by
    constructor
    · intro h
      obtain ⟨r,g⟩ := card_pos.mp (show 0 < (band F S 0).card by omega)
      obtain ⟨ha,h⟩ := mem_zero.mp g
      rw [← lo _ g]
      exact mem_zero.mpr ⟨(mem_filter.mp ha).1,h⟩
    intro h
    have d : D ∈ band F S 0 := mem_zero.mpr
      ⟨mem_filter.mpr ⟨(mem_zero.mp h).1,sdiff_eq_self_of_disjoint dd⟩,(mem_zero.mp h).2⟩
    exact le_antisymm bot (card_pos.mpr ⟨_,d⟩)
  have top : (band F S 3).card = 1 := by
    obtain ⟨r,ha,e⟩ := mem_image.mp hd
    refine le_antisymm (card_le_one.mpr ?_) (card_pos.mpr
      ⟨r∪S,(is_full h3).mpr
        ⟨mem_filter.mpr ⟨uc _ ha _ hs,(tail_image (r:=r) (S:=S)).trans e⟩,subset_union_right⟩⟩)
    intro a h b k
    obtain ⟨ha,sa⟩ := (is_full h3).mp h
    obtain ⟨hb,sb⟩ := (is_full h3).mp k
    exact equal_parts ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)
      ((inter_eq_right.mpr sa).trans (inter_eq_right.mpr sb).symm)
  have rank : ∀ r ∈ F, r.card = D.card+(r ∩ S).card := by
    intro r h
    have e : r \ S = D := (mem_filter.mp h).2
    rw [← e,card_sdiff_add_card_inter]
  have small : ∀ i, 0 < i → D.card+i < 3 → (band F S i).card = 0 := by
    intro i hi h
    apply card_eq_zero.mpr
    refine eq_empty_of_forall_notMem ?_
    intro r g
    obtain ⟨ha,z⟩ := mem_filter.mp g
    have q := rank _ ha
    have w := min_three uc hr (mem_filter.mp ha).1
      (by intro e; rw [e,empty_inter,card_empty] at z; omega)
    omega
  have lower : 1 ≤ D.card → D.card ≤ 2 → (band F S 0).card = 0 := by
    intro hn h
    by_contra! q
    have e := pure.mp (by omega)
    have l := min_three uc hr (mem_zero.mp e).1 (nonempty_iff_ne_empty.mp (card_pos.mp hn))
    omega
  have six : D.card = 6 → (band F S 0).card = 1 → C.card = 6 := by
    intro h z
    have l : D.card ≤ C.card := card_le_card (zero_sub (pure.mp z))
    omega
  have topEquiv : D.card = C.card ∧ (band F S 0).card = 1 ↔ D = C := by
    refine ⟨fun h ↦ eq_of_subset_of_card_le (zero_sub (pure.mp h.2)) h.1.ge,?_⟩
    exact fun h ↦ ⟨congrArg card h,pure.mpr (h.symm ▸ cm)⟩
  have three : D.card = C.card → (band F S 0).card = 1 → (band F S 1).card = 3 := by
    intro h z
    have d := topEquiv.mp ⟨h,z⟩
    refine le_antisymm cap ?_
    change 3 ≤ (band F S 1).card
    rw [← h3]
    apply card_le_card_of_surjOn (fun r ↦ (r ∩ S).toList.headD (Classical.choose
      (card_pos.mp (show 0 < S.card by omega))))
    intro i hi
    have sb := singleton_subset_iff.mpr (show i ∈ S from hi)
    refine ⟨C ∪ {i},mem_filter.mpr ⟨mem_filter.mpr ⟨exterior_single uc he hr hs h3 hi,?_⟩,?_⟩,?_⟩
    · exact (exterior_tail sb).trans d.symm
    · rw [exterior_trace sb,card_singleton]
    · change ((exterior A S ∪ {i}) ∩ S).toList.headD _ = i
      rw [exterior_trace sb]; simp
  have zero : D.card = 0 → (band F S 0).card = 1 := by
    intro z
    rw [pure,card_eq_zero.mp z]
    exact mem_zero.mpr ⟨he,empty_inter _⟩
  have g := local_nine (exterior_four uc he hr hs h3) hc6 hd6 bot cap u maxi lower
    (fun h ↦ small 1 (by decide) (by omega)) (fun h ↦ small 2 (by decide) (by omega))
    zero six three
  have eq6 : D.card = 6 ↔ D = support A \ S :=
    ⟨fun h ↦ eq_of_subset_of_card_le (tail_sub hd) (h6.trans h.symm).le,fun h ↦ (congrArg card h).trans h6⟩
  have rank_eq (j : ℕ) : D.card = j ∧ (band F S 0).card = 1 ↔ D ∈ layer (band A S 0) j := by
    rw [pure,layer,mem_filter,and_comm]
  obtain ⟨cnt,deg⟩ := band_totals F h3
  rw [top] at cnt deg
  rw [← incidence_slice] at deg
  unfold C at topEquiv
  simp only [rank_eq 5,eq6,topEquiv,card_eq_zero,rank_eq 3] at g
  dsimp only
  rw [sum_congr rfl rank,sum_add_distrib,← deg,sum_const,smul_eq_mul,← cnt]
  unfold F at g ⊢
  nlinarith only [g]

lemma ninety_scores {m t L c : ℕ} (_hc : 4 ≤ c) (_hc' : c ≤ 6)
    (cl : c=4 → L=0) (ht : 3*t ≤ 24+6*L)
    (hL : L ≤ 6)
    (h : 60*m+22*L+60+(if c = 4 then 48 else if c = 5 then 74 else 84)
      ≤ 120*((m-1)/2)+36+14*t) (mp : 0 < m) : False := by
  split_ifs at h <;> omega

lemma nine_notriples (uc : IsUnionClosed A) (he : ∅ ∈ A) (hr : Rare A)
    (hd : (support A).card = 9) (hs : S ∈ A) (h3 : S.card = 3) : False := by
  let H := band A S 0
  let E := support A \ S
  let C := exterior A S
  have h6 : E.card = 6 := by
    unfold E
    rw [card_sdiff_of_subset (subset_support hs),hd,h3]
  have hem : ∅ ∈ H := mem_zero.mpr ⟨he,empty_inter _⟩
  have huc : IsUnionClosed H := by
    intro r h s k
    obtain ⟨hr,er⟩ := mem_zero.mp h
    obtain ⟨hs,es⟩ := mem_zero.mp k
    exact mem_zero.mpr ⟨uc _ hr _ hs,by rw [union_inter_distrib_right,er,es,empty_union]⟩
  have sub : ∀ r ∈ H, r ⊆ E := fun _ h ↦ tail_sub (zero_le_bases _ _ h)
  have b := rank_inequality huc hem sub (by decide : 3 ≤ 5)
  rw [h6] at b
  norm_num [Nat.choose] at b
  have L : (layer H 5).card ≤ 6 := by
    have pp : layer H 5 ⊆ E.powersetCard 5 := fun _ h ↦
      mem_powersetCard.mpr ⟨sub _ (mem_filter.mp h).1,(mem_filter.mp h).2⟩
    have v := card_le_card pp
    rw [card_powersetCard,h6] at v
    exact v
  have cl : C.card = 4 → (layer H 5).card = 0 := by
    intro c
    apply card_eq_zero.mpr
    refine eq_empty_of_forall_notMem ?_
    intro r h
    obtain ⟨ha,e⟩ := mem_filter.mp h
    have hh : r.card ≤ C.card := card_le_card (zero_sub ha)
    omega
  have ce : C ∈ H := mem_zero.mpr
    ⟨exterior_mem uc he,disjoint_iff_inter_eq_empty.mp exterior_disjoint⟩
  have c6 := (card_le_card (sub _ ce)).trans_eq h6
  have g := sum_le_sum (local_d9 uc he hr hs h3 h6)
  have inc : ∀ r ∈ A, r \ S ∈ bases A S := fun _ h ↦ mem_image_of_mem _ h
  have count := card_eq_sum_card_fiberwise (s:=A) (t:=bases A S) (f:=(· \ S)) inc
  have r6 : support A \ S ∈ bases A S := mem_image_of_mem _ (support_mem uc he Subset.rfl)
  have cm : exterior A S ∈ bases A S := zero_le_bases _ _ ce
  have ze : ∅ ∈ bases A S := zero_le_bases _ _ hem
  have layers (j val : ℕ) : (∑ D ∈ bases A S, if D ∈ layer (band A S 0) j then val else 0) =
      (layer H j).card * val := by
    have eq : (bases A S).filter (· ∈ layer (band A S 0) j) = layer H j := by
      ext r
      exact mem_filter.trans ⟨fun h ↦ h.2,fun h ↦ ⟨zero_le_bases _ _ (mem_filter.mp h).1,h⟩⟩
    rw [← sum_filter,eq,sum_const,smul_eq_mul]
  simp only [sum_add_distrib,← mul_sum] at g
  rw [← count,layers 5 22,layers 3 14,
      sum_fiberwise_of_maps_to inc,sum_fiberwise_of_maps_to inc,incidence,incidence_slice] at g
  simp [cm,ze,r6] at g
  have s := cap_sum hr S
  have u := cap_sum hr (support A)
  rw [h3] at s
  rw [hd] at u
  have upper := add_le_add (Nat.mul_le_mul_left 6 u) (Nat.mul_le_mul_left 22 s)
  have final : 60*A.card+22*(layer H 5).card+60+
      (if C.card = 4 then 48 else if C.card=5 then 74 else 84) ≤
      120*((A.card-1)/2)+36+14*(layer H 3).card := by
    unfold C
    nlinarith only [upper,g]
  exact ninety_scores (exterior_four uc he hr hs h3) c6 cl (by omega) L final
    (card_pos.mpr ⟨_,he⟩)

theorem ten_columns (sp : Separates A) (uc : IsUnionClosed A) (he : ∅ ∈ A)
    (hr : Rare A) (hn : (support A).Nonempty) : 10 ≤ (support A).card := by
  have high := eight_columns sp uc he hr hn
  have big := through_forty_nine sp uc he hr hn
  by_contra! low
  have hd : (support A).card = 9 := by omega
  obtain ⟨s,hs,h3⟩ := nine_forces_triple sp uc he hr hd big
  exact nine_notriples uc he hr hd hs h3

theorem union_closed_nine [Nonempty n] (ha : A ≠ {∅}) (uc : IsUnionClosed A)
    (small : (columns A).card ≤ 9) :
    ∃ i : n, (1 / 2 : ℚ) * #A ≤ #{x ∈ A | i ∈ x} := by
  by_contra bad
  obtain ⟨B,buc,be,br,bsp,_,bn,bd⟩ := reduce uc ha bad
  have high := ten_columns bsp buc be br bn
  rw [bd,columns_insert_empty] at high
  omega

theorem ground_nine [Fintype n] [Nonempty n] (ha : A ≠ {∅})
    (uc : IsUnionClosed A) (hn : Fintype.card n ≤ 9) :
    ∃ i : n, (1 / 2 : ℚ) * #A ≤ #{x ∈ A | i ∈ x} :=
  union_closed_nine ha uc (card_image_le.trans ((card_le_univ _).trans hn))

end FranklTrace

/-
# Rank packing and small triple lifts

A stronger entropy tilt restricts the dimension to ten or eleven.
Pairs of points in four-sets force a triple. Squeezing its fibres
and counting the residual pair and full lifts force a contradiction.
-/
namespace FranklTrace
open Finset UnionClosed
variable {n : Type*} [DecidableEq n] {A : Finset (Finset n)} {S : Finset n}

open Real in
lemma tilt_big_fifty {b m : ℝ} (bc : b=43 ∨ b=45) (mc : m=b+8)
    (g : goldenRatio*(m+9)*(b*log b-6*log 6) ≤ 2*b^2*log m) : False := by
  have pb : 0 < b := by rcases bc with h|h <;> linarith
  have pm : 0 < m := by linarith
  have lo : 4.805*b-44.95 ≤ b*log b := by
    have v := lower_tangent pb (show (0:ℝ) < 2^15/3^6 by norm_num)
    rw [Real.log_div (by norm_num) (by norm_num),Real.log_pow,Real.log_pow] at v
    norm_num at v
    linarith [mul_lt_mul_of_pos_left Real.log_two_gt_d9 pb,
      mul_lt_mul_of_pos_left Real.log_three_lt_d9 pb]
  have hi : log m ≤ 2.989 + m/54 := by
    have v := Real.log_le_sub_one_of_pos (div_pos pm (show (0:ℝ) < 2*3^3 by norm_num))
    rw [Real.log_div pm.ne' (by norm_num),Real.log_mul (by norm_num) (by norm_num),Real.log_pow] at v
    norm_num at v
    linarith [Real.log_two_lt_d9,Real.log_three_lt_d9]
  have phi : (1.618 : ℝ) ≤ goldenRatio := by nlinarith [goldenRatio_sq,goldenRatio_pos]
  have l6 : 6 * log 6 ≤ 10.751 := by
    rw [show (6:ℝ)=2*3 by norm_num,Real.log_mul (by norm_num) (by norm_num)]
    linarith [Real.log_two_lt_d9,Real.log_three_lt_d9]
  have h : 1.618*(m+9)*(4.805*b-44.95-10.751) ≤ 2*b^2*(2.989+m/54) := by
    refine le_trans ?_ (g.trans (mul_le_mul_of_nonneg_left hi (by positivity)))
    exact mul_le_mul (mul_le_mul_of_nonneg_right phi (by linarith))
      (by linarith) (by rcases bc with h|h <;> linarith)
      (mul_nonneg goldenRatio_pos.le (by linarith))
  rw [mc] at h
  rcases bc with rfl|rfl <;> norm_num at h

lemma fifty_narrow (sp : Separates A) (uc : IsUnionClosed A) (he : ∅ ∈ A)
    (hr : Rare A) (hn : (support A).Nonempty) (ma : A.card = 51 ∨ A.card = 53) :
    (support A).card ≤ 11 := by
  have hd := separating_four sp uc he hr hn
  have cnt := remainder_card uc he sp
  by_contra! low
  have dim : (support A).card = 12 := by omega
  have g := weighted_restriction sp uc he hr hn 5
  dsimp only at g
  norm_num at g
  rw [show (A.card:ℝ)-1+10 = A.card+9 by ring] at g
  refine tilt_big_fifty ?_ ?_ g
  · exact_mod_cast (show (remainder A).card+5 = 43 ∨ (remainder A).card+5 = 45 by omega)
  exact_mod_cast (show A.card = (remainder A).card + 5 + 8 by omega)

/-- A set of size six supports at most three rank-four members plus
twice the number of rank-five members. -/
lemma six_support (uc : IsUnionClosed A) (he : ∅ ∈ A) {u : Finset n} (hu : u.card = 6) :
    (layer (A.filter (· ⊆ u)) 4).card ≤ 3 + 2 * (layer A 5).card := by
  let F := A.filter (· ⊆ u)
  have sf : IsUnionClosed F := by
    intro s h t k
    obtain ⟨a,b⟩ := mem_filter.mp h
    obtain ⟨e,f⟩ := mem_filter.mp k
    exact mem_filter.mpr ⟨uc _ a _ e,union_subset b f⟩
  have r := rank_inequality sf (mem_filter.mpr ⟨he,empty_subset _⟩)
    (J:=u) (fun _ h ↦ (mem_filter.mp h).2) (by decide : 4 ≤ 5)
  have sub : layer F 5 ⊆ layer A 5 :=
    fun _ h ↦ mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp h).1).1,(mem_filter.mp h).2⟩
  rw [hu] at r
  norm_num [Nat.choose] at r
  change (layer F 4).card ≤ _
  have a := card_le_card sub
  omega

lemma small_packing (uc : IsUnionClosed A) (he : ∅ ∈ A)
    (hd : (support A).card ≤ 11) :
    (layer A 4).card ≤ 9 + 5 * (layer A 5).card +
      (3 + 2 * (layer A 5).card) * (layer A 6).card := by
  let sub4 := fun u : Finset n ↦ layer (A.filter (· ⊆ u)) 4
  let J₅ := (layer A 5).biUnion sub4
  let J₆ := (layer A 6).biUnion sub4
  let G := layer A 4 \ (J₅ ∪ J₆)
  have inc : G ⊆ layer A 4 := sdiff_subset
  have cost {k z : ℕ} (h : ∀ u ∈ layer A k, (sub4 u).card ≤ z) :
      ((layer A k).biUnion sub4).card ≤ z*(layer A k).card := by
    refine (card_biUnion_le).trans ?_
    simpa [mul_comm] using sum_le_sum h
  have h₅ : J₅.card ≤ 5*(layer A 5).card := by
    apply cost
    intro u h
    have sub : sub4 u ⊆ u.powersetCard 4 :=
      fun _ a ↦ mem_powersetCard.mpr ⟨(mem_filter.mp (mem_filter.mp a).1).2,(mem_filter.mp a).2⟩
    have g := card_le_card sub
    rw [card_powersetCard, (mem_filter.mp h).2] at g
    exact g
  have h₆ : J₆.card ≤ (3+2*(layer A 5).card)*(layer A 6).card :=
    cost (fun _ h ↦ six_support uc he (mem_filter.mp h).2)
  let P := fun u : Finset n ↦ u.powersetCard 2
  have pack : Set.PairwiseDisjoint (↑G) P := by
    intro s h t k ne
    obtain ⟨ha,hc⟩ := mem_filter.mp (inc h)
    obtain ⟨ka,kc⟩ := mem_filter.mp (inc k)
    apply disjoint_left.mpr
    intro p a b
    have sub : p ⊆ s ∩ t := subset_inter (mem_powersetCard.mp a).1 (mem_powersetCard.mp b).1
    have lower : 2 ≤ (s ∩ t).card := (mem_powersetCard.mp a).2.symm.le.trans (card_le_card sub)
    have high : 4 < (s ∪ t).card := by
      by_contra! e
      exact ne ((eq_of_subset_of_card_le subset_union_left (e.trans hc.ge)).trans
        (eq_of_subset_of_card_le subset_union_right (e.trans kc.ge)).symm)
    have f := card_union_add_card_inter s t
    have ins {j : ℕ} (e : (s ∪ t).card = j) :
        s ∈ (layer A j).biUnion sub4 := mem_biUnion.mpr ⟨s∪t,mem_filter.mpr
        ⟨uc _ ha _ ka,e⟩,mem_filter.mpr ⟨mem_filter.mpr ⟨ha,subset_union_left⟩,hc⟩⟩
    apply (mem_sdiff.mp h).2
    rcases show (s ∪ t).card = 5 ∨ (s ∪ t).card = 6 by omega with e|e
    · exact mem_union_left _ (ins e)
    exact mem_union_right _ (ins e)
  have sub : G.biUnion P ⊆ (support A).powersetCard 2 := by
    intro p h
    obtain ⟨s,hs,hp⟩ := mem_biUnion.mp h
    obtain ⟨le,c⟩ := mem_powersetCard.mp hp
    exact mem_powersetCard.mpr ⟨le.trans (subset_support (mem_filter.mp (inc hs)).1),c⟩
  have cap := card_le_card sub
  have eq : ∀ s ∈ G, (P s).card = 6 := by
    intro s hs
    unfold P
    rw [card_powersetCard,(mem_filter.mp (inc hs)).2]
    rfl
  rw [card_biUnion pack,sum_congr rfl eq,card_powersetCard,sum_const,smul_eq_mul] at cap
  have top : (support A).card.choose 2 ≤ 55 := Nat.choose_le_choose 2 hd
  have h : layer A 4 ⊆ G ∪ (J₅ ∪ J₆) := by
    intro s hs
    by_cases a : s ∈ J₅ ∪ J₆
    · exact mem_union_right _ a
    exact mem_union_left _ (mem_sdiff.mpr ⟨hs,a⟩)
  have r := (card_le_card h).trans (card_union_le _ _)
  have b := card_union_le J₅ J₆
  omega
lemma canonical_tall (uc : IsUnionClosed A) (he : ∅ ∈ A) (hr : Rare A)
    (hd : 7 ≤ (support A).card) (big : 50 ≤ A.card)
    (no : ∀ r ∈ A, r.card ≠ 3) : ∀ s ∈ canonical A, 7 ≤ s.card := by
  intro s hs
  rcases mem_insert.mp hs with rfl|h
  · omega
  obtain ⟨x,_,rfl⟩ := mem_image.mp h
  by_contra! low
  let B := A.filter (x ∉ ·)
  have h : (B.erase ∅).card ≤ 22 := by
    apply bound_four (J:=floorRow A x) _ _ (by omega)
    · intro t ht
      obtain ⟨ha,hx⟩ := mem_filter.mp (mem_erase.mp ht).2
      exact floor_le ha hx
    intro t ht
    obtain ⟨ne,h⟩ := mem_erase.mp ht
    have ha := (mem_filter.mp h).1
    have := min_three uc hr ha ne
    have := no _ ha
    omega
  have e : ∅ ∈ B := mem_filter.mpr ⟨he,by simp⟩
  have eq : degree A x + B.card = A.card := card_filter_add_card_filter_not (s:=A) (x ∈ ·)
  have g := hr x
  have := card_erase_add_one e
  omega

lemma impossible_pack {a b c : ℕ} (h : b+2*c ≤ 5) (lo : 35 ≤ a)
    (p : a ≤ 9+5*b+(3+2*b)*c) : False := by
  have l : c ≤ 2 := by omega
  interval_cases c <;> omega

lemma triple_fifty (sp : Separates A) (uc : IsUnionClosed A) (he : ∅ ∈ A)
    (hr : Rare A) (hn : (support A).Nonempty) (ma : A.card = 51 ∨ A.card = 53)
    (hd : (support A).card ≤ 11) : ∃ S ∈ A, S.card = 3 := by
  by_contra! no
  have low := ten_columns sp uc he hr hn
  have tall := canonical_tall uc he hr (by omega) (by omega) no
  let B := remainder A
  have incl {j : ℕ} (hj : j ≤ 6) : layer A j ⊆ B := by
    intro s hs
    obtain ⟨h,k⟩ := mem_filter.mp hs
    exact mem_sdiff.mpr ⟨h,fun g ↦ by have := tall _ g; omega⟩
  have emp : {∅} ⊆ B := singleton_subset_iff.mpr (empty_survives he hr hn (by omega))
  have small (s : Finset n) (hs : s ∈ B) :
      4+(if s ∈ layer A 5 then 1 else 0)+2*(if s ∈ layer A 6 then 1 else 0)
      ≤ s.card + 4*(if s ∈ ({∅}:Finset (Finset n)) then 1 else 0) := by
    have ha : s ∈ A := (mem_sdiff.mp hs).1
    have al := min_three uc hr ha
    have nt := no s ha
    have ok : s = ∅ ∨ 4 ≤ s.card := by
      by_cases e : s = ∅
      · exact Or.inl e
      exact Or.inr (by have := al e; omega)
    simp only [layer,mem_filter,ha,true_and,mem_singleton]
    split_ifs <;> rcases ok with e|ge <;> first | contradiction | omega
  have large (s : Finset n) (hs : s ∈ B) :
      6 ≤ s.card + 6*(if s ∈ ({∅}:Finset (Finset n)) then 1 else 0)
        + 2*(if s ∈ layer A 4 then 1 else 0)+(if s ∈ layer A 5 then 1 else 0) := by
    have ha : s ∈ A := (mem_sdiff.mp hs).1
    have al := min_three uc hr ha
    have nt := no s ha
    have ok : s = ∅ ∨ 4 ≤ s.card := by
      by_cases e : s = ∅
      · exact Or.inl e
      exact Or.inr (by have := al e; omega)
    simp only [layer,mem_filter,ha,true_and,mem_singleton]
    split_ifs <;> rcases ok with e|ge <;> first | contradiction | omega
  have a := sum_le_sum small
  have b := sum_le_sum large
  simp only [sum_add_distrib,← mul_sum] at a b
  rw [sum_bits (incl (by decide)),sum_bits (incl (by decide)),sum_bits emp] at a
  rw [sum_bits emp,sum_bits (incl (by decide)),sum_bits (incl (by decide))] at b
  simp only [sum_const,smul_eq_mul,card_singleton,B] at a b
  have cnt := remainder_card uc he sp
  let R := (A.card-1)/2 - (support A).card
  have r : R + (support A).card = (A.card-1)/2 := by unfold R; omega
  have u := residual_mass sp uc he hr hn r
  have k : (support A).card = 10 ∨ (support A).card = 11 := by omega
  have cap : (∑ s ∈ remainder A, s.card) ≤ 4*((remainder A).card-1)+5 := by
    rcases k with d|d <;> rw [d] at u <;> omega
  have len : (∑ s ∈ remainder A, s.card) + 74 ≤ 6*((remainder A).card-1) := by
    rcases k with d|d <;> rw [d] at u <;> omega
  exact impossible_pack (by omega) (by omega) (small_packing uc he hd)

lemma empty_section (uc : IsUnionClosed A) (hr : Rare A) (S : Finset n) :
    sectionAt A S 1 ∅ = ∅ := by
  refine eq_empty_of_forall_notMem ?_
  intro r h
  obtain ⟨x,_,_,rfl⟩ := unit_split h
  have p := min_three uc hr (mem_filter.mp (mem_filter.mp h).1).1 (by simp)
  simp at p

lemma squeezed_fibre (uc : IsUnionClosed A) (he : ∅ ∈ A) (hr : Rare A)
    (hs : S ∈ A) (h3 : S.card = 3) {x : n} (hx : x ∈ exterior A S)
    {D : Finset n} (cut : ∀ E ∈ band A S 0, x ∉ E → E=∅ ∨ E=D)
    (E : Finset n) (hd : E ∈ bases A S) :
    ((A.filter (x ∉ ·)).filter fun r ↦ r \ S = E).card +
      3*(sectionAt A S 1 E).card + 3*(if E=exterior A S then 1 else 0) +
      (if E=∅ then 1 else 0) + 4*(if E ∈ band A S 0 then 1 else 0) ≤
      3*(sectionAt A S 2 E).card + 7 + 5*(if E=D then 1 else 0) := by
  have u := section_one (S:=S) uc E
  by_cases ez : x ∈ E
  · have blank : ((A.filter (x ∉ ·)).filter fun r ↦ r \ S = E) = ∅ := by
      refine eq_empty_of_forall_notMem ?_
      intro r h
      obtain ⟨ha,e⟩ := mem_filter.mp h
      exact (mem_filter.mp ha).2 (sdiff_subset (e.symm ▸ ez))
    have ne : E ≠ ∅ := nonempty_iff_ne_empty.mp ⟨_,ez⟩
    rw [blank,card_empty,if_neg ne]
    by_cases ce : E = exterior A S
    · have a := section_cube uc he hr hs h3
      rw [ce,if_pos rfl]
      split_ifs <;> omega
    rw [if_neg ce]
    split_ifs <;> omega
  have ce : E ≠ exterior A S := by rintro rfl; exact ez hx
  rw [if_neg ce]
  let F := A.filter fun r ↦ r \ S = E
  have sub : ((A.filter (x ∉ ·)).filter fun r ↦ r \ S = E) ⊆ F :=
    fun _ h ↦ mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp h).1).1,(mem_filter.mp h).2⟩
  have subc := card_le_card sub
  have dd : Disjoint E S := Disjoint.mono_left (tail_sub hd) sdiff_disjoint
  have eq (j : ℕ) : band F S j = sectionAt A S j E := by
    ext r
    simp only [F,band,sectionAt,mem_filter]
    tauto
  have u := section_one (S:=S) uc E
  rw [← eq,← eq] at u
  obtain ⟨cap,maxi⟩ := trace_ceiling uc h3 E dd
  change (band F S 1).card ≤ 3 at cap
  change (band F S 1).card = 3 → 3 ≤ (band F S 2).card at maxi
  have lo : ∀ r ∈ band F S 0, r = E := by
    intro r g
    obtain ⟨ha,h⟩ := mem_zero.mp g
    have e : r \ S = E := (mem_filter.mp ha).2
    rwa [sdiff_eq_self_of_disjoint (disjoint_iff_inter_eq_empty.mpr h)] at e
  have bot : (band F S 0).card ≤ 1 :=
    card_le_one.mpr (fun _ h _ k ↦ (lo _ h).trans (lo _ k).symm)
  have pure : (band F S 0).card = 1 ↔ E ∈ band A S 0 := by
    constructor
    · intro h
      obtain ⟨r,g⟩ := card_pos.mp (show 0 < (band F S 0).card by omega)
      obtain ⟨ha,h⟩ := mem_zero.mp g
      rw [← lo _ g]
      exact mem_zero.mpr ⟨(mem_filter.mp ha).1,h⟩
    intro h
    have d : E ∈ band F S 0 := mem_zero.mpr
      ⟨mem_filter.mpr ⟨(mem_zero.mp h).1,sdiff_eq_self_of_disjoint dd⟩,(mem_zero.mp h).2⟩
    exact le_antisymm bot (card_pos.mpr ⟨_,d⟩)
  have top : (band F S 3).card = 1 := by
    obtain ⟨r,ha,e⟩ := mem_image.mp hd
    refine le_antisymm (card_le_one.mpr ?_) (card_pos.mpr
      ⟨r∪S,(is_full h3).mpr
        ⟨mem_filter.mpr ⟨uc _ ha _ hs,(tail_image (r:=r) (S:=S)).trans e⟩,subset_union_right⟩⟩)
    intro a h b k
    obtain ⟨ha,sa⟩ := (is_full h3).mp h
    obtain ⟨hb,sb⟩ := (is_full h3).mp k
    exact equal_parts ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)
      ((inter_eq_right.mpr sa).trans (inter_eq_right.mpr sb).symm)
  have count := (band_totals F h3).1
  rw [← eq,← eq]
  by_cases ne : E = ∅
  · have eb : (band F S 1).card = 0 := by rw [eq,ne,empty_section uc hr,card_empty]
    rw [if_pos ne]
    split_ifs <;> omega
  rw [if_neg ne]
  by_cases pur : E ∈ band A S 0
  · have e := (cut E pur ez).resolve_left ne
    rw [if_pos pur,if_pos e]
    omega
  have erase : (band F S 0).card ≠ 1 := mt pure.mp pur
  rw [if_neg pur]
  split_ifs <;> omega

lemma global_deficit (uc : IsUnionClosed A) (hr : Rare A)
    (hs : S ∈ A) (h3 : S.card = 3) :
    3+3*((bases A S).card-(band A S 0).card)+(band A S 2).card ≤ (band A S 1).card := by
  have b := bases_count uc hs h3
  obtain ⟨cnt,deg⟩ := band_totals A h3
  have d := cap_sum hr S
  rw [h3] at d
  have l := card_le_card (zero_le_bases A S)
  have pa := card_pos.mpr (show A.Nonempty from ⟨_,hs⟩)
  omega

lemma canonical_triple_cut (uc : IsUnionClosed A) (he : ∅ ∈ A) (hr : Rare A)
    (hs : S ∈ A) (h3 : S.card = 3) {D : Finset n} (hd : D ∈ band A S 0)
    (d3 : D.card = 3) (can : D ∪ S ∈ canonical A) :
    (A.card-1)/2+9+2*((bases A S).card-(band A S 0).card) ≤ 3*(band A S 0).card := by
  let C := exterior A S
  have c4 : 4 ≤ C.card := exterior_four uc he hr hs h3
  have nc : ¬ C ⊆ D ∪ S := by
    intro sub
    have b : C ⊆ D := fun _ h ↦ (mem_union.mp (sub h)).resolve_right
      (disjoint_left.mp exterior_disjoint h)
    have g := card_le_card b
    omega
  rcases mem_insert.mp can with e|h
  · exact False.elim (nc (e.symm ▸ exterior_sub))
  obtain ⟨x,_,e⟩ := mem_image.mp h
  have hx : x ∈ C := by
    by_contra nx
    apply nc
    rw [← e]
    exact floor_le (exterior_mem uc he) nx
  have cut : ∀ E ∈ band A S 0, x ∉ E → E=∅ ∨ E=D := by
    intro E h ex
    by_cases z : E = ∅
    · exact Or.inl z
    have sub := floor_le (mem_zero.mp h).1 ex
    rw [e] at sub
    have ed : E ⊆ D := fun _ hE ↦ (mem_union.mp (sub hE)).resolve_right
      (disjoint_left.mp (disjoint_iff_inter_eq_empty.mpr (mem_zero.mp h).2) hE)
    exact Or.inr (eq_of_subset_of_card_le ed (d3.le.trans (min_three uc hr (mem_zero.mp h).1 z)))
  have b := sum_le_sum (squeezed_fibre uc he hr hs h3 hx cut)
  have cv : exterior A S ∈ bases A S := mem_image.mpr ⟨_,exterior_mem uc he,
    sdiff_eq_self_of_disjoint exterior_disjoint⟩
  have ev : ∅ ∈ bases A S := mem_image.mpr ⟨∅,he,empty_sdiff _⟩
  have dv := zero_le_bases A S hd
  have inc : ∀ r ∈ A.filter (x ∉ ·), r \ S ∈ bases A S :=
    fun _ h ↦ mem_image_of_mem _ (mem_filter.mp h).1
  have ac := card_eq_sum_card_fiberwise (s:=A.filter (x ∉ ·)) (t:=bases A S)
    (f:=(· \ S)) inc
  simp only [sum_add_distrib,← mul_sum] at b
  rw [← ac,section_sum,section_sum,sum_bits (zero_le_bases A S)] at b
  simp [cv,ev,dv] at b
  have count : degree A x + (A.filter (x ∉ ·)).card = A.card :=
    card_filter_add_card_filter_not (s:=A) (x ∈ ·)
  have a := hr x
  have z := global_deficit uc hr hs h3
  omega

lemma many_mature (uc : IsUnionClosed A) (he : ∅ ∈ A) (hr : Rare A)
    (hs : S ∈ A) (h3 : S.card = 3)
    (low : 3*(band A S 0).card < (A.card-1)/2+9+2*((bases A S).card-(band A S 0).card)) :
    (band A S 0).card ≤ rowExcess (innerRows A S)+(mature A S).card+2 := by
  let P := innerRows A S
  let T := layer P 3
  have sub : T ⊆ P := filter_subset _ _
  have big : ∀ D ∈ P, 1 ≤ (D.card-3) + (if D ∈ T then 1 else 0) := by
    intro D h
    obtain ⟨ne,g⟩ := mem_erase.mp (mem_erase.mp h).2
    have ge := min_three uc hr (mem_zero.mp g).1 ne
    simp only [T,layer,mem_filter,h,true_and]
    split_ifs <;> omega
  have short := sum_le_sum big
  rw [sum_add_distrib,sum_bits sub,sum_const,smul_eq_mul,mul_one] at short
  have mt : T.card ≤ (mature A S).card := by
    apply card_le_card_of_injOn (· ∪ S)
    · intro D h
      obtain ⟨p,d⟩ := mem_filter.mp h
      obtain ⟨ne,g⟩ := mem_erase.mp (mem_erase.mp p).2
      obtain ⟨ha,dg⟩ := mem_zero.mp g
      have nc : D ∪ S ∉ canonical A :=
        fun k ↦ Nat.not_le.mpr low (canonical_triple_cut uc he hr hs h3 g d k)
      refine mem_filter.mpr ⟨(is_full h3).mpr
        ⟨mem_sdiff.mpr ⟨uc _ ha _ hs,nc⟩,subset_union_right⟩,?_⟩
      rw [tail_image,sdiff_eq_self_of_disjoint (disjoint_iff_inter_eq_empty.mpr dg)]
      exact ⟨ha,ne⟩
    intro D h E k eq
    have ds {D : Finset n} (h : D ∈ T) : (D ∪ S) \ S = D := by
      have g := (mem_erase.mp (mem_erase.mp (sub h)).2).2
      rw [tail_image,sdiff_eq_self_of_disjoint (disjoint_iff_inter_eq_empty.mpr (mem_zero.mp g).2)]
    exact (ds h).symm.trans ((congrArg (· \ S) eq).trans (ds k))
  have len : (band A S 0).card ≤ P.card+2 := by
    unfold P innerRows
    rw [card_erase_eq_ite,card_erase_eq_ite (s:=band A S 0)]
    split_ifs <;> omega
  change (band A S 0).card ≤ (∑ r ∈ P, (r.card-3)) + _ + _
  omega

lemma counted_sections (A : Finset (Finset n)) (S : Finset n) (j : ℕ) (B : Finset (Finset n)) :
    ((band A S j).filter fun r ↦ r \ S ∈ B).card =
      ∑ D ∈ B, (sectionAt A S j D).card := by
  let Y := (band A S j).filter fun r ↦ r \ S ∈ B
  have eq (D) (h : D ∈ B) : (Y.filter fun r ↦ r \ S = D) = sectionAt A S j D := by
    ext r
    simp only [Y,sectionAt,mem_filter]
    exact ⟨fun g ↦ ⟨g.1.1,g.2⟩,fun g ↦ ⟨⟨g.1,g.2.symm ▸ h⟩,g.2⟩⟩
  have inc : ∀ r ∈ Y, r \ S ∈ B := fun _ h ↦ (mem_filter.mp h).2
  apply (card_eq_sum_card_fiberwise (s:=Y) (t:=B) (f:=(· \ S)) inc).trans
  exact sum_congr rfl (fun D h ↦ congrArg card (eq D h))

def pairRows (A : Finset (Finset n)) (S : Finset n) :=
  (band A S 2).filter fun r ↦ r \ S ∈ (band A S 0).erase (exterior A S)

lemma exterior_sections (uc : IsUnionClosed A) (he : ∅ ∈ A) (hr : Rare A)
    (hs : S ∈ A) (h3 : S.card = 3) :
    (sectionAt A S 1 (exterior A S)).card = 3 ∧ 3 ≤ (sectionAt A S 2 (exterior A S)).card := by
  let C := exterior A S
  have card₁ : (sectionAt A S 1 C).card = 3 := by
    have eq : sectionAt A S 1 C = S.image (insert · C) := by
      ext r
      constructor
      · intro h
        obtain ⟨x,hx,_,e⟩ := unit_split h
        exact mem_image.mpr ⟨x,hx,e.symm⟩
      intro h
      obtain ⟨x,hx,rfl⟩ := mem_image.mp h
      rw [← singleton_union,union_comm]
      refine mem_filter.mpr ⟨mem_filter.mpr
        ⟨exterior_single uc he hr hs h3 hx,?_⟩,exterior_tail (singleton_subset_iff.mpr hx)⟩
      rw [exterior_trace (singleton_subset_iff.mpr hx),card_singleton]
    have inj : Set.InjOn (insert · C) ↑S := by
      intro x hx y _ e
      change insert x C = insert y C at e
      have g : x ∈ insert y C := by rw [← e]; exact mem_insert_self x C
      exact (mem_insert.mp g).resolve_right (fun h ↦ disjoint_left.mp exterior_disjoint h hx)
    rw [eq,card_image_of_injOn inj,h3]
  exact ⟨card₁,card₁.ge.trans (section_cube uc he hr hs h3)⟩

lemma single_limits (uc : IsUnionClosed A) (he : ∅ ∈ A) (hr : Rare A)
    (hs : S ∈ A) (h3 : S.card = 3) :
    6+2*((bases A S).card-(band A S 0).card) ≤ (singles A S).card ∧
      (singles A S).card ≤ (pairRows A S).card + (band A S 0).card + 1 := by
  let H := band A S 0
  let C := exterior A S
  have cm : C ∈ H := mem_zero.mpr
    ⟨exterior_mem uc he,disjoint_iff_inter_eq_empty.mp exterior_disjoint⟩
  have ne : C ≠ ∅ := nonempty_iff_ne_empty.mp
    (card_pos.mp (lt_of_lt_of_le (by decide) (exterior_large uc hr hs h3)))
  have em : ∅ ∈ H.erase C := mem_erase.mpr ⟨ne.symm,mem_zero.mpr ⟨he,empty_inter _⟩⟩
  let j := fun D ↦ (sectionAt A S 1 D).card
  let p := fun D ↦ (sectionAt A S 2 D).card
  have purej : (singles A S).card = ∑ D ∈ H, j D := by
    have eq : singles A S = (band A S 1).filter fun r ↦ r \ S ∈ H := by
      ext r
      simp only [singles,mem_filter]
      exact ⟨fun h ↦ ⟨h.1,mem_zero.mpr ⟨h.2,disjoint_iff_inter_eq_empty.mp sdiff_disjoint⟩⟩,
        fun h ↦ ⟨h.1,(mem_zero.mp h.2).1⟩⟩
    exact (congrArg card eq).trans (counted_sections A S 1 H)
  have purep : (pairRows A S).card = ∑ D ∈ H.erase C, p D :=
    counted_sections A S 2 (H.erase C)
  have deficit := global_deficit uc hr hs h3
  have impure := sum_le_sum (s:=bases A S \ H) (fun D _ ↦ section_one (S:=S) uc D)
  have pure := sum_le_sum (s:=(H.erase C).erase ∅) (fun D _ ↦ section_one (S:=S) uc D)
  simp only [sum_add_distrib,sum_const,smul_eq_mul,mul_one] at impure pure
  have incl : H ⊆ bases A S := zero_le_bases A S
  rw [card_sdiff_of_subset incl] at impure
  rw [card_erase_of_mem em,card_erase_of_mem cm] at pure
  have sec (k : ℕ) := section_sum A S k
  have j₁ : (∑ D ∈ bases A S \ H, j D) + ∑ D ∈ H, j D = (band A S 1).card :=
    (sum_sdiff incl).trans (sec 1)
  have p₁ : (∑ D ∈ bases A S \ H, p D) + ∑ D ∈ H, p D = (band A S 2).card :=
    (sum_sdiff incl).trans (sec 2)
  have j₂ := add_sum_erase H j cm
  have p₂ := add_sum_erase H p cm
  have j₃ := add_sum_erase (H.erase C) j em
  have p₃ := add_sum_erase (H.erase C) p em
  have j₀ : j ∅ = 0 := by unfold j;rw [empty_section uc hr,card_empty]
  obtain ⟨jg,pg⟩ := exterior_sections uc he hr hs h3
  change j C = 3 at jg
  change 3 ≤ p C at pg
  change 3+3*((bases A S).card-H.card)+(band A S 2).card ≤ (band A S 1).card at deficit
  change (∑ D ∈ bases A S \ H, j D) ≤ (∑ D ∈ bases A S \ H, p D)+_ at impure
  change (∑ D ∈ (H.erase C).erase ∅, j D) ≤ (∑ D ∈ (H.erase C).erase ∅, p D)+_ at pure
  change 6+2*((bases A S).card-H.card) ≤ (singles A S).card ∧
    (singles A S).card ≤ (pairRows A S).card+H.card+1
  constructor <;> omega

def extraFull (A : Finset (Finset n)) (S : Finset n) :=
  (band (remainder A \ core A S) S 3).erase S

lemma full_sum (uc : IsUnionClosed A) (hs : S ∈ A) (h3 : S.card = 3) :
    (bases A S).card+1 ≤ (extraFull A S).card+(mature A S).card+(support A).card := by
  let I := (support A \ S).image (floorRow A)
  let B := extraFull A S ∪ mature A S
  have sub : band A S 3 ⊆ insert S (insert (support A) (B ∪ I)) := by
    intro r h
    obtain ⟨ha,ss⟩ := (is_full h3).mp h
    by_cases ne : r = S
    · exact mem_insert.mpr (Or.inl ne)
    refine mem_insert_of_mem ?_
    by_cases can : r ∈ canonical A
    · rcases mem_insert.mp can with e|k
      · exact mem_insert.mpr (Or.inl e)
      obtain ⟨i,hi,e⟩ := mem_image.mp k
      have ni : i ∉ S := by
        intro z
        exact missed (A:=A) i (e.symm ▸ ss z)
      exact mem_insert_of_mem (mem_union_right _ (mem_image.mpr ⟨_,mem_sdiff.mpr ⟨hi,ni⟩,e⟩))
    refine mem_insert_of_mem (mem_union_left _ ?_)
    have rem : r ∈ remainder A := mem_sdiff.mpr ⟨ha,can⟩
    by_cases co : r ∈ core A S
    · obtain ⟨p,_,z⟩ := core_tail co
      exact mem_union_right _ (mem_filter.mpr ⟨(is_full h3).mpr ⟨rem,ss⟩,
        (mem_zero.mp p).1,z (mem_filter.mp h).2⟩)
    exact mem_union_left _ (mem_erase.mpr ⟨ne,(is_full h3).mpr ⟨mem_sdiff.mpr ⟨rem,co⟩,ss⟩⟩)
  have i : I.card ≤ (support A \ S).card := card_image_le
  rw [card_sdiff_of_subset (subset_support hs),h3] at i
  have t := card_le_card (subset_support hs)
  have b : B.card ≤ (extraFull A S).card+(mature A S).card := card_union_le _ _
  have c := card_union_le B I
  have a := (card_le_card sub).trans (card_insert_le _ _)
  have z := card_insert_le (support A) (B ∪ I)
  rw [bases_count uc hs h3] at a
  omega

lemma extraHigh {r : Finset n} (h3 : S.card = 3) (g : r ∈ extraFull A S) :
    r ∈ remainder A \ core A S ∧ (r ∩ S).card = 3 ∧ 4 ≤ r.card := by
  obtain ⟨ne,h⟩ := mem_erase.mp g
  obtain ⟨hr,sub⟩ := (is_full h3).mp h
  have l := card_lt_card ((show S ⊂ r from ⟨sub,fun k ↦ ne (Subset.antisymm k sub)⟩))
  exact ⟨hr,(mem_filter.mp h).2,by omega⟩

lemma pairHigh (uc : IsUnionClosed A) (he : ∅ ∈ A) (hr : Rare A)
    (hs : S ∈ A) (h3 : S.card = 3) {r : Finset n} (h : r ∈ pairRows A S) :
    r ∈ remainder A \ core A S ∧ (r ∩ S).card = 2 ∧ 5 ≤ r.card := by
  obtain ⟨ha,k⟩ := mem_filter.mp h
  obtain ⟨ha,hk⟩ := mem_filter.mp ha
  obtain ⟨ne,d⟩ := mem_erase.mp k
  have nc : ¬ S ⊆ r := by intro h;rw [inter_eq_right.mpr h] at hk;omega
  have nt : ¬ exterior A S ⊆ r := by
    intro e
    apply ne
    refine Subset.antisymm (zero_sub d) ?_
    exact fun i hi ↦ mem_sdiff.mpr ⟨e hi,disjoint_left.mp exterior_disjoint hi⟩
  have surv : r ∉ canonical A := by
    intro t
    rcases mem_insert.mp t with eq|t
    · exact nc (eq.symm ▸ subset_support hs)
    obtain ⟨i,_,e⟩ := mem_image.mp t
    by_cases hi : i ∈ S
    · apply nt
      rw [← e]
      exact floor_le (exterior_mem uc he) (fun hm ↦ disjoint_left.mp exterior_disjoint hm hi)
    exact nc (e ▸ floor_le hs hi)
  have len := card_sdiff_add_card_inter r S
  have nz : r \ S ≠ ∅ := by
    intro z
    rw [z,card_empty] at len
    have p := min_three uc hr ha (by intro e;rw [e,empty_inter,card_empty] at hk;omega)
    omega
  have p := min_three uc hr (mem_zero.mp d).1 nz
  exact ⟨mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨ha,surv⟩,fun g ↦ (core_tail g).2.1 hk⟩,hk,by omega⟩

lemma excess_restriction (sp : Separates A) (uc : IsUnionClosed A) (he : ∅ ∈ A)
    (hr : Rare A) (hn : (support A).Nonempty) (hs : S ∈ A) (h3 : S.card = 3)
    {R : ℕ} (hR : R + (support A).card = (A.card-1)/2) :
    3*(A.card-(support A).card-2)+4*(exterior A S).card+(singles A S).card+
      3*(mature A S).card+rowExcess (innerRows A S)+2*(pairRows A S).card+
      (extraFull A S).card ≤ (support A).card*R+12 := by
  let G := remainder A \ core A S
  have ph := fun {r} (h : r ∈ pairRows A S) ↦ pairHigh uc he hr hs h3 h
  have fh := fun {r} (h : r ∈ extraFull A S) ↦ extraHigh h3 h
  have pin : pairRows A S ⊆ G := fun _ h ↦ (ph h).1
  have fin : extraFull A S ⊆ G := fun _ h ↦ (fh h).1
  have all : ∀ r ∈ G, 3+2*(if r ∈ pairRows A S then 1 else 0) +
      (if r ∈ extraFull A S then 1 else 0) ≤ r.card := by
    intro r h
    obtain ⟨rem,ex⟩ := mem_sdiff.mp h
    have lo := min_three uc hr (mem_sdiff.mp rem).1 (fun e ↦ ex (e.symm ▸ empty_core he))
    by_cases p : r ∈ pairRows A S
    · obtain ⟨_,a,b⟩ := ph p
      rw [if_pos p]
      split
      next z => have := (fh z).2.1;omega
      omega
    rw [if_neg p]
    split
    next z => have := (fh z).2.2;omega
    omega
  have bits := sum_le_sum all
  simp only [sum_add_distrib,← mul_sum] at bits
  rw [sum_bits pin,sum_bits fin,sum_const,smul_eq_mul] at bits
  have cu := core_sub uc he hr hs h3
  have lb := core_lower_refined uc he hr hs h3
  have count := core_count A S
  have tot := remainder_card uc he sp
  have nl := card_pos.mpr (remainder_nonempty sp uc he hr hn)
  have size := card_sdiff_add_card_eq_card cu
  have cap := residual_mass sp uc he hr hn hR
  rw [← sum_sdiff cu,core_weight] at cap
  unfold G at bits
  omega

lemma pure_counts_named (uc : IsUnionClosed A) (he : ∅ ∈ A) (hr : Rare A)
    (hs : S ∈ A) (h3 : S.card = 3) :
    let t := (bases A S).card - (band A S 0).card
    5+2*t ≤ (band A S 0).card ∧
      (A.card-1)/2+2 ≤ (singles A S).card+(band A S 0).card+2*t := by
  dsimp only
  have ab := section_budget uc he hr hs h3
  have low := missing_singles A h3
  have le := card_le_card (zero_le_bases A S)
  have eq := bases_count uc hs h3
  obtain ⟨cnt,deg⟩ := band_totals A h3
  have caps : (∑ i ∈ S, degree A i) ≤ 3*((A.card-1)/2) := by
    have ub : (∑ i ∈ S, degree A i) ≤ ∑ _ ∈ S, (A.card-1)/2 := by
      apply sum_le_sum
      intro i _
      have := hr i
      omega
    simpa [h3] using ub
  omega

set_option maxHeartbeats 650000 in
lemma forbidden_count54 {m d R c h t a p f q u : ℕ}
    (hd : 10 ≤ d) (hd' : d ≤ 11) (hm : m = 51 ∨ m = 53)
    (r : R+d = (m-1)/2) (hc : 4 ≤ c) (hc' : c+3 ≤ d)
    (hh : 5+2*t ≤ h) (ha : (m-1)/2+2 ≤ a+h+2*t)
    (hj : 6+2*t ≤ a) (hp : a ≤ p+h+1)
    (hf : h ≤ f+c+2) (hq : h+t+1 ≤ q+f+d)
    (hC : 3*(h+a+f)+4*c+u ≤ c*R+15)
    (hT : 3*(m-d-2)+4*c+a+3*f+u+(if c+3 < d then c-1 else 0) ≤ d*R+12)
    (hX : 3*(m-d-2)+4*c+a+3*f+u+2*p+q ≤ d*R+12)
    (h₁ : 7 ≤ h → 1 ≤ u) (h₄ : 9 ≤ h → 8 ≤ c → 4 ≤ u)
    (cut : 3*h < (m-1)/2+9+2*t → h ≤ u+f+2) : False := by
  have v : c*R ≤ c*((m-1)/2 - d) := Nat.mul_le_mul_left c (by omega)
  rcases hm with rfl|rfl <;> interval_cases d <;> split at hT <;> try omega
  all_goals by_cases dim : c ≤ 6 <;> try omega
  all_goals by_cases bound : h ≤ 12 <;> try omega
  all_goals by_cases bound₂ : t ≤ 2 <;> omega

/-- The reduced cases with 51 and 53 rows are impossible. -/
theorem no_small_odd (sp : Separates A) (uc : IsUnionClosed A) (he : ∅ ∈ A)
    (hr : Rare A) (hn : (support A).Nonempty) (ma : A.card = 51 ∨ A.card = 53) :
    False := by
  have hd := ten_columns sp uc he hr hn
  have hd' := fifty_narrow sp uc he hr hn ma
  obtain ⟨S,hs,h3⟩ := triple_fifty sp uc he hr hn ma hd'
  let R := (A.card-1)/2 - (support A).card
  have r : R+(support A).card = (A.card-1)/2 := by unfold R;omega
  obtain ⟨hh,ha⟩ := pure_counts_named uc he hr hs h3
  obtain ⟨hj,hp⟩ := single_limits uc he hr hs h3
  obtain ⟨hC,hT⟩ := refined_restrictions sp uc he hr hn hs h3 r
  obtain ⟨h₁,h₄⟩ := inner_estimate uc he hr hs h3
  have hX := excess_restriction sp uc he hr hn hs h3 r
  have hq := full_sum uc hs h3
  have cut := many_mature uc he hr hs h3
  have l := card_le_card (zero_le_bases A S)
  refine forbidden_count54 hd hd' ma r (exterior_four uc he hr hs h3)
    (support_split hs h3) hh ha hj hp (mature_count uc he hs h3)
    (q:=(extraFull A S).card) ?_ hC hT hX h₁ h₄ cut
  omega

lemma augmented_big_odd [Nonempty n] (ha : A ≠ {∅}) (uc : IsUnionClosed A)
    (he : ∅ ∈ A) (hm : A.card = 51 ∨ A.card = 53) :
    ∃ i : n, (1 / 2 : ℚ) * #A ≤ #{x ∈ A | i ∈ x} := by
  by_contra bad
  obtain ⟨B,buc,be,br,bsp,bc,bn,_⟩ := reduce uc ha bad
  rw [insert_eq_of_mem he] at bc
  exact no_small_odd bsp buc be br bn (by omega)

lemma case_large_odd [Nonempty n] (ha : A ≠ {∅}) (uc : IsUnionClosed A)
    (hm : A.card = 51 ∨ A.card = 53) :
    ∃ i : n, (1 / 2 : ℚ) * #A ≤ #{x ∈ A | i ∈ x} := by
  by_cases he : ∅ ∈ A
  · exact augmented_big_odd ha uc he hm
  obtain ⟨r,hr,mi⟩ := exists_min_image A card (card_pos.mp (by omega))
  let B := A.erase r
  let C := insert ∅ B
  have bc := min_erase_closed uc mi
  have eq : C.card = A.card := by
    have ne : ∅ ∉ B := fun h ↦ he (mem_erase.mp h).2
    rw [show C = insert ∅ B from rfl,card_insert_of_notMem ne]
    exact card_erase_add_one hr
  have cc : IsUnionClosed C := by
    intro s hs t ht
    rcases mem_insert.mp hs with rfl|hs
    · simpa using ht
    rcases mem_insert.mp ht with rfl|ht
    · rw [union_empty]; exact mem_insert_of_mem hs
    exact mem_insert_of_mem (bc _ hs _ ht)
  have ce : C ≠ {∅} := by intro e; rw [e,card_singleton] at eq; omega
  obtain ⟨i,hi⟩ := augmented_big_odd ce cc (mem_insert_self _ _) (by omega)
  have sub : C.filter (i ∈ ·) ⊆ A.filter (i ∈ ·) := by
    intro s hs
    obtain ⟨hc,hi⟩ := mem_filter.mp hs
    rcases mem_insert.mp hc with rfl|hb
    · simp at hi
    exact mem_filter.mpr ⟨(mem_erase.mp hb).2,hi⟩
  rw [eq] at hi
  exact ⟨i,hi.trans (by exact_mod_cast card_le_card sub)⟩

/-- Frankl's half-frequency bound for every family of at most 54 members. -/
theorem union_closed_54 [Nonempty n] (ha : A ≠ {∅}) (uc : IsUnionClosed A)
    (hm : A.card ≤ 54) :
    ∃ i : n, (1 / 2 : ℚ) * #A ≤ #{x ∈ A | i ∈ x} := by
  by_cases h : A.card ≤ 50
  · exact union_closed_50 ha uc h
  by_cases odd : A.card = 51 ∨ A.card = 53
  · exact case_large_odd ha uc odd
  obtain ⟨r,hr,mi⟩ := exists_min_image A card (card_pos.mp (by omega))
  have hsize := card_erase_add_one hr
  have pos : (A.erase r).card = 51 ∨ (A.erase r).card = 53 := by omega
  have nc : A.erase r ≠ {∅} := by
    intro e
    rw [e,card_singleton] at pos
    omega
  obtain ⟨i,hi⟩ := case_large_odd nc (min_erase_closed uc mi) pos
  have z : ((A.erase r).card:ℚ) ≤ 2 * (((A.erase r).filter (i ∈ ·)).card:ℚ) := by linarith
  have z' : (A.erase r).card ≤ 2 * ((A.erase r).filter (i ∈ ·)).card := by exact_mod_cast z
  have le := card_le_card (filter_subset_filter (i ∈ ·) (erase_subset r A))
  have q : (A.card:ℚ) ≤ 2 * ((A.filter (i ∈ ·)).card:ℚ) := by
    exact_mod_cast (show A.card ≤ 2 * (A.filter (i ∈ ·)).card by omega)
  exact ⟨i,by linarith⟩

end FranklTrace

#print axioms FranklTrace.rank_inequality
#print axioms FranklTrace.union_closed_nine
#print axioms FranklTrace.ground_nine
#print axioms FranklTrace.no_small_odd
#print axioms FranklTrace.union_closed_54
#print axioms FranklTrace.pure_counts
#print axioms FranklTrace.rowExcess_four
#print axioms FranklTrace.refined_restrictions
#print axioms FranklTrace.family_card
#print axioms FranklTrace.weighted_restriction
#print axioms FranklTrace.union_closed_four
#print axioms FranklTrace.union_closed_many_heavy
#print axioms FranklTrace.counterexample_bound
#print axioms FranklTrace.union_closed_of_many_columns
#print axioms FranklTrace.union_closed_of_density
