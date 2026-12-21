import GraphSource
import GraphProjection

/-!
# Logarithmic error bounds for independent generator selection

The conditional entropy loss is convex in the logarithm of the error.
This permits pointwise estimates even when the support sizes differ
within a generator.
-/
namespace FranklSource
open Finset Real UnionClosed FranklGraph FranklLinear FranklQuartic
noncomputable section
open scoped Classical
variable {n : Type*} [DecidableEq n] {G A : Finset (Finset n)} {x : Finset n}

def bits (a : ℝ) := -(a * log a + (1-a)*log (1-a))

def loss (a z : ℝ) :=
  (a+z)*log (a+z) - a*log a - z*log z

def logLoss (a t : ℝ) := loss a (exp t)

def grad (a t : ℝ) := exp t * (log (a + exp t)-t)

lemma loss_formula {a z : ℝ} (ha : 0 < a) (hz : 0 < z) :
    loss a z = a * log ((a+z)/a) + z * log ((a+z)/z) := by
  have q := add_pos ha hz
  rw [loss,log_div q.ne' ha.ne',log_div q.ne' hz.ne']
  ring

lemma source_exact {a z : ℝ} (ha : 0 < a) (hz : 0 < z) :
    sourceRate a (a/(a+z)) z = bits a - loss a z := by
  have q := add_pos ha hz
  have e : 1 - a/(a+z) = z/(a+z) := by field_simp;ring
  rw [sourceRate,bits,loss,e,log_div ha.ne' q.ne',log_div hz.ne' q.ne']
  ring

lemma loss_deriv {a : ℝ} (ha : 0 < a) (t : ℝ) :
    HasDerivAt (logLoss a) (grad a t) t := by
  have b := ((Real.hasDerivAt_mul_log (add_pos ha (exp_pos t)).ne').comp t
    ((Real.hasDerivAt_exp t).const_add a)).sub_const (a*log a)
  have c := (Real.hasDerivAt_mul_log (exp_pos t).ne').comp t (Real.hasDerivAt_exp t)
  convert b.sub c using 1 <;> first | rfl | (simp only [grad,log_exp]; ring)

lemma grad_deriv {a : ℝ} (ha : 0 < a) (t : ℝ) :
    HasDerivAt (grad a) (grad a t + exp t * (exp t / (a+exp t) - 1)) t := by
  have b := (((Real.hasDerivAt_exp t).const_add a).log (add_pos ha (exp_pos t)).ne').sub
    (hasDerivAt_id' t)
  exact (Real.hasDerivAt_exp t).mul b

lemma loss_convex {a : ℝ} (ha : 0 < a) :
    ConvexOn ℝ Set.univ (logLoss a) := by
  have eq : deriv (logLoss a) = grad a := funext (fun t ↦ (loss_deriv ha t).deriv)
  apply convexOn_of_deriv2_nonneg' convex_univ
  · exact (show Differentiable ℝ (logLoss a) from
      fun t ↦ (loss_deriv ha t).differentiableAt).differentiableOn
  · rw [eq]
    exact (show Differentiable ℝ (grad a) from
      fun t ↦ (grad_deriv ha t).differentiableAt).differentiableOn
  intro t _
  rw [Function.iterate_succ_apply',Function.iterate_one,eq,(grad_deriv ha t).deriv]
  have ep := exp_pos t
  have ap := add_pos ha ep
  have h := log_le_sub_one_of_pos (div_pos ep ap)
  rw [log_div ep.ne' ap.ne',log_exp] at h
  unfold grad
  linarith only [mul_le_mul_of_nonneg_left h ep.le]

lemma loss_mono {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (le : b ≤ c) :
    loss a b ≤ loss a c := by
  have mon : Monotone (logLoss a) := by
    apply monotone_of_deriv_nonneg (fun t ↦ (loss_deriv ha t).differentiableAt)
    intro t
    rw [(loss_deriv ha t).deriv]
    apply mul_nonneg (exp_pos t).le
    have h := log_le_log (exp_pos t) (show exp t ≤ a+exp t by linarith)
    rw [log_exp] at h
    exact sub_nonneg.mpr h
  have h := mon (log_le_log hb le)
  simpa [logLoss,exp_log hb,exp_log (hb.trans_le le)] using h

omit [DecidableEq n] in
lemma geometric_loss {d : ℕ} (size : x.card = d) {e a : ℝ} (ha : 0 < a) (he : 0 < e)
    (hd : 0 < d) (w : n → ℝ) (pos : ∀ p ∈ x, 0 < w p)
    (le : (d:ℝ) * log e ≤ ∑ p ∈ x, log (w p)) :
    (d:ℝ) * loss a e ≤ ∑ p ∈ x, loss a (w p) := by
  let b : n → ℝ := fun _ ↦ (d:ℝ)⁻¹
  have h : 0 < (d:ℝ) := by exact_mod_cast hd
  have norm : ∑ p ∈ x, b p = 1 := by simp [b,size,h.ne']
  have j := (loss_convex ha).map_sum_le
    (fun _ (_ : _ ∈ x) ↦ (inv_pos.mpr h).le) norm
    (p:=fun p ↦ log (w p)) (fun _ _ ↦ Set.mem_univ _)
  have eq (p) (hp : p ∈ x) : logLoss a (log (w p)) = loss a (w p) := by
    rw [logLoss,exp_log (pos p hp)]
  simp only [smul_eq_mul,← mul_sum] at j
  rw [sum_congr rfl eq] at j
  have bnd : log e ≤ (d:ℝ)⁻¹ * ∑ p ∈ x, log (w p) :=
    (le_inv_mul_iff₀ h).mpr le
  have e' := exp_le_exp.mpr bnd
  rw [exp_log he] at e'
  exact (le_inv_mul_iff₀ h).mp ((loss_mono ha he e').trans j)

/-- The common probability for the multiplicity-four application. -/
def alpha : ℝ := 13/40

def trial (r : ℕ) := (1-alpha) * (1-(1-alpha)^(r-1))^8

lemma upperLog {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    log x ≤ log y + x/y - 1 := by
  have t := log_le_sub_one_of_pos (div_pos hx hy)
  rw [log_div hx.ne' hy.ne'] at t
  linarith

lemma bits_alpha : 0.6304 < bits alpha := by
  have p := upperLog (show 0 < alpha by norm_num [alpha])
    (by norm_num : (0:ℝ) < 1/3)
  have q := upperLog (show 0 < 1-alpha by norm_num [alpha])
    (by norm_num : (0:ℝ) < 2/3)
  rw [log_div (by norm_num) (by norm_num),log_one] at p
  rw [log_div (by norm_num) (by norm_num)] at q
  unfold bits
  unfold alpha at *
  linarith only [p,q,log_two_lt_d9,log_three_gt_d9]

lemma private_rate :
    0.6303 < sourceRate alpha (9999/10000) 0 := by
  have h := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < (9999/10000)⁻¹)
  rw [log_inv] at h
  have b := bits_alpha
  unfold bits at b
  unfold sourceRate
  unfold alpha at *
  linarith only [h,b]

lemma unit2 : unitCost 2 < 0.62123 := by
  norm_num [unitCost]
  linarith only [log_two_lt_d9,log_three_lt_d9]

lemma unit3 : unitCost 3 < 0.557 := by
  have t := upperLog (by norm_num : (0:ℝ) < 7) (by norm_num : (0:ℝ) < 2^3)
  rw [log_pow] at t
  norm_num [unitCost]
  linarith only [t,log_two_lt_d9]

lemma unit4 : unitCost 4 < 0.512 := by
  have t : log 15 = log 3 + log 5 := by
    rw [← log_mul (by norm_num) (by norm_num)]
    norm_num
  norm_num [unitCost]
  linarith only [t,log_two_lt_d9,log_three_lt_d9,log_five_lt_d9]

lemma single_unit : unitCost 1 < 0.69315 := by
  norm_num [unitCost]
  linarith only [log_two_lt_d9]

lemma loss2 : loss alpha (trial 2) < 0.001 := by
  have a : 0 < alpha := by norm_num [alpha]
  have e : 0 < trial 2 := by norm_num [trial,alpha]
  have h := upperLog (div_pos (add_pos a e) a) zero_lt_one
  have k := upperLog (div_pos (add_pos a e) e) (by norm_num : (0:ℝ) < 2^12)
  rw [log_one] at h
  rw [log_pow] at k
  rw [loss_formula a e]
  norm_num [trial,alpha] at *
  linarith only [h,k,log_two_lt_d9]

lemma loss3 : loss alpha (trial 3) < 0.027 := by
  have a : 0 < alpha := by norm_num [alpha]
  have e : 0 < trial 3 := by norm_num [trial,alpha]
  have h := upperLog (div_pos (add_pos a e) a) zero_lt_one
  have k := upperLog (div_pos (add_pos a e) e) (by norm_num : (0:ℝ) < 2^6)
  rw [log_one] at h
  rw [log_pow] at k
  rw [loss_formula a e]
  norm_num [trial,alpha] at *
  linarith only [h,k,log_two_lt_d9]

lemma loss4 : loss alpha (trial 4) < 0.117 := by
  have a : 0 < alpha := by norm_num [alpha]
  have e : 0 < trial 4 := by norm_num [trial,alpha]
  have h := upperLog (div_pos (add_pos a e) a) (by norm_num : (0:ℝ) < 2*5/3^2)
  have k := upperLog (div_pos (add_pos a e) e) (by norm_num : (0:ℝ) < 2*5)
  rw [log_div (by norm_num : (2:ℝ)*5 ≠ 0) (by norm_num : (3:ℝ)^2 ≠ 0),log_pow,
    log_mul (by norm_num) (by norm_num)] at h
  rw [log_mul (by norm_num) (by norm_num)] at k
  rw [loss_formula a e]
  norm_num [trial,alpha] at *
  linarith only [h,k,log_two_lt_d9,log_three_gt_d9,log_five_lt_d9]

lemma cost_rate {r : ℕ} (lo : 2 ≤ r) (hi : r ≤ 4) :
    unitCost r + loss alpha (trial r) < bits alpha := by
  interval_cases r
  · linarith only [unit2,loss2,bits_alpha]
  · linarith only [unit3,loss3,bits_alpha]
  linarith only [unit4,loss4,bits_alpha]

lemma unit_max {r : ℕ} (lo : 2 ≤ r) (hi : r ≤ 4) :
    unitCost r < 0.62123 := by
  interval_cases r
  · exact unit2
  · linarith only [unit3]
  linarith only [unit4]

def single (G : Finset (Finset n)) (x : Finset n) :=
  x.filter fun p ↦ rank G p = 1

def decoder (G : Finset (Finset n)) (x : Finset n) :=
  if (single G x).Nonempty then (9999:ℝ)/10000 else alpha/(alpha+error G alpha x)

lemma at_least_one (hx : x ∈ G) {p : n} (hp : p ∈ x) : 1 ≤ rank G p :=
  card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,hp⟩⟩

lemma single_estimate {d : ℕ} (size : x.card = d) (large : 8 ≤ d)
    (hx : x ∈ G) (cap : ∀ p, rank G p ≤ 4)
    (few : (single G x).card ≤ 1) (one : (single G x).Nonempty) :
    (∑ p ∈ x, unitCost (rank G p)) < d * sourceRate alpha (decoder G x) (error G alpha x) := by
  have each (p) (h : p ∈ x) : unitCost (rank G p) ≤
      0.62123 + if rank G p = 1 then 0.07192 else 0 := by
    split
    · next eq => rw [eq]; linarith only [single_unit]
    have l := at_least_one hx h
    exact (unit_max (by omega) (cap p)).le.trans (by linarith)
  have cost := sum_le_sum each
  rw [sum_add_distrib,← sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,size] at cost
  have lo : (8:ℝ) ≤ d := by exact_mod_cast large
  have z : error G alpha x = 0 := by
    obtain ⟨p,h⟩ := one
    obtain ⟨m,e⟩ := mem_filter.mp h
    rw [error,prod_eq_zero m (by simp [e]),mul_zero]
  have cnt : ((x.filter fun p ↦ rank G p = 1).card:ℝ) ≤ 1 := by
    unfold single at few
    exact_mod_cast few
  rw [decoder,if_pos one,z]
  have h := mul_lt_mul_of_pos_left private_rate (show (0:ℝ) < d by linarith)
  linarith only [h,lo,cost,cnt]

lemma supported_bounds {r : ℕ} (lo : 2 ≤ r) :
    0 < 1-(1-alpha)^(r-1) ∧ 1-(1-alpha)^(r-1) ≤ 1 := by
  have a : 0 < 1-alpha := by norm_num [alpha]
  have b : 1-alpha < 1 := by norm_num [alpha]
  exact ⟨sub_pos.mpr (pow_lt_one₀ a.le b (by omega)),sub_le_self _ (by positivity)⟩

lemma shared_error (all : ∀ p ∈ x, 2 ≤ rank G p) : 0 < error G alpha x :=
  mul_pos (by norm_num [alpha]) (prod_pos (fun p h ↦ (supported_bounds (all p h)).1))

lemma shared_estimate {d : ℕ} (size : x.card = d) (large : 8 ≤ d)
    (cap : ∀ p, rank G p ≤ 4) (all : ∀ p ∈ x, 2 ≤ rank G p) :
    (∑ p ∈ x, unitCost (rank G p)) <
      d * (bits alpha - loss alpha (error G alpha x)) := by
  have base : 0 < 1-alpha := by norm_num [alpha]
  let c := fun p ↦ 1-(1-alpha)^(rank G p-1)
  have h (p) (hp : p ∈ x) : 0 < c p := (supported_bounds (all p hp)).1
  have trial_pos (p) (hp : p ∈ x) : 0 < trial (rank G p) :=
    mul_pos base (pow_pos (h p hp) _)
  have cost (p) (hp : p ∈ x) :
      log (1-alpha) + d * log (c p) ≤ log (trial (rank G p)) := by
    change _ ≤ log ((1-alpha)*(c p)^8)
    rw [log_mul base.ne' (pow_pos (h p hp) 8).ne',log_pow]
    have e := log_nonpos (h p hp).le (supported_bounds (all p hp)).2
    have w : ((8:ℕ):ℝ) ≤ d := by exact_mod_cast large
    exact add_le_add le_rfl (mul_le_mul_of_nonpos_right w e)
  have est : (d:ℝ) * log (error G alpha x) ≤ ∑ p ∈ x, log (trial (rank G p)) := by
    have t := sum_le_sum cost
    rw [sum_add_distrib,sum_const,nsmul_eq_mul,size,← mul_sum,← mul_add] at t
    change (d:ℝ)*log ((1-alpha)*∏ p ∈ x, c p) ≤ _
    rw [log_mul base.ne' (prod_pos h).ne',log_prod (fun p hp ↦ (h p hp).ne')]
    exact t
  have hd : 0 < d := by omega
  have lower := geometric_loss size (show 0 < alpha by norm_num [alpha]) (shared_error all)
    hd (fun p ↦ trial (rank G p)) trial_pos est
  have rate := sum_lt_sum_of_nonempty (card_pos.mp (show 0 < x.card by omega))
    (fun p hp ↦ cost_rate (all p hp) (cap p))
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,size] at rate
  linarith only [rate,lower]

lemma decoder_ok (hx : x ∈ G) : 0 < decoder G x ∧ decoder G x < 1 := by
  rw [decoder]
  split
  · norm_num
  next h =>
    have all (p) (m : p ∈ x) : 2 ≤ rank G p := by
      have lo := at_least_one hx m
      have ne : rank G p ≠ 1 := fun e ↦ h ⟨p,mem_filter.mpr ⟨m,e⟩⟩
      omega
    have e := shared_error all
    have a : 0 < alpha := by norm_num [alpha]
    exact ⟨by positivity,(div_lt_one (add_pos a e)).mpr (by linarith)⟩

lemma generator_gain {d : ℕ} (size : x.card = d) (large : 8 ≤ d)
    (hx : x ∈ G) (cap : ∀ p, rank G p ≤ 4) (few : (single G x).card ≤ 1) :
    (∑ p ∈ x, unitCost (rank G p)) < d * sourceRate alpha (decoder G x) (error G alpha x) := by
  by_cases one : (single G x).Nonempty
  · exact single_estimate size large hx cap few one
  have all (p) (m : p ∈ x) : 2 ≤ rank G p := by
    have lo := at_least_one hx m
    have ne : rank G p ≠ 1 := fun e ↦ one ⟨p,mem_filter.mpr ⟨m,e⟩⟩
    omega
  rw [decoder,if_neg one,source_exact (by norm_num [alpha]) (shared_error all)]
  exact shared_estimate size large cap all

lemma rank_four_large {d : ℕ} (uc : IsUnionClosed A) (gen : Generates A G)
    (h0 : ∅ ∈ A) (lin : Linear G) (size : ∀ x ∈ G, x.card = d) (large : 8 ≤ d)
    (cap : ∀ p, rank G p ≤ 4) (few : ∀ x ∈ G, (single G x).card ≤ 1)
    (gn : G.Nonempty) (rare : Rare A) : False := by
  have lower := lower_source uc h0 gen lin (show 0 < alpha by norm_num [alpha])
    (show alpha < 1 by norm_num [alpha]) (decoder G) (fun _ h ↦ decoder_ok h)
  have upper := upper_source gen rare ⟨∅,h0⟩ size
  have step := sum_lt_sum_of_nonempty gn
    (fun x hx ↦ generator_gain (size x hx) large hx cap (few x hx))
  rw [← mul_sum] at step
  exact (not_lt_of_ge (mul_le_mul_of_nonneg_left lower (Nat.cast_nonneg d)))
    (upper.trans_lt step)

/-- The exact half-frequency conclusion for d-uniform linear generation
with at most four generators per point and at most one private point in
each generator. There is no upper bound on d. -/
theorem linear_uniform_four_half [Nonempty n] {d : ℕ} (ha : A ≠ {∅})
    (uc : IsUnionClosed A) (gen : Generates A G) (lin : Linear G)
    (size : ∀ x ∈ G, x.card = d) (cap : ∀ p, rank G p ≤ 4)
    (few : ∀ x ∈ G, (single G x).card ≤ 1) :
    ∃ i : n, (1 / 2 : ℚ) * #A ≤ #{x ∈ A | i ∈ x} := by
  by_cases small : d ≤ 7
  · exact FranklSeven.linear_seven_half ha uc gen lin
      (fun x hx ↦ (size x hx).le.trans small)
  by_cases gn : G.Nonempty
  · by_contra! bad
    let B := insert (∅ : Finset n) A
    have closed : IsUnionClosed B := by
      intro s hs t ht
      rcases mem_insert.mp hs with eq|h
      · subst s
        simpa using ht
      rcases mem_insert.mp ht with eq|k
      · subst t
        simpa using hs
      exact mem_insert_of_mem (uc _ h _ k)
    have gen' : Generates B G := by
      refine ⟨gen.1.trans (subset_insert _ _),?_⟩
      intro s hs p hp
      rcases mem_insert.mp hs with eq|h
      · subst s
        simp at hp
      exact gen.2 s h p hp
    have rare : Rare B := by
      intro i
      have h : 2*((A.filter (i ∈ ·)).card:ℚ) < A.card := by linarith [bad i]
      have z : 2*(A.filter (i ∈ ·)).card < A.card := by exact_mod_cast h
      have e : B.filter (i ∈ ·) = A.filter (i ∈ ·) := by simp [B,filter_insert]
      rw [e]
      exact lt_of_lt_of_le z (card_le_card (subset_insert _ _))
    exact rank_four_large closed gen' (mem_insert_self _ _) lin size (by omega) cap few gn rare
  exact FranklSeven.linear_seven_half ha uc gen lin (fun x hx ↦ (gn ⟨x,hx⟩).elim)
end
end FranklSource
#print axioms FranklSource.linear_uniform_four_half
