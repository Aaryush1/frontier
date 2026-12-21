import Sparse
/-!
# Uniform power-sum bounds for distinct values along a single shortcut orbit
-/
open CollatzConjecture Finset Filter
namespace CollatzVisits
noncomputable section

/-- A finite selection of points on a single shortcut orbit starting at x. -/
def OnPath (x : ℕ) (S : Finset ℕ) : Prop := ∀ a ∈ S, ∃ i : ℕ, T^[i] x = a

variable {x : ℕ} {S : Finset ℕ} {s : ℝ}

lemma OnPath.mono {U : Finset ℕ} (h : OnPath x S) (hu : U ⊆ S) : OnPath x U :=
  fun a ha ↦ h a (hu ha)

lemma OnPath.card_bound (h : OnPath x S) {k : ℕ} (hh : ∀ a ∈ S, a < 2^k) :
    (S.card : ℝ) ≤ 7 * (rate:ℝ)^k := by
  have hc : S ⊆ visits x (2^k) :=
    fun a ha ↦ mem_visits.mpr ⟨hh a ha, h a ha⟩
  have hp := (Rat.cast_le (K:=ℝ)).mpr (visits_bound x k)
  push_cast at hp
  exact (Nat.cast_le.mpr (card_le_card hc)).trans hp

/-- Ratio of successive dyadic majorants. -/
def ρ (s : ℝ) := (rate:ℝ) / (2:ℝ)^s

lemma ρpos (s : ℝ) : 0 < ρ s := by
  unfold ρ rate
  norm_num
  positivity

lemma ρlt (h : (rate:ℝ) < (2:ℝ)^s) : ρ s < 1 :=
  (div_lt_one (by positivity)).mpr h

/-- Majorant for the tail above height 2^k. -/
def cap (s : ℝ) (k : ℕ) := (7 * rate:ℝ) * (ρ s)^k / (1-ρ s)

lemma cap_nonneg (h : (rate:ℝ) < (2:ℝ)^s) (k : ℕ) : 0 ≤ cap s k := by
  have hp : (0:ℝ) < rate := by exact_mod_cast rate_pos
  exact div_nonneg (mul_nonneg (by positivity) (pow_nonneg (ρpos s).le _)) (sub_nonneg.mpr (ρlt h).le)

lemma cap_step (h : (rate:ℝ) < (2:ℝ)^s) (k : ℕ) :
    cap s k - cap s (k+1) = (7 * rate:ℝ) * (ρ s)^k := by
  unfold cap
  rw [← sub_div, pow_succ]
  apply (div_eq_iff (sub_pos.mpr (ρlt h)).ne').mpr
  ring

lemma OnPath.shell (h : OnPath x S) (hs : 0 ≤ s) {k : ℕ} (hl : ∀ a ∈ S, 2^k ≤ a)
    (hh : ∀ a ∈ S, a < 2^(k+1)) :
    ∑ a ∈ S, (a:ℝ)^(-s) ≤ (7 * rate:ℝ) * (ρ s)^k := by
  calc
    _ ≤ S.card • ((2:ℝ)^k)^(-s) := by
      apply sum_le_card_nsmul
      intro a ha
      have hc : (2:ℝ)^k ≤ (a:ℝ) := by exact_mod_cast hl a ha
      exact Real.rpow_le_rpow_of_nonpos (by positivity) hc (neg_nonpos.mpr hs)
    _ = (S.card:ℝ) * ((2:ℝ)^k)^(-s) := by rw [nsmul_eq_mul]
    _ ≤ 7*(rate:ℝ)^(k+1) * ((2:ℝ)^k)^(-s) :=
          mul_le_mul_of_nonneg_right (h.card_bound hh) (by positivity)
    _ = _ := by
      rw [Real.rpow_neg (by positivity),← Real.rpow_natCast_mul (by norm_num),mul_comm (k:ℝ),
        Real.rpow_mul_natCast (by norm_num),ρ,div_pow,pow_succ,div_eq_mul_inv]
      ring

lemma OnPath.difference (h : OnPath x S) (hs : 0 ≤ s) (hr : (rate:ℝ) < (2:ℝ)^s)
    (k L : ℕ) (hl : ∀ a ∈ S, 2^k ≤ a) (hh : ∀ a ∈ S, a < 2^(k+L)) :
    ∑ a ∈ S, (a:ℝ)^(-s) ≤ cap s k - cap s (k+L) := by
  induction L generalizing S with
  | zero =>
    have hempty : S = ∅ := eq_empty_iff_forall_notMem.mpr fun a ha ↦
      (hh a ha).not_ge (hl a ha)
    simp [hempty]
  | succ L ih =>
    let p := fun a : ℕ ↦ a < 2^(k+L)
    rw [← sum_filter_add_sum_filter_not S p, ← add_assoc, ← sub_add_sub_cancel _ (cap s (k+L)),
      cap_step hr (k+L)]
    apply add_le_add
    · exact ih (h.mono (filter_subset _ _)) (fun a ha ↦ hl a (mem_filter.mp ha).1)
        (fun _ ha ↦ (mem_filter.mp ha).2)
    · exact (h.mono (filter_subset _ _)).shell hs
        (fun a ha ↦ le_of_not_gt (mem_filter.mp ha).2)
        (fun a ha ↦ hh a (mem_filter.mp ha).1)

theorem OnPath.tail (h : OnPath x S) (hs : 0 ≤ s) (hr : (rate:ℝ) < (2:ℝ)^s)
    (k : ℕ) (hl : ∀ a ∈ S, 2^k ≤ a) :
    ∑ a ∈ S, (a:ℝ)^(-s) ≤ cap s k := by
  have hh (a) (ha : a ∈ S) : a < 2^(k+S.sup id) :=
    lt_of_le_of_lt ((le_sup (f:=id) ha).trans (Nat.le_add_left _ _)) Nat.lt_two_pow_self
  exact (h.difference hs hr k _ hl hh).trans (sub_le_self _ (cap_nonneg hr _))

lemma rate_lt_one : (rate:ℝ) < (2:ℝ)^(1:ℝ) := by norm_num [rate]

lemma rate_lt_subunit : (rate:ℝ) < (2:ℝ)^(19/20:ℝ) := by
  apply (pow_lt_pow_iff_left₀ (by norm_num [rate]) (by positivity) (by decide : 20 ≠ 0)).mp
  rw [← Real.rpow_mul_natCast (by norm_num)]
  norm_num [rate, Real.rpow_natCast, Real.rpow_ofNat]

lemma ρ_one : ρ 1 = 85/88 := by norm_num [ρ,rate]

lemma cap_one (k : ℕ) : cap 1 k = (1190/3) * (85/88)^k := by
  rw [cap,ρ_one,rate]
  push_cast
  ring

/-- A uniform geometric tail bound in *height*, for any finite part of any
orbit. The reciprocal is summed only once for each distinct state. -/
theorem OnPath.reciprocal (h : OnPath x S) (k : ℕ) (hl : ∀ a ∈ S, 2^k ≤ a) :
    ∑ a ∈ S, (a:ℝ)⁻¹ ≤ (1190/3) * (85/88:ℝ)^k := by
  simpa only [Real.rpow_neg_one,cap_one] using h.tail (by norm_num) rate_lt_one k hl

lemma path_image (x : ℕ) (A : Finset ℕ) : OnPath x (A.image (fun i ↦ T^[i] x)) := by
  intro a ha
  obtain ⟨i,_,rfl⟩ := mem_image.mp ha
  exact ⟨i,rfl⟩

/-- Uniform bound over any finite selection of times with distinct states. -/
theorem time_tail {A : Finset ℕ} (hinj : Set.InjOn (fun i ↦ T^[i] x) ↑A)
    (hs : 0 ≤ s) (hr : (rate:ℝ) < (2:ℝ)^s)
    (k : ℕ) (hl : ∀ i ∈ A, 2^k ≤ T^[i] x) :
    ∑ i ∈ A, (T^[i] x:ℝ)^(-s) ≤ cap s k := by
  rw [← sum_image (f:=fun a : ℕ ↦ (a:ℝ)^(-s)) hinj]
  apply (path_image _ _).tail hs hr
  intro y hy
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
  exact hl i hi

/-- Every aperiodic shortcut trajectory has convergent reciprocal-power
series, even for real exponents strictly below one near the threshold. -/
theorem summability (hx : 0 < x) (h : Function.Injective (fun i ↦ T^[i] x))
    (hs : 0 ≤ s) (hr : (rate:ℝ) < (2:ℝ)^s) :
    Summable (fun i : ℕ ↦ (T^[i] x:ℝ)^(-s)) := by
  apply summable_of_sum_le (c:=cap s 0)
  · intro i
    change (0:ℝ) ≤ (T^[i] x:ℝ)^(-s)
    positivity
  intro A
  exact time_tail h.injOn hs hr 0 (fun i _ ↦ by rw [pow_zero]; exact orbit_pos hx i)

theorem summability_subunit (hx : 0 < x) (h : Function.Injective (fun i ↦ T^[i] x)) :
    Summable (fun i : ℕ ↦ (T^[i] x:ℝ)^(-(19/20:ℝ))) :=
  summability hx h (by norm_num) rate_lt_subunit

/-- Every ordinary orbit point is either a shortcut orbit point or the
intermediate even state immediately after some shortcut odd input. -/
lemma ordinary_decomposition (x i : ℕ) :
    ∃ j : ℕ, collatzStep^[i] x = T^[j] x ∨
      (¬Even (T^[j] x) ∧ collatzStep^[i] x = 3*T^[j] x+1) := by
  induction i with
  | zero => exact ⟨0,Or.inl rfl⟩
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    obtain ⟨j,hj|⟨he,hj⟩⟩ := ih
    · rw [hj]
      by_cases he : Even (T^[j] x)
      · exact ⟨j+1,Or.inl (by rw [Function.iterate_succ_apply',collatzStep,T,if_pos he,if_pos he])⟩
      · exact ⟨j,Or.inr ⟨he,by rw [collatzStep,if_neg he]⟩⟩
    · have he' : Even (3*T^[j] x+1) := by rw [Nat.even_iff] at he ⊢;omega
      exact ⟨j+1,Or.inl (by rw [Function.iterate_succ_apply',hj,collatzStep,T,if_pos he',if_neg he])⟩

lemma ordinary_pos (hx : 0 < x) (i : ℕ) : 0 < collatzStep^[i] x := by
  obtain ⟨j,h|⟨_,h⟩⟩ := ordinary_decomposition x i
  · rw [h]; exact orbit_pos hx j
  rw [h]; omega

lemma odd_on_path {y : ℕ} (h : ∃ i : ℕ, collatzStep^[i] x = y) (hy : ¬Even y) :
    ∃ j : ℕ, T^[j] x = y := by
  obtain ⟨i,rfl⟩ := h
  obtain ⟨j,h|⟨he,h⟩⟩ := ordinary_decomposition x i
  · exact ⟨j,h.symm⟩
  rw [Nat.even_iff] at he hy
  omega

theorem ordinary_odd_tail {A : Finset ℕ} (hinj : Set.InjOn (fun i ↦ collatzStep^[i] x) ↑A)
    (k : ℕ) (hl : ∀ i ∈ A, 2^k ≤ collatzStep^[i] x) :
    ∑ i ∈ A, (if Even (collatzStep^[i] x) then 0 else (collatzStep^[i] x:ℝ)⁻¹)
      ≤ (1190/3) * (85/88:ℝ)^k := by
  let B := A.filter (fun i ↦ ¬ Even (collatzStep^[i] x))
  let U := B.image (fun i ↦ collatzStep^[i] x)
  have hinj' : Set.InjOn (fun i ↦ collatzStep^[i] x) ↑B :=
    hinj.mono (Finset.coe_subset.mpr (filter_subset _ _))
  have hu : OnPath x U := by
    intro a ha
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    exact odd_on_path ⟨i,rfl⟩ (mem_filter.mp hi).2
  have hu' (a) (ha : a ∈ U) : 2^k ≤ a := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    exact hl i (mem_filter.mp hi).1
  have he := hu.reciprocal k hu'
  unfold U at he
  rw [sum_image (f:=fun a : ℕ ↦ (a:ℝ)⁻¹) hinj'] at he
  simpa only [B, Finset.sum_filter,ite_not] using he

end
end CollatzVisits

