import GraphVariable

/-!
# Comparing biased and uniform probabilities of increasing events

If E is increasing and each relevant bit has selection probability
at most t ≤ 1/2, the biased probability of E is at most the uniform
probability raised to log(t)/log(1/2). This is a finite, elementary
version of a biased edge-isoperimetric inequality.
-/
namespace FranklSource
open Finset Real
noncomputable section
open scoped Classical
variable {ι : Type*} [DecidableEq ι]

lemma power_pair {a b u : ℝ} (lo : 0 ≤ a) (ab : a ≤ b) (hu : 1 ≤ u) :
    (1-(1/2:ℝ)^u) * a^u + (1/2:ℝ)^u * b^u ≤ ((a+b)/2)^u := by
  by_cases z : b = 0
  · have e : a = 0 := by linarith
    simp [e,z,Real.zero_rpow (show u ≠ 0 by linarith)]
  have bpos : 0 < b := lt_of_le_of_ne (lo.trans ab) (Ne.symm z)
  have h₁ : 0 ≤ a/b := div_nonneg lo bpos.le
  have h₂ : 0 ≤ 1-a/b := sub_nonneg.mpr ((div_le_one bpos).mpr ab)
  have hx : a ∈ Set.Ici (0:ℝ) := lo
  have hy : a+b ∈ Set.Ici (0:ℝ) := add_nonneg lo bpos.le
  have m := (convexOn_rpow hu).2 hx hy h₂ h₁ (by ring)
  have n := (convexOn_rpow hu).2 hx hy h₁ h₂ (by ring)
  simp only [smul_eq_mul] at m n
  rw [show (1-a/b)*a + a/b*(a+b) = a+a by field_simp;ring] at m
  rw [show a/b*a + (1-a/b)*(a+b) = b by field_simp;ring] at n
  have e : (a+a)^u + b^u ≤ a^u + (a+b)^u := by linarith only [m,n]
  have k := mul_le_mul_of_nonneg_left e (by positivity : 0 ≤ (1/2:ℝ)^u)
  have z₁ : (1/2:ℝ)^u * (a+a)^u = a^u := by
    rw [← Real.mul_rpow (by norm_num) (by positivity),show (1/2:ℝ)*(a+a)=a by ring]
  rw [mul_add,mul_add,z₁] at k
  rw [show (a+b)/2 = 1/2*(a+b) by ring,Real.mul_rpow (by norm_num) (by positivity)]
  linarith only [k]

def eventProb (B : Finset ι) (a : ι → ℝ) (E : Finset ι → Prop) :=
  ∑ Y ∈ B.powerset, if E Y then code B a Y else 0

lemma event_nonneg (B : Finset ι) (E : Finset ι → Prop) :
    0 ≤ eventProb B (fun _ ↦ 1/2) E := by
  unfold eventProb
  refine sum_nonneg ?_
  intro Y _
  split
  · exact (code_pos (fun _ _ ↦ by norm_num)).le
  exact le_rfl

lemma event_mono (B : Finset ι) {E F : Finset ι → Prop} (h : ∀ Y, E Y → F Y) :
    eventProb B (fun _ ↦ 1/2) E ≤ eventProb B (fun _ ↦ 1/2) F := by
  unfold eventProb
  refine sum_le_sum ?_
  intro Y _
  by_cases e : E Y
  · rw [if_pos e,if_pos (h Y e)]
  rw [if_neg e]
  split
  · exact (code_pos (fun _ _ ↦ by norm_num)).le
  exact le_rfl

lemma event_split {B : Finset ι} {x : ι} (hx : x ∉ B) (a : ι → ℝ)
    (E : Finset ι → Prop) :
    eventProb (insert x B) a E = (1-a x)*eventProb B a E +
      a x * eventProb B a (fun Y ↦ E (insert x Y)) := by
  unfold eventProb
  rw [sum_powerset_insert hx,mul_sum,mul_sum]
  congr 1
  · refine sum_congr rfl ?_
    intro Y hY
    have no : x ∉ Y := fun m ↦ hx (mem_powerset.mp hY m)
    by_cases h : E Y <;> simp [code,h,no,prod_insert hx]
  refine sum_congr rfl ?_
  intro Y _
  have e : code (insert x B) a (insert x Y) = a x * code B a Y := by
    unfold code
    rw [prod_insert hx,if_pos (mem_insert_self x Y)]
    exact congrArg (a x * ·) (prod_congr rfl (fun y hy ↦ by
      have ne : y ≠ x := by rintro rfl;exact hx hy
      simp [ne]))
  rw [e]
  split <;> simp

theorem biased_event {B : Finset ι} {a : ι → ℝ} {u : ℝ} (hu : 1 ≤ u)
    (good : ∀ x ∈ B, 0 ≤ a x ∧ a x ≤ 1)
    (E : Finset ι → Prop) (inc : ∀ Y Z, Y ⊆ Z → E Y → E Z)
    (rates : ∀ x ∈ B, a x ≤ (1/2:ℝ)^u ∨ ∀ Y, E (insert x Y) ↔ E Y) :
    eventProb B a E ≤ (eventProb B (fun _ ↦ 1/2) E)^u := by
  induction B using Finset.induction_on generalizing E with
  | empty =>
    by_cases e : E ∅
    · simp only [eventProb,powerset_empty,sum_singleton,if_pos e,code,prod_empty, one_rpow, le_refl]
    simp [eventProb,e,Real.zero_rpow (show u ≠ 0 by linarith)]
  | @insert x B hx ih =>
    have g (y) (hy : y ∈ B) := good y (mem_insert_of_mem hy)
    have r (y) (hy : y ∈ B) := rates y (mem_insert_of_mem hy)
    have lo := ih g E inc r
    let F := fun Y ↦ E (insert x Y)
    have rateF (y) (hy : y ∈ B) :
        a y ≤ (1/2:ℝ)^u ∨ ∀ Y, F (insert y Y) ↔ F Y := by
      rcases r y hy with l|m
      · exact Or.inl l
      right
      intro Y
      unfold F
      rw [insert_comm,m (insert x Y)]
    have hi := ih g F (fun _ _ sub ↦ inc _ _ (insert_subset_insert _ sub)) rateF
    let q := eventProb B (fun _ ↦ 1/2) E
    let z := eventProb B (fun _ ↦ 1/2) F
    have nn : 0 ≤ q := event_nonneg B E
    have qz : q ≤ z := event_mono B (fun Y ↦ inc _ _ (subset_insert x Y))
    have le : q^u ≤ z^u := Real.rpow_le_rpow nn qz (by linarith)
    obtain ⟨a₁,a₂⟩ := good x (mem_insert_self _ _)
    have both := add_le_add (mul_le_mul_of_nonneg_left lo (sub_nonneg.mpr a₂))
      (mul_le_mul_of_nonneg_left hi a₁)
    rw [event_split hx,event_split hx]
    refine both.trans ?_
    change (1-a x)*q^u+a x*z^u ≤ ((1-1/2)*q+1/2*z)^u
    rw [show (1-1/2)*q+1/2*z=(q+z)/2 by ring]
    refine le_trans ?_ (power_pair nn qz hu)
    rcases rates x (mem_insert_self _ _) with l|m
    · linarith only [mul_nonneg (sub_nonneg.mpr l) (sub_nonneg.mpr le)]
    have e : F = E := funext (fun Y ↦ propext (m Y))
    have ze : z = q := by unfold z q;rw [e]
    rw [ze]
    linarith

lemma biased_small {B : Finset ι} {a : ι → ℝ} {t : ℝ} (lo : 0 < t) (hi : t ≤ 1/2)
    (good : ∀ x ∈ B, 0 ≤ a x ∧ a x ≤ 1)
    (E : Finset ι → Prop) (inc : ∀ Y Z, Y ⊆ Z → E Y → E Z)
    (rates : ∀ x ∈ B, a x ≤ t ∨ ∀ Y, E (insert x Y) ↔ E Y)
    (small : eventProb B (fun _ ↦ 1/2) E ≤ 1/600) :
    eventProb B a E ≤ (1/600)*(2*t)^8 := by
  let u := log t / log (1/2)
  have n : log (1/2) < 0 := log_neg (by norm_num) (by norm_num)
  have hu : 1 ≤ u := by
    unfold u
    rw [le_div_iff_of_neg n,one_mul]
    exact log_le_log lo hi
  have he : (1/2:ℝ)^u = t := by
    rw [Real.rpow_def_of_pos (by norm_num)]
    unfold u
    rw [mul_div_cancel₀ _ n.ne,exp_log lo]
  have h := biased_event hu good E inc (by rwa [he])
  refine h.trans ((Real.rpow_le_rpow (event_nonneg B E) small (by linarith)).trans ?_)
  have b : (1/600:ℝ) ≤ ((1/2:ℝ)^8) := by norm_num
  have g := Real.rpow_le_rpow (by norm_num : (0:ℝ) ≤ 1/600) b (sub_nonneg.mpr hu)
  rw [← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 1/2),mul_comm,
    Real.rpow_mul (by norm_num : (0:ℝ) ≤ 1/2),Real.rpow_natCast,
    Real.rpow_sub_one (by norm_num : (1/2:ℝ) ≠ 0),he] at g
  have e : (1/600:ℝ)^u = 1/600*(1/600:ℝ)^(u-1) := by
    rw [Real.rpow_sub_one (by norm_num : (1/600:ℝ) ≠ 0),mul_div_cancel₀ _ (by norm_num)]
  rw [e]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rwa [show t/(1/2)=2*t by ring] at g
end
end FranklSource
#print axioms FranklSource.biased_event
#print axioms FranklSource.biased_small
