import WindowLift
/-!
# Tracking the additive error of each distinct label

If r is the fraction of the initial position already read, the common
main term at label (q,j) is 3^q r. Subtract it from j. Updating one
binary digit multiplies the difference by 1/2 or 3/2, and adds zero
or 1/2 respectively. The square root contracts in the mean.
-/
open Real Finset
namespace CollatzVisits.Windows
noncomputable section

def residue (r : ℝ) (p : Label) := (p.2:ℝ) - 3^p.1 * r

def radius (r : ℝ) (p : Label) := √(residue r p)

def area (r : ℝ) (B : Family) := ∑ p ∈ B, radius r p

def valid (U : ℕ) (r : ℝ) (B : Family) : Prop :=
  ∀ p ∈ B, p.1 ≤ U ∧ 0 ≤ residue r p

def centre (r : ℝ) (b : ℕ) := (r+b)/2

variable {U : ℕ} {r : ℝ} {B : Family} {p : Label}

lemma radius_nonneg (r : ℝ) (p : Label) : 0 ≤ radius r p := sqrt_nonneg _

lemma area_nonneg (r : ℝ) (B : Family) : 0 ≤ area r B :=
  sum_nonneg (fun p _ => radius_nonneg r p)

lemma residue_even (r : ℝ) {b : ℕ} (he : Even (value b p)) :
    residue (centre r b) (child b p) = residue r p / 2 := by
  have h : 2*(T (value b p):ℝ) = value b p := by exact_mod_cast peel_even he
  simp only [residue,child,oddBit,he,if_true,add_zero,centre]
  rw [show (value b p:ℝ) = 3^p.1 * b + p.2 by simp [value]] at h
  linarith

lemma residue_odd (r : ℝ) {b : ℕ} (he : ¬Even (value b p)) :
    residue (centre r b) (child b p) = (3*residue r p + 1)/2 := by
  have h : 2*(T (value b p):ℝ) = 3*value b p + 1 := by exact_mod_cast peel_odd he
  simp only [residue,child,oddBit,he,if_false,pow_succ,centre]
  rw [show (value b p:ℝ) = 3^p.1 * b + p.2 by simp [value]] at h
  linarith

lemma valid.next (h : valid U r B) (b : ℕ) :
    valid (U+1) (centre r b) (advance b B) := by
  intro q hq
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hq
  constructor
  · exact Nat.add_le_add (h p hp).1 (oddBit_le _)
  by_cases he : Even (value b p)
  · rw [residue_even r he]
    exact div_nonneg (h p hp).2 (by norm_num)
  rw [residue_odd r he]
  linarith [(h p hp).2]

lemma parity (p : Label) : Even (value 0 p) ↔ ¬Even (value 1 p) := by
  have h : Twins.line (fun i => value i p) :=
    ⟨3^p.1,p.2,(show Odd (3:ℕ) by decide).pow,fun _ => rfl⟩
  exact h.split

lemma radius_step (h : 0 ≤ residue r p) :
    radius (centre r 0) (child 0 p) + radius (centre r 1) (child 1 p) ≤
      (194/100) * radius r p + 2 := by
  have hs : radius r p ^ 2 = residue r p := sq_sqrt h
  have hh := radius_nonneg r p
  have e (b : ℕ) (he : Even (value b p)) :
      radius (centre r b) (child b p) ≤ (71/100)*radius r p := by
    rw [radius,residue_even r he,sqrt_le_iff]
    exact ⟨by positivity,by nlinarith⟩
  have o (b : ℕ) (ho : ¬Even (value b p)) :
      radius (centre r b) (child b p) ≤ (123/100)*radius r p + 1 := by
    rw [radius,residue_odd r ho,sqrt_le_iff]
    exact ⟨by positivity,by nlinarith⟩
  by_cases he : Even (value 0 p)
  · linarith [e 0 he,o 1 ((parity p).mp he)]
  have ho : Even (value 1 p) := by by_contra hn;exact he ((parity p).mpr hn)
  linarith [o 0 he,e 1 ho]

lemma area_image (r : ℝ) (b : ℕ) (B : Family) :
    area (centre r b) (advance b B) ≤
      ∑ p ∈ B, radius (centre r b) (child b p) := by
  classical
  induction B using Finset.induction_on with
  | empty => simp [area,advance]
  | @insert p B hp ih =>
    rw [sum_insert hp]
    unfold area advance at *
    rw [image_insert]
    by_cases hu : child b p ∈ B.image (child b)
    · rw [insert_eq_of_mem hu]
      exact ih.trans (le_add_of_nonneg_left (radius_nonneg _ _))
    rw [sum_insert hu]
    exact add_le_add le_rfl ih

lemma area_mean (h : valid U r B) :
    (area (centre r 0) (advance 0 B) + area (centre r 1) (advance 1 B))/2 ≤
    (97/100) * area r B + B.card := by
  have hh := sum_le_sum (s := B) (fun p hp => radius_step (h p hp).2)
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul] at hh
  unfold area
  have h0 := area_image r 0 B
  have h1 := area_image r 1 B
  unfold area at h0 h1
  linarith

end
end CollatzVisits.Windows
