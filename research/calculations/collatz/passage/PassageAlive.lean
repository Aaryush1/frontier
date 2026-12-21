import PassageBounds
/-!
# A pair of shortcut clocks killed at equality of their marked heights

The first trajectory starts d units behind the second in odd count.
Survival means that the gap stays strictly positive through the deadline.
-/
open Finset Real
namespace CollatzVisits.Passage
noncomputable section

def turn (d x y : ℕ) := d + (if Even y then 0 else 1) - (if Even x then 0 else 1)

def stopped : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0,d,_,_ => d
  | _+1,0,_,_ => 0
  | k+1,d+1,x,y => stopped k (turn (d+1) x y) (T x) (T y)

def probe (f : ℕ → ℝ) (k d : ℕ) (u v : ℕ → ℕ) :=
  ∑ i ∈ range (2^k),f (stopped k d (u i) (v i))

variable {k d x y : ℕ} {u v : ℕ → ℕ} {B : ℝ} {f G : ℕ → ℝ}

lemma stopped_zero (k x y : ℕ) : stopped k 0 x y = 0 := by cases k <;> rfl

lemma never_equal (h : 0 < stopped k d x y) :
    ∀ j ≤ k, odds j x < d + odds j y := by
  induction k generalizing d x y with
  | zero =>
    rw [stopped] at h
    simp [h]
  | succ k ih =>
    cases d with
    | zero => rw [stopped_zero] at h;omega
    | succ d =>
      rw [stopped] at h
      intro j hj
      cases j with
      | zero => simp
      | succ j =>
        have he := ih h j (by omega)
        rw [odds_succ,odds_succ]
        unfold turn at he
        split_ifs at * <;> omega

lemma turns (hu : Twins.line u) (hv : Twins.line v)
    (h₁ : G (d+1) ≤ B) (h₂ : G d + G (d+2) ≤ 2*B) :
    G (turn (d+1) (u 0) (v 0)) + G (turn (d+1) (u 1) (v 1)) ≤ 2*B := by
  have h : Even (u 1) ↔ ¬Even (u 0) := by rw [hu.split,not_not]
  have g : Even (v 1) ↔ ¬Even (v 0) := by rw [hv.split,not_not]
  by_cases h₀ : Even (u 0) <;> by_cases h₃ : Even (v 0) <;>
    simp [turn,h,g,h₀,h₃] <;> linarith

lemma probe_cons (hu : Twins.line u) (hv : Twins.line v) :
    probe f (k+1) (d+1) u v =
      probe f k (turn (d+1) (u 0) (v 0)) (T ∘ Twins.sample u 0) (T ∘ Twins.sample v 0) +
      probe f k (turn (d+1) (u 1) (v 1)) (T ∘ Twins.sample u 1) (T ∘ Twins.sample v 1) := by
  rw [probe,pow_succ',Twins.pair_split]
  have e (i r : ℕ) : stopped (k+1) (d+1) (u (2*i+r)) (v (2*i+r)) =
      stopped k (turn (d+1) (u r) (v r)) (T (Twins.sample u r i)) (T (Twins.sample v r i)) := by
    rw [stopped]
    have h : turn (d+1) (u (2*i+r)) (v (2*i+r)) = turn (d+1) (u r) (v r) := by
      simp only [turn,show Even (u (2*i+r)) ↔ Even (u r) from hu.parity r i,
        show Even (v (2*i+r)) ↔ Even (v r) from hv.parity r i]
    rw [h]
    rfl
  simp only [probe,e,Function.comp_apply]

lemma probe_step (hu : Twins.line u) (hv : Twins.line v)
    (ih : ∀ d : ℕ, ∀ u v : ℕ → ℕ, Twins.line u → Twins.line v → probe f k d u v ≤ 2^k*G d)
    (h₁ : G (d+1) ≤ B) (h₂ : G d + G (d+2) ≤ 2*B) :
    probe f (k+1) (d+1) u v ≤ 2^(k+1)*B := by
  rw [probe_cons hu hv,pow_succ,mul_assoc]
  apply (add_le_add (ih _ _ _ (hu.step 0) (hv.step 0)) (ih _ _ _ (hu.step 1) (hv.step 1))).trans
  rw [←mul_add]
  exact mul_le_mul_of_nonneg_left (turns hu hv h₁ h₂) (by positivity)

end
end CollatzVisits.Passage
