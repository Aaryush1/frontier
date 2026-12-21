import LandingTest

/-!
# Residues coprime to three become uniform even given many low trits
-/
open Finset Real CollatzConjecture
namespace CollatzVisits.Transfer
open CollatzVisits.Twins
noncomputable section


open Filter Topology
open scoped Classical
variable {M X x y z j k d n R : ℕ}

variable {α : Type*} {μ : BarrierLaw} {ε : ℝ}

lemma FirstLaw.mean_mono (s : FirstLaw M μ) {f g : ℕ → ℝ}
    (h : ∀ y ≤ M, f y ≤ g y) : meanAt M μ f ≤ meanAt M μ g :=
  sum_le_sum (fun y hy ↦ mul_le_mul_of_nonneg_left (h y (Nat.le_of_lt_succ (mem_range.mp hy)))
    (s.positive _))

lemma FirstLaw.mean_diff (s : FirstLaw M μ) {f g : ℕ → ℝ} (P : ℕ → Prop)
    (h : ∀ y ≤ M, |f y-g y| ≤ if P y then 1 else 0) :
    |meanAt M μ f - meanAt M μ g| ≤ μ (onLanding P) := by
  rw [s.mean_event]
  unfold meanAt
  rw [←sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y hy ↦ ?_)
  rw [←mul_sub,abs_mul,abs_of_nonneg (s.positive _)]
  exact mul_le_mul_of_nonneg_left (h y (Nat.le_of_lt_succ (mem_range.mp hy))) (s.positive _)

lemma Smoothing.joint (s : FirstLaw M μ) (h : Smoothing μ n d ε)
    (hd : 0 < d) (hc : d.Coprime (3^n)) (g : ℕ → α) (E : α → ℕ → Prop) :
    |μ (eventFor d g E) - independent M d μ g E| ≤ ε + μ (onLanding (tagChanges g n d)) := by
  have c := h.compare s hd le_rfl (eventFor d g E)
  rw [abs_sub_comm] at c
  refine (abs_sub_le _ _ _).trans (add_le_add c ?_)
  rw [eventFor,translated_exact]
  apply s.mean_diff
  intro y hy
  by_cases e : tagChanges g n d y
  · rw [if_pos e]
    have ld : (0:ℝ) < d := by positivity
    have a : (multiplicity n d (eventFor d g E) (some y) : ℝ) / d ≤ 1 := by
      apply (div_le_one ld).mpr
      exact Nat.cast_le.mpr ((card_filter_le _ _).trans_eq (card_range d))
    have b : (ruleCount d (E (g y)) : ℝ) / d ≤ 1 :=
      (div_le_one ld).mpr (by exact_mod_cast rule_le ..)
    have a' : 0 ≤ (multiplicity n d (eventFor d g E) (some y) : ℝ) / d := by positivity
    have b' : 0 ≤ (ruleCount d (E (g y)) : ℝ) / d := by positivity
    change |(multiplicity n d (eventFor d g E) (some y):ℝ)/d - _| ≤ _
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  change |(multiplicity n d (eventFor d g E) (some y):ℝ)/d - _| ≤ _
  rw [multiplicity_exact hd hc g E e,sub_self,abs_zero,if_neg e]

def marked (j : ℕ) (g : ℕ → α) (y : ℕ) := (y%3^j,g y)

lemma tag_mod (j n i y : ℕ) : (3^(n+j)*i+y) % 3^j = y % 3^j := by
  rw [add_comm n j,pow_add,mul_assoc,Nat.mul_add_mod]

lemma Smoothing.trits (s : FirstLaw M μ) (h : Smoothing μ n (3^j*d) ε)
    (hd : 0 < d) (hc : d.Coprime 3) (E : ℕ → ℕ → Prop) :
    |μ (eventFor d (· % 3^j) E) - independent M d μ (· % 3^j) E| ≤ ε := by
  have ht : tagChanges (·%3^j) (n+j) d = fun _ ↦ False := by
    funext y
    simp [tagChanges,tag_mod]
  have p := h.scale.joint s hd (Nat.Coprime.pow_right _ hc) (·%3^j) E
  rw [ht,s.mean_event] at p
  simpa [meanAt] using p

/-- The residue class is asymptotically independent of the low ternary digits.
The estimate is uniform over the modulus, digit count, event and sample size. -/
theorem trit_independence (ε : ℝ) (he : 0 < ε) :
    ∃ L : ℕ, 1 ≤ L ∧ ∀ M j d : ℕ, 0 < d → d.Coprime 3 → L*(3^j*d) ≤ M →
    ∀ μ, FirstLaw M μ → μ {none} ≤ ε ∧ ∀ E : ℕ → ℕ → Prop,
      |μ (eventFor d (· % 3^j) E) - independent M d μ (· % 3^j) E| ≤ ε := by
  obtain ⟨n,L,lp,h⟩ := entry_smoothing ε he
  refine ⟨L,lp,fun M j d hd hc hm μ s ↦ ?_⟩
  have hl : L ≤ M := (Nat.le_mul_of_pos_right _ (by positivity : 0 < 3^j*d)).trans hm
  have c := h M _ hl hm μ s
  exact ⟨c.1,c.trits s hd hc⟩


end
end CollatzVisits.Transfer

#print axioms CollatzVisits.Transfer.trit_independence
