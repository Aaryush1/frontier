import SparseEntry

/-!
# Comparing the joint landing law with an independent uniform residue
-/
open Finset Real CollatzConjecture
namespace CollatzVisits.Transfer
open CollatzVisits.Twins
noncomputable section


open Filter Topology
open scoped Classical
variable {M X x y z j k d n R : ℕ}

variable {α : Type*} {μ : BarrierLaw} {ε : ℝ}

def meanAt (M : ℕ) (μ : BarrierLaw) (f : ℕ → ℝ) :=
  ∑ y ∈ range (M+1), μ {some y} * f y

lemma sum_some (M : ℕ) (f : Option ℕ → ℝ) :
    ∑ o ∈ possible M, f o = f none + ∑ y ∈ range (M+1), f (some y) := by
  rw [possible,sum_insert (by simp),sum_image]
  exact fun _ _ _ _ h ↦ Option.some.inj h

lemma FirstLaw.mean_event (s : FirstLaw M μ) (P : ℕ → Prop) :
    μ (onLanding P) = meanAt M μ (fun y ↦ if P y then 1 else 0) := by
  rw [s.expand,sum_some]
  simp [meanAt]

lemma FirstLaw.mass (s : FirstLaw M μ) (hm : 0 < M) :
    μ (onLanding (fun _ ↦ True)) = 1 - μ {none} := by
  have h := s.total hm
  rw [sum_some,add_comm] at h
  rw [s.mean_event]
  simpa [meanAt,eq_sub_iff_add_eq] using h

def ruleCount (D : ℕ) (P : ℕ → Prop) := #((range D).filter P)

lemma rule_le (D : ℕ) (P : ℕ → Prop) : ruleCount D P ≤ D :=
  (card_filter_le _ _).trans_eq (card_range D)

lemma affine_mod_inj (b n : ℕ) (hc : d.Coprime (3^n)) :
    Set.InjOn (fun i ↦ (3^n*i+b)%d) (range d) := by
  intro i hi j hj e
  have h : 3^n*i+b ≡ 3^n*j+b [MOD d] := e
  exact (Nat.ModEq.cancel_left_of_coprime hc (Nat.ModEq.add_right_cancel' b h)).eq_of_lt_of_lt
    (mem_range.mp hi) (mem_range.mp hj)

lemma affine_mod_count (hd : 0 < d) (b n : ℕ) (hc : d.Coprime (3^n)) (P : ℕ → Prop) :
    ruleCount d (fun i ↦ P ((3^n*i+b)%d)) = ruleCount d P := by
  let g (i : ℕ) := (3^n*i+b)%d
  have h := affine_mod_inj b n hc
  have hg : (range d).image g = range d := by
    apply eq_of_subset_of_card_le
    · exact image_subset_iff.mpr (fun i _ ↦ mem_range.mpr (Nat.mod_lt _ hd))
    exact (card_image_of_injOn h).ge
  unfold ruleCount
  conv_rhs => rw [←hg]
  rw [filter_image,card_image_of_injOn (h.mono (filter_subset _ _))]

/-- Observe a tag and the residue of the landing modulo D. Only actual entries count. -/
def eventFor (D : ℕ) (g : ℕ → α) (E : α → ℕ → Prop) :=
  onLanding (fun y ↦ E (g y) (y%D))

def independent (M D : ℕ) (μ : BarrierLaw) (g : ℕ → α) (E : α → ℕ → Prop) :=
  meanAt M μ (fun y ↦ (ruleCount D (E (g y)) : ℝ)/D)

def tagChanges (g : ℕ → α) (n D y : ℕ) : Prop :=
  ∃ i < D, g (3^n*i+y) ≠ g y

lemma multiplicity_exact (hd : 0 < d) (hc : d.Coprime (3^n)) (g : ℕ → α) (E : α → ℕ → Prop)
    (h : ¬tagChanges g n d y) :
    multiplicity n d (eventFor d g E) (some y) = ruleCount d (E (g y)) := by
  unfold eventFor
  rw [landing_multiplicity,←affine_mod_count hd y n hc]
  apply congrArg card
  apply filter_congr
  intro i hi
  have he : g (3^n*i+y) = g y := by_contra fun k ↦ h ⟨i,mem_range.mp hi,k⟩
  rw [he]

lemma translated_exact (M n d : ℕ) (μ : BarrierLaw) (P : ℕ → Prop) :
    translatedMean M μ n d (onLanding P) =
    meanAt M μ (fun y ↦ (multiplicity n d (onLanding P) (some y):ℝ)/d) := by
  unfold translatedMean meanAt
  rw [sum_some,none_multiplicity]
  simp only [Nat.cast_zero,mul_zero,zero_add,sum_div,mul_div_assoc]

lemma Smoothing.scale (h : Smoothing μ n (3^j*d) ε) :
    Smoothing μ (n+j) d ε := by
  refine ⟨h.1,fun i hi E ↦ ?_⟩
  rw [pow_add,mul_assoc]
  exact h.2 _ (Nat.mul_le_mul_left _ hi) E


end
end CollatzVisits.Transfer
