import SharpEntrance

/-!
# The empirical obstruction for moduli divisible by three
-/
open Finset Real CollatzConjecture
namespace CollatzVisits.Transfer
open CollatzVisits.Twins
noncomputable section


open Filter Topology
open scoped Classical
variable {M X x y z j k d n R : ℕ}

variable {B : ℕ} {ε : ℝ}

/-- The fraction starting above the threshold. -/
def outdoors (M X : ℕ) : ℝ := (↑(X-M:ℕ):ℝ)/X

lemma third_bound (M X : ℕ) :
    #(accepted M X byThree) ≤ X/6+1+(M/6+1) := by
  let A := (range (X/6+1)).image (fun i ↦ 6*i)
  let B := (range (M/6+1)).image (fun i ↦ 6*i+3)
  have c : accepted M X byThree ⊆ A ∪ B := by
    intro x hx
    obtain ⟨hi,he⟩ := mem_filter.mp hx
    obtain ⟨xl,xu⟩ := mem_Icc.mp hi
    have d : 3 ∣ x := by
      rw [same_entry] at he
      obtain ⟨y,h,hy⟩ := he
      obtain ⟨_,i,e,_⟩ := entry_some h
      exact divisible_ancestor (n:=i) (by rwa [e])
    by_cases six : 6 ∣ x
    · exact mem_union.mpr (.inl (mem_image.mpr
        ⟨x/6,mem_range.mpr (by omega),Nat.mul_div_cancel' six⟩))
    have hm : x ≤ M := by
      by_contra! ht
      have ev := three_even ht he
      rw [Nat.even_iff] at ev
      omega
    exact mem_union.mpr (.inr (mem_image.mpr
      ⟨x/6,mem_range.mpr (by omega),show 6*(x/6)+3=x by omega⟩))
  have h := (card_le_card c).trans (card_union_le _ _)
  exact h.trans (Nat.add_le_add (card_image_le.trans (card_range _).le)
    (card_image_le.trans (card_range _).le))

lemma outdoor_defect (hm : M ≤ X) (hp : 0 < X) :
    outdoors M X + 6*sampleLaw M X byThree ≤ 2 + 12/(X:ℝ) := by
  have a := third_bound M X
  have hc : X-M+6*#(accepted M X byThree) ≤ 2*X+12 := by omega
  change (↑(X-M:ℕ):ℝ)/X + 6*((#(accepted M X byThree):ℝ)/X) ≤ _
  rw [←mul_div_assoc,←add_div]
  have w : (↑(X-M:ℕ):ℝ) + 6*(#(accepted M X byThree):ℝ) ≤ 2*(X:ℝ)+12 :=
    by exact_mod_cast hc
  refine (div_le_div_of_nonneg_right w (by positivity : (0:ℝ) ≤ X)).trans ?_
  rw [add_div,mul_div_cancel_right₀ _ (by positivity : (X:ℝ) ≠ 0)]

lemma Balanced.few_outdoors (he : Balanced M j d B (sampleLaw M X) ε)
    (hm : 0 < M) (hx : M ≤ X) (hd : 0 < d) (h : 3 ∣ d) :
    outdoors M X ≤ 6*ε + 2*sampleLaw M X {none} + 12/(X:ℝ) := by
  linarith [he.multiple (sample_first hx) hm hd h,outdoor_defect hx (hm.trans_le hx)]

lemma count_outdoor (M X : ℕ) : #(Ioc M X) = X-M := Nat.card_Ioc M X

lemma entry_failure (M X : ℕ) : sampleLaw M X {none} ≤ outdoors M X := by
  rw [outdoors,←count_outdoor]
  refine (missed_le_late M X 0).trans ?_
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro x hx
  obtain ⟨hi,h⟩ := mem_filter.mp hx
  exact mem_Ioc.mpr ⟨h,(mem_Icc.mp hi).2⟩

lemma outdoor_smoothing (M d : ℕ) (hp : 0 < X) :
    Smoothing (sampleLaw M X) 0 d (outdoors M X + 2*(d:ℝ)/X) := by
  have h : (#(late M 0 X):ℝ)/X ≤ outdoors M X := by
    rw [outdoors,←count_outdoor]
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply Nat.cast_le.mpr
    apply card_le_card
    intro x hx
    obtain ⟨hi,h⟩ := mem_filter.mp hx
    exact mem_Ioc.mpr ⟨h,(mem_Icc.mp hi).2⟩
  refine ⟨(entry_failure M X).trans (le_add_of_nonneg_right (by positivity)),fun i hi E ↦ ?_⟩
  refine (translate_error M 0 i E hp).trans (add_le_add h ?_)
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [show surface 0 = 2 by decide]
  exact_mod_cast Nat.mul_le_mul_left 2 hi

lemma mass_outdoor (M X : ℕ) (S : Finset ℕ) :
    sampleLaw M X (onLanding (· ∈ S)) ≤ outdoors M X + (#S:ℝ)/X := by
  have h : accepted M X (onLanding (· ∈ S)) ⊆ Ioc M X ∪ S := by
    intro x hx
    obtain ⟨hi,he⟩ := mem_filter.mp hx
    rcases lt_or_ge M x with h|h
    · exact mem_union.mpr (.inl (mem_Ioc.mpr ⟨h,(mem_Icc.mp hi).2⟩))
    rw [entry_now _ h] at he
    exact mem_union.mpr (.inr (landed_iff.mp he))
  rw [outdoors,←add_div,←count_outdoor]
  apply div_le_div_of_nonneg_right _ (by positivity)
  change (#(accepted M X (onLanding (· ∈ S))):ℝ) ≤ _
  exact_mod_cast (card_le_card h).trans (card_union_le _ _)

lemma flat_prefix (hp : 0 < X) (hm : M ≤ X) (hd : 0 < d) (hb : 0 < B) :
    Balanced M 0 d B (sampleLaw M X) (2*outdoors M X + 3*(↑(B*d:ℕ):ℝ)/X) := by
  intro g hg E
  have s := sample_first hm
  have c := (outdoor_smoothing M d hp).joint s hd (by simp) (marked 0 g) E
  refine c.trans ?_
  obtain ⟨S,hs,hg'⟩ := hg.cover 0 0 d
  simp only [zero_add,pow_zero,one_mul] at hs
  have a := (s.monotone (fun y _ ↦ hg' y)).trans (mass_outdoor M X S)
  have h1 : (#S:ℝ)/X ≤ (↑(B*d:ℕ):ℝ)/X :=
    div_le_div_of_nonneg_right (by exact_mod_cast hs) (by positivity)
  have h2 : (d:ℝ)/X ≤ (↑(B*d:ℕ):ℝ)/X :=
    div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_mul_of_pos_left d hb) (by positivity)
  rw [mul_div_assoc,mul_div_assoc]
  linarith


end
end CollatzVisits.Transfer
