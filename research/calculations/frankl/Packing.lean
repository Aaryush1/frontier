import FormalConjectures.Wikipedia.UnionClosed

/-!
# Fractional packings and private points

The main rounding statement is independent of union closure. Given a finite
family of nonempty sets and nonnegative weights with total load at most L
at each point, an irredundant subfamily attains the weighted average for
any fixed real scores. The proof repeatedly peels off a minimal cover of
the active points. This avoids linear programming duality.
-/

open Finset
namespace FranklPacking
variable {α : Type*} [DecidableEq α]

/-- Each member contains a point belonging to no other member. -/
def Private (T : Finset (Finset α)) : Prop :=
  ∀ A ∈ T, ∃ i ∈ A, ∀ B ∈ T, i ∈ B → A = B

/-- Every point used by the first family also occurs in the second. -/
def Covers (S T : Finset (Finset α)) : Prop :=
  ∀ A ∈ S, ∀ i ∈ A, ∃ B ∈ T, i ∈ B

theorem minimalCover (S : Finset (Finset α)) :
    ∃ T ⊆ S, Covers S T ∧ Private T := by
  classical
  let C := S.powerset.filter (Covers S)
  have hS : S ∈ C := mem_filter.mpr ⟨mem_powerset_self S, fun A hA i hi => ⟨A,hA,hi⟩⟩
  obtain ⟨T,hT,hmin⟩ := exists_min_image C card ⟨S,hS⟩
  obtain ⟨hsub,hcover⟩ := mem_filter.mp hT
  refine ⟨T,mem_powerset.mp hsub,hcover,?_⟩
  intro A hA
  by_contra! hbad
  have hE : T.erase A ∈ C := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (Subset.trans (erase_subset _ _)
      (mem_powerset.mp hsub)),?_⟩
    intro B hB i hi
    obtain ⟨D,hD,hiD⟩ := hcover B hB i hi
    by_cases he : D = A
    · subst D
      obtain ⟨E,hE,hiE,hne⟩ := hbad i hiD
      exact ⟨E,mem_erase.mpr ⟨hne.symm,hE⟩,hiE⟩
    exact ⟨D,mem_erase.mpr ⟨he,hD⟩,hiD⟩
  exact (card_lt_card (erase_ssubset hA)).not_ge (hmin _ hE)

private def dropMass (w : Finset α → ℝ) (T : Finset (Finset α)) (v : ℝ)
    (A : Finset α) : ℝ := w A - if A ∈ T then v else 0

private lemma massIdentity {S T : Finset (Finset α)} (hT : T ⊆ S)
    (w c : Finset α → ℝ) (v : ℝ) :
    (∑ A ∈ S, dropMass w T v A * c A) + v * (∑ A ∈ T, c A) =
    ∑ A ∈ S, w A * c A := by
  have hf : S.filter (· ∈ T) = T := by
    ext A
    rw [mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨hT h,h⟩⟩
  rw [← show (∑ A ∈ S, if A ∈ T then c A else 0) = ∑ A ∈ T, c A by
    rw [← sum_filter,hf], mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro A _
  by_cases ha : A ∈ T <;> simp [dropMass,ha]; ring

omit [DecidableEq α] in
private lemma trimZeros {S : Finset (Finset α)} (w c : Finset α → ℝ)
    (h : ∀ A ∈ S, 0 ≤ w A) :
    (∑ A ∈ S.filter (fun A => 0 < w A), w A * c A) = ∑ A ∈ S, w A * c A := by
  apply sum_subset (filter_subset _ _)
  intro A ha hz
  have he : w A = 0 := le_antisymm
    (le_of_not_gt fun h' => hz (mem_filter.mpr ⟨ha,h'⟩)) (h A ha)
  simp [he]

private lemma trimLoad {S : Finset (Finset α)} (w : Finset α → ℝ)
    (h : ∀ A ∈ S, 0 ≤ w A) (i : α) :
    (∑ A ∈ (S.filter fun A => 0 < w A).filter (i ∈ ·), w A) =
    ∑ A ∈ S.filter (i ∈ ·), w A := by
  apply sum_subset
  · intro A ha
    obtain ⟨ha,hi⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨(mem_filter.mp ha).1,hi⟩
  intro A ha hz
  obtain ⟨ha,hi⟩ := mem_filter.mp ha
  exact le_antisymm (le_of_not_gt fun h' => hz
    (mem_filter.mpr ⟨mem_filter.mpr ⟨ha,h'⟩,hi⟩)) (h A ha)


private lemma peelBound {S T : Finset (Finset α)} (hT : T ⊆ S)
    (hc : Covers S T) (w : Finset α → ℝ) (L v : ℝ) (hv : 0 ≤ v) (hl : v ≤ L)
    (hp : ∀ i : α, (∑ A ∈ S.filter (i ∈ ·), w A) ≤ L) (i : α) :
    (∑ A ∈ S.filter (i ∈ ·), dropMass w T v A) ≤ L-v := by
  by_cases he : (S.filter (i ∈ ·)).Nonempty
  · obtain ⟨A,ha⟩ := he
    obtain ⟨ha,hi⟩ := mem_filter.mp ha
    obtain ⟨B,hB,hib⟩ := hc A ha i hi
    have lower : v ≤ ∑ C ∈ S.filter (i ∈ ·), if C ∈ T then v else 0 := by
      calc
        v = if B ∈ T then v else 0 := (if_pos hB).symm
        _ ≤ _ := single_le_sum (f := fun C => if C ∈ T then v else 0)
          (fun C _ => by split <;> simp [hv]) (mem_filter.mpr ⟨hT hB,hib⟩)
    unfold dropMass
    rw [sum_sub_distrib]
    exact sub_le_sub (hp i) lower
  rw [not_nonempty_iff_eq_empty.mp he,sum_empty]
  exact sub_nonneg.mpr hl

/-- Pairwise disjointness of the selected rows. -/
def Apart (T : Finset (Finset α)) : Prop :=
  ∀ A ∈ T, ∀ B ∈ T, B ≠ A → ∀ i ∈ A, i ∉ B

private theorem roundPositive (S : Finset (Finset α)) (w c : Finset α → ℝ) (L : ℝ)
    (hne : ∀ A ∈ S, A.Nonempty) (hw : ∀ A ∈ S, 0 < w A) (hL : 0 ≤ L)
    (hp : ∀ i : α, (∑ A ∈ S.filter (i ∈ ·), w A) ≤ L) :
    ∃ T ⊆ S, Private T ∧ (∑ A ∈ S,w A * c A) ≤ L * (∑ A ∈ T,c A) ∧
      ((∑ A ∈ S,w A * c A) = L * (∑ A ∈ T,c A) → Apart T) := by
  induction S using Finset.strongInductionOn generalizing w L with
  | _ S ih =>
    by_cases hS : S.Nonempty
    · obtain ⟨T,hT,hcover,hpr⟩ := minimalCover S
      have ht : T.Nonempty := by
        obtain ⟨A,ha⟩ := hS
        obtain ⟨i,hi⟩ := hne A ha
        obtain ⟨B,hb,_⟩ := hcover A ha i hi
        exact ⟨B,hb⟩
      obtain ⟨A,hA,hmin⟩ := exists_min_image T w ht
      let v := w A
      have hv : 0 < v := hw A (hT hA)
      have hl : v ≤ L := by
        obtain ⟨i,hi⟩ := hne A (hT hA)
        refine le_trans ?_ (hp i)
        exact single_le_sum (fun B hB => (hw B (mem_filter.mp hB).1).le)
          (mem_filter.mpr ⟨hT hA,hi⟩)
      let w' := dropMass w T v
      have hn : ∀ B ∈ S, 0 ≤ w' B := by
        intro B hb
        by_cases h : B ∈ T
        · exact sub_nonneg.mpr (by rw [if_pos h]; exact hmin B h)
        · simpa [w',dropMass,h] using (hw B hb).le
      let R := S.filter (fun B => 0 < w' B)
      have hr : R ⊆ S := filter_subset _ _
      have hs : R ⊂ S := (ssubset_iff_of_subset hr).mpr
        ⟨A,hT hA,by simp [R,w',dropMass,hA,v]⟩
      have hp' : ∀ i : α, (∑ B ∈ R.filter (i ∈ ·), w' B) ≤ L-v := by
        intro i
        rw [show (∑ B ∈ R.filter (i ∈ ·), w' B) = ∑ B ∈ S.filter (i ∈ ·), w' B
          from trimLoad w' hn i]
        exact peelBound hT hcover w L v hv.le hl hp i
      obtain ⟨U,hU,hu,hscore,hapart⟩ := ih R hs w' (L-v) (fun B hb => hne B (hr hb))
        (fun B hb => (mem_filter.mp hb).2) (sub_nonneg.mpr hl) hp'
      have hh : (∑ B ∈ R, w' B * c B) + v * (∑ B ∈ T,c B) = ∑ B ∈ S,w B * c B :=
        (congrArg (fun a => a + v * (∑ B ∈ T,c B)) (trimZeros w' c hn)).trans
          (massIdentity hT w c v)
      rcases hl.eq_or_lt with he | hlt
      · rw [he,sub_self,zero_mul] at hscore
        rw [he] at hh
        refine ⟨T,hT,hpr,by linarith,?_⟩
        intro _ B hb D hd hne i hi hiD
        let M := S.filter (i ∈ ·)
        have h₁ : B ∈ M := mem_filter.mpr ⟨hT hb,hi⟩
        have h₂ : D ∈ M.erase B := mem_erase.mpr ⟨hne,mem_filter.mpr ⟨hT hd,hiD⟩⟩
        have h₃ : w D ≤ ∑ E ∈ M.erase B,w E := single_le_sum
          (fun E hE => (hw E (mem_filter.mp (mem_erase.mp hE).2).1).le) h₂
        have h₄ : (∑ E ∈ M.erase B,w E) + w B ≤ L :=
          (sum_erase_add M w h₁).trans_le (hp i)
        linarith [hmin B hb,hmin D hd,show v = w A from rfl]
      rcases lt_or_ge (∑ B ∈ U,c B) (∑ B ∈ T,c B) with h | h
      · have hstrict : (∑ B ∈ S,w B * c B) < L * (∑ B ∈ T,c B) := by
          nlinarith [mul_lt_mul_of_pos_left h (sub_pos.mpr hlt)]
        exact ⟨T,hT,hpr,hstrict.le,fun he => (hstrict.ne he).elim⟩
      · have hmul := mul_le_mul_of_nonneg_left h hv.le
        refine ⟨U,Subset.trans hU hr,hu,by nlinarith,?_⟩
        intro he
        apply hapart
        nlinarith
    · refine ⟨∅,empty_subset _,?_,?_⟩
      · simp [Private]
      simp [not_nonempty_iff_eq_empty.mp hS,Apart]

/-- Equality in the score bound can always be attained with disjoint rows.
In particular, a fractional packing saturating the maximum size of a
private family forces a matching of that same size. -/
theorem roundStrong (S : Finset (Finset α)) (w c : Finset α → ℝ) (L : ℝ)
    (hne : ∀ A ∈ S, A.Nonempty) (hw : ∀ A ∈ S, 0 ≤ w A) (hL : 0 ≤ L)
    (hp : ∀ i : α, (∑ A ∈ S.filter (i ∈ ·), w A) ≤ L) :
    ∃ T ⊆ S, Private T ∧ (∑ A ∈ S,w A * c A) ≤ L * (∑ A ∈ T,c A) ∧
      ((∑ A ∈ S,w A * c A) = L * (∑ A ∈ T,c A) → Apart T) := by
  obtain ⟨T,hT,hp',ht,he⟩ := roundPositive (S.filter fun A => 0 < w A) w c L
    (fun A ha => hne A (mem_filter.mp ha).1)
    (fun A ha => (mem_filter.mp ha).2) hL (fun i => (trimLoad w hw i).trans_le (hp i))
  have hz := trimZeros w c hw
  exact ⟨T,Subset.trans hT (filter_subset _ _),hp',hz.symm.trans_le ht,
    fun h => he (hz.trans h)⟩

/-- Rounding for fractional packings with arbitrary real scores.
The selected rows need only have private points. They may overlap. -/
theorem roundPacking (S : Finset (Finset α)) (w c : Finset α → ℝ) (L : ℝ)
    (hne : ∀ A ∈ S, A.Nonempty) (hw : ∀ A ∈ S, 0 ≤ w A) (hL : 0 ≤ L)
    (hp : ∀ i : α, (∑ A ∈ S.filter (i ∈ ·), w A) ≤ L) :
    ∃ T ⊆ S, Private T ∧ (∑ A ∈ S,w A * c A) ≤ L * (∑ A ∈ T,c A) := by
  obtain ⟨T,hT,hp',ht,_⟩ := roundStrong S w c L hne hw hL hp
  exact ⟨T,hT,hp',ht⟩

end FranklPacking
#print axioms FranklPacking.roundStrong
#print axioms FranklPacking.roundPacking
