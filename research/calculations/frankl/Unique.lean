import Double

/-!
# A sharp restricted version of the equality conjecture

Suppose there is exactly one half-frequency point. The family avoiding
it must have a frequent point of its own if Frankl is true. A small
increase in the weights of all rows containing the latter point makes
the former point a strict minority. No other frequency can cross the
threshold under this perturbation.

The weighted lift in Equivalent.lean and the double construction show
that this restricted equality problem is equivalent to Frankl.
-/
namespace FranklTight
open Finset UnionClosed FranklPosterior
universe u
variable {α : Type u} [DecidableEq α] {A : Finset (Finset α)}

/-- If Frankl holds for arbitrary monotone weights, each upper subfamily
inherits at least one half-frequency witness of a tight ambient family. -/
theorem upper_witness (h : IncreasingStatement α) (hne : A ≠ {∅}) (uc : IsUnionClosed A)
    (tight : ∀ i, 2*count A i ≤ #A)
    (B : Finset (Finset α)) (hs : B ⊆ A)
    (hu : ∀ s ∈ B, ∀ t ∈ A, s ⊆ t → t ∈ B) :
    ∃ i, 2*count A i = #A ∧ #B ≤ 2*count B i := by
  let M := 2 * #A + 1
  let w : Finset α → ℝ := fun s => (M:ℝ) + if s ∈ B then 1 else 0
  have hn : ∀ s ∈ A, 0 ≤ w s := by
    intro s _
    unfold w
    split <;> positivity
  have hm : ∀ s ∈ A, ∀ t ∈ A, s ⊆ t → w s ≤ w t := by
    intro s _ t ht hst
    unfold w
    by_cases hb : s ∈ B
    · rw [if_pos hb,if_pos (hu s hb t ht hst)]
    · rw [if_neg hb]
      split <;> linarith
  obtain ⟨i,hi⟩ := h A hne uc w hn hm
  have hsum (S : Finset (Finset α)) :
      (∑ s ∈ S, w s) = (#S:ℝ)*M + #({s ∈ S | s ∈ B}) := by
    simp [w,sum_add_distrib,filter_mem_eq_inter]
  have h1 : A.filter (· ∈ B) = B := by
    ext s
    simp only [mem_filter,and_iff_right_iff_imp]
    exact fun e => hs e
  have h2 : (A.filter (i ∈ ·)).filter (· ∈ B) = B.filter (i ∈ ·) := by
    ext s
    simp only [mem_filter]
    exact ⟨fun ⟨⟨_,e⟩,b⟩ => ⟨b,e⟩,fun ⟨b,e⟩ => ⟨⟨hs b,e⟩,b⟩⟩
  rw [hsum,hsum,h1,h2] at hi
  have hin : #A*M + #B ≤ 2*count A i*M + 2*count B i := by
    have he : (#A:ℝ)*M + #B ≤ 2*(count A i:ℝ)*M + 2*count B i := by
      unfold count
      linarith
    exact_mod_cast he
  have heq : 2*count A i = #A := by
    have hx := tight i
    have hb : count B i ≤ #A := card_le_card ((filter_subset _ _).trans hs)
    by_contra he
    have h' := Nat.mul_le_mul_right M (show 2*count A i+1 ≤ #A by omega)
    rw [Nat.add_mul,one_mul] at h'
    have : M = 2 * #A + 1 := rfl
    omega
  rw [heq] at hin
  exact ⟨i,heq,by omega⟩

lemma two_of_unique (h : UniformStatement α) (hw : IncreasingStatement α)
    (uc : IsUnionClosed A) {i : α} (hu : UniqueHalf A i) : #A ≤ 2 := by
  by_contra! hn
  have hne : A ≠ {∅} := by intro e; rw [e,card_singleton] at hn; omega
  let F := A.filter fun s => i ∉ s
  let G := A.filter fun s => i ∈ s
  have hfg : #G + #F = #A := A.card_filter_add_card_filter_not (fun s => i ∈ s)
  have hg : 2 * #G = #A := hu.1
  have hF : F ≠ {∅} := by
    intro e; rw [e,card_singleton] at hfg; omega
  have huF : IsUnionClosed F := by
    intro s hs t ht
    obtain ⟨hs,his⟩ := mem_filter.mp hs
    obtain ⟨ht,hit⟩ := mem_filter.mp ht
    exact mem_filter.mpr ⟨uc s hs t ht,by simp [his,hit]⟩
  obtain ⟨j,hj⟩ := h F hF huF
  have hj' : #F ≤ 2*count F j := by
    have he : (#F:ℚ) ≤ 2*count F j := by unfold count; linarith
    exact_mod_cast he
  have hji : j ≠ i := by
    intro e
    subst j
    have : count F i = 0 := by simp [count,F,filter_filter]
    omega
  have hle (k : α) : 2*count A k ≤ #A := by
    by_cases h' : k = i
    · subst k; exact hu.1.le
    exact (hu.2 k h').le
  let B := A.filter (j ∈ ·)
  have hup : ∀ s ∈ B, ∀ t ∈ A, s ⊆ t → t ∈ B :=
    fun _ hs _ ht hst => mem_filter.mpr ⟨ht,hst (mem_filter.mp hs).2⟩
  obtain ⟨k,hk,hB⟩ := upper_witness hw hne uc hle B (filter_subset _ _) hup
  have he : k = i := by by_contra hki; exact (hu.2 k hki).ne hk
  subst k
  have hc : count B i + count F j = #B := by
    have e := B.card_filter_add_card_filter_not (fun s => i ∈ s)
    have hf : B.filter (i ∉ ·) = F.filter (j ∈ ·) := by
      ext s
      simp only [B,F,mem_filter]
      tauto
    rw [hf] at e
    exact e
  have hr : 2 * #B < #A := hu.2 j hji
  omega

/-- The restricted equality question excludes all nontrivial sizes. -/
def UniqueStatement (α : Type u) [DecidableEq α] : Prop :=
  ∀ A : Finset (Finset α), IsUnionClosed A → ∀ i : α, UniqueHalf A i → #A ≤ 2

theorem frankl_iff_unique :
    (∀ (α : Type u) [DecidableEq α] [Nonempty α], UniformStatement α) ↔
    (∀ (α : Type u) [DecidableEq α] [Nonempty α], UniqueStatement α) := by
  constructor
  · intro h α _ _ A uc i hi
    exact two_of_unique (h α) (frankl_iff_increasing.mp h α) uc hi
  · intro h α _ _
    by_contra hn
    obtain ⟨B,uc,hu,hb,_⟩ := counterexample_to_unique hn
    exact hb.not_ge (h _ B uc none hu)

end FranklTight

#print axioms FranklTight.upper_witness
#print axioms FranklTight.frankl_iff_unique
