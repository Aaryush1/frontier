import Equivalent

/-!
# Turning a Frankl counterexample into a tight family of twice odd size

Starting with any strict counterexample, one may first toggle the empty
row if needed to make its size odd. Freely adjoining a binary coordinate
then produces *exactly one* point of half frequency. The family has
cardinality 2 modulo 4 and more than two members. In particular the
unrestricted tightness conjecture implies Frankl's original conjecture.
-/

namespace FranklTight
open Finset UnionClosed FranklPosterior
universe u
variable {α : Type u} [DecidableEq α] {A : Finset (Finset α)}

abbrev count (A : Finset (Finset α)) (i : α) := #{s ∈ A | i ∈ s}

def Rare (A : Finset (Finset α)) := ∀ i, 2*count A i < #A

/-- The frequency of i is exactly half, while every other frequency
is strictly smaller. -/
def UniqueHalf (A : Finset (Finset α)) (i : α) :=
  2*count A i = #A ∧ ∀ j, j ≠ i → 2*count A j < #A

private lemma rare_min [Nonempty α] (hne : A ≠ {∅}) (h : Rare A) : 3 ≤ #A := by
  obtain ⟨i⟩ := ‹Nonempty α›
  have hn : A.Nonempty := card_pos.mp ((Nat.zero_le _).trans_lt (h i))
  obtain ⟨s,hs,hs'⟩ : ∃ s ∈ A, s ≠ ∅ := by
    by_contra! ha
    apply hne
    obtain ⟨s,hs⟩ := hn
    have he : ∅ ∈ A := ha s hs ▸ hs
    ext t
    rw [mem_singleton]
    exact ⟨ha t,fun h' => h'.symm ▸ he⟩
  obtain ⟨j,hj⟩ := nonempty_iff_ne_empty.mpr hs'
  have hp : 0 < count A j := card_pos.mpr ⟨s,mem_filter.mpr ⟨hs,hj⟩⟩
  have := h j
  omega

lemma odd_size [Nonempty α] (hne : A ≠ {∅}) (uc : IsUnionClosed A) (rare : Rare A) :
    ∃ B : Finset (Finset α), IsUnionClosed B ∧ Rare B ∧ 3 ≤ #B ∧ #B%2 = 1 := by
  have hn := rare_min hne rare
  by_cases ho : #A%2 = 1
  · exact ⟨A,uc,rare,hn,ho⟩
  by_cases hem : ∅ ∈ A
  · have he := card_erase_of_mem hem
    refine ⟨A.erase ∅,?_,?_,by omega,by omega⟩
    · intro s hs t ht
      have hs' := mem_erase.mp hs
      have ht' := mem_erase.mp ht
      refine mem_erase.mpr ⟨?_,uc s hs'.2 t ht'.2⟩
      intro e
      apply hs'.1
      exact subset_empty.mp (show s ⊆ ∅ by rw [← e]; exact subset_union_left)
    · intro j
      have hm : count (A.erase ∅) j ≤ count A j :=
        card_le_card (filter_subset_filter _ (erase_subset _ _))
      have := rare j
      omega
  · have he := card_insert_of_notMem hem
    refine ⟨insert ∅ A,?_,?_,by omega,by omega⟩
    · intro s hs t ht
      rcases mem_insert.mp hs with rfl|hs
      · simpa using ht
      rcases mem_insert.mp ht with rfl|ht
      · simpa using (mem_insert_of_mem hs : s ∈ insert ∅ A)
      exact mem_insert_of_mem (uc s hs t ht)
    · intro j
      have hm : count (insert ∅ A) j = count A j := by simp [count,filter_insert]
      have := rare j
      omega

private def lift (s : Finset α) : Finset (Option α) :=
  s.map ⟨some,fun _ _ h => Option.some.inj h⟩

private def flag (s : Finset α) := insert (none : Option α) (lift s)

omit [DecidableEq α] in
@[simp] private lemma mem_lift (s : Finset α) (i : α) : some i ∈ lift s ↔ i ∈ s := by
  rw [lift,mem_map]
  change (∃ x ∈ s, some x = some i) ↔ i ∈ s
  simp

omit [DecidableEq α] in
@[simp] private lemma none_lift (s : Finset α) : none ∉ lift s := by simp [lift]

@[simp] private lemma mem_flag (s : Finset α) (i : α) : some i ∈ flag s ↔ i ∈ s := by
  simp [flag]

@[simp] private lemma none_flag (s : Finset α) : none ∈ flag s := mem_insert_self _ _

omit [DecidableEq α] in
private lemma lift_inj : Function.Injective (lift (α:=α)) := by
  intro s t h
  ext i
  rw [← mem_lift,← mem_lift t,h]

private lemma flag_inj : Function.Injective (flag (α:=α)) := by
  intro s t h
  ext i
  rw [← mem_flag,← mem_flag t,h]

def double (A : Finset (Finset α)) := A.image lift ∪ A.image flag

private lemma disj (A : Finset (Finset α)) : Disjoint (A.image lift) (A.image flag) := by
  rw [disjoint_left]
  intro s hs ht
  obtain ⟨x,_,rfl⟩ := mem_image.mp hs
  obtain ⟨y,_,he⟩ := mem_image.mp ht
  exact none_lift x (he ▸ none_flag y)

lemma double_card (A : Finset (Finset α)) : #(double A) = 2 * #A := by
  rw [double,card_union_of_disjoint (disj _),card_image_of_injective _ lift_inj,
    card_image_of_injective _ flag_inj,two_mul]

lemma double_count (A : Finset (Finset α)) (i : α) : count (double A) (some i) = 2*count A i := by
  unfold count double
  rw [filter_union,filter_image,filter_image]
  simp only [mem_flag,mem_lift]
  exact double_card _

lemma double_none (A : Finset (Finset α)) : count (double A) none = #A := by
  unfold count double
  rw [filter_union,filter_image,filter_image]
  simp [card_image_of_injective _ flag_inj]

lemma double_closed (uc : IsUnionClosed A) : IsUnionClosed (double A) := by
  intro s hs t ht
  rcases mem_union.mp hs with hs|hs <;> rcases mem_union.mp ht with ht|ht <;>
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hs <;> obtain ⟨y,hy,rfl⟩ := mem_image.mp ht
  · refine mem_union.mpr (.inl (mem_image.mpr ⟨_,uc x hx y hy,?_⟩))
    ext i; cases i <;> simp
  all_goals
    refine mem_union.mpr (.inr (mem_image.mpr ⟨_,uc x hx y hy,?_⟩))
    ext i; cases i <;> simp

lemma double_tight (h : Rare A) : UniqueHalf (double A) none := by
  refine ⟨by rw [double_none,double_card],?_⟩
  rintro (_|i) hi
  · contradiction
  rw [double_count,double_card]
  exact Nat.mul_lt_mul_of_pos_left (h i) (by decide)

theorem counterexample_to_unique [Nonempty α] (h : ¬ UniformStatement α) :
    ∃ B : Finset (Finset (Option α)), IsUnionClosed B ∧
      UniqueHalf B none ∧ 2 < #B ∧ #B%4 = 2 := by
  unfold UniformStatement at h
  push Not at h
  obtain ⟨A,hne,uc,hrare⟩ := h
  have rare : Rare A := by
    intro i
    have hh : (2:ℚ)*count A i < #A := by
      unfold count; linarith [hrare i]
    exact_mod_cast hh
  obtain ⟨F,hu,hr,hn,ho⟩ := odd_size hne uc rare
  refine ⟨double F,double_closed hu,double_tight hr,?_,?_⟩ <;> rw [double_card] <;> omega

/-- The exact power-of-two conclusion for families attaining half. -/
def TightStatement (α : Type u) [DecidableEq α] : Prop :=
  ∀ (A : Finset (Finset α)), A ≠ {∅} → A ≠ ∅ → IsUnionClosed A →
    IsGreatest (Set.range fun i => (count A i:ℚ)) ((1/2:ℚ) * #A) → ∃ k : ℕ, #A = 2^k

theorem tight_implies_frankl [Nonempty α] (h : TightStatement (Option α)) :
    UniformStatement α := by
  by_contra hn
  obtain ⟨B,uc,⟨he,hr⟩,hb,hmod⟩ := counterexample_to_unique hn
  have hne : B ≠ {∅} := by intro hz; rw [hz,card_singleton] at hb; omega
  have he' : (2:ℚ) * count B none = #B := by exact_mod_cast he
  have tight : IsGreatest (Set.range fun i => (count B i:ℚ)) ((1/2:ℚ) * #B) := by
    refine ⟨⟨none,by linarith⟩,?_⟩
    rintro _ ⟨i,rfl⟩
    by_cases hi : i = none
    · subst i; linarith
    have hl : (2:ℚ)*count B i < #B := by exact_mod_cast hr i hi
    linarith
  obtain ⟨k,hk⟩ := h B hne (card_pos.mp (by omega)).ne_empty uc tight
  rcases k with _|_|k
  · simp at hk; omega
  · simp at hk; omega
  rw [pow_succ,pow_succ] at hk
  omega

end FranklTight

#print axioms FranklTight.counterexample_to_unique
#print axioms FranklTight.tight_implies_frankl
