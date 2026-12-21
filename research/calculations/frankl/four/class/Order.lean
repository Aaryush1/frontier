import «class».Venn
import «class».Petals

/-!
# Ordering three petals

Order the petals by a score prioritizing size, then total intersection
with the other petals. If all three sizes agree this also sorts the
three opposite intersection sizes in reverse order.
-/

namespace FranklFour.Shape
open Finset

variable {n : Type*} [DecidableEq n] {G S : Finset (Finset n)} {p : n}
  {A B C : Finset n}

private lemma order_by (h : S.card = 3) (w : Finset n → ℕ) :
    ∃ A B C, A ≠ B ∧ A ≠ C ∧ B ≠ C ∧ S = {A,B,C} ∧ w A ≤ w B ∧ w B ≤ w C := by
  obtain ⟨A,ha,ma⟩ := exists_min_image S w (card_pos.mp (by omega))
  have sa := card_erase_add_one ha
  obtain ⟨B,hb,mb⟩ := exists_min_image (S.erase A) w (card_pos.mp (by omega))
  have sb := card_erase_add_one hb
  obtain ⟨C,hc⟩ := card_eq_one.mp (show ((S.erase A).erase B).card = 1 by omega)
  have cm : C ∈ (S.erase A).erase B := by rw [hc]; simp
  obtain ⟨cb,ca⟩ := mem_erase.mp cm
  refine ⟨A,B,C,(mem_erase.mp hb).1.symm,(mem_erase.mp ca).1.symm,cb.symm,?_,
    ma B (mem_erase.mp hb).2,mb C ca⟩
  rw [← hc,insert_erase hb,insert_erase ha]

lemma ordered (pet : Petals G p S) (h : S.card = 3) :
    ∃ A B C, A ≠ B ∧ A ≠ C ∧ B ≠ C ∧ S = {A,B,C} ∧ A.card ≤ B.card ∧ B.card ≤ C.card ∧
      (A.card = 3 → (A ∩ B).card ≤ (A ∩ C).card ∧ (A ∩ C).card ≤ (B ∩ C).card) := by
  let w (e : Finset n) := 10*e.card + ∑ f ∈ S, (e ∩ f).card
  obtain ⟨A,B,C,ab,ac,bc,rfl,h₁,h₂⟩ := order_by h w
  refine ⟨A,B,C,ab,ac,bc,rfl,?_⟩
  have xa := pet.size A (by simp)
  have xb := pet.size B (by simp)
  have xc := pet.size C (by simp)
  have iab : (A ∩ B).card ≤ A.card := card_le_card inter_subset_left
  have iac : (A ∩ C).card ≤ A.card := card_le_card inter_subset_left
  have ibc : (B ∩ C).card ≤ B.card := card_le_card inter_subset_left
  have aa : A ∩ A = A := by ext; simp
  have bb : B ∩ B = B := by ext; simp
  have cc : C ∩ C = C := by ext; simp
  simp only [w,sum_insert,mem_insert,mem_singleton,ab,ac,bc,or_self,not_false_eq_true,
    sum_singleton,aa,bb,cc,inter_comm B A,inter_comm C A,inter_comm C B] at h₁ h₂
  omega

lemma distinct (pet : Petals G p S) (ha : A ∈ S) (hb : B ∈ S) (ne : A ≠ B) :
    (A ∩ B).card < A.card := by
  by_contra! h
  have eq := eq_of_subset_of_card_le (show A ∩ B ⊆ A from inter_subset_left) h
  exact ne (pet.anti _ ha _ hb (by rw [← eq]; exact inter_subset_right))

lemma empty_of_three (pet : Petals G p {A,B,C}) : Empty A B C := by
  intro x xa xb xc
  obtain ⟨t,ht,nx⟩ := pet.common x
  simp only [mem_insert,mem_singleton] at ht
  rcases ht with rfl|rfl|rfl <;> contradiction

end FranklFour.Shape
#print axioms FranklFour.Shape.ordered
