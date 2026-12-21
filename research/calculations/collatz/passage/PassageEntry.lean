import PassageLabel
/-!
# The marked first-passage time as an advancing label

A label records both the first entrance time and the state hit.
The value none represents a trajectory which never enters the set.
-/
namespace CollatzVisits.Passage
noncomputable section

open scoped Classical

abbrev Entry := Option (ℕ × ℕ)

def shift : Entry → Entry
  | none => none
  | some (t,y) => some (t+1,y)

def hit (F : ℕ → ℕ) (A : Set ℕ) (x : ℕ) := ∃ n : ℕ, F^[n] x ∈ A

def entry (F : ℕ → ℕ) (A : Set ℕ) (x : ℕ) : Entry :=
  if h : hit F A x then some (Nat.find h, F^[Nat.find h] x) else none

def first (F : ℕ → ℕ) (A : Set ℕ) (x t : ℕ) :=
  F^[t] x ∈ A ∧ ∀ j < t, F^[j] x ∉ A

lemma shift_inj : Function.Injective shift := by
  rintro (_ | ⟨t,y⟩) (_ | ⟨s,z⟩) h <;> simp_all [shift]

variable {F : ℕ → ℕ} {A : Set ℕ} {M t x y : ℕ}

lemma entry_eq (hf : first F A x t) : entry F A x = some (t,F^[t] x) := by
  have h : hit F A x := ⟨t,hf.1⟩
  have he : Nat.find h = t := by
    apply le_antisymm (Nat.find_min' h hf.1)
    exact le_of_not_gt (fun hlt => hf.2 _ hlt (Nat.find_spec h))
  rw [entry,dif_pos h,he]

lemma entry_iff : entry F A x = some (t,y) ↔ first F A x t ∧ F^[t] x = y := by
  constructor
  · intro he
    by_cases h : hit F A x
    · rw [entry,dif_pos h,Option.some.injEq,Prod.mk.injEq] at he
      obtain ⟨rfl,rfl⟩ := he
      exact ⟨⟨Nat.find_spec h,fun _ hlt => Nat.find_min h hlt⟩,rfl⟩
    simp [entry,h] at he
  rintro ⟨hf,rfl⟩
  exact entry_eq hf

lemma entry_none : entry F A x = none ↔ ¬hit F A x := by
  unfold entry
  split <;> simp_all

lemma first_next (hx : x ∉ A) (h : first F A (F x) t) : first F A x (t+1) := by
  refine ⟨by rw [Function.iterate_succ_apply];exact h.1,?_⟩
  intro j hj
  cases j with
  | zero => exact hx
  | succ j =>
    rw [Function.iterate_succ_apply]
    exact h.2 _ (by omega)

lemma entry_step (F : ℕ → ℕ) (hx : x ∉ A) :
    entry F A x = shift (entry F A (F x)) := by
  cases he : entry F A (F x) with
  | none =>
    rw [shift,entry_none]
    intro h
    obtain ⟨t,ht⟩ := h
    cases t with
    | zero => exact hx ht
    | succ t =>
      rw [Function.iterate_succ_apply] at ht
      exact entry_none.mp he ⟨t,ht⟩
  | some z =>
    obtain ⟨t,y⟩ := z
    obtain ⟨h,rfl⟩ := entry_iff.mp he
    rw [shift,entry_eq (first_next hx h),Function.iterate_succ_apply]

lemma entry_label (F : ℕ → ℕ) (ha : A ⊆ Set.Iic M) : Label F M shift (entry F A) :=
  ⟨shift_inj,fun _ hx => entry_step F (fun h => (not_lt_of_ge (ha h)) hx)⟩

end
end CollatzVisits.Passage
