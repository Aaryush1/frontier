import FormalConjectures.Wikipedia.UnionClosed

/-!
# Repeated rows and a distinguished mask

A sample from Bⁿ is encoded by concatenating n disjoint copies of its bits.
An extra bit `none` distinguishes the mask from any concatenation, including
one made entirely of full rows. Only the finite support S is used.
-/

noncomputable section

open Finset

namespace FranklMask

universe u

variable {α : Type u} [DecidableEq α]

abbrev Samples (N : ℕ) (B : Finset (Finset α)) := Fin N → ↥B

abbrev Bits (N : ℕ) (S : Finset α) := Option (Fin N × ↥S)

variable {N : ℕ} {A B : Finset (Finset α)} (S : Finset α)

omit [DecidableEq α] in
theorem samples_card (N : ℕ) (B : Finset (Finset α)) :
    Fintype.card (Samples N B) = B.card ^ N := by
  simp [Samples]

def payload (x : Samples N B) : Finset (Bits N S) :=
  univ.filter fun b => (match b with
    | none => false
    | some (i, v) => decide ((v : α) ∈ (x i : Finset α)) : Bool) = true

def masked (x : Option (Samples N B)) : Finset (Bits N S) :=
  x.elim univ (payload S)

@[simp] lemma masked_none : masked S (none : Option (Samples N B)) = univ := rfl

@[simp] lemma masked_some (x : Samples N B) : masked S (some x) = payload S x := rfl

@[simp] lemma no_flag (x : Samples N B) : none ∉ payload S x := by
  simp [payload]

@[simp] lemma payload_bit (x : Samples N B) (i : Fin N) (v : ↥S) :
    some (i, v) ∈ payload S x ↔ (v : α) ∈ (x i : Finset α) := by
  simp [payload]

lemma payload_ne_top (x : Samples N B) : payload S x ≠ univ :=
  fun h => no_flag S x (h.symm ▸ mem_univ _)

lemma masked_injective (hs : ∀ s ∈ B, s ⊆ S) :
    Function.Injective (masked (N := N) (B := B) S) := by
  intro x y he
  cases x with
  | none =>
    cases y with
    | none => rfl
    | some y => exact (payload_ne_top S y he.symm).elim
  | some x =>
    cases y with
    | none => exact (payload_ne_top S x he).elim
    | some y =>
      change payload S x = payload S y at he
      congr 1
      funext i
      apply Subtype.ext
      ext a
      by_cases ha : a ∈ S
      · simpa using (show some (i, (⟨a, ha⟩ : ↥S)) ∈ payload S x ↔
          some (i, (⟨a, ha⟩ : ↥S)) ∈ payload S y by rw [he])
      exact ⟨fun h => (ha (hs _ (x i).2 h)).elim, fun h => (ha (hs _ (y i).2 h)).elim⟩

def ordinary (N : ℕ) (A : Finset (Finset α)) (S : Finset α) : Finset (Finset (Bits N S)) :=
  (univ : Finset (Samples N A)).image (payload S)

theorem ordinary_size (N : ℕ) (A : Finset (Finset α)) :
    (ordinary N A S).card ≤ A.card ^ N := by
  exact card_image_le.trans_eq ((card_univ.trans (samples_card N A)))

@[simp] theorem mask_outside (N : ℕ) (A : Finset (Finset α)) :
    univ ∉ ordinary N A S := by
  intro h
  obtain ⟨x, _, hx⟩ := mem_image.mp h
  exact payload_ne_top S x hx

theorem payload_pair (h : ∀ s ∈ B, ∀ t ∈ B, s ∪ t ∈ A) (x y : Samples N B) :
    payload S x ∪ payload S y ∈ ordinary N A S := by
  let z : Samples N A := fun i =>
    ⟨(x i : Finset α) ∪ (y i : Finset α), h _ (x i).2 _ (y i).2⟩
  refine mem_image.mpr ⟨z, mem_univ _, ?_⟩
  ext b
  rcases b with _ | ⟨i, v⟩
  · simp
  simp [z]

theorem masked_pair (h : ∀ s ∈ B, ∀ t ∈ B, s ∪ t ∈ A)
    (x y : Option (Samples N B)) :
    masked S x ∪ masked S y ∈ insert univ (ordinary N A S) := by
  cases x <;> cases y <;> simp [payload_pair S h]

/-- Swapping one input with an extra independent symbol counts the law
of each coordinate of a uniform product without a fiber-cardinality API. -/
theorem coordinate_sum {I : Type u} [Fintype I] (i : Fin N) (g : I → ℝ) :
    (Fintype.card I : ℝ) * (∑ x : Fin N → I, g (x i)) =
    Fintype.card (Fin N → I) * ∑ a : I, g a := by
  let f (p : (Fin N → I) × I) := (Function.update p.1 i p.2, p.1 i)
  have hf : Function.Involutive f := by
    intro p
    simp [f, Function.update_idem, Function.update_eq_self]
  have he := Fintype.sum_equiv (hf.toPerm f)
    (fun p => g (p.1 i)) (fun p => g p.2) (fun _ => rfl)
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at he
  simpa [nsmul_eq_mul, ← mul_sum] using he

theorem coordinate_count (i : Fin N) (a : α) (B : Finset (Finset α)) :
    (B.card : ℝ) * (∑ x : Samples N B, if a ∈ (x i : Finset α) then (1:ℝ) else 0) =
    Fintype.card (Samples N B) * ((B.filter fun s => a ∈ s).card : ℝ) := by
  have he := coordinate_sum i (fun s : ↥B => if a ∈ (s : Finset α) then (1:ℝ) else 0)
  rw [Fintype.card_coe] at he
  have hz : (∑ s : ↥B, if a ∈ (s : Finset α) then (1:ℝ) else 0) =
      ((B.filter fun s => a ∈ s).card : ℝ) := by
    rw [← sum_subtype B (fun _ => Iff.rfl) (fun s => if a ∈ s then (1:ℝ) else 0)]
    exact sum_boole _ _
  rw [hz] at he
  exact he

end FranklMask
