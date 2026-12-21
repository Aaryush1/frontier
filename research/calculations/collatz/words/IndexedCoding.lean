import Coding

/-!
# A common palette and fixed row lengths for several prefixes

Each prefix is encoded in the same coordinate system. A single additional
zero coefficient pads short rows without changing any endpoint or height.
-/

namespace CollatzAlphabet
open Finset CollatzVisits Function
open scoped Classical

variable {x q H n r t : ℕ} {V : Finset Letter}

private lemma indexed_palette (hn : 0 < n) (hq : #V ≤ q)
    (hH : ∀ v ∈ V, v.1 ≤ H*n) (x : ℕ) :
    ∃ c : Fin (2*q+2) → ℤ, (∀ l, (c l).natAbs ≤ 2^((2*H*(q+1)+x)*n)) ∧
      (∃ l, c l = 0) ∧ ∀ z ∈ palette V x, ∃ l, c l = z := by
  let P := insert 0 (palette V x)
  have hP : #P ≤ 2*q+2 := (card_insert_le _ _).trans (Nat.succ_le_succ (palette_card hq x))
  obtain ⟨d⟩ := Embedding.nonempty_of_card_le (α:=P) (β:=Fin (2*q+2)) (by simpa using hP)
  let c : Fin (2*q+2) → ℤ := extend d Subtype.val (fun _ ↦ 0)
  have he (z : P) : c (d z) = z.val := d.injective.extend_apply _ _ _
  refine ⟨c,?_,⟨d ⟨0,mem_insert_self _ _⟩,he _⟩,?_⟩
  · intro l
    by_cases hl : ∃ z, d z = l
    · obtain ⟨z,rfl⟩ := hl
      rw [he]
      rcases mem_insert.mp z.property with hz|hz
      · simp [hz]
      exact palette_bound hn hq hH hz
    · rw [show c l = 0 from extend_apply' _ _ _ hl]
      exact Nat.zero_le _
  exact fun z hz ↦ ⟨d ⟨z,mem_insert_of_mem hz⟩,he _⟩

private lemma indexed_row {m : ℕ} (c : Fin m → ℤ) (hz : ∃ l, c l = 0)
    (hc : ∀ z ∈ palette V x, ∃ l, c l = z) (hp : ∃ s ≤ r, Parses (bits x) V 0 t s) :
    ∃ (a b : Fin (2*r+1) → ℕ) (p : Fin (2*r+1) → Fin m),
      (∀ j, a j + b j ≤ t) ∧
      (2:ℤ)^t * denom V * (T^[t] x : ℤ) = ∑ j, (2:ℤ)^(a j) * 3^(b j) * c (p j) := by
  obtain ⟨s,hs,hp⟩ := hp
  obtain ⟨l,hl⟩ := hz
  have hh := hp.encode 0 (encoded_zero x V)
  rw [zero_add,zero_add] at hh
  obtain ⟨ι,I,a,b,z,hι,hab,hm,he⟩ := hh
  obtain ⟨d⟩ := Embedding.nonempty_of_card_le (α:=ι) (β:=Fin (2*r+1)) (by
    rw [Fintype.card_fin]
    omega)
  choose p hc' using fun j ↦ hc (z j) (hm j)
  refine ⟨extend d a 0,extend d b 0,extend d p (fun _ ↦ l),?_,?_⟩
  · intro j
    by_cases h : ∃ i, d i = j
    · obtain ⟨i,rfl⟩ := h
      rw [d.injective.extend_apply,d.injective.extend_apply]
      exact hab i
    simp [extend_apply' _ _ _ h]
  · rw [mul_assoc,←he]
    apply Fintype.sum_of_injective d d.injective
    · intro j hj
      rw [extend_apply' p _ _ hj,hl,mul_zero]
    · intro i
      rw [d.injective.extend_apply,d.injective.extend_apply,d.injective.extend_apply,hc']

theorem indexed_coding {ι : Type} (hn : 0 < n) (hq : #V ≤ q)
    (hH : ∀ v ∈ V, v.1 ≤ H*n) (t : ι → ℕ)
    (hp : ∀ i, ∃ s ≤ r, Parses (bits x) V 0 (t i) s) :
    ∃ (D : ℕ) (c : Fin (2*q+2) → ℤ) (a b : ι → Fin (2*r+1) → ℕ)
      (p : ι → Fin (2*r+1) → Fin (2*q+2)),
      0 < D ∧ D ≤ 2^((2*H*(q+1)+x)*n) ∧ (∀ l, (c l).natAbs ≤ 2^((2*H*(q+1)+x)*n)) ∧
      (∀ i j, a i j+b i j ≤ t i) ∧
      ∀ i, (2:ℤ)^(t i) * D * (T^[t i] x : ℤ) = ∑ j, (2:ℤ)^(a i j) * 3^(b i j) * c (p i j) := by
  obtain ⟨c,hb,hz,hc⟩ := indexed_palette hn hq hH x
  choose a b p ha he using fun i ↦ indexed_row c hz hc (hp i)
  refine ⟨denom V,c,a,b,p,denom_pos V,?_,hb,ha,he⟩
  refine (denom_bound hq hH).trans (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ ?_))
  rw [Nat.mul_succ]
  omega

end CollatzAlphabet
