import FormalConjectures.Wikipedia.UnionClosed
import MaskBound

/-! # Reindex a finite word family and its probabilities on an arbitrary finite type. -/

noncomputable section

open Finset Real

namespace FranklMask

universe u

variable {α I : Type u} [Fintype α] [DecidableEq α] [Fintype I]

/-- Apply the mask hypothesis after identifying the coordinates with a finite
ordinal, and the input words with the range of an injective indexing. -/
theorem MaskBound.indexed {c : ℝ} (h : MaskBound c)
    (row : I → Finset α) (w : I → ℝ) (t : I) (A : Finset (Finset α))
    (hi : Function.Injective row) (hw : ∀ i, 0 ≤ w i) (hn : ∑ i, w i = 1)
    (hf : ∀ x : α, (∑ i, if x ∈ row i then w i else 0) ≤ c)
    (ht : ∀ i, row i ⊆ row t) (ha : A.Nonempty)
    (hp : ∀ i, i ≠ t → ∀ j, j ≠ t → row i ∪ row j ∈ A) :
    7 * (∑ i, -(w i * log (w i))) ≤
      7 * log 2 + (4 * (1-w t) + 3 * (1-w t)^2) * log A.card := by
  classical
  let _ : Nonempty I := ⟨t⟩
  let e := Fintype.equivFin α
  let encode (s : Finset α) := s.map e.toEmbedding
  have he (x : Fin (Fintype.card α)) (s : Finset α) :
      x ∈ encode s ↔ e.symm x ∈ s := by
    constructor
    · intro hz
      obtain ⟨y, hy, rfl⟩ := mem_map.mp hz
      simpa using hy
    · intro hz
      exact mem_map.mpr ⟨e.symm x, hz, e.apply_symm_apply x⟩
  have hj : Function.Injective encode := by
    intro s t heq
    ext x
    simpa [he] using (show e x ∈ encode s ↔ e x ∈ encode t by rw [heq])
  let R := encode ∘ row
  have hir : Function.Injective R := hj.comp hi
  let P (x) := w (Function.invFun R x)
  have hpr (i) : P (R i) = w i := by
    unfold P
    rw [Function.leftInverse_invFun hir i]
  let F := univ.image R
  have hpos (x) (_ : x ∈ F) : 0 ≤ P x := hw _
  have hsum : ∑ x ∈ F, P x = 1 := by
    rw [show F = univ.image R by rfl, sum_image hir.injOn]
    simpa only [hpr] using hn
  have hevent (x : Fin (Fintype.card α)) :
      (∑ s ∈ F.filter (x ∈ ·), P s) ≤ c := by
    rw [sum_filter, show F = univ.image R by rfl, sum_image hir.injOn]
    simp only [hpr]
    change (∑ i, if x ∈ encode (row i) then w i else 0) ≤ c
    simp only [he]
    exact hf _
  have hmem : R t ∈ F := mem_image_of_mem R (mem_univ _)
  have hsub (x) (hx : x ∈ F) : x ⊆ R t := by
    obtain ⟨i, _, rfl⟩ := mem_image.mp hx
    intro y hy
    exact (he y (row t)).mpr (ht i ((he y (row i)).mp hy))
  have hpair : ∀ x ∈ F, x ≠ R t → ∀ y ∈ F, y ≠ R t → x ∪ y ∈ A.image encode := by
    intro x hx hx' y hy hy'
    obtain ⟨i, _, rfl⟩ := mem_image.mp hx
    obtain ⟨j, _, rfl⟩ := mem_image.mp hy
    have hxy := hp i (fun h => hx' (congrArg R h)) j (fun h => hy' (congrArg R h))
    refine mem_image.mpr ⟨_, hxy, ?_⟩
    change encode (row i ∪ row j) = encode (row i) ∪ encode (row j)
    ext z
    simp only [mem_union, he]
  have hh := h _ F (A.image encode) P (R t)
    hpos hsum hevent hmem hsub (ha.image encode) hpair
  rw [show F = univ.image R by rfl, sum_image hir.injOn, card_image_of_injective _ hj] at hh
  simpa only [hpr] using hh

end FranklMask
