import «class».Venn

/-!
# Ordered triples of small petals

With the petal sizes sorted, each intersection involving a two-point
petal must be a singleton. When all three petals are triples, sort
the three pairwise intersection sizes. The resulting twelve possibilities
are checked in the kernel.
-/

namespace FranklFour.Shape
open Finset FranklFour.High

theorem representatives {d e f a b c : ℕ} (sizes : 2 ≤ d ∧ d ≤ e ∧ e ≤ f ∧ f ≤ 3)
    (small : a < d ∧ b < d ∧ c < e)
    (total : a+b ≤ d ∧ a+c ≤ e ∧ b+c ≤ f)
    (ref : (d = 2 → 0 < a ∧ 0 < b) ∧ (e = 2 → 0 < c))
    (order : d = 3 → a ≤ b ∧ b ≤ c) :
    ∃ D E F : Cell, Empty D E F ∧ (d,e,f,a,b,c) = data D E F ∧ concrete {D,E,F} := by
  have cases :
      (d,e,f,a,b,c) = (2,2,2,1,1,1) ∨
      (d,e,f,a,b,c) = (2,2,3,1,1,1) ∨
      (d,e,f,a,b,c) = (2,3,3,1,1,0) ∨
      (d,e,f,a,b,c) = (2,3,3,1,1,1) ∨
      (d,e,f,a,b,c) = (2,3,3,1,1,2) ∨
      (d,e,f,a,b,c) = (3,3,3,0,0,0) ∨
      (d,e,f,a,b,c) = (3,3,3,0,0,1) ∨
      (d,e,f,a,b,c) = (3,3,3,0,0,2) ∨
      (d,e,f,a,b,c) = (3,3,3,0,1,1) ∨
      (d,e,f,a,b,c) = (3,3,3,0,1,2) ∨
      (d,e,f,a,b,c) = (3,3,3,1,1,1) ∨
      (d,e,f,a,b,c) = (3,3,3,1,1,2) := by
    by_cases d₂ : d = 2
    · by_cases e₂ : e = 2
      · by_cases f₂ : f = 2
        · exact (.inl (by simp only [Prod.mk.injEq]; omega))
        · exact (.inr (.inl (by simp only [Prod.mk.injEq]; omega)))
      by_cases c₀ : c = 0
      · exact (.inr (.inr (.inl (by simp only [Prod.mk.injEq]; omega))))
      by_cases c₁ : c = 1
      · exact (.inr (.inr (.inr (.inl (by simp only [Prod.mk.injEq]; omega)))))
      · exact (.inr (.inr (.inr (.inr (.inl (by simp only [Prod.mk.injEq]; omega))))))
    by_cases a₀ : a = 0
    · by_cases b₀ : b = 0
      · by_cases c₀ : c = 0
        · exact (.inr (.inr (.inr (.inr (.inr (.inl (by simp only [Prod.mk.injEq]; omega)))))))
        by_cases c₁ : c = 1
        · exact (.inr (.inr (.inr (.inr (.inr (.inr (.inl (by simp only [Prod.mk.injEq]; omega))))))))
        · exact (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (by simp only [Prod.mk.injEq]; omega)))))))))
      by_cases c₁ : c = 1
      · exact (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (by simp only [Prod.mk.injEq]; omega))))))))))
      · exact (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (by simp only [Prod.mk.injEq]; omega)))))))))))
    by_cases c₁ : c = 1
    · exact (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (by simp only [Prod.mk.injEq]; omega))))))))))))
    · exact (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (by simp only [Prod.mk.injEq]; omega))))))))))))
  rcases cases with h|h|h|h|h|h|h|h|h|h|h|h
  · exact ⟨{0,1},{0,2},{1,2},by unfold Empty; decide,
      h.trans (by decide),by unfold concrete; right; right; left; rfl⟩
  · exact ⟨{0,1},{0,2},{1,2,3},by unfold Empty; decide,
      h.trans (by decide),by unfold concrete; right; right; right; left; rfl⟩
  · exact ⟨{0,1},{0,2,3},{1,4,5},by unfold Empty; decide,
      h.trans (by decide),by unfold concrete; right; right; right; right; left; rfl⟩
  · exact ⟨{0,1},{0,2,3},{1,2,4},by unfold Empty; decide,
      h.trans (by decide),by unfold concrete; right; right; right; right; right; left; rfl⟩
  · exact ⟨{0,1},{0,2,3},{1,2,3},by unfold Empty; decide,
      h.trans (by decide),by unfold concrete; right; right; right; right; right; right; left; rfl⟩
  · exact ⟨{0,1,2},{3,4,5},{6,7,8},by unfold Empty; decide,
      h.trans (by decide),by unfold concrete; right; right; right; right; right; right; right; left; rfl⟩
  · exact ⟨{1,2,3},{0,4,5},{0,6,7},by unfold Empty; decide,
      h.trans (by decide),by unfold concrete; right; right; right; right; right; right; right; right; left; rfl⟩
  · exact ⟨{2,3,4},{0,1,5},{0,1,6},by unfold Empty; decide,
      h.trans (by decide),by unfold concrete; right; right; right; right; right; right; right; right; right; left; rfl⟩
  · exact ⟨{0,2,3},{1,4,5},{0,1,6},by unfold Empty; decide,
      h.trans (by decide),by unfold concrete; right; right; right; right; right; right; right; right; right; right; left; rfl⟩
  · exact ⟨{0,3,4},{1,2,5},{0,1,2},by unfold Empty; decide,
      h.trans (by decide),by unfold concrete; right; right; right; right; right; right; right; right; right; right; right; left; rfl⟩
  · exact ⟨{0,1,3},{0,2,4},{1,2,5},by unfold Empty; decide,
      h.trans (by decide),by unfold concrete; right; right; right; right; right; right; right; right; right; right; right; right; left; rfl⟩
  · exact ⟨{0,1,4},{0,2,3},{1,2,3},by unfold Empty; decide,
      h.trans (by decide),by unfold concrete; right; right; right; right; right; right; right; right; right; right; right; right; right; left; rfl⟩

end FranklFour.Shape
#print axioms FranklFour.Shape.representatives
