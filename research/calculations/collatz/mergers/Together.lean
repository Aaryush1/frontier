import Delayed

/-!
# Retaining the odd-step count at a meeting

Coincidence after t shortcut steps together with equal odd counts implies
coincidence on the ordinary clock at a common time no later than 2t.
-/
open Finset CollatzConjecture
open scoped Classical
namespace CollatzVisits.Critical.Edge.Synchronous
noncomputable section

def endpoint (d x : ℕ) := (T^[d] x, odds d x)

def distinguished (S : Finset ℕ) (d : ℕ) := Set.InjOn (endpoint d) S

variable {n d t x y : ℕ} {A S : Finset ℕ}

lemma same_iff : endpoint d x = endpoint d y ↔ T^[d] x = T^[d] y ∧ odds d x = odds d y := by
  simp [endpoint]

lemma append_same (h : endpoint t x = endpoint t y) (ht : t ≤ d) :
    endpoint d x = endpoint d y := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le ht
  obtain ⟨he,ho⟩ := same_iff.mp h
  rw [same_iff,odds_cat,odds_cat,ho,he]
  rw [Nat.add_comm,Function.iterate_add_apply,Function.iterate_add_apply,he]
  exact ⟨rfl,rfl⟩

lemma prepend_same (ho : odds t x = odds t y)
    (h : endpoint n (T^[t] x) = endpoint n (T^[t] y)) :
    endpoint (n+t) x = endpoint (n+t) y := by
  obtain ⟨he,hq⟩ := same_iff.mp h
  rw [same_iff,Function.iterate_add_apply,Function.iterate_add_apply,Nat.add_comm,
    odds_cat,odds_cat,ho,hq]
  exact ⟨he,rfl⟩

lemma distinguished.earlier (h : distinguished S d) (hs : A ⊆ S)
    (ho : ∀ x ∈ A, ∀ y ∈ A, odds t x = odds t y) (ht : t ≤ d) :
    splitAt A t := by
  intro x hx y hy he
  exact h (hs hx) (hs hy) (append_same (same_iff.mpr ⟨he,ho x hx y hy⟩) ht)

lemma distinguished.after (h : distinguished S d) (hs : A ⊆ S)
    (ho : ∀ x ∈ A, ∀ y ∈ A, odds t x = odds t y) (ht : n+t ≤ d) :
    distinguished (A.image (T^[t])) n := by
  intro u hu v hv huv
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hv
  have : x = y := h (hs hx) (hs hy) (append_same (prepend_same (ho x hx y hy) huv) ht)
  rw [this]

lemma together_short (h : endpoint t x = endpoint t y) (ht : t ≤ d) :
    T^[d] x = T^[d] y :=
  (same_iff.mp (append_same h ht)).1

lemma together_ordinary (h : endpoint t x = endpoint t y) (ht : 2*t ≤ d) :
    collatzStep^[d] x = collatzStep^[d] y := by
  obtain ⟨he,ho⟩ := same_iff.mp h
  have ha : t + odds t x ≤ d := by have := odds_le t x;omega
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le ha
  rw [Nat.add_comm _ a,Function.iterate_add_apply _ a _ x,
    Function.iterate_add_apply _ a _ y, ordinary,ho,ordinary,he]

end
end CollatzVisits.Critical.Edge.Synchronous
