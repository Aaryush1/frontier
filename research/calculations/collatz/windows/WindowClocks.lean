import WindowWarm
import TwinClocks
/-!
# From joint meetings to distinct physical endpoints

For either clock, the number of distinct physical endpoints at step n
is bounded above by the joint population at shortcut step ⌊n/2⌋.
For large enough starts, the joint population at shortcut step n+1
is a lower bound.
-/
open Finset CollatzConjecture
namespace CollatzVisits.Windows
noncomputable section

def actual (f : ℕ → ℕ) (n x H : ℕ) :=
  ((range H).image (fun j => f^[n] (x+j))).card

lemma compare {α β : Type*} [DecidableEq α] [DecidableEq β] (f : ℕ → α) (g : ℕ → β)
    (H : ℕ) (h : ∀ i < H, ∀ j < H, i ≤ j → g i = g j → f i = f j) :
    ((range H).image f).card ≤ ((range H).image g).card := by
  choose! r hr he using fun y (hy : y ∈ (range H).image f) => mem_image.mp hy
  refine card_le_card_of_injOn (fun y => g (r y))
    (fun _ hy => mem_image_of_mem _ (hr _ hy)) ?_
  intro x hx y hy hh
  have ha := mem_range.mp (hr _ hx)
  have hb := mem_range.mp (hr _ hy)
  rw [← he _ hx,← he _ hy]
  rcases le_total (r x) (r y) with hxy | hyx
  · exact h _ ha _ hb hxy hh
  exact (h _ hb _ ha hyx (Eq.symm hh)).symm

lemma population_window (n x H : ℕ) :
    population n x (window H) =
      ((range H).image (fun j => (odds n (x+j), T^[n] (x+j)))).card := by
  simp [population,window,image_image,Function.comp_def,record,value]

variable {f : ℕ → ℕ} {x H n : ℕ}

lemma actual_le (hf : f = T ∨ f = collatzStep) (n x H : ℕ) :
    actual f n x H ≤ population (n/2) x (window H) := by
  rw [actual,population_window]
  apply compare
  intro i _ j _ _ h
  have h' : Twins.joint (n/2) (x+i) (x+j) :=
    ⟨congrArg Prod.snd h,congrArg Prod.fst h⟩
  rcases hf with rfl | rfl
  · exact Twins.preserve h'.1 (by omega)
  exact h'.to_ordinary (by omega)

lemma le_actual (hf : f = T ∨ f = collatzStep) (hx : H + 2^(n+1) ≤ x) :
    population (n+1) x (window H) ≤ actual f n x H := by
  rw [actual,population_window]
  apply compare
  intro i _ j hj hij h
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [← Nat.add_assoc] at h ⊢
  have h' : Twins.joint (n+1) (x+i) (x+i+k) := by
    rcases hf with rfl | rfl
    · rw [pow_succ] at hx
      exact (Twins.joint_of_shortcut (by omega) h).advance (by omega)
    exact Twins.joint_of_ordinary (by omega) h
  exact Prod.ext h'.2 h'.1

end
end CollatzVisits.Windows
