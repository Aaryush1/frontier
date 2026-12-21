import PassageRare
import PassageDiameter
/-!
# A sharp window threshold for equality of first-entry times

Upper bounds also apply to marked times, arbitrary barriers A⊆[0,M],
and endpoint-dependent lists chosen separately for every endpoint.
-/
open Finset Real CollatzConjecture
namespace CollatzVisits.Passage
noncomputable section
open scoped Classical

def either (N M H B : ℕ) := (range N).filter (fun x =>
  separated T M H B x ∨ separated collatzStep M H B x)

def selected_window (F : ℕ → ℕ) (A : Set ℕ) (W : Targets) (N H : ℕ) :=
  (range N).filter (fun x => ∃ i ∈ Ico x (x+H), ∃ t, first F A i t ∧ t ∈ W (F^[t] i))

variable {F : ℕ → ℕ} {A : Set ℕ} {N M H B s m p x : ℕ} {W : Targets}

lemma separated_rare (hf : clock F p) (hn : x < N) (hs : separated F M H B x) :
    x ∈ rare N M s H := by
  by_contra he
  obtain ⟨u,hu,v,hv,t,ht,h⟩ := hs
  have h₁ := outside_label (entry_label _ (le_rfl : Set.Iic M ⊆ Set.Iic M)) hf hn he hu hv
  have h₂ := h₁.symm.trans (entry_eq ht)
  have h₃ : F^[t] v ≤ M := (entry_iff.mp h₂).1.1
  exact not_lt_of_ge h₃ (h _ (by omega))

lemma either_le (N M H s B : ℕ) : either N M H B ⊆ rare N M s H := by
  intro x hx
  obtain ⟨hx,hs⟩ := mem_filter.mp hx
  rcases hs with h|h
  · exact separated_rare (p:=3) (Or.inl ⟨rfl,rfl⟩) (mem_range.mp hx) h
  exact separated_rare (p:=6) (Or.inr ⟨rfl,rfl⟩) (mem_range.mp hx) h

lemma both_le (N M H B : ℕ) : spread N M H B ⊆ either N M H B := by
  intro x hx
  obtain ⟨hx,h⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨hx,Or.inl h.1⟩

theorem width_upper : ∃ C : ℝ, 1 ≤ C ∧
    ∀ {N M H m s : ℕ}, 2^(2*s)*(M+1) ≤ N → 0 < m → 0 < H → H ≤ 2^m → ∀ B : ℕ,
    √((s:ℝ)+1) * (either N M H B).card ≤ C*m*N := by
  obtain ⟨C,hC,hb⟩ := rare_small
  exact ⟨C,hC,fun hn hm hh hu B =>
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card (either_le _ _ _ _ B)))
      (sqrt_nonneg _)).trans (hb hn hm hh hu)⟩

lemma window_le (hf : clock F p) (ha : A ⊆ Set.Iic M) (s : ℕ) :
    selected_window F A W N H ⊆ selected F A W N ∪ rare N M s H := by
  intro x hx
  obtain ⟨hx,i,hi,h⟩ := mem_filter.mp hx
  by_cases he : x ∈ rare N M s H
  · exact mem_union.mpr (Or.inr he)
  have hx' : x ∈ Ico x (x+H) := mem_Ico.mpr ⟨le_rfl,by have := mem_Ico.mp hi;omega⟩
  have hu := outside_label (entry_label F ha) hf (mem_range.mp hx) he hx' hi
  refine mem_union.mpr (Or.inl (mem_filter.mpr ⟨hx,chosen_iff.mp ?_⟩))
  rw [hu]
  exact chosen_iff.mpr h

theorem window_anti : ∃ C : ℝ, 1 ≤ C ∧
    ∀ {F : ℕ → ℕ} {p M s N K H m : ℕ} {A : Set ℕ} {W : Targets},
    clock F p → A ⊆ Set.Iic M → 2^(2*s)*(M+1) ≤ N → 0 < K → (∀ y, (W y).card ≤ K) →
    0 < m → 0 < H → H ≤ 2^m →
    √((s:ℝ)+1) * (selected_window F A W N H).card ≤ C*(K+(m:ℝ))*N := by
  obtain ⟨C,hC,hb⟩ := rare_small
  obtain ⟨D,hD,hd⟩ := natural_anti
  refine ⟨max C D,by linarith [le_max_left C D],
    fun {F} {p M s N K H m} {A} {W} hf ha hn hk hw hm hh hu => ?_⟩
  have he := (card_le_card (window_le (N:=N) (W:=W) (H:=H) hf ha s)).trans (card_union_le _ _)
  apply (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr he) (sqrt_nonneg _)).trans
  rw [Nat.cast_add,mul_add,mul_add (max C D),add_mul]
  exact add_le_add
    ((hd hf ha hn hk hw).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right C D) (by positivity)) (by positivity)))
    ((hb hn hm hh hu).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left C D) (by positivity)) (by positivity)))

end
end CollatzVisits.Passage
