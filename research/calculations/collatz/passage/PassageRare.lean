import WindowOutcomes
import PassageBounds
/-!
# A common exceptional set for all admissible entry labels

The same small set controls both clocks, every target set up to M and
every valid label. Outside it the label is constant throughout the window.
-/
open Finset Real CollatzConjecture
namespace CollatzVisits.Passage
noncomputable section
open scoped Classical

def unresolved (F : ℕ → ℕ) (N s H : ℕ) :=
  (range N).filter (fun x => 1 < Windows.actual F s x H)

def rare (N M s H : ℕ) :=
  (range (2^s*(M+1)) ∪ unresolved T N s H) ∪ unresolved collatzStep N s H

variable {M N x u v H s m : ℕ} {F : ℕ → ℕ} {p : ℕ}

lemma unresolved_eq (F : ℕ → ℕ) (N s H : ℕ) :
    ((unresolved F N s H).card:ℝ) = Windows.sample Windows.multiple F s 0 1 H N := by
  rw [show ((unresolved F N s H).card:ℝ) = ∑ _ ∈ unresolved F N s H, (1:ℝ) by simp,
      unresolved,sum_filter]
  simp [Windows.sample,Windows.multiple]

lemma rare_le (N M s H : ℕ) : ((rare N M s H).card:ℝ) ≤
    ↑(2^s*(M+1):ℕ) + Windows.sample Windows.multiple T s 0 1 H N +
       Windows.sample Windows.multiple collatzStep s 0 1 H N := by
  rw [←unresolved_eq,←unresolved_eq]
  have h := (card_union_le (range (2^s*(M+1)) ∪ unresolved T N s H)
    (unresolved collatzStep N s H)).trans (Nat.add_le_add_right (card_union_le _ _) _)
  rw [card_range] at h
  exact_mod_cast h

lemma outside_meet (hf : F = T ∨ F = collatzStep) (hn : x < N)
    (he : x ∉ rare N M s H) (hu : u ∈ Ico x (x+H)) (hv : v ∈ Ico x (x+H)) :
    2^s*(M+1) ≤ x ∧ F^[s] u = F^[s] v := by
  simp only [rare,mem_union,unresolved,mem_filter,mem_range,hn,true_and,not_or,not_lt] at he
  have hc : Windows.actual F s x H ≤ 1 := by
    rcases hf with rfl|rfl
    · exact he.1.2
    exact he.2
  have hm (y : ℕ) (hy : y ∈ Ico x (x+H)) : F^[s] y ∈ (range H).image (fun j => F^[s] (x+j)) := by
    obtain ⟨hl,hu⟩ := mem_Ico.mp hy
    exact mem_image.mpr ⟨y-x,mem_range.mpr (by omega),by rw [Nat.add_sub_of_le hl]⟩
  exact ⟨he.1.1,card_le_one.mp hc _ (hm u hu) _ (hm v hv)⟩

theorem outside_label {α : Type*} {l : ℕ → α} {S : α → α} (hl : Label F M S l)
    (hf : clock F p) (hn : x < N) (he : x ∉ rare N M s H)
    (hu : u ∈ Ico x (x+H)) (hv : v ∈ Ico x (x+H)) : l u = l v := by
  obtain ⟨hx,h⟩ := outside_meet hf.kind hn he hu hv
  exact hl.merge hf (hx.trans (mem_Ico.mp hu).1) (hx.trans (mem_Ico.mp hv).1) h

theorem rare_small : ∃ C : ℝ, 1 ≤ C ∧
    ∀ {N M s H m : ℕ}, 2^(2*s)*(M+1) ≤ N → 0 < m → 0 < H → H ≤ 2^m →
    √((s:ℝ)+1) * (rare N M s H).card ≤ C*m*N := by
  obtain ⟨D,hD,hb⟩ := Windows.actual_upper
  refine ⟨4*D+1,by linarith,fun {N M s H m} hn hm hh hH => ?_⟩
  have h₁ := (hb T (Or.inl rfl) s 0 1 H N m (by decide) hm hh hH).1
  have h₂ := (hb collatzStep (Or.inr rfl) s 0 1 H N m (by decide) hm hh hH).1
  have h₃ := prefix_barrier hn
  have h₄ : (2:ℝ)^(s/2) ≤ N := by
    exact_mod_cast ((Nat.pow_le_pow_right (by decide : 0 < 2)
      (by omega : s/2 ≤ 2*s)).trans (barrier hn).2)
  have hp : 0 ≤ D := by linarith
  have h₅ := mul_le_mul_of_nonneg_left h₄ (by positivity : 0 ≤ D*m)
  have h₆ := le_mul_of_one_le_left (Nat.cast_nonneg (α:=ℝ) N)
    (show (1:ℝ) ≤ m by exact_mod_cast hm)
  apply (mul_le_mul_of_nonneg_left (rare_le N M s H) (sqrt_nonneg _)).trans
  linarith

end
end CollatzVisits.Passage
