import PassageMod
import PassagePeriodic
/-!
# The time residue is asymptotically uniform jointly with the entry mark

No conditioning on a rare event is used. Infinite misses have zero weight
in both terms. A family W selects arbitrary residues for each endpoint.
-/
open Finset Real
namespace CollatzVisits.Passage
noncomputable section
open scoped Classical

def observed (F : ℕ → ℕ) (A : Set ℕ) (W : Targets) (m N : ℕ) :=
  (range N).filter (fun x => ∃ t, first F A x t ∧ t%m ∈ W (F^[t] x))

variable {W : Targets} {m K N : ℕ} {C : ℝ} {l : ℕ → Entry}

lemma observed_card (F : ℕ → ℕ) (A : Set ℕ) (W : Targets) (m N : ℕ) :
    ((observed F A W m N).card:ℝ) = ∑ x ∈ range N,observe m W (entry F A x) := by
  rw [show ((observed F A W m N).card:ℝ) = ∑ _ ∈ observed F A W m N, (1:ℝ) by simp,
      observed,sum_filter]
  apply sum_congr rfl
  intro i _
  split
  · rename_i he
    obtain ⟨t,ht,hj⟩ := he
    rw [entry_eq ht,observe,if_pos hj]
  rename_i he
  cases h : entry F A i with
  | none => rfl
  | some z =>
    obtain ⟨t,y⟩ := z
    obtain ⟨ht,rfl⟩ := entry_iff.mp h
    rw [observe,if_neg (fun hj => he ⟨t,ht,hj⟩)]

lemma mean_error (hm : 0 < m) (hw : ∀ y, W y ⊆ range m)
    (h : ∀ r < m, K * |(∑ i ∈ range N,observe m W (l i)) -
      ∑ i ∈ range N,observe m W (shift^[r] (l i))| ≤ C*N) :
    K * |(∑ i ∈ range N,observe m W (l i)) - ∑ i ∈ range N,expected m W (l i)| ≤ C*N := by
  have e : m * ((∑ i ∈ range N,observe m W (l i)) - ∑ i ∈ range N,expected m W (l i)) =
      ∑ r ∈ range m,((∑ i ∈ range N,observe m W (l i)) -
        ∑ i ∈ range N,observe m W (shift^[r] (l i))) := by
    rw [mul_sub,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,sum_comm (s:=range m)]
    simp_rw [observe_avg hm hw]
    rw [←mul_sum]
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (m:ℝ))
  rw [mul_left_comm (m:ℝ),←abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) m),←abs_mul,e,
      abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) m)]
  apply (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by positivity : 0 ≤ (K:ℝ))).trans
  rw [mul_sum]
  exact (sum_le_sum fun r hr => h r (mem_range.mp hr)).trans (by simp)

theorem marked_residues : ∃ C : ℝ, 1 ≤ C ∧
    ∀ {F : ℕ → ℕ} {p M n N m K : ℕ} {A : Set ℕ} {W : Targets},
    clock F p → A ⊆ Set.Iic M → 2^(2*n)*(M+1) ≤ N → 0 < m → 0 < K →
    2^(52*(m*K)) ≤ n → (∀ y, W y ⊆ range m) →
    K * |((observed F A W m N).card:ℝ) -
      ∑ i ∈ range N,expected m W (entry F A i)| ≤ C*N := by
  obtain ⟨C,hC,hb⟩ := period_prefix Entry
  refine ⟨C,hC,fun HF HA HN HM HK HU HW => ?_⟩
  rw [observed_card]
  apply mean_error HM HW
  exact fun r hr => hb (entry_label _ HA) HF (observe_test _ _) (observe_period _ _) HN hr HK HU

end
end CollatzVisits.Passage
