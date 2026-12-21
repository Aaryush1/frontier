import PassageCentral
/-!
# Sharpness of the inverse-square-root anti-concentration scale

At a moderate threshold a single first-passage time can carry a constant
times N/sqrt(s) starts. This matches the earlier upper bound in order.
-/
open Finset CollatzConjecture Real
namespace CollatzVisits.Passage
noncomputable section
open scoped Classical

variable {N M s : ℕ} {F : ℕ → ℕ}

set_option maxRecDepth 4096 in
lemma centre_time (h : Band N M s) (hs : 1024 ≤ s) (hf : F = T ∨ F = collatzStep) :
    ∃ t : ℕ, central N s ⊆ (Ico (t-(27+19*width s)) (t+27+19*width s+1)).biUnion
      (fun u => batch F (Set.Iic M) u N) := by
  obtain ⟨x,hx⟩ := central_point h
  obtain ⟨u,hu⟩ := locate h hx.1 hx.2.1 (width_le hs) hx.2.2
  have hex : ∃ t, first F (Set.Iic M) x t := by
    rcases hf with rfl|rfl
    · exact ⟨u,hu.reach⟩
    exact ⟨_,first_ordinary hu.reach⟩
  obtain ⟨t,ht⟩ := hex
  refine ⟨t,?_⟩
  intro y hy
  rw [central,mem_filter] at hy
  have hz := hy.2
  obtain ⟨v,hv,h₁,h₂⟩ := middle_compare h (width_le hs) hx hz hf ht
  exact mem_biUnion.mpr ⟨v,mem_Ico.mpr ⟨by omega,by omega⟩,mem_filter.mpr ⟨hy.1,hv⟩⟩

theorem first_time_lower (h : Band N M s) (hs : 1024 ≤ s) (hf : F = T ∨ F = collatzStep) :
    ∃ t, N ≤ 2652 * (Nat.sqrt s+1) * (batch F (Set.Iic M) t N).card := by
  obtain ⟨t,ht⟩ := centre_time h hs hf
  let J := Ico (t-(27+19*width s)) (t+27+19*width s+1)
  let f := fun u => batch F (Set.Iic M) u N
  have hp : J.Nonempty := ⟨t,mem_Ico.mpr ⟨by omega,by omega⟩⟩
  obtain ⟨v,_,hv⟩ := exists_max_image J (fun u => (f u).card) hp
  have hc : (central N s).card ≤ J.card * (f v).card := by
    apply (card_le_card ht).trans
    apply (card_biUnion_le).trans
    exact (sum_le_sum (fun u hu => hv u hu)).trans (by simp)
  have hj : 4*J.card ≤ 2652 * (Nat.sqrt s+1) := by
    rw [show J.card = (t+27+19*width s+1)-(t-(27+19*width s)) from Nat.card_Ico ..]
    unfold width
    omega
  refine ⟨v,(central_size h).trans ((Nat.mul_le_mul_left 4 hc).trans ?_)⟩
  rw [←mul_assoc]
  exact Nat.mul_le_mul_right _ hj

theorem first_time_scale : ∃ C : ℝ, 1 ≤ C ∧
    ∀ {F : ℕ → ℕ} {p M s N : ℕ}, clock F p → Band N M s → 1024 ≤ s →
    (∀ t, √((s:ℝ)+1) * (batch F (Set.Iic M) t N).card ≤ C*N) ∧
    (∃ t, (N:ℝ) ≤ 5304 * √((s:ℝ)+1) * (batch F (Set.Iic M) t N).card) := by
  obtain ⟨C,hC,hb⟩ := first_time_anti
  refine ⟨C,hC,fun {F} {p M s N} hf h hs => ⟨hb hf le_rfl h.low,?_⟩⟩
  obtain ⟨t,ht⟩ := first_time_lower h hs hf.kind
  have he : (Nat.sqrt s:ℝ) ≤ √((s:ℝ)+1) :=
    le_sqrt_of_sq_le (by exact_mod_cast (Nat.sqrt_le' s).trans (Nat.le_succ _))
  have h₁ := one_le_sqrt.mpr (by simp : (1:ℝ) ≤ s+1)
  refine ⟨t,(Nat.cast_le.mpr ht).trans ?_⟩
  push_cast
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  linarith

end
end CollatzVisits.Passage
