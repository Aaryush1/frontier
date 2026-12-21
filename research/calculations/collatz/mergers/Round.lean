import Together

/-!
# One more round of m synchronous iterations

An estimate at loss factor 2^(48 Q) propagates to loss factor
2^(48 L) whenever 48 Q ≤ 53 L. This uses 4^L fewer time labels
and a factor 9^L from the contraction weights.
-/
open Finset Real
open scoped Classical
namespace CollatzVisits.Critical.Edge.Synchronous
noncomputable section

def budget (L : ℕ) := 2^(48*L) * localAllowance

def cost (j L : ℕ) := penalty j/6*budget L/(4:ℝ)^(j+1)

def stage (M r L : ℕ) := ∀ m ≤ M, ∀ S : Finset ℕ,
  close m S → distinguished S (r*m) → rate m * S.card ≤ budget L

lemma budget_pos (L : ℕ) : 0 < budget L := mul_pos (by positivity) localAllowance_pos

lemma cost_pos (j L : ℕ) : 0 < cost j L := by
  unfold cost
  have := penalty_pos j
  have := budget_pos L
  positivity

variable {M L Q r m t : ℕ} {S : Finset ℕ}

lemma cost_reduction (h : 48*Q ≤ 53*L) (j : ℕ) : cost (j+L) Q ≤ cost j L := by
  have hh : budget Q ≤ budget L * 36^L := by
    rw [budget,budget,mul_right_comm]
    apply mul_le_mul_of_nonneg_right _ localAllowance_pos.le
    have hs : (2:ℝ)^(48*Q) ≤ 2^(48*L+5*L) := pow_le_pow_right₀ (by norm_num) (by omega)
    apply hs.trans
    rw [pow_add,pow_mul 2 5]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) (by norm_num) _)
      (by positivity)
  rw [cost, cost, penalty, penalty,show j+L+1 = (j+1)+L by omega,pow_add _ (j+1) L,pow_add (4:ℝ) (j+1) L]
  apply le_trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hh
    (by positivity)) (by positivity))
  rw [show (36:ℝ) = 9*4 by norm_num,mul_pow,div_pow (1:ℝ) 9 L]
  field_simp
  simp

lemma packet_stage (prev : stage M r Q) (hm : m ≤ M) (hc : close m S)
    (hp : distinguished S ((r+1)*m)) (ht : t ≤ m) (j b : ℕ) :
    rate m * (packet S t j b).card ≤ cost j Q := by
  let G := packet S t j b
  let U := G.image (T^[t])
  have hg : G ⊆ S := filter_subset _ _
  have ho : ∀ x ∈ G, ∀ y ∈ G, odds t x = odds t y := by
    intro x hx y hy
    have hi := (mem_filter.mp hx).2.1
    have hj := (mem_filter.mp hy).2.1
    omega
  by_cases he : G.Nonempty
  · obtain ⟨u,hu⟩ := he
    have hlag := lag_lt (mem_filter.mp hu).2.2 ht
    have hx : close (m-lag j) U := by
      intro a ha' c hc'
      obtain ⟨y,hy,rfl⟩ := mem_image.mp ha'
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hc'
      obtain ⟨hy',hy1,hy2⟩ := mem_filter.mp hy
      obtain ⟨hz',hz1,_⟩ := mem_filter.mp hz
      exact image_close (hc _ hy' _ hz') ht (by omega) hy2
    have htime : r*(m-lag j)+t ≤ (r+1)*m := by
      rw [Nat.succ_mul]
      exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.sub_le _ _)) ht
    have hu' := prev _ ((Nat.sub_le _ _).trans hm) U hx (hp.after hg ho htime)
    have hu'' : U.card = G.card :=
      card_image_of_injOn (hp.earlier hg ho (show t ≤ (r+1)*m by omega))
    rw [hu''] at hu'
    rw [cost,le_div_iff₀ (by positivity),mul_right_comm]
    apply (mul_le_mul_of_nonneg_right (local_lag hlag.le) (Nat.cast_nonneg _)).trans
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hu' (by have := penalty_pos j;positivity)
  change rate m * G.card ≤ _
  rw [not_nonempty_iff_eq_empty.mp he,card_empty,Nat.cast_zero,mul_zero]
  exact (cost_pos j Q).le

lemma tray_stage (prev : stage M r Q) (hm : m ≤ M) (hc : close m S)
    (hp : distinguished S ((r+1)*m)) (j i : ℕ) (hi : i ≤ m) :
    rate m * (trays S m j i).card ≤ 36*cost j Q := by
  have hh (b : ℕ) : rate m * (pair S m j i b).card ≤ 2*cost j Q := by
    have h := (Nat.cast_le (α:=ℝ)).mpr (card_union_le (packet S i j b) (packet S (m-i) j b))
    rw [Nat.cast_add] at h
    apply (mul_le_mul_of_nonneg_left h (rate_pos m).le).trans
    linarith [packet_stage prev hm hc hp hi j b,
      packet_stage prev hm hc hp (Nat.sub_le m i) j b]
  have hu : ((trays S m j i).card:ℝ) ≤ ∑ b ∈ range 18, ((pair S m j i b).card:ℝ) := by
    rw [←Nat.cast_sum]
    exact_mod_cast card_biUnion_le
  apply (mul_le_mul_of_nonneg_left hu (rate_pos m).le).trans
  rw [mul_sum]
  apply (sum_le_sum (fun b _ ↦ hh b)).trans
  rw [sum_const,card_range,nsmul_eq_mul]
  push_cast
  linarith

lemma level_stage (prev : stage M r Q) (h : 48*Q ≤ 53*L)
    (hm : m ≤ M) (hc : close m S) (hp : distinguished S ((r+1)*m)) (j : ℕ) :
    rate m * (sectionAt S m L j).card ≤ 6 * (penalty j*budget L) := by
  have hu : ((sectionAt S m L j).card:ℝ) ≤
      ∑ i ∈ range (extent m j), ((trays S m (j+L) i).card:ℝ) := by
    rw [←Nat.cast_sum]
    exact_mod_cast card_biUnion_le
  have h0 : extent m j ≤ m+1 := min_le_left _ _
  have h1 : (extent m j:ℝ) ≤ 4^(j+1) := by
    exact_mod_cast (min_le_right _ _ : extent m j ≤ 4^(j+1))
  apply (mul_le_mul_of_nonneg_left hu (rate_pos m).le).trans
  rw [mul_sum]
  apply (sum_le_sum (fun i hi ↦ tray_stage prev hm hc hp (j+L) i
    (Nat.le_of_lt_succ (lt_of_lt_of_le (mem_range.mp hi) h0)))).trans
  rw [sum_const,card_range,nsmul_eq_mul]
  apply (mul_le_mul h1 (mul_le_mul_of_nonneg_left (cost_reduction h j) (by norm_num))
    (mul_nonneg (by norm_num) (cost_pos _ _).le) (by positivity)).trans
  rw [cost]
  field_simp
  ring_nf
  exact le_rfl

lemma failures_stage (prev : stage M r Q) (h : 48*Q ≤ 53*L)
    (hm : m ≤ M) (hc : close m S) (hp : distinguished S ((r+1)*m)) :
    rate m * (failures S m L).card ≤ 3/4*budget L := by
  have hu : ((failures S m L).card:ℝ) ≤ ∑ j ∈ range (m+1), ((sectionAt S m L j).card:ℝ) := by
    rw [←Nat.cast_sum]
    exact_mod_cast card_biUnion_le
  apply (mul_le_mul_of_nonneg_left hu (rate_pos m).le).trans
  rw [mul_sum]
  apply (sum_le_sum (fun j _ ↦ level_stage prev h hm hc hp j)).trans
  rw [←mul_sum,←sum_mul]
  have hh := penalty_sum.1.sum_le_tsum (range (m+1)) (fun i _ ↦ (penalty_pos i).le)
  rw [penalty_sum.2] at hh
  linarith [mul_le_mul_of_nonneg_right hh (budget_pos L).le]

end
end CollatzVisits.Critical.Edge.Synchronous
