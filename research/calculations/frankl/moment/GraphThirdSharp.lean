import GraphThirdBound

/-!
# A refined bound on triple codegrees at full generator size

When Y consists of D−1 peers of p in a generator of size D, only
that generator can contain all of Y. Removing its contribution before
using the pair count improves the incidence threshold.
-/

namespace FranklMoment
open Finset UnionClosed FranklGraph FranklLinear FranklTransversal
noncomputable section
open scoped Classical

variable {n : Type*} [DecidableEq n] {A G : Finset (Finset n)}
    {B Y x : Finset n} {p : n} {k j D : ℕ}

def TripleLimit (G : Finset (Finset n)) (k : ℕ) : Prop :=
  ∀ p, ∀ Q : Finset n, Q.card = 2 → p ∉ Q → (below G p Q).card ≤ k

lemma total_moment (h : ∀ Q ∈ powersetCard 2 Y, (below G p Q).card ≤ k)
    (width : ∀ z ∈ col G p, (Y ∩ z).card ≤ j) :
    (∑ z ∈ col G p, (2:ℕ)^(Y ∩ z).card) * j.choose 2 ≤
      (col G p).card * (2*j.choose 2) + (2^j-2)*(Y.card.choose 2*k) := by
  have count := sum_le_sum h
  rw [←pair_count,sum_const,nsmul_eq_mul,card_powersetCard] at count
  rw [sum_mul]
  refine le_trans (sum_le_sum fun z hz => pair_upper (width z hz)) ?_
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,←mul_sum]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ count) _

lemma TripleLimit.small (h : TripleLimit G k) (py : p ∉ Y)
    (bound : (2^Y.card-2)*k ≤ (Y.card-1)*(col G p).card) :
    (∑ z ∈ col G p, (2:ℕ)^(Y ∩ z).card) ≤ (Y.card+1)*(col G p).card := by
  by_cases hi : 2 ≤ Y.card
  · have ne : 0 < Y.card.choose 2 := Nat.choose_pos hi
    apply le_of_mul_le_mul_right _ ne
    have small (Q) (hq : Q ∈ powersetCard 2 Y) :
        (below G p Q).card ≤ k :=
      h p Q (mem_powersetCard.mp hq).2 (fun hq' => py ((mem_powersetCard.mp hq).1 hq'))
    refine (total_moment small (j:=Y.card) (fun _ _ => card_le_card inter_subset_left)).trans ?_
    rw [show Y.card+1=2+(Y.card-1) by omega]
    nlinarith only [Nat.mul_le_mul_right (Y.card.choose 2) bound]
  have e : 2^Y.card ≤ Y.card+1 := by
    rcases (show Y.card=0 ∨ Y.card=1 by omega) with e|e <;> rw [e] <;> decide
  have le (z : Finset n) (_ : z ∈ col G p) : (2:ℕ)^(Y ∩ z).card ≤ Y.card+1 :=
    (Nat.pow_le_pow_right (by decide) (card_le_card inter_subset_left)).trans e
  simpa [mul_comm] using sum_le_sum le

lemma full_inter (small : ∀ z ∈ G, z.card ≤ D) (gx : x ∈ G) (px : p ∈ x)
    (sub : Y ⊆ x.erase p) (eq : Y.card+1=D) :
    ∀ z ∈ col (G.erase x) p, (Y ∩ z).card ≤ Y.card-1 := by
  intro z hz
  obtain ⟨hz,pz⟩ := mem_filter.mp hz
  obtain ⟨ne,gz⟩ := mem_erase.mp hz
  have py : p ∉ Y := fun h => notMem_erase _ _ (sub h)
  have ex : insert p Y = x := eq_of_subset_of_card_le
    (insert_subset px (sub.trans (erase_subset _ _))) (by rw [card_insert_of_notMem py,eq];exact small _ gx)
  have ss : Y ∩ z ⊂ Y := by
    refine ⟨inter_subset_left,fun le => ne ?_⟩
    have yz : Y ⊆ z := le.trans inter_subset_right
    exact (eq_of_subset_of_card_le (insert_subset pz yz)
      (by rw [card_insert_of_notMem py,eq];exact small _ gz)).symm.trans ex
  exact Nat.le_sub_one_of_lt (card_lt_card ss)

def Sharp (j k r : ℕ) : Prop :=
  (2^j-2)*(j-1).choose 2 + (2^(j-1)-2)*(j.choose 2*(k-1)) ≤
    (j-1)*r*(j-1).choose 2

lemma TripleLimit.full (h : TripleLimit G k)
    (small : ∀ z ∈ G, z.card ≤ D) (gx : x ∈ G) (px : p ∈ x)
    (sub : Y ⊆ x.erase p) (eq : Y.card+1=D) (large : 3 ≤ Y.card)
    (bound : Sharp Y.card k (col G p).card) :
    (∑ z ∈ col G p, (2:ℕ)^(Y ∩ z).card) ≤ (Y.card+1)*(col G p).card := by
  have xp : x ∈ col G p := mem_filter.mpr ⟨gx,px⟩
  have py : p ∉ Y := fun u => notMem_erase _ _ (sub u)
  have cut (Q) (hq : Q ∈ powersetCard 2 Y) : (below (G.erase x) p Q).card ≤ k-1 := by
    obtain ⟨qy,hc⟩ := mem_powersetCard.mp hq
    have cap := h p _ hc (fun pq => py (qy pq))
    have qx : x ∈ below G p Q :=
      mem_filter.mpr ⟨xp,qy.trans (sub.trans (erase_subset _ _))⟩
    have e : below (G.erase x) p Q = (below G p Q).erase x := by
      ext z
      simp [below,col,and_assoc]
    rw [e,card_erase_of_mem qx]
    omega
  have edge : col (G.erase x) p = (col G p).erase x := by ext z; simp [col,and_assoc]
  have avail := total_moment cut (full_inter small gx px sub eq)
  rw [edge] at avail
  have eh := card_erase_add_one xp
  have ep : 2 ≤ (2:ℕ)^Y.card := le_trans (by decide : 2 ≤ (2:ℕ)^2)
    (Nat.pow_le_pow_right (by decide) (by omega))
  have ne : 0 < (Y.card-1).choose 2 := Nat.choose_pos (by omega)
  have code : Y ∩ x = Y := inter_eq_left.mpr (sub.trans (erase_subset _ _))
  apply le_of_mul_le_mul_right _ ne
  rw [←add_sum_erase _ _ xp,code]
  unfold Sharp at bound
  have rem : 2^Y.card = (2^Y.card-2)+(2:ℕ) := (Nat.sub_add_cancel ep).symm
  have add : Y.card+1=(Y.card-1)+2 := by omega
  rw [add,rem]
  nlinarith only [avail,bound,congrArg (fun r => r*(2*(Y.card-1).choose 2)) eh]

theorem sharp_half [Nonempty n] (ha : A ≠ {∅}) (uc : IsUnionClosed A)
    (gen : Generates A G) (small : ∀ x ∈ G, x.card ≤ D) (hd : 4 ≤ D)
    (h : TripleLimit G k)
    (high : ∀ p ∈ Active A,
      ((2^(D-2)-2)*k ≤ (D-3)*(col G p).card) ∧ Sharp (D-1) k (col G p).card) :
    ∃ i : n, (1 / 2 : ℚ) * #A ≤ #{x ∈ A | i ∈ x} := by
  apply uniform_half ha uc gen
  intro x gx p px Y sub
  obtain ⟨lo,hi⟩ := high p (mem_biUnion.mpr ⟨x,gen.1 gx,px⟩)
  have le := card_le_card sub
  rw [card_erase_of_mem px] at le
  have xb := small _ gx
  by_cases big : Y.card + 1 = D
  · apply h.full small gx px sub big (by omega)
    rwa [show Y.card=D-1 by omega]
  apply h.small (fun py => notMem_erase _ _ (sub py))
  by_cases lt : 2 ≤ Y.card
  · apply scaled_triple lt (show Y.card ≤ D-2 by omega)
    rw [Nat.sub_sub]
    exact lo
  rcases (show Y.card = 0 ∨ Y.card = 1 by omega) with e|e <;> simp [e]

theorem nine_five_half [Nonempty n] (ha : A ≠ {∅}) (uc : IsUnionClosed A)
    (gen : Generates A G) (small : ∀ x ∈ G, x.card ≤ 5)
    (h : TripleLimit G 2) (high : ∀ p ∈ Active A, 9 ≤ (col G p).card) :
    ∃ i : n, (1 / 2 : ℚ) * #A ≤ #{x ∈ A | i ∈ x} := by
  apply sharp_half ha uc gen small (by decide) h
  intro p hp
  have lo := high p hp
  norm_num [Sharp,Nat.choose]
  omega

end
end FranklMoment
#print axioms FranklMoment.sharp_half
#print axioms FranklMoment.nine_five_half
