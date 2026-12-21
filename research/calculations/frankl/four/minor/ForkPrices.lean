import minor.DisjointPrices
import minor.ForkCosts

/-!
# Prices for three petals with one shared point

The only doubled code is {0}. If a block also meets the disjoint petal,
an unchargeable mixed code compensates for this extra cost. If a block
is contained in the other two petals, a lower uniform price suffices
unless it is the singleton {0}. A subordinate at 0 must be dominated by
the pivot, hence must be among the senders.
-/

namespace FranklFour.High
open Finset
open scoped Classical
noncomputable section
open Minor

namespace Fork

variable {T Q U : Cell} {h : Point → Option Point}

lemma general (T Q : Cell) :
    (∑ R ∈ codes T Q, cost R) ≤ (codes T Q).card * (9/25:ℚ)+7/25 := by
  exact budget_one _ _ _ (by norm_num) (by norm_num) fun _ hr hn =>
    (away (mem_codes.mp hr).2.1 hn).1

lemma isolated (T : Cell) (h0 : 0 ∉ T) :
    (∑ R ∈ codes T ∅, cost R) ≤ (codes T ∅).card * (9/25:ℚ) := by
  rw [← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun R hr => (away (mem_codes.mp hr).2.1 ?_).1
  rintro rfl
  exact h0 ((mem_codes.mp hr).1 (mem_singleton_self _))

lemma both (T : Cell) (h0 : 0 ∈ T) (hn : ¬Disjoint T lone) :
    (∑ R ∈ codes T ∅, cost R) ≤ (codes T ∅).card * (9/25:ℚ) := by
  obtain ⟨a,ha,hb⟩ := not_disjoint_iff.mp hn
  have hm : ({0,a}:Cell) ∈ codes T ∅ := mem_codes.mpr
    ⟨insert_subset h0 (singleton_subset_iff.mpr ha),insert_nonempty _ _,empty_subset _⟩
  have hh := budget_one ((codes T ∅).erase {0,a}) (9/25) (7/25)
    (by norm_num) (by norm_num) fun _ hr hn =>
      (away (mem_codes.mp (mem_of_mem_erase hr)).2.1 hn).1
  rw [←add_sum_erase _ _ hm,mixed hb,zero_add]
  have he : (((codes T ∅).erase {0,a}).card:ℚ) + 1 = (codes T ∅).card := by
    exact_mod_cast card_erase_add_one hm
  linarith only [hh,he]

lemma sides (T : Cell) (hd : Disjoint T lone) :
    (∑ R ∈ codes T ∅, cost R) ≤ (codes T ∅).card * (8/25:ℚ)+8/25 := by
  refine budget_one _ _ _ (by norm_num) (by norm_num) fun R hr hn => ?_
  obtain ⟨hs,hR,_⟩ := mem_codes.mp hr
  exact (away hR hn).2 (Disjoint.mono_left hs hd)

lemma fork_bound (hm : Marked star U h) (ht : T.card ≤ 3) (hu : (T ∩ U).card ≤ 1)
    (hq : Q ⊆ T) (hs : ∀ x ∈ T ∩ U, h x = none → x ∈ Q) :
    (∑ R ∈ codes T Q, cost R) ≤ highCap (T.card+1) (Q.card+1) (T ∩ U).card (Q ∩ U).card := by
  have hb := budget ht (card_le_card hq) hu (card_le_card inter_subset_left)
    (r:=(Q ∩ U).card) (card_le_card inter_subset_left)
    (card_le_card (inter_subset_inter hq Subset.rfl))
  rw [← card_codes hq] at hb
  by_cases hn : Q.Nonempty
  · exact (general _ _).trans (hb.2.1 (card_pos.mpr hn))
  obtain rfl := not_nonempty_iff_eq_empty.mp hn
  by_cases h0 : 0 ∈ T
  · by_cases hd : Disjoint T lone
    · have hi : T.card = 1 → (T ∩ U).card = 0 := by
        intro he
        have hT : T = {0} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr h0)
          (by rw [he,card_singleton])).symm
        have hU : 0 ∉ U := fun hU => notMem_empty _ (hs _ (mem_inter.mpr ⟨h0,hU⟩)
          (inherited hm hU))
        simp [hT,hU]
      exact (sides T hd).trans ((hb.2.2 hi).resolve_right (card_pos.mpr ⟨_,h0⟩).ne')
    exact (both T h0 hd).trans hb.1
  exact (isolated T h0).trans hb.1

end Fork

theorem fork_eight (U : Cell) (h : Point → Option Point)
    (hm : Marked {{1,2,3},{0,4,5},{0,6,7}} U h) :
    ∃ W, Prices {{1,2,3},{0,4,5},{0,6,7}} U h W := by
  refine ⟨fun _ => Fork.w,?_,fun _ => Fork.amount.le,fun _ _ => Fork.amount,?_⟩
  · intro s e _
    unfold Fork.w
    split <;> norm_num
  intro y T Q _ _ ht hu hq _ hs
  exact Fork.fork_bound hm ht hu hq hs

end
end FranklFour.High
