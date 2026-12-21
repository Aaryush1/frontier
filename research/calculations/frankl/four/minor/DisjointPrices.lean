import study.Prices

/-!
# Uniform prices for three pairwise disjoint petals

The number of nonempty codes between Q and T controls the total cost.
The slightly stronger estimates below also cover a single overlap.
-/

namespace FranklFour.High
open Finset
open scoped Classical
noncomputable section

namespace Minor
variable {n : Type*} [DecidableEq n] {T Q : Finset n}

def codes (T Q : Finset n) :=
  T.powerset.filter (fun R => R.Nonempty ∧ Q ⊆ R)

def slots (k j : ℕ) := if j=0 then 2^k-1 else 2^(k-j)

lemma mem_codes {R : Finset n} :
    R ∈ codes T Q ↔ R ⊆ T ∧ R.Nonempty ∧ Q ⊆ R := by
  rw [codes,mem_filter,mem_powerset]

lemma card_codes (hq : Q ⊆ T) : (codes T Q).card = slots T.card Q.card := by
  rw [slots]
  split
  · rename_i he
    obtain rfl := card_eq_zero.mp he
    have hs : codes T ∅ = T.powerset.erase ∅ := by
      ext R
      simp only [mem_codes,mem_erase,mem_powerset,empty_subset,and_true,nonempty_iff_ne_empty]
      exact and_comm
    rw [hs,card_erase_of_mem (by simp),card_powerset]
  rename_i hn
  have hh := card_pos.mp (Nat.pos_of_ne_zero hn)
  have hs : codes T Q = Icc Q T := by
    ext R
    rw [mem_codes,mem_Icc]
    exact ⟨fun h => ⟨h.2.2,h.1⟩,fun h => ⟨h.2,hh.mono h.1,h.1⟩⟩
  rw [hs,card_Icc_finset hq]

set_option maxHeartbeats 1200000 in
lemma budget {k j d r : ℕ} (hk : k ≤ 3) (hj : j ≤ k)
    (hd : d ≤ 1) (hd' : d ≤ k) (hr : r ≤ j) (hr' : r ≤ d) :
    (slots k j:ℚ)*(9/25) ≤ highCap (k+1) (j+1) d r ∧
    (0 < j → (slots k j:ℚ)*(9/25)+7/25 ≤ highCap (k+1) (j+1) d r) ∧
    ((k = 1 → d = 0) → (slots k j:ℚ)*(8/25)+8/25 ≤ highCap (k+1) (j+1) d r ∨ k = 0) := by
  interval_cases k <;> interval_cases j <;> interval_cases d <;> interval_cases r <;>
    first | omega | norm_num [slots,highCap,subCap]

end Minor

open Minor

theorem disjoint_three {n : Type*} [DecidableEq n] {S : Finset (Finset n)}
    (hs : S.card = 3) (hd : ∀ e ∈ S, ∀ f ∈ S, e ≠ f → Disjoint e f)
    (U : Finset n) (h : n → Option n) : ∃ W, Prices S U h W := by
  refine ⟨fun _ _ => 1/3,fun _ _ _ => by norm_num,?_,?_,?_⟩
  · intro s
    norm_num [sum_const,hs]
  · intro s _
    norm_num [sum_const,hs]
  intro y T Q _ _ ht hu hq _ _
  have hb := budget ht (card_le_card hq) hu (card_le_card inter_subset_left)
    (r:=(Q ∩ U).card) (card_le_card inter_subset_left)
    (card_le_card (inter_subset_inter hq Subset.rfl))
  apply le_trans _ hb.1
  rw [← card_codes hq,← nsmul_eq_mul,← sum_const]
  unfold load
  refine sum_le_sum fun R hR => ?_
  obtain ⟨a,ha⟩ := (mem_codes.mp hR).2.1
  have hh : (S.filter (fun e => R ⊆ e)).card ≤ 1 := by
    refine card_le_one.mpr ?_
    intro e he f hf
    obtain ⟨he,hRe⟩ := mem_filter.mp he
    obtain ⟨hf,hRf⟩ := mem_filter.mp hf
    exact by_contra fun hne => disjoint_left.mp (hd e he f hf hne) (hRe ha) (hRf ha)
  rw [sum_const,nsmul_eq_mul]
  have hh' : ((S.filter (fun e => R ⊆ e)).card:ℚ) ≤ 1 := by exact_mod_cast hh
  linarith

theorem disjoint_nine (U : Cell) (h : Point → Option Point) :
    ∃ W, Prices {{0,1,2},{3,4,5},{6,7,8}} U h W := by
  refine disjoint_three (by decide) ?_ U h
  intro e he f hf
  simp only [mem_insert,mem_singleton] at he hf
  rcases he with rfl|rfl|rfl <;> rcases hf with rfl|rfl|rfl <;> decide

end
end FranklFour.High
