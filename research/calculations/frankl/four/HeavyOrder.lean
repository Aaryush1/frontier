import QuarticDef

/-!
# Monotonicity and projections of a charge block

For a heavy sender, shrinking a block to the coordinates seen by its
selected supports can only decrease the charge budget, as long as all
senders are retained.
-/
namespace FranklFour.High
open Finset UnionClosed FranklGraph FranklTransversal
noncomputable section
open scoped Classical

private lemma sub_step (a b : ℕ) (lo : 2 ≤ a) (le : a ≤ b) (hi : b < 4) :
    subCap (b+1) a ≤ subCap b a + 1 := by
  have h : a = 2 ∨ a = 3 := by omega
  rcases h with rfl|rfl
  · have z : b = 2 ∨ b = 3 := by omega
    rcases z with rfl|rfl <;> decide
  have z : b = 3 := by omega
  subst b
  decide

private lemma sub_more {a b c : ℕ} (lo : 2 ≤ a) (le : a ≤ b)
    (bc : b ≤ c) (hi : c ≤ 4) :
    subCap c a + b ≤ subCap b a + c := by
  induction c, bc using Nat.le_induction with
  | base => omega
  | succ c bc ih =>
    specialize ih (by omega)
    have := sub_step a c lo (by omega) (by omega)
    omega

lemma cap_mono {b c a d f r : ℕ} (lo : 1 ≤ a) (le : a ≤ b)
    (bc : b ≤ c) (hi : c ≤ 4) (rate : b + f ≤ c + d)
    (ra : r < a) (hr : r ≤ 1) :
    highCap b a d r ≤ highCap c a f r := by
  have cb : (b : ℚ) ≤ c := by exact_mod_cast bc
  have fd : (b : ℚ) + f ≤ c + (d : ℚ) := by exact_mod_cast rate
  unfold highCap
  by_cases a1 : a = 1
  · rw [if_pos a1, if_pos a1]
    linarith
  rw [if_neg a1,if_neg a1]
  have ar : (r : ℚ) < a := by exact_mod_cast ra
  apply div_le_div_of_nonneg_right _ (sub_nonneg.mpr ar.le)
  have sc : (subCap c a : ℚ) + b ≤ subCap b a + (c : ℚ) := by
    exact_mod_cast sub_more (by omega : 2 ≤ a) le bc hi
  have hr' : r = 0 ∨ r = 1 := by omega
  rcases hr' with rfl|rfl <;> push_cast <;> linarith

lemma cap_nonneg {b a d r : ℕ} (lo : 1 ≤ a) (le : a ≤ b)
    (hi : b ≤ 4) (hd : d ≤ 1) (db : d < b)
    (ra : r < a) (hr : r ≤ 1) : 0 ≤ highCap b a d r := by
  by_cases h : a = 1
  · subst a
    rw [highCap,if_pos rfl]
    have : (d : ℚ) + 1 ≤ b := by exact_mod_cast db
    linarith [Nat.cast_nonneg (α := ℚ) d]
  refine le_trans ?_ (cap_mono lo le_rfl le hi (by omega : a + d ≤ b + 1) ra hr)
  have a2 : 2 ≤ a := by omega
  have e : subCap a a = 1 := by
    unfold subCap
    split_ifs <;> first | omega | simp
  rw [highCap,if_neg h,e]
  apply div_nonneg
  · have sc : (2 : ℚ) ≤ a := by exact_mod_cast a2
    have sr : (r : ℚ) ≤ 1 := by exact_mod_cast hr
    push_cast
    linarith
  have : (r : ℚ) < a := by exact_mod_cast ra
  linarith

variable {n : Type*} [DecidableEq n] {A G : Finset (Finset n)}
    {P s t B : Finset n} {h : n → n} {p q : n}

/-- At most one subordinate can be lost in any one block. -/
lemma subordinates (cfg : Setup A G P h) (ht : t ∈ A) (hb : B ∈ Blocks A t) :
    (B \ P).card ≤ 1 := by
  obtain ⟨a,ha⟩ := group_nonempty hb
  obtain ⟨_,e,eq,_⟩ := group_data ha
  obtain ⟨x,gx,px,xt⟩ := cfg.gen.2 _ ht _ e.2.2.1
  have bx : B ⊆ x := by
    rw [← eq]
    exact fun _ m ↦ requires cfg.uc m (cfg.gen.1 gx) xt px
  have tr := cfg.triple x (cfg.gen.1 gx) ⟨_,px⟩
  have sm := cfg.small x gx
  have count := card_sdiff_add_card_inter x P
  exact (card_le_card (sdiff_subset_sdiff bx Subset.rfl)).trans (by omega)

lemma sender_block (mem : p ∈ senders A t B) :
    Lost A t p = B ∧ p ∈ B ∧ (Inputs A p t).Nonempty := by
  obtain ⟨a,ha,rfl⟩ := mem_image.mp mem
  obtain ⟨hs,e,eq,_,pa⟩ := group_data ha
  exact ⟨eq,pa,a.2,mem_filter.mpr ⟨hs,e⟩⟩

lemma others_missed (uc : IsUnionClosed A) (mem : p ∈ senders A t B)
    (ms : s ∈ Inputs A p t) (hq : q ∈ senders A t B) : q ∉ s := by
  obtain ⟨ha,eq⟩ := mem_filter.mp ms
  exact fun qs ↦ eq.1.1 (requires uc (show p ∈ Lost A t q by
    rw [(sender_block hq).1]
    exact (sender_block mem).2.1) ha eq.2.1 qs)

end
end FranklFour.High
