import study.Prices

/-!
# Linear stars with three petals

Give every petal a third on eligible traces. When there are no
additional compulsory senders, count the possible nonempty codes by
their incidence with the petals.
-/

namespace FranklFour.High.LinearStar
open Finset
open scoped Classical
noncomputable section

variable {n : Type*} [DecidableEq n] {S : Finset (Finset n)}
  {T U y e R : Finset n} {h : n → Option n} {u : n}

structure Triple (S : Finset (Finset n)) : Prop where
  size : S.card = 3
  pair : ∀ e ∈ S, ∀ f ∈ S, e ≠ f → (e ∩ f).card ≤ 1
  miss : ∀ x, ∃ e ∈ S, x ∉ e

def uniform (S : Finset (Finset n)) (U : Finset n) (h : n → Option n)
    (s _ : Finset n) : ℚ := if Eligible S U h s then 1/3 else 0

def validCodes (S : Finset (Finset n)) (U : Finset n) (h : n → Option n)
    (y T e : Finset n) :=
  (T ∩ e).powerset.filter fun R ↦ R.Nonempty ∧ Eligible S U h (y \ R)

lemma valid_iff : R ∈ validCodes S U h y T e ↔
    R ⊆ T ∩ e ∧ R.Nonempty ∧ Eligible S U h (y \ R) := by
  rw [validCodes,mem_filter,mem_powerset]

lemma load_empty (S : Finset (Finset n)) (U : Finset n) (h : n → Option n)
    (y T : Finset n) :
    load S (uniform S U h) y T ∅ =
      (∑ e ∈ S, (validCodes S U h y T e).card : ℕ) * (1/3:ℚ) := by
  simp only [load,sum_filter,empty_subset,and_true]
  have hs (R : Finset n) :
      (if R.Nonempty then ∑ e ∈ S, if R ⊆ e then uniform S U h (y \ R) e else 0 else 0) =
      ∑ e ∈ S, if R.Nonempty ∧ R ⊆ e ∧ Eligible S U h (y \ R) then (1/3:ℚ) else 0 := by
    by_cases hn : R.Nonempty
    · simp only [hn,if_true,true_and]
      apply sum_congr rfl
      intro e _
      unfold uniform
      split_ifs <;> simp_all
    simp [hn]
  simp_rw [hs]
  rw [sum_comm,Nat.cast_sum,sum_mul]
  refine sum_congr rfl ?_
  intro e _
  have eq : T.powerset.filter (fun R ↦ R.Nonempty ∧ R ⊆ e ∧ Eligible S U h (y \ R)) =
      validCodes S U h y T e := by
    ext R
    rw [mem_filter,mem_powerset,valid_iff,subset_inter_iff]
    tauto
  rw [←sum_filter,eq,sum_const,nsmul_eq_mul]

lemma code_bound (S : Finset (Finset n)) (U : Finset n) (h : n → Option n)
    (y T e : Finset n) :
    (validCodes S U h y T e).card ≤ 2^(T ∩ e).card - 1 := by
  have hsub : validCodes S U h y T e ⊆ (T ∩ e).powerset.erase ∅ := by
    intro R hr
    obtain ⟨hR,hne,_⟩ := valid_iff.mp hr
    exact mem_erase.mpr ⟨nonempty_iff_ne_empty.mp hne,mem_powerset.mpr hR⟩
  have he := card_le_card hsub
  rwa [card_erase_of_mem (mem_powerset.mpr (empty_subset _)),card_powerset] at he

lemma two_occurrences (tri : Triple S) (u : n) : (S.filter (u ∈ ·)).card ≤ 2 := by
  obtain ⟨e,he,ne⟩ := tri.miss u
  have hsub : S.filter (u ∈ ·) ⊆ S.erase e := by
    intro f hf
    obtain ⟨hs,hu⟩ := mem_filter.mp hf
    exact mem_erase.mpr ⟨fun heq ↦ ne (heq ▸ hu),hs⟩
  have hh := card_le_card hsub
  rwa [card_erase_of_mem he,tri.size] at hh

lemma one_marked (tri : Triple S) (mk : Marked S U h) (hu : u ∈ U) (hn : h u ≠ none) :
    (S.filter (u ∈ ·)).card ≤ 1 := by
  obtain ⟨z,hz⟩ := Option.ne_none_iff_exists'.mp hn
  refine card_le_one.mpr ?_
  intro e he f hf
  obtain ⟨es,ue⟩ := mem_filter.mp he
  obtain ⟨fs,uf⟩ := mem_filter.mp hf
  obtain ⟨ze,ne⟩ := (mk _ hu e es ue).2.2 z hz
  have zf := ((mk _ hu f fs uf).2.2 z hz).1
  by_contra hne
  exact ne (card_le_one.mp (tri.pair e es f fs hne) z (mem_inter.mpr ⟨ze,zf⟩)
    u (mem_inter.mpr ⟨ue,uf⟩))

lemma incidence (tri : Triple S) (mk : Marked S U h) (hn : ∀ u ∈ T ∩ U, h u ≠ none) :
    (∑ e ∈ S, (T ∩ e).card) + (T ∩ U).card ≤ 2*T.card := by
  have hs : (∑ e ∈ S, (T ∩ e).card) = ∑ u ∈ T, (S.filter (u ∈ ·)).card := by
    simp_rw [←filter_mem_eq_inter]
    exact FranklLinear.swap_card S T (fun e u ↦ u ∈ e)
  have hh : (T ∩ U).card = ∑ u ∈ T, if u ∈ U then 1 else 0 := by
    rw [←sum_filter,filter_mem_eq_inter]
    simp
  have ht : 2*T.card = ∑ _ ∈ T, 2 := by simp [mul_comm]
  rw [hs,hh,←sum_add_distrib,ht]
  refine sum_le_sum ?_
  intro u hu
  by_cases hm : u ∈ U
  · rw [if_pos hm]
    have := one_marked tri mk hm (hn u (mem_inter.mpr ⟨hu,hm⟩))
    omega
  rw [if_neg hm,add_zero]
  exact two_occurrences tri _

lemma free_short (tri : Triple S) (mk : Marked S U h)
    (hn : ∀ u ∈ T ∩ U, h u ≠ none) (sm : ∀ e ∈ S, (T ∩ e).card ≤ 2) :
    load S (uniform S U h) y T ∅ ≤ (T.card:ℚ) - 2/5*(T ∩ U).card := by
  have h₁ : 2* (∑ e ∈ S, (validCodes S U h y T e).card) ≤
      3*(∑ e ∈ S, (T ∩ e).card) := by
    rw [mul_sum,mul_sum]
    refine sum_le_sum ?_
    intro e he
    have hx := sm e he
    have hc := code_bound S U h y T e
    rcases (show (T ∩ e).card = 0 ∨ (T ∩ e).card = 1 ∨ (T ∩ e).card = 2 by omega)
      with hh|hh|hh <;> rw [hh] at hc ⊢ <;> omega
  have h₂ := incidence tri mk hn
  have h₃ : 2*(∑ e ∈ S, (validCodes S U h y T e).card) + 3*(T ∩ U).card ≤ 6*T.card :=
    by omega
  have h₄ : 2*((∑ e ∈ S, (validCodes S U h y T e).card : ℕ):ℚ) +
      3*(T ∩ U).card ≤ 6*(T.card:ℚ) := by exact_mod_cast h₃
  rw [load_empty]
  linarith [Nat.cast_nonneg (α:=ℚ) (T ∩ U).card]

end
end FranklFour.High.LinearStar
