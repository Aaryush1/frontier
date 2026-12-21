import aggregate.TripleFree

/-!
# Prices on linear triples of petals

A third of the price is sent along each support on every eligible input.
When all three coordinates of a petal occur, either none is marked
or at least two nonempty codes fail eligibility. Each other petal
can contribute at most one more code. The final six corollaries use
the canonical labels of the selected stars.
-/

namespace FranklFour.High.LinearStar
open Finset
open scoped Classical
noncomputable section

variable {n : Type*} [DecidableEq n] {S : Finset (Finset n)}
  {T U y e R : Finset n} {h : n → Option n} {u z : n}

private lemma missing (hu : u ∈ U) (uy : u ∈ y) (hz : h u = some z)
    (zr : z ∈ R) (ur : u ∉ R) : R ∉ validCodes S U h y T e := by
  intro hr
  have el := (valid_iff.mp hr).2.2
  obtain ⟨j,hj,hj'⟩ := el.2.2 _ hu (mem_sdiff.mpr ⟨uy,ur⟩)
  exact (mem_sdiff.mp hj).2 (Option.some.inj (hz.symm.trans hj') ▸ zr)

/-- The empty code, the singleton dominator and all but the marked
point are three distinct unavailable choices. -/
lemma marked_five (mk : Marked S U h) (hn : ∀ u ∈ T ∩ U, h u ≠ none)
    (ht : T.card = 3) (ty : T ⊆ y) (te : T ⊆ e) (he : e ∈ S)
    (hu : u ∈ T ∩ U) : (validCodes S U h y T e).card ≤ 5 := by
  obtain ⟨ut,um⟩ := mem_inter.mp hu
  obtain ⟨hc,_,hh⟩ := mk u um e he (te ut)
  have eq : T = e := eq_of_subset_of_card_le te (by omega)
  subst e
  obtain ⟨z,hz⟩ : ∃ z, h u = some z := by
    cases hh' : h u with
    | none => exact (hn u hu hh').elim
    | some z => exact ⟨z,rfl⟩
  obtain ⟨zt,ne⟩ := hh z hz
  let K : Finset (Finset n) := {∅,{z},T.erase u}
  have h₀ : (T.erase u).card = 2 := by rw [card_erase_of_mem ut,ht]
  have hk : K.card = 3 := by
    have e₀ : (∅ : Finset n) ≠ T.erase u := by
      intro bad
      rw [←bad,card_empty] at h₀
      omega
    have e₁ : ({z} : Finset n) ≠ T.erase u := by
      intro bad
      rw [←bad,card_singleton] at h₀
      omega
    simp [K,e₀,e₁]
  have ks : K ⊆ T.powerset := by
    intro R hr
    apply mem_powerset.mpr
    simp only [K,mem_insert,mem_singleton] at hr
    rcases hr with rfl|rfl|rfl
    · exact empty_subset _
    · exact singleton_subset_iff.mpr zt
    exact erase_subset _ _
  have dis : Disjoint (validCodes S U h y T T) K := by
    refine disjoint_left.mpr ?_
    intro R hr hk'
    simp only [K,mem_insert,mem_singleton] at hk'
    rcases hk' with rfl|rfl|rfl
    · exact not_nonempty_empty (valid_iff.mp hr).2.1
    · exact missing um (ty ut) hz (mem_singleton_self _) (by simpa using ne.symm) hr
    exact missing um (ty ut) hz (mem_erase.mpr ⟨ne,zt⟩) (notMem_erase _ _) hr
  have hs : validCodes S U h y T T ⊆ T.powerset := by
    intro R hr
    exact mem_powerset.mpr ((valid_iff.mp hr).1.trans inter_subset_left)
  have hc' := card_le_card (union_subset hs ks)
  rw [card_union_of_disjoint dis,hk,card_powerset,ht] at hc'
  omega

lemma free_full (tri : Triple S) (mk : Marked S U h)
    (hn : ∀ u ∈ T ∩ U, h u ≠ none) (ht : T.card = 3) (ty : T ⊆ y) (te : T ⊆ e)
    (he : e ∈ S) (hd : (T ∩ U).card ≤ 1) :
    load S (uniform S U h) y T ∅ ≤ (T.card:ℚ) - 2/5*(T ∩ U).card := by
  have other : (∑ f ∈ S.erase e, (validCodes S U h y T f).card) ≤ 2 := by
    have h₂ : 2 = ∑ _ ∈ S.erase e, 1 := by
      simp [card_erase_of_mem he,tri.size]
    rw [h₂]
    refine sum_le_sum ?_
    intro f hf
    obtain ⟨ne,hf⟩ := mem_erase.mp hf
    have hh : (T ∩ f).card ≤ 1 := (card_le_card (inter_subset_inter te Subset.rfl)).trans
      (tri.pair e he f hf ne.symm)
    have h₁ := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hh
    have := code_bound S U h y T f
    omega
  have own : (validCodes S U h y T e).card + 2*(T ∩ U).card ≤ 7 := by
    by_cases hne : (T ∩ U).Nonempty
    · obtain ⟨u,hu⟩ := hne
      have := marked_five mk hn ht ty te he hu
      omega
    have hc := code_bound S U h y T e
    rw [inter_eq_left.mpr te,ht] at hc
    rw [not_nonempty_iff_eq_empty.mp hne,card_empty]
    omega
  have hall : (∑ f ∈ S, (validCodes S U h y T f).card) + 2*(T ∩ U).card ≤ 9 := by
    rw [←sum_erase_add _ _ he]
    omega
  have hh : ((∑ f ∈ S, (validCodes S U h y T f).card : ℕ):ℚ) +
      2*(T ∩ U).card ≤ 9 := by exact_mod_cast hall
  rw [load_empty,ht]
  norm_num only [Nat.cast_ofNat]
  linarith [Nat.cast_nonneg (α:=ℚ) (T ∩ U).card]

lemma free (tri : Triple S) (mk : Marked S U h)
    (hn : ∀ u ∈ T ∩ U, h u ≠ none) (ht : T.card ≤ 3) (ty : T ⊆ y)
    (hd : (T ∩ U).card ≤ 1) :
    load S (uniform S U h) y T ∅ ≤ (T.card:ℚ) - 2/5*(T ∩ U).card := by
  by_cases sm : ∀ e ∈ S, (T ∩ e).card ≤ 2
  · exact free_short tri mk hn sm
  push Not at sm
  obtain ⟨e,he,hh⟩ := sm
  have hq := card_le_card (show T ∩ e ⊆ T from inter_subset_left)
  have eq : T ∩ e = T := eq_of_subset_of_card_le inter_subset_left (by omega)
  exact free_full tri mk hn (by omega) ty (inter_eq_left.mp eq) he hd

end
end FranklFour.High.LinearStar

/-
# Codes with another compulsory sender

Every proper superset of the compulsory code contains two distinct
points. It therefore belongs to at most one petal. The compulsory code
itself belongs to at most two petals.
-/

namespace FranklFour.High.LinearStar
open Finset
open scoped Classical
noncomputable section

variable {n : Type*} [DecidableEq n] {S : Finset (Finset n)}
  {T U y Q R : Finset n} {h : n → Option n}

private lemma one_large (tri : Triple S) (hr : 2 ≤ R.card) :
    (S.filter (fun e ↦ R ⊆ e)).card ≤ 1 := by
  refine card_le_one.mpr ?_
  intro e he f hf
  obtain ⟨he,hRe⟩ := mem_filter.mp he
  obtain ⟨hf,hRf⟩ := mem_filter.mp hf
  by_contra hne
  have ht := tri.pair e he f hf hne
  have := card_le_card (subset_inter hRe hRf)
  omega

private lemma code_budget (tri : Triple S) (hq : Q.Nonempty) (hs : Q ⊆ R) :
    (∑ e ∈ S.filter (fun e ↦ R ⊆ e), uniform S U h (y \ R) e) ≤
      1/3 + (if R = Q then 1/3 else 0) := by
  have upper : (∑ e ∈ S.filter (fun e ↦ R ⊆ e), uniform S U h (y \ R) e) ≤
      ((S.filter (fun e ↦ R ⊆ e)).card : ℚ) * (1/3) := by
    rw [←nsmul_eq_mul,←sum_const]
    refine sum_le_sum ?_
    intro e _
    unfold uniform
    split <;> norm_num
  refine upper.trans ?_
  by_cases hr : R = Q
  · obtain ⟨x,hx⟩ := hq
    have sub : S.filter (fun e ↦ R ⊆ e) ⊆ S.filter (x ∈ ·) := by
      intro e he
      obtain ⟨hm,he⟩ := mem_filter.mp he
      exact mem_filter.mpr ⟨hm,he (hs hx)⟩
    have h₂ : ((S.filter (fun e ↦ R ⊆ e)).card:ℚ) ≤ 2 := by
      exact_mod_cast (card_le_card sub).trans (two_occurrences tri x)
    rw [if_pos hr]
    linarith
  have lt := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hs,Ne.symm hr⟩)
  have pos := card_pos.mpr hq
  have h₁ : ((S.filter (fun e ↦ R ⊆ e)).card:ℚ) ≤ 1 := by
    exact_mod_cast one_large tri (show 2 ≤ R.card by omega)
  rw [if_neg hr]
  linarith

set_option maxHeartbeats 600000 in
private lemma forced_budget {k j d r : ℕ} (hk : k ≤ 3) (hj : 0 < j)
    (hle : j ≤ k) (hd : d ≤ 1) (hr : r ≤ 1) :
    ((2^(k-j):ℕ):ℚ)*(1/3) + 1/3 ≤ highCap (k+1) (j+1) d r := by
  interval_cases k <;> interval_cases j <;> interval_cases d <;> interval_cases r <;>
    first | omega | norm_num [highCap,subCap]

lemma forced (tri : Triple S) (hq : Q.Nonempty) (qt : Q ⊆ T) (ht : T.card ≤ 3)
    (hd : (T ∩ U).card ≤ 1) :
    load S (uniform S U h) y T Q ≤
      highCap (T.card+1) (Q.card+1) (T ∩ U).card (Q ∩ U).card := by
  have he : T.powerset.filter (fun R ↦ R.Nonempty ∧ Q ⊆ R) = Icc Q T := by
    ext R
    rw [mem_filter,mem_powerset,mem_Icc]
    exact ⟨fun h ↦ ⟨h.2.2,h.1⟩,fun h ↦ ⟨h.2,hq.mono h.1,h.1⟩⟩
  rw [load,he]
  refine (sum_le_sum (fun R hR ↦ code_budget (U:=U) (y:=y) (h:=h) tri hq
    (mem_Icc.mp hR).1)).trans ?_
  have hmem : Q ∈ Icc Q T := mem_Icc.mpr ⟨Subset.rfl,qt⟩
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,sum_ite_eq' _ Q (fun _ ↦ (1/3:ℚ)),
    if_pos hmem,card_Icc_finset qt]
  exact forced_budget ht (card_pos.mpr hq) (card_le_card qt) hd
    ((card_le_card (inter_subset_inter qt Subset.rfl)).trans hd)

end
end FranklFour.High.LinearStar

/-
# Prices for a linear triple of petals

The same uniform rule applies to every marking with the prescribed
domination properties. In particular this treats two of the larger
canonical configurations without tables of prices.
-/

namespace FranklFour.High
open Finset
open scoped Classical
noncomputable section

namespace LinearStar

theorem prices {n : Type*} [DecidableEq n] {S : Finset (Finset n)}
    {U : Finset n} {h : n → Option n} (tri : Triple S) (mk : Marked S U h) :
    ∃ W, Prices S U h W := by
  refine ⟨uniform S U h,?_,?_,?_,?_⟩
  · intro s e _
    unfold uniform
    split <;> norm_num
  · intro s
    by_cases hs : Eligible S U h s
    · norm_num [uniform,hs,sum_const,tri.size]
    simp [uniform,hs]
  · intro s hs
    norm_num [uniform,hs,sum_const,tri.size]
  intro y T Q _ ty ht hd qt _ hg
  by_cases hn : Q.Nonempty
  · exact forced tri hn qt ht hd
  obtain rfl := not_nonempty_iff_eq_empty.mp hn
  have hu (u) (hm : u ∈ T ∩ U) : h u ≠ none := fun he ↦ notMem_empty _ (hg u hm he)
  refine (free tri mk hu ht ty hd).trans ?_
  simp only [card_empty,zero_add,highCap,if_true,Nat.cast_add,Nat.cast_one]
  linarith

end LinearStar

open LinearStar


private lemma three {e f g : Cell}
    (sz : ({e,f,g} : Finset Cell).card = 3)
    (ef : (e ∩ f).card ≤ 1) (fg : (f ∩ g).card ≤ 1) (eg : (e ∩ g).card ≤ 1)
    (emp : e ∩ f ∩ g = ∅) :
    Triple {e,f,g} := by
  refine ⟨sz,?_,?_⟩
  · intro x hx y hy ne
    simp only [mem_insert,mem_singleton] at hx hy
    rcases hx with rfl|rfl|rfl <;> rcases hy with rfl|rfl|rfl <;>
      first | exact (ne rfl).elim | assumption | rw [inter_comm];assumption
  intro x
  by_contra! ha
  have hx : x ∈ e ∩ f ∩ g := mem_inter.mpr
    ⟨mem_inter.mpr ⟨ha _ (by simp),ha _ (by simp)⟩,ha _ (by simp)⟩
  rw [emp] at hx
  exact notMem_empty _ hx

theorem linear02 (U : Cell) (h : Point → Option Point) :
    Marked {{0,1},{0,2},{1,2}} U h →
      ∃ W, Prices {{0,1},{0,2},{1,2}} U h W := by
  intro mk
  exact prices (three (e:={0,1}) (f:={0,2}) (g:={1,2})
    (by decide) (by decide) (by decide) (by decide) (by decide)) mk

theorem linear03 (U : Cell) (h : Point → Option Point) :
    Marked {{0,1},{0,2},{1,2,3}} U h →
      ∃ W, Prices {{0,1},{0,2},{1,2,3}} U h W := by
  intro mk
  exact prices (three (e:={0,1}) (f:={0,2}) (g:={1,2,3})
    (by decide) (by decide) (by decide) (by decide) (by decide)) mk

theorem linear04 (U : Cell) (h : Point → Option Point) :
    Marked {{0,1},{0,2,3},{1,4,5}} U h →
      ∃ W, Prices {{0,1},{0,2,3},{1,4,5}} U h W := by
  intro mk
  exact prices (three (e:={0,1}) (f:={0,2,3}) (g:={1,4,5})
    (by decide) (by decide) (by decide) (by decide) (by decide)) mk

theorem linear05 (U : Cell) (h : Point → Option Point) :
    Marked {{0,1},{0,2,3},{1,2,4}} U h →
      ∃ W, Prices {{0,1},{0,2,3},{1,2,4}} U h W := by
  intro mk
  exact prices (three (e:={0,1}) (f:={0,2,3}) (g:={1,2,4})
    (by decide) (by decide) (by decide) (by decide) (by decide)) mk

theorem linear_seven (U : Cell) (h : Point → Option Point) :
    Marked {{0,2,3},{1,4,5},{0,1,6}} U h →
      ∃ W, Prices {{0,2,3},{1,4,5},{0,1,6}} U h W := by
  intro mk
  exact prices (three (e:={0,2,3}) (f:={1,4,5}) (g:={0,1,6})
    (by decide) (by decide) (by decide) (by decide) (by decide)) mk

theorem linear_six (U : Cell) (h : Point → Option Point) :
    Marked {{0,1,3},{0,2,4},{1,2,5}} U h →
      ∃ W, Prices {{0,1,3},{0,2,4},{1,2,5}} U h W := by
  intro mk
  exact prices (three (e:={0,1,3}) (f:={0,2,4}) (g:={1,2,5})
    (by decide) (by decide) (by decide) (by decide) (by decide)) mk

end
end FranklFour.High
