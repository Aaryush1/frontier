import minor.TwinNumbers
import minor.TwinMenu

/-!
# Prices for three triples with a single double intersection

When the code universe is a petal or the common pair, every non-pivot
dominator of a marked point in the universe is itself in that universe.
With no compulsory sender, a marked point must have such a dominator.
The codes containing its dominator but omitting the marked point are
therefore ineligible. These savings pay for the subordinate discount.
-/

namespace FranklFour.High
open Finset Minor
open scoped Classical
noncomputable section

namespace Twin
variable {T Q U y : Cell} {h : Point → Option Point} {x z : Point}

lemma inside {e T : Cell} (hc : (T ∩ e).card = T.card) : T ⊆ e := by
  have he := eq_of_subset_of_card_le inter_subset_left hc.ge
  exact he ▸ (show T ∩ e ⊆ e from inter_subset_right)

lemma forced (hm : Marked star U h) (hd : (T ∩ U).card = 1)
    (hs : ∀ x ∈ T ∩ U, h x = none → x ∈ (∅:Cell))
    (hb : tight T.card (T ∩ lone).card (T ∩ left).card (T ∩ right).card) :
    ∃ x ∈ T ∩ U, ∃ z ∈ T, z ≠ x ∧ h x = some z := by
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (T ∩ U).card by omega)
  obtain ⟨ht,hu⟩ := mem_inter.mp hx
  have hn : h x ≠ none := fun he => notMem_empty _ (hs x hx he)
  obtain ⟨z,hz⟩ := Option.ne_none_iff_exists'.mp hn
  have hh (e : Cell) (he : e ∈ star) (xe : x ∈ e) : z ∈ e ∧ z ≠ x :=
    (hm x hu e he xe).2.2 _ hz
  refine ⟨x,hx,z,?_⟩
  rw [← and_assoc]
  refine ⟨?_,hz⟩
  rcases hb with ⟨hk,hk'⟩|⟨hk,hl,hr⟩
  · have full (e : Cell) (he : e ∈ star) (hc : e.card = 3) (hi : (T ∩ e).card = 3) :
        z ∈ T ∧ z ≠ x := by
      have eq := eq_of_subset_of_card_le (inside (hi.trans hk.symm)) (by omega)
      exact eq ▸ hh e he (eq ▸ ht)
    rcases hk' with hi|hi|hi
    · exact full lone (by decide) (by decide) hi
    · exact full left (by decide) (by decide) hi
    exact full right (by decide) (by decide) hi
  have hl' := inside (hl.trans hk.symm)
  have hr' := inside (hr.trans hk.symm)
  obtain ⟨zl,ne⟩ := hh left (by decide) (hl' ht)
  have zr := (hh right (by decide) (hr' ht)).1
  have eq := eq_of_subset_of_card_le (subset_inter hl' hr')
    (show (left ∩ right).card ≤ T.card by rw [hk];decide)
  exact ⟨eq ▸ mem_inter.mpr ⟨zl,zr⟩,ne⟩

lemma saving (hy : T ⊆ y) (hx : x ∈ T ∩ U) (hz : z ∈ T)
    (hne : z ≠ x) (he : h x = some z) (e : Cell) :
    qty U h y T ∅ e + 2^(T.card-2) ≤ 2^T.card-1 := by
  let bad := Icc ({z}:Cell) (T.erase x)
  obtain ⟨xt,xu⟩ := mem_inter.mp hx
  have hc : bad.card = 2^(T.card-2) := by
    rw [show bad = Icc ({z}:Cell) (T.erase x) from rfl,
      card_Icc_finset (singleton_subset_iff.mpr (mem_erase.mpr ⟨hne,hz⟩)),
      card_erase_of_mem xt,card_singleton,Nat.sub_sub]
  have hd : Disjoint (menu U h y T ∅ e) bad := by
    refine disjoint_left.mpr ?_
    intro R hr hb
    obtain ⟨zR,Rt⟩ := mem_Icc.mp hb
    have nx : x ∉ R := fun h => notMem_erase _ _ (Rt h)
    obtain ⟨v,hv,hv'⟩ := (mem_menu.mp hr).2.2.2.2 x xu (mem_sdiff.mpr ⟨hy xt,nx⟩)
    have eq : v = z := Option.some.inj (hv'.symm.trans he)
    exact (mem_sdiff.mp hv).2 (eq ▸ zR (mem_singleton_self _))
  have hsub : menu U h y T ∅ e ∪ bad ⊆ codes T ∅ := by
    refine union_subset (filter_subset _ _) ?_
    intro R hr
    obtain ⟨zR,Rt⟩ := mem_Icc.mp hr
    exact mem_codes.mpr ⟨Rt.trans (erase_subset _ _),⟨z,zR (mem_singleton_self _)⟩,empty_subset _⟩
  have hh := card_le_card hsub
  rw [card_union_of_disjoint hd,hc,card_codes (empty_subset _),slots,card_empty,if_pos rfl] at hh
  exact hh

lemma solo_bound (hm : Marked star U h) (hy : T ⊆ y) (ht : T.card ≤ 3)
    (hd : (T ∩ U).card ≤ 1) (hs : ∀ x ∈ T ∩ U, h x = none → x ∈ (∅:Cell)) :
    load star (payment U h) y T ∅ ≤ highCap (T.card+1) ((∅:Cell).card+1)
      (T ∩ U).card ((∅:Cell) ∩ U).card := by
  obtain ⟨hij,hil,hjl⟩ := data T
  have hb := one_sender ht hd (card_le_card inter_subset_left)
    hij hil hjl (simple U h y T lone) (simple U h y T left) (simple U h y T right)
    (fun h1 h2 => by
      obtain ⟨x,hx,z,hz,ne,he⟩ := forced hm h1 hs h2
      have hh := saving hy hx hz ne he
      exact ⟨hh _,hh _,hh _⟩)
  have hn : ((4*qty U h y T ∅ lone + 3*qty U h y T ∅ left + 3*qty U h y T ∅ right:ℕ):ℚ)
      + 4*(T ∩ U).card ≤ 10*(T.card:ℚ) := by exact_mod_cast hb
  rw [← bill] at hn
  rw [highCap,card_empty,zero_add,if_pos rfl,Nat.cast_add,Nat.cast_one]
  linarith only [hn]

lemma pair_bound (U : Cell) (h : Point → Option Point) (y : Cell)
    (ht : T.card ≤ 3) (hd : (T ∩ U).card ≤ 1) (hq : Q ⊆ T) (hne : Q.Nonempty) :
    load star (payment U h) y T Q ≤ highCap (T.card+1) (Q.card+1)
      (T ∩ U).card (Q ∩ U).card := by
  have ha := (with_sender U h y T Q lone).trans (Nat.pow_le_pow_right (by decide)
    (Nat.sub_le_sub_right (card_le_card (show T ∩ lone ⊆ T from inter_subset_left)) Q.card))
  have hp := split_pair ht (card_le_card hq) (card_le_card inter_subset_left)
    (card_le_card inter_subset_left) (data T).2.2 ha
    (with_sender U h y T Q left) (with_sender U h y T Q right) (exclusive U h y T hne)
  have hu : ((4*qty U h y T Q lone + 3*qty U h y T Q left + 3*qty U h y T Q right:ℕ):ℚ) ≤
      (pairBudget T.card Q.card:ℚ) := by exact_mod_cast hp
  rw [← bill] at hu
  have hr := pair_ok ht (card_le_card hq) (card_pos.mpr hne) hd
    (card_le_card (inter_subset_inter hq (show U ⊆ U from Subset.rfl)))
  linarith only [hu,hr]

end Twin

theorem twin_seven (U : Cell) (h : Point → Option Point)
    (hm : Marked {{2,3,4},{0,1,5},{0,1,6}} U h) :
    ∃ W, Prices {{2,3,4},{0,1,5},{0,1,6}} U h W := by
  change ∃ W, Prices Twin.star U h W
  refine ⟨Twin.payment U h,?_,?_,?_,?_⟩
  · intro s e _
    unfold Twin.payment Twin.fee
    split_ifs <;> norm_num
  · intro s
    by_cases he : Eligible Twin.star U h s
    · simpa only [Twin.payment,if_pos he] using Twin.amount.le
    simp [Twin.payment,he]
  · intro s he
    simpa only [Twin.payment,if_pos he] using Twin.amount
  intro y T Q _ hy ht hu hq _ hs
  by_cases hn : Q.Nonempty
  · exact Twin.pair_bound U h y ht hu hq hn
  obtain rfl := not_nonempty_iff_eq_empty.mp hn
  exact Twin.solo_bound hm hy ht hu hs

end
end FranklFour.High
