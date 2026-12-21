import study.LabelData

/-! From a true Boolean check to the integer charge inequalities for a marked star. -/
namespace FranklFour.High.Tab
open Finset

variable {r : Table} {S : Finset Cell} {U T Q y : Cell} {h : Point → Option Point}

lemma Fits.need_part (hf : Fits r U) (T : Cell) :
    sub (r.need &&& enc T) (enc (T ∩ U)) = true := by
  rw [sub,beq_iff_eq,enc_inter,←Nat.and_assoc,Nat.and_assoc r.need,
    Nat.and_self,Nat.and_assoc,Nat.and_comm (enc T) (enc U),←Nat.and_assoc,hf.1]

lemma Fits.unbanned (hf : Fits r U) {x : Point} (hx : x ∈ U) :
    r.ban &&& bit x = 0 := by
  have hh := congrArg (fun v : ℕ ↦ v &&& bit x) hf.2
  rw [Nat.and_assoc,bit_hit hx,Nat.zero_and] at hh
  exact hh

lemma generic_label (hr : Matches r S) (hm : Marked S U h) (hf : Fits r U)
    (ht : T ⊆ ground S) (hl : (T ∩ U).card ≤ 1)
    (hp : ∀ x ∈ T ∩ U, h x = none → x ∈ Q) :
    valid r (enc T) (enc Q) (enc (T ∩ U)) = true := by
  rw [valid,Bool.and_eq_true]
  refine ⟨hf.need_part _,?_⟩
  by_cases he : T ∩ U = ∅
  · simp [he]
  obtain ⟨x,hx⟩ := card_eq_one.mp (le_antisymm hl (card_pos.mpr (nonempty_iff_ne_empty.mpr he)))
  have hxx : x ∈ T ∩ U := by simp [hx]
  obtain ⟨hxt,hxu⟩ := mem_inter.mp hxx
  rw [hx,enc_singleton,Bool.or_eq_true]
  right
  simp only [hf.unbanned hxu,potential_mark hr hm hxu,beq_self_eq_true,Bool.true_and]
  rw [Bool.or_eq_true,bit_sub,bne_iff_ne]
  cases hz : h x with
  | none => exact Or.inl (hp x hxx hz)
  | some z =>
    right
    have hu := dom_valid hr hm hxu (ht hxt) hz
    intro h0
    simp [h0] at hu

lemma generic_admit (hr : Matches r S) (hm : Marked S U h) (hl : (T ∩ U).card ≤ 1)
    {s : Cell} (hs : Eligible S U h s) :
    admissible (enc s) (enc (T ∩ U)) (dom r (enc (T ∩ U))) = true := by
  by_cases he : T ∩ U = ∅
  · simp [he,admissible]
  obtain ⟨x,hx⟩ := card_eq_one.mp (le_antisymm hl (card_pos.mpr (nonempty_iff_ne_empty.mpr he)))
  have hxx : x ∈ T ∩ U := by simp [hx]
  rw [hx,enc_singleton]
  exact admit_mark hr hm (mem_inter.mp hxx).2 hs

lemma good_trace (hr : Matches r S) (hg : good r = true) (hm : Marked S U h) (hf : Fits r U)
    {s : Cell} (hs : Eligible S U h s) :
    (r.petals.map (price r (enc s))).sum = 10 := by
  have hu := Bool.and_eq_true_iff.mp hg |>.1
  rw [inputs,List.all_eq_true,hr.field] at hu
  have hh := hu _ (sets_mem hs.1)
  simpa [possible_mark hr hm hf hs] using hh

lemma apply_check {x : ℕ} (hr : Matches r S) (hy : y ⊆ ground S) (ht : T ⊆ y)
    (hv : valid r (enc T) (enc Q) x = true)
    (hc : checkX r (enc T) (enc Q) x = true) :
    ((codes (enc T) (enc Q)).map (received r (enc y) x (dom r x))).sum ≤
      limit (pop (enc T)) (pop (enc Q)) (pop x) (pop (x &&& enc Q)) := by
  simp only [checkX,hv,Bool.not_true,Bool.false_or,List.all_eq_true] at hc
  have hz : y \ T ⊆ ground S \ T := sdiff_subset_sdiff hy Subset.rfl
  have hh := sets_mem hz
  rw [enc_sdiff (ht.trans hy),←hr.field] at hh
  have hu := hc _ hh
  have he : enc y = enc T ||| enc (y \ T) := by
    rw [←enc_union]
    congr 1
    exact (union_sdiff_of_subset ht).symm
  simpa only [←he,decide_eq_true_eq] using hu

lemma good_output (hr : Matches r S) (hg : good r = true) (hm : Marked S U h) (hf : Fits r U)
    (hy : y ⊆ ground S) (ht : T ⊆ y) (hk : T.card ≤ 3) (hl : (T ∩ U).card ≤ 1) (hq : Q ⊆ T)
    (hp : ∀ x ∈ T ∩ U, h x = none → x ∈ Q) :
    ((codes (enc T) (enc Q)).map (received r (enc y) (enc (T ∩ U)) (dom r (enc (T ∩ U))))).sum ≤
      limit T.card Q.card (T ∩ U).card (Q ∩ U).card := by
  have hu := Bool.and_eq_true_iff.mp hg |>.2
  rw [List.all_eq_true,hr.field] at hu
  have hv := hu _ (sets_mem (ht.trans hy))
  simp only [checkT,pop_cell,decide_eq_false (not_lt.mpr hk),Bool.false_or,
    List.all_eq_true,Bool.and_eq_true] at hv
  have hw := hv _ (sets_mem hq)
  have hh : checkX r (enc T) (enc Q) (enc (T ∩ U)) = true := by
    by_cases he : T ∩ U = ∅
    · rw [he,enc_empty];exact hw.1
    obtain ⟨x,hx⟩ := card_eq_one.mp (le_antisymm hl (card_pos.mpr (nonempty_iff_ne_empty.mpr he)))
    have hxx : x ∈ T ∩ U := by simp [hx]
    have hz := hw.2 _ (in_atoms x)
    rw [hx,enc_singleton]
    simpa [bit_sub.mpr (mem_inter.mp hxx).1] using hz
  have hb := apply_check hr hy ht (generic_label hr hm hf (ht.trans hy) hl hp) hh
  have he : T ∩ U ∩ Q = Q ∩ U := by
    ext x
    simp only [mem_inter]
    exact ⟨fun h ↦ ⟨h.2,h.1.2⟩,fun h ↦ ⟨⟨hq h.1,h.2⟩,h.1⟩⟩
  simpa only [←enc_inter,he,pop_cell] using hb

end FranklFour.High.Tab
