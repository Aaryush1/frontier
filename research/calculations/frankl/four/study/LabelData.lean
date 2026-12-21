import study.CellMask

/-! Trace masks for the stars, their optional subordinate marks and possible dominators. -/
namespace FranklFour.High.Tab
open Finset

structure Matches (r : Table) (S : Finset Cell) : Prop where
  petals : r.petals.toFinset = S.image enc
  nodup : r.petals.Nodup

def Fits (r : Table) (U : Cell) := r.need &&& enc U = r.need ∧ r.ban &&& enc U = 0

variable {r : Table} {S : Finset Cell} {U : Cell} {h : Point → Option Point}

lemma and_sub {a b c : ℕ} (h1 : a &&& b = a) (h2 : b &&& c = b) : a &&& c = a :=
  calc
    a &&& c = (a &&& b) &&& c := by rw [h1]
    _ = _ := by rw [Nat.and_assoc,h2,h1]

lemma atom_of_mem {a : ℕ} (ha : a ∈ atoms) : ∃ x : Point, a = bit x := by
  revert a
  change ∀ a ∈ atoms, ∃ x : Point, a = bit x
  decide +kernel

lemma Matches.includes (hr : Matches r S) {e : Cell} (he : e ∈ S) : enc e ∈ r.petals := by
  rw [←List.mem_toFinset,hr.petals]
  exact mem_image_of_mem _ he

lemma Matches.decode (hr : Matches r S) {a : ℕ} (ha : a ∈ r.petals) : ∃ e ∈ S, enc e = a := by
  rw [←List.mem_toFinset,hr.petals,mem_image] at ha
  exact ha

lemma mask_test (l : List ℕ) (i : ℕ) :
    (l.foldr (fun e a ↦ e ||| a) 0).testBit i = true ↔ ∃ e ∈ l, e.testBit i = true := by
  induction l with
  | nil => simp
  | cons e l ih => simp [ih]

lemma Matches.field (hr : Matches r S) : fieldMask r = enc (ground S) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Bool.eq_iff_iff,fieldMask,mask_test,enc_bit]
  constructor
  · rintro ⟨a,ha,hi⟩
    obtain ⟨e,he,rfl⟩ := hr.decode ha
    obtain ⟨x,hx,hv⟩ := (enc_bit _ _).mp hi
    exact ⟨x,mem_biUnion.mpr ⟨e,he,hx⟩,hv⟩
  rintro ⟨x,hx,hv⟩
  obtain ⟨e,he,hxe⟩ := mem_biUnion.mp hx
  exact ⟨_,hr.includes he,(enc_bit _ _).mpr ⟨x,hxe,hv⟩⟩

lemma bit_other {x z : Point} (hne : z ≠ x) : (511 ^^^ bit x).testBit z.val = true := by
  have hh : (511:ℕ).testBit z.val = true := by
    simpa only [decide_eq_true_eq] using (Nat.testBit_two_pow_sub_one 9 z.val).trans
      (decide_eq_true z.isLt)
  have hz : x.val ≠ z.val := fun he ↦ hne (Fin.ext he.symm)
  rw [Nat.testBit_xor,hh,bit,Nat.testBit_two_pow_of_ne hz]
  rfl

lemma dom_test (l : List ℕ) {x z : Point} (hne : z ≠ x)
    (hinc : ∀ e ∈ l, sub (bit x) e = true → e.testBit z.val = true) :
    (l.foldr (fun e a ↦ if sub (bit x) e then e &&& a else a)
      (511 ^^^ bit x)).testBit z.val = true := by
  induction l with
  | nil => exact bit_other hne
  | cons e l ih =>
    have ht := ih (fun a ha ↦ hinc a (List.mem_cons_of_mem e ha))
    rw [List.foldr_cons]
    split
    · rename_i hx
      rw [Nat.testBit_and,Bool.and_eq_true]
      exact ⟨hinc _ List.mem_cons_self hx,ht⟩
    exact ht

lemma dom_valid (hr : Matches r S) (hm : Marked S U h) {x z : Point}
    (hx : x ∈ U) (hg : x ∈ ground S) (hz : h x = some z) :
    (dom r (bit x)).testBit z.val = true := by
  obtain ⟨e,he,hxe⟩ := mem_biUnion.mp hg
  apply dom_test _ (hm x hx e he hxe |>.2.2 z hz).2
  intro a ha hu
  obtain ⟨v,hv,rfl⟩ := hr.decode ha
  exact (enc_point _ _).mpr ((hm x hx v hv (bit_sub.mp hu)).2.2 z hz).1

lemma admit_mark (hr : Matches r S) (hm : Marked S U h) {x : Point} (hx : x ∈ U)
    {s : Cell} (hs : Eligible S U h s) : admissible (enc s) (bit x) (dom r (bit x)) = true := by
  rw [admissible,Bool.or_eq_true,beq_iff_eq,bne_iff_ne]
  by_cases hx' : x ∈ s
  · right
    obtain ⟨z,hz,he⟩ := hs.2.2 _ hx hx'
    intro hf
    have hh := congrArg (fun a : ℕ ↦ a.testBit z.val) hf
    simp only [Nat.testBit_and,(enc_point _ _).mpr hz,dom_valid hr hm hx (hs.1 hx') he] at hh
    simp at hh
  exact Or.inl (bit_miss hx')

lemma possible_mark (hr : Matches r S) (hm : Marked S U h) (hf : Fits r U)
    {s : Cell} (hs : Eligible S U h s) : possible r (enc s) = true := by
  rw [possible,Bool.and_eq_true,List.all_eq_true,List.all_eq_true]
  constructor
  · intro a ha
    obtain ⟨e,he,rfl⟩ := hr.decode ha
    cases hv : sub (enc e) (enc s)
    · rfl
    exact False.elim (hs.2.1 e he (enc_sub.mp hv))
  intro a ha
  obtain ⟨x,rfl⟩ := atom_of_mem ha
  rw [Bool.or_eq_true]
  by_cases hx : sub (bit x) r.need = true
  · right
    have hh := and_sub (beq_iff_eq.mp hx) hf.1
    exact admit_mark hr hm (bit_sub.mp (beq_iff_eq.mpr hh)) hs
  left
  simpa using hx

lemma potential_mark (hr : Matches r S) (hm : Marked S U h) {x : Point} (hx : x ∈ U) :
    potential r (bit x) = true := by
  rw [potential,List.all_eq_true]
  intro a ha
  obtain ⟨e,he,rfl⟩ := hr.decode ha
  rw [Bool.or_eq_true,beq_iff_eq,pop_cell]
  by_cases he' : x ∈ e
  · exact Or.inr (hm x hx e he he').1
  left
  cases hv : sub (bit x) (enc e)
  · rfl
  exact False.elim (he' (bit_sub.mp hv))

end FranklFour.High.Tab
