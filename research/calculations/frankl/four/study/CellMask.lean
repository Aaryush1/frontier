import study.CheckPrice

/-! Nine-point cells as natural bit masks, with exact enumeration of subsets. -/
namespace FranklFour.High.Tab
open Finset

def bit (x : Point) : ℕ := 2^x.val

def enc (s : Cell) := s.fold (fun x y : ℕ ↦ x ||| y) 0 bit

lemma enc_insert {s : Cell} {x : Point} (hx : x ∉ s) :
    enc (insert x s) = bit x ||| enc s := fold_insert hx

@[simp] lemma enc_empty : enc ∅ = 0 := rfl

@[simp] lemma enc_singleton (x : Point) : enc {x} = bit x := by simp [enc]

lemma enc_bit (s : Cell) (i : ℕ) :
    (enc s).testBit i = true ↔ ∃ x ∈ s, x.val = i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    rw [enc_insert hx,Nat.testBit_or,bit,Nat.testBit_two_pow]
    simp [ih]

lemma enc_point (s : Cell) (x : Point) : (enc s).testBit x.val = true ↔ x ∈ s := by
  rw [enc_bit]
  exact ⟨fun ⟨y,hy,h⟩ ↦ (Fin.ext h : y=x) ▸ hy, fun h ↦ ⟨x,h,rfl⟩⟩

lemma enc_high (s : Cell) {i : ℕ} (hi : 9 ≤ i) : (enc s).testBit i = false := by
  rw [←Bool.not_eq_true,enc_bit]
  rintro ⟨x,_,rfl⟩
  exact Nat.not_le_of_lt x.isLt hi

lemma enc_injective : Function.Injective enc := by
  intro s t h
  ext x
  rw [←enc_point,h,enc_point]

lemma enc_inter (s t : Cell) : enc (s ∩ t) = enc s &&& enc t := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  by_cases h : i < 9
  · let x : Point := ⟨i,h⟩
    change (enc (s ∩ t)).testBit x.val = ((enc s).testBit x.val && (enc t).testBit x.val)
    rw [Bool.eq_iff_iff, Bool.and_eq_true,enc_point,enc_point,enc_point,mem_inter]
  simp [enc_high _ (le_of_not_gt h)]

lemma enc_union (s t : Cell) : enc (s ∪ t) = enc s ||| enc t := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or]
  by_cases h : i < 9
  · let x : Point := ⟨i,h⟩
    change (enc (s ∪ t)).testBit x.val = ((enc s).testBit x.val || (enc t).testBit x.val)
    rw [Bool.eq_iff_iff, Bool.or_eq_true,enc_point,enc_point,enc_point,mem_union]
  simp [enc_high _ (le_of_not_gt h)]

lemma enc_sdiff {s t : Cell} (h : t ⊆ s) : enc (s \ t) = enc s ^^^ enc t := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_xor]
  by_cases hi : i < 9
  · let x : Point := ⟨i,hi⟩
    change (enc (s \ t)).testBit x.val = ((enc s).testBit x.val ^^ (enc t).testBit x.val)
    have hx : x ∈ t → x ∈ s := fun ht ↦ h ht
    have he := enc_point s x
    have hf := enc_point t x
    have hg := enc_point (s \ t) x
    rw [mem_sdiff] at hg
    cases h1 : (enc s).testBit x.val <;> cases h2 : (enc t).testBit x.val <;>
      cases h3 : (enc (s \ t)).testBit x.val <;> simp_all
  simp [enc_high _ (le_of_not_gt hi)]

lemma enc_sub {s t : Cell} : sub (enc s) (enc t) = true ↔ s ⊆ t := by
  rw [sub,beq_iff_eq,←enc_inter,enc_injective.eq_iff,inter_eq_left]

lemma bit_sub {x : Point} {s : Cell} : sub (bit x) (enc s) = true ↔ x ∈ s := by
  rw [←enc_singleton,enc_sub,singleton_subset_iff]

lemma enc_zero {s : Cell} : enc s = 0 ↔ s = ∅ := by
  rw [←enc_empty,enc_injective.eq_iff]

lemma bit_hit {s : Cell} {x : Point} (hx : x ∈ s) :
    enc s &&& bit x = bit x := by
  rw [←enc_singleton,←enc_inter,inter_eq_right.mpr (singleton_subset_iff.mpr hx)]

lemma bit_miss {s : Cell} {x : Point} (hx : x ∉ s) :
    enc s &&& bit x = 0 := by
  rw [←enc_singleton,←enc_inter,enc_zero]
  exact disjoint_iff_inter_eq_empty.mp (disjoint_singleton_right.mpr hx)

lemma bit_pos (x : Point) : 0 < bit x := by unfold bit;positivity

lemma in_atoms (x : Point) : bit x ∈ atoms := by
  fin_cases x <;> decide

lemma pop_cell (s : Cell) : pop (enc s) = s.card := by
  have he (i : Point) : (enc s >>> i.val &&& 1) = if i ∈ s then 1 else 0 := by
    have hh : (enc s >>> i.val &&& 1) = (enc s / 2^i.val) % 2 := by
      rw [Nat.shiftRight_eq_div_pow]
      exact Nat.and_two_pow_sub_one_eq_mod _ 1
    have hi := enc_point s i
    rw [Nat.testBit_eq_decide_div_mod_eq,decide_eq_true_eq] at hi
    rw [hh]
    split
    · exact hi.mpr (by assumption)
    rename_i hu
    have hn := mt hi.mp hu
    omega
  have hs : (∑ i : Point, (enc s >>> i.val &&& 1)) = s.card := by
    simp_rw [he]
    rw [←sum_filter,filter_mem_eq_inter,univ_inter,sum_const,smul_eq_mul,mul_one]
  unfold Point at hs
  simp only [Fin.sum_univ_succ, Fin.val_zero, Fin.val_succ, Nat.shiftRight_zero, Finset.univ_eq_empty, Finset.sum_empty, add_zero, Nat.reduceAdd] at hs
  unfold pop
  omega

lemma pieces_mem {s t : Cell} (h : s ⊆ t) (k : ℕ) (hk : ∀ x ∈ s, x.val < k) :
    enc s ∈ pieces k (enc t) := by
  induction k generalizing s with
  | zero =>
    have he : s = ∅ := eq_empty_iff_forall_notMem.mpr (fun x hx ↦ by have := hk _ hx;omega)
    simp [he,pieces]
  | succ k ih =>
    by_cases hn : ∃ x ∈ s, x.val=k
    · obtain ⟨x,hx,hh⟩ := hn
      have hu := ih ((erase_subset x s).trans h) (fun y hy ↦ by
        obtain ⟨hne,hys⟩ := mem_erase.mp hy
        have hl := hk _ hys
        have hne' : y.val ≠ x.val := fun e ↦ hne (Fin.ext e)
        omega)
      have hv : enc t &&& 2^k ≠ 0 := by
        rw [←hh]
        exact (bit_hit (h hx)).trans_ne (bit_pos x).ne'
      rw [pieces,if_neg (by simp [hv])]
      apply List.mem_append.mpr
      right
      refine List.mem_map.mpr ⟨enc (s.erase x),hu,?_⟩
      rw [←hh]
      change bit x ||| enc (s.erase x) = enc s
      rw [←enc_insert (notMem_erase x s),insert_erase hx]
    have hu := ih h (fun y hy ↦ by
      have hv : y.val ≠ k := fun e ↦ hn ⟨y,hy,e⟩
      have := hk _ hy
      omega)
    rw [pieces]
    split
    · exact hu
    exact List.mem_append.mpr (Or.inl hu)

lemma sets_mem {s t : Cell} (h : s ⊆ t) : enc s ∈ sets (enc t) :=
  pieces_mem h 9 (fun x _ ↦ x.isLt)

end FranklFour.High.Tab
