import FiveMachine

/-!
# Natural-number masks and finite sums

All labels lie in a finite initial segment. The two levels of coding
(points in a deficit, deficits in a family) use the same bitwise fold.
-/

namespace FranklFive.M
open Finset

lemma plus_eq (n : ℕ) (f : ℕ → ℕ) : plus n f = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp [plus]
  | succ n ih => rw [plus,ih,sum_range_succ]

lemma plus_rat (n : ℕ) (f : ℕ → ℕ) :
    (plus n f : ℚ) = ∑ i ∈ range n, (f i : ℚ) := by rw [plus_eq,Nat.cast_sum]

lemma someIdx_iff (n : ℕ) (f : ℕ → Bool) :
    someIdx n f = true ↔ ∃ i ∈ range n, f i = true := by
  induction n with
  | zero => simp [someIdx]
  | succ n ih => rw [someIdx,Bool.or_eq_true,ih,range_add_one];simp

lemma allIdx_iff (n : ℕ) (f : ℕ → Bool) :
    allIdx n f = true ↔ ∀ i ∈ range n, f i = true := by
  induction n with
  | zero => simp [allIdx]
  | succ n ih => rw [allIdx,Bool.and_eq_true,ih,range_add_one];simp

lemma stamp_iff (n j : ℕ) (f : ℕ → ℕ) :
    (stamp n f).testBit j = true ↔ ∃ i ∈ range n, (f i).testBit j = true := by
  induction n with
  | zero => simp [stamp]
  | succ n ih =>
    rw [stamp,Nat.testBit_or,Bool.or_eq_true,ih,range_add_one]
    simp [or_comm]

lemma bit_iff {i j : ℕ} : (bit i).testBit j = true ↔ i = j := by
  rw [bit,Nat.testBit_two_pow,decide_eq_true_eq]

lemma test_ne_zero {a i : ℕ} (h : a.testBit i = true) : a ≠ 0 := by
  rintro rfl
  simp at h

lemma nonzero_iff (a : ℕ) : a ≠ 0 ↔ ∃ i, a.testBit i = true :=
  ⟨fun h => ⟨_,Nat.testBit_log2 h⟩,fun ⟨_,h⟩ => test_ne_zero h⟩

lemma sub_iff {x y : ℕ} : subset x y = true ↔
    ∀ i, x.testBit i = true → y.testBit i = true := by
  rw [subset,beq_iff_eq]
  constructor
  · intro he i hi
    have h := congrArg (fun z => z.testBit i) he
    simp only [Nat.testBit_and,hi,Bool.true_and] at h
    exact h
  intro h
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  cases h' : x.testBit i
  · simp
  simp [h i h']

lemma sub_le {x y : ℕ} (e : subset x y = true) : x ≤ y := by
  rw [subset,beq_iff_eq] at e
  exact e ▸ (show x &&& y ≤ y from Nat.and_le_right)

lemma down_iff {y z : ℕ} : (down y).testBit z = true ↔ z ≠ 0 ∧ subset z y = true := by
  rw [down,stamp_iff]
  constructor
  · rintro ⟨i,_,e⟩
    split at e
    · rename_i h
      rw [bit_iff] at e
      subst i
      simpa using h
    simp at e
  rintro ⟨nz,sy⟩
  refine ⟨z,mem_range.mpr (Nat.lt_succ_of_le (sub_le sy)),?_⟩
  simp [nz,sy,bit_iff]

lemma Shape.axis_iff {s : Shape} {i z : ℕ} :
    (s.axis i).testBit z = true ↔ z < bit s.d ∧ z.testBit i = true := by
  rw [Shape.axis,stamp_iff]
  constructor
  · rintro ⟨j,hj,e⟩
    split at e
    · rename_i h
      rw [bit_iff] at e
      subst j
      exact ⟨mem_range.mp hj,h⟩
    simp at e
  rintro ⟨hz,hi⟩
  exact ⟨z,mem_range.mpr hz,by simp [hi,bit_iff]⟩

lemma Shape.noneAt_iff {s : Shape} {i z : ℕ} :
    (s.noneAt i).testBit z = true ↔ z < bit s.d ∧ z ≠ 0 ∧ z.testBit i = false := by
  rw [Shape.noneAt,stamp_iff]
  constructor
  · rintro ⟨j,hj,e⟩
    split at e
    · rename_i h
      rw [bit_iff] at e
      subst j
      exact ⟨mem_range.mp hj,by simpa using h⟩
    simp at e
  rintro ⟨hz,hn,hi⟩
  exact ⟨z,mem_range.mpr hz,by simp [hn,hi,bit_iff]⟩

lemma Shape.full_iff {s : Shape} {z : ℕ} :
    s.full.testBit z = true ↔ z < bit s.d ∧ z ≠ 0 ∧ s.compat z = true := by
  rw [Shape.full,stamp_iff]
  constructor
  · rintro ⟨j,hj,e⟩
    split at e
    · rename_i h
      rw [bit_iff] at e
      subst j
      exact ⟨mem_range.mp hj,by simpa using h⟩
    simp at e
  rintro ⟨hz,hn,hi⟩
  exact ⟨z,mem_range.mpr hz,by simp [hn,hi,bit_iff]⟩

def code {n : Type*} (f : n → ℕ) (x : Finset n) : ℕ :=
  x.fold (· ||| ·) 0 fun p => bit (f p)

variable {n : Type*} [DecidableEq n] {x y z : Finset n} {p : n} {f : n → ℕ} {i d : ℕ}

lemma code_test {s : Finset n} : (code f s).testBit i = true ↔ ∃ p ∈ s, f p = i := by
  induction s using Finset.induction_on with
  | empty => simp [code]
  | @insert a s ha ih =>
    unfold code at ih ⊢
    rw [fold_insert ha,Nat.testBit_or,Bool.or_eq_true,bit_iff,ih]
    simp

omit [DecidableEq n] in
@[simp] lemma code_zero (f : n → ℕ) : code f ∅ = 0 := by simp [code]

omit [DecidableEq n] in
@[simp] lemma code_singleton (p : n) : code f {p} = bit (f p) := by simp [code]

lemma code_ne (ne : y.Nonempty) (f : n → ℕ) : code f y ≠ 0 := by
  obtain ⟨p,hp⟩ := ne
  exact test_ne_zero (code_test.mpr ⟨p,hp,rfl⟩)

lemma code_lt (lt : ∀ p ∈ x, f p < d) : code f x < bit d := by
  by_contra! he
  obtain ⟨j,hj,e⟩ := Nat.exists_ge_and_testBit_of_ge_two_pow he
  obtain ⟨p,hp,rfl⟩ := code_test.mp e
  exact hj.not_gt (lt _ hp)

def Inject (x : Finset n) (f : n → ℕ) := Set.InjOn f ↑x

lemma Inject.at_point (inj : Inject x f) (sy : y ⊆ x) (px : p ∈ x) :
    (code f y).testBit (f p) = true ↔ p ∈ y := by
  rw [code_test]
  constructor
  · rintro ⟨q,hq,e⟩
    exact (inj (sy hq) px e) ▸ hq
  intro hp
  exact ⟨p,hp,rfl⟩

lemma Inject.inj (inj : Inject x f) (sy : y ⊆ x) (sz : z ⊆ x)
    (e : code f y = code f z) : y = z := by
  ext p
  by_cases px : p ∈ x
  · rw [←inj.at_point sy px,←inj.at_point sz px,e]
  exact iff_of_false (fun h => px (sy h)) (fun h => px (sz h))

lemma Inject.sub (inj : Inject x f) (sy : y ⊆ x) (sz : z ⊆ x) :
    subset (code f y) (code f z) = true ↔ y ⊆ z := by
  rw [sub_iff]
  constructor
  · intro h p hp
    exact (inj.at_point sz (sy hp)).mp (h _ (code_test.mpr ⟨p,hp,rfl⟩))
  intro le i hi
  obtain ⟨q,hq,rfl⟩ := code_test.mp hi
  exact code_test.mpr ⟨q,le hq,rfl⟩

lemma Inject.inter (inj : Inject x f) (sy : y ⊆ x) (sz : z ⊆ x) :
    code f (y ∩ z) = code f y &&& code f z := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Bool.eq_iff_iff,Nat.testBit_and,Bool.and_eq_true,code_test,code_test,code_test]
  constructor
  · rintro ⟨p,hp,rfl⟩
    exact ⟨⟨p,(mem_inter.mp hp).1,rfl⟩,⟨p,(mem_inter.mp hp).2,rfl⟩⟩
  rintro ⟨⟨p,hp,rfl⟩,⟨q,hq,e⟩⟩
  exact ⟨p,mem_inter.mpr ⟨hp,(inj (sz hq) (sy hp) e) ▸ hq⟩,rfl⟩

lemma Inject.erase (inj : Inject x f) (sy : y ⊆ x) (py : p ∈ y) :
    code f (y.erase p) = code f y ^^^ bit (f p) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_xor]
  by_cases e : i = f p
  · subst i
    have h : (code f (y.erase p)).testBit (f p) = false := by
      simp only [←Bool.not_eq_true,inj.at_point ((erase_subset _ _).trans sy) (sy py),notMem_erase,not_false_eq_true]
    rw [h,(inj.at_point sy (sy py)).mpr py,bit_iff.mpr rfl]
    rfl
  have h : (bit (f p)).testBit i = false := by simp [←Bool.not_eq_true,bit_iff,Ne.symm e]
  rw [h,Bool.xor_false,Bool.eq_iff_iff,code_test,code_test]
  constructor
  · rintro ⟨q,hq,eq⟩
    exact ⟨q,(mem_erase.mp hq).2,eq⟩
  rintro ⟨q,hq,rfl⟩
  exact ⟨q,mem_erase.mpr ⟨fun eq => e (congrArg _ eq),hq⟩,rfl⟩

end FranklFive.M
