import FranklEquality

/-!
# Divisibility by four and Frankl's conjecture

OpenAI GPT-6 with subagents, December 2026. See Divisibility.md for
details and sources. Related work includes Peng on regularization and
Long Mathematics on exact sizes and frequency descent. This development
uses an explicit construction and does not assume these results.

We prove an equivalence, leaving Frankl's conjecture open. The condition
on the right involves only separating families whose active points all
have frequency exactly one half. Every such family with more than two
members must have size divisible by four if and only if Frankl holds.
-/

/-
# Mixing whole families with fixed rows

Here m is a positive family size. In a list of 8m+1 labels the first
2m are flexible, the next 3m+1 are absorbing, and the final 3m are
ordinary fixed rows. Count permutations for which a nonempty subset
of positions can vary. Inserting a second position strictly reduces
this count. Any further insertion cannot increase it.
-/
noncomputable section
namespace FranklMix
open Finset Equiv
open scoped Classical

abbrev Index (m : ℕ) := Fin (8*m+1)
abbrev Order (m : ℕ) := Equiv.Perm (Index m)

variable {m : ℕ}

def topTag (c : Index m) : Prop := 2*m ≤ c.val ∧ c.val ≤ 5*m

def free (D : Finset (Index m)) (p : Order m) : Prop :=
  (∃ d ∈ D, (p d).val < 2*m) ∧ ∀ d ∈ D, ¬topTag (p d)

def active (D : Finset (Index m)) : Finset (Order m) := univ.filter (free D)

def twin (c : Index m) : Index m := ⟨c.val-3*m,by omega⟩

def switch (d j : Index m) (p : Order m) : Order m :=
  Equiv.swap (p d) (twin (p d)) * p * Equiv.swap d j

lemma switch_j (d j : Index m) (p : Order m) : switch d j p j = twin (p d) := by
  simp [switch]

lemma switch_inj {d j : Index m} {p q : Order m}
    (hp : 5*m < (p d).val) (hq : 5*m < (q d).val)
    (e : switch d j p = switch d j q) : p = q := by
  have h := congrArg (fun f : Order m => (f j).val) e
  simp only [switch_j,twin] at h
  have he : p d = q d := Fin.ext (by omega)
  rw [switch,switch,he] at e
  exact mul_left_cancel (mul_right_cancel e)

variable {D : Finset (Index m)} {d j : Index m} {p : Order m}

lemma gain (ha : p ∈ active (insert j D)) (h : ¬free D p) :
    (p j).val < 2*m ∧ ∀ x ∈ D, 5*m < (p x).val := by
  obtain ⟨⟨u,hu,hv⟩,ht⟩ := (mem_filter.mp ha).2
  have ht' : ∀ x ∈ D, ¬topTag (p x) := fun _ hx => ht _ (mem_insert_of_mem hx)
  have hl (x : Index m) (hx : x ∈ D) : 2*m ≤ (p x).val := by
    by_contra! h'
    exact h ⟨⟨x,hx,h'⟩,ht'⟩
  have hf : (p j).val < 2*m := by
    rcases mem_insert.mp hu with e|e
    · exact e ▸ hv
    exact False.elim ((hl u e).not_gt hv)
  exact ⟨hf,fun x hx => not_le.mp (fun he => ht' x hx ⟨hl x hx,he⟩)⟩

lemma switched (hd : d ∈ D) (hj : j ∉ D)
    (ha : p ∈ active (insert j D)) (h : ¬free D p) :
    free D (switch d j p) ∧ topTag (switch d j p j) ∧ 2*m < (switch d j p j).val := by
  obtain ⟨hf,hl⟩ := gain ha h
  have hc := hl d hd
  have ht : 2*m < (twin (p d)).val ∧ (twin (p d)).val ≤ 5*m := by
    unfold twin; simp only; omega
  have hpd : switch d j p d = p j := by
    have h1 : p j ≠ p d := by intro e; rw [e] at hf; omega
    have h2 : p j ≠ twin (p d) := by intro e; rw [e] at hf; omega
    simp [switch,Equiv.swap_apply_of_ne_of_ne h1 h2]
  rw [switch_j]
  refine ⟨⟨⟨d,hd,by rw [hpd]; exact hf⟩,?_⟩,⟨ht.1.le,ht.2⟩,ht.1⟩
  intro x hx hh
  by_cases e : x = d
  · subst x; rw [hpd] at hh; exact hf.not_ge hh.1
  have hv := hl x hx
  have e1 : x ≠ j := by rintro rfl; contradiction
  have e2 : p x ≠ twin (p d) := by intro e; rw [e] at hv; omega
  have hm : switch d j p x = p x := by
    simp [switch,Equiv.swap_apply_of_ne_of_ne e e1,
      Equiv.swap_apply_of_ne_of_ne (p.injective.ne e) e2]
  rw [hm] at hh
  exact hv.not_ge hh.2

def balance (D : Finset (Index m)) (d j : Index m) (p : Order m) : Order m :=
  if free D p then p else switch d j p

lemma balanced (hd : d ∈ D) (hj : j ∉ D) (ha : p ∈ active (insert j D)) :
    balance D d j p ∈ active D ∧ (balance D d j p j).val ≠ 2*m := by
  rw [balance]
  split
  · rename_i hf
    exact ⟨mem_filter.mpr ⟨mem_univ _,hf⟩,fun e =>
      (mem_filter.mp ha).2.2 j (mem_insert_self _ _) ⟨e.ge,by omega⟩⟩
  rename_i hn
  have e := switched hd hj ha hn
  exact ⟨mem_filter.mpr ⟨mem_univ _,e.1⟩,e.2.2.ne'⟩

lemma balance_inj (hd : d ∈ D) (hj : j ∉ D) :
    Set.InjOn (balance D d j) (active (insert j D)) := by
  intro p hp q hq e
  rw [balance,balance] at e
  split at e <;> rename_i h1 <;> split at e <;> rename_i h2
  · exact e
  · exact False.elim ((mem_filter.mp hp).2.2 j (mem_insert_self _ _) (by
      rw [e]; exact (switched hd hj hq h2).2.1))
  · exact False.elim ((mem_filter.mp hq).2.2 j (mem_insert_self _ _) (by
      rw [← e]; exact (switched hd hj hp h1).2.1))
  · exact switch_inj ((gain hp h1).2 _ hd) ((gain hq h2).2 _ hd) e

lemma active_insert (hd : d ∈ D) (hj : j ∉ D) :
    #(active (insert j D)) ≤ #((active D).filter fun p => (p j).val ≠ 2*m) := by
  exact card_le_card_of_injOn (balance D d j) (fun _ h => mem_filter.mpr (balanced hd hj h))
    (balance_inj hd hj)

end FranklMix

end

/-
# Strict drop from one flexible position to two

The injection never uses the first absorbing label at the new
position. For an initial singleton we exhibit a target with that
label to make the inequality strict.
-/
noncomputable section
namespace FranklMix
open Finset Equiv
open scoped Classical
variable {m : ℕ} {D E : Finset (Index m)} {d j : Index m}

lemma decrease (h : D.Nonempty) (he : D ⊆ E) : #(active E) ≤ #(active D) := by
  obtain ⟨x,hx⟩ := h
  have aux (U : Finset (Index m)) : #(active (D ∪ U)) ≤ #(active D) := by
    induction U using Finset.induction_on with
    | empty => simp
    | @insert y U _ ih =>
      rw [union_insert]
      by_cases hy : y ∈ D ∪ U
      · rwa [insert_eq_of_mem hy]
      exact (active_insert (mem_union.mpr (.inl hx)) hy).trans
        ((card_le_card (filter_subset _ _)).trans ih)
  simpa only [union_eq_right.mpr he] using aux E

lemma strict_two (hm : 0 < m) (h : j ≠ d) :
    #(active {j,d}) < #(active {d}) := by
  let a : Index m := ⟨0,by omega⟩
  let b : Index m := ⟨2*m,by omega⟩
  let p := Equiv.swap d a
  have e : p d = a := by simp [p]
  have np : a ≠ p j := by rw [← e]; exact p.injective.ne h.symm
  have nb : a ≠ b := fun he => by have := congrArg Fin.val he; simp [a,b] at this; omega
  let q : Order m := Equiv.swap (p j) b * p
  have qd : q d = a := by
    change Equiv.swap (p j) b (p d) = a
    rw [e,Equiv.swap_apply_of_ne_of_ne np nb]
  have qj : q j = b := by simp [q]
  have qa : q ∈ active {d} := by
    have lh : (q d).val < 2*m := by rw [qd]; simp [a]; omega
    exact mem_filter.mpr ⟨mem_univ _,⟨d,mem_singleton_self _,lh⟩,
      fun x hx ht => lh.not_ge (by rw [mem_singleton.mp hx] at ht; exact ht.1)⟩
  apply (active_insert (mem_singleton_self d) (by simpa using h)).trans_lt
  apply card_lt_card
  exact (ssubset_iff_of_subset (filter_subset _ _)).mpr
    ⟨q,qa,fun he => (mem_filter.mp he).2 (by rw [qj])⟩

lemma same_one (j d : Index m) : #(active {j}) = #(active {d}) := by
  have e (i : Index m) (p : Order m) :
      p ∈ active {i} ↔ (p i).val < 2*m := by
    simp [active,free,topTag]
    omega
  let f : Order m ≃ Order m := Equiv.mulRight (Equiv.swap j d)
  exact card_equiv f (fun p => by rw [e,e]; simp [f])

lemma all_smaller (hm : 0 < m) (z : Index m) (h : 1 < #D) :
    #(active D) < #(active {z}) := by
  obtain ⟨i,j,hi,hj,hn⟩ := one_lt_card_iff.mp h
  have he : ({i,j} : Finset (Index m)) ⊆ D := by
    simpa only [insert_subset_iff,singleton_subset_iff] using And.intro hi hj
  exact (decrease (insert_nonempty _ _) he).trans_lt
    ((strict_two hm hn).trans_eq (same_one j z))

end FranklMix

end

/-
# Flexible sets and nested fixed masks

Flexible indices may use any member. Each remaining index supplies
a mask, large at the beginning of the interval and empty near the end.
For unions we keep all the masks and at most one flexible input.
-/
noncomputable section
namespace FranklMix
open Finset FranklTight UnionClosed
open scoped Classical

variable {α : Type*} [DecidableEq α] {m : ℕ}
  {A : Finset (Finset α)} {D : Finset (Index m)}
  {p : Order m} {v : Finset α} {i : α} {j : Index m}

def mask (A : Finset (Finset α)) (j : Index m) : Finset α :=
  (points A).filter fun a => 2*m ≤ j.val ∧ j.val < 6*m - 2*count A a

def fixed (A : Finset (Finset α)) (D : Finset (Index m)) (p : Order m) : Finset α :=
  D.biUnion fun d => mask A (p d)

def flex (D : Finset (Index m)) (p : Order m) : Prop :=
  ∃ d ∈ D, (p d).val < 2*m

def cell (A : Finset (Finset α)) (D : Finset (Index m)) (p : Order m) :
    Finset (Finset α) :=
  if flex D p then A.image (fun v => v ∪ fixed A D p) else {fixed A D p}

lemma fixed_sub (A : Finset (Finset α)) (D : Finset (Index m)) (p : Order m) :
    fixed A D p ⊆ points A := by
  intro a ha
  obtain ⟨_,_,h⟩ := mem_biUnion.mp ha
  exact (mem_filter.mp h).1

lemma cell_sub (hv : v ∈ cell A D p) : v ⊆ points A := by
  unfold cell at hv
  split at hv
  · obtain ⟨s,hs,rfl⟩ := mem_image.mp hv
    exact union_subset (row_points hs) (fixed_sub A D p)
  · rw [mem_singleton.mp hv]
    exact fixed_sub A D p

lemma cell_stable (uc : IsUnionClosed A) :
    Stable (cell (m:=m) A) := by
  intro D E p s hs t ht
  have h : flex (D ∪ E) p ↔ flex D p ∨ flex E p := by simp [flex,exists_or,or_and_right]
  have e : fixed A (D ∪ E) p = fixed A D p ∪ fixed A E p := by
    simp [fixed, union_biUnion]
  unfold cell at *
  rw [e]
  by_cases hd : flex D p <;> by_cases he : flex E p <;>
    simp only [h, hd, he, true_or, false_or, if_true, if_false, mem_singleton] at hs ht ⊢
  · obtain ⟨a,ha,rfl⟩ := mem_image.mp hs
    obtain ⟨b,hb,rfl⟩ := mem_image.mp ht
    exact mem_image.mpr ⟨a∪b,uc _ ha _ hb,by ac_rfl⟩
  · obtain ⟨a,ha,rfl⟩ := mem_image.mp hs
    exact mem_image.mpr ⟨a,ha,by rw [ht]; ac_rfl⟩
  · obtain ⟨b,hb,rfl⟩ := mem_image.mp ht
    exact mem_image.mpr ⟨b,hb,by rw [hs]; ac_rfl⟩
  · rw [hs,ht]

lemma mask_top (h : Rare A) (ha : #A = m) (hj : topTag j) : mask A j = points A := by
  apply filter_true_of_mem
  intro a _
  have := h a
  unfold topTag at hj
  omega

lemma cell_one (A : Finset (Finset α)) (j : Index m) (p : Order m) :
    cell A {j} p = if (p j).val < 2*m then A else {mask A (p j)} := by
  by_cases h : (p j).val < 2*m
  · have e : mask A (p j) = ∅ := by
      ext i
      simp [mask,not_le.mpr h]
    simp [cell,flex,h,fixed,e]
  · simp [cell,flex,h,fixed]

lemma cell_nonempty (h : A.Nonempty) (D : Finset (Index m)) (p : Order m) :
    (cell A D p).Nonempty := by
  unfold cell
  split
  · exact h.image _
  · exact singleton_nonempty _

lemma cell_size (h : Rare A) (ha : #A = m) (D : Finset (Index m)) (p : Order m) :
    #(cell A D p) ≤ if p ∈ active D then m else 1 := by
  unfold cell
  by_cases hf : flex D p
  · rw [if_pos hf]
    by_cases hd : p ∈ active D
    · rw [if_pos hd]
      exact card_image_le.trans_eq ha
    rw [if_neg hd]
    obtain ⟨j,hj,ht⟩ : ∃ j ∈ D, topTag (p j) := by
      by_contra! hx
      exact hd (mem_filter.mpr ⟨mem_univ _,hf,hx⟩)
    have hf' : fixed A D p = points A := by
      apply Subset.antisymm (fixed_sub _ _ _)
      exact fun i hi => mem_biUnion.mpr ⟨j,hj,by rwa [mask_top h ha ht]⟩
    rw [hf']
    apply card_le_one.mpr
    intro s hs t ht'
    obtain ⟨a,ha',rfl⟩ := mem_image.mp hs
    obtain ⟨b,hb',rfl⟩ := mem_image.mp ht'
    rw [union_eq_right.mpr (row_points ha'),union_eq_right.mpr (row_points hb')]
  · have hd : p ∉ active D := fun he => hf (mem_filter.mp he).2.1
    simp [hf,hd]

end FranklMix

end

/-
# Size of the product for one or more labels

An active permutation contributes at most m choices and an inactive
one contributes at most one. There is equality in the product bound
for singleton tags. Their common volume strictly exceeds all others.
-/
noncomputable section
namespace FranklMix
open Finset FranklTight
open scoped Classical

variable {α : Type*} [DecidableEq α] {m : ℕ}
  {A : Finset (Finset α)} {D : Finset (Index m)}

def origin (m : ℕ) : Index m := ⟨0,by omega⟩
def size (m : ℕ) : ℕ := m ^ #(active {origin m})

lemma max_one (ha : #A = m) (j : Index m) (p : Order m) :
    #(cell A {j} p) = if p ∈ active {j} then m else 1 := by
  have e : p ∈ active {j} ↔ (p j).val < 2*m := by
    simp [active,free,topTag]
    omega
  simp only [cell_one, e]
  split <;> simp [ha]

lemma max_product (D : Finset (Index m)) :
    (∏ p : Order m, if p ∈ active D then m else 1) = m ^ #(active D) := by
  rw [← prod_filter]
  simp

lemma cell_product (h : Rare A) (ha : #A = m) (D : Finset (Index m)) :
    (∏ p : Order m, #(cell A D p)) ≤ m ^ #(active D) := by
  rw [← max_product]
  exact prod_le_prod' (fun p _ => cell_size h ha D p)

lemma product_one (ha : #A = m) (j : Index m) :
    (∏ p : Order m, #(cell A {j} p)) = size m := by
  simp_rw [max_one ha]
  rw [max_product, same_one j (origin m)]
  rfl

lemma active_pos (hm : 0 < m) : 0 < #(active {origin m}) := by
  apply card_pos.mpr
  refine ⟨1,?_⟩
  have hs : ((1:Order m) (origin m)).val < 2*m := by change 0 < 2*m; omega
  exact mem_filter.mpr ⟨mem_univ _,⟨origin m,mem_singleton_self _,hs⟩,
    fun x hx ht => hs.not_ge (by rw [mem_singleton.mp hx] at ht; exact ht.1)⟩

lemma size_gt (hm : 1 < m) : 1 < size m :=
  one_lt_pow₀ hm (active_pos (by omega : 0 < m)).ne'

lemma product_smaller (hm : 1 < m) (h : Rare A) (ha : #A = m) (hn : #D ≠ 1) :
    (∏ p : Order m, #(cell A D p)) < size m := by
  apply (cell_product h ha D).trans_lt
  apply Nat.pow_lt_pow_right hm
  by_cases hd : #D = 0
  · have e : active D = ∅ := by simp [active,free,card_eq_zero.mp hd]
    rw [e,card_empty]
    exact active_pos (by omega)
  exact all_smaller (by omega) _ (by omega)

lemma volume_one (ha : #A = m) (j : Index m) :
    volume (cell A {j}) = (size m:ℝ) := by
  simp only [volume,← Nat.cast_prod,product_one ha]

lemma volume_rest (hm : 1 < m) (h : Rare A) (ha : #A = m) (hn : #D ≠ 1) :
    volume (cell A D) ≤ ((size m-1 : ℕ):ℝ) := by
  simp only [volume,← Nat.cast_prod]
  exact_mod_cast Nat.le_sub_one_of_lt (product_smaller hm h ha hn)

end FranklMix

end

/-
# Exact balance of the singleton products

At each used point i a flexible block contributes count(i)/m.
The fixed contribution is an interval of length 4m − 2 count(i).
-/
noncomputable section
namespace FranklMix
open Finset FranklTight
open scoped Classical

variable {α : Type*} [DecidableEq α] {m : ℕ}
  {A : Finset (Finset α)} {i : α}

def frontWeight (k : ℕ) (j : Index m) : ℝ := if j.val < k then 1 else 0

lemma sum_frontWeight (p : Order m) {k : ℕ} (h : k ≤ 8*m+1) :
    ∑ j, frontWeight k (p j) = (k:ℝ) := by
  rw [Equiv.sum_comp p (frontWeight k)]
  simp [frontWeight,Index,Fin.card_filter_val_lt,min_eq_right h]

lemma one_freq (ha : #A = m) (h : Rare A) (hi : i ∈ points A) (p : Order m) (j : Index m) :
    freq (cell A {j} p) i = frontWeight (6*m-2*count A i) (p j) +
      frontWeight (2*m) (p j) * (freq A i - 1) := by
  rw [cell_one]
  have := h i
  by_cases hf : (p j).val < 2*m
  · have hk : (p j).val < 6*m-2*count A i := by omega
    simp [frontWeight,hf,hk]
  · rw [if_neg hf]
    have he : i ∈ mask A (p j) ↔ (p j).val < 6*m-2*count A i := by
      simp [mask,hi,le_of_not_gt hf]
    by_cases ht : (p j).val < 6*m-2*count A i <;>
      simp [frontWeight,hf,ht,freq,count,filter_singleton,he]

lemma mean_one (hm : 0 < m) (ha : #A = m) (h : Rare A) (hi : i ∈ points A) (p : Order m) :
    (∑ j, freq (cell A {j} p) i) = 4*(m:ℝ) := by
  simp_rw [one_freq ha h hi]
  rw [sum_add_distrib,← sum_mul,sum_frontWeight p (by omega),sum_frontWeight p (by omega)]
  have hl : 2*count A i ≤ 6*m := by have := h i; omega
  have hn : (m:ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  simp only [Nat.cast_sub hl,Nat.cast_mul,Nat.cast_ofNat,freq,ha]
  field_simp
  ring

lemma perm_two {x y a b : Index m} (h : x ≠ y) (he : a ≠ b) :
    ∃ p : Order m, p x = a ∧ p y = b := by
  let q := Equiv.swap x a
  have e : q x = a := by simp [q]
  have hy : a ≠ q y := by rw [← e]; exact q.injective.ne h
  refine ⟨(Equiv.swap (q y) b) * q,?_,by simp⟩
  change Equiv.swap (q y) b (q x) = a
  rw [e,Equiv.swap_apply_of_ne_of_ne hy he]

lemma one_separate (h : Rare A) (ha : #A = m) (hm : 0 < m) (hp : (points A).Nonempty)
    {x y : Index m} (hne : x ≠ y) :
    ∃ p : Order m, Disjoint (cell A {x} p) (cell A {y} p) := by
  let a : Index m := ⟨2*m,by omega⟩
  let b : Index m := ⟨8*m,by omega⟩
  have ne : a ≠ b := fun e => by have := congrArg Fin.val e; simp [a,b] at this; omega
  obtain ⟨p,px,py⟩ := perm_two hne ne
  have nt : ¬a.val < 2*m := by simp [a]
  have nf : ¬b.val < 2*m := by simp [b]; omega
  have ht : topTag a := by unfold topTag; simp [a]; omega
  have hl : mask A b = ∅ := by
    ext i
    simp [mask,b]
    omega
  refine ⟨p,?_⟩
  rw [cell_one,cell_one,px,py,if_neg nt,if_neg nf,mask_top h ha ht,hl]
  simpa using hp.ne_empty

end FranklMix

end

/-
# Overlapping panels without tag points

A point outside the original ground can have the wrong marginal.
Erase all tags. The union is still closed even when mixed panels
overlap. We will require disjointness only for the principal panels.
-/
noncomputable section
namespace FranklMix
open Finset FranklTight UnionClosed

variable {α J K : Type*} [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K] [DecidableEq α]
  {B : Finset J → K → Finset (Finset α)}

def box (s : K → Finset (Finset α)) := panel s (∅:Finset Empty)

def overlay (B : Finset J → K → Finset (Finset α)) :=
  univ.biUnion fun D => box (B D)

def principal (B : Finset J → K → Finset (Finset α)) :=
  univ.biUnion fun j => box (B {j})

def Apart (B : Finset J → K → Finset (Finset α)) :=
  ∀ x y, x ≠ y → ∃ k : K, Disjoint (B {x} k) (B {y} k)

omit [Fintype J] [DecidableEq J] in
lemma box_disjoint {s t : K → Finset (Finset α)} {k : K} (hd : Disjoint (s k) (t k)) :
    Disjoint (box s) (box t) := by
  rw [disjoint_left]
  intro v hv h
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
  obtain ⟨y,hy,e⟩ := mem_image.mp h
  have ey : y = x := pack_inj ∅ e
  subst y
  exact disjoint_left.mp hd (Fintype.mem_piFinset.mp hx k) (Fintype.mem_piFinset.mp hy k)

omit [Fintype J] [DecidableEq J] in
lemma box_apart (ha : Apart B) {x y : J} (h : x ≠ y) :
    Disjoint (box (B {x})) (box (B {y})) := by
  obtain ⟨_,hd⟩ := ha x y h
  exact box_disjoint hd

lemma overlay_closed (h : Stable B) : IsUnionClosed (overlay B) := by
  intro x hx y hy
  obtain ⟨D,_,hd⟩ := mem_biUnion.mp hx
  obtain ⟨E,_,he⟩ := mem_biUnion.mp hy
  obtain ⟨s,hs,rfl⟩ := mem_image.mp hd
  obtain ⟨t,ht,rfl⟩ := mem_image.mp he
  refine mem_biUnion.mpr ⟨D∪E,mem_univ _,mem_image.mpr ⟨fun k => s k ∪ t k,?_,?_⟩⟩
  · exact Fintype.mem_piFinset.mpr fun k => h D E k _ (Fintype.mem_piFinset.mp hs k)
      _ (Fintype.mem_piFinset.mp ht k)
  · rw [pack_join,empty_union]

omit [DecidableEq J] in
lemma principal_sub (B : Finset J → K → Finset (Finset α)) :
    principal B ⊆ overlay B := by
  intro v hv
  obtain ⟨j,_,h⟩ := mem_biUnion.mp hv
  exact mem_biUnion.mpr ⟨{j},mem_univ _,h⟩

omit [DecidableEq J] in
lemma principal_size (ha : Apart B) {R : ℕ} (hc : ∀ j, volume (B {j}) = (R:ℝ)) :
    #(principal B) = Fintype.card J * R := by
  have e (j : J) : #(box (B {j})) = R := by
    exact_mod_cast (panel_card (B {j}) (∅:Finset Empty)).trans (hc j)
  rw [principal,card_biUnion (fun _ _ _ _ h => box_apart ha h)]
  simp only [e,sum_const,card_univ,smul_eq_mul]

omit [DecidableEq J] in
lemma principal_hit (ha : Apart B) {R : ℕ} (hc : ∀ j, volume (B {j}) = (R:ℝ))
    (k : K) (a : α) (hs : ∀ j, (B {j} k).Nonempty) :
    (count (principal B) (.inl (k,a)):ℝ) = R * ∑ j, freq (B {j} k) a := by
  rw [count,principal,filter_biUnion,card_biUnion,Nat.cast_sum,mul_sum]
  · refine sum_congr rfl fun j _ => ?_
    rw [← hc j]
    exact panel_hit _ _ k a (hs j)
  · intro x _ y _ h
    exact (box_apart ha h).mono (filter_subset _ _) (filter_subset _ _)

omit [DecidableEq J] in
lemma overlay_extra {W : ℕ} (hc : ∀ D, #D ≠ 1 → #(box (B D)) ≤ W) :
    #(overlay B \ principal B) ≤ 2 ^ Fintype.card J * W := by
  let S := univ.filter fun D : Finset J => #D ≠ 1
  have h : overlay B \ principal B ⊆ S.biUnion fun D => box (B D) := by
    intro v hv
    obtain ⟨he,hp⟩ := mem_sdiff.mp hv
    obtain ⟨D,hd,e⟩ := mem_biUnion.mp he
    refine mem_biUnion.mpr ⟨D,mem_filter.mpr ⟨hd,?_⟩,e⟩
    intro hD
    obtain ⟨j,rfl⟩ := card_eq_one.mp hD
    exact hp (mem_biUnion.mpr ⟨j,mem_univ _,e⟩)
  have hs : #S ≤ 2 ^ Fintype.card J := by simpa using card_le_univ S
  calc
    _ ≤ _ := card_le_card h
    _ ≤ ∑ D ∈ S, #(box (B D)) := card_biUnion_le
    _ ≤ ∑ _D ∈ S, W := sum_le_sum fun D hD => hc D (mem_filter.mp hD).2
    _ = #S * W := by simp
    _ ≤ _ := Nat.mul_le_mul_right W hs

end FranklMix

end

/-
# Enough spare rows to correct all marginals

For the repeated product R is the size of a principal panel before
repetition. All omitted panels together cost at most D (R−1)^N.
Taking N large gives room for a quadratic factor in the cost.
-/
noncomputable section
namespace FranklMix
open Finset Filter Topology

lemma geometric_budget {R : ℕ} (hr : 1 < R) (C : ℕ) :
    ∃ N : ℕ, 0 < N ∧ C * N^2 * (R-1)^N < R^N := by
  have hp : 0 < (R:ℝ) := by positivity
  have hs : ((R-1:ℕ) : ℝ) / R < 1 := by
    rw [div_lt_one hp]
    exact_mod_cast (show R-1 < R by omega)
  have lim := (tendsto_pow_const_mul_const_pow_of_lt_one 2 (by positivity) hs).const_mul (C:ℝ)
  rw [mul_zero] at lim
  obtain ⟨N,hn,he⟩ := ((eventually_gt_atTop 0).and
    (lim.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1)))).exists
  change (C:ℝ) * (N^2 * (((R-1:ℕ) : ℝ)/R)^N) < 1 at he
  rw [div_pow,← mul_div_assoc,← mul_div_assoc,div_lt_iff₀ (pow_pos hp _),one_mul,← mul_assoc] at he
  exact ⟨N,hn,by exact_mod_cast he⟩

lemma correction_budget {R : ℕ} (hr : 1 < R) (D K : ℕ) :
    ∃ N h : ℕ, 0 < N ∧ 2 ≤ h ∧
      2 * (D * (R-1)^N + 1) < 2^h ∧
      2 * (N*K + 2) * h * (D * (R-1)^N + 1) < R^N := by
  let L := D + R + 2
  obtain ⟨N,hn,hs⟩ := geometric_budget hr (2 * (K+2) * L * (D+1))
  have hw : D * (R-1)^N + 1 ≤ (D+1)*(R-1)^N := by
    rw [add_mul,one_mul]
    exact Nat.add_le_add_left (one_le_pow₀ (by omega)) _
  have he : 1 + D + R*N < L*N := by
    have hd := Nat.mul_le_mul_left D hn
    unfold L
    nlinarith only [hd,hn]
  refine ⟨N,L*N,hn,by omega,?_,?_⟩
  · calc
      _ ≤ 2 * ((D+1)*(R-1)^N) := Nat.mul_le_mul_left 2 hw
      _ ≤ 2 * (2^D*(2^R)^N) :=
        Nat.mul_le_mul_left 2 (Nat.mul_le_mul D.lt_two_pow_self
          (Nat.pow_le_pow_left ((Nat.sub_le R 1).trans R.lt_two_pow_self.le) _))
      _ = 2^(1 + D + R*N) := by rw [pow_add,pow_add,pow_mul,pow_one,mul_assoc]
      _ < 2^(L*N) := Nat.pow_lt_pow_right (by decide) he
  · have hk : N*K + 2 ≤ N*(K+2) := by nlinarith
    calc
      _ ≤ 2 * (N*(K+2)) * (L*N) * ((D+1)*(R-1)^N) :=
        Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hk)) hw
      _ = 2 * (K+2) * L * (D+1) * N^2 * (R-1)^N := by ring
      _ < _ := hs

end FranklMix

end

/-
# Products whose marginal counts differ by a controllably small amount

We work with actual unions of products, so a row belonging to more than
one product is still counted only once. All active points come from the
base family. On the principal part they have exactly the same count.
-/
noncomputable section
namespace FranklMix
open Finset FranklTight UnionClosed
open scoped Classical

abbrev slot (m N : ℕ) := Fin N × Order m
abbrev space (α : Type*) (m N : ℕ) := (slot m N × α) ⊕ Empty

variable {α : Type*} [DecidableEq α] {m N : ℕ}
  {A : Finset (Finset α)}

def blend (A : Finset (Finset α)) (m N : ℕ) :=
  copies (cell (m:=m) A) N

lemma blend_points (A : Finset (Finset α)) (m N : ℕ) :
    points (overlay (blend A m N)) ⊆
      ((univ : Finset (slot m N)) ×ˢ points A).image Sum.inl := by
  rintro (⟨k,a⟩|e) h
  case inr => cases e
  obtain ⟨v,hv,ha⟩ := mem_biUnion.mp h
  obtain ⟨D,_,hd⟩ := mem_biUnion.mp hv
  obtain ⟨f,hf,he⟩ := mem_image.mp hd
  change Sum.inl (k,a) ∈ v at ha
  rw [← he,pack_left] at ha
  exact mem_image.mpr ⟨(k,a),mem_product.mpr
    ⟨mem_univ _,cell_sub (Fintype.mem_piFinset.mp hf k) ha⟩,rfl⟩

lemma ground_bound (A : Finset (Finset α)) (m N : ℕ) :
    #(points (overlay (blend A m N))) ≤ N * (Fintype.card (Order m) * #(points A)) := by
  apply (card_le_card (blend_points A m N)).trans
  apply card_image_le.trans
  rw [card_product,card_univ,Fintype.card_prod,Fintype.card_fin,mul_assoc]

structure Input (A : Finset (Finset α)) (m N : ℕ) : Prop where
  hm : 1 < m
  hn : 0 < N
  ha : #A = m
  hp : (points A).Nonempty
  rare : Rare A
  closed : IsUnionClosed A

lemma Input.apart (b : Input A m N) : Apart (blend A m N) := by
  intro x y hxy
  obtain ⟨p,he⟩ := one_separate b.rare b.ha (by have := b.hm; omega) b.hp hxy
  exact ⟨(⟨0,b.hn⟩,p),he⟩

lemma blend_size (ha : #A = m) (j : Index m) :
    volume (blend A m N {j}) = ((size m ^ N:ℕ) : ℝ) := by
  rw [blend,volume_copies,volume_one ha,Nat.cast_pow]

lemma Input.lower (b : Input A m N) :
    (8*m+1)*size m ^ N ≤ #(overlay (blend A m N)) := by
  have he := principal_size b.apart (blend_size b.ha)
  rw [Fintype.card_fin] at he
  exact he.ge.trans (card_le_card (principal_sub _))

lemma Input.extras (b : Input A m N) :
    #(overlay (blend A m N) \ principal (blend A m N)) ≤ 2^(8*m+1)*(size m-1)^N := by
  have hi : Fintype.card (Index m) = 8*m+1 := Fintype.card_fin _
  conv_rhs => rw [← hi]
  apply overlay_extra
  intro D hd
  have hz : 0 ≤ volume (cell A D) := prod_nonneg fun _ _ => Nat.cast_nonneg _
  have h := pow_le_pow_left₀ hz (volume_rest b.hm b.rare b.ha hd) N
  rw [← volume_copies _ N, ← panel_card _ (∅ : Finset Empty)] at h
  exact_mod_cast h

lemma Input.frequency (b : Input A m N) (k : slot m N) {i : α} (hi : i ∈ points A) :
    count (principal (blend A m N)) (.inl (k,i)) = 4*m*size m^N := by
  have hm : 0 < m := Nat.zero_lt_of_lt b.hm
  have ha : A.Nonempty := card_pos.mp (hm.trans_eq b.ha.symm)
  have he := principal_hit b.apart (blend_size b.ha) k i (fun j => cell_nonempty ha {j} k.2)
  simp only [blend,copies,mean_one hm b.ha b.rare hi,mul_comm _ (4 * (m:ℝ))] at he
  exact_mod_cast he

end FranklMix

end

/-
# Reduction to a strict counterexample with small frequency spread

The inequality in Near.room will pay for separate degree correction
at every active point. Neither the number of those points nor the
absolute spread of their degrees needs to be bounded.
-/
namespace FranklMix
open Finset FranklTight UnionClosed
open scoped Classical
universe u

variable {α : Type u} [DecidableEq α] {A : Finset (Finset α)} {m N : ℕ}

structure Near (A : Finset (Finset α)) (q w h : ℕ) : Prop where
  closed : IsUnionClosed A
  used : (points A).Nonempty
  width : ∀ i ∈ points A, q ≤ count A i ∧ count A i ≤ q+w
  copies : 2 ≤ h
  capacity : 2 * (w+1) < 2^h
  room : 2*q + 2*(#(points A)+2)*h*(w+1) < #A

lemma compare {B : Finset (Finset α)} (he : A ⊆ B) (i : α) :
    count A i ≤ count B i ∧ count B i ≤ count A i + #(B \ A) := by
  have hs := filter_subset_filter (fun s => i ∈ s) he
  refine ⟨card_le_card hs,?_⟩
  have hf : B.filter (i ∈ ·) \ A.filter (i ∈ ·) ⊆ B \ A := by
    intro x hx
    obtain ⟨h,h'⟩ := mem_sdiff.mp hx
    exact mem_sdiff.mpr ⟨(mem_filter.mp h).1,
      fun ha => h' (mem_filter.mpr ⟨ha,(mem_filter.mp h).2⟩)⟩
  have hl := card_le_card hf
  rw [card_sdiff_of_subset hs] at hl
  unfold count
  omega

lemma Input.width (b : Input A m N) (z : space α m N)
    (hz : z ∈ points (overlay (blend A m N))) :
    4*m*size m^N ≤ count (overlay (blend A m N)) z ∧
      count (overlay (blend A m N)) z ≤ 4*m*size m^N + 2^(8*m+1)*(size m-1)^N := by
  obtain ⟨⟨k,i⟩,he,rfl⟩ := mem_image.mp (blend_points A m N hz)
  have ht := compare (principal_sub (blend A m N)) (.inl (k,i))
  rw [b.frequency k (mem_product.mp he).2] at ht
  exact ⟨ht.1,ht.2.trans (Nat.add_le_add_left b.extras _)⟩

lemma Input.nonempty (b : Input A m N) :
    (points (overlay (blend A m N))).Nonempty := by
  obtain ⟨i,hi⟩ := b.hp
  let k : slot m N := (⟨0,b.hn⟩,1)
  refine ⟨Sum.inl (k,i),active_iff.mpr ?_⟩
  apply lt_of_lt_of_le _ (compare (principal_sub _) _).1
  rw [b.frequency k hi]
  have hm := b.hm
  have hr := size_gt hm
  positivity

theorem near_counterexample (ha : 1 < #A) (uc : IsUnionClosed A) (h : Rare A) :
    ∃ (β : Type u) (_ : DecidableEq β) (B : Finset (Finset β)) (q w h : ℕ), Near B q w h := by
  have hp : (points A).Nonempty := by
    by_contra hn
    have he : points A = ∅ := not_nonempty_iff_eq_empty.mp hn
    refine ha.not_ge (card_le_one.mpr ?_)
    intro s hs t ht
    have es := row_points hs
    have et := row_points ht
    rw [he,subset_empty] at es et
    exact es.trans et.symm
  let m := #A
  obtain ⟨N,H,hn,hh,ht,hr⟩ := correction_budget (size_gt ha)
    (2^(8*m+1)) (Fintype.card (Order m)*#(points A))
  let b : Input A m N := ⟨ha,hn,rfl,hp,h,uc⟩
  let B := overlay (blend A m N)
  refine ⟨space α m N,inferInstance,B,4*m*size m^N,2^(8*m+1)*(size m-1)^N,H,
    overlay_closed ((cell_stable uc).copies N),b.nonempty,b.width,hh,ht,?_⟩
  have he := Nat.mul_le_mul_right (2^(8*m+1)*(size m-1)^N+1)
    (Nat.mul_le_mul_right H (Nat.mul_le_mul_left 2
      (Nat.add_le_add_right (ground_bound A m N) 2)))
  apply lt_of_lt_of_le _ b.lower
  calc
    _ < 2*(4*m*size m^N) + size m^N := Nat.add_lt_add_left (he.trans_lt hr) _
    _ = _ := by ring

end FranklMix

#print axioms FranklMix.near_counterexample

/-
# Translation-invariant ideals of nonempty sets

The construction only uses finite group translation. The group is a
set of indices, unrelated to the original union-closed family.
-/
noncomputable section
namespace FranklFill
open Finset FranklTight

variable {G : Type*} [DecidableEq G] {D : Finset (Finset G)}

def Down (D : Finset (Finset G)) :=
  ∀ s ∈ D, ∀ t ⊆ s, t.Nonempty → t ∈ D

def dots (U : Finset G) : Finset (Finset G) := U.image fun x => {x}

lemma mem_dots {U s : Finset G} : s ∈ dots U ↔ ∃ i ∈ U, ({i} : Finset G) = s := mem_image

lemma down_dots (U : Finset G) : Down (dots U) := by
  intro s hs t ht hn
  obtain ⟨i,hi,rfl⟩ := mem_dots.mp hs
  exact mem_dots.mpr ⟨i,hi,((subset_singleton_iff.mp ht).resolve_left hn.ne_empty).symm⟩

lemma count_dots {U : Finset G} {i : G} (hi : i ∈ U) : count (dots U) i = 1 := by
  have e : (dots U).filter (i ∈ ·) = {{i}} := by
    ext t
    rw [mem_filter,mem_singleton]
    constructor
    · rintro ⟨ht,hit⟩
      obtain ⟨j,_,rfl⟩ := mem_dots.mp ht
      rw [mem_singleton.mp hit]
    · rintro rfl
      exact ⟨mem_dots.mpr ⟨i,hi,rfl⟩,mem_singleton_self _⟩
  rw [count,e,card_singleton]

lemma card_dots (U : Finset G) : #(dots U) = #U := by
  exact card_image_of_injective U (fun _ _ h => singleton_injective h)

variable [AddCommGroup G]

def shift (a : G) (s : Finset G) := s.image (a + ·)

lemma mem_shift {a i : G} {s : Finset G} : i ∈ shift a s ↔ -a + i ∈ s := by
  simp only [shift,mem_image]
  constructor
  · rintro ⟨x,hx,rfl⟩
    simpa using hx
  · exact fun h => ⟨_,h,add_neg_cancel_left _ _⟩

@[simp] lemma shift_zero (s : Finset G) : shift 0 s = s := by simp [shift]
@[simp] lemma shift_shift (a b : G) (s : Finset G) :
    shift a (shift b s) = shift (a+b) s := by
  simp only [Function.comp_def,shift,image_image,add_assoc]

@[simp] lemma card_shift (a : G) (s : Finset G) : #(shift a s) = #s :=
  card_image_of_injective _ (add_right_injective a)

lemma shift_inj (a : G) : Function.Injective (shift a) := by
  intro x y h
  simpa using congrArg (shift (-a)) h

def Invariant (D : Finset (Finset G)) := ∀ s ∈ D, ∀ a : G, shift a s ∈ D

lemma Invariant.count_le (he : Invariant D) (x y : G) : count D x ≤ count D y := by
  apply card_le_card_of_injOn (shift (y-x))
  · intro s hs
    obtain ⟨hd,hx⟩ := mem_filter.mp hs
    exact mem_filter.mpr ⟨he s hd _,mem_shift.mpr (by simpa using hx)⟩
  · exact (shift_inj _).injOn

lemma Invariant.uniform (he : Invariant D) (x : G) : count D x = count D 0 :=
  le_antisymm (he.count_le x 0) (he.count_le 0 x)

variable [Fintype G]

structure Admissible (D : Finset (Finset G)) (t : ℕ) : Prop where
  down : Down D
  dots_mem : ∀ x : G, {x} ∈ D
  nonempty : ∀ s ∈ D, s.Nonempty
  invariant : Invariant D
  cap : count D 0 ≤ t

lemma base {t : ℕ} (ht : 0 < t) : Admissible (dots (univ : Finset G)) t := by
  refine ⟨down_dots _,fun x => mem_dots.mpr ⟨x,mem_univ _,rfl⟩,?_,?_,?_⟩
  · intro s hs
    obtain ⟨i,_,rfl⟩ := mem_dots.mp hs
    exact singleton_nonempty _
  · intro s hs a
    obtain ⟨i,_,rfl⟩ := mem_dots.mp hs
    exact mem_dots.mpr ⟨a+i,mem_univ _,by simp only [shift,image_singleton]⟩
  · rw [count_dots (mem_univ 0)]
    exact ht

end FranklFill

end

/-
# Moving finite ideals along injections
-/
namespace FranklFill
open Finset FranklTight

variable {G H : Type*} [DecidableEq G] [DecidableEq H]
  {D : Finset (Finset G)} {f : G → H}

def move (f : G → H) (D : Finset (Finset G)) : Finset (Finset H) :=
  D.image (image f)

omit [DecidableEq G] in
lemma move_card (hf : Function.Injective f) (D : Finset (Finset G)) : #(move f D) = #D :=
  card_image_of_injective _ (image_injective hf)

lemma move_count (hf : Function.Injective f) (D : Finset (Finset G)) (i : G) :
    count (move f D) (f i) = count D i := by
  rw [count,move,filter_image,card_image_of_injective _ (image_injective hf)]
  simp [mem_image,hf.eq_iff,count]

omit [DecidableEq G] in
lemma move_support {s : Finset H} (hs : s ∈ move f D) {i : H} (hi : i ∈ s) :
    ∃ x, f x = i := by
  obtain ⟨v,_,rfl⟩ := mem_image.mp hs
  obtain ⟨x,_,e⟩ := mem_image.mp hi
  exact ⟨x,e⟩

omit [DecidableEq G] in
lemma move_zero {i : H} (hi : ∀ x, f x ≠ i) (D : Finset (Finset G)) : count (move f D) i = 0 := by
  apply card_eq_zero.mpr
  ext s
  simp only [mem_filter,notMem_empty,iff_false,not_and]
  intro hs h
  obtain ⟨a,ha⟩ := move_support hs h
  exact hi a ha

omit [DecidableEq G] in
lemma Down.move (hd : Down D) (f : G → H) : Down (move f D) := by
  intro s hs t ht hn
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hs
  obtain ⟨u,hu,rfl⟩ := subset_image_iff.mp ht
  exact mem_image.mpr ⟨u,hd _ hv _ hu (by simpa using hn),rfl⟩

lemma count_union {E : Finset (Finset G)} (he : Disjoint D E) (i : G) :
    count (D ∪ E) i = count D i + count E i := by
  rw [count,filter_union,card_union_of_disjoint (he.mono (filter_subset _ _) (filter_subset _ _))]

end FranklFill

/-
# Packing shifts of missing sets

A maximal ideal under the cap misses its target degree by strictly
less than the group size. Otherwise an entire orbit fits.
-/
noncomputable section
namespace FranklFill
open Finset FranklTight
open scoped Classical

variable {G : Type*} [DecidableEq G] [AddCommGroup G] [Fintype G]
  {D : Finset (Finset G)} {t : ℕ}

lemma missing (h : count D 0 ≤ t) (ht : 2*t < 2^Fintype.card G) :
    ∃ s : Finset G, s.Nonempty ∧ s ∉ D := by
  by_contra! hn
  let F := (univ.erase (0:G)).powerset
  have lower : #F ≤ count D 0 := by
    apply card_le_card_of_injOn (insert (0:G))
    · intro s _
      exact mem_filter.mpr ⟨hn _ (insert_nonempty _ _),mem_insert_self _ _⟩
    · intro s hs v hv he
      have es := notMem_mono (mem_powerset.mp hs) (notMem_erase 0 univ)
      have ev := notMem_mono (mem_powerset.mp hv) (notMem_erase 0 univ)
      simpa only [erase_insert es, erase_insert ev] using congrArg (fun U => erase U 0) he
  have hp : 0 < Fintype.card G := Fintype.card_pos
  have e : 2^Fintype.card G = 2 * #F := by
    rw [show #F = 2^(Fintype.card G - 1) by
          unfold F; rw [card_powerset,card_erase_of_mem (mem_univ _),card_univ],
      ← pow_succ', Nat.sub_add_cancel hp]
  omega

def orbit (s : Finset G) : Finset (Finset G) := univ.image fun x : G => shift x s

lemma enlarge (h : Admissible D t) (ht : 2*t < 2^Fintype.card G)
    (hr : count D 0 + Fintype.card G ≤ t) :
    ∃ D' : Finset (Finset G), Admissible D' t ∧ #D < #D' := by
  let M := univ.filter fun s : Finset G => s.Nonempty ∧ s ∉ D
  have hm : M.Nonempty := by
    obtain ⟨s,hs,he⟩ := missing h.cap ht
    exact ⟨s,mem_filter.mpr ⟨mem_univ _,hs,he⟩⟩
  obtain ⟨s,hs,least⟩ := exists_min_image M card hm
  obtain ⟨hne,hnd⟩ := (mem_filter.mp hs).2
  refine ⟨D ∪ orbit s, ⟨?_,?_,?_,?_,?_⟩,?_⟩
  · intro v hv u hu hnu
    rcases mem_union.mp hv with e|e
    · exact mem_union.mpr (.inl (h.down v e u hu hnu))
    obtain ⟨a,_,rfl⟩ := mem_image.mp e
    by_cases he : u = shift a s
    · rwa [he]
    apply mem_union.mpr
    left
    have hl := lt_of_le_of_ne (card_le_card hu) (fun h => he (eq_of_subset_of_card_le hu h.ge))
    rw [card_shift] at hl
    by_contra hno
    apply hl.not_ge
    apply le_trans (least (shift (-a) u) ?_) (card_shift _ _).le
    apply mem_filter.mpr
    refine ⟨mem_univ _, hnu.image _,fun hh => hno ?_⟩
    simpa using h.invariant _ hh a
  · intro i
    exact mem_union.mpr (.inl (h.dots_mem i))
  · intro v hv
    rcases mem_union.mp hv with e|e
    · exact h.nonempty v e
    obtain ⟨a,_,rfl⟩ := mem_image.mp e
    exact hne.image _
  · intro v hv a
    rcases mem_union.mp hv with e|e
    · exact mem_union.mpr (.inl (h.invariant _ e a))
    obtain ⟨b,_,rfl⟩ := mem_image.mp e
    exact mem_union.mpr (.inr (mem_image.mpr ⟨a+b,mem_univ _,(shift_shift _ _ _).symm⟩))
  · have hl : #(orbit s) ≤ Fintype.card G := card_image_le.trans_eq card_univ
    rw [count,filter_union]
    exact card_union_le _ _ |>.trans ((Nat.add_le_add_left
      ((card_le_card (filter_subset _ _)).trans hl) _).trans hr)
  · apply card_lt_card
    exact (ssubset_iff_of_subset subset_union_left).mpr
      ⟨s,mem_union.mpr (.inr (mem_image.mpr ⟨0,mem_univ _,shift_zero _⟩)),hnd⟩

theorem fill_shifts (ht : 0 < t) (he : 2*t < 2^Fintype.card G) :
    ∃ D : Finset (Finset G), Admissible D t ∧ t - count D 0 < Fintype.card G := by
  let W := univ.filter fun D : Finset (Finset G) => Admissible D t
  have hw : W.Nonempty := ⟨_,mem_filter.mpr ⟨mem_univ _,base ht⟩⟩
  obtain ⟨D,hd,hm⟩ := exists_max_image W card hw
  have h := (mem_filter.mp hd).2
  refine ⟨D,h,?_⟩
  by_contra! hn
  have := h.cap
  obtain ⟨D',h',hl⟩ := enlarge h he (by omega)
  exact hl.not_ge (hm _ (mem_filter.mpr ⟨mem_univ _,h'⟩))

end FranklFill

end

/-
# Nonempty proper subsets with a prescribed common degree
-/
namespace FranklFill
open Finset FranklTight

variable {G H : Type*} [DecidableEq G] [DecidableEq H] {U : Finset G}
 {D : Finset (Finset G)} {t : ℕ}

/-- A family of allowed omissions on one block of clones. -/
structure IdealOn (U : Finset G) (D : Finset (Finset G)) (t : ℕ) : Prop where
  two : 2 ≤ #U
  proper : ∀ s ∈ D, s.Nonempty ∧ s ⊂ U
  down : Down D
  singles : ∀ i ∈ U, {i} ∈ D
  degree : ∀ i ∈ U, count D i = t

lemma IdealOn.card_le (h : IdealOn U D t) : #D ≤ #U * t := by
  let f := fun i : G => D.filter (i ∈ ·)
  have he : D ⊆ U.biUnion f := by
    intro s hs
    obtain ⟨⟨i,hi⟩,hu⟩ := h.proper _ hs
    exact mem_biUnion.mpr ⟨i,hu.1 hi,mem_filter.mpr ⟨hs,hi⟩⟩
  calc
    _ ≤ _ := card_le_card he
    _ ≤ ∑ i ∈ U, #(f i) := card_biUnion_le
    _ = ∑ _i ∈ U, t := sum_congr rfl (fun i hi => h.degree i hi)
    _ = #U * t := by simp

lemma IdealOn.move {f : G → H} (h : IdealOn U D t) (hf : Function.Injective f) :
    IdealOn (U.image f) (move f D) t := by
  refine ⟨by rw [card_image_of_injective _ hf]; exact h.two,?_,h.down.move f,?_,?_⟩
  · intro s hs
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hs
    obtain ⟨hne,hp⟩ := h.proper _ ha
    exact ⟨hne.image _,(image_ssubset_image hf).mpr hp⟩
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact mem_image.mpr ⟨_,h.singles _ hi,image_singleton _ _⟩
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    rw [move_count hf,h.degree _ hi]

theorem dot_ideal (h : 2 ≤ #U) : IdealOn U (dots U) 1 := by
  refine ⟨h,?_,down_dots U,fun x hx => mem_dots.mpr ⟨x,hx,rfl⟩,fun _ hi => count_dots hi⟩
  intro s hs
  obtain ⟨i,hi,rfl⟩ := mem_dots.mp hs
  exact ⟨singleton_nonempty _,ssubset_iff_of_subset (singleton_subset_iff.mpr hi) |>.mpr (by
    by_contra he
    have hs : U ⊆ {i} := by
      intro x hx
      by_contra hh
      exact he ⟨x,hx,hh⟩
    exact (card_le_card hs).not_gt (by rw [card_singleton]; omega))⟩

end FranklFill

/-
# Filling the last gap by disjoint perfect matchings
-/
noncomputable section
namespace FranklFill
open Finset FranklTight

variable {G : Type*} [DecidableEq G] [AddCommGroup G]

def edge (x a : G) : Finset (Bool × G) := {(false,x),(true,x+a)}

lemma edge_inj {x y a b : G} (he : edge x a = edge y b) : x = y ∧ a = b := by
  have hx : (false,x) ∈ edge y b := he ▸ by simp [edge]
  have hy : (true,x+a) ∈ edge y b := he ▸ by simp [edge]
  simp only [edge,mem_insert,mem_singleton,Prod.mk.injEq,Bool.false_eq_true,Bool.true_eq_false,
    false_and,true_and,false_or,or_false] at hx hy
  exact ⟨hx,add_left_cancel (hx ▸ hy)⟩

lemma edge_size (x a : G) : #(edge x a) = 2 := by simp [edge]

variable [Fintype G]

def links (R : Finset G) : Finset (Finset (Bool × G)) :=
  (univ ×ˢ R).image fun p => edge p.1 p.2

lemma mem_links {R : Finset G} {s : Finset (Bool × G)} :
    s ∈ links R ↔ ∃ x a, a ∈ R ∧ edge x a = s := by
  simp [links]

lemma links_false (R : Finset G) (x : G) : count (links R) (false,x) = #R := by
  have e : (links R).filter ((false,x) ∈ ·) = R.image (edge x) := by
    ext s
    rw [mem_filter,mem_links,mem_image]
    constructor
    · rintro ⟨⟨y,a,ha,rfl⟩,h⟩
      have he : x = y := by simpa [edge] using h
      exact ⟨a,ha,by rw [he]⟩
    · rintro ⟨a,ha,rfl⟩
      exact ⟨⟨x,a,ha,rfl⟩,by simp [edge]⟩
  rw [count,e]
  exact card_image_of_injective _ (fun _ _ h => (edge_inj h).2)

lemma links_true (R : Finset G) (x : G) : count (links R) (true,x) = #R := by
  have e : (links R).filter ((true,x) ∈ ·) = R.image (fun a => edge (x-a) a) := by
    ext s
    rw [mem_filter,mem_links,mem_image]
    constructor
    · rintro ⟨⟨y,a,ha,rfl⟩,h⟩
      have he : x = y+a := by simpa [edge] using h
      exact ⟨a,ha,by simp [he]⟩
    · rintro ⟨a,ha,rfl⟩
      exact ⟨⟨x-a,a,ha,rfl⟩,by simp [edge]⟩
  rw [count,e]
  exact card_image_of_injective _ (fun _ _ h => (edge_inj h).2)

lemma links_count (R : Finset G) (z : Bool × G) : count (links R) z = #R := by
  rcases z with ⟨_|_,x⟩
  · exact links_false R x
  · exact links_true R x

lemma avoid_links (D : Finset (Finset G)) (R : Finset G) (b : Bool) :
    Disjoint (move (Prod.mk b) D) (links R) := by
  rw [disjoint_left]
  intro s hs he
  obtain ⟨x,a,_,rfl⟩ := mem_links.mp he
  obtain ⟨i,hi⟩ := move_support hs (show (false,x) ∈ edge x a by simp [edge])
  obtain ⟨j,hj⟩ := move_support hs (show (true,x+a) ∈ edge x a by simp [edge])
  simp only [Prod.mk.injEq] at hi hj
  exact Bool.false_ne_true (hi.1.symm.trans hj.1)

end FranklFill

end

/-
# Two copies of the invariant ideal and the extra matchings
-/
noncomputable section
namespace FranklFill
open Finset FranklTight

variable {G : Type*} [DecidableEq G] [AddCommGroup G] [Fintype G]
  {t : ℕ} {D : Finset (Finset G)} {s : Finset (Bool × G)}

def tower (D : Finset (Finset G)) (R : Finset G) :=
  move (Prod.mk false) D ∪ move (Prod.mk true) D ∪ links R

omit [Fintype G] in
lemma sides_disjoint (h : Admissible D t) :
    Disjoint (move (Prod.mk false) D) (move (Prod.mk true) D) := by
  rw [disjoint_left]
  intro s hs hv
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hs
  obtain ⟨x,hx⟩ := h.nonempty _ hu
  obtain ⟨_,e⟩ := move_support hv (mem_image_of_mem (Prod.mk false) hx)
  simp at e

lemma tower_count (h : Admissible D t) (R : Finset G) (z : Bool × G) :
    count (tower D R) z = count D 0 + #R := by
  have hd := disjoint_union_left.mpr ⟨avoid_links D R false,avoid_links D R true⟩
  rw [tower,count_union hd,count_union (sides_disjoint h),links_count]
  rcases z with ⟨_|_,i⟩
  · rw [move_count (Prod.mk_right_injective _),move_zero (by simp),add_zero,h.invariant.uniform]
  · rw [move_zero (by simp),move_count (Prod.mk_right_injective _),zero_add,h.invariant.uniform]

lemma tower_has (h : Admissible D t) (R : Finset G) (z : Bool × G) : {z} ∈ tower D R := by
  rcases z with ⟨_|_,x⟩
  · exact mem_union.mpr (.inl (mem_union.mpr (.inl
      (mem_image.mpr ⟨_,h.dots_mem x,image_singleton _ _⟩))))
  · exact mem_union.mpr (.inl (mem_union.mpr (.inr
      (mem_image.mpr ⟨_,h.dots_mem x,image_singleton _ _⟩))))

lemma tower_down (h : Admissible D t) (R : Finset G) : Down (tower D R) := by
  intro v hv u hu hn
  rcases mem_union.mp hv with he|he
  · rcases mem_union.mp he with he|he
    · exact mem_union.mpr (.inl (mem_union.mpr (.inl (h.down.move _ v he _ hu hn))))
    · exact mem_union.mpr (.inl (mem_union.mpr (.inr (h.down.move _ v he _ hu hn))))
  obtain ⟨x,a,_,rfl⟩ := mem_links.mp he
  by_cases e : u = edge x a
  · rwa [e]
  have hl := lt_of_le_of_ne (card_le_card hu) (fun hh => e (eq_of_subset_of_card_le hu hh.ge))
  rw [edge_size] at hl
  have hp := card_pos.mpr hn
  obtain ⟨i,rfl⟩ := card_eq_one.mp (show #u = 1 by omega)
  exact tower_has h R i

lemma tower_proper (h : Admissible D t) (hg : 2 ≤ Fintype.card G)
    {R : Finset G} (hs : s ∈ tower D R) : s.Nonempty ∧ s ⊂ univ := by
  have he : 0 < #s ∧ #s ≤ Fintype.card G := by
    rcases mem_union.mp hs with he|he
    · rcases mem_union.mp he with he|he <;> obtain ⟨v,hv,rfl⟩ := mem_image.mp he <;>
        exact ⟨card_pos.mpr ((h.nonempty _ hv).image _),card_image_le.trans (card_le_univ _)⟩
    obtain ⟨x,a,_,rfl⟩ := mem_links.mp he
    rw [edge_size]
    exact ⟨by decide,hg⟩
  refine ⟨card_pos.mp he.1,subset_univ _,fun hl => ?_⟩
  have ht := card_le_card hl
  rw [card_univ,Fintype.card_prod,Fintype.card_bool] at ht
  omega

theorem ideal_product (hg : 2 ≤ Fintype.card G) (ht : 0 < t)
    (he : 2*t < 2^Fintype.card G) :
    ∃ S : Finset (Finset (Bool × G)), IdealOn univ S t := by
  obtain ⟨D,h,hd⟩ := fill_shifts ht he
  obtain ⟨R,_,hr⟩ := exists_subset_card_eq
    (s:=univ) (show t - count D 0 ≤ #(univ:Finset G) by rw [card_univ]; exact hd.le)
  refine ⟨tower D R,?_,fun _ hs => tower_proper h hg hs,tower_down h R,
    fun z _ => tower_has h R z,?_⟩
  · rw [card_univ,Fintype.card_prod,Fintype.card_bool]
    omega
  · intro z _
    rw [tower_count h,hr,Nat.add_sub_of_le h.cap]

end FranklFill

end

/-
# Fit the required total by padding one degree-one ideal

Different blocks are independent. On the block whose target is one
we may use any number of singletons, at least two.
-/
noncomputable section
namespace FranklFill
open Finset FranklTight
open scoped Classical

lemma single_ideal {h t : ℕ} (hh : 2 ≤ h) (ht : 0 < t) (he : 2*t < 2^h) :
    ∃ (U : Finset ℕ) (D : Finset (Finset ℕ)), IdealOn U D t ∧ #D ≤ 2*h*t := by
  let : NeZero h := ⟨by omega⟩
  let G := Bool × ZMod h
  obtain ⟨S,hS⟩ := ideal_product (G:=ZMod h) (by rw [ZMod.card]; exact hh) ht
    (by rw [ZMod.card]; exact he)
  let f : G → ℕ := fun a => (Fintype.equivFin G a).val
  have hf : Function.Injective f := Fin.val_injective.comp (Fintype.equivFin G).injective
  refine ⟨_,_,hS.move hf,?_⟩
  rw [move_card hf]
  have hm := hS.card_le
  rw [card_univ,Fintype.card_prod,Fintype.card_bool,ZMod.card] at hm
  exact hm

variable {α : Type*} [DecidableEq α] {V : Finset α} {a : α} {f : α → ℕ}
  {L w h : ℕ}

theorem allocate (ha : a ∈ V) (hf : f a = 1) (hp : ∀ i ∈ V, 1 ≤ f i ∧ f i ≤ w+1)
    (hh : 2 ≤ h) (hw : 2*(w+1) < 2^h) (hl : 2*#V*h*(w+1) + 2 ≤ L) :
    ∃ (U : α → Finset ℕ) (D : α → Finset (Finset ℕ)),
      (∀ i ∈ V, IdealOn (U i) (D i) (f i)) ∧ ∑ i ∈ V, #(D i) = L := by
  have all (i : α) : ∃ (U : Finset ℕ) (D : Finset (Finset ℕ)),
      i ∈ V → IdealOn U D (f i) ∧ #D ≤ 2*h*(w+1) := by
    by_cases hi : i ∈ V
    · obtain ⟨u,d,h1,h2⟩ := single_ideal hh (hp _ hi).1
        ((Nat.mul_le_mul_left _ (hp _ hi).2).trans_lt hw)
      exact ⟨u,d,fun _ => ⟨h1,h2.trans (Nat.mul_le_mul_left _ (hp _ hi).2)⟩⟩
    · exact ⟨∅,∅,fun h' => (hi h').elim⟩
  choose U D H using all
  let r := ∑ i ∈ V.erase a, #(D i)
  have hr : r ≤ 2*#V*h*(w+1) := by
    calc
      _ ≤ ∑ _i ∈ V.erase a, 2*h*(w+1) :=
        sum_le_sum fun i hi => (H _ (mem_of_mem_erase hi)).2
      _ = #(V.erase a)*(2*h*(w+1)) := by simp
      _ ≤ #V * (2*h*(w+1)) := Nat.mul_le_mul_right _ (card_le_card (erase_subset _ _))
      _ = _ := by ring
  let P := range (L-r)
  have hn : 2 ≤ #P := by unfold P; rw [card_range]; omega
  refine ⟨Function.update U a P,Function.update D a (dots P),?_,?_⟩
  · intro i hi
    by_cases he : i = a
    · subst i
      simpa only [Function.update_self,hf] using dot_ideal hn
    · simpa only [Function.update_of_ne he] using (H i hi).1
  · rw [← add_sum_erase _ _ ha,Function.update_self,card_dots]
    have he : ∑ i ∈ V.erase a, #(Function.update D a (dots P) i) = r := by
      apply sum_congr rfl
      intro i hi
      rw [Function.update_of_ne (mem_erase.mp hi).1]
    rw [he,show #P = L-r from card_range _, Nat.sub_add_cancel (by omega)]

end FranklFill

#print axioms FranklFill.allocate

end

/-
# Duplicating points into disjoint blocks of clones

A base row contains all or none of each block. The auxiliary rows
will split exactly one block, so they cannot collide with base rows.
-/
namespace FranklFill
open Finset FranklTight UnionClosed
variable {α : Type*} [DecidableEq α]
  {U : α → Finset ℕ} {V : Finset α} {A : Finset (Finset α)}
  {D : α → Finset (Finset ℕ)} {f : α → ℕ} {i : α} {j : ℕ} {s : Finset α}

def clone (U : α → Finset ℕ) (s : Finset α) : Finset (α × ℕ) :=
  s.biUnion fun i => (U i).image (Prod.mk i)

def old (U : α → Finset ℕ) (A : Finset (Finset α)) := A.image (clone U)

def Valid (V : Finset α) (U : α → Finset ℕ) (D : α → Finset (Finset ℕ)) (f : α → ℕ) :=
  ∀ i ∈ V, IdealOn (U i) (D i) (f i)

lemma mem_clone : (i,j) ∈ clone U s ↔ i ∈ s ∧ j ∈ U i := by simp [clone]

lemma clone_join (U : α → Finset ℕ) (s t : Finset α) :
    clone U (s ∪ t) = clone U s ∪ clone U t := by
  simp [clone,union_biUnion]

lemma clone_mono (hs : s ⊆ V) : clone U s ⊆ clone U V := by
  rintro ⟨i,j⟩ h
  exact mem_clone.mpr ((mem_clone.mp h).imp_left (@hs i))

lemma old_closed (uc : IsUnionClosed A) (U : α → Finset ℕ) : IsUnionClosed (old U A) := by
  intro a ha b hb
  obtain ⟨s,hs,rfl⟩ := mem_image.mp ha
  obtain ⟨t,ht,rfl⟩ := mem_image.mp hb
  exact mem_image.mpr ⟨_,uc _ hs _ ht,clone_join U s t⟩

lemma Valid.inj (v : Valid (points A) U D f) :
    Set.InjOn (clone U) (A : Set (Finset α)) := by
  intro s hs t ht he
  have h (i : α) (hi : i ∈ points A) : i ∈ s ↔ i ∈ t := by
    have hb := (v i hi).two
    obtain ⟨j,hj⟩ := card_pos.mp (show 0 < #(U i) by omega)
    simpa only [mem_clone,hj,and_true] using
      (show (i,j) ∈ clone U s ↔ (i,j) ∈ clone U t by rw [he])
  exact Subset.antisymm (fun i hi => (h i (row_points hs hi)).mp hi)
    (fun i hi => (h i (row_points ht hi)).mpr hi)

lemma Valid.old_card (v : Valid (points A) U D f) : #(old U A) = #A :=
  card_image_iff.mpr v.inj

lemma Valid.old_count (v : Valid (points A) U D f) (hj : j ∈ U i) :
    count (old U A) (i,j) = count A i := by
  rw [count,old,filter_image,card_image_iff.mpr (v.inj.mono (coe_subset.mpr (filter_subset _ _)))]
  simp [mem_clone,hj,count]

def omissions (V : Finset α) (D : α → Finset (Finset ℕ)) :=
  V.biUnion fun i => move (Prod.mk i) (D i)

variable {o : Finset (α × ℕ)}

lemma mem_omissions : o ∈ omissions V D ↔
    ∃ i ∈ V, ∃ t ∈ D i, t.image (Prod.mk i) = o := by
  simp only [omissions,mem_biUnion,move,mem_image]

lemma Valid.down (v : Valid V U D f) : Down (omissions V D) := by
  intro s hs t ht hn
  obtain ⟨x,hx,he⟩ := mem_biUnion.mp hs
  exact mem_biUnion.mpr ⟨x,hx,(v x hx).down.move _ _ he _ ht hn⟩

lemma Valid.dots (v : Valid V U D f) {x : α × ℕ} (hx : x ∈ clone U V) : {x} ∈ omissions V D := by
  rcases x with ⟨a,b⟩
  obtain ⟨ha,hb⟩ := mem_clone.mp hx
  exact mem_omissions.mpr ⟨a,ha,_,(v a ha).singles b hb,image_singleton _ _⟩

lemma Valid.subset (v : Valid V U D f) (ho : o ∈ omissions V D) : o ⊆ clone U V := by
  obtain ⟨a,ha,t,ht,rfl⟩ := mem_omissions.mp ho
  intro x hx
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hx
  exact mem_clone.mpr ⟨ha,((v _ ha).proper _ ht).2.1 hb⟩

lemma Valid.apart (v : Valid V U D f) {x y : α} (hx : x ∈ V) (hxy : x ≠ y) :
    Disjoint (move (Prod.mk x) (D x)) (move (Prod.mk y) (D y)) := by
  rw [disjoint_left]
  intro o ho he
  obtain ⟨s,hs,rfl⟩ := mem_image.mp ho
  obtain ⟨b,hb⟩ := ((v x hx).proper _ hs).1
  obtain ⟨_,e⟩ := move_support he (mem_image_of_mem (Prod.mk x) hb)
  exact hxy (congrArg Prod.fst e.symm)

lemma Valid.omission_card (v : Valid V U D f) :
    #(omissions V D) = ∑ i ∈ V, #(D i) := by
  rw [omissions,card_biUnion (fun _ hx _ _ he => v.apart hx he)]
  exact sum_congr rfl fun _ _ => move_card (Prod.mk_right_injective _) _

lemma Valid.omission_count (v : Valid V U D f) (hi : i ∈ V) (hj : j ∈ U i) :
    count (omissions V D) (i,j) = f i := by
  rw [count,omissions,filter_biUnion,card_biUnion]
  · rw [sum_eq_single_of_mem i hi]
    · exact (move_count (Prod.mk_right_injective i) _ j).trans ((v i hi).degree _ hj)
    · intro k _ hk
      exact move_zero (fun _ e => hk (congrArg Prod.fst e)) _
  · intro _ hx _ _ he
    exact (v.apart hx he).mono (filter_subset _ _) (filter_subset _ _)

end FranklFill

/-
# Extending a union-closed family with complements of an ideal

The top row is already present. All unions involving a new row are
either the top or another new row, since taking the union can only
shrink the set of missing points.
-/
namespace FranklFill
open Finset FranklTight UnionClosed

variable {α : Type*} [DecidableEq α] {A O : Finset (Finset α)} {V : Finset α}

lemma top_row (uc : IsUnionClosed A) (hp : (points A).Nonempty) : points A ∈ A := by
  obtain ⟨i,hi⟩ := hp
  obtain ⟨v,hv,_⟩ := mem_biUnion.mp hi
  suffices h : ∀ S ⊆ A, v ∪ S.biUnion id ∈ A by
    simpa only [show A.biUnion id = points A from rfl,union_eq_right.mpr (row_points hv)] using
      h A Subset.rfl
  intro S
  induction S using Finset.induction_on with
  | empty => simp [hv]
  | @insert u S _ ih =>
    intro hs
    obtain ⟨hu,hS⟩ := insert_subset_iff.mp hs
    rw [biUnion_insert,union_left_comm]
    exact uc _ hu _ (ih hS)

def extra (V : Finset α) (O : Finset (Finset α)) := O.image (fun o => V \ o)

lemma extra_inj (h : ∀ o ∈ O, o ⊆ V) :
    Set.InjOn (fun o => V \ o) (O : Set (Finset α)) := by
  intro s hs t ht e
  ext i
  dsimp only at e
  have he : i ∈ V \ s ↔ i ∈ V \ t := by rw [e]
  simp only [mem_sdiff] at he
  have hv := @h s hs i
  have hw := @h t ht i
  tauto

lemma extra_card (h : ∀ o ∈ O, o ⊆ V) : #(extra V O) = #O :=
  card_image_iff.mpr (extra_inj h)

lemma extra_count (h : ∀ o ∈ O, o ⊆ V) {i : α} (hi : i ∈ V) :
    count (extra V O) i + count O i = #O := by
  rw [count,extra,filter_image,
    card_image_iff.mpr ((extra_inj h).mono (coe_subset.mpr (filter_subset _ _)))]
  simp only [mem_sdiff,hi,true_and,count]
  rw [add_comm,card_filter_add_card_filter_not]

lemma extra_join (ho : Down O) (ht : V ∈ A) {s t : Finset α} (hs : s ∈ extra V O)
    (he : t ⊆ V) : s ∪ t ∈ A ∪ extra V O := by
  obtain ⟨o,h,rfl⟩ := mem_image.mp hs
  have e : V \ o ∪ t = V \ (o \ t) := by
    ext i
    simp only [mem_union,mem_sdiff]
    have := @he i
    tauto
  rw [e]
  by_cases hu : (o \ t).Nonempty
  · exact mem_union.mpr (.inr (mem_image.mpr ⟨_,ho _ h _ sdiff_subset hu,rfl⟩))
  · rw [not_nonempty_iff_eq_empty.mp hu,sdiff_empty]
    exact mem_union.mpr (.inl ht)

lemma extra_closed (uc : IsUnionClosed A) (hu : ∀ s ∈ A, s ⊆ V) (ht : V ∈ A)
    (ho : Down O) : IsUnionClosed (A ∪ extra V O) := by
  intro s hs t ht'
  rcases mem_union.mp hs with h|h <;> rcases mem_union.mp ht' with k|k
  · exact mem_union.mpr (.inl (uc s h t k))
  · rw [union_comm s]
    exact extra_join ho ht k (hu _ h)
  · exact extra_join ho ht h (hu _ k)
  · obtain ⟨o,_,rfl⟩ := mem_image.mp k
    exact extra_join ho ht h sdiff_subset

end FranklFill

/-
# Exact correction by adding complements

Each allowed omission splits exactly one block. Therefore a new
row cannot be an old one. The complements of singletons distinguish
the points, including clones of the same original point.
-/
namespace FranklFill
open Finset FranklTight UnionClosed
variable {α : Type*} [DecidableEq α] {U : α → Finset ℕ}
  {D : α → Finset (Finset ℕ)} {f : α → ℕ} {A : Finset (Finset α)}

def corrected (A : Finset (Finset α)) (U : α → Finset ℕ) (D : α → Finset (Finset ℕ)) :=
  old U A ∪ extra (clone U (points A)) (omissions (points A) D)

lemma Valid.disjoint (v : Valid (points A) U D f) :
    Disjoint (old U A) (extra (clone U (points A)) (omissions (points A) D)) := by
  rw [disjoint_left]
  intro w hw h
  obtain ⟨s,_,rfl⟩ := mem_image.mp hw
  obtain ⟨o,ho,e⟩ := mem_image.mp h
  obtain ⟨i,hi,t,ht,rfl⟩ := mem_omissions.mp ho
  obtain ⟨⟨a,ha⟩,he⟩ := (v _ hi).proper _ ht
  obtain ⟨b,hb,hbt⟩ := (ssubset_iff_of_subset he.1).mp he
  have hm : (i,b) ∈ clone U s := by
    rw [← e]
    exact mem_sdiff.mpr ⟨mem_clone.mpr ⟨hi,hb⟩,by simpa using hbt⟩
  have hn : (i,a) ∈ clone U s := mem_clone.mpr ⟨(mem_clone.mp hm).1,he.1 ha⟩
  rw [← e] at hn
  exact (mem_sdiff.mp hn).2 (mem_image_of_mem (Prod.mk i) ha)

lemma Valid.corrected_card (v : Valid (points A) U D f) :
    #(corrected A U D) = #A + ∑ i ∈ points A, #(D i) := by
  rw [corrected,card_union_of_disjoint v.disjoint,v.old_card,
    extra_card (fun _ ho => v.subset ho),v.omission_card]

lemma Valid.corrected_count (v : Valid (points A) U D f) {i : α} {b : ℕ}
    (hi : i ∈ points A) (hb : b ∈ U i) :
    count (corrected A U D) (i,b) + f i = count A i + ∑ i ∈ points A, #(D i) := by
  have he := extra_count (fun _ ho => v.subset ho) (mem_clone.mpr ⟨hi,hb⟩)
  rw [v.omission_count hi hb,v.omission_card] at he
  rw [corrected,count_union v.disjoint,v.old_count hb,add_assoc,he]

lemma old_sub {s : Finset (α × ℕ)} (hs : s ∈ old U A) : s ⊆ clone U (points A) := by
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hs
  exact clone_mono (row_points hx)

lemma corrected_sub : points (corrected A U D) ⊆ clone U (points A) := by
  intro x hx
  obtain ⟨s,hs,h⟩ := mem_biUnion.mp hx
  rcases mem_union.mp hs with hs|hs
  · exact old_sub hs h
  · obtain ⟨o,_,rfl⟩ := mem_image.mp hs
    exact (mem_sdiff.mp h).1

lemma Valid.corrected_closed (v : Valid (points A) U D f)
    (uc : IsUnionClosed A) (hp : (points A).Nonempty) :
    IsUnionClosed (corrected A U D) :=
  extra_closed (old_closed uc U) (fun _ hs => old_sub hs)
    (mem_image.mpr ⟨_,top_row uc hp,rfl⟩) v.down

lemma Valid.separating (v : Valid (points A) U D f) :
    Set.InjOn (col (corrected A U D)) (points (corrected A U D)) := by
  intro x hx y hy he
  let T := clone U (points A) \ {x}
  have ht : T ∈ corrected A U D :=
    mem_union.mpr (.inr (mem_image.mpr ⟨_,v.dots (corrected_sub hx),rfl⟩))
  by_contra h
  have yy : y ∈ T := mem_sdiff.mpr ⟨corrected_sub hy,by simpa using Ne.symm h⟩
  exact (mem_sdiff.mp ((same_row ht he).mpr yy)).2 (mem_singleton_self x)

end FranklFill

/-
# Fix the residue of the final size without changing point counts
-/
namespace FranklMix
open Finset FranklTight UnionClosed

variable {α : Type*} [DecidableEq α] {A : Finset (Finset α)} {q w h : ℕ}

lemma choose_parity (uc : IsUnionClosed A) (d : ℕ) :
    ∃ B : Finset (Finset α), IsUnionClosed B ∧
      (∀ i, count B i = count A i) ∧ points B = points A ∧ #A ≤ #B+1 ∧ #B%2 = d%2 := by
  by_cases hr : #A%2 = d%2
  · exact ⟨A,uc,fun _ => rfl,rfl,by omega,hr⟩
  by_cases he : ∅ ∈ A
  · have hn := card_erase_of_mem he
    have hp : 0 < #A := card_pos.mpr ⟨_,he⟩
    have hc (i : α) : count (A.erase ∅) i = count A i := by
      have ht : (A.erase ∅).filter (i ∈ ·) = A.filter (i ∈ ·) := by
        ext x
        rw [mem_filter,mem_filter,mem_erase]
        exact ⟨fun ht => ⟨ht.1.2,ht.2⟩,fun ht =>
          ⟨⟨fun e => by simpa [e] using ht.2,ht.1⟩,ht.2⟩⟩
      rw [count,ht]
    refine ⟨A.erase ∅,?_,hc,?_,by omega,by omega⟩
    · intro s hs t ht
      refine mem_erase.mpr ⟨?_,uc s (mem_erase.mp hs).2 t (mem_erase.mp ht).2⟩
      intro e
      apply (mem_erase.mp hs).1
      exact subset_empty.mp (show s ⊆ ∅ by rw [← e]; exact subset_union_left)
    · ext i
      rw [active_iff,hc,active_iff]
  · have hn := card_insert_of_notMem he
    have hc (i : α) : count (insert ∅ A) i = count A i := by simp [count,filter_insert]
    refine ⟨insert ∅ A,?_,hc,?_,by omega,by omega⟩
    · intro s hs t ht
      rcases mem_insert.mp hs with rfl|hs
      · simpa using ht
      rcases mem_insert.mp ht with rfl|ht
      · simpa using (mem_insert_of_mem hs : s ∈ insert ∅ A)
      exact mem_insert_of_mem (uc s hs t ht)
    · ext i
      rw [active_iff,hc,active_iff]

lemma Near.budget (b : Near A q w h) :
    ∃ (B : Finset (Finset α)) (a : α) (L K : ℕ),
      IsUnionClosed B ∧ a ∈ points B ∧
      (∀ i ∈ points B, count B a ≤ count B i ∧ count B i ≤ count B a + w) ∧
      2*#(points B)*h*(w+1) + 4 ≤ L ∧
      #B + L = 2*K ∧ count B a + L = K + 1 ∧ 3 < K ∧ K%2 = 1 := by
  obtain ⟨a,ha,hm⟩ := exists_min_image (points A) (count A) b.used
  obtain ⟨B,uc,hc,hp,hs,hr⟩ := choose_parity b.closed (count A a)
  have hd := b.width a ha
  have hw := b.room
  have he : 2*#(points A)*h*(w+1) + 4*h*(w+1) = 2*(#(points A)+2)*h*(w+1) := by ring
  have hh := b.copies
  have hb : 4*w+8 ≤ 4*h*(w+1) := by nlinarith
  have ht := hc a
  let L := #B - 2*count B a + 2
  let K := #B - count B a + 1
  refine ⟨B,a,L,K,uc,by rwa [hp],?_,?_,?_,?_,?_,?_⟩
  · intro i hi
    rw [hp] at hi
    rw [hc,hc]
    have := b.width i hi
    exact ⟨hm i hi,by omega⟩
  · rw [hp]
    unfold L
    omega
  all_goals dsimp only [L,K]; omega

end FranklMix

/-
# A separating regular realization of a prescribed omission count

We give a general correction lemma. The input with least degree needs
just one new omission per clone. This allows any larger final size.
-/
namespace FranklFill
open Finset FranklTight FranklMix UnionClosed FranklPosterior
universe u

variable {α : Type u} [DecidableEq α] {A : Finset (Finset α)}
  {K L w h q : ℕ} {a : α}

/-- M rows, K omissions per active point, no repeated active columns. -/
structure Realizes (A : Finset (Finset α)) (M K : ℕ) : Prop where
  closed : IsUnionClosed A
  separating : Set.InjOn (col A) (points A)
  card : #A = M
  degree : ∀ i ∈ points A, count A i + K = M

lemma realize (uc : IsUnionClosed A) (ha : a ∈ points A)
    (he : ∀ i ∈ points A, count A a ≤ count A i ∧ count A i ≤ count A a + w)
    (hh : 2 ≤ h) (hw : 2*(w+1) < 2^h) (hl : 2*#(points A)*h*(w+1) + 2 ≤ L)
    (hk : #A+1 = count A a + K) :
    ∃ B : Finset (Finset (α × ℕ)), Realizes B (#A + L) K := by
  let f (i : α) := count A i - count A a + 1
  have hf (i : α) (hi : i ∈ points A) : 1 ≤ f i ∧ f i ≤ w+1 := by
    have := he i hi
    unfold f
    omega
  obtain ⟨U,D,hv,hs⟩ := allocate ha (show f a = 1 by simp [f]) hf hh hw hl
  have v : Valid (points A) U D f := hv
  refine ⟨corrected A U D,v.corrected_closed uc ⟨a,ha⟩,v.separating,
    v.corrected_card.trans (by rw [hs]),?_⟩
  rintro ⟨i,j⟩ hi
  obtain ⟨hm,hj⟩ := mem_clone.mp (corrected_sub hi)
  have ht := v.corrected_count hm hj
  rw [hs] at ht
  have hm' := he i hm
  unfold f at ht
  omega

lemma regular_pair (b : Near A q w h) :
    ∃ (K : ℕ) (B C : Finset (Finset (α × ℕ))),
      3 < K ∧ K%2 = 1 ∧ Realizes B (2*K) K ∧ Realizes C (2*K-2) K := by
  obtain ⟨T,i,L,K,uc,hi,he,hl,hk,hc,hs,hr⟩ := b.budget
  have hn : #T + 1 = count T i + K := by omega
  obtain ⟨B,hB⟩ := realize uc hi he b.copies b.capacity
    (show 2*#(points T)*h*(w+1)+2 ≤ L by omega) hn
  obtain ⟨C,hC⟩ := realize uc hi he b.copies b.capacity
    (show 2*#(points T)*h*(w+1)+2 ≤ L-2 by omega) hn
  rw [hk] at hB
  rw [show #T + (L-2) = 2*K-2 by omega] at hC
  exact ⟨K,B,C,hs,hr,hB,hC⟩

theorem regular_from_failure [Nonempty α] (hn : ¬ UniformStatement α) :
    ∃ (β : Type u) (_ : DecidableEq β) (K : ℕ) (B C : Finset (Finset β)),
      3 < K ∧ K%2 = 1 ∧ Realizes B (2*K) K ∧ Realizes C (2*K-2) K := by
  unfold UniformStatement at hn
  push Not at hn
  obtain ⟨A,hne,uc,hrare⟩ := hn
  have rare : Rare A := by
    intro i
    have hh : (2:ℚ)*count A i < #A := by
      unfold count; linarith [hrare i]
    exact_mod_cast hh
  obtain ⟨F,hu,hr,hf,_⟩ := odd_size hne uc rare
  obtain ⟨β,inst,T,_,_,_,hb⟩ := near_counterexample (by omega : 1 < #F) hu hr
  exact ⟨β × ℕ,inferInstance,regular_pair hb⟩

end FranklFill

#print axioms FranklFill.realize
#print axioms FranklFill.regular_from_failure

/-
# A divisibility question on regular separating families

Here a balanced family has exactly half in every nonempty column.
The divisibility condition below is quantified universally over
finite families, as is the original conjecture.
-/
namespace FranklFill
open Finset FranklTight UnionClosed FranklPosterior
universe u

variable {α : Type u} [DecidableEq α] {A : Finset (Finset α)}

lemma has_point (ha : 1 < #A) : (points A).Nonempty := by
  by_contra hn
  have he : points A = ∅ := not_nonempty_iff_eq_empty.mp hn
  refine ha.not_ge (card_le_one.mpr ?_)
  intro s hs t ht
  have es := row_points hs
  have et := row_points ht
  rw [he,subset_empty] at es et
  exact es.trans et.symm

def Half (A : Finset (Finset α)) := ∀ i ∈ points A, 2 * count A i = #A

lemma Half.ceiling (h : Half A) : CeilingHalf A := by
  intro i
  by_cases hi : i ∈ points A
  · exact (h i hi).le
  rw [active_iff] at hi
  omega

lemma Realizes.half {K : ℕ} (h : Realizes A (2*K) K) : Half A := by
  intro i hi
  have := h.degree i hi
  rw [h.card]
  omega

lemma divides_of_frankl
    (frankl : ∀ (β : Type u) [DecidableEq β] [Nonempty β], UniformStatement β)
    (uc : IsUnionClosed A) (h : Half A) (ha : 2 < #A) : 4 ∣ #A := by
  obtain ⟨i,_⟩ := has_point (by omega : 1 < #A)
  let : Nonempty α := ⟨i⟩
  obtain ⟨k,hk⟩ := power_of_ceiling frankl (contains_empty (frankl α)
    (card_pos.mp (by omega)).ne_empty uc h.ceiling) uc h.ceiling
  rcases k with _|_|k
  · simp at hk; omega
  · simp at hk; omega
  rw [pow_succ,pow_succ] at hk
  omega

theorem frankl_iff_mod_four :
    (∀ (β : Type u) [DecidableEq β] [Nonempty β], UniformStatement β) ↔
    (∀ (β : Type u) [DecidableEq β] (B : Finset (Finset β)),
      IsUnionClosed B → Set.InjOn (col B) (points B) →
        (∀ i ∈ points B, 2 * #{s ∈ B | i ∈ s} = #B) → 2 < #B → 4 ∣ #B) := by
  constructor
  · intro f _ _ _ uc _ h ha
    exact divides_of_frankl f uc h ha
  · intro test β _ _
    by_contra h
    obtain ⟨γ,inst,K,B,_,hk,hp,he,_⟩ := regular_from_failure h
    have hdiv := test γ B he.closed he.separating he.half (by rw [he.card]; omega)
    rw [he.card] at hdiv
    omega

end FranklFill

#print axioms FranklFill.frankl_iff_mod_four
