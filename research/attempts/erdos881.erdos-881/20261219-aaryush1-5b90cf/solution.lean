import FormalConjectures.ErdosProblems.«881»

/-!
# An asymptotic basis of order 2002 with private targets at order 2003

This construction gives a negative answer in both the exact and at-most
conventions. The basis contains zero. Every nonzero member has a private
target which cannot be made in 2003 summands without that member.

The earlier disproof at order 17 is recorded in PALOMAR-2026-12-03-000121.
The public descriptions of lefttosolve2/open-math-agents PR 173921 and
issues 197502 and 297417 informed us of the private-target method and the
role of residues. The construction and Lean code here were developed
without consulting the earlier proof code.

The finite ingredients are extension of a symmetric sum-free subset of a
cyclic 2-group, a second moment estimate for dense sumsets of a small
sample, and preservation of a residue condition under random lifts.
At each stage two low summands cover all residues. Another 2000 high
summands cover the remaining multiple of the modulus. Any 2003-sum
for the private target requires at least 2000 high summands. The last
three must therefore include the prescribed member by sum-freeness.
-/

open Erdos881 Filter Finset
open scoped Pointwise
namespace OpenProblemsAttempt
noncomputable section

/-- The signed differences from any one point form a sum-free residue set. -/
def Sparse881 (M : ℕ) (A : Finset ℕ) : Prop :=
  ∀ a ∈ A, ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, x ≠ a → y ≠ a → z ≠ a →
    ¬ Nat.ModEq M (x+y) (z+a) ∧ ¬ Nat.ModEq M (x+y+z) (3*a)

abbrev Slot881 (h s : ℕ) := Option (Fin h) × Fin s

def Width881 (h D : ℕ) (i : Option (Fin h)) : ℕ :=
  match i with
  | none => 8*(h+1)*D
  | some _ => D

abbrev Sample881 (h s D : ℕ) := ∀ i : Slot881 h s, Fin (Width881 h D i.1)

def Hit881 {h s D : ℕ} (ω : Sample881 h s D) (x : ℕ) : Prop :=
  ∃ f : Option (Fin h) → Fin s, (∑ j, (ω (j, f j)).val) = x

def Miss881 {h s D : ℕ} (ω : Sample881 h s D) : Finset ℕ := by
  classical
  exact (Icc ((h+1)*D) (4*(h+1)*D)).filter (fun x => ¬ Hit881 ω x)

def Lift881 {I : Type} [Fintype I] (M : ℕ) (b : I → ℕ) {W : I → ℕ}
    (ω : ∀ i, Fin (W i)) : Finset ℕ := univ.image fun i => b i + M * (ω i).val

lemma monoAdd881 {A B : Set ℕ} (n : ℕ) (h : A ⊆ B) : n • A ⊆ n • B := by
  intro x hx
  obtain ⟨f,hf,he⟩ := Set.mem_nsmul_iff_sum.mp hx
  exact Set.mem_nsmul_iff_sum.mpr ⟨f, fun i => h (hf i), he⟩

lemma sumByCard881 {I : Type} [Fintype I] {A : Set ℕ} (f : I → ℕ) (hf : ∀ i, f i ∈ A) :
    ∑ i, f i ∈ Fintype.card I • A := by
  let e := Fintype.equivFin I
  exact Set.mem_nsmul_iff_sum.mpr ⟨fun i => f (e.symm i), fun i => hf _,
    Equiv.sum_comp e.symm f⟩

lemma sumByFinset881 {I : Type} (s : Finset I) {A : Set ℕ} (f : I → ℕ)
    (hf : ∀ i ∈ s, f i ∈ A) : ∑ i ∈ s, f i ∈ s.card • A := by
  have h := sumByCard881 (A := A) (fun i : s => f i) (fun i => hf _ i.property)
  simpa [Finset.sum_attach] using h

lemma asTriple881 {x : ℕ} {A : Set ℕ} (hx : x ∈ 3 • A) :
    ∃ a ∈ A, ∃ b ∈ A, ∃ c ∈ A, a+b+c=x := by
  obtain ⟨f,hf,he⟩ := Set.mem_nsmul_iff_sum.mp hx
  refine ⟨_, hf 0, _, hf 1, _, hf 2, ?_⟩
  simpa [Fin.sum_univ_succ, add_assoc] using he

lemma asPair881 {x a b : ℕ} {A : Set ℕ} (hx : x=a+b)
    (ha : a ∈ A) (hb : b ∈ A) : x ∈ 2 • A := by
  rw [hx, two_nsmul]
  exact Set.add_mem_add ha hb

lemma splitDense881 {w a : ℕ} {J K : Finset ℕ} (hJ : J.card < w) (hK : K.card < w)
    (hw : 4*w ≤ a) (hw' : a ≤ 6*w) :
    ∃ x ∈ Icc w (4*w), ∃ y ∈ Icc w (4*w), x ∉ J ∧ y ∉ K ∧ x+y=a := by
  let M := Icc (max w (a-4*w)) (min (4*w) (a-w))
  have hM : 2*w ≤ M.card := by unfold M; rw [Nat.card_Icc]; omega
  have hnot : ¬ M ⊆ J ∪ K.image (a-·) := by
    intro hsub
    have hc := (card_le_card hsub).trans (card_union_le J (K.image (a-·)))
    have hd : (K.image (a-·)).card ≤ K.card := card_image_le
    omega
  obtain ⟨x,hx,hx'⟩ := not_subset.mp hnot
  have h := mem_Icc.mp hx
  obtain ⟨hxJ,hxK⟩ := not_or.mp (mt mem_union.mpr hx')
  refine ⟨x, mem_Icc.mpr (by omega), a-x, mem_Icc.mpr (by omega), hxJ, ?_, by omega⟩
  intro hK'
  exact hxK (mem_image.mpr ⟨a-x, hK', by omega⟩)

namespace Completion881

section Basic
variable {R : Type} [CommRing R] [DecidableEq R]

def Tidy (E : Finset R) : Prop :=
  (∀ x ∈ E, -x ∈ E) ∧ (∀ x ∈ E, ∀ y ∈ E, x + y ∉ E)

omit [DecidableEq R] in
lemma Tidy.nozero {E : Finset R} (h : Tidy E) : 0 ∉ E :=
  fun he => h.2 0 he 0 he (by simpa using he)

lemma Tidy.negSum {E : Finset R} (h : Tidy E) {x : R} (hx : x ∈ E + E) :
    -x ∈ E + E := by
  obtain ⟨u,hu,v,hv,rfl⟩ := mem_add.mp hx
  exact mem_add.mpr ⟨_,h.1 u hu,_,h.1 v hv,by ring⟩

lemma sumMono {A B : Finset R} (h : A ⊆ B) : A + A ⊆ B + B := by
  intro x hx
  obtain ⟨u,hu,v,hv,e⟩ := mem_add.mp hx
  exact mem_add.mpr ⟨u,h hu,v,h hv,e⟩

lemma Tidy.union {E F : Finset R} (hE : Tidy E) (hF : Tidy F)
    (hEF : ∀ x ∈ E, ∀ y ∈ E, x+y ∉ F) (hFE : ∀ x ∈ F, ∀ y ∈ F, x+y ∉ E) :
    Tidy (E ∪ F) := by
  have mixed (x y : R) (hx : x ∈ E) (hy : y ∈ F) : x+y ∉ E ∪ F := by
    intro h
    rcases mem_union.mp h with h|h
    · exact hEF (-x) (hE.1 _ hx) (x+y) h (by simpa)
    · exact hFE (x+y) h (-y) (hF.1 _ hy) (by simpa)
  constructor
  · intro x hx
    exact mem_union.mpr ((mem_union.mp hx).imp (hE.1 x) (hF.1 x))
  intro x hx y hy
  rcases mem_union.mp hx with hx|hx <;> rcases mem_union.mp hy with hy|hy
  · exact fun h => (mem_union.mp h).elim (hE.2 x hx y hy) (hEF x hx y hy)
  · exact mixed x y hx hy
  · rw [add_comm]; exact mixed y x hy hx
  · exact fun h => (mem_union.mp h).elim (hFE x hx y hy) (hF.2 x hx y hy)

def expand (E : Finset R) (x : R) := E ∪ {x, -x}

lemma expandMem {E : Finset R} {x y : R} :
    y ∈ expand E x ↔ y ∈ E ∨ y = x ∨ y = -x := by simp only [expand, mem_union, mem_insert, mem_singleton]

lemma expandSub (E : Finset R) (x : R) : E ⊆ expand E x := subset_union_left

lemma expandSize (E : Finset R) (x : R) : (expand E x).card ≤ E.card+2 := by
  refine (card_union_le _ _).trans (Nat.add_le_add_left ?_ _)
  simpa using card_insert_le x ({-x} : Finset R)

lemma Tidy.addPair {E : Finset R} (h : Tidy E) (x : R)
    (hx : x ≠ 0) (h3 : 3*x ≠ 0) (hs : x ∉ E+E) (h2 : 2*x ∉ E) :
    Tidy (expand E x) := by
  apply h.union
  · constructor
    · simp only [mem_insert, mem_singleton]
      rintro _ (rfl | rfl) <;> simp
    simp only [mem_insert, mem_singleton]
    rintro _ (rfl | rfl) _ (rfl | rfl) (e|e)
    · apply hx; linear_combination e
    · apply h3; linear_combination e
    · apply hx; linear_combination -e
    · apply hx; linear_combination e
    · apply hx; linear_combination -e
    · apply hx; linear_combination e
    · apply h3; linear_combination -e
    · apply hx; linear_combination -e
  · intro y hy z hz ht
    simp only [mem_insert, mem_singleton] at ht
    rcases ht with e|e
    · exact hs (mem_add.mpr ⟨y,hy,z,hz,e⟩)
    · exact hs (mem_add.mpr ⟨_,h.1 _ hy,_,h.1 _ hz,by linear_combination -e⟩)
  · simp only [mem_insert, mem_singleton]
    rintro _ (rfl | rfl) _ (rfl | rfl) e
    · exact h2 (by rwa [two_mul])
    · exact h.nozero (by simpa using e)
    · exact h.nozero (by simpa using e)
    · exact h2 (by simpa [two_mul] using h.1 _ e)

def forbidden (E : Finset R) (x : R) : Finset R :=
  let A := insert 0 (E ∪ (E+E))
  insert (-x) (A ∪ A.image (x - ·) ∪ A.image (2*x - ·))

lemma forbiddenSize (E : Finset R) (x : R) :
    (forbidden E x).card ≤ 4*(E.card+1)^2 := by
  let A := insert 0 (E ∪ (E+E))
  have he : (E+E).card ≤ E.card * E.card := card_add_le
  have hA : A.card ≤ (E.card+1)^2 := by
    have h := card_insert_le 0 (E ∪ (E+E))
    unfold A
    nlinarith [card_union_le E (E+E)]
  unfold forbidden
  apply le_trans (card_insert_le _ _)
  have h1 : (A.image (x - ·)).card ≤ A.card := card_image_le
  have h2 : (A.image (2*x - ·)).card ≤ A.card := card_image_le
  have h3 := card_union_le A (A.image (x - ·))
  have h4 := card_union_le (A ∪ A.image (x - ·)) (A.image (2*x - ·))
  change (A ∪ A.image (x - ·) ∪ A.image (2*x - ·)).card + 1 ≤ _
  nlinarith

/-- Adjoin two opposite pairs so that x becomes a sum. -/
lemma Tidy.coverPair {E : Finset R} (h : Tidy E)
    (hthree : ∀ t : R, t ≠ 0 → 3*t ≠ 0) (x u : R) (hx : 2*x ∈ E)
    (h1 : u ∉ forbidden E x) (h2 : 2*u ∉ forbidden E x)
    (h3 : 3*u ∉ forbidden E x) :
    Tidy (expand (expand E u) (x-u)) := by
  let A := insert 0 (E ∪ (E+E))
  have hA : (0 : R) ∈ A := mem_insert_self _ _
  have hB : E ⊆ A := fun _ ht => mem_insert_of_mem (mem_union_left _ ht)
  have hC : E+E ⊆ A := fun _ ht => mem_insert_of_mem (mem_union_right _ ht)
  have hLeft : A ⊆ forbidden E x := fun _ ht =>
    mem_insert_of_mem (mem_union_left _ (mem_union_left _ ht))
  have hMid {s : R} (hs : s ∈ A) : x-s ∈ forbidden E x :=
    mem_insert_of_mem (mem_union_left _ (mem_union_right _ (mem_image_of_mem _ hs)))
  have hRight {s : R} (hs : s ∈ A) : 2*x-s ∈ forbidden E x :=
    mem_insert_of_mem (mem_union_right _ (mem_image_of_mem _ hs))
  have hX : x ∈ forbidden E x := by simpa using hMid hA
  have hXX : 2*x ∈ forbidden E x := by simpa using hRight hA
  have hu : u ≠ 0 := fun he => h1 (he ▸ hLeft hA)
  have hv : x-u ≠ 0 := fun he => h1 ((sub_eq_zero.mp he) ▸ hX)
  have hux : Tidy (expand E u) :=
    h.addPair u hu (hthree _ hu) (fun he => h1 (hLeft (hC he))) (fun he => h2 (hLeft (hB he)))
  have hx0 : x ∉ E := fun he => h.2 x he x he (by simpa [two_mul] using hx)
  have mixed (s t : R) (hs : s ∈ E) (ht : t=u ∨ t= -u) (he : s+t=x-u) : False := by
    rcases ht with ht|ht <;> rw [ht] at he
    · exact h2 ((show 2*u = x-s by linear_combination he) ▸ hMid (hB hs))
    · exact hx0 ((show x = s by linear_combination -he) ▸ hs)
  apply hux.addPair (x-u) hv (hthree _ hv)
  · intro he
    obtain ⟨s,hs,t,ht,hst⟩ := mem_add.mp he
    rcases expandMem.mp hs with hs|hs <;> rcases expandMem.mp ht with ht|ht
    · have eq : u = x-(s+t) := by linear_combination hst
      apply h1
      rw [eq]
      exact hMid (hC (mem_add.mpr ⟨s,hs,t,ht,rfl⟩))
    · exact mixed _ _ hs ht hst
    · exact mixed _ _ ht hs (by rwa [add_comm])
    · rcases hs with hs|hs <;> rcases ht with ht|ht <;> rw [hs,ht] at hst
      · exact h3 (by rw [show 3*u = x by linear_combination hst]; exact hX)
      · exact hv (by linear_combination -hst)
      · exact hv (by linear_combination -hst)
      · exact h1 (by rw [show u = -x by linear_combination -hst]; exact mem_insert_self _ _)
  · intro he
    rcases expandMem.mp he with h'|h'|h'
    · apply h2
      rw [show 2*u = 2*x-2*(x-u) by ring]
      exact hRight (hB h')
    · exact h3 (by rw [show 3*u = 2*x by linear_combination -h']; exact hXX)
    · exact h1 (by rw [show u = 2*x by linear_combination -h']; exact hXX)

end Basic

lemma numMul {n : ℕ} [NeZero n] (E : Finset (ZMod n)) (t : ℕ) (ht : 0 < t) :
    (univ.filter fun x : ZMod n => t*x ∈ E).card ≤ E.card*t := by
  conv_rhs => rw [← card_range t, ← card_product]
  let f (x : ZMod n) := ((t : ZMod n)*x, t*x.val/n)
  have pos := NeZero.pos n
  refine card_le_card_of_injOn f ?_ ?_
  · intro x hx
    exact mem_product.mpr ⟨(mem_filter.mp hx).2, mem_range.mpr
      ((Nat.div_lt_iff_lt_mul pos).mpr (Nat.mul_lt_mul_of_pos_left (ZMod.val_lt x) ht))⟩
  · intro x _ y _ he
    have h1 : (t : ZMod n)*x = (t : ZMod n)*y := congrArg Prod.fst he
    have h2 : t*x.val/n = t*y.val/n := congrArg Prod.snd he
    have h3 : (t*x.val)%n = (t*y.val)%n := by
      rw [← ZMod.val_natCast, ← ZMod.val_natCast, Nat.cast_mul, Nat.cast_mul,
          ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, h1]
    exact ZMod.val_injective n (Nat.eq_of_mul_eq_mul_left ht
      (by rw [← Nat.mod_add_div (t*x.val) n, h2, h3, Nat.mod_add_div]))

lemma selectAvoid {n : ℕ} [NeZero n] (E : Finset (ZMod n)) (x : ZMod n)
    (h : 100*(E.card+1)^2 < n) (j : ℕ) (hj : j < 4) :
    ∃ u : ZMod n, u ∈ (range (n/4)).image (fun k => ((4*k+j : ℕ) : ZMod n)) ∧
      u ∉ forbidden E x ∧ 2*u ∉ forbidden E x ∧ 3*u ∉ forbidden E x := by
  let F := forbidden E x
  let A (t : ℕ) := univ.filter (fun u : ZMod n => t*u ∈ F)
  let B := A 1 ∪ A 2 ∪ A 3
  let f (k : ℕ) := ((4*k+j : ℕ) : ZMod n)
  have hB : B.card ≤ 24*(E.card+1)^2 := by
    have hF : F.card ≤ 4*(E.card+1)^2 := forbiddenSize _ _
    have hA (t : ℕ) (ht : 0 < t) : (A t).card ≤ F.card*t := numMul F _ ht
    unfold B
    have h1 := hA 1 (by decide)
    have h2 := hA 2 (by decide)
    have h3 := hA 3 (by decide)
    have h4 := card_union_le (A 1) (A 2)
    have h5 := card_union_le (A 1 ∪ A 2) (A 3)
    omega
  have hc : ((range (n/4)).image f).card = n/4 := by
    rw [card_image_of_injOn, card_range]
    intro a ha b hb he
    have ha' := mem_range.mp ha
    have hb' := mem_range.mp hb
    have h' := congrArg ZMod.val he
    unfold f at h'
    rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at h'
    omega
  have hd : B.card < ((range (n/4)).image f).card := by
    have : 0 < (E.card + 1)^2 := by positivity
    rw [hc]
    omega
  obtain ⟨u,hu,he⟩ := exists_mem_notMem_of_card_lt_card hd
  refine ⟨u,hu,?_⟩
  simp only [B, A, mem_union, mem_filter, mem_univ, true_and, Nat.cast_one,
    Nat.cast_ofNat, one_mul, not_or] at he
  exact ⟨he.1.1,he.1.2,he.2⟩

lemma tripled {m : ℕ} (x : ZMod (2^m)) (hx : x ≠ 0) : 3*x ≠ 0 := by
  have h : IsUnit (3 : ZMod (2^m)) := by
    simpa only [Nat.cast_ofNat] using
      (ZMod.isUnit_iff_coprime 3 (2^m)).mpr ((show Nat.Coprime 3 2 by decide).pow_right m)
  exact fun he => hx (h.mul_right_inj.mp (he.trans (mul_zero _).symm))


/-- When choosing u, controlling its class modulo 4 controls the parity
of any new half. -/
lemma parityFour : ∀ x u y : ZMod 4,
    (u = 0 ∧ 2*x ≠ 0 ∨ u = 1 ∧ 2*x = 0) →
    (2*y = u ∨ 2*y = -u ∨ 2*y = x-u ∨ 2*y = -(x-u)) → u = 0 ∧ 2*y = 0 := by decide

lemma coverPart {m : ℕ} (φ : ZMod (2^m) →+* ZMod 4)
    (E : Finset (ZMod (2^m))) (hE : Tidy E) (j : ℕ) (hj : j < 4)
    (T : Finset (ZMod (2^m)))
    (hT : ∀ x ∈ T, 2*x ∈ E ∧ (j = 0 ∧ 2*φ x ≠ 0 ∨ j = 1 ∧ 2*φ x = 0))
    (hsize : 100*(E.card + 4*T.card + 1)^2 < 2^m) :
    ∃ D : Finset (ZMod (2^m)), E ⊆ D ∧ Tidy D ∧ D.card ≤ E.card + 4*T.card ∧
      T ⊆ D + D ∧ ∀ y, 2*y ∈ D → 2*y ∈ E ∨ ((j : ZMod 4) = 0 ∧ 2*φ y = 0) := by
  induction T using Finset.induction_on with
  | empty => exact ⟨E, Subset.rfl, hE, by simp, empty_subset _, fun _ hy => Or.inl hy⟩
  | @insert x T hx ih =>
    rw [card_insert_of_notMem hx] at hsize ⊢
    have hsmall : 100*(E.card+4*T.card+1)^2 < 2^m := by
      refine lt_of_le_of_lt ?_ hsize
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
    obtain ⟨A,hEA,hA,hcard,hcov,hnew⟩ :=
      ih (fun z hz => hT z (mem_insert_of_mem hz)) hsmall
    have hAs : 100*(A.card+1)^2 < 2^m :=
      lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)) hsmall
    obtain ⟨u,hu,h1,h2,h3⟩ := selectAvoid A x hAs j hj
    obtain ⟨hxE,hclass⟩ := hT x (mem_insert_self _ _)
    let D := expand (expand A u) (x-u)
    have hAD : A ⊆ D := (expandSub A u).trans (expandSub _ _)
    refine ⟨D, hEA.trans hAD, hA.coverPair tripled x u (hEA hxE) h1 h2 h3, ?_, ?_, ?_⟩
    · have hd : D.card ≤ (expand A u).card + 2 := expandSize _ _
      have hu' := expandSize A u
      omega
    · intro w hw
      rcases mem_insert.mp hw with rfl|hw
      · exact mem_add.mpr ⟨u, expandSub _ _ (expandMem.mpr (Or.inr (Or.inl rfl))),
          w-u, expandMem.mpr (Or.inr (Or.inl rfl)), by ring⟩
      · exact sumMono hAD (hcov hw)
    intro y hy
    by_cases hf : 2*y ∈ A
    · exact hnew _ hf
    have huφ : φ u = (j : ZMod 4) := by
      obtain ⟨k,_,he⟩ := mem_image.mp hu
      rw [← he, map_natCast]
      push_cast
      rw [show (4 : ZMod 4) = 0 by decide, zero_mul, zero_add]
    right
    apply parityFour (φ x) (j : ZMod 4) (φ y)
    · rcases hclass with ⟨rfl,h⟩ | ⟨rfl,h⟩
      · exact Or.inl ⟨Nat.cast_zero, h⟩
      · exact Or.inr ⟨Nat.cast_one, h⟩
    have hrel : 2*y = u ∨ 2*y = -u ∨ 2*y = x-u ∨ 2*y = -(x-u) := by
      simp only [D, expandMem] at hy
      tauto
    rcases hrel with he|he|he|he
    · left; simpa only [map_mul,map_ofNat,huφ] using congrArg φ he
    · right; left; simpa only [map_mul,map_ofNat,map_neg,huφ] using congrArg φ he
    · right; right; left; simpa only [map_mul,map_ofNat,map_sub,huφ] using congrArg φ he
    · right; right; right; simpa only [map_mul,map_ofNat,map_neg,map_sub,huφ] using congrArg φ he

/-- First realize every odd half by adding one multiple of four and one
odd point. Then realize the remaining even halves with pairs of odd points. -/
lemma prepare {m : ℕ} (hm : 3 ≤ m) (E : Finset (ZMod (2^m))) (hE : Tidy E)
    (hsize : 1000000*(E.card+1)^3 < 2^m) :
    ∃ D : Finset (ZMod (2^m)), E ⊆ D ∧ Tidy D ∧ ∀ y, 2*y ∈ D → y ∈ D+D := by
  let φ := ZMod.castHom (show 4 ∣ 2^m from pow_dvd_pow 2 (by omega : 2 ≤ m)) (ZMod 4)
  let U := univ.filter (fun y : ZMod (2^m) => 2*y ∈ E ∧ 2*φ y ≠ 0)
  have hU : U.card ≤ E.card * 2 := by
    have h := numMul E 2 (by decide)
    rw [Nat.cast_ofNat] at h
    refine le_trans (card_le_card ?_) h
    intro y hy
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hy).2.1⟩
  have hscale (k : ℕ) (hk : k ≤ 81*E.card) : 100*(k+1)^2 < 2^m := by
    apply lt_of_le_of_lt _ hsize
    calc
      _ ≤ 100*(81*(E.card+1))^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
      _ = 656100*(E.card+1)^2 := by ring
      _ ≤ 1000000*(E.card+1)^3 :=
        Nat.mul_le_mul (by decide) (Nat.pow_le_pow_right (by omega) (by decide))
  obtain ⟨A,hEA,hA,hc,hcov,hnew⟩ := coverPart φ E hE 0 (by decide) U
    (fun _ hx => ⟨(mem_filter.mp hx).2.1, Or.inl ⟨rfl,(mem_filter.mp hx).2.2⟩⟩)
    (hscale _ (by omega))
  let V := univ.filter (fun y : ZMod (2^m) => 2*y ∈ A ∧ 2*φ y = 0)
  have hV : V.card ≤ A.card * 2 := by
    have h := numMul A 2 (by decide)
    rw [Nat.cast_ofNat] at h
    refine le_trans (card_le_card ?_) h
    intro y hy
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hy).2.1⟩
  obtain ⟨D,hAD,hD,_,hcov',hnew'⟩ := coverPart φ A hA 1 (by decide) V
    (fun _ hx => ⟨(mem_filter.mp hx).2.1, Or.inr ⟨rfl,(mem_filter.mp hx).2.2⟩⟩)
    (hscale _ (by omega))
  refine ⟨D,hEA.trans hAD,hD,?_⟩
  intro y hy
  have hyA := (hnew' y hy).resolve_right (fun h => (by decide : ((1 : ℕ) : ZMod 4) ≠ 0) h.1)
  by_cases h : 2*φ y = 0
  · exact hcov' (mem_filter.mpr ⟨mem_univ _,hyA,h⟩)
  have hyE := (hnew y hyA).resolve_right (fun h' => h h'.2)
  exact sumMono hAD (hcov (mem_filter.mpr ⟨mem_univ _,hyE,h⟩))

/-- Maximize among extensions where every half is already a sum. An
uncovered nonzero point would then have an uncovered half. Iterating
this m times contradicts the exponent of the group. -/
lemma finish {m : ℕ} (hm : 3 ≤ m) (A : Finset (ZMod (2^m))) (hA : Tidy A)
    (ha : ∀ y, 2*y ∈ A → y ∈ A+A) :
    ∃ D : Finset (ZMod (2^m)), A ⊆ D ∧ Tidy D ∧ ∀ x, x ∈ D ∨ x ∈ D+D := by
  classical
  let good (D : Finset (ZMod (2^m))) :=
    A ⊆ D ∧ Tidy D ∧ ∀ y, 2*y ∈ D → y ∈ D+D
  obtain ⟨D,hmem,hmax⟩ := (univ.filter good).exists_max_image Finset.card
    ⟨A, mem_filter.mpr ⟨mem_univ _, Subset.rfl, hA, ha⟩⟩
  obtain ⟨hAD,hD,hclosed⟩ := (mem_filter.mp hmem).2
  let missed (x : ZMod (2^m)) := x ≠ 0 ∧ x ∉ D ∧ x ∉ D+D
  have halve (x : ZMod (2^m)) (hx : missed x) : ∃ y, 2*y = x ∧ missed y := by
    by_contra! bad
    have halves (y : ZMod (2^m)) (he : 2*y = x) : y ∈ D+D := by
      by_contra hy
      apply bad y he
      refine ⟨fun h => hx.1 (by rw [← he,h,mul_zero]), ?_, hy⟩
      intro hy'
      exact hx.2.2 (mem_add.mpr ⟨_,hy',_,hy',by rw [← he, two_mul]⟩)
    have ht := hD.addPair x hx.1 (tripled _ hx.1) hx.2.2
      (fun h => hx.2.2 (hclosed x h))
    have hsub := expandSub D x
    have hlt : D.card < (expand D x).card := card_lt_card
      ⟨hsub, fun h => hx.2.1 (h (expandMem.mpr (Or.inr (Or.inl rfl))))⟩
    apply hlt.not_ge
    refine hmax _ (mem_filter.mpr ⟨mem_univ _, hAD.trans hsub, ht, ?_⟩)
    intro y hy
    apply sumMono hsub
    rcases expandMem.mp hy with hy | hy | hy
    · exact hclosed y hy
    · exact halves y hy
    · simpa using hD.negSum (halves (-y) (by linear_combination -hy))
  have deep (k : ℕ) (x : ZMod (2^m)) (hx : missed x) :
      ∃ y : ZMod (2^m), 2^k * y = x := by
    induction k generalizing x with
    | zero => exact ⟨x, by simp⟩
    | succ k ih =>
      obtain ⟨y,he,hy⟩ := halve x hx
      obtain ⟨z,hz⟩ := ih y hy
      exact ⟨z, by rw [pow_succ', mul_assoc, hz, he]⟩
  have covered (x : ZMod (2^m)) (hx : x ≠ 0) : x ∈ D ∨ x ∈ D+D := by
    by_contra! no
    obtain ⟨y,hy⟩ := deep m x ⟨hx,no⟩
    have hzero : (2 : ZMod (2^m))^m = 0 := by
      simpa only [Nat.cast_pow, Nat.cast_ofNat] using ZMod.natCast_self (2^m)
    exact hx (by rw [← hy,hzero,zero_mul])
  have h1 : (1 : ZMod (2^m)) ≠ 0 := by
    have h1' : 1 < 2^m := one_lt_pow₀ (by decide) (by omega)
    have he := ZMod.val_natCast_of_lt h1'
    rw [Nat.cast_one] at he
    exact fun h => absurd (h ▸ he) (by simp : ¬ (0 : ZMod (2^m)).val = 1)
  have hDne : D.Nonempty := by
    rcases covered 1 h1 with h|h
    · exact ⟨1,h⟩
    · obtain ⟨u,hu,_⟩ := mem_add.mp h
      exact ⟨u,hu⟩
  refine ⟨D,hAD,hD,fun x => ?_⟩
  by_cases h : x = 0
  · obtain ⟨u,hu⟩ := hDne
    exact Or.inr (mem_add.mpr ⟨u,hu,-u,hD.1 _ hu,by rw [h,add_neg_cancel]⟩)
  exact covered x h

end Completion881

theorem complete881 {m : ℕ} (hm : 3 ≤ m) (E : Finset (ZMod (2^m)))
    (hs : ∀ x ∈ E, -x ∈ E) (hf : ∀ x ∈ E, ∀ y ∈ E, x+y ∉ E)
    (hsize : 1000000*(E.card+1)^3 < 2^m) :
    ∃ D : Finset (ZMod (2^m)), E ⊆ D ∧
      (∀ x ∈ D, -x ∈ D) ∧ (∀ x ∈ D, ∀ y ∈ D, x+y ∉ D) ∧
      ∀ x : ZMod (2^m), x ∈ D ∨ ∃ y ∈ D, ∃ z ∈ D, y+z=x := by
  obtain ⟨A,hEA,hA,hc⟩ := Completion881.prepare hm E ⟨hs,hf⟩ hsize
  obtain ⟨D,hAD,hD,h⟩ := Completion881.finish hm A hA hc
  exact ⟨D,hEA.trans hAD,hD.1,hD.2,fun x => (h x).imp_right mem_add.mp⟩

section DenseSamples881

/-- Averaging after refreshing a single entry preserves the uniform count. -/
private lemma refresh881 {I : Type} [Fintype I] [DecidableEq I]
    {W : I → Type} [∀ i, Fintype (W i)] (i : I) (F : (∀ i, W i) → ℕ) :
    Fintype.card (W i) * (∑ ω, F ω) = ∑ ω, ∑ x : W i, F (Function.update ω i x) := by
  let τ : (∀ i, W i) × W i → (∀ i, W i) × W i :=
    fun p => (Function.update p.1 i p.2, p.1 i)
  have h : Function.Involutive τ := by
    rintro ⟨ω,x⟩
    simp [τ, Function.update_idem]
  have he := Equiv.sum_comp (Function.Involutive.toPerm τ h) (fun p : (∀ i, W i) × W i => F p.1)
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at he
  change (∑ ω, ∑ x : W i, F (Function.update ω i x)) = ∑ ω, ∑ _ : W i, F ω at he
  rw [he, mul_sum]
  simp

private abbrev Choice881 (h s : ℕ) := Option (Fin h) → Fin s

private def score881 {h s D : ℕ} (ω : Sample881 h s D) (x : ℕ) (f : Choice881 h s) : ℕ :=
  if (∑ j, (ω (j, f j)).val) = x then 1 else 0

private lemma refreshScore881 {h s D : ℕ} (ω : Sample881 h s D)
    (x : ℕ) (f : Choice881 h s) (i : Option (Fin h)) :
    (∑ y, score881 (Function.update ω (i,f i) y) x f) ≤ 1 := by
  let a := ∑ j ∈ (univ.erase i), (ω (j,f j)).val
  have H (y : Fin (Width881 h D i)) :
      (∑ j, ((Function.update ω (i,f i) y) (j,f j)).val) = a + y.val := by
    rw [← sum_erase_add _ _ (mem_univ i), Function.update_self]
    congr 1
    refine sum_congr rfl ?_
    intro j hj
    have hne : (j,f j) ≠ (i,f i) := fun e => (mem_erase.mp hj).1 (congrArg Prod.fst e)
    rw [Function.update_of_ne hne]
  by_cases hy : ∃ y : Fin (Width881 h D i), a + y.val = x
  · obtain ⟨y,hy⟩ := hy
    rw [Fintype.sum_eq_single y]
    · simp only [score881,H,hy,if_true,le_refl]
    · intro z hz
      have hne : a + z.val ≠ x :=
        fun e => hz (Fin.ext (Nat.add_left_cancel (e.trans hy.symm)))
      rw [score881,H,if_neg hne]
  · push Not at hy
    simp [score881,H,hy]

private lemma mainScore881 {h s D : ℕ} (ω : Sample881 h s D)
    (x : ℕ) (hx : x ∈ Icc ((h+1)*D) (4*(h+1)*D)) (f : Choice881 h s) :
    (∑ y, score881 (Function.update ω (none,f none) y) x f) = 1 := by
  refine (refreshScore881 ω x f none).antisymm ?_
  let a := ∑ j : Fin h, (ω (some j,f (some j))).val
  have ha : a ≤ h*D := by
    calc
      _ ≤ ∑ _j : Fin h, D := sum_le_sum fun j _ =>
        (ω (some j,f (some j))).isLt.le
      _ = _ := by simp
  obtain ⟨hlo,hhi⟩ := mem_Icc.mp hx
  have he : a ≤ x := ha.trans ((Nat.mul_le_mul_right D (Nat.le_succ h)).trans hlo)
  have hlarge : 0 < (h+1)*D := by
    by_contra! hbad
    by_cases hD : D = 0
    · have t : (ω (none,f none)).val < 8*(h+1)*D := (ω (none,f none)).isLt
      simp [hD] at t
    · exact (Nat.not_le_of_lt (Nat.mul_pos (Nat.succ_pos h) (Nat.pos_of_ne_zero hD))) hbad
  let y : Fin (Width881 h D none) := ⟨x-a, by
    change x-a < 8*(h+1)*D
    rw [mul_assoc] at hhi ⊢
    omega⟩
  have hh : score881 (Function.update ω (none,f none) y) x f = 1 := by
    refine if_pos ?_
    rw [Fintype.sum_option, Function.update_self]
    have hne (j : Fin h) : (some j, f (some j)) ≠ (none, f none) := by simp
    simp only [Function.update_of_ne (hne _)]
    exact Nat.sub_add_cancel he
  exact hh.ge.trans (single_le_sum (f := fun z => score881 (Function.update ω (none, f none) z) x f)
    (fun _ _ => Nat.zero_le _) (mem_univ y))

private lemma firstMoment881 {h s D : ℕ} (x : ℕ)
    (hx : x ∈ Icc ((h+1)*D) (4*(h+1)*D)) (f : Choice881 h s) :
    8*(h+1)*D * (∑ ω : Sample881 h s D, score881 ω x f) = Fintype.card (Sample881 h s D) := by
  have h := refresh881 (W := fun i : Slot881 h s => Fin (Width881 h D i.1))
    (none,f none) (fun ω => score881 ω x f)
  simp only [Fintype.card_fin, mainScore881 _ x hx f, sum_const, card_univ,
    smul_eq_mul, mul_one] at h
  exact h

private lemma jointMoment881 {h s D : ℕ} (x : ℕ) {f g : Choice881 h s}
    (i : Option (Fin h)) (hi : f i ≠ g i) :
    Width881 h D i * (∑ ω : Sample881 h s D, score881 ω x f * score881 ω x g) ≤
      ∑ ω : Sample881 h s D, score881 ω x g := by
  have he := refresh881 (W := fun j : Slot881 h s => Fin (Width881 h D j.1))
    (i,f i) (fun ω => score881 ω x f * score881 ω x g)
  rw [Fintype.card_fin] at he
  apply he.trans_le
  refine sum_le_sum fun ω _ => ?_
  have H (y : Fin (Width881 h D i)) :
      score881 (Function.update ω (i,f i) y) x g = score881 ω x g := by
    have hne (j : Option (Fin h)) : (j,g j) ≠ (i,f i) := by
      intro e
      obtain ⟨rfl, h⟩ := Prod.mk.inj e
      exact hi h.symm
    simp only [score881, Function.update_of_ne (hne _)]
  simp_rw [H]
  rw [← sum_mul]
  exact (Nat.mul_le_mul_right _ (refreshScore881 ω x f i)).trans_eq (one_mul _)

private lemma jointUniform881 {h s D : ℕ} (x : ℕ)
    (hx : x ∈ Icc ((h+1)*D) (4*(h+1)*D)) (f g : Choice881 h s) :
    (8*(h+1)*D)^2 * (∑ ω : Sample881 h s D, score881 ω x f * score881 ω x g) ≤
      Fintype.card (Sample881 h s D) *
      (1 + 8*(h+1)*(if f none = g none then 1 else 0) +
        8*(h+1)*D*(if f = g then 1 else 0)) := by
  by_cases hfg : f = g
  · subst g
    have he (ω : Sample881 h s D) : score881 ω x f * score881 ω x f = score881 ω x f := by
      unfold score881
      split <;> simp
    simp only [he, ite_true, mul_one]
    rw [sq, mul_assoc, firstMoment881 x hx, mul_comm]
    exact Nat.mul_le_mul_left _ (by omega)
  simp only [if_neg hfg, mul_zero, add_zero]
  by_cases he : f none = g none
  · rw [if_pos he, mul_one]
    have hne : ∃ i, f i ≠ g i := by
      by_contra! h
      exact hfg (funext h)
    obtain ⟨i,hi⟩ := hne
    cases i with
    | none => exact (hi he).elim
    | some i =>
      have hj := jointMoment881 (D := D) x (some i) hi
      rw [Width881] at hj
      calc
        _ = 8*(h+1) * (8*(h+1)*D *
            (D*(∑ ω : Sample881 h s D, score881 ω x f * score881 ω x g))) := by ring
        _ ≤ 8*(h+1) * (8*(h+1)*D * (∑ ω : Sample881 h s D, score881 ω x g)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hj)
        _ ≤ _ := by
          rw [firstMoment881 x hx, mul_comm]
          exact Nat.mul_le_mul_left _ (by omega)
  · rw [if_neg he, mul_zero, add_zero, mul_one, sq, mul_assoc]
    exact (Nat.mul_le_mul_left _ (jointMoment881 (D := D) x none he)).trans_eq
      (firstMoment881 x hx g)

private lemma countSame881 {h s : ℕ} (g : Choice881 h s) :
    (∑ f : Choice881 h s, if f none = g none then 1 else 0) = s^h := by
  have hp : 0 < s := lt_of_le_of_lt (Nat.zero_le _) (g none).isLt
  have he := refresh881 (W := fun _ : Option (Fin h) => Fin s)
    none (fun f => if f none = g none then 1 else 0)
  simp [Function.update_self] at he
  rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
  exact Nat.le_antisymm (Nat.le_of_mul_le_mul_left
    (he.le.trans_eq Nat.pow_succ') hp) (Nat.le_of_mul_le_mul_left
    (Nat.pow_succ'.symm.trans_le he.ge) hp)

private lemma sumPair881 {α β : Type} [Fintype α] [Fintype β]
    (L : ℕ) (v : α → β → ℕ) :
    (∑ a, (L*(∑ b, v a b))^2) =
      ∑ b, ∑ c, L^2 * (∑ a, v a c * v a b) := by
  calc
    _ = ∑ a, ∑ b, ∑ c, L^2 * (v a c * v a b) := by
      refine sum_congr rfl fun a _ => ?_
      simp only [← mul_sum, ← sum_mul, sq]
      ring
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun b _ => ?_
      rw [sum_comm]
      simp_rw [mul_sum]

private lemma secondMoment881 {h s D : ℕ} (x : ℕ)
    (hx : x ∈ Icc ((h+1)*D) (4*(h+1)*D)) :
    (∑ ω : Sample881 h s D, (8*(h+1)*D * (∑ f, score881 ω x f)) ^ 2) ≤
      s^(h+1) * (Fintype.card (Sample881 h s D) *
        (s^(h+1) + 8*(h+1)*s^h + 8*(h+1)*D)) := by
  rw [sumPair881 _ (fun ω f => score881 ω x f)]
  have ht : Fintype.card (Choice881 h s) = s^(h+1) := by
    simp [Choice881]
  calc
    _ ≤ ∑ _g : Choice881 h s, Fintype.card (Sample881 h s D) *
        (s^(h+1) + 8*(h+1)*s^h + 8*(h+1)*D) := by
      refine sum_le_sum fun g _ => ?_
      apply (sum_le_sum (fun f _ => jointUniform881 x hx f g)).trans
      rw [← mul_sum, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum,
        countSame881, Fintype.sum_ite_eq' g (fun _ => 1), mul_one,
        sum_const, card_univ, smul_eq_mul, mul_one, ht]
    _ = _ := by rw [sum_const,card_univ,smul_eq_mul,ht]

private lemma zeroCount881 {Ω : Type} [Fintype Ω]
    (T E : ℕ) (ht : 0 < T) (he : 10*E ≤ T) (y b : Ω → ℕ)
    (hb : ∀ ω, b ω = 0 ∨ (b ω = 1 ∧ y ω = 0))
    (hfirst : (∑ ω, y ω) = T*Fintype.card Ω)
    (hsecond : (∑ ω, (y ω)^2) ≤ T*(Fintype.card Ω * (T+E))) :
    10 * (∑ ω, b ω) ≤ Fintype.card Ω := by
  have hpoint (ω : Ω) : 2*T*y ω + T^2*b ω ≤ (y ω)^2 + T^2 := by
    rcases hb ω with h | ⟨h,h'⟩
    · rw [h,mul_zero,add_zero]
      zify
      nlinarith only [sq_nonneg ((y ω : ℤ) - T)]
    · simp [h,h']
  have hall := sum_le_sum (s := univ) fun ω _ => hpoint ω
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_add_distrib, hfirst,
    sum_const, card_univ, smul_eq_mul] at hall
  apply Nat.le_of_mul_le_mul_left _ (pow_pos ht 2)
  linarith only [hall, hsecond, Nat.mul_le_mul_left (T*Fintype.card Ω) he]

private lemma totalMiss881 (h s D : ℕ) (hd : 0 < D)
    (hs : 1000*(h+1) ≤ s) (ht : 1000*(h+1)*D ≤ s^(h+1)) :
    10 * (∑ ω : Sample881 h s D, (Miss881 ω).card) ≤
      4*((h+1)*D) * Fintype.card (Sample881 h s D) := by
  classical
  have hs' : 0 < s := by omega
  have he : 10 * (8*(h+1)*s^h + 8*(h+1)*D) ≤ s^(h+1) := by
    rw [pow_succ] at ht ⊢
    linarith only [Nat.mul_le_mul_right (s^h) hs, ht, Nat.zero_le (s^h * s)]
  have hx (x : ℕ) (hx : x ∈ Icc ((h+1)*D) (4*(h+1)*D)) :
      10 * (∑ ω : Sample881 h s D, if ¬Hit881 ω x then 1 else 0) ≤
        Fintype.card (Sample881 h s D) := by
    refine zeroCount881 (s^(h+1)) _ (pow_pos hs' _) he
      (fun ω => 8*(h+1)*D * ∑ f, score881 ω x f)
      (fun ω => if ¬Hit881 ω x then 1 else 0) ?_ ?_ ?_
    · intro ω
      by_cases e : Hit881 ω x
      · exact Or.inl (if_neg (not_not.mpr e))
      · right
        refine ⟨if_pos e, ?_⟩
        have h0 (f : Choice881 h s) : score881 ω x f = 0 := by
          refine if_neg ?_
          exact fun hf => e ⟨f,hf⟩
        simp [h0]
    · simp_rw [mul_sum]
      rw [sum_comm]
      have hc : Fintype.card (Choice881 h s) = s^(h+1) := by
        simp [Choice881]
      simp only [← mul_sum, firstMoment881 x hx, sum_const, card_univ, smul_eq_mul, hc]
    · rw [← add_assoc (s^(h+1))]
      exact secondMoment881 x hx
  calc
    _ = 10 * (∑ ω : Sample881 h s D, ∑ x ∈ Icc ((h+1)*D) (4*(h+1)*D),
        if ¬Hit881 ω x then 1 else 0) := by
      simp only [← sum_filter, sum_const, smul_eq_mul, mul_one, Miss881]
    _ ≤ ∑ _x ∈ Icc ((h+1)*D) (4*(h+1)*D), Fintype.card (Sample881 h s D) := by
      rw [sum_comm,mul_sum]
      exact sum_le_sum hx
    _ ≤ _ := by
      rw [sum_const, smul_eq_mul, Nat.card_Icc]
      apply Nat.mul_le_mul_right
      rw [mul_assoc, Nat.sub_le_iff_le_add]
      exact Nat.add_le_add_left (Nat.mul_pos (Nat.succ_pos h) hd) _

/-- More than half the samples hit all but fewer than (h+1)D entries
of the chosen interval. The second moment counts pairs of selections
according to whether they use the same distinguished entry. -/
theorem rich881 (h s D : ℕ) (hd : 0 < D)
    (hs : 1000*(h+1) ≤ s) (ht : 1000*(h+1)*D ≤ s^(h+1)) :
    ∃ G : Finset (Sample881 h s D), Fintype.card (Sample881 h s D) < 2*G.card ∧
      ∀ ω ∈ G, (Miss881 ω).card < (h+1)*D := by
  let G := (univ : Finset (Sample881 h s D)).filter (fun ω => (Miss881 ω).card < (h+1)*D)
  refine ⟨G, ?_, fun _ hω => (mem_filter.mp hω).2⟩
  have hp : 0 < Fintype.card (Sample881 h s D) := by
    apply Fintype.card_pos_iff.mpr
    refine ⟨fun i => ⟨0,?_⟩⟩
    rcases i with ⟨_|i,j⟩ <;> simp [Width881] <;> positivity
  have he : (h+1)*D * Fintype.card (Sample881 h s D) ≤
      (h+1)*D * G.card + ∑ ω : Sample881 h s D, (Miss881 ω).card := by
    have hpoint (ω : Sample881 h s D) :
        (h+1)*D ≤ (if ω ∈ G then (h+1)*D else 0) + (Miss881 ω).card := by
      by_cases he : ω ∈ G
      · rw [if_pos he]
        omega
      · simp only [G,mem_filter,mem_univ,true_and,not_lt] at he
        exact he.trans (Nat.le_add_left _ _)
    have HH := sum_le_sum (s := univ) fun ω _ => hpoint ω
    rw [sum_add_distrib, ← sum_filter, filter_mem_eq_inter, univ_inter,
      sum_const, sum_const, card_univ, smul_eq_mul, smul_eq_mul, mul_comm G.card,
      mul_comm (Fintype.card _)] at HH
    exact HH
  apply Nat.lt_of_mul_lt_mul_left (a := (h+1)*D)
  linarith only [totalMiss881 h s D hd hs ht, he, Nat.mul_pos (Nat.mul_pos (Nat.succ_pos h) hd) hp]

end DenseSamples881

section RandomLifts
private def Pair881 (S : Finset ℕ) := (insert 0 S) + (insert 0 S)
private def Triple881 (S : Finset ℕ) := Pair881 S + (insert 0 S)

private def Avoid881 (m : ℕ) (S : Finset ℕ) (v : ℕ) : Prop :=
  ∀ c ∈ Icc 1 3, ∀ p ∈ Pair881 S, ∀ q ∈ Triple881 S, ¬ Nat.ModEq m (c*v+p) q

/-- A forbidden new point must satisfy one of the congruences in Avoid881. -/
private lemma insertSparse881 {m v : ℕ} {S : Finset ℕ}
    (hS : Sparse881 m S) (h : Avoid881 m S v) : Sparse881 m (insert v S) := by
  have hh (c x y z w t : ℕ) (hc : 1 ≤ c) (hc' : c ≤ 3)
      (hx : x ∈ insert 0 S) (hy : y ∈ insert 0 S)
      (hz : z ∈ insert 0 S) (hw : w ∈ insert 0 S) (ht : t ∈ insert 0 S) :
      ¬ Nat.ModEq m (c*v+(x+y)) (z+w+t) :=
    h _ (mem_Icc.mpr ⟨hc,hc'⟩) _ (add_mem_add hx hy) _ (add_mem_add (add_mem_add hz hw) ht)
  have hz : 0 ∈ insert 0 S := mem_insert_self _ _
  have incl {x : ℕ} (hx : x ∈ S) : x ∈ insert 0 S := mem_insert_of_mem hx
  have f1 {x y z : ℕ} (hx : x ∈ S) (hy : y ∈ S) (hs : z ∈ S) :
      ¬ Nat.ModEq m (v+x) (y+z) := by
    simpa using hh 1 x 0 y z 0 (by decide) (by decide) (incl hx) hz (incl hy) (incl hs) hz
  have f2 {x y : ℕ} (hx : x ∈ S) (hy : y ∈ S) :
      ¬ Nat.ModEq m (v+v) (x+y) := by
    simpa [two_mul] using hh 2 0 0 x y 0 (by decide) (by decide) hz hz (incl hx) (incl hy) hz
  have f3 {x y z : ℕ} (hx : x ∈ S) (hy : y ∈ S) (hs : z ∈ S) :
      ¬ Nat.ModEq m (3*v) (x+y+z) := by
    simpa using hh 3 0 0 x y z (by decide) (by decide) hz hz (incl hx) (incl hy) (incl hs)
  have f4 {a x y : ℕ} (ha : a ∈ S) (hx : x ∈ S) (hy : y ∈ S) :
      ¬ Nat.ModEq m (v+x+y) (3*a) := by
    rw [show 3*a = a+a+a by omega, add_assoc v]
    simpa using hh 1 x y a a a (by decide) (by decide) (incl hx) (incl hy) (incl ha) (incl ha) (incl ha)
  have f5 {a y : ℕ} (ha : a ∈ S) (hy : y ∈ S) :
      ¬ Nat.ModEq m (v+v+y) (3*a) := by
    rw [show 3*a = a+a+a by omega]
    simpa [two_mul] using hh 2 y 0 a a a (by decide) (by decide) (incl hy) hz (incl ha) (incl ha) (incl ha)
  have f6 {a : ℕ} (ha : a ∈ S) : ¬ Nat.ModEq m v a := by
    simpa using hh 1 0 0 a 0 0 (by decide) (by decide) hz hz (incl ha) hz hz
  have old {a y : ℕ} (ha : a ∈ S) (hy : y ∈ S) (hne : y ≠ a) :
      ¬ Nat.ModEq m y a := by
    intro he
    exact (hS _ ha _ hy _ hy _ hy hne hne hne).1 ((Nat.ModEq.refl _).add he)
  intro a ha x hx y hy z hs hxa hya hza
  simp only [mem_insert] at ha hx hy hs
  rcases ha with ha|ha
  · subst a
    have hx' := hx.resolve_left hxa
    have hy' := hy.resolve_left hya
    have hz' := hs.resolve_left hza
    constructor
    · intro he
      exact f1 hz' hx' hy' (by rw [add_comm v]; exact he.symm)
    · exact fun he => f3 hx' hy' hz' he.symm
  rcases hx with hx|hx <;> rcases hy with hy|hy <;> rcases hs with hs|hs
  all_goals try subst x
  all_goals try subst y
  all_goals try subst z
  · refine ⟨fun he => f6 ha (Nat.ModEq.add_left_cancel' v he), ?_⟩
    rw [show v+v+v = 3*v by omega, show 3*a = a+a+a by omega]
    exact f3 ha ha ha
  · exact ⟨f2 hs ha, f5 ha hs⟩
  · rw [add_right_comm v y v]
    exact ⟨fun he => old ha hy hya (Nat.ModEq.add_left_cancel' v he), f5 ha hy⟩
  · exact ⟨f1 hy hs ha, f4 ha hy hs⟩
  · rw [add_comm x v, add_right_comm v x v]
    exact ⟨fun he => old ha hx hxa (Nat.ModEq.add_left_cancel' v he), f5 ha hx⟩
  · rw [add_comm x v]
    exact ⟨f1 hx hs ha, f4 ha hx hs⟩
  · rw [show x+y+v = v+x+y by omega]
    exact ⟨fun he => f1 ha hx hy he.symm, f4 ha hx hy⟩
  · exact hS _ ha _ hx _ hy _ hs hxa hya hza
private lemma forbiddenClass881 {M Q W : ℕ} (hm : 0 < M) (hq : 0 < Q) (hd : Q ∣ W)
    (b c p q : ℕ) (hc : c ∈ Icc 1 3)
    (A : Finset (Fin W)) (hA : ∀ x ∈ A, Nat.ModEq (M*Q) (c*(b+M*x.val)+p) q) :
    Q*A.card ≤ 3*W := by
  have hc0 : 0 < c := (mem_Icc.mp hc).1
  have hc3 : c ≤ 3 := (mem_Icc.mp hc).2
  have hw : 3*(W/Q)*Q = 3*W := by rw [mul_assoc, Nat.div_mul_cancel hd]
  have hz : A.card ≤ (range (3*(W/Q))).card := by
    apply card_le_card_of_injOn (fun x : Fin W => c*x.val/Q)
    · intro x _
      apply mem_range.mpr
      apply (Nat.div_lt_iff_lt_mul hq).mpr
      rw [hw]
      exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left x.isLt hc0) (Nat.mul_le_mul_right _ hc3)
    · intro x hx y hy hxy
      have he := (hA _ hx).trans (hA _ hy).symm
      rw [mul_add, mul_add c b (M*y.val), mul_left_comm c M, mul_left_comm c M y.val] at he
      have hmod : Nat.ModEq Q (c*x.val) (c*y.val) :=
        Nat.ModEq.mul_left_cancel' hm.ne'
          (Nat.ModEq.add_left_cancel' _ (Nat.ModEq.add_right_cancel' _ he))
      apply Fin.ext
      apply Nat.mul_left_cancel hc0
      calc
        _ = (c*x.val)%Q + Q*(c*x.val/Q) := (Nat.mod_add_div _ _).symm
        _ = (c*y.val)%Q + Q*(c*y.val/Q) := congrArg₂ (· + ·) hmod (congrArg (Q*·) hxy)
        _ = _ := Nat.mod_add_div _ _
  rw [card_range] at hz
  exact (Nat.mul_le_mul_left Q hz).trans_eq (by rw [mul_comm Q, hw])

private lemma forbiddenAll881 {M Q W : ℕ} (hm : 0 < M) (hq : 0 < Q) (hd : Q ∣ W)
    (S : Finset ℕ) (b : ℕ) (A : Finset (Fin W))
    (hA : ∀ x ∈ A, ¬ Avoid881 (M*Q) S (b+M*x.val)) :
    Q*A.card ≤ 9*(S.card+1)^5*W := by
  classical
  let L := (Icc (1:ℕ) 3) ×ˢ (Pair881 S ×ˢ Triple881 S)
  let E (u : ℕ × ℕ × ℕ) := univ.filter (fun x : Fin W =>
    Nat.ModEq (M*Q) (u.1*(b+M*x.val)+u.2.1) u.2.2)
  have hL : L.card ≤ 3*(S.card+1)^5 := by
    have hP : (Pair881 S).card ≤ (S.card+1)^2 := by
      rw [sq]
      exact card_add_le.trans (Nat.mul_le_mul (card_insert_le _ _) (card_insert_le _ _))
    have hT : (Triple881 S).card ≤ (S.card+1)^2*(S.card+1) :=
      card_add_le.trans (Nat.mul_le_mul hP (card_insert_le _ _))
    unfold L
    rw [card_product, card_product, Nat.card_Icc]
    apply Nat.mul_le_mul_left
    exact (Nat.mul_le_mul hP hT).trans_eq (by ring)
  have hsub : A ⊆ L.biUnion E := by
    intro x hx
    have h := hA x hx
    unfold Avoid881 at h
    push Not at h
    obtain ⟨c,hc,p,hp,q,hq',he⟩ := h
    exact mem_biUnion.mpr ⟨(c,p,q), mem_product.mpr ⟨hc,mem_product.mpr ⟨hp,hq'⟩⟩,
      mem_filter.mpr ⟨mem_univ _, he⟩⟩
  calc
    Q*A.card ≤ Q * ∑ u ∈ L, (E u).card :=
      Nat.mul_le_mul_left Q ((card_le_card hsub).trans card_biUnion_le)
    _ = ∑ u ∈ L, Q*(E u).card := mul_sum _ _ _
    _ ≤ ∑ _u ∈ L, 3*W := sum_le_sum fun u hu =>
      forbiddenClass881 hm hq hd b u.1 u.2.1 u.2.2 (mem_product.mp hu).1
        (E u) (fun _ hx => (mem_filter.mp hx).2)
    _ = L.card*(3*W) := by rw [sum_const, smul_eq_mul]
    _ ≤ 3*(S.card+1)^5*(3*W) := Nat.mul_le_mul_right _ hL
    _ = _ := by ring

variable {I : Type} [Fintype I]

/-- Bound a set of dependent tuples by the sizes of its one-coordinate sections. -/
private lemma sectionsBound881 [DecidableEq I] (W : I → ℕ) (i : I) (hw : 0 < W i)
    (A : Finset (∀ j, Fin (W j))) (Q B : ℕ)
    (h : ∀ ω : ∀ j, Fin (W j),
      Q*(univ.filter (fun a : Fin (W i) => Function.update ω i a ∈ A)).card ≤ B*W i) :
    Q*A.card ≤ B*Fintype.card (∀ j, Fin (W j)) := by
  classical
  let Ω := ∀ j, Fin (W j)
  let F (ω : Ω) := univ.filter (fun a : Fin (W i) => Function.update ω i a ∈ A)
  let G (ω : Ω) := ({ω} : Finset Ω) ×ˢ F ω
  let τ (p : Ω × Fin (W i)) : Ω × Fin (W i) := (Function.update p.1 i p.2, p.1 i)
  have hinv : Function.Involutive τ := by
    rintro ⟨ω,x⟩
    simp [τ, Function.update_idem]
  have hcard : (A ×ˢ univ : Finset (Ω × Fin (W i))).card ≤ (univ.biUnion G).card := by
    refine card_le_card_of_injOn τ ?_ hinv.injective.injOn
    rintro ⟨ω,a⟩ hx
    have hw' : ω ∈ A := (mem_product.mp hx).1
    refine mem_biUnion.mpr ⟨Function.update ω i a, mem_univ _, ?_⟩
    simp only [τ, G, F, mem_product, mem_singleton, mem_filter, Function.update_idem,
      Function.update_eq_self]
    exact ⟨True.intro, mem_univ _, hw'⟩
  rw [card_product, card_univ, Fintype.card_fin] at hcard
  apply Nat.le_of_mul_le_mul_left _ hw
  calc
    W i * (Q*A.card) = Q*(A.card*W i) := by ring
    _ ≤ Q * ∑ ω, (G ω).card := Nat.mul_le_mul_left Q (hcard.trans card_biUnion_le)
    _ = ∑ ω, Q*(G ω).card := mul_sum _ _ _
    _ ≤ ∑ _ω : Ω, B*W i := by
      refine sum_le_sum fun ω _ => ?_
      rw [show (G ω).card = (F ω).card by simp [G]]
      exact h ω
    _ = _ := by rw [sum_const, card_univ, smul_eq_mul]; dsimp [Ω]; ring

/-- Lifts of the prescribed residues retain the sparsity condition more
than half the time, by a union bound over the first violating insertion. -/
theorem sparse881 {I : Type} [Fintype I] [DecidableEq I] (M Q : ℕ) (hm : 0 < M)
    (S : Finset ℕ) (hS : Sparse881 (M*Q) S)
    (b W : I → ℕ) (hp : ∀ i, 0 < W i) (hd : ∀ i, Q ∣ W i)
    (hsize : 1000000*(S.card + Fintype.card I + 1)^6 < Q) :
    let Ω := (∀ i, Fin (W i))
    ∃ G : Finset Ω, Fintype.card Ω < 2*G.card ∧
      ∀ ω ∈ G, Sparse881 (M*Q) (S ∪ Lift881 M b ω) := by
  classical
  let Ω := ∀ i, Fin (W i)
  let K := S.card + Fintype.card I + 1
  let C := 9*K^5
  let A (U : Finset I) (ω : Ω) := S ∪ U.image (fun i => b i + M*(ω i).val)
  let E (U : Finset I) : Finset Ω := univ.filter (fun ω => ¬ Sparse881 (M*Q) (A U ω))
  have hQ : 0 < Q := by omega
  have hcard (U : Finset I) (ω : Ω) : (A U ω).card+1 ≤ K :=
    Nat.add_le_add_right ((card_union_le _ _).trans
      (Nat.add_le_add_left (card_image_le.trans (card_le_univ U)) S.card)) _
  have bound (U : Finset I) : Q*(E U).card ≤ U.card*C*Fintype.card Ω := by
    induction U using Finset.induction_on with
    | empty =>
      have he : E ∅ = ∅ := by ext ω; simp [E, A, hS]
      rw [he]; simp
    | @insert i U hi ih =>
      let X := E (insert i U) \ E U
      have hX : Q*X.card ≤ C*Fintype.card Ω := by
        apply sectionsBound881 W i (hp i)
        intro ω
        refine le_trans (forbiddenAll881 hm hQ (hd i) (A U ω) (b i) _ ?_) ?_
        · intro x hx
          have hbad := mem_sdiff.mp ((mem_filter.mp hx).2)
          have hold : A U (Function.update ω i x) = A U ω := by
            unfold A
            congr 1
            apply image_congr
            intro j hj
            simp only [Function.update_of_ne (show j ≠ i by rintro rfl; exact hi hj)]
          have hs : Sparse881 (M*Q) (A U ω) := by
            by_contra hn
            exact hbad.2 (mem_filter.mpr ⟨mem_univ _, by rw [hold]; exact hn⟩)
          have hnew : A (insert i U) (Function.update ω i x) =
              insert (b i + M*x.val) (A U ω) := by
            rw [← hold]
            simp only [A, image_insert, union_insert, Function.update_self]
          intro h
          apply (mem_filter.mp hbad.1).2
          rw [hnew]
          exact insertSparse881 hs h
        · exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
            (Nat.pow_le_pow_left (hcard U ω) 5))
      have hsub : E (insert i U) ⊆ X ∪ E U := by
        intro ω hω
        by_cases h : ω ∈ E U
        · exact mem_union.mpr (Or.inr h)
        · exact mem_union.mpr (Or.inl (mem_sdiff.mpr ⟨hω,h⟩))
      calc
        Q*(E (insert i U)).card ≤ Q*(X.card + (E U).card) :=
          Nat.mul_le_mul_left _ ((card_le_card hsub).trans (card_union_le _ _))
        _ = Q*X.card + Q*(E U).card := by rw [mul_add]
        _ ≤ C*Fintype.card Ω + U.card*C*Fintype.card Ω := Nat.add_le_add hX ih
        _ = _ := by rw [card_insert_of_notMem hi]; ring
  have pos : 0 < Fintype.card Ω := Fintype.card_pos_iff.mpr ⟨fun i => ⟨0, hp i⟩⟩
  have hhalf : 2*(E univ).card < Fintype.card Ω := by
    have hI : Fintype.card I ≤ K := by unfold K; omega
    have hC : 2 * (Fintype.card I * C) < Q := by
      calc
        _ ≤ 2 * (K * C) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right C hI)
        _ = 18 * K^6 := by unfold C; ring
        _ ≤ 1000000 * K^6 := Nat.mul_le_mul_right _ (by decide)
        _ < Q := hsize
    apply Nat.lt_of_mul_lt_mul_left (a := Q)
    calc
      _ = 2*(Q*(E univ).card) := by ring
      _ ≤ 2*((univ : Finset I).card*C*Fintype.card Ω) := Nat.mul_le_mul_left 2 (bound univ)
      _ = 2*(Fintype.card I*C)*Fintype.card Ω := by rw [card_univ]; ring
      _ < _ := Nat.mul_lt_mul_of_pos_right hC pos
  refine ⟨univ \ E univ, ?_, ?_⟩
  · rw [card_sdiff_of_subset (subset_univ _), card_univ]
    change Fintype.card Ω < 2 * (Fintype.card Ω - (E univ).card)
    omega
  · intro ω hω
    by_contra hbad
    exact (mem_sdiff.mp hω).2 (mem_filter.mpr ⟨mem_univ _, hbad⟩)
end RandomLifts

def RichClaim881 : Prop := ∀ (h s D : ℕ), 0 < D →
    1000*(h+1) ≤ s → 1000*(h+1)*D ≤ s^(h+1) →
    ∃ G : Finset (Sample881 h s D), Fintype.card (Sample881 h s D) < 2*G.card ∧
      ∀ ω ∈ G, (Miss881 ω).card < (h+1)*D

def SparseClaim881 : Prop := ∀ {I : Type} [Fintype I] [DecidableEq I] (M Q : ℕ), 0 < M →
    ∀ S : Finset ℕ, Sparse881 (M*Q) S →
    ∀ b W : I → ℕ, (∀ i, 0 < W i) → (∀ i, Q ∣ W i) →
    1000000*(S.card + Fintype.card I + 1)^6 < Q →
    ∃ G : Finset (∀ i, Fin (W i)), Fintype.card (∀ i, Fin (W i)) < 2*G.card ∧
      ∀ ω ∈ G, Sparse881 (M*Q) (S ∪ Lift881 M b ω)

def CompleteClaim881 : Prop := ∀ {m : ℕ}, 3 ≤ m → ∀ E : Finset (ZMod (2^m)),
    (∀ x ∈ E, -x ∈ E) → (∀ x ∈ E, ∀ y ∈ E, x+y ∉ E) →
    1000000*(E.card+1)^3 < 2^m →
    ∃ D : Finset (ZMod (2^m)), E ⊆ D ∧
      (∀ x ∈ D, -x ∈ D) ∧ (∀ x ∈ D, ∀ y ∈ D, x+y ∉ D) ∧
      ∀ x : ZMod (2^m), x ∈ D ∨ ∃ y ∈ D, ∃ z ∈ D, y+z=x

def Ready881 (N : ℕ) (S : Finset ℕ) : Prop :=
  0 ∈ S ∧ 1 ∈ S ∧ S.card ≤ N ∧ (∀ x ∈ S, x ≤ 10^15*N^200) ∧ Sparse881 (N^10) S

def Moves881 (N : ℕ) (S : Finset ℕ) (a : ℕ) (T : Finset ℕ) : Prop :=
  Ready881 (N^16) T ∧ S ⊆ T ∧
  (∀ x ∈ T, x ≤ 5000000*N^200 → x ∈ S) ∧
  (∀ y, 10^14*N^200 ≤ y → y ≤ 10^14*(N^16)^200 → y ∈ 2002 • (T : Set ℕ)) ∧
  ∃ v, N ≤ v ∧ v ≤ 5000000*(N^16)^200 ∧ v ∉ 2003 • ((T : Set ℕ) \ {a})

def Step881 : Prop :=
  ∀ m : ℕ, 100 ≤ m → ∀ S, Ready881 (2^m) S →
    ∀ a ∈ S, 0 < a → a ≤ 2^m → ∃ T, Moves881 (2^m) S a T

def number881 (i : ℕ) := 2^(100*16^i)

lemma numberSucc881 (i : ℕ) : number881 (i+1) = (number881 i)^16 := by
  unfold number881
  rw [pow_succ (16 : ℕ) i, ← mul_assoc, pow_mul]

lemma numberMono881 : StrictMono number881 := by
  intro i j h
  exact Nat.pow_lt_pow_right (by decide)
    (Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_right (by decide) h) (by decide))

lemma numberBig881 (i : ℕ) : 2 ≤ number881 i :=
  (show 2 ≤ number881 0 by decide).trans (numberMono881.monotone (Nat.zero_le i))

lemma asBig881 (N : ℕ) : N ≤ N^200 := by
  by_cases h : N = 0
  · simp [h]
  simpa using (Nat.pow_le_pow_right (Nat.pos_of_ne_zero h) (show 1 ≤ 200 by decide))

lemma readyStart881 : Ready881 (number881 0) {0,1} := by
  refine ⟨by simp, by simp, by simpa using numberBig881 0, ?_, ?_⟩
  · intro x hx
    have h := (numberBig881 0).trans (asBig881 _)
    simp at hx
    omega
  · unfold Sparse881
    simp only [mem_insert, mem_singleton]
    intro a ha x hx y hy z hz hxa hya hza
    rcases ha with rfl|rfl <;> rcases hx with rfl|rfl <;>
      rcases hy with rfl|rfl <;> rcases hz with rfl|rfl <;>
      first | contradiction | decide

def choose881 (i : ℕ) (s : Finset ℕ) := if 0 < i ∧ i ∈ s then i else 1

lemma chain881 (step : Step881) :
    ∃ s : ℕ → Finset ℕ, (∀ i, Ready881 (number881 i) (s i)) ∧
      ∀ i, Moves881 (number881 i) (s i) (choose881 i (s i)) (s (i+1)) := by
  have next (i : ℕ) (v : {s // Ready881 (number881 i) s}) :
      ∃ w : {s // Ready881 (number881 (i+1)) s},
        Moves881 (number881 i) v.1 (choose881 i v.1) w.1 := by
    have hm : 100 ≤ 100*16^i := by
      have ht : 1 ≤ (16:ℕ)^i := one_le_pow₀ (by decide)
      omega
    have ha : choose881 i v.1 ∈ v.1 ∧ 0 < choose881 i v.1 ∧ choose881 i v.1 ≤ number881 i := by
      unfold choose881
      split_ifs with h
      · exact ⟨h.2, h.1, numberMono881.id_le i⟩
      · exact ⟨v.property.2.1, by decide, le_trans (by decide : 1 ≤ 2) (numberBig881 i)⟩
    obtain ⟨T,hT⟩ := step _ hm v.1 v.property _ ha.1 ha.2.1 ha.2.2
    exact ⟨⟨T, by rw [numberSucc881]; exact hT.1⟩, hT⟩
  choose f hf using next
  let seq : ∀ i : ℕ, {s // Ready881 (number881 i) s} :=
    Nat.rec ⟨_, readyStart881⟩ f
  exact ⟨fun i => (seq i).1, fun i => (seq i).2, fun i => hf i (seq i)⟩

lemma basisChain881 (s : ℕ → Finset ℕ)
    (hm : ∀ i, Moves881 (number881 i) (s i) (choose881 i (s i)) (s (i+1))) :
    (⋃ i, (s i : Set ℕ)).IsAsymptoticAddBasisOfOrder 2002 := by
  unfold Set.IsAsymptoticAddBasisOfOrder
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [eventually_ge_atTop (10^14*(number881 0)^200)] with y hy
  have aux (i : ℕ) (h : y ≤ 10^14*(number881 (i+1))^200) :
      y ∈ 2002 • (⋃ i, (s i : Set ℕ)) := by
    induction i with
    | zero =>
      rw [numberSucc881] at h
      exact monoAdd881 2002 (Set.subset_iUnion _ 1) ((hm 0).2.2.2.1 y hy h)
    | succ i ih =>
      by_cases h' : y ≤ 10^14*number881 (i+1)^200
      · exact ih h'
      rw [numberSucc881 (i+1)] at h
      exact monoAdd881 2002 (Set.subset_iUnion _ (i+1+1))
        ((hm (i+1)).2.2.2.1 y (le_of_not_ge h') h)
  apply aux y
  have h := (numberMono881.id_le (y+1)).trans (asBig881 _)
  change y+1 ≤ _ at h
  omega

lemma noInfiniteRemoval881 (s : ℕ → Finset ℕ)
    (hs : ∀ i, Ready881 (number881 i) (s i))
    (hm : ∀ i, Moves881 (number881 i) (s i) (choose881 i (s i)) (s (i+1)))
    (B : Set ℕ) (hb : B ⊆ ⋃ i, (s i : Set ℕ)) (hi : B.Infinite) :
    ¬ (((⋃ i, (s i : Set ℕ)) \ B) ∪ {0}).IsAsymptoticAddBasisOfOrder 2003 := by
  have mono : Monotone s := monotone_nat_of_le_succ fun i => (hm i).2.1
  have closed (x i : ℕ) (hx : x ∈ ⋃ i, (s i : Set ℕ))
      (h : x ≤ 5000000 * number881 i ^ 200) : x ∈ s i := by
    obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hx
    induction j with
    | zero => exact mono (Nat.zero_le i) hj
    | succ j ih =>
      by_cases hj' : j < i
      · exact mono (Nat.succ_le_of_lt hj') hj
      exact ih ((hm j).2.2.1 x hj (h.trans (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_left (numberMono881.monotone (le_of_not_gt hj')) _))))
  intro basis
  unfold Set.IsAsymptoticAddBasisOfOrder at basis
  rw [Nat.cofinite_eq_atTop, eventually_atTop] at basis
  obtain ⟨b,hb'⟩ := basis
  obtain ⟨i,hBi,hib⟩ := hi.exists_gt b
  have hin : i ≤ number881 i := numberMono881.id_le i
  have hsi : i ∈ s i := closed i i (hb hBi) (by have := hin.trans (asBig881 _); omega)
  obtain ⟨v,hlo,hhi,hv⟩ := (hm i).2.2.2.2
  rw [choose881, if_pos (show 0 < i ∧ i ∈ s i from ⟨by omega, hsi⟩)] at hv
  rw [← numberSucc881] at hhi
  obtain ⟨f,hf,rfl⟩ := Set.mem_nsmul_iff_sum.mp (hb' v (by omega))
  apply hv
  refine Set.mem_nsmul_iff_sum.mpr ⟨f, fun j => ?_, rfl⟩
  rcases hf j with hj | hj
  · have hle : f j ≤ ∑ k, f k := single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ j)
    refine ⟨closed _ _ hj.1 (hle.trans hhi), ?_⟩
    exact fun he => hj.2 ((show f j = i from he).symm ▸ hBi)
  · rw [show f j = 0 from hj]
    exact ⟨(hs (i+1)).1, by simp; omega⟩

lemma nextBasis881 {A B : Set ℕ} {n : ℕ} (h : A ⊆ B) (h0 : 0 ∈ B)
    (ha : A.IsAsymptoticAddBasisOfOrder n) : B.IsAsymptoticAddBasisOfOrder (n+1) := by
  filter_upwards [ha] with x hx
  rw [add_nsmul, one_nsmul]
  exact Set.mem_add.mpr ⟨x, monoAdd881 n h hx, 0, h0, add_zero _⟩

lemma result881 (step : Step881) :
    ¬ ∀ (k : ℕ) (A : Set ℕ), IsMinimalAsymptoticAddBasisOfOrder k A →
      ∃ (B : Set ℕ), B ⊆ A ∧ B.Infinite ∧ (A \ B).IsAsymptoticAddBasisOfOrder (k+1) := by
  obtain ⟨s,hs,hm⟩ := chain881 step
  let A := ⋃ i, (s i : Set ℕ)
  have hno (B : Set ℕ) (hb : B ⊆ A) (hi : B.Infinite) :
      ¬ ((A \ B) ∪ {0}).IsAsymptoticAddBasisOfOrder 2003 := noInfiniteRemoval881 s hs hm B hb hi
  have hmin : IsMinimalAsymptoticAddBasisOfOrder 2002 A :=
    ⟨basisChain881 s hm, fun B hb hi he =>
      hno B hb hi (nextBasis881 Set.subset_union_left (Or.inr rfl) he)⟩
  intro h
  obtain ⟨B,hb,hi,hb'⟩ := h 2002 A hmin
  exact hno B hb hi (Filter.Eventually.mono hb' (fun _ hx => monoAdd881 2003 Set.subset_union_left hx))

def residues881 (M : ℕ) (S : Finset ℕ) (a : ℕ) : Finset (ZMod M) :=
  ((S.erase a).image fun x : ℕ => (x : ZMod M) - a) ∪ ((S.erase a).image fun x : ℕ => (a : ZMod M) - x)

lemma sizeResidues881 (M : ℕ) (S : Finset ℕ) (a : ℕ) :
    (residues881 M S a).card ≤ 2*S.card := by
  apply (card_union_le _ _).trans
  rw [two_mul]
  exact Nat.add_le_add (card_image_le.trans (card_le_card (erase_subset _ _)))
    (card_image_le.trans (card_le_card (erase_subset _ _)))

lemma memResidues881 {M : ℕ} {S : Finset ℕ} {a : ℕ} {t : ZMod M} :
    t ∈ residues881 M S a ↔ ∃ x ∈ S, x ≠ a ∧
      (t = (x : ZMod M) - a ∨ t = (a : ZMod M) - x) := by
  simp only [residues881, mem_union, mem_image, mem_erase]
  aesop

lemma symmResidues881 (M : ℕ) (S : Finset ℕ) (a : ℕ) :
    ∀ t ∈ residues881 M S a, -t ∈ residues881 M S a := by
  intro t ht
  obtain ⟨x,hx,hn,h⟩ := memResidues881.mp ht
  refine memResidues881.mpr ⟨x,hx,hn,?_⟩
  rcases h with rfl|rfl
  · exact Or.inr (neg_sub _ _)
  · exact Or.inl (neg_sub _ _)

lemma freeResidues881 (M : ℕ) (S : Finset ℕ) (a : ℕ)
    (hS : Sparse881 M S) (ha : a ∈ S) :
    ∀ x ∈ residues881 M S a, ∀ y ∈ residues881 M S a, x+y ∉ residues881 M S a := by
  intro x hx y hy hz
  obtain ⟨p,hp,hpa,hx'⟩ := memResidues881.mp hx
  obtain ⟨q,hq,hqa,hy'⟩ := memResidues881.mp hy
  obtain ⟨r,hr,hra,hz'⟩ := memResidues881.mp hz
  have h2 (x y z : ℕ) (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S)
      (hxa : x ≠ a) (hya : y ≠ a) (hza : z ≠ a) :
      (x : ZMod M)+y ≠ z+a := by
    simpa only [Nat.cast_add] using mt (ZMod.natCast_eq_natCast_iff _ _ M).mp
      (hS a ha x hx y hy z hz hxa hya hza).1
  have h3 : (p : ZMod M)+q+r ≠ 3*a := by
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using
      mt (ZMod.natCast_eq_natCast_iff _ _ M).mp
        (hS a ha p hp q hq r hr hpa hqa hra).2
  have hP := h2 q r p hq hr hp hqa hra hpa
  have hQ := h2 p r q hp hr hq hpa hra hqa
  have hR := h2 p q r hp hq hr hpa hqa hra
  rcases hx' with rfl|rfl <;> rcases hy' with rfl|rfl <;> rcases hz' with h|h
  · apply hR; linear_combination h
  · apply h3; linear_combination h
  · apply hP; linear_combination -h
  · apply hQ; linear_combination h
  · apply hQ; linear_combination -h
  · apply hP; linear_combination h
  · apply h3; linear_combination -h
  · apply hR; linear_combination -h

lemma forbidsTriple881 {M a v : ℕ} (D : Finset (ZMod M))
    (hs : ∀ x ∈ D, -x ∈ D) (hf : ∀ x ∈ D, ∀ y ∈ D, x+y ∉ D)
    {A : Set ℕ} (hA : ∀ x ∈ A, (x : ZMod M)-a ∈ D)
    (hv : v ∈ 3 • A) (he : (v : ZMod M) = 3*a) : False := by
  obtain ⟨x,hx,y,hy,z,hz,rfl⟩ := asTriple881 hv
  push_cast at he
  apply hf _ (hA x hx) _ (hA y hy)
  rw [show (x:ZMod M) - a + (y-a) = -(z-a) by linear_combination he]
  exact hs _ (hA z hz)

lemma private881 {M a v L w : ℕ} (T : Finset ℕ) (D : Finset (ZMod M))
    (hs : ∀ x ∈ D, -x ∈ D) (hf : ∀ x ∈ D, ∀ y ∈ D, x+y ∉ D)
    (hA : ∀ x ∈ T, x ≠ a → (x : ZMod M)-a ∈ D)
    (hsize : ∀ x ∈ T, x ≤ v → x ≤ L ∨ M ∣ x ∧ x ≤ w)
    (hv : 1999*w + 2003*L < v) (he : (v : ZMod M) = 3*a) :
    v ∉ 2003 • ((T : Set ℕ) \ {a}) := by
  classical
  intro h
  obtain ⟨f,hf',hSum⟩ := Set.mem_nsmul_iff_sum.mp h
  let R := univ.filter (fun i => M ∣ f i ∧ f i ≤ w)
  have hR : 2000 ≤ R.card := by
    by_contra! hsmall
    have hu (i : Fin 2003) : f i ≤ (if i ∈ R then w else 0) + L := by
      have hle : f i ≤ v := hSum ▸ single_le_sum (fun j _ => Nat.zero_le (f j)) (mem_univ i)
      rcases hsize _ (hf' i).1 hle with hi | hi
      · omega
      · rw [if_pos (show i ∈ R by simp [R, hi])]
        omega
    have hbound := (sum_le_sum (s := univ) (fun i _ => hu i))
    rw [hSum, sum_add_distrib, ← sum_filter] at hbound
    simp only [filter_mem_eq_inter, univ_inter, sum_const, card_univ, Fintype.card_fin,
      smul_eq_mul] at hbound
    have hw := Nat.mul_le_mul_right w (show R.card ≤ 1999 by omega)
    omega
  obtain ⟨s,hsR,hsc⟩ := exists_subset_card_eq hR
  have hz : ((∑ i ∈ s, f i : ℕ) : ZMod M) = 0 := by
    rw [Nat.cast_sum]
    apply sum_eq_zero
    intro i hi
    exact (ZMod.natCast_eq_zero_iff _ _).mpr (mem_filter.mp (hsR hi)).2.1
  have hcomp : sᶜ.card = 3 := by rw [card_compl, Fintype.card_fin, hsc]
  have hsum : (∑ i ∈ sᶜ, f i) ∈ 3 • ((T : Set ℕ) \ {a}) := by
    rw [← hcomp]
    exact sumByFinset881 sᶜ f (fun i _ => hf' i)
  apply forbidsTriple881 D hs hf (A := ((T : Set ℕ) \ {a}))
    (a := a) (fun x hx => hA x hx.1 hx.2) hsum
  rw [← hSum, ← sum_add_sum_compl s, Nat.cast_add, hz, zero_add] at he
  exact he

lemma pairResidues881 {M a y : ℕ} [NeZero M] (T : Finset ℕ) (D : Finset (ZMod M))
    (hD : ∀ x : ZMod M, x ∈ D ∨ ∃ u ∈ D, ∃ v ∈ D, u+v=x)
    (ha : a ∈ T) (ha' : a ≤ y)
    (hrep : ∀ d ∈ D, ∃ t ∈ T, t ≤ y ∧ (t : ZMod M)-a=d) (v : ℕ) :
    ∃ z ∈ 2 • (T : Set ℕ), z ≤ 2*y ∧ (z : ZMod M) = v := by
  rcases hD ((v:ZMod M)-a-a) with h|⟨i,hi,j,hj,h⟩
  · obtain ⟨x,hx,hx',he⟩ := hrep _ h
    refine ⟨x+a, asPair881 rfl hx ha, by omega, ?_⟩
    push_cast
    linear_combination he
  · obtain ⟨x,hx,hx',he⟩ := hrep _ hi
    obtain ⟨z,hz,hz',he'⟩ := hrep _ hj
    refine ⟨x+z, asPair881 rfl hx hz, by omega, ?_⟩
    push_cast
    linear_combination he + he' + h

abbrev Cell881 := ℕ × ℕ × ℕ

def top881 (m N : ℕ) := 2^(3000*m-20) * N^190

private lemma grid881 (m N J u v : ℕ) :
    ∃ C : Finset Cell881, C.card ≤ (J+1)*((v+1-u)*(3000*m+1)) ∧
      ∀ c, c ∈ C ↔ (0 ≤ c.1 ∧ c.1 ≤ J) ∧ (u ≤ c.2.1 ∧ c.2.1 ≤ v) ∧
        c.2.2 ∈ (Icc 0 (3000*m-20)).image (fun e => 2^e*N^190) := by
  refine ⟨(Icc 0 J) ×ˢ ((Icc u v) ×ˢ ((Icc 0 (3000*m-20)).image
    (fun e => 2^e*N^190))), ?_, ?_⟩
  · rw [card_product,card_product,Nat.card_Icc,Nat.card_Icc,Nat.sub_zero]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
      (card_image_le.trans (by rw [Nat.card_Icc]; omega)))
  · intro c
    rw [mem_product,mem_product,mem_Icc,mem_Icc]

def cells881 (m N : ℕ) : Finset Cell881 :=
  (grid881 m N 100000000 999999998 1999999997).choose

lemma memCells881 (m N : ℕ) (c : Cell881) :
    c ∈ cells881 m N ↔ (0 ≤ c.1 ∧ c.1 ≤ 100000000) ∧
      (999999998 ≤ c.2.1 ∧ c.2.1 ≤ 1999999997) ∧
      c.2.2 ∈ (Icc 0 (3000*m-20)).image (fun e => 2^e*N^190) :=
  (grid881 m N 100000000 999999998 1999999997).choose_spec.2 c

def Dense881 (M B : ℕ) (T : Set ℕ) (c : Cell881) : Prop :=
  ∃ K : Finset ℕ, K.card < 1000 * c.2.2 ∧
    ∀ x ∈ Icc (1000 * c.2.2) (4000 * c.2.2), x ∉ K →
    M*(c.1*(3999500000000*B) + 1000*c.2.1*c.2.2 + x) ∈ 1000 • T

def High881 (N B x : ℕ) : Prop :=
  5000000*N^200 < x ∧ x ≤ 10^15 * N^3200 ∧ N^10 ∣ x ∧
    (x ≤ N^10*(2000008000*B) ∨ N^10*(3999500000000*B) ≤ x)

lemma denseMono881 {M B : ℕ} {S T : Set ℕ} {c : Cell881}
    (hs : S ⊆ T) (h : Dense881 M B S c) : Dense881 M B T c := by
  obtain ⟨K,hk,hmem⟩ := h
  exact ⟨K,hk,fun x hx hn => monoAdd881 _ hs (hmem x hx hn)⟩

lemma topIdentity881 (m : ℕ) (hm : 100 ≤ m) (N : ℕ) (hN : N = 2^m) :
    top881 m N * 1048576 = N^3190 := by
  unfold top881
  rw [show (1048576 : ℕ) = 2^20 by decide, mul_right_comm, ← pow_add,
    Nat.sub_add_cancel (by omega : 20 ≤ 3000*m), Nat.mul_comm 3000,
    pow_mul, ← hN, ← pow_add]

lemma topLarge881 (m : ℕ) (hm : 100 ≤ m) (N : ℕ) :
    4096 * N^190 ≤ top881 m N :=
  Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 2)
    (by omega : 12 ≤ 3000*m-20))

lemma productIdentity881 (m : ℕ) (hm : 100 ≤ m) (N : ℕ) (hN : N = 2^m) :
    (N^10 * top881 m N) * 1048576 = N^3200 := by
  rw [mul_assoc, topIdentity881 m hm N hN, ← pow_add]

lemma countCells881 (m N : ℕ) (hm : 100 ≤ m) (hN : N = 2^m) : (cells881 m N).card ≤ N := by
  have hcount (k : ℕ) (hk : 100 ≤ k) :
      100000001*(1000000000*(3000*k+1)) ≤ 2^k := by
    induction k, hk using Nat.le_induction with
    | base => decide
    | succ k hk ih => rw [pow_succ]; linarith only [ih,hk]
  exact (grid881 m N 100000000 999999998 1999999997).choose_spec.1.trans
    ((hcount m hm).trans_eq hN.symm)

lemma densePair881 {M B j u b : ℕ} {T : Set ℕ}
    (h : Dense881 M B T (j,u,b)) (h' : Dense881 M B T (0,u,b))
    (x : ℕ) (hl : 2000*(u+2)*b ≤ x) (hr : x ≤ 2000*(u+3)*b) :
    M*(j*(3999500000000*B) + x) ∈ 2000 • T := by
  obtain ⟨J,hJ,hJ'⟩ := h
  obtain ⟨K,hK,hK'⟩ := h'
  dsimp at hJ hK hJ' hK'
  have hl' : 2000*u*b+4000*b ≤ x := by linarith only [hl]
  have hr' : x ≤ 2000*u*b+6000*b := by linarith only [hr]
  obtain ⟨p,hp,q,hq,hp',hq',he⟩ :=
    splitDense881 (a := x-2000*u*b) hJ hK (by omega) (by omega)
  rw [← Nat.mul_assoc 4 1000] at hp hq
  rw [show (2000 : ℕ) = 1000+1000 by decide, add_nsmul]
  refine Set.mem_add.mpr ⟨_, hJ' p hp hp', _, hK' q hq hq', ?_⟩
  have hx : x = 2000*u*b + (p+q) := by omega
  rw [hx]
  ring

lemma coverSuccessive881 {P : ℕ → Prop} (f : ℕ → ℕ) (l r : ℕ) (hl : l ≤ r)
    (step : ∀ i, l ≤ i → i ≤ r → ∀ x, f i ≤ x → x ≤ f (i+1) → P x)
    (x : ℕ) (hx : f l ≤ x) (hx' : x ≤ f (r+1)) : P x := by
  induction r, hl using Nat.le_induction with
  | base => exact step l le_rfl le_rfl x hx hx'
  | succ r hr ih =>
    by_cases h : x ≤ f (r+1)
    · exact ih (fun i hi hi' => step i hi (by omega)) h
    · exact step (r+1) (by omega) le_rfl x (le_of_not_ge h) hx'

lemma coverCells881 (m N : ℕ) (hm : 100 ≤ m) (hN : N = 2^m) (T : Set ℕ)
    (hd : ∀ c ∈ cells881 m N, Dense881 (N^10) (top881 m N) T c)
    (x : ℕ) (hl : 2000000000000*N^190 ≤ x) (hr : x ≤ 10^14*N^3190) :
    N^10*x ∈ 2000 • T := by
  let B := top881 m N
  let P := 3999500000000*B
  have hb1 : B*1048576 = N^3190 := topIdentity881 m hm N hN
  have hb2 : 4096*N^190 ≤ B := topLarge881 m hm N
  have row (j : ℕ) (hj : j ≤ 100000000) (b : ℕ)
      (hb : b ∈ (Icc 0 (3000*m-20)).image (fun e => 2^e*N^190))
      (z : ℕ) (hz : 2000000000000*b ≤ z) (hz' : z ≤ 4000000000000*b) :
      N^10*(j*P+z) ∈ 2000 • T := by
    apply coverSuccessive881 (P := fun t => N^10*(j*P+t) ∈ 2000 • T)
      (fun i => 2000*(i+2)*b) 999999998 1999999997 (by decide) _ z
      (by simpa using hz) (by simpa using hz')
    intro u hu hu' t ht ht'
    have cell (k : ℕ) (hk : k ≤ 100000000) : (k,u,b) ∈ cells881 m N := by
      rw [memCells881]
      exact ⟨⟨Nat.zero_le _,hk⟩,⟨hu,hu'⟩,hb⟩
    have d1 := hd (j,u,b) (cell j hj)
    have d2 := hd (0,u,b) (cell 0 (Nat.zero_le _))
    exact densePair881 d1 d2 t ht ht'
  have band (j : ℕ) (hj : j ≤ 100000000) (z : ℕ) (hz : 2000000000000*N^190 ≤ z)
      (hz' : z ≤ 4000000000000*B) : N^10*(j*P+z) ∈ 2000 • T := by
    refine coverSuccessive881 (P := fun t => N^10*(j*P+t) ∈ 2000 • T)
      (fun e => 2000000000000*(2^e*N^190)) 0 (3000*m-20) (by omega) ?_ z
      (by simpa using hz) ?_
    · intro e he he' t ht ht'
      apply row j hj (2^e*N^190) (mem_image.mpr ⟨e,mem_Icc.mpr ⟨he,he'⟩,rfl⟩) t ht
      rw [pow_succ (2:ℕ) e] at ht'
      linarith only [ht']
    · unfold B top881 at hz'
      rw [pow_succ (2:ℕ) (3000*m-20)]
      linarith only [hz']
  refine coverSuccessive881 (P := fun t => N^10*t ∈ 2000 • T)
    (fun j => j*P + 2000000000000*N^190) 0 100000000 (by decide) ?_ x
    (by simpa using hl) ?_
  · intro j _ hj z hz hz'
    rw [Nat.add_mul, one_mul] at hz'
    have he : P = 3999500000000*B := rfl
    have hh := band j hj (z-j*P) (by omega) (by omega)
    rwa [Nat.add_sub_of_le (by omega : j*P ≤ z)] at hh
  · unfold P
    omega

lemma Nlarge881 (m N : ℕ) (hm : 100 ≤ m) (hN : N = 2^m) : 10^20 ≤ N :=
  hN ▸ le_trans (by decide : 10^20 ≤ (2:ℕ)^100) (Nat.pow_le_pow_right (by decide) hm)

set_option exponentiation.threshold 12000 in
lemma Blarge881 (m N : ℕ) (hm : 100 ≤ m) (hN : N = 2^m) :
    10^30 * N^200 ≤ N^10 * top881 m N := by
  have h := Nlarge881 m N hm hN
  have hpos : 0 < N := by omega
  have ht : 10^37 ≤ N^3000 := by
    apply le_trans (by decide : 10^37 ≤ (10^20)^2)
    exact (Nat.pow_le_pow_left h _).trans (Nat.pow_le_pow_right hpos (by decide))
  have hl := Nat.mul_le_mul_right (N^200) ht
  rw [← pow_add, ← productIdentity881 m hm N hN] at hl
  omega

lemma limitSamples881 (N : ℕ) (hN : 10^20 ≤ N) :
    N + N^10 + N*(1000*N^12) ≤ N^16 := by
  have h₁ : N ≤ N^13 := by simpa using (Nat.pow_le_pow_right
      (show 0 < N by omega) (by decide : 1 ≤ 13))
  have h₂ : N^10 ≤ N^13 := Nat.pow_le_pow_right (by omega) (by decide)
  have h₃ : 1002 ≤ N^3 := by
    exact le_trans (by decide : (1002 : ℕ) ≤ (10^20)^3) (Nat.pow_le_pow_left hN _)
  have h₄ := Nat.mul_le_mul_left (N^13) h₃
  rw [← pow_add] at h₄
  rw [show N*(1000*N^12)=1000*N^13 by ring]
  change N^13 * 1002 ≤ N^16 at h₄
  omega

lemma sparseSize881 (N a b : ℕ) (hN : 10^20 ≤ N) (hab : a+b ≤ N^16) :
    1000000*(a+b+1)^6 < N^150 := by
  have hn : 1 ≤ N^16 := one_le_pow₀ (by omega)
  have h : 1000000*2^6 < N^54 :=
    lt_of_lt_of_le (by decide : (1000000:ℕ)*2^6 < (10^20)^54) (Nat.pow_le_pow_left hN _)
  calc
    _ ≤ 1000000*(2*N^16)^6 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
    _ = 1000000*2^6*N^96 := by rw [mul_pow, mul_assoc, ← pow_mul]
    _ < N^54*N^96 := Nat.mul_lt_mul_of_pos_right h (by positivity)
    _ = _ := by rw [← pow_add]

lemma residueSize881 (N a : ℕ) (hN : 10^20 ≤ N) (ha : a ≤ 2*N) :
    1000000*(a+1)^3 < N^10 := by
  have h : 1000000*3^3 < N^7 :=
    lt_of_lt_of_le (by decide : (1000000:ℕ)*3^3 < (10^20)^7) (Nat.pow_le_pow_left hN _)
  calc
    _ ≤ 1000000*(3*N)^3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
    _ = 1000000*3^3*N^3 := by rw [mul_pow, mul_assoc]
    _ < N^7*N^3 := Nat.mul_lt_mul_of_pos_right h (by positivity)
    _ = _ := by rw [← pow_add]

lemma cellBounds881 {m N : ℕ} {c : Cell881}
    (hc : c ∈ cells881 m N) :
    c.1 ≤ 100000000 ∧ 999999998 ≤ c.2.1 ∧ c.2.1 ≤ 1999999997 ∧
    N^190 ≤ c.2.2 ∧ c.2.2 ≤ top881 m N ∧ N^150 ∣ c.2.2 := by
  rw [memCells881] at hc
  obtain ⟨e,he,he'⟩ := mem_image.mp hc.2.2
  refine ⟨hc.1.2,hc.2.1.1,hc.2.1.2,?_⟩
  rw [← he']
  exact ⟨Nat.le_mul_of_pos_left _ (by positivity),
    Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (mem_Icc.mp he).2),
    dvd_mul_of_dvd_right (pow_dvd_pow N (by decide : 150 ≤ 190)) _⟩

set_option exponentiation.threshold 12000 in
lemma sampleRichBounds881 (N b : ℕ) (hN : 10^20 ≤ N) (hb : b ≤ N^3190) :
    1000*(999+1) ≤ N^12 ∧ 1000*(999+1)*b ≤ (N^12)^(999+1) := by
  have h : 1000*(999+1) ≤ N^12 :=
    le_trans (by decide : (1000 : ℕ)*(999+1) ≤ (10^20)^12) (Nat.pow_le_pow_left hN _)
  refine ⟨h, (Nat.mul_le_mul h hb).trans ?_⟩
  have hpos : 0 < N := by omega
  rw [← pow_add, ← pow_mul]
  exact Nat.pow_le_pow_right hpos (by decide)

lemma prepare881 (complete : CompleteClaim881) (m N : ℕ) (hm : 100 ≤ m) (hN : N = 2^m)
    (S : Finset ℕ) (hsize : S.card ≤ N) (hs : Sparse881 (N^10) S)
    (a : ℕ) (ha : a ∈ S) :
    ∃ D : Finset (ZMod (N^10)), residues881 (N^10) S a ⊆ D ∧
      (∀ x ∈ D, -x ∈ D) ∧ (∀ x ∈ D, ∀ y ∈ D, x+y ∉ D) ∧
      ∀ x : ZMod (N^10), x ∈ D ∨ ∃ y ∈ D, ∃ z ∈ D, y+z=x := by
  have hC := residueSize881 N _ (Nlarge881 m N hm hN)
    ((sizeResidues881 (N^10) S a).trans (Nat.mul_le_mul_left _ hsize))
  have hf := freeResidues881 (N^10) S a hs ha
  rw [show N^10 = 2^(m*10) by rw [hN, pow_mul]] at hC hf ⊢
  exact complete (by omega) _ (symmResidues881 _ S a) hf hC

lemma liftedSparse881 {N : ℕ} {S : Finset ℕ} (hs : Sparse881 (N^10) S) :
    Sparse881 (N^10*N^150) S := by
  intro a ha x hx y hy z hz hxa hya hza
  have h := hs a ha x hx y hy z hz hxa hya hza
  exact ⟨fun he => h.1 (he.of_dvd (dvd_mul_right _ _)),
    fun he => h.2 (he.of_dvd (dvd_mul_right _ _))⟩

lemma liftCard881 {I : Type} [Fintype I] (M : ℕ) (b : I → ℕ) {W : I → ℕ}
    (ω : ∀ i, Fin (W i)) :
    (Lift881 M b ω).card ≤ Fintype.card I := card_image_le.trans_eq card_univ

def lowOffset881 (N a : ℕ) (d : ZMod (N^10)) : ℕ := 10000000*N^200 + (a+d.val)%(N^10)

lemma lowCard881 (N a : ℕ) (hN : 0 < N) (d : ZMod (N^10)) (v : Fin (N^150)) :
    5000000*N^200 < lowOffset881 N a d + N^10*v.val ∧
      lowOffset881 N a d + N^10*v.val ≤ 20000000*N^200 := by
  have hv := Nat.mul_le_mul_left (N^10) v.isLt.le
  rw [← pow_add] at hv
  have hv' : N^10*v.val ≤ N^200 := hv.trans (Nat.pow_le_pow_right hN (by decide))
  have hd := (Nat.mod_lt (a+d.val) (show 0 < N^10 by positivity)).trans_le
    (Nat.pow_le_pow_right hN (by decide : 10 ≤ 200))
  have hp : 0 < N^200 := by positivity
  unfold lowOffset881
  constructor
  · apply lt_of_lt_of_le (show 5000000*N^200 < 10000000*N^200 by omega)
    exact le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
  · omega

lemma lowCast881 (N a : ℕ) [NeZero (N^10)] (d : ZMod (N^10)) (v : ℕ) :
    ((lowOffset881 N a d + N^10*v : ℕ) : ZMod (N^10)) - a = d := by
  have hz : ((10000000*N^200 : ℕ) : ZMod (N^10)) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).mpr (dvd_mul_of_dvd_right (pow_dvd_pow N (by decide)) _)
  unfold lowOffset881
  rw [Nat.cast_add, Nat.cast_add, hz, zero_add, ZMod.natCast_mod, Nat.cast_add, ZMod.natCast_zmod_val,
    Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero, add_sub_cancel_left]

lemma low881 (sp : SparseClaim881) (N : ℕ) (hn : 10^20 ≤ N)
    (S : Finset ℕ) (hsize : S.card ≤ N) (hs : Sparse881 (N^10) S)
    (a : ℕ) (D : Finset (ZMod (N^10))) :
    ∃ T : Finset ℕ, S ⊆ T ∧ T.card ≤ N + N^10 ∧ Sparse881 (N^10*N^150) T ∧
      (∀ x ∈ T, x ∈ S ∨
        5000000*N^200 < x ∧ x ≤ 20000000*N^200 ∧ (x : ZMod (N^10))-a ∈ D) ∧
      ∀ d ∈ D, ∃ y ∈ T, y ≤ 20000000*N^200 ∧ (y : ZMod (N^10))-a = d := by
  have hp : 0 < N := by omega
  let _ : NeZero (N^10) := ⟨by positivity⟩
  have hd : Fintype.card D ≤ N^10 := by
    rw [Fintype.card_coe]
    exact (card_le_univ _).trans_eq (ZMod.card _)
  have limit := limitSamples881 N hn
  let b : D → ℕ := fun d => lowOffset881 N a d.val
  let W : D → ℕ := fun _ => N^150
  obtain ⟨G,hG,hG'⟩ := sp (N^10) (N^150) (by positivity) S (liftedSparse881 hs)
    b W (fun _ => pow_pos hp _) (fun _ => dvd_refl _) (sparseSize881 _ _ _ hn (by omega))
  obtain ⟨ω,hω⟩ := card_pos.mp (by omega : 0 < G.card)
  let L := Lift881 (N^10) b ω
  refine ⟨S ∪ L, subset_union_left, (card_union_le S L).trans
    (Nat.add_le_add hsize ((liftCard881 _ b ω).trans hd)), hG' ω hω, ?_, ?_⟩
  · intro x hx
    rcases mem_union.mp hx with h|h
    · exact Or.inl h
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    have hi := lowCard881 N a hp i.val (ω i)
    exact Or.inr ⟨hi.1,hi.2,(lowCast881 N a i.val (ω i).val).symm ▸ i.property⟩
  · intro d hd
    let i : D := ⟨d,hd⟩
    exact ⟨b i + N^10*(ω i).val, mem_union_right _ (mem_image.mpr ⟨i,mem_univ _,rfl⟩),
      (lowCard881 N a hp d (ω i)).2,lowCast881 N a d _⟩

lemma meetHalves881 {Ω : Type} [Fintype Ω] (G H : Finset Ω)
    (hg : Fintype.card Ω < 2*G.card) (hh : Fintype.card Ω < 2*H.card) :
    ∃ ω ∈ G, ω ∈ H := by
  classical
  have hc := card_union_add_card_inter G H
  have hu := card_le_univ (G ∪ H)
  obtain ⟨ω,hω⟩ := card_pos.mp (by omega : 0 < (G ∩ H).card)
  exact ⟨ω,mem_inter.mp hω⟩

def offset881 {h s : ℕ} (u b p : ℕ) (i : Slot881 h s) :=
  (if i.1 = none then p else 0) + u*b

lemma highDense881 (h : ℕ) (hh : h+1 = 1000) (M B : ℕ) (c : Cell881) (s : ℕ)
    (ω : Sample881 h s c.2.2) (hω : (Miss881 ω).card < 1000*c.2.2) :
    Dense881 M B
      (Lift881 M (fun i => M * offset881 c.2.1 c.2.2 (c.1*(3999500000000*B)) i) ω) c := by
  classical
  let g := offset881 (h := h) (s := s) c.2.1 c.2.2 (c.1*(3999500000000*B))
  refine ⟨Miss881 ω, hω, fun x hx hnot => ?_⟩
  have hx' : Hit881 ω x := by
    by_contra no
    apply hnot
    unfold Miss881
    rw [hh]
    exact mem_filter.mpr ⟨hx,no⟩
  obtain ⟨f,hf⟩ := hx'
  let r (j : Option (Fin h)) := M*g (j, f j) + M * (ω (j, f j)).val
  have hr : ∑ j, r j = M*(c.1*(3999500000000*B) + 1000*c.2.1*c.2.2 + x) := by
    have hg : (∑ j, g (j,f j)) = c.1*(3999500000000*B) + (h+1)*c.2.1*c.2.2 := by
      simp only [Fintype.sum_option, g, offset881, reduceCtorEq, ite_true, ite_false,
        zero_add, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
      ring
    rw [hh] at hg
    unfold r
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, hf, hg, mul_add]
    ring
  rw [← hr, show 1000 = Fintype.card (Option (Fin h)) by
    rw [Fintype.card_option, Fintype.card_fin, hh]]
  refine sumByCard881 (I := Option (Fin h)) r ?_
  intro j
  exact mem_image.mpr ⟨(j,f j), mem_univ _,rfl⟩

lemma highBound881 (h : ℕ) (hh : h+1 = 1000) (m N : ℕ) (hm : 100 ≤ m) (hN : N = 2^m)
    (c : Cell881) (hc : c ∈ cells881 m N)
    {s : ℕ} (i : Slot881 h s) (x : ℕ) (hx : x < Width881 h c.2.2 i.1) :
    High881 N (top881 m N)
      (N^10 * offset881 c.2.1 c.2.2 (c.1*(3999500000000*top881 m N)) i + N^10*x) := by
  obtain ⟨hj,hu,hu',hb,hb',_⟩ := cellBounds881 hc
  let B := top881 m N
  let p := if i.1 = none then c.1*(3999500000000*B) else 0
  let z := p + c.2.1*c.2.2 + x
  have hp : p = 0 ∨ 3999500000000*B ≤ p := by
    by_cases h : i.1 = none ∧ c.1 ≠ 0
    · right
      rw [show p = c.1*(3999500000000*B) from if_pos h.1]
      exact Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero h.2)
    · left
      unfold p
      split_ifs with e
      · rw [show c.1 = 0 by tauto, zero_mul]
      · rfl
  have hp' : p ≤ 100000000*(3999500000000*B) := by
    unfold p
    split_ifs
    · exact Nat.mul_le_mul_right _ hj
    · exact Nat.zero_le _
  have hx' : x ≤ 8000*B := by
    have hh : Width881 h c.2.2 i.1 ≤ 8000*c.2.2 := by
      unfold Width881
      split
      · rw [hh]
      · omega
    exact (hx.le.trans hh).trans (Nat.mul_le_mul_left _ hb')
  have hu₁ := Nat.mul_le_mul hu hb
  have hu₂ : c.2.1*c.2.2 ≤ 1999999997*B := Nat.mul_le_mul hu' hb'
  have hz₁ : 999999998*N^190 ≤ z := by unfold z; omega
  have hz₂ : z ≤ 10^15*(B*1048576) := by unfold z; omega
  have hz₃ : z ≤ 2000008000*B ∨ 3999500000000*B ≤ z := by unfold z; omega
  rw [← Nat.left_distrib]
  change High881 N B (N^10*z)
  have hn := Nlarge881 m N hm hN
  have hn' : 0 < N^200 := pow_pos (by omega) _
  refine ⟨?_, ?_, dvd_mul_right _ _, hz₃.imp (Nat.mul_le_mul_left _) (Nat.mul_le_mul_left _)⟩
  · apply lt_of_lt_of_le _ (Nat.mul_le_mul_left (N^10) hz₁)
    rw [mul_left_comm, ← pow_add]
    change 5000000*N^200 < 999999998*N^200
    omega
  · apply (Nat.mul_le_mul_left (N^10) hz₂).trans
    rw [mul_left_comm, topIdentity881 m hm N hN, ← pow_add]

set_option exponentiation.threshold 12000 in
lemma addCell881 (h : ℕ) (hh : h+1 = 1000) (sp : SparseClaim881) (rich : RichClaim881)
    (m N : ℕ) (hm : 100 ≤ m) (hN : N = 2^m)
    (S : Finset ℕ) (hS : Sparse881 (N^10*N^150) S)
    (hs : S.card + 1000*N^12 ≤ N^16) (c : Cell881) (hc : c ∈ cells881 m N) :
    ∃ T : Finset ℕ, S ⊆ T ∧ T.card ≤ S.card + 1000*N^12 ∧ Sparse881 (N^10*N^150) T ∧
      (∀ x ∈ T, x ∈ S ∨ High881 N (top881 m N) x) ∧ Dense881 (N^10) (top881 m N) T c := by
  have hn := Nlarge881 m N hm hN
  have hp : 0 < N := by omega
  obtain ⟨_,_,_,hb,hb',hd⟩ := cellBounds881 hc
  have hbp : 0 < c.2.2 := lt_of_lt_of_le (by positivity) hb
  have hb'' : c.2.2 ≤ N^3190 := by
    apply hb'.trans
    rw [← topIdentity881 m hm N hN]
    exact Nat.le_mul_of_pos_right _ (by decide)
  obtain ⟨hs₁,hs₂⟩ := sampleRichBounds881 N _ hn hb''
  obtain ⟨G,hG,hG'⟩ := rich h (N^12) c.2.2 hbp (by rw [hh]; exact hs₁) (by rw [hh]; exact hs₂)
  let I := Slot881 h (N^12)
  let W : I → ℕ := fun i => Width881 h c.2.2 i.1
  let b : I → ℕ := fun i =>
    N^10 * offset881 c.2.1 c.2.2 (c.1*(3999500000000*top881 m N)) i
  have cardI : Fintype.card I = 1000*N^12 := by
    rw [Fintype.card_prod, Fintype.card_option, Fintype.card_fin, Fintype.card_fin, hh]
  have hw (i : I) : 0 < W i := by
    unfold W Width881
    split <;> positivity
  have hw' (i : I) : N^150 ∣ W i := by
    unfold W Width881
    split
    · exact dvd_mul_of_dvd_right hd _
    · exact hd
  obtain ⟨H,hH,hH'⟩ := sp (N^10) (N^150) (by positivity) S hS b W hw hw'
    (sparseSize881 _ _ _ hn (by rwa [cardI]))
  obtain ⟨ω,hω,hω'⟩ := meetHalves881 G H hG hH
  let T := Lift881 (N^10) b ω
  have hcT : T.card ≤ 1000*N^12 := by
    rw [← cardI]
    exact card_image_le.trans_eq card_univ
  refine ⟨S ∪ T, subset_union_left, (card_union_le S T).trans (Nat.add_le_add_left hcT _),
    hH' _ hω', ?_, denseMono881 (show (T : Set ℕ) ⊆ (↑(S ∪ T) : Set ℕ) from
      fun _ hx => mem_union_right _ hx) (highDense881 h hh _ _ c _ ω (by rw [← hh]; exact hG' _ hω))⟩
  intro x hx
  rcases mem_union.mp hx with hx|hx
  · exact Or.inl hx
  · obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact Or.inr (highBound881 h hh m N hm hN c hc i _ (ω i).isLt)

lemma high881 (sp : SparseClaim881) (rich : RichClaim881)
    (m N : ℕ) (hm : 100 ≤ m) (hN : N = 2^m)
    (S : Finset ℕ) (hS : Sparse881 (N^10*N^150) S) (hs : S.card ≤ N+N^10) :
    ∃ T : Finset ℕ, S ⊆ T ∧ T.card ≤ N^16 ∧ Sparse881 (N^10*N^150) T ∧
      (∀ x ∈ T, x ∈ S ∨ High881 N (top881 m N) x) ∧
      (∀ x, 2000000000000*N^190 ≤ x → x ≤ 10^14*N^3190 → N^10*x ∈ 2000 • (T : Set ℕ)) := by
  have bound (R : Finset Cell881) (hr : R ⊆ cells881 m N) :
      S.card + R.card * (1000*N^12) ≤ N^16 :=
    le_trans (Nat.add_le_add hs (Nat.mul_le_mul_right _
      ((card_le_card hr).trans (countCells881 m N hm hN))))
      (limitSamples881 N (Nlarge881 m N hm hN))
  have recAdd (R : Finset Cell881) (hr : R ⊆ cells881 m N) :
      ∃ T : Finset ℕ, S ⊆ T ∧ T.card ≤ S.card+R.card*(1000*N^12) ∧
        Sparse881 (N^10*N^150) T ∧ (∀ x ∈ T, x ∈ S ∨ High881 N (top881 m N) x) ∧
        ∀ c ∈ R, Dense881 (N^10) (top881 m N) T c := by
    induction R using Finset.induction_on with
    | empty =>
      exact ⟨S, subset_rfl, by simp, hS, fun _ hx => Or.inl hx, by simp⟩
    | @insert c R hc ih =>
      obtain ⟨L,hSL,hL,hSparse,hHigh,hDense⟩ := ih ((subset_insert _ _).trans hr)
      have hbound := bound _ hr
      rw [card_insert_of_notMem hc, add_mul, one_mul, ← add_assoc] at hbound ⊢
      obtain ⟨T,hLT,hT,hT',hTT,hc'⟩ := addCell881 999 rfl sp rich m N hm hN L hSparse
        ((Nat.add_le_add_right hL _).trans hbound) c (hr (mem_insert_self _ _))
      refine ⟨T,hSL.trans hLT,hT.trans (Nat.add_le_add_right hL _),hT',?_,?_⟩
      · intro x hx
        exact (hTT x hx).elim (hHigh x) Or.inr
      · intro d hd
        rcases mem_insert.mp hd with rfl|hd
        · exact hc'
        exact denseMono881 hLT (hDense d hd)
  obtain ⟨T,h₁,h₂,h₃,h₄,h₅⟩ := recAdd (cells881 m N) subset_rfl
  exact ⟨T,h₁,h₂.trans (bound _ subset_rfl),h₃,h₄,coverCells881 m N hm hN T h₅⟩

lemma coverage881 (N : ℕ) (hN : 0 < N) (T : Finset ℕ)
    (hpair : ∀ v : ℕ, ∃ z ∈ 2 • (T : Set ℕ),
      z ≤ 2 * (20000000*N^200) ∧ (z : ZMod (N^10)) = v)
    (hh : ∀ x, 2000000000000*N^190 ≤ x → x ≤ 10^14*N^3190 →
      N^10*x ∈ 2000 • (T : Set ℕ))
    (y : ℕ) (hl : 10^14*N^200 ≤ y) (hr : y ≤ 10^14*(N^16)^200) :
    y ∈ 2002 • (T : Set ℕ) := by
  obtain ⟨z,hz,hz',he⟩ := hpair y
  have hzy : z ≤ y := by omega
  have hd : N^10 ∣ y-z :=
    (Nat.modEq_iff_dvd' hzy).mp ((ZMod.natCast_eq_natCast_iff _ _ _).mp he)
  let x := (y-z)/(N^10)
  have hx : N^10*x + z = y := by rw [show N^10*x = y-z from Nat.mul_div_cancel' hd]; omega
  have hp : 0 < N^10 := by positivity
  have hx₁ : 2000000000000*N^190 ≤ x := by
    apply Nat.le_of_mul_le_mul_left _ hp
    rw [mul_left_comm, ← pow_add]
    change 2000000000000*N^200 ≤ _
    omega
  have hx₂ : x ≤ 10^14*N^3190 := by
    apply Nat.le_of_mul_le_mul_left _ hp
    rw [mul_left_comm (N^10) (10^14), ← pow_add]
    exact (Nat.le.intro hx).trans (by simpa only [← pow_mul] using hr)
  rw [show (2002 : ℕ) = 2000+2 by decide, add_nsmul]
  exact Set.mem_add.mpr ⟨_, hh x hx₁ hx₂, z, hz, hx⟩

set_option exponentiation.threshold 4000 in
lemma privateStep881 (m N : ℕ) (hm : 100 ≤ m) (hN : N = 2^m)
    (T : Finset ℕ) (a : ℕ) (ha : a ≤ N) (D : Finset (ZMod (N^10)))
    (hs : ∀ x ∈ D, -x ∈ D) (hf : ∀ x ∈ D, ∀ y ∈ D, x+y ∉ D)
    (hA : ∀ x ∈ T, x ≠ a → (x : ZMod (N^10))-a ∈ D)
    (hT : ∀ x ∈ T, x ≤ 10^15*N^200 ∨ High881 N (top881 m N) x) :
    ∃ v, N ≤ v ∧ v ≤ 5000000*(N^16)^200 ∧ v ∉ 2003 • ((T : Set ℕ) \ {a}) := by
  let B := top881 m N
  let v := 3999000000000*(N^10*B) + 3*a
  let w := 2000008000*(N^10*B)
  have he : (N^10*B)*1048576 = N^3200 := productIdentity881 m hm N hN
  have hB : 10^30*N^200 ≤ N^10*B := Blarge881 m N hm hN
  have hn := Nlarge881 m N hm hN
  have hle := asBig881 N
  have hl : 0 < N^200 := by omega
  refine ⟨v, by unfold v; omega, ?_, ?_⟩
  · rw [show (N^16)^200 = N^3200 by rw [← pow_mul]]
    unfold v
    omega
  apply private881 T D hs hf hA (L := 10^15*N^200) (w := w)
  · intro x hx hv
    rcases hT x hx with h | ⟨_,_,hd, hw|hw⟩
    · exact Or.inl h
    · exact Or.inr ⟨hd, by unfold w B; rwa [mul_left_comm] at hw⟩
    · rw [mul_left_comm (N^10)] at hw
      change 3999500000000*(N^10*B) ≤ x at hw
      unfold v at hv
      omega
  · unfold w v
    omega
  · unfold v
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, ZMod.natCast_self, zero_mul, mul_zero,
      zero_add, Nat.cast_mul, Nat.cast_ofNat]

set_option exponentiation.threshold 4000 in
lemma stepFor881 (complete : CompleteClaim881) (sp : SparseClaim881) (rich : RichClaim881)
    (m N : ℕ) (hm : 100 ≤ m) (hN : N = 2^m)
    (S : Finset ℕ) (hS : Ready881 N S) (a : ℕ) (ha : a ∈ S) (ha₀ : 0 < a) (ha' : a ≤ N) :
    ∃ T, Moves881 N S a T := by
  obtain ⟨h0,h1,hsize,hmax,hsp⟩ := hS
  have hn := Nlarge881 m N hm hN
  have hp : 0 < N := by omega
  let _ : NeZero (N^10) := ⟨pow_ne_zero _ hp.ne'⟩
  obtain ⟨D,hD,hs,hf,hfull⟩ := prepare881 complete m N hm hN S hsize hsp a ha
  obtain ⟨U,hSU,hUsize,hUsp,hU,hrep⟩ := low881 sp N hn S hsize hsp a D
  obtain ⟨T,hUT,hTsize,hTsp,hT,hh⟩ := high881 sp rich m N hm hN U hUsp hUsize
  have hST := hSU.trans hUT
  have hT' (x : ℕ) (hx : x ∈ T) : x ≤ 10^15*N^200 ∨ High881 N (top881 m N) x := by
    rcases hT _ hx with h|h
    · rcases hU _ h with h|⟨_,h,_⟩
      · exact Or.inl (hmax _ h)
      · exact Or.inl (by omega)
    · exact Or.inr h
  refine ⟨T,⟨hST h0,hST h1,hTsize,?_,?_⟩,hST,?_,?_,?_⟩
  · intro x hx
    rw [show (N^16)^200 = N^3200 by rw [← pow_mul]]
    rcases hT' x hx with h|h
    · exact h.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp (by decide)))
    · exact h.2.1
  · rw [show (N^16)^10 = N^10*N^150 by rw [← pow_mul, ← pow_add]]
    exact hTsp
  · intro x hx hx'
    rcases hT _ hx with h|h
    · exact (hU _ h).resolve_right (fun hh => hh.1.not_ge hx')
    · exact False.elim (h.1.not_ge hx')
  · apply coverage881 N hp T _ hh
    exact pairResidues881 T D hfull (hST ha) (by have := asBig881 N; omega)
      (fun d hd => by
        obtain ⟨y,hy,hy',hy''⟩ := hrep _ hd
        exact ⟨y,hUT hy,hy',hy''⟩)
  · apply privateStep881 m N hm hN T a ha' D hs hf _ hT'
    intro x hx hxa
    rcases hT _ hx with h | h
    · rcases hU _ h with h | ⟨_,_,hd⟩
      · exact hD (memResidues881.mpr ⟨x,h,hxa,Or.inl rfl⟩)
      · exact hd
    · rw [(ZMod.natCast_eq_zero_iff _ _).mpr h.2.2.1]
      exact hD (memResidues881.mpr ⟨0,h0,ha₀.ne,Or.inl (by rw [Nat.cast_zero])⟩)

lemma stageProof881 (complete : CompleteClaim881) (sp : SparseClaim881) (rich : RichClaim881) :
    Step881 := fun m hm => stepFor881 complete sp rich m (2^m) hm rfl

theorem solution : ¬ (∀ (k : ℕ) (A : Set ℕ),
      IsMinimalAsymptoticAddBasisOfOrder k A →
        ∃ (B : Set ℕ), B ⊆ A ∧ B.Infinite ∧
          (A \ B).IsAsymptoticAddBasisOfOrder (k + 1)) := by
  exact result881 (stageProof881 (@complete881) (@sparse881) rich881)

end
end OpenProblemsAttempt
