import FormalConjectures.Wikipedia.UnionClosed

/-!
# Two triple rows and Frankl's conjecture

Author: OpenAI GPT-6, December 2026.

The main result is FranklPair.two_triples. For two distinct three-element
rows P,Q, the local absence of four private traces inside P ∪ Q forces
some point there to occur in at least half the family. The proof uses
integer linear combinations checked by kernel reduction.
-/

/-
# Certificates for two triple rows

We use exact integer linear combinations. A term is the deficit of a
single point, an injection from one trace to a larger one by adjoining a
known row, or an inclusion-exclusion inequality for two traces. Only the
finite arithmetic of the coefficients is checked by kernel reduction.
-/

namespace FranklPair
open Finset UnionClosed

/-- Traces are indexed by natural numbers, with the i-th bit recording membership. -/
def Ban (c : ℕ → ℤ) (s i : ℕ) : Prop :=
  ∀ x : ℕ, x &&& s = 2 ^ i → c x = 0

def deficit (i x : ℕ) : ℤ := if x.testBit i then -1 else 1

/-- Abstract constraints on the numbers of rows realizing each trace. -/
structure Counts (n p q : ℕ) (c : ℕ → ℤ) : Prop where
  nonneg : ∀ x, 0 ≤ c x
  low : ∀ i < n, 1 ≤ ∑ x ∈ range (2 ^ n), deficit i x * c x
  add : ∀ x t, t = p ∨ t = q ∨ t = p ||| q → c x ≤ c (x ||| t)
  unite : ∀ x y, c x + c y ≤ c (x ||| y) + c (p ||| q)
  split : ∀ a b d e : ℕ, a < b → b < d → d < e → e < n →
    let s := 2 ^ a ||| 2 ^ b ||| 2 ^ d ||| 2 ^ e
    Ban c s a ∨ Ban c s b ∨ Ban c s d ∨ Ban c s e
  allowed : ∀ s i, Ban c s i → p &&& s ≠ 2 ^ i ∧ q &&& s ≠ 2 ^ i

/-- Three kinds of inequalities, before attaching nonnegative weights. -/
inductive Term where
  | d (i : ℕ)
  | a (x t : ℕ)
  | u (x y : ℕ)

def Term.valid (n p q : ℕ) : Term → Bool
  | .d i => decide (i < n)
  | .a x t => decide (x < 2 ^ n ∧ (x ||| t) < 2 ^ n ∧ (t = p ∨ t = q ∨ t = p ||| q))
  | .u x y => decide (x < 2 ^ n ∧ y < 2 ^ n ∧ (x ||| y) < 2 ^ n ∧ (p ||| q) < 2 ^ n)

def Term.cost : Term → ℤ
  | .d _ => 1
  | _ => 0

def unit (i x : ℕ) : ℤ := if i = x then 1 else 0

def Term.coeff (p q : ℕ) : Term → ℕ → ℤ
  | .d i, m => deficit i m
  | .a x t, m => unit (x ||| t) m - unit x m
  | .u x y, m => unit (x ||| y) m + unit (p ||| q) m - (unit x m + unit y m)

variable {n p q : ℕ} {c : ℕ → ℤ}

lemma unit_sum (x : ℕ) (h : x < 2 ^ n) :
    ∑ m ∈ range (2 ^ n), unit x m * c m = c x := by
  simp only [unit, ite_mul, one_mul, zero_mul, sum_ite_eq, mem_range, if_pos h]

lemma Term.sound (d : Counts n p q c) (r : Term) (hr : r.valid n p q = true) :
    r.cost ≤ ∑ m ∈ range (2 ^ n), r.coeff p q m * c m := by
  cases r with
  | d i =>
    simp only [valid,decide_eq_true_eq] at hr
    exact d.low i hr
  | a x t =>
    simp only [valid,decide_eq_true_eq] at hr
    simp only [coeff,cost,sub_mul,sum_sub_distrib,unit_sum _ hr.1,unit_sum _ hr.2.1]
    exact sub_nonneg.mpr (d.add x t hr.2.2)
  | u x y =>
    simp only [valid,decide_eq_true_eq] at hr
    simp only [coeff,cost,sub_mul,add_mul,sum_sub_distrib,sum_add_distrib,
      unit_sum _ hr.1,unit_sum _ hr.2.1,unit_sum _ hr.2.2.1,unit_sum _ hr.2.2.2]
    exact sub_nonneg.mpr (d.unite x y)

abbrev Rules := List (ℕ × Term)

def cost : Rules → ℤ
  | [] => 0
  | (w,t) :: l => w * t.cost + cost l

def coeff (p q : ℕ) : Rules → ℕ → ℤ
  | [], _ => 0
  | (w,t) :: l, m => w * t.coeff p q m + coeff p q l m

lemma rules_sound (d : Counts n p q c) (l : Rules)
    (hr : l.all (fun r => r.2.valid n p q) = true) :
    cost l ≤ ∑ m ∈ range (2 ^ n), coeff p q l m * c m := by
  induction l with
  | nil => simp [coeff,cost]
  | cons r l ih =>
    obtain ⟨w,t⟩ := r
    simp only [List.all_cons, Bool.and_eq_true] at hr
    simp only [cost,coeff,add_mul,sum_add_distrib, mul_assoc, ← mul_sum]
    exact add_le_add (mul_le_mul_of_nonneg_left (t.sound d hr.1) (Int.natCast_nonneg _))
      (ih hr.2)

abbrev Restrictions := List (ℕ × ℕ)

def restricted (c : ℕ → ℤ) : Restrictions → Prop
  | [] => True
  | (s,i) :: b => Ban c s i ∧ restricted c b

def forbidden (b : Restrictions) (m : ℕ) : Bool :=
  b.any fun r => decide (m &&& r.1 = 2 ^ r.2)

lemma vanish {b : Restrictions} (hb : restricted c b) {m : ℕ}
    (h : forbidden b m = true) : c m = 0 := by
  unfold forbidden at h
  induction b with
  | nil => simp at h
  | cons r b ih =>
    obtain ⟨s,i⟩ := r
    rw [restricted] at hb
    simp only [List.any_cons, Bool.or_eq_true, decide_eq_true_eq] at h
    exact h.elim (hb.1 m) (ih hb.2)

def verify (n p q : ℕ) (b : Restrictions) (l : Rules) : Bool :=
  l.all (fun r => r.2.valid n p q) && decide (0 < cost l) &&
    (List.range (2 ^ n)).all (fun m => forbidden b m || decide (coeff p q l m ≤ 0))

theorem contradiction (d : Counts n p q c) (b : Restrictions) (hb : restricted c b)
    (l : Rules) (h : verify n p q b l = true) : False := by
  simp only [verify,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,
    List.mem_range,Bool.or_eq_true] at h
  have hle : (∑ m ∈ range (2 ^ n), coeff p q l m * c m) ≤ 0 := by
    apply sum_nonpos
    intro m hm
    rcases h.2 m (mem_range.mp hm) with hv | hl
    · rw [vanish hb hv, mul_zero]
    · exact mul_nonpos_of_nonpos_of_nonneg hl (d.nonneg m)
  exact h.1.2.not_ge ((rules_sound d _ (List.all_eq_true.mpr h.1.1)).trans hle)

end FranklPair
#print axioms FranklPair.contradiction

/-
# Projecting a family onto the union of two rows

Within one trace, the map taking a row to its part outside the window is
injective. The sets of such remainders for two traces need not be disjoint.
Their intersection propagates to the union of the two traces, and their
union propagates to the full trace.
-/

namespace FranklPair
open Finset UnionClosed
variable {α : Type*} [DecidableEq α]
variable {F : Finset (Finset α)} {d : ℕ → α}
variable {n : ℕ} {U X Y : Finset α}

def tag (d : ℕ → α) (X : Finset α) : ℕ → ℕ
  | 0 => 0
  | n + 1 => tag d X n ||| (if d n ∈ X then 2 ^ n else 0)

lemma bit (i : ℕ) : (tag d X n).testBit i = true ↔ i < n ∧ d i ∈ X := by
  induction n with
  | zero => simp [tag]
  | succ n ih =>
    rw [tag,Nat.testBit_or,Bool.or_eq_true,ih]
    by_cases h : d n ∈ X
    · simp only [h,if_true,Nat.testBit_two_pow,decide_eq_true_eq]
      by_cases he : n = i
      · subst i
        simp [h]
      · simp only [he,or_false]
        exact and_congr_left' (by omega)
    · simp only [h,if_false,Nat.zero_testBit,Bool.false_eq_true,or_false]
      by_cases e : i = n
      · simp [e,h]
      · exact and_congr_left' (by omega)

lemma tag_lt : tag d X n < 2 ^ n := by
  induction n with
  | zero => simp [tag]
  | succ n ih =>
    rw [tag]
    apply Nat.or_lt_two_pow
    · rw [pow_succ]
      omega
    · have h := Nat.two_pow_pos n
      rw [pow_succ]
      split <;> omega

lemma tag_union : tag d (X ∪ Y) n = tag d X n ||| tag d Y n := by
  apply Nat.eq_of_testBit_eq
  intro i
  apply Bool.eq_iff_iff.mpr
  rw [Nat.testBit_or,Bool.or_eq_true,bit,bit,bit,mem_union,and_or_left]

def occ (F : Finset (Finset α)) (d : ℕ → α) (n x : ℕ) : ℤ :=
  #(F.filter fun X => tag d X n = x)

def outside (F : Finset (Finset α)) (d : ℕ → α) (n : ℕ) (U : Finset α) (x : ℕ) :
    Finset (Finset α) := (F.filter fun X => tag d X n = x).image (· \ U)

lemma mem_outside {x : ℕ} : Y ∈ outside F d n U x ↔
    ∃ X ∈ F, tag d X n = x ∧ X \ U = Y := by
  simp [outside,and_assoc]

lemma occ_eq (e : (range n).image d = U) (x : ℕ) :
    occ F d n x = #(outside F d n U x) := by
  unfold outside occ
  congr 1
  symm
  apply card_image_iff.mpr
  intro X hx Y hy hxy
  have ht := (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
  ext y
  by_cases h : y ∈ U
  · rw [← e] at h
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    have hk : i < n := mem_range.mp hi
    simpa only [bit,hk,true_and] using
      (show (tag d X n).testBit i = true ↔ (tag d Y n).testBit i = true by rw [ht])
  · simpa only [mem_sdiff,h,not_false_eq_true,and_true] using
      (show y ∈ X \ U ↔ y ∈ Y \ U by rw [show X \ U = Y \ U from hxy])

lemma outside_add (uc : IsUnionClosed F) (hX : X ∈ F) (hsub : X ⊆ U) (x : ℕ) :
    outside F d n U x ⊆ outside F d n U (x ||| tag d X n) := by
  intro Z hZ
  obtain ⟨A,hA,ha,rfl⟩ := mem_outside.mp hZ
  refine mem_outside.mpr ⟨A ∪ X,uc A hA X hX,by rw [tag_union,ha],?_⟩
  ext i
  simp only [mem_sdiff,mem_union]
  grind

lemma occ_add (uc : IsUnionClosed F) (e : (range n).image d = U)
    (hX : X ∈ F) (hsub : X ⊆ U) (x : ℕ) :
    occ F d n x ≤ occ F d n (x ||| tag d X n) := by
  rw [occ_eq e,occ_eq e]
  exact_mod_cast card_le_card (outside_add uc hX hsub x)

lemma outside_up (uc : IsUnionClosed F) (e : (range n).image d = U)
    (hU : U ∈ F) (x : ℕ) : outside F d n U x ⊆ outside F d n U (tag d U n) := by
  intro Z hZ
  obtain ⟨A,hA,_,rfl⟩ := mem_outside.mp hZ
  refine mem_outside.mpr ⟨A ∪ U,uc A hA U hU,?_,by ext; simp; grind⟩
  apply Nat.eq_of_testBit_eq
  intro i
  apply Bool.eq_iff_iff.mpr
  rw [bit,bit]
  refine ⟨fun h => ⟨h.1,?_⟩,fun h => ⟨h.1,mem_union_right _ h.2⟩⟩
  exact e ▸ mem_image_of_mem d (mem_range.mpr h.1)

lemma outside_combine (uc : IsUnionClosed F) (x y : ℕ) :
    outside F d n U x ∩ outside F d n U y ⊆ outside F d n U (x ||| y) := by
  intro Z hZ
  obtain ⟨hx,hy⟩ := mem_inter.mp hZ
  obtain ⟨A,hA,hx',ha⟩ := mem_outside.mp hx
  obtain ⟨B,hB,hy',hb⟩ := mem_outside.mp hy
  refine mem_outside.mpr ⟨A ∪ B,uc A hA B hB,by rw [tag_union,hx',hy'],?_⟩
  ext i
  grind

/-- An inclusion-exclusion inequality for unnormalized trace counts. -/
lemma occ_unite (uc : IsUnionClosed F) (e : (range n).image d = U)
    (hU : U ∈ F) (x y : ℕ) :
    occ F d n x + occ F d n y ≤ occ F d n (x ||| y) + occ F d n (tag d U n) := by
  simp only [occ_eq e]
  have hu := card_le_card (union_subset (outside_up uc e hU x) (outside_up uc e hU y))
  have hi := card_le_card (outside_combine (d := d) (n := n) (U := U) uc x y)
  have he := card_union_add_card_inter (outside F d n U x) (outside F d n U y)
  omega

lemma realized {x : ℕ} (h : occ F d n x ≠ 0) : ∃ X ∈ F, tag d X n = x := by
  have hn : (F.filter fun X => tag d X n = x).Nonempty := by
    apply card_pos.mp
    unfold occ at h
    omega
  obtain ⟨X,hX⟩ := hn
  exact ⟨X,mem_filter.mp hX⟩

lemma occurs (hX : X ∈ F) : occ F d n (tag d X n) ≠ 0 := by
  have hn := card_pos.mpr
    (show (F.filter fun Y => tag d Y n = tag d X n).Nonempty from ⟨X,mem_filter.mpr ⟨hX,rfl⟩⟩)
  unfold occ
  omega

end FranklPair
#print axioms FranklPair.occ_unite

/- Lifting the finite certificate hypotheses from the original family. -/

namespace FranklPair
open Finset UnionClosed
variable {α : Type*} [DecidableEq α]
variable {F : Finset (Finset α)} {d : ℕ → α}
variable {n p q : ℕ} {P Q U : Finset α}

/-- In the selected window, no four points have all four singleton traces. -/
def ThreeAt (F : Finset (Finset α)) (U : Finset α) : Prop :=
  ∀ T ⊆ U, #T = 4 → ¬ ∀ i ∈ T, ∃ X ∈ F, X ∩ T = {i}

/-- A putative failure, with low degrees only on the selected window. -/
structure Failure (F : Finset (Finset α)) (P Q : Finset α) : Prop where
  uc : IsUnionClosed F
  hp : P ∈ F
  hq : Q ∈ F
  small : ThreeAt F (P ∪ Q)
  rare : ∀ i ∈ P ∪ Q, 2 * #(F.filter (i ∈ ·)) < #F

lemma Failure.swap (h : Failure F P Q) : Failure F Q P :=
  ⟨h.uc,h.hq,h.hp,by rw [union_comm]; exact h.small,by rw [union_comm]; exact h.rare⟩

/-- An enumeration of the window and its two distinguished rows. -/
structure Frame (P Q : Finset α) (d : ℕ → α) (n p q : ℕ) : Prop where
  window : (range n).image d = P ∪ Q
  card : #(P ∪ Q) = n
  left : tag d P n = p
  right : tag d Q n = q

lemma low_to_sum {i : ℕ} (hi : i < n) (hl : 2 * #(F.filter (d i ∈ ·)) < #F) :
    1 ≤ ∑ x ∈ range (2 ^ n), deficit i x * occ F d n x := by
  have he : (∑ x ∈ range (2 ^ n), deficit i x * occ F d n x) =
      ∑ X ∈ F, deficit i (tag d X n) := by
    have hf := sum_fiberwise_of_maps_to' (s := F) (t := range (2 ^ n))
      (g := fun X => tag d X n) (fun _ _ => mem_range.mpr tag_lt) (deficit i)
    simpa only [occ,sum_const,nsmul_eq_mul,mul_comm] using hf
  rw [he]
  have he' (X : Finset α) :
      deficit i (tag d X n) = 1 - 2 * (if d i ∈ X then 1 else 0) := by
    by_cases hm : d i ∈ X <;> simp [deficit,bit,hi,hm]
  simp only [he',sum_sub_distrib,← mul_sum,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  omega

lemma private_of_not_ban {s i : ℕ} {E : Finset ℕ}
    (he : E ⊆ range n) (hs : ∀ k, s.testBit k = true ↔ k ∈ E)
    (hi : i ∈ E) (h : ¬ Ban (occ F d n) s i) :
    ∃ X ∈ F, X ∩ E.image d = {d i} := by
  unfold Ban at h
  push Not at h
  obtain ⟨x,hx,hocc⟩ := h
  obtain ⟨X,hX,rfl⟩ := realized hocc
  have hh (k : ℕ) (hk : k ∈ E) : d k ∈ X ↔ i = k := by
    have hiff : (tag d X n &&& s).testBit k = true ↔ (2 ^ i).testBit k = true := by rw [hx]
    simpa only [Nat.testBit_and,Bool.and_eq_true,hs,hk,Nat.testBit_two_pow,
      decide_eq_true_eq,bit,mem_range.mp (he hk),true_and,and_true] using hiff
  refine ⟨X,hX,?_⟩
  ext y
  rw [mem_inter,mem_singleton]
  constructor
  · rintro ⟨hy,hy'⟩
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hy'
    exact congrArg d ((hh k hk).mp hy).symm
  · rintro rfl
    exact ⟨(hh i hi).mpr rfl,mem_image_of_mem d hi⟩

lemma split_four (hb : ThreeAt F U) (e : (range n).image d = U) (hu : #U = n)
    (a b j k : ℕ) (hab : a < b) (hbj : b < j) (hjk : j < k) (hkn : k < n) :
    let s := 2 ^ a ||| 2 ^ b ||| 2 ^ j ||| 2 ^ k
    Ban (occ F d n) s a ∨ Ban (occ F d n) s b ∨
      Ban (occ F d n) s j ∨ Ban (occ F d n) s k := by
  dsimp only
  by_contra! h
  let E : Finset ℕ := {a,b,j,k}
  have hs (i : ℕ) : (2 ^ a ||| 2 ^ b ||| 2 ^ j ||| 2 ^ k : ℕ).testBit i = true ↔ i ∈ E := by
    simp only [Nat.testBit_or,Bool.or_eq_true,Nat.testBit_two_pow,decide_eq_true_eq,
      E,mem_insert,mem_singleton]
    grind
  have he : E ⊆ range n := by
    intro i hi
    simp only [E,mem_insert,mem_singleton] at hi
    exact mem_range.mpr (by omega)
  have inj : Set.InjOn d ↑(range n) := card_image_iff.mp (by rw [e,hu,card_range])
  have hc : #(E.image d) = 4 := by
    rw [card_image_iff.mpr (inj.mono (show (E : Set ℕ) ⊆ ↑(range n) from he))]
    simp [E,hab.ne,hbj.ne,hjk.ne,(hab.trans hbj).ne,(hbj.trans hjk).ne,
      (hab.trans (hbj.trans hjk)).ne]
  apply hb _ (e ▸ image_subset_image he) hc
  intro y hy
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
  apply private_of_not_ban he hs hi
  simp only [E,mem_insert,mem_singleton] at hi
  rcases hi with rfl | rfl | rfl | rfl
  · exact h.1
  · exact h.2.1
  · exact h.2.2.1
  · exact h.2.2.2

lemma Frame.counts (v : Frame P Q d n p q) (h : Failure F P Q) :
    Counts n p q (occ F d n) := by
  have hu : P ∪ Q ∈ F := h.uc _ h.hp _ h.hq
  have ht : tag d (P ∪ Q) n = p ||| q := by rw [tag_union,v.left,v.right]
  refine ⟨fun _ => Int.natCast_nonneg _,?_,?_,?_,split_four h.small v.window v.card,?_⟩
  · intro i hi
    apply low_to_sum hi
    exact h.rare _ (v.window ▸ mem_image_of_mem d (mem_range.mpr hi))
  · rintro x t (rfl | rfl | rfl)
    · rw [← v.left]
      exact occ_add h.uc v.window h.hp subset_union_left x
    · rw [← v.right]
      exact occ_add h.uc v.window h.hq subset_union_right x
    · rw [← ht]
      exact occ_add h.uc v.window hu Subset.rfl x
  · intro x y
    rw [← ht]
    exact occ_unite h.uc v.window hu x y
  · intro s i hb
    rw [← v.left,← v.right]
    exact ⟨fun he => occurs h.hp (hb _ he),fun he => occurs h.hq (hb _ he)⟩

end FranklPair
#print axioms FranklPair.Frame.counts

/- Integer certificates for each possible shape of the restrictions. -/
namespace FranklPair

set_option maxHeartbeats 5000000 in
lemma leaf4 {c : ℕ → ℤ} (h : Counts 4 7 14 c) : False := by
  rcases h.split 0 1 2 3 (by decide) (by decide) (by decide) (by decide) with
      h15_0 | h15_1 | h15_2 | h15_3
  · exact contradiction h [(15,0)] ⟨h15_0, trivial⟩
      [(1,.d 1), (1,.d 2), (2,.a 0 7), (2,.a 8 14), (2,.a 9 7)] (by decide +kernel)
  · exact contradiction h [(15,1)] ⟨h15_1, trivial⟩
      [(4,.d 0), (3,.d 1), (6,.d 2), (5,.d 3), (8,.a 0 7),
      (10,.a 0 14), (6,.a 1 14), (2,.u 1 4), (2,.u 1 10), (4,.u 3 8),
      (4,.u 4 8)] (by decide +kernel)
  · exact contradiction h [(15,2)] ⟨h15_2, trivial⟩
      [(4,.d 0), (6,.d 1), (3,.d 2), (5,.d 3), (8,.a 0 7),
      (10,.a 0 14), (6,.a 1 14), (2,.u 1 2), (2,.u 1 12), (4,.u 2 8),
      (4,.u 5 8)] (by decide +kernel)
  · exact contradiction h [(15,3)] ⟨h15_3, trivial⟩
      [(1,.d 1), (1,.d 2), (2,.a 0 14), (2,.a 1 7), (2,.a 9 7)] (by decide +kernel)

end FranklPair
#print axioms FranklPair.leaf4

/- Integer certificates for each possible shape of the restrictions. -/
namespace FranklPair

set_option maxHeartbeats 5000000 in
lemma leaf5 {c : ℕ → ℤ} (h : Counts 5 7 28 c) : False := by
  rcases h.split 0 1 2 3 (by decide) (by decide) (by decide) (by decide) with
      h15_0 | h15_1 | h15_2 | h15_3
  · exact contradiction h [(15,0)] ⟨h15_0, trivial⟩
      [(3,.d 0), (5,.d 1), (8,.d 2), (4,.d 3), (4,.d 4),
      (8,.a 0 7), (8,.a 0 28), (8,.a 0 31), (14,.a 2 28), (2,.a 5 28),
      (16,.a 8 7), (10,.a 9 28), (16,.a 16 7), (4,.a 18 28), (2,.a 25 28),
      (8,.u 3 24), (6,.u 4 10), (2,.u 4 18)] (by decide +kernel)
  · exact contradiction h [(15,1)] ⟨h15_1, trivial⟩
      [(5,.d 0), (3,.d 1), (8,.d 2), (4,.d 3), (4,.d 4),
      (8,.a 0 7), (8,.a 0 28), (8,.a 0 31), (12,.a 1 28), (2,.a 6 28),
      (16,.a 8 7), (6,.a 9 28), (10,.a 10 28), (16,.a 16 7), (2,.a 26 28),
      (2,.u 1 4), (8,.u 3 24), (6,.u 4 17)] (by decide +kernel)
  · rcases h.split 0 1 2 4 (by decide) (by decide) (by decide) (by decide) with
        h23_0 | h23_1 | h23_2 | h23_4
    · exact contradiction h [(15,2), (23,0)] ⟨h15_2, h23_0, trivial⟩
        [(1,.d 0), (3,.d 1), (4,.d 2), (3,.d 3), (3,.d 4),
        (2,.a 0 7), (6,.a 0 28), (6,.a 0 31), (8,.a 2 28), (4,.a 3 28),
        (4,.a 5 28), (8,.a 8 7), (2,.a 10 28), (6,.a 16 7), (2,.a 16 31),
        (2,.a 17 7), (4,.a 17 28), (2,.a 18 28), (2,.u 3 24)] (by decide +kernel)
    · exact contradiction h [(15,2), (23,1)] ⟨h15_2, h23_1, trivial⟩
        [(3,.d 0), (1,.d 1), (4,.d 2), (3,.d 3), (3,.d 4),
        (2,.a 0 7), (6,.a 0 28), (6,.a 0 31), (8,.a 1 28), (5,.a 3 28),
        (3,.a 6 28), (8,.a 8 7), (2,.a 9 28), (7,.a 16 7), (2,.a 17 28),
        (1,.a 18 7), (5,.a 18 28), (1,.a 24 7), (1,.u 3 24), (1,.u 6 16)] (by decide +kernel)
    · rcases h.split 0 1 3 4 (by decide) (by decide) (by decide) (by decide) with
          h27_0 | h27_1 | h27_3 | h27_4
      · exact contradiction h [(15,2), (23,2), (27,0)] ⟨h15_2, h23_2, h27_0, trivial⟩
          [(1,.d 0), (2,.d 1), (1,.d 2), (2,.d 3), (2,.d 4),
          (2,.a 0 28), (6,.a 0 31), (4,.a 2 28), (2,.a 3 28), (2,.a 6 28),
          (4,.a 8 7), (2,.a 9 28), (4,.a 16 7), (2,.a 17 28)] (by decide +kernel)
      · exact contradiction h [(15,2), (23,2), (27,1)] ⟨h15_2, h23_2, h27_1, trivial⟩
          [(2,.d 0), (1,.d 1), (1,.d 2), (2,.d 3), (2,.d 4),
          (2,.a 0 28), (6,.a 0 31), (4,.a 1 28), (2,.a 3 28), (2,.a 5 28),
          (4,.a 8 7), (2,.a 10 28), (4,.a 16 7), (2,.a 18 28)] (by decide +kernel)
      · exact contradiction h [(15,2), (23,2), (27,3)] ⟨h15_2, h23_2, h27_3, trivial⟩
          [(5,.d 0), (5,.d 1), (4,.d 2), (2,.d 3), (4,.d 4),
          (8,.a 0 7), (12,.a 0 31), (8,.a 1 28), (8,.a 2 28), (2,.a 5 28),
          (2,.a 6 28), (6,.a 9 7), (6,.a 10 7), (12,.a 16 7), (2,.a 17 7),
          (2,.a 18 7), (4,.a 24 7), (2,.u 1 24), (2,.u 2 24)] (by decide +kernel)
      · exact contradiction h [(15,2), (23,2), (27,4)] ⟨h15_2, h23_2, h27_4, trivial⟩
          [(5,.d 0), (5,.d 1), (4,.d 2), (4,.d 3), (2,.d 4),
          (8,.a 0 7), (12,.a 0 31), (8,.a 1 28), (8,.a 2 28), (2,.a 5 28),
          (2,.a 6 28), (12,.a 8 7), (2,.a 9 7), (2,.a 10 7), (6,.a 17 7),
          (6,.a 18 7), (4,.a 24 7), (2,.u 1 24), (2,.u 2 24)] (by decide +kernel)
    · exact contradiction h [(15,2), (23,4)] ⟨h15_2, h23_4, trivial⟩
        [(10,.d 0), (13,.d 1), (10,.d 2), (9,.d 3), (4,.d 4),
        (20,.a 0 7), (26,.a 0 31), (6,.a 1 28), (20,.a 1 31), (20,.a 2 28),
        (6,.a 5 28), (28,.a 8 7), (8,.a 9 28), (2,.a 10 7), (8,.a 12 7),
        (18,.a 17 7), (6,.a 18 7), (6,.a 18 28)] (by decide +kernel)
  · exact contradiction h [(15,3)] ⟨h15_3, trivial⟩
      [(2,.d 0), (2,.d 1), (3,.d 2), (1,.d 3), (2,.d 4),
      (4,.a 0 7), (2,.a 0 28), (4,.a 0 31), (6,.a 1 28), (6,.a 2 28),
      (2,.a 9 7), (2,.a 10 7), (2,.a 12 7), (6,.a 16 7), (2,.a 17 7),
      (2,.u 3 18), (2,.u 4 9), (2,.u 4 10)] (by decide +kernel)

end FranklPair
#print axioms FranklPair.leaf5

/- Integer certificates for each possible shape of the restrictions. -/
namespace FranklPair

set_option maxHeartbeats 5000000 in
lemma leaf6000000 {c : ℕ → ℤ} (h : Counts 6 7 56 c)
    (h15_0 : Ban c 15 0)
    (h23_0 : Ban c 23 0)
    (h39_0 : Ban c 39 0)
    (h57_3 : Ban c 57 3)
    (h58_3 : Ban c 58 3)
    (h60_3 : Ban c 60 3) : False := by
  exact contradiction h [(15,0), (23,0), (39,0), (57,3), (58,3), (60,3)] ⟨h15_0, h23_0, h39_0, h57_3, h58_3, h60_3, trivial⟩
    [(1,.d 1), (1,.d 2), (1,.d 4), (1,.d 5), (4,.a 0 63),
    (2,.a 2 56), (2,.a 3 56), (2,.a 4 56), (2,.a 5 56), (2,.a 16 7),
    (2,.a 24 7), (2,.a 32 7), (2,.a 40 7)] (by decide +kernel)

set_option maxHeartbeats 5000000 in
lemma leaf6000001 {c : ℕ → ℤ} (h : Counts 6 7 56 c)
    (h15_0 : Ban c 15 0)
    (h23_0 : Ban c 23 0)
    (h39_0 : Ban c 39 0)
    (h57_3 : Ban c 57 3)
    (h58_3 : Ban c 58 3)
    (h60_4 : Ban c 60 4) : False := by
  rcases h.split 0 1 3 5 (by decide) (by decide) (by decide) (by decide) with
      h43_0 | h43_1 | h43_3 | h43_5
  · exact contradiction h [(15,0), (23,0), (39,0), (57,3), (58,3), (60,4), (43,0)] ⟨h15_0, h23_0, h39_0, h57_3, h58_3, h60_4, h43_0, trivial⟩
      [(2,.d 1), (2,.d 2), (1,.d 3), (1,.d 4), (2,.d 5),
      (8,.a 0 63), (4,.a 2 56), (4,.a 3 56), (4,.a 4 56), (2,.a 11 7),
      (2,.a 20 7), (4,.a 24 7), (4,.a 32 7), (2,.a 40 7), (2,.a 48 7)] (by decide +kernel)
  · exact contradiction h [(15,0), (23,0), (39,0), (57,3), (58,3), (60,4), (43,1)] ⟨h15_0, h23_0, h39_0, h57_3, h58_3, h60_4, h43_1, trivial⟩
      [(2,.d 0), (4,.d 1), (6,.d 2), (3,.d 3), (3,.d 4),
      (6,.d 5), (24,.a 0 63), (12,.a 3 56), (12,.a 4 56), (8,.a 5 56),
      (6,.a 11 7), (6,.a 20 7), (2,.a 21 56), (12,.a 24 7), (4,.a 26 56),
      (12,.a 32 7), (4,.a 34 56), (6,.a 40 7), (6,.a 48 7)] (by decide +kernel)
  · rcases h.split 0 1 4 5 (by decide) (by decide) (by decide) (by decide) with
        h51_0 | h51_1 | h51_4 | h51_5
    · exact contradiction h [(15,0), (23,0), (39,0), (57,3), (58,3), (60,4), (43,3), (51,0)] ⟨h15_0, h23_0, h39_0, h57_3, h58_3, h60_4, h43_3, h51_0, trivial⟩
        [(2,.d 1), (2,.d 2), (1,.d 3), (1,.d 4), (2,.d 5),
        (8,.a 0 63), (4,.a 2 56), (4,.a 3 56), (4,.a 4 56), (2,.a 11 7),
        (2,.a 20 7), (2,.a 21 56), (4,.a 32 7), (2,.a 40 7), (2,.a 48 7)] (by decide +kernel)
    · exact contradiction h [(15,0), (23,0), (39,0), (57,3), (58,3), (60,4), (43,3), (51,1)] ⟨h15_0, h23_0, h39_0, h57_3, h58_3, h60_4, h43_3, h51_1, trivial⟩
        [(1,.d 0), (1,.d 1), (2,.d 2), (1,.d 3), (1,.d 4),
        (2,.d 5), (8,.a 0 63), (4,.a 3 56), (4,.a 4 56), (2,.a 5 56),
        (2,.a 11 7), (2,.a 20 7), (2,.a 26 7), (4,.a 32 7), (2,.a 34 56),
        (2,.a 40 7), (2,.a 48 7)] (by decide +kernel)
    · exact contradiction h [(15,0), (23,0), (39,0), (57,3), (58,3), (60,4), (43,3), (51,4)] ⟨h15_0, h23_0, h39_0, h57_3, h58_3, h60_4, h43_3, h51_4, trivial⟩
        [(2,.d 1), (2,.d 2), (1,.d 3), (1,.d 4), (2,.d 5),
        (8,.a 0 63), (4,.a 2 56), (4,.a 3 56), (4,.a 4 56), (4,.a 5 56),
        (2,.a 11 7), (2,.a 21 7), (4,.a 32 7), (2,.a 40 7), (2,.a 48 7)] (by decide +kernel)
    · exact contradiction h [(15,0), (23,0), (39,0), (57,3), (58,3), (60,4), (43,3), (51,5)] ⟨h15_0, h23_0, h39_0, h57_3, h58_3, h60_4, h43_3, h51_5, trivial⟩
        [(12,.d 1), (12,.d 2), (7,.d 3), (8,.d 4), (9,.d 5),
        (48,.a 0 63), (24,.a 2 56), (24,.a 3 56), (24,.a 4 56), (24,.a 5 56),
        (10,.a 11 7), (8,.a 20 7), (8,.a 21 7), (6,.a 34 7), (6,.a 35 7),
        (6,.a 37 7), (14,.a 48 7)] (by decide +kernel)
  · exact contradiction h [(15,0), (23,0), (39,0), (57,3), (58,3), (60,4), (43,5)] ⟨h15_0, h23_0, h39_0, h57_3, h58_3, h60_4, h43_5, trivial⟩
      [(6,.d 1), (6,.d 2), (3,.d 3), (4,.d 4), (5,.d 5),
      (24,.a 0 63), (12,.a 2 56), (12,.a 3 56), (12,.a 4 56), (12,.a 5 56),
      (6,.a 11 7), (4,.a 20 7), (4,.a 21 7), (10,.a 24 7), (2,.a 34 7),
      (2,.a 35 7), (2,.a 37 7), (8,.a 40 7)] (by decide +kernel)

set_option maxHeartbeats 5000000 in
lemma leaf6000011 {c : ℕ → ℤ} (h : Counts 6 7 56 c)
    (h15_0 : Ban c 15 0)
    (h23_0 : Ban c 23 0)
    (h39_0 : Ban c 39 0)
    (h57_3 : Ban c 57 3)
    (h58_4 : Ban c 58 4)
    (h60_4 : Ban c 60 4) : False := by
  exact contradiction h [(15,0), (23,0), (39,0), (57,3), (58,4), (60,4)] ⟨h15_0, h23_0, h39_0, h57_3, h58_4, h60_4, trivial⟩
    [(1,.d 1), (1,.d 2), (1,.d 3), (1,.d 5), (4,.a 0 63),
    (2,.a 2 56), (2,.a 3 56), (2,.a 4 56), (2,.a 5 56), (2,.a 24 7),
    (2,.a 32 7), (2,.a 48 7)] (by decide +kernel)

end FranklPair
#print axioms FranklPair.leaf6000000
#print axioms FranklPair.leaf6000001
#print axioms FranklPair.leaf6000011

/- Integer certificates for each possible shape of the restrictions. -/
namespace FranklPair

set_option maxHeartbeats 5000000 in
lemma leaf6000012 {c : ℕ → ℤ} (h : Counts 6 7 56 c)
    (h15_0 : Ban c 15 0)
    (h23_0 : Ban c 23 0)
    (h39_0 : Ban c 39 0)
    (h57_3 : Ban c 57 3)
    (h58_4 : Ban c 58 4)
    (h60_5 : Ban c 60 5) : False := by
  exact contradiction h [(15,0), (23,0), (39,0), (57,3), (58,4), (60,5)] ⟨h15_0, h23_0, h39_0, h57_3, h58_4, h60_5, trivial⟩
    [(3,.d 1), (3,.d 2), (2,.d 3), (2,.d 4), (2,.d 5),
    (12,.a 0 63), (6,.a 2 56), (6,.a 3 56), (6,.a 4 56), (6,.a 5 56),
    (2,.a 11 7), (2,.a 13 7), (2,.a 18 7), (2,.a 19 7), (4,.a 24 7),
    (2,.a 36 7), (2,.a 37 7), (4,.a 40 7), (4,.a 48 7)] (by decide +kernel)

set_option maxHeartbeats 5000000 in
lemma leaf6001001 {c : ℕ → ℤ} (h : Counts 6 7 56 c)
    (h15_0 : Ban c 15 0)
    (h23_0 : Ban c 23 0)
    (h39_1 : Ban c 39 1)
    (h57_3 : Ban c 57 3)
    (h58_3 : Ban c 58 3)
    (h60_4 : Ban c 60 4) : False := by
  exact contradiction h [(15,0), (23,0), (39,1), (57,3), (58,3), (60,4)] ⟨h15_0, h23_0, h39_1, h57_3, h58_3, h60_4, trivial⟩
    [(1,.d 0), (1,.d 1), (2,.d 2), (1,.d 3), (1,.d 4),
    (2,.d 5), (8,.a 0 63), (4,.a 3 56), (4,.a 4 56), (2,.a 5 56),
    (2,.a 6 56), (2,.a 11 7), (2,.a 20 7), (4,.a 24 7), (2,.a 25 56),
    (4,.a 32 7), (2,.a 34 56), (2,.a 40 7), (2,.a 48 7)] (by decide +kernel)

set_option maxHeartbeats 5000000 in
lemma leaf6001002 {c : ℕ → ℤ} (h : Counts 6 7 56 c)
    (h15_0 : Ban c 15 0)
    (h23_0 : Ban c 23 0)
    (h39_1 : Ban c 39 1)
    (h57_3 : Ban c 57 3)
    (h58_3 : Ban c 58 3)
    (h60_5 : Ban c 60 5) : False := by
  exact contradiction h [(15,0), (23,0), (39,1), (57,3), (58,3), (60,5)] ⟨h15_0, h23_0, h39_1, h57_3, h58_3, h60_5, trivial⟩
    [(1,.d 0), (1,.d 1), (2,.d 2), (1,.d 3), (2,.d 4),
    (1,.d 5), (8,.a 0 63), (4,.a 3 56), (4,.a 4 56), (2,.a 5 56),
    (2,.a 6 56), (2,.a 11 7), (4,.a 16 7), (2,.a 24 7), (2,.a 36 7),
    (4,.a 40 7), (2,.a 42 56), (2,.a 48 7)] (by decide +kernel)

set_option maxHeartbeats 5000000 in
lemma leaf6001011 {c : ℕ → ℤ} (h : Counts 6 7 56 c)
    (h15_0 : Ban c 15 0)
    (h23_0 : Ban c 23 0)
    (h39_1 : Ban c 39 1)
    (h57_3 : Ban c 57 3)
    (h58_4 : Ban c 58 4)
    (h60_4 : Ban c 60 4) : False := by
  exact contradiction h [(15,0), (23,0), (39,1), (57,3), (58,4), (60,4)] ⟨h15_0, h23_0, h39_1, h57_3, h58_4, h60_4, trivial⟩
    [(1,.d 0), (1,.d 1), (2,.d 2), (1,.d 3), (1,.d 4),
    (2,.d 5), (8,.a 0 63), (4,.a 3 56), (4,.a 4 56), (2,.a 5 56),
    (2,.a 6 56), (2,.a 11 7), (4,.a 24 7), (2,.a 25 56), (4,.a 32 7),
    (2,.a 34 56), (2,.a 40 7), (2,.a 48 7)] (by decide +kernel)

set_option maxHeartbeats 5000000 in
lemma leaf6001012 {c : ℕ → ℤ} (h : Counts 6 7 56 c)
    (h15_0 : Ban c 15 0)
    (h23_0 : Ban c 23 0)
    (h39_1 : Ban c 39 1)
    (h57_3 : Ban c 57 3)
    (h58_4 : Ban c 58 4)
    (h60_5 : Ban c 60 5) : False := by
  exact contradiction h [(15,0), (23,0), (39,1), (57,3), (58,4), (60,5)] ⟨h15_0, h23_0, h39_1, h57_3, h58_4, h60_5, trivial⟩
    [(3,.d 0), (3,.d 1), (6,.d 2), (5,.d 3), (4,.d 4),
    (3,.d 5), (24,.a 0 63), (12,.a 3 56), (12,.a 4 56), (6,.a 5 56),
    (6,.a 6 56), (2,.a 11 7), (4,.a 19 7), (6,.a 24 7), (6,.a 36 7),
    (8,.a 40 7), (2,.a 42 7), (10,.a 48 7), (4,.a 50 7)] (by decide +kernel)

set_option maxHeartbeats 5000000 in
lemma leaf6001020 {c : ℕ → ℤ} (h : Counts 6 7 56 c)
    (h15_0 : Ban c 15 0)
    (h23_0 : Ban c 23 0)
    (h39_1 : Ban c 39 1)
    (h57_3 : Ban c 57 3)
    (h58_5 : Ban c 58 5)
    (h60_3 : Ban c 60 3) : False := by
  exact contradiction h [(15,0), (23,0), (39,1), (57,3), (58,5), (60,3)] ⟨h15_0, h23_0, h39_1, h57_3, h58_5, h60_3, trivial⟩
    [(1,.d 0), (5,.d 1), (6,.d 2), (3,.d 3), (6,.d 4),
    (3,.d 5), (24,.a 0 63), (12,.a 3 56), (12,.a 4 56), (10,.a 5 56),
    (2,.a 6 56), (4,.a 13 56), (12,.a 16 7), (6,.a 24 7), (2,.a 25 7),
    (2,.a 25 56), (8,.a 34 56), (6,.a 35 7), (12,.a 40 7), (2,.a 42 56),
    (6,.a 48 7)] (by decide +kernel)

set_option maxHeartbeats 5000000 in
lemma leaf6001021 {c : ℕ → ℤ} (h : Counts 6 7 56 c)
    (h15_0 : Ban c 15 0)
    (h23_0 : Ban c 23 0)
    (h39_1 : Ban c 39 1)
    (h57_3 : Ban c 57 3)
    (h58_5 : Ban c 58 5)
    (h60_4 : Ban c 60 4) : False := by
  exact contradiction h [(15,0), (23,0), (39,1), (57,3), (58,5), (60,4)] ⟨h15_0, h23_0, h39_1, h57_3, h58_5, h60_4, trivial⟩
    [(3,.d 0), (3,.d 1), (6,.d 2), (5,.d 3), (3,.d 4),
    (4,.d 5), (24,.a 0 63), (12,.a 3 56), (12,.a 4 56), (6,.a 5 56),
    (6,.a 6 56), (2,.a 11 7), (6,.a 20 7), (8,.a 24 7), (2,.a 25 56),
    (4,.a 34 7), (6,.a 34 56), (4,.a 35 7), (6,.a 40 7), (10,.a 48 7),
    (4,.a 50 7)] (by decide +kernel)

end FranklPair
#print axioms FranklPair.leaf6000012
#print axioms FranklPair.leaf6001001
#print axioms FranklPair.leaf6001002
#print axioms FranklPair.leaf6001011
#print axioms FranklPair.leaf6001012
#print axioms FranklPair.leaf6001020
#print axioms FranklPair.leaf6001021

/- Integer certificates for each possible shape of the restrictions. -/
namespace FranklPair

set_option maxHeartbeats 5000000 in
lemma leaf6001022 {c : ℕ → ℤ} (h : Counts 6 7 56 c)
    (h15_0 : Ban c 15 0)
    (h23_0 : Ban c 23 0)
    (h39_1 : Ban c 39 1)
    (h57_3 : Ban c 57 3)
    (h58_5 : Ban c 58 5)
    (h60_5 : Ban c 60 5) : False := by
  exact contradiction h [(15,0), (23,0), (39,1), (57,3), (58,5), (60,5)] ⟨h15_0, h23_0, h39_1, h57_3, h58_5, h60_5, trivial⟩
    [(1,.d 0), (1,.d 1), (2,.d 2), (1,.d 3), (2,.d 4),
    (1,.d 5), (8,.a 0 63), (4,.a 3 56), (4,.a 4 56), (2,.a 5 56),
    (2,.a 6 56), (2,.a 11 7), (4,.a 16 7), (2,.a 24 7), (4,.a 40 7),
    (2,.a 42 56), (2,.a 48 7)] (by decide +kernel)

set_option maxHeartbeats 5000000 in
lemma leaf6001200 {c : ℕ → ℤ} (h : Counts 6 7 56 c)
    (h15_0 : Ban c 15 0)
    (h23_0 : Ban c 23 0)
    (h39_1 : Ban c 39 1)
    (h57_5 : Ban c 57 5)
    (h58_3 : Ban c 58 3)
    (h60_3 : Ban c 60 3) : False := by
  exact contradiction h [(15,0), (23,0), (39,1), (57,5), (58,3), (60,3)] ⟨h15_0, h23_0, h39_1, h57_5, h58_3, h60_3, trivial⟩
    [(1,.d 0), (1,.d 1), (2,.d 2), (1,.d 3), (2,.d 4),
    (1,.d 5), (8,.a 0 63), (4,.a 3 56), (4,.a 4 56), (2,.a 5 56),
    (2,.a 6 56), (4,.a 16 7), (2,.a 24 7), (2,.a 35 7), (4,.a 40 7),
    (2,.a 42 56), (2,.a 48 7)] (by decide +kernel)

set_option maxHeartbeats 5000000 in
lemma leaf6001201 {c : ℕ → ℤ} (h : Counts 6 7 56 c)
    (h15_0 : Ban c 15 0)
    (h23_0 : Ban c 23 0)
    (h39_1 : Ban c 39 1)
    (h57_5 : Ban c 57 5)
    (h58_3 : Ban c 58 3)
    (h60_4 : Ban c 60 4) : False := by
  exact contradiction h [(15,0), (23,0), (39,1), (57,5), (58,3), (60,4)] ⟨h15_0, h23_0, h39_1, h57_5, h58_3, h60_4, trivial⟩
    [(3,.d 0), (3,.d 1), (6,.d 2), (5,.d 3), (3,.d 4),
    (4,.d 5), (24,.a 0 63), (12,.a 3 56), (12,.a 4 56), (6,.a 5 56),
    (6,.a 6 56), (2,.a 11 7), (6,.a 20 7), (8,.a 24 7), (2,.a 25 56),
    (4,.a 35 7), (6,.a 40 7), (10,.a 48 7), (4,.a 50 7)] (by decide +kernel)

set_option maxHeartbeats 5000000 in
lemma leaf6012012 {c : ℕ → ℤ} (h : Counts 6 7 56 c)
    (h15_0 : Ban c 15 0)
    (h23_1 : Ban c 23 1)
    (h39_2 : Ban c 39 2)
    (h57_3 : Ban c 57 3)
    (h58_4 : Ban c 58 4)
    (h60_5 : Ban c 60 5) : False := by
  exact contradiction h [(15,0), (23,1), (39,2), (57,3), (58,4), (60,5)] ⟨h15_0, h23_1, h39_2, h57_3, h58_4, h60_5, trivial⟩
    [(1,.d 0), (1,.d 1), (1,.d 2), (1,.d 3), (1,.d 4),
    (1,.d 5), (6,.a 0 63), (2,.a 3 56), (2,.a 5 56), (2,.a 6 56),
    (2,.a 9 56), (2,.a 18 56), (2,.a 24 7), (2,.a 36 7), (2,.a 40 7),
    (2,.a 48 7)] (by decide +kernel)

set_option maxHeartbeats 5000000 in
lemma leaf6012021 {c : ℕ → ℤ} (h : Counts 6 7 56 c)
    (h15_0 : Ban c 15 0)
    (h23_1 : Ban c 23 1)
    (h39_2 : Ban c 39 2)
    (h57_3 : Ban c 57 3)
    (h58_5 : Ban c 58 5)
    (h60_4 : Ban c 60 4) : False := by
  exact contradiction h [(15,0), (23,1), (39,2), (57,3), (58,5), (60,4)] ⟨h15_0, h23_1, h39_2, h57_3, h58_5, h60_4, trivial⟩
    [(1,.d 0), (1,.d 1), (1,.d 2), (1,.d 3), (1,.d 4),
    (1,.d 5), (6,.a 0 63), (2,.a 3 56), (2,.a 5 56), (2,.a 6 56),
    (2,.a 9 56), (2,.a 24 7), (2,.a 40 7), (2,.a 48 7)] (by decide +kernel)

set_option maxHeartbeats 5000000 in
lemma leaf6012120 {c : ℕ → ℤ} (h : Counts 6 7 56 c)
    (h15_0 : Ban c 15 0)
    (h23_1 : Ban c 23 1)
    (h39_2 : Ban c 39 2)
    (h57_4 : Ban c 57 4)
    (h58_5 : Ban c 58 5)
    (h60_3 : Ban c 60 3) : False := by
  exact contradiction h [(15,0), (23,1), (39,2), (57,4), (58,5), (60,3)] ⟨h15_0, h23_1, h39_2, h57_4, h58_5, h60_3, trivial⟩
    [(1,.d 0), (1,.d 1), (1,.d 2), (1,.d 3), (1,.d 4),
    (1,.d 5), (6,.a 0 63), (2,.a 3 56), (2,.a 5 56), (2,.a 6 56),
    (2,.a 24 7), (2,.a 40 7), (2,.a 48 7)] (by decide +kernel)

end FranklPair
#print axioms FranklPair.leaf6001022
#print axioms FranklPair.leaf6001200
#print axioms FranklPair.leaf6001201
#print axioms FranklPair.leaf6012012
#print axioms FranklPair.leaf6012021
#print axioms FranklPair.leaf6012120

/-
# Owners on disjoint triples

For each y in the second triple Q, the row Q isolates y among the
four markers P ∪ {y}. Thus some x in P cannot be isolated there. Every
row meeting P in just x contains y. We call such x an owner of y in P.
-/

namespace FranklPair
open Finset UnionClosed
variable {α : Type*} [DecidableEq α]
variable {F : Finset (Finset α)} {D : ℕ → α}
variable {n p q : ℕ} {P Q : Finset α}
variable {a b c d e f : α}

def points (a b c d e f : α) : ℕ → α
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => d
  | 4 => e
  | _ => f

def Own (F : Finset (Finset α)) (P : Finset α) (x y : α) : Prop :=
  ∀ X ∈ F, X ∩ P = {x} → y ∈ X

structure Apart (F : Finset (Finset α)) (P Q : Finset α) : Prop extends Failure F P Q where
  pc : #P = 3
  qc : #Q = 3
  sep : Disjoint P Q

lemma Apart.swap (w : Apart F P Q) : Apart F Q P :=
  ⟨w.toFailure.swap,w.qc,w.pc,w.sep.symm⟩

lemma Apart.owner (w : Apart F P Q) {y : α} (hy : y ∈ Q) :
    ∃ x ∈ P, Own F P x y := by
  have hn : y ∉ P := fun h => disjoint_left.mp w.sep h hy
  have hc : #(insert y P) = 4 := by rw [card_insert_of_notMem hn,w.pc]
  by_contra! h
  apply w.small _ (insert_subset (mem_union_right P hy) subset_union_left) hc
  intro x hx
  rcases mem_insert.mp hx with rfl | hxp
  · refine ⟨Q,w.hq,?_⟩
    ext i
    have hi (hp : i ∈ P) (hq : i ∈ Q) := disjoint_left.mp w.sep hp hq
    grind
  · specialize h x hxp
    unfold Own at h
    push Not at h
    obtain ⟨X,hX,hxp,hxy⟩ := h
    exact ⟨X,hX,by ext; grind⟩

lemma Apart.pick (w : Apart F P Q) (hp : P = {a,b,c}) {y : α} (hy : y ∈ Q) :
    Own F P a y ∨ Own F P b y ∨ Own F P c y := by
  obtain ⟨x,hx,ho⟩ := w.owner hy
  rw [hp,mem_insert,mem_insert,mem_singleton] at hx
  rcases hx with rfl | rfl | rfl <;> tauto

lemma Frame.swap (v : Frame P Q D n p q) : Frame Q P D n q p :=
  ⟨by rw [union_comm,v.window],by rw [union_comm,v.card],v.right,v.left⟩

lemma Frame.of_own (v : Frame P Q D n p q) (i j : ℕ) (hi : i < n) (hj : j < n)
    (hp : p.testBit i = true) (hne : i ≠ j) (h : Own F P (D i) (D j)) :
    Ban (occ F D n) (p ||| 2 ^ j) i := by
  let A := (range n).filter (D · ∈ P)
  have hin : D i ∈ P := ((bit i).mp (v.left.symm ▸ hp : (tag D P n).testBit i = true)).2
  have he : insert j A ⊆ range n := insert_subset (mem_range.mpr hj) (filter_subset _ _)
  have hs (k : ℕ) : (p ||| 2 ^ j).testBit k = true ↔ k ∈ insert j A := by
    simp only [← v.left,Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,
      decide_eq_true_eq,bit,A,mem_insert,mem_filter,mem_range]
    grind
  have hw : A.image D = P := by
    ext z
    constructor
    · intro hz
      obtain ⟨k,hk,rfl⟩ := mem_image.mp hz
      exact (mem_filter.mp hk).2
    · intro hz
      have hu : z ∈ (range n).image D := v.window.symm ▸ mem_union_left Q hz
      obtain ⟨k,hk,rfl⟩ := mem_image.mp hu
      exact mem_image_of_mem _ (mem_filter.mpr ⟨hk,hz⟩)
  have inj : Set.InjOn D ↑(range n) := card_image_iff.mp (by rw [v.window,v.card,card_range])
  have hd : D i ≠ D j := fun hh => hne (inj (mem_range.mpr hi) (mem_range.mpr hj) hh)
  by_contra hb
  have hai : i ∈ insert j A := mem_insert_of_mem (mem_filter.mpr ⟨mem_range.mpr hi,hin⟩)
  obtain ⟨X,hX,hx⟩ := private_of_not_ban he hs hai hb
  rw [image_insert,hw] at hx
  have hy := h X hX (by ext; grind)
  have hY : D j ∈ X ∩ insert (D j) P := mem_inter.mpr ⟨hy,mem_insert_self _ _⟩
  rw [hx,mem_singleton] at hY
  exact hd hY.symm

lemma Apart.frame (w : Apart F P Q) (hp : P = {a,b,c}) (hq : Q = {d,e,f}) :
    Frame P Q (points a b c d e f) 6 7 56 := by
  have ha : a ∈ P := by simp [hp]
  have hb : b ∈ P := by simp [hp]
  have hc : c ∈ P := by simp [hp]
  have hd : d ∈ Q := by simp [hq]
  have he : e ∈ Q := by simp [hq]
  have hf : f ∈ Q := by simp [hq]
  have ha' : a ∉ Q := disjoint_left.mp w.sep ha
  have hb' : b ∉ Q := disjoint_left.mp w.sep hb
  have hc' : c ∉ Q := disjoint_left.mp w.sep hc
  have hd' : d ∉ P := disjoint_left.mp w.sep.symm hd
  have he' : e ∉ P := disjoint_left.mp w.sep.symm he
  have hf' : f ∉ P := disjoint_left.mp w.sep.symm hf
  constructor
  · rw [hp,hq]
    rw [show range 6 = {0,1,2,3,4,5} by decide]
    simp only [image_insert,image_singleton,points]
    ext
    grind
  · rw [card_union_of_disjoint w.sep,w.pc,w.qc]
  · simp only [tag,points,ha,hb,hc,hd',he',hf',if_true,if_false]
    decide
  · simp only [tag,points,ha',hb',hc',hd,he,hf,if_true,if_false]
    decide

end FranklPair
#print axioms FranklPair.Frame.of_own
#print axioms FranklPair.Apart.frame

/- Two overlapping triples use windows with four or five points. -/
namespace FranklPair
open Finset UnionClosed
variable {α : Type*} [DecidableEq α]
variable {F : Finset (Finset α)} {P Q : Finset α}

lemma split_parts (P Q : Finset α) : P ∪ Q = ((P \ Q) ∪ (P ∩ Q)) ∪ (Q \ P) := by
  ext
  grind

lemma meet_two (h : Failure F P Q) (hp : #P = 3) (hq : #Q = 3) (hr : #(P ∩ Q) = 2) :
    False := by
  obtain ⟨a,ha⟩ := card_eq_one.mp (show #(P \ Q) = 1 by rw [card_sdiff,inter_comm,hr,hp])
  obtain ⟨b,c,_,hbc⟩ := card_eq_two.mp hr
  obtain ⟨d,hd⟩ := card_eq_one.mp (show #(Q \ P) = 1 by rw [card_sdiff,hr,hq])
  have ha' := mem_sdiff.mp (show a ∈ P \ Q by simp [ha])
  have hb' := mem_inter.mp (show b ∈ P ∩ Q by simp [hbc])
  have hc' := mem_inter.mp (show c ∈ P ∩ Q by simp [hbc])
  have hd' := mem_sdiff.mp (show d ∈ Q \ P by simp [hd])
  have v : Frame P Q (points a b c d d d) 4 7 14 := by
    constructor
    · rw [split_parts P Q,ha,hbc,hd]
      rw [show range 4 = {0,1,2,3} by decide]
      simp only [image_insert,image_singleton,points]
      ext
      grind
    · have := card_union_add_card_inter P Q
      omega
    · simp only [tag,points,ha'.1,hb'.1,hc'.1,hd'.2,if_true,if_false]
      decide
    · simp only [tag,points,ha'.2,hb'.2,hc'.2,hd'.1,if_true,if_false]
      decide
  exact leaf4 (v.counts h)

lemma meet_one (h : Failure F P Q) (hp : #P = 3) (hq : #Q = 3) (hr : #(P ∩ Q) = 1) :
    False := by
  obtain ⟨a,b,_,hab⟩ := card_eq_two.mp
    (show #(P \ Q) = 2 by rw [card_sdiff,inter_comm,hr,hp])
  obtain ⟨c,hc⟩ := card_eq_one.mp hr
  obtain ⟨d,e,_,hde⟩ := card_eq_two.mp (show #(Q \ P) = 2 by rw [card_sdiff,hr,hq])
  have ha' := mem_sdiff.mp (show a ∈ P \ Q by simp [hab])
  have hb' := mem_sdiff.mp (show b ∈ P \ Q by simp [hab])
  have hc' := mem_inter.mp (show c ∈ P ∩ Q by simp [hc])
  have hd' := mem_sdiff.mp (show d ∈ Q \ P by simp [hde])
  have he' := mem_sdiff.mp (show e ∈ Q \ P by simp [hde])
  have v : Frame P Q (points a b c d e e) 5 7 28 := by
    constructor
    · rw [split_parts P Q,hab,hc,hde]
      rw [show range 5 = {0,1,2,3,4} by decide]
      simp only [image_insert,image_singleton,points]
      ext
      grind
    · have := card_union_add_card_inter P Q
      omega
    · simp only [tag,points,ha'.1,hb'.1,hc'.1,hd'.2,he'.2,if_true,if_false]
      decide
    · simp only [tag,points,ha'.2,hb'.2,hc'.2,hd'.1,he'.1,if_true,if_false]
      decide
  exact leaf5 (v.counts h)

end FranklPair
#print axioms FranklPair.meet_one
#print axioms FranklPair.meet_two

/- Passing the owner assumptions to the 16 representative certificates. -/
namespace FranklPair
open Finset UnionClosed
variable {α : Type*} [DecidableEq α] {F : Finset (Finset α)} {P Q : Finset α}
variable {a b c d e f : α}

lemma orbit000000 (w : Apart F P Q) (hp : P = {a,b,c}) (hq : Q = {d,e,f})
    (o0 : Own F P a d)
    (o1 : Own F P a e)
    (o2 : Own F P a f)
    (o3 : Own F Q d a)
    (o4 : Own F Q d b)
    (o5 : Own F Q d c) : False := by
  have v := w.frame hp hq
  exact leaf6000000 (v.counts w.toFailure)
    (v.of_own 0 3 (by decide) (by decide) (by decide) (by decide) o0)
    (v.of_own 0 4 (by decide) (by decide) (by decide) (by decide) o1)
    (v.of_own 0 5 (by decide) (by decide) (by decide) (by decide) o2)
    (v.swap.of_own 3 0 (by decide) (by decide) (by decide) (by decide) o3)
    (v.swap.of_own 3 1 (by decide) (by decide) (by decide) (by decide) o4)
    (v.swap.of_own 3 2 (by decide) (by decide) (by decide) (by decide) o5)

lemma orbit000001 (w : Apart F P Q) (hp : P = {a,b,c}) (hq : Q = {d,e,f})
    (o0 : Own F P a d)
    (o1 : Own F P a e)
    (o2 : Own F P a f)
    (o3 : Own F Q d a)
    (o4 : Own F Q d b)
    (o5 : Own F Q e c) : False := by
  have v := w.frame hp hq
  exact leaf6000001 (v.counts w.toFailure)
    (v.of_own 0 3 (by decide) (by decide) (by decide) (by decide) o0)
    (v.of_own 0 4 (by decide) (by decide) (by decide) (by decide) o1)
    (v.of_own 0 5 (by decide) (by decide) (by decide) (by decide) o2)
    (v.swap.of_own 3 0 (by decide) (by decide) (by decide) (by decide) o3)
    (v.swap.of_own 3 1 (by decide) (by decide) (by decide) (by decide) o4)
    (v.swap.of_own 4 2 (by decide) (by decide) (by decide) (by decide) o5)

lemma orbit000011 (w : Apart F P Q) (hp : P = {a,b,c}) (hq : Q = {d,e,f})
    (o0 : Own F P a d)
    (o1 : Own F P a e)
    (o2 : Own F P a f)
    (o3 : Own F Q d a)
    (o4 : Own F Q e b)
    (o5 : Own F Q e c) : False := by
  have v := w.frame hp hq
  exact leaf6000011 (v.counts w.toFailure)
    (v.of_own 0 3 (by decide) (by decide) (by decide) (by decide) o0)
    (v.of_own 0 4 (by decide) (by decide) (by decide) (by decide) o1)
    (v.of_own 0 5 (by decide) (by decide) (by decide) (by decide) o2)
    (v.swap.of_own 3 0 (by decide) (by decide) (by decide) (by decide) o3)
    (v.swap.of_own 4 1 (by decide) (by decide) (by decide) (by decide) o4)
    (v.swap.of_own 4 2 (by decide) (by decide) (by decide) (by decide) o5)

lemma orbit000012 (w : Apart F P Q) (hp : P = {a,b,c}) (hq : Q = {d,e,f})
    (o0 : Own F P a d)
    (o1 : Own F P a e)
    (o2 : Own F P a f)
    (o3 : Own F Q d a)
    (o4 : Own F Q e b)
    (o5 : Own F Q f c) : False := by
  have v := w.frame hp hq
  exact leaf6000012 (v.counts w.toFailure)
    (v.of_own 0 3 (by decide) (by decide) (by decide) (by decide) o0)
    (v.of_own 0 4 (by decide) (by decide) (by decide) (by decide) o1)
    (v.of_own 0 5 (by decide) (by decide) (by decide) (by decide) o2)
    (v.swap.of_own 3 0 (by decide) (by decide) (by decide) (by decide) o3)
    (v.swap.of_own 4 1 (by decide) (by decide) (by decide) (by decide) o4)
    (v.swap.of_own 5 2 (by decide) (by decide) (by decide) (by decide) o5)

lemma orbit001001 (w : Apart F P Q) (hp : P = {a,b,c}) (hq : Q = {d,e,f})
    (o0 : Own F P a d)
    (o1 : Own F P a e)
    (o2 : Own F P b f)
    (o3 : Own F Q d a)
    (o4 : Own F Q d b)
    (o5 : Own F Q e c) : False := by
  have v := w.frame hp hq
  exact leaf6001001 (v.counts w.toFailure)
    (v.of_own 0 3 (by decide) (by decide) (by decide) (by decide) o0)
    (v.of_own 0 4 (by decide) (by decide) (by decide) (by decide) o1)
    (v.of_own 1 5 (by decide) (by decide) (by decide) (by decide) o2)
    (v.swap.of_own 3 0 (by decide) (by decide) (by decide) (by decide) o3)
    (v.swap.of_own 3 1 (by decide) (by decide) (by decide) (by decide) o4)
    (v.swap.of_own 4 2 (by decide) (by decide) (by decide) (by decide) o5)

lemma orbit001002 (w : Apart F P Q) (hp : P = {a,b,c}) (hq : Q = {d,e,f})
    (o0 : Own F P a d)
    (o1 : Own F P a e)
    (o2 : Own F P b f)
    (o3 : Own F Q d a)
    (o4 : Own F Q d b)
    (o5 : Own F Q f c) : False := by
  have v := w.frame hp hq
  exact leaf6001002 (v.counts w.toFailure)
    (v.of_own 0 3 (by decide) (by decide) (by decide) (by decide) o0)
    (v.of_own 0 4 (by decide) (by decide) (by decide) (by decide) o1)
    (v.of_own 1 5 (by decide) (by decide) (by decide) (by decide) o2)
    (v.swap.of_own 3 0 (by decide) (by decide) (by decide) (by decide) o3)
    (v.swap.of_own 3 1 (by decide) (by decide) (by decide) (by decide) o4)
    (v.swap.of_own 5 2 (by decide) (by decide) (by decide) (by decide) o5)

lemma orbit001011 (w : Apart F P Q) (hp : P = {a,b,c}) (hq : Q = {d,e,f})
    (o0 : Own F P a d)
    (o1 : Own F P a e)
    (o2 : Own F P b f)
    (o3 : Own F Q d a)
    (o4 : Own F Q e b)
    (o5 : Own F Q e c) : False := by
  have v := w.frame hp hq
  exact leaf6001011 (v.counts w.toFailure)
    (v.of_own 0 3 (by decide) (by decide) (by decide) (by decide) o0)
    (v.of_own 0 4 (by decide) (by decide) (by decide) (by decide) o1)
    (v.of_own 1 5 (by decide) (by decide) (by decide) (by decide) o2)
    (v.swap.of_own 3 0 (by decide) (by decide) (by decide) (by decide) o3)
    (v.swap.of_own 4 1 (by decide) (by decide) (by decide) (by decide) o4)
    (v.swap.of_own 4 2 (by decide) (by decide) (by decide) (by decide) o5)

lemma orbit001012 (w : Apart F P Q) (hp : P = {a,b,c}) (hq : Q = {d,e,f})
    (o0 : Own F P a d)
    (o1 : Own F P a e)
    (o2 : Own F P b f)
    (o3 : Own F Q d a)
    (o4 : Own F Q e b)
    (o5 : Own F Q f c) : False := by
  have v := w.frame hp hq
  exact leaf6001012 (v.counts w.toFailure)
    (v.of_own 0 3 (by decide) (by decide) (by decide) (by decide) o0)
    (v.of_own 0 4 (by decide) (by decide) (by decide) (by decide) o1)
    (v.of_own 1 5 (by decide) (by decide) (by decide) (by decide) o2)
    (v.swap.of_own 3 0 (by decide) (by decide) (by decide) (by decide) o3)
    (v.swap.of_own 4 1 (by decide) (by decide) (by decide) (by decide) o4)
    (v.swap.of_own 5 2 (by decide) (by decide) (by decide) (by decide) o5)

lemma orbit001020 (w : Apart F P Q) (hp : P = {a,b,c}) (hq : Q = {d,e,f})
    (o0 : Own F P a d)
    (o1 : Own F P a e)
    (o2 : Own F P b f)
    (o3 : Own F Q d a)
    (o4 : Own F Q f b)
    (o5 : Own F Q d c) : False := by
  have v := w.frame hp hq
  exact leaf6001020 (v.counts w.toFailure)
    (v.of_own 0 3 (by decide) (by decide) (by decide) (by decide) o0)
    (v.of_own 0 4 (by decide) (by decide) (by decide) (by decide) o1)
    (v.of_own 1 5 (by decide) (by decide) (by decide) (by decide) o2)
    (v.swap.of_own 3 0 (by decide) (by decide) (by decide) (by decide) o3)
    (v.swap.of_own 5 1 (by decide) (by decide) (by decide) (by decide) o4)
    (v.swap.of_own 3 2 (by decide) (by decide) (by decide) (by decide) o5)

lemma orbit001021 (w : Apart F P Q) (hp : P = {a,b,c}) (hq : Q = {d,e,f})
    (o0 : Own F P a d)
    (o1 : Own F P a e)
    (o2 : Own F P b f)
    (o3 : Own F Q d a)
    (o4 : Own F Q f b)
    (o5 : Own F Q e c) : False := by
  have v := w.frame hp hq
  exact leaf6001021 (v.counts w.toFailure)
    (v.of_own 0 3 (by decide) (by decide) (by decide) (by decide) o0)
    (v.of_own 0 4 (by decide) (by decide) (by decide) (by decide) o1)
    (v.of_own 1 5 (by decide) (by decide) (by decide) (by decide) o2)
    (v.swap.of_own 3 0 (by decide) (by decide) (by decide) (by decide) o3)
    (v.swap.of_own 5 1 (by decide) (by decide) (by decide) (by decide) o4)
    (v.swap.of_own 4 2 (by decide) (by decide) (by decide) (by decide) o5)

lemma orbit001022 (w : Apart F P Q) (hp : P = {a,b,c}) (hq : Q = {d,e,f})
    (o0 : Own F P a d)
    (o1 : Own F P a e)
    (o2 : Own F P b f)
    (o3 : Own F Q d a)
    (o4 : Own F Q f b)
    (o5 : Own F Q f c) : False := by
  have v := w.frame hp hq
  exact leaf6001022 (v.counts w.toFailure)
    (v.of_own 0 3 (by decide) (by decide) (by decide) (by decide) o0)
    (v.of_own 0 4 (by decide) (by decide) (by decide) (by decide) o1)
    (v.of_own 1 5 (by decide) (by decide) (by decide) (by decide) o2)
    (v.swap.of_own 3 0 (by decide) (by decide) (by decide) (by decide) o3)
    (v.swap.of_own 5 1 (by decide) (by decide) (by decide) (by decide) o4)
    (v.swap.of_own 5 2 (by decide) (by decide) (by decide) (by decide) o5)

lemma orbit001200 (w : Apart F P Q) (hp : P = {a,b,c}) (hq : Q = {d,e,f})
    (o0 : Own F P a d)
    (o1 : Own F P a e)
    (o2 : Own F P b f)
    (o3 : Own F Q f a)
    (o4 : Own F Q d b)
    (o5 : Own F Q d c) : False := by
  have v := w.frame hp hq
  exact leaf6001200 (v.counts w.toFailure)
    (v.of_own 0 3 (by decide) (by decide) (by decide) (by decide) o0)
    (v.of_own 0 4 (by decide) (by decide) (by decide) (by decide) o1)
    (v.of_own 1 5 (by decide) (by decide) (by decide) (by decide) o2)
    (v.swap.of_own 5 0 (by decide) (by decide) (by decide) (by decide) o3)
    (v.swap.of_own 3 1 (by decide) (by decide) (by decide) (by decide) o4)
    (v.swap.of_own 3 2 (by decide) (by decide) (by decide) (by decide) o5)

lemma orbit001201 (w : Apart F P Q) (hp : P = {a,b,c}) (hq : Q = {d,e,f})
    (o0 : Own F P a d)
    (o1 : Own F P a e)
    (o2 : Own F P b f)
    (o3 : Own F Q f a)
    (o4 : Own F Q d b)
    (o5 : Own F Q e c) : False := by
  have v := w.frame hp hq
  exact leaf6001201 (v.counts w.toFailure)
    (v.of_own 0 3 (by decide) (by decide) (by decide) (by decide) o0)
    (v.of_own 0 4 (by decide) (by decide) (by decide) (by decide) o1)
    (v.of_own 1 5 (by decide) (by decide) (by decide) (by decide) o2)
    (v.swap.of_own 5 0 (by decide) (by decide) (by decide) (by decide) o3)
    (v.swap.of_own 3 1 (by decide) (by decide) (by decide) (by decide) o4)
    (v.swap.of_own 4 2 (by decide) (by decide) (by decide) (by decide) o5)

lemma orbit012012 (w : Apart F P Q) (hp : P = {a,b,c}) (hq : Q = {d,e,f})
    (o0 : Own F P a d)
    (o1 : Own F P b e)
    (o2 : Own F P c f)
    (o3 : Own F Q d a)
    (o4 : Own F Q e b)
    (o5 : Own F Q f c) : False := by
  have v := w.frame hp hq
  exact leaf6012012 (v.counts w.toFailure)
    (v.of_own 0 3 (by decide) (by decide) (by decide) (by decide) o0)
    (v.of_own 1 4 (by decide) (by decide) (by decide) (by decide) o1)
    (v.of_own 2 5 (by decide) (by decide) (by decide) (by decide) o2)
    (v.swap.of_own 3 0 (by decide) (by decide) (by decide) (by decide) o3)
    (v.swap.of_own 4 1 (by decide) (by decide) (by decide) (by decide) o4)
    (v.swap.of_own 5 2 (by decide) (by decide) (by decide) (by decide) o5)

lemma orbit012021 (w : Apart F P Q) (hp : P = {a,b,c}) (hq : Q = {d,e,f})
    (o0 : Own F P a d)
    (o1 : Own F P b e)
    (o2 : Own F P c f)
    (o3 : Own F Q d a)
    (o4 : Own F Q f b)
    (o5 : Own F Q e c) : False := by
  have v := w.frame hp hq
  exact leaf6012021 (v.counts w.toFailure)
    (v.of_own 0 3 (by decide) (by decide) (by decide) (by decide) o0)
    (v.of_own 1 4 (by decide) (by decide) (by decide) (by decide) o1)
    (v.of_own 2 5 (by decide) (by decide) (by decide) (by decide) o2)
    (v.swap.of_own 3 0 (by decide) (by decide) (by decide) (by decide) o3)
    (v.swap.of_own 5 1 (by decide) (by decide) (by decide) (by decide) o4)
    (v.swap.of_own 4 2 (by decide) (by decide) (by decide) (by decide) o5)

lemma orbit012120 (w : Apart F P Q) (hp : P = {a,b,c}) (hq : Q = {d,e,f})
    (o0 : Own F P a d)
    (o1 : Own F P b e)
    (o2 : Own F P c f)
    (o3 : Own F Q e a)
    (o4 : Own F Q f b)
    (o5 : Own F Q d c) : False := by
  have v := w.frame hp hq
  exact leaf6012120 (v.counts w.toFailure)
    (v.of_own 0 3 (by decide) (by decide) (by decide) (by decide) o0)
    (v.of_own 1 4 (by decide) (by decide) (by decide) (by decide) o1)
    (v.of_own 2 5 (by decide) (by decide) (by decide) (by decide) o2)
    (v.swap.of_own 4 0 (by decide) (by decide) (by decide) (by decide) o3)
    (v.swap.of_own 5 1 (by decide) (by decide) (by decide) (by decide) o4)
    (v.swap.of_own 3 2 (by decide) (by decide) (by decide) (by decide) o5)

end FranklPair
#print axioms FranklPair.orbit000000
#print axioms FranklPair.orbit000001
#print axioms FranklPair.orbit000011
#print axioms FranklPair.orbit000012
#print axioms FranklPair.orbit001001
#print axioms FranklPair.orbit001002
#print axioms FranklPair.orbit001011
#print axioms FranklPair.orbit001012
#print axioms FranklPair.orbit001020
#print axioms FranklPair.orbit001021
#print axioms FranklPair.orbit001022
#print axioms FranklPair.orbit001200
#print axioms FranklPair.orbit001201
#print axioms FranklPair.orbit012012
#print axioms FranklPair.orbit012021
#print axioms FranklPair.orbit012120

/- Permuting the labels, and interchanging the triples when appropriate. -/
namespace FranklPair
open Finset UnionClosed
variable {α : Type*} [DecidableEq α] {F : Finset (Finset α)} {P Q : Finset α}
variable {a b c d e f : α}

lemma perm021 (hp : P = {a,b,c}) : P = {a,c,b} := by
  ext
  grind

lemma perm102 (hp : P = {a,b,c}) : P = {b,a,c} := by
  ext
  grind

lemma perm120 (hp : P = {a,b,c}) : P = {b,c,a} := by
  ext
  grind

lemma perm201 (hp : P = {a,b,c}) : P = {c,a,b} := by
  ext
  grind

lemma perm210 (hp : P = {a,b,c}) : P = {c,b,a} := by
  ext
  grind

lemma route000 (w : Apart F P Q) (hp : P = {a,b,c}) (hq : Q = {d,e,f})
    (o0 : Own F P a d)
    (o1 : Own F P a e)
    (o2 : Own F P a f) : False := by
  have h0 := w.swap.pick hq (show a ∈ P by simp [hp])
  have h1 := w.swap.pick hq (show b ∈ P by simp [hp])
  have h2 := w.swap.pick hq (show c ∈ P by simp [hp])
  rcases h0 with o3 | o3 | o3 <;>
  rcases h1 with o4 | o4 | o4 <;>
  rcases h2 with o5 | o5 | o5
  · exact orbit000000 w hp hq o0 o1 o2 o3 o4 o5
  · exact orbit000001 w hp hq o0 o1 o2 o3 o4 o5
  · exact orbit000001 w hp (perm021 hq) o0 o2 o1 o3 o4 o5
  · exact orbit000001 w (perm021 hp) hq o0 o1 o2 o3 o5 o4
  · exact orbit000011 w hp hq o0 o1 o2 o3 o4 o5
  · exact orbit000012 w hp hq o0 o1 o2 o3 o4 o5
  · exact orbit000001 w (perm021 hp) (perm021 hq) o0 o2 o1 o3 o5 o4
  · exact orbit000012 w hp (perm021 hq) o0 o2 o1 o3 o4 o5
  · exact orbit000011 w hp (perm021 hq) o0 o2 o1 o3 o4 o5
  · exact orbit000011 w hp (perm102 hq) o1 o0 o2 o3 o4 o5
  · exact orbit000001 w (perm021 hp) (perm102 hq) o1 o0 o2 o3 o5 o4
  · exact orbit000012 w hp (perm102 hq) o1 o0 o2 o3 o4 o5
  · exact orbit000001 w hp (perm102 hq) o1 o0 o2 o3 o4 o5
  · exact orbit000000 w hp (perm102 hq) o1 o0 o2 o3 o4 o5
  · exact orbit000001 w hp (perm120 hq) o1 o2 o0 o3 o4 o5
  · exact orbit000012 w hp (perm120 hq) o1 o2 o0 o3 o4 o5
  · exact orbit000001 w (perm021 hp) (perm120 hq) o1 o2 o0 o3 o5 o4
  · exact orbit000011 w hp (perm120 hq) o1 o2 o0 o3 o4 o5
  · exact orbit000011 w hp (perm201 hq) o2 o0 o1 o3 o4 o5
  · exact orbit000012 w hp (perm201 hq) o2 o0 o1 o3 o4 o5
  · exact orbit000001 w (perm021 hp) (perm201 hq) o2 o0 o1 o3 o5 o4
  · exact orbit000012 w hp (perm210 hq) o2 o1 o0 o3 o4 o5
  · exact orbit000011 w hp (perm210 hq) o2 o1 o0 o3 o4 o5
  · exact orbit000001 w (perm021 hp) (perm210 hq) o2 o1 o0 o3 o5 o4
  · exact orbit000001 w hp (perm201 hq) o2 o0 o1 o3 o4 o5
  · exact orbit000001 w hp (perm210 hq) o2 o1 o0 o3 o4 o5
  · exact orbit000000 w hp (perm201 hq) o2 o0 o1 o3 o4 o5

lemma route001 (w : Apart F P Q) (hp : P = {a,b,c}) (hq : Q = {d,e,f})
    (o0 : Own F P a d)
    (o1 : Own F P a e)
    (o2 : Own F P b f) : False := by
  have h0 := w.swap.pick hq (show a ∈ P by simp [hp])
  have h1 := w.swap.pick hq (show b ∈ P by simp [hp])
  have h2 := w.swap.pick hq (show c ∈ P by simp [hp])
  rcases h0 with o3 | o3 | o3 <;>
  rcases h1 with o4 | o4 | o4 <;>
  rcases h2 with o5 | o5 | o5
  · exact orbit000001 w.swap hq hp o3 o4 o5 o0 o1 o2
  · exact orbit001001 w hp hq o0 o1 o2 o3 o4 o5
  · exact orbit001002 w hp hq o0 o1 o2 o3 o4 o5
  · exact orbit001002 w.swap hq (perm021 hp) o3 o5 o4 o0 o1 o2
  · exact orbit001011 w hp hq o0 o1 o2 o3 o4 o5
  · exact orbit001012 w hp hq o0 o1 o2 o3 o4 o5
  · exact orbit001020 w hp hq o0 o1 o2 o3 o4 o5
  · exact orbit001021 w hp hq o0 o1 o2 o3 o4 o5
  · exact orbit001022 w hp hq o0 o1 o2 o3 o4 o5
  · exact orbit001011 w hp (perm102 hq) o1 o0 o2 o3 o4 o5
  · exact orbit001002 w.swap (perm102 hq) (perm021 hp) o3 o5 o4 o1 o0 o2
  · exact orbit001012 w hp (perm102 hq) o1 o0 o2 o3 o4 o5
  · exact orbit001001 w hp (perm102 hq) o1 o0 o2 o3 o4 o5
  · exact orbit000001 w.swap (perm102 hq) hp o3 o4 o5 o1 o0 o2
  · exact orbit001002 w hp (perm102 hq) o1 o0 o2 o3 o4 o5
  · exact orbit001021 w hp (perm102 hq) o1 o0 o2 o3 o4 o5
  · exact orbit001020 w hp (perm102 hq) o1 o0 o2 o3 o4 o5
  · exact orbit001022 w hp (perm102 hq) o1 o0 o2 o3 o4 o5
  · exact orbit001200 w hp hq o0 o1 o2 o3 o4 o5
  · exact orbit001201 w hp hq o0 o1 o2 o3 o4 o5
  · exact orbit001200 w.swap (perm201 hq) (perm021 hp) o3 o5 o4 o2 o0 o1
  · exact orbit001201 w hp (perm102 hq) o1 o0 o2 o3 o4 o5
  · exact orbit001200 w hp (perm102 hq) o1 o0 o2 o3 o4 o5
  · exact orbit001200 w.swap (perm210 hq) (perm021 hp) o3 o5 o4 o2 o1 o0
  · exact orbit001011 w.swap (perm201 hq) (perm102 hp) o4 o3 o5 o2 o0 o1
  · exact orbit001011 w.swap (perm210 hq) (perm102 hp) o4 o3 o5 o2 o1 o0
  · exact orbit000011 w.swap (perm201 hq) (perm102 hp) o4 o3 o5 o2 o0 o1

lemma route012 (w : Apart F P Q) (hp : P = {a,b,c}) (hq : Q = {d,e,f})
    (o0 : Own F P a d)
    (o1 : Own F P b e)
    (o2 : Own F P c f) : False := by
  have h0 := w.swap.pick hq (show a ∈ P by simp [hp])
  have h1 := w.swap.pick hq (show b ∈ P by simp [hp])
  have h2 := w.swap.pick hq (show c ∈ P by simp [hp])
  rcases h0 with o3 | o3 | o3 <;>
  rcases h1 with o4 | o4 | o4 <;>
  rcases h2 with o5 | o5 | o5
  · exact orbit000012 w.swap hq hp o3 o4 o5 o0 o1 o2
  · exact orbit001012 w.swap hq hp o3 o4 o5 o0 o1 o2
  · exact orbit001021 w.swap (perm021 hq) hp o3 o4 o5 o0 o2 o1
  · exact orbit001021 w.swap hq (perm021 hp) o3 o5 o4 o0 o1 o2
  · exact orbit001021 w.swap (perm102 hq) (perm120 hp) o4 o5 o3 o1 o0 o2
  · exact orbit012012 w hp hq o0 o1 o2 o3 o4 o5
  · exact orbit001012 w.swap (perm021 hq) (perm021 hp) o3 o5 o4 o0 o2 o1
  · exact orbit012021 w hp hq o0 o1 o2 o3 o4 o5
  · exact orbit001021 w.swap (perm201 hq) (perm210 hp) o5 o4 o3 o2 o0 o1
  · exact orbit001201 w.swap hq (perm120 hp) o4 o5 o3 o0 o1 o2
  · exact orbit001201 w.swap (perm102 hq) (perm021 hp) o3 o5 o4 o1 o0 o2
  · exact orbit012021 w (perm201 hp) (perm201 hq) o2 o0 o1 o5 o3 o4
  · exact orbit001012 w.swap (perm102 hq) (perm102 hp) o4 o3 o5 o1 o0 o2
  · exact orbit000012 w.swap (perm102 hq) (perm102 hp) o4 o3 o5 o1 o0 o2
  · exact orbit001021 w.swap (perm120 hq) (perm102 hp) o4 o3 o5 o1 o2 o0
  · exact orbit012120 w hp hq o0 o1 o2 o3 o4 o5
  · exact orbit001201 w.swap (perm120 hq) (perm201 hp) o5 o3 o4 o1 o2 o0
  · exact orbit001012 w.swap (perm210 hq) (perm210 hp) o5 o4 o3 o2 o1 o0
  · exact orbit001201 w.swap (perm021 hq) (perm210 hp) o5 o4 o3 o0 o2 o1
  · exact orbit012120 w (perm021 hp) (perm021 hq) o0 o2 o1 o3 o5 o4
  · exact orbit001012 w.swap (perm201 hq) (perm201 hp) o5 o3 o4 o2 o0 o1
  · exact orbit012021 w (perm102 hp) (perm102 hq) o1 o0 o2 o4 o3 o5
  · exact orbit001012 w.swap (perm120 hq) (perm120 hp) o4 o5 o3 o1 o2 o0
  · exact orbit001021 w.swap (perm210 hq) (perm201 hp) o5 o3 o4 o2 o1 o0
  · exact orbit001201 w.swap (perm201 hq) hp o3 o4 o5 o2 o0 o1
  · exact orbit001201 w.swap (perm210 hq) (perm102 hp) o4 o3 o5 o2 o1 o0
  · exact orbit000012 w.swap (perm201 hq) (perm201 hp) o5 o3 o4 o2 o0 o1

end FranklPair
#print axioms FranklPair.route000
#print axioms FranklPair.route001
#print axioms FranklPair.route012

/- The local two-triple criterion for Frankl's conjecture. -/

namespace FranklPair
open Finset UnionClosed
variable {α : Type*} [DecidableEq α]
variable {F : Finset (Finset α)} {P Q : Finset α} {a b : α}

lemma fill_one (hc : #P = 3) (ha : a ∈ P) : ∃ b c, P = {a,b,c} := by
  obtain ⟨b,c,_,h⟩ := card_eq_two.mp (show #(P.erase a) = 2 by rw [card_erase_of_mem ha,hc])
  exact ⟨b,c,by rw [← h,insert_erase ha]⟩

lemma fill_two (hc : #P = 3) (ha : a ∈ P) (hb : b ∈ P) (hn : a ≠ b) :
    ∃ c, P = {a,b,c} := by
  have hb' := mem_erase.mpr ⟨hn.symm,hb⟩
  obtain ⟨c,h⟩ := card_eq_one.mp (show #((P.erase a).erase b) = 1 by
    rw [card_erase_of_mem hb',card_erase_of_mem ha,hc])
  exact ⟨c,by rw [← h,insert_erase hb',insert_erase ha]⟩

/-- The first owner map has image of size one, two or three. After
reordering, these possibilities are 000, 001 and 012. -/
lemma Apart.impossible (w : Apart F P Q) : False := by
  obtain ⟨d,e,f,_,_,_,hq⟩ := card_eq_three.mp w.qc
  obtain ⟨a,ha,o₁⟩ := w.owner (show d ∈ Q by simp [hq])
  obtain ⟨b,hb,o₂⟩ := w.owner (show e ∈ Q by simp [hq])
  obtain ⟨c,hc,o₃⟩ := w.owner (show f ∈ Q by simp [hq])
  by_cases hab : a = b
  · subst b
    by_cases hac : a = c
    · subst c
      obtain ⟨x,y,hp⟩ := fill_one w.pc ha
      exact route000 w hp hq o₁ o₂ o₃
    obtain ⟨x,hp⟩ := fill_two w.pc ha hc hac
    exact route001 w hp hq o₁ o₂ o₃
  by_cases hac : a = c
  · subst c
    obtain ⟨x,hp⟩ := fill_two w.pc ha hb hab
    exact route001 w hp (perm021 hq) o₁ o₃ o₂
  by_cases hbc : b = c
  · subst c
    obtain ⟨x,hp⟩ := fill_two w.pc hb ha (Ne.symm hab)
    exact route001 w hp (perm120 hq) o₂ o₃ o₁
  have hp : P = {a,b,c} := by
    symm
    apply eq_of_subset_of_card_le (insert_subset ha (insert_subset hb (singleton_subset_iff.mpr hc)))
    simp [w.pc,hab,hac,hbc]
  exact route012 w hp hq o₁ o₂ o₃

lemma Failure.impossible (h : Failure F P Q) (hp : #P = 3) (hq : #Q = 3) (hne : P ≠ Q) :
    False := by
  have ht : #(P ∩ Q) < 3 := by
    by_contra! hh
    have ep : P ∩ Q = P := eq_of_subset_of_card_le inter_subset_left (hp ▸ hh)
    have eq : P ∩ Q = Q := eq_of_subset_of_card_le inter_subset_right (hq ▸ hh)
    exact hne (ep.symm.trans eq)
  interval_cases hc : #(P ∩ Q)
  · exact Apart.impossible ⟨h,hp,hq,disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp hc)⟩
  · exact meet_one h hp hq hc
  · exact meet_two h hp hq hc

/-- Two distinct three-element rows force a frequent point of their union
provided no four points there realize four singleton traces. -/
theorem two_triples (uc : IsUnionClosed F) (hP : P ∈ F) (hQ : Q ∈ F)
    (hp : #P = 3) (hq : #Q = 3) (hne : P ≠ Q) (h₃ : ThreeAt F (P ∪ Q)) :
    ∃ i ∈ P ∪ Q, (1 / 2 : ℚ) * #F ≤ #{X ∈ F | i ∈ X} := by
  by_contra! h
  refine Failure.impossible ⟨uc,hP,hQ,h₃,?_⟩ hp hq hne
  intro i hi
  have hr := h i hi
  have hm : (2 : ℚ) * #{X ∈ F | i ∈ X} < #F := by linarith only [hr]
  exact_mod_cast hm

/-- In a strict failure, every pair of distinct triples requires a
four-point witness in its union. -/
theorem four_private (uc : IsUnionClosed F) (hP : P ∈ F) (hQ : Q ∈ F)
    (hp : #P = 3) (hq : #Q = 3) (hne : P ≠ Q)
    (hr : ∀ i ∈ P ∪ Q, (#{X ∈ F | i ∈ X} : ℚ) < (1 / 2 : ℚ) * #F) :
    ∃ T ⊆ P ∪ Q, #T = 4 ∧ ∀ i ∈ T, ∃ X ∈ F, X ∩ T = {i} := by
  by_contra h
  have h₃ : ThreeAt F (P ∪ Q) := fun T ht hc hs => h ⟨T,ht,hc,hs⟩
  obtain ⟨i,hi,hh⟩ := two_triples uc hP hQ hp hq hne h₃
  exact (hr i hi).not_ge hh

end FranklPair
#print axioms FranklPair.two_triples
#print axioms FranklPair.four_private
