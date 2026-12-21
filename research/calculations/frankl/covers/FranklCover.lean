import FormalConjectures.Wikipedia.UnionClosed

/-!
# Two small transversals and Frankl's conjecture

Author: OpenAI GPT-6, December 2026. The main result is
FranklCover.two_covers. Only nonempty rows need to be met.
The local inequalities are proved using integer incidence bounds
and union closure. No external numerical result enters the proof.
-/

/-
# Local certificates for two disjoint transversals

The family on a fixed outside trace is union closed and contains
the whole selected row. A small set of integer linear inequalities
will control every such local family.
-/
namespace FranklCover
open Finset UnionClosed

variable {α : Type*} [DecidableEq α] {F A : Finset (Finset α)} {R X Y Z : Finset α}

structure Local (A : Finset (Finset α)) (R : Finset α) : Prop where
  closed : IsUnionClosed A
  small : ∀ s ∈ A, s ⊆ R
  top : R ∈ A

def Meet (A : Finset (Finset α)) (P : Finset α) : Prop :=
  ∀ s ∈ A, ∃ x ∈ s, x ∈ P

def value (A : Finset (Finset α)) (X : Finset α) : ℤ :=
  if X ∈ A then 1 else 0

def gain (A : Finset (Finset α)) (n c d : ℤ) : ℤ :=
  ∑ X ∈ A, (c * (2 * (#X : ℤ) - n) + d)

lemma Local.expand (h : Local A R) (n c d : ℤ) :
    gain A n c d = ∑ X ∈ R.powerset, (c * (2 * (#X : ℤ) - n) + d) * value A X := by
  have he : R.powerset.filter (· ∈ A) = A := by
    ext X
    rw [mem_filter,mem_powerset]
    exact ⟨And.right,fun hx => ⟨h.small X hx,hx⟩⟩
  unfold gain value
  simp only [mul_ite,mul_one,mul_zero,← sum_filter,he]

lemma local_top (h : Local A R) : value A R = 1 := by simp [value,h.top]

lemma zero_of_miss (h : Meet A R) (X : Finset α) (hx : ∀ x ∈ X, x ∉ R) :
    value A X = 0 := by
  have hn : X ∉ A := by
    intro hX
    obtain ⟨x,hx',hxr⟩ := h X hX
    exact hx x hx' hxr
  simp [value,hn]

lemma vnn (A : Finset (Finset α)) (X : Finset α) : 0 ≤ value A X := by
  unfold value
  split <;> decide

lemma vle (A : Finset (Finset α)) (X : Finset α) : value A X ≤ 1 := by
  unfold value
  split <;> decide

lemma vor (A : Finset (Finset α)) (X : Finset α) : value A X = 0 ∨ value A X = 1 := by
  unfold value
  split <;> simp

lemma vunion (uc : IsUnionClosed A) (X Y Z : Finset α) (he : X ∪ Y = Z) :
    value A X + value A Y ≤ value A Z + 1 := by
  by_cases hx : X ∈ A
  · by_cases hy : Y ∈ A
    · have hz : Z ∈ A := he ▸ uc _ hx _ hy
      simp [value,hx,hy,hz]
    have hu := vnn A Z
    simp only [value,if_pos hx,if_neg hy] at *
    omega
  have hu := vnn A Z
  have hv := vle A Y
  simp only [value,if_neg hx] at *
  omega

end FranklCover
#print axioms FranklCover.Local.expand
#print axioms FranklCover.vunion

/- Exact local row certificates. -/
namespace FranklCover
open Finset UnionClosed
variable {α : Type*} [DecidableEq α] {A : Finset (Finset α)}

set_option maxHeartbeats 2400000 in
lemma threeAll {a b c : α}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (h : Local A {a,b,c})
    : 0 ≤ gain A 3 3 (1) := by
  rw [h.expand]
  have ma : a ∉ ({b,c} : Finset α) := by simp [hab, hac]
  have mb : b ∉ ({c} : Finset α) := by simp [hbc]
  have sone (f : Finset α → ℤ) : (∑ t ∈ ({c} : Finset α).powerset, f t) = f ∅ + f {c} := by
    simpa using sum_powerset_insert (notMem_empty c) f
  simp only [sum_powerset_insert ma, sum_powerset_insert mb, sone, insert_empty_eq]
  have c3 : #({a,b} : Finset α) = 2 := by
    simp [hab]
  have c5 : #({a,c} : Finset α) = 2 := by
    simp [hac]
  have c6 : #({b,c} : Finset α) = 2 := by
    simp [hbc]
  have c7 : #({a,b,c} : Finset α) = 3 := by
    simp [hab, hac, hbc]
  norm_num only [c3, c5, c6, c7, card_empty, card_singleton, local_top h]
  have u0 := vunion h.closed ({a}) ({b}) ({a,b}) (by
    ext x; grind)
  have u1 := vunion h.closed ({a}) ({c}) ({a,c}) (by
    ext x; grind)
  have u2 := vunion h.closed ({b}) ({c}) ({b,c}) (by
    ext x; grind)
  rcases vor A ({a}) with b1 | b1
  · linarith only [u2, vle A (∅), b1, vnn A ({a,b}), vnn A ({a,c}), vnn A ({b,c})]
  · linarith only [u0, u1, vle A (∅), b1, vnn A ({b}), vnn A ({c}), vnn A ({b,c})]

set_option maxHeartbeats 2400000 in
lemma threeMeet {a b c : α}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (h : Local A {a,b,c})
    (hp : Meet A {a,b,c})
    : 0 ≤ gain A 3 3 (-1) := by
  rw [h.expand]
  have ma : a ∉ ({b,c} : Finset α) := by simp [hab, hac]
  have mb : b ∉ ({c} : Finset α) := by simp [hbc]
  have sone (f : Finset α → ℤ) : (∑ t ∈ ({c} : Finset α).powerset, f t) = f ∅ + f {c} := by
    simpa using sum_powerset_insert (notMem_empty c) f
  simp only [sum_powerset_insert ma, sum_powerset_insert mb, sone, insert_empty_eq]
  have c3 : #({a,b} : Finset α) = 2 := by
    simp [hab]
  have c5 : #({a,c} : Finset α) = 2 := by
    simp [hac]
  have c6 : #({b,c} : Finset α) = 2 := by
    simp [hbc]
  have c7 : #({a,b,c} : Finset α) = 3 := by
    simp [hab, hac, hbc]
  have z0 := zero_of_miss hp (∅) (by simp)
  norm_num only [c3, c5, c6, c7, card_empty, card_singleton, local_top h, z0]
  have u0 := vunion h.closed ({a}) ({b}) ({a,b}) (by
    ext x; grind)
  have u1 := vunion h.closed ({a}) ({c}) ({a,c}) (by
    ext x; grind)
  have u2 := vunion h.closed ({b}) ({c}) ({b,c}) (by
    ext x; grind)
  linarith only [u0, u1, u2]

set_option maxHeartbeats 2400000 in
lemma fourMeet {a b c d : α}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c)
    (hbd : b ≠ d) (hcd : c ≠ d)
    (h : Local A {a,b,c,d})
    (hp : Meet A {a,b,c})
    : 0 ≤ gain A 4 1 (0) := by
  rw [h.expand]
  have ma : a ∉ ({b,c,d} : Finset α) := by simp [hab, hac, had]
  have mb : b ∉ ({c,d} : Finset α) := by simp [hbc, hbd]
  have mc : c ∉ ({d} : Finset α) := by simp [hcd]
  have sone (f : Finset α → ℤ) : (∑ t ∈ ({d} : Finset α).powerset, f t) = f ∅ + f {d} := by
    simpa using sum_powerset_insert (notMem_empty d) f
  simp only [sum_powerset_insert ma, sum_powerset_insert mb, sum_powerset_insert mc, sone, insert_empty_eq]
  have c3 : #({a,b} : Finset α) = 2 := by
    simp [hab]
  have c5 : #({a,c} : Finset α) = 2 := by
    simp [hac]
  have c6 : #({b,c} : Finset α) = 2 := by
    simp [hbc]
  have c7 : #({a,b,c} : Finset α) = 3 := by
    simp [hab, hac, hbc]
  have c9 : #({a,d} : Finset α) = 2 := by
    simp [had]
  have c10 : #({b,d} : Finset α) = 2 := by
    simp [hbd]
  have c11 : #({a,b,d} : Finset α) = 3 := by
    simp [hab, had, hbd]
  have c12 : #({c,d} : Finset α) = 2 := by
    simp [hcd]
  have c13 : #({a,c,d} : Finset α) = 3 := by
    simp [hac, had, hcd]
  have c14 : #({b,c,d} : Finset α) = 3 := by
    simp [hbc, hbd, hcd]
  have c15 : #({a,b,c,d} : Finset α) = 4 := by
    simp [hab, hac, had, hbc, hbd, hcd]
  have z0 := zero_of_miss hp (∅) (by simp)
  have z8 := zero_of_miss hp ({d}) (by simp [Ne.symm had, Ne.symm hbd, Ne.symm hcd])
  norm_num only [c3, c5, c6, c7, c9, c10, c11, c12, c13, c14, c15, card_empty, card_singleton, local_top h, z0, z8]
  have u0 := vunion h.closed ({a}) ({b}) ({a,b}) (by
    ext x; grind)
  have u1 := vunion h.closed ({a,b}) ({c}) ({a,b,c}) (by
    ext x; grind)
  linarith only [u0, u1, vnn A ({a,b,d}), vnn A ({a,c,d}), vnn A ({b,c,d})]

set_option maxHeartbeats 2400000 in
lemma fourAll {a b c d : α}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c)
    (hbd : b ≠ d) (hcd : c ≠ d)
    (h : Local A {a,b,c,d})
    : 0 ≤ gain A 4 1 (1) := by
  rw [h.expand]
  have ma : a ∉ ({b,c,d} : Finset α) := by simp [hab, hac, had]
  have mb : b ∉ ({c,d} : Finset α) := by simp [hbc, hbd]
  have mc : c ∉ ({d} : Finset α) := by simp [hcd]
  have sone (f : Finset α → ℤ) : (∑ t ∈ ({d} : Finset α).powerset, f t) = f ∅ + f {d} := by
    simpa using sum_powerset_insert (notMem_empty d) f
  simp only [sum_powerset_insert ma, sum_powerset_insert mb, sum_powerset_insert mc, sone, insert_empty_eq]
  have c3 : #({a,b} : Finset α) = 2 := by
    simp [hab]
  have c5 : #({a,c} : Finset α) = 2 := by
    simp [hac]
  have c6 : #({b,c} : Finset α) = 2 := by
    simp [hbc]
  have c7 : #({a,b,c} : Finset α) = 3 := by
    simp [hab, hac, hbc]
  have c9 : #({a,d} : Finset α) = 2 := by
    simp [had]
  have c10 : #({b,d} : Finset α) = 2 := by
    simp [hbd]
  have c11 : #({a,b,d} : Finset α) = 3 := by
    simp [hab, had, hbd]
  have c12 : #({c,d} : Finset α) = 2 := by
    simp [hcd]
  have c13 : #({a,c,d} : Finset α) = 3 := by
    simp [hac, had, hcd]
  have c14 : #({b,c,d} : Finset α) = 3 := by
    simp [hbc, hbd, hcd]
  have c15 : #({a,b,c,d} : Finset α) = 4 := by
    simp [hab, hac, had, hbc, hbd, hcd]
  norm_num only [c3, c5, c6, c7, c9, c10, c11, c12, c13, c14, c15, card_empty, card_singleton, local_top h]
  have u0 := vunion h.closed ({a}) ({d}) ({a,d}) (by
    ext x; grind)
  have u1 := vunion h.closed ({b}) ({c}) ({b,c}) (by
    ext x; grind)
  linarith only [u0, u1, vle A (∅), vnn A ({a,b}), vnn A ({a,c}), vnn A ({a,b,c}), vnn A ({b,d}), vnn A ({a,b,d}), vnn A ({c,d}), vnn A ({a,c,d}), vnn A ({b,c,d})]

set_option maxHeartbeats 2400000 in
lemma fourOne {a b c d : α}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c)
    (hbd : b ≠ d) (hcd : c ≠ d)
    (h : Local A {a,b,c,d})
    (hp : Meet A {a,b})
    : 0 ≤ gain A 4 1 (0) := by
  rw [h.expand]
  have ma : a ∉ ({b,c,d} : Finset α) := by simp [hab, hac, had]
  have mb : b ∉ ({c,d} : Finset α) := by simp [hbc, hbd]
  have mc : c ∉ ({d} : Finset α) := by simp [hcd]
  have sone (f : Finset α → ℤ) : (∑ t ∈ ({d} : Finset α).powerset, f t) = f ∅ + f {d} := by
    simpa using sum_powerset_insert (notMem_empty d) f
  simp only [sum_powerset_insert ma, sum_powerset_insert mb, sum_powerset_insert mc, sone, insert_empty_eq]
  have c3 : #({a,b} : Finset α) = 2 := by
    simp [hab]
  have c5 : #({a,c} : Finset α) = 2 := by
    simp [hac]
  have c6 : #({b,c} : Finset α) = 2 := by
    simp [hbc]
  have c7 : #({a,b,c} : Finset α) = 3 := by
    simp [hab, hac, hbc]
  have c9 : #({a,d} : Finset α) = 2 := by
    simp [had]
  have c10 : #({b,d} : Finset α) = 2 := by
    simp [hbd]
  have c11 : #({a,b,d} : Finset α) = 3 := by
    simp [hab, had, hbd]
  have c12 : #({c,d} : Finset α) = 2 := by
    simp [hcd]
  have c13 : #({a,c,d} : Finset α) = 3 := by
    simp [hac, had, hcd]
  have c14 : #({b,c,d} : Finset α) = 3 := by
    simp [hbc, hbd, hcd]
  have c15 : #({a,b,c,d} : Finset α) = 4 := by
    simp [hab, hac, had, hbc, hbd, hcd]
  have z0 := zero_of_miss hp (∅) (by simp)
  have z4 := zero_of_miss hp ({c}) (by simp [Ne.symm hac, Ne.symm hbc])
  have z8 := zero_of_miss hp ({d}) (by simp [Ne.symm had, Ne.symm hbd])
  norm_num only [c3, c5, c6, c7, c9, c10, c11, c12, c13, c14, c15, card_empty, card_singleton, local_top h, z0, z4, z8]
  linarith only [vle A ({a}), vle A ({b}), vnn A ({a,b,c}), vnn A ({a,b,d}), vnn A ({a,c,d}), vnn A ({b,c,d})]

set_option maxHeartbeats 2400000 in
lemma fourBoth {a b c d : α}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c)
    (hbd : b ≠ d) (hcd : c ≠ d)
    (h : Local A {a,b,c,d})
    (hp : Meet A {a,b})
    (hq : Meet A {c,d})
    : 0 ≤ gain A 4 1 (-1) := by
  rw [h.expand]
  have ma : a ∉ ({b,c,d} : Finset α) := by simp [hab, hac, had]
  have mb : b ∉ ({c,d} : Finset α) := by simp [hbc, hbd]
  have mc : c ∉ ({d} : Finset α) := by simp [hcd]
  have sone (f : Finset α → ℤ) : (∑ t ∈ ({d} : Finset α).powerset, f t) = f ∅ + f {d} := by
    simpa using sum_powerset_insert (notMem_empty d) f
  simp only [sum_powerset_insert ma, sum_powerset_insert mb, sum_powerset_insert mc, sone, insert_empty_eq]
  have c3 : #({a,b} : Finset α) = 2 := by
    simp [hab]
  have c5 : #({a,c} : Finset α) = 2 := by
    simp [hac]
  have c6 : #({b,c} : Finset α) = 2 := by
    simp [hbc]
  have c7 : #({a,b,c} : Finset α) = 3 := by
    simp [hab, hac, hbc]
  have c9 : #({a,d} : Finset α) = 2 := by
    simp [had]
  have c10 : #({b,d} : Finset α) = 2 := by
    simp [hbd]
  have c11 : #({a,b,d} : Finset α) = 3 := by
    simp [hab, had, hbd]
  have c12 : #({c,d} : Finset α) = 2 := by
    simp [hcd]
  have c13 : #({a,c,d} : Finset α) = 3 := by
    simp [hac, had, hcd]
  have c14 : #({b,c,d} : Finset α) = 3 := by
    simp [hbc, hbd, hcd]
  have c15 : #({a,b,c,d} : Finset α) = 4 := by
    simp [hab, hac, had, hbc, hbd, hcd]
  have z0 := zero_of_miss hp (∅) (by simp)
  have z1 := zero_of_miss hq ({a}) (by simp [hac, had])
  have z2 := zero_of_miss hq ({b}) (by simp [hbc, hbd])
  have z3 := zero_of_miss hq ({a,b}) (by simp [hac, had, hbc, hbd])
  have z4 := zero_of_miss hp ({c}) (by simp [Ne.symm hac, Ne.symm hbc])
  have z8 := zero_of_miss hp ({d}) (by simp [Ne.symm had, Ne.symm hbd])
  have z12 := zero_of_miss hp ({c,d}) (by simp [Ne.symm hac, Ne.symm hbc, Ne.symm had, Ne.symm hbd])
  norm_num only [c3, c5, c6, c7, c9, c10, c11, c12, c13, c14, c15, card_empty, card_singleton, local_top h, z0, z1, z2, z3, z4, z8, z12]
  have u0 := vunion h.closed ({a,c}) ({a,d}) ({a,c,d}) (by
    ext x; grind)
  have u1 := vunion h.closed ({b,c}) ({b,d}) ({b,c,d}) (by
    ext x; grind)
  linarith only [u0, u1, vnn A ({a,b,c}), vnn A ({a,b,d})]

end FranklCover
#print axioms FranklCover.threeAll
#print axioms FranklCover.threeMeet
#print axioms FranklCover.fourMeet
#print axioms FranklCover.fourAll
#print axioms FranklCover.fourOne
#print axioms FranklCover.fourBoth

/- Exact local row certificates. -/
namespace FranklCover
open Finset UnionClosed
variable {α : Type*} [DecidableEq α] {A : Finset (Finset α)}

set_option maxHeartbeats 2400000 in
lemma fiveOne {a b c d e : α}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hae : a ≠ e)
    (hbc : b ≠ c) (hbd : b ≠ d) (hbe : b ≠ e) (hcd : c ≠ d)
    (hce : c ≠ e) (hde : d ≠ e)
    (h : Local A {a,b,c,d,e})
    (hp : Meet A {c,d,e})
    : 0 ≤ gain A 5 4 (3) := by
  rw [h.expand]
  have ma : a ∉ ({b,c,d,e} : Finset α) := by simp [hab, hac, had, hae]
  have mb : b ∉ ({c,d,e} : Finset α) := by simp [hbc, hbd, hbe]
  have mc : c ∉ ({d,e} : Finset α) := by simp [hcd, hce]
  have md : d ∉ ({e} : Finset α) := by simp [hde]
  have sone (f : Finset α → ℤ) : (∑ t ∈ ({e} : Finset α).powerset, f t) = f ∅ + f {e} := by
    simpa using sum_powerset_insert (notMem_empty e) f
  simp only [sum_powerset_insert ma, sum_powerset_insert mb, sum_powerset_insert mc, sum_powerset_insert md, sone, insert_empty_eq]
  have c3 : #({a,b} : Finset α) = 2 := by
    simp [hab]
  have c5 : #({a,c} : Finset α) = 2 := by
    simp [hac]
  have c6 : #({b,c} : Finset α) = 2 := by
    simp [hbc]
  have c7 : #({a,b,c} : Finset α) = 3 := by
    simp [hab, hac, hbc]
  have c9 : #({a,d} : Finset α) = 2 := by
    simp [had]
  have c10 : #({b,d} : Finset α) = 2 := by
    simp [hbd]
  have c11 : #({a,b,d} : Finset α) = 3 := by
    simp [hab, had, hbd]
  have c12 : #({c,d} : Finset α) = 2 := by
    simp [hcd]
  have c13 : #({a,c,d} : Finset α) = 3 := by
    simp [hac, had, hcd]
  have c14 : #({b,c,d} : Finset α) = 3 := by
    simp [hbc, hbd, hcd]
  have c15 : #({a,b,c,d} : Finset α) = 4 := by
    simp [hab, hac, had, hbc, hbd, hcd]
  have c17 : #({a,e} : Finset α) = 2 := by
    simp [hae]
  have c18 : #({b,e} : Finset α) = 2 := by
    simp [hbe]
  have c19 : #({a,b,e} : Finset α) = 3 := by
    simp [hab, hae, hbe]
  have c20 : #({c,e} : Finset α) = 2 := by
    simp [hce]
  have c21 : #({a,c,e} : Finset α) = 3 := by
    simp [hac, hae, hce]
  have c22 : #({b,c,e} : Finset α) = 3 := by
    simp [hbc, hbe, hce]
  have c23 : #({a,b,c,e} : Finset α) = 4 := by
    simp [hab, hac, hae, hbc, hbe, hce]
  have c24 : #({d,e} : Finset α) = 2 := by
    simp [hde]
  have c25 : #({a,d,e} : Finset α) = 3 := by
    simp [had, hae, hde]
  have c26 : #({b,d,e} : Finset α) = 3 := by
    simp [hbd, hbe, hde]
  have c27 : #({a,b,d,e} : Finset α) = 4 := by
    simp [hab, had, hae, hbd, hbe, hde]
  have c28 : #({c,d,e} : Finset α) = 3 := by
    simp [hcd, hce, hde]
  have c29 : #({a,c,d,e} : Finset α) = 4 := by
    simp [hac, had, hae, hcd, hce, hde]
  have c30 : #({b,c,d,e} : Finset α) = 4 := by
    simp [hbc, hbd, hbe, hcd, hce, hde]
  have c31 : #({a,b,c,d,e} : Finset α) = 5 := by
    simp [hab, hac, had, hae, hbc, hbd, hbe, hcd, hce, hde]
  have z0 := zero_of_miss hp (∅) (by simp)
  have z1 := zero_of_miss hp ({a}) (by simp [hac, had, hae])
  have z2 := zero_of_miss hp ({b}) (by simp [hbc, hbd, hbe])
  have z3 := zero_of_miss hp ({a,b}) (by simp [hac, had, hae, hbc, hbd, hbe])
  norm_num only [c3, c5, c6, c7, c9, c10, c11, c12, c13, c14, c15, c17, c18, c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, c29, c30, c31, card_empty, card_singleton, local_top h, z0, z1, z2, z3]
  have u0 := vunion h.closed ({c}) ({d}) ({c,d}) (by
    ext x; grind)
  have u1 := vunion h.closed ({c}) ({a,d}) ({a,c,d}) (by
    ext x; grind)
  have u2 := vunion h.closed ({c}) ({a,e}) ({a,c,e}) (by
    ext x; grind)
  have u3 := vunion h.closed ({a,c}) ({d}) ({a,c,d}) (by
    ext x; grind)
  have u4 := vunion h.closed ({b,c}) ({d}) ({b,c,d}) (by
    ext x; grind)
  have u5 := vunion h.closed ({d}) ({b,e}) ({b,d,e}) (by
    ext x; grind)
  have u6 := vunion h.closed ({b,d}) ({e}) ({b,d,e}) (by
    ext x; grind)
  have u7 := vunion h.closed ({c,d}) ({e}) ({c,d,e}) (by
    ext x; grind)
  have u8 := vunion h.closed ({c,e}) ({d,e}) ({c,d,e}) (by
    ext x; grind)
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, vle A ({c}), vnn A ({a,b,c}), vle A ({d}), vnn A ({a,b,d}), vnn A ({a,c,d}), vnn A ({b,c,d}), vnn A ({a,b,c,d}), vle A ({e}), vnn A ({a,b,e}), vnn A ({a,c,e}), vnn A ({b,c,e}), vnn A ({a,b,c,e}), vnn A ({a,d,e}), vnn A ({b,d,e}), vnn A ({a,b,d,e}), vnn A ({a,c,d,e}), vnn A ({b,c,d,e})]

set_option maxHeartbeats 2400000 in
lemma fiveBoth {a b c d e : α}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hae : a ≠ e)
    (hbc : b ≠ c) (hbd : b ≠ d) (hbe : b ≠ e) (hcd : c ≠ d)
    (hce : c ≠ e) (hde : d ≠ e)
    (h : Local A {a,b,c,d,e})
    (hp : Meet A {c,d,e})
    (hq : Meet A {a,b})
    : 0 ≤ gain A 5 4 (-3) := by
  rw [h.expand]
  have ma : a ∉ ({b,c,d,e} : Finset α) := by simp [hab, hac, had, hae]
  have mb : b ∉ ({c,d,e} : Finset α) := by simp [hbc, hbd, hbe]
  have mc : c ∉ ({d,e} : Finset α) := by simp [hcd, hce]
  have md : d ∉ ({e} : Finset α) := by simp [hde]
  have sone (f : Finset α → ℤ) : (∑ t ∈ ({e} : Finset α).powerset, f t) = f ∅ + f {e} := by
    simpa using sum_powerset_insert (notMem_empty e) f
  simp only [sum_powerset_insert ma, sum_powerset_insert mb, sum_powerset_insert mc, sum_powerset_insert md, sone, insert_empty_eq]
  have c3 : #({a,b} : Finset α) = 2 := by
    simp [hab]
  have c5 : #({a,c} : Finset α) = 2 := by
    simp [hac]
  have c6 : #({b,c} : Finset α) = 2 := by
    simp [hbc]
  have c7 : #({a,b,c} : Finset α) = 3 := by
    simp [hab, hac, hbc]
  have c9 : #({a,d} : Finset α) = 2 := by
    simp [had]
  have c10 : #({b,d} : Finset α) = 2 := by
    simp [hbd]
  have c11 : #({a,b,d} : Finset α) = 3 := by
    simp [hab, had, hbd]
  have c12 : #({c,d} : Finset α) = 2 := by
    simp [hcd]
  have c13 : #({a,c,d} : Finset α) = 3 := by
    simp [hac, had, hcd]
  have c14 : #({b,c,d} : Finset α) = 3 := by
    simp [hbc, hbd, hcd]
  have c15 : #({a,b,c,d} : Finset α) = 4 := by
    simp [hab, hac, had, hbc, hbd, hcd]
  have c17 : #({a,e} : Finset α) = 2 := by
    simp [hae]
  have c18 : #({b,e} : Finset α) = 2 := by
    simp [hbe]
  have c19 : #({a,b,e} : Finset α) = 3 := by
    simp [hab, hae, hbe]
  have c20 : #({c,e} : Finset α) = 2 := by
    simp [hce]
  have c21 : #({a,c,e} : Finset α) = 3 := by
    simp [hac, hae, hce]
  have c22 : #({b,c,e} : Finset α) = 3 := by
    simp [hbc, hbe, hce]
  have c23 : #({a,b,c,e} : Finset α) = 4 := by
    simp [hab, hac, hae, hbc, hbe, hce]
  have c24 : #({d,e} : Finset α) = 2 := by
    simp [hde]
  have c25 : #({a,d,e} : Finset α) = 3 := by
    simp [had, hae, hde]
  have c26 : #({b,d,e} : Finset α) = 3 := by
    simp [hbd, hbe, hde]
  have c27 : #({a,b,d,e} : Finset α) = 4 := by
    simp [hab, had, hae, hbd, hbe, hde]
  have c28 : #({c,d,e} : Finset α) = 3 := by
    simp [hcd, hce, hde]
  have c29 : #({a,c,d,e} : Finset α) = 4 := by
    simp [hac, had, hae, hcd, hce, hde]
  have c30 : #({b,c,d,e} : Finset α) = 4 := by
    simp [hbc, hbd, hbe, hcd, hce, hde]
  have c31 : #({a,b,c,d,e} : Finset α) = 5 := by
    simp [hab, hac, had, hae, hbc, hbd, hbe, hcd, hce, hde]
  have z0 := zero_of_miss hp (∅) (by simp)
  have z1 := zero_of_miss hp ({a}) (by simp [hac, had, hae])
  have z2 := zero_of_miss hp ({b}) (by simp [hbc, hbd, hbe])
  have z3 := zero_of_miss hp ({a,b}) (by simp [hac, had, hae, hbc, hbd, hbe])
  have z4 := zero_of_miss hq ({c}) (by simp [Ne.symm hac, Ne.symm hbc])
  have z8 := zero_of_miss hq ({d}) (by simp [Ne.symm had, Ne.symm hbd])
  have z12 := zero_of_miss hq ({c,d}) (by simp [Ne.symm hac, Ne.symm hbc, Ne.symm had, Ne.symm hbd])
  have z16 := zero_of_miss hq ({e}) (by simp [Ne.symm hae, Ne.symm hbe])
  have z20 := zero_of_miss hq ({c,e}) (by simp [Ne.symm hac, Ne.symm hbc, Ne.symm hae, Ne.symm hbe])
  have z24 := zero_of_miss hq ({d,e}) (by simp [Ne.symm had, Ne.symm hbd, Ne.symm hae, Ne.symm hbe])
  have z28 := zero_of_miss hq ({c,d,e}) (by simp [Ne.symm hac, Ne.symm hbc, Ne.symm had, Ne.symm hbd, Ne.symm hae, Ne.symm hbe])
  norm_num only [c3, c5, c6, c7, c9, c10, c11, c12, c13, c14, c15, c17, c18, c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, c29, c30, c31, card_empty, card_singleton, local_top h, z0, z1, z2, z3, z4, z8, z12, z16, z20, z24, z28]
  have u0 := vunion h.closed ({a,c}) ({b,c}) ({a,b,c}) (by
    ext x; grind)
  have u1 := vunion h.closed ({a,c}) ({a,d}) ({a,c,d}) (by
    ext x; grind)
  have u2 := vunion h.closed ({a,c}) ({b,d}) ({a,b,c,d}) (by
    ext x; grind)
  have u3 := vunion h.closed ({a,c}) ({a,e}) ({a,c,e}) (by
    ext x; grind)
  have u4 := vunion h.closed ({a,c}) ({b,e}) ({a,b,c,e}) (by
    ext x; grind)
  have u5 := vunion h.closed ({a,c}) ({a,d,e}) ({a,c,d,e}) (by
    ext x; grind)
  have u6 := vunion h.closed ({b,c}) ({a,d}) ({a,b,c,d}) (by
    ext x; grind)
  have u7 := vunion h.closed ({b,c}) ({b,d}) ({b,c,d}) (by
    ext x; grind)
  have u8 := vunion h.closed ({b,c}) ({a,e}) ({a,b,c,e}) (by
    ext x; grind)
  have u9 := vunion h.closed ({b,c}) ({b,e}) ({b,c,e}) (by
    ext x; grind)
  have u10 := vunion h.closed ({a,d}) ({b,d}) ({a,b,d}) (by
    ext x; grind)
  have u11 := vunion h.closed ({a,d}) ({a,e}) ({a,d,e}) (by
    ext x; grind)
  have u12 := vunion h.closed ({a,d}) ({b,e}) ({a,b,d,e}) (by
    ext x; grind)
  have u13 := vunion h.closed ({b,d}) ({a,e}) ({a,b,d,e}) (by
    ext x; grind)
  have u14 := vunion h.closed ({b,d}) ({b,e}) ({b,d,e}) (by
    ext x; grind)
  have u15 := vunion h.closed ({b,c,d}) ({b,e}) ({b,c,d,e}) (by
    ext x; grind)
  have u16 := vunion h.closed ({a,e}) ({b,e}) ({a,b,e}) (by
    ext x; grind)
  rcases vor A ({a,c}) with b5 | b5
  · rcases vor A ({b,c}) with b6 | b6
    · linarith only [u10, u11, u12, u13, u14, u16, b5, b6, vnn A ({a,b,c}), vle A ({a,d}), vnn A ({a,c,d}), vnn A ({b,c,d}), vnn A ({a,b,c,d}), vle A ({b,e}), vnn A ({a,c,e}), vnn A ({b,c,e}), vnn A ({a,b,c,e}), vnn A ({a,c,d,e}), vnn A ({b,c,d,e})]
    · linarith only [u6, u7, u8, u9, u14, u15, b5, b6, vnn A ({a,b,c}), vnn A ({a,b,d}), vnn A ({a,c,d}), vnn A ({a,b,c,d}), vnn A ({a,b,e}), vnn A ({a,c,e}), vnn A ({a,b,c,e}), vnn A ({a,d,e}), vnn A ({a,b,d,e}), vnn A ({a,c,d,e}), vnn A ({b,c,d,e})]
  · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u11, b5, vnn A ({a,b,d}), vnn A ({b,c,d}), vnn A ({a,b,e}), vnn A ({b,c,e}), vnn A ({b,d,e}), vnn A ({a,b,d,e}), vnn A ({a,c,d,e}), vnn A ({b,c,d,e})]

end FranklCover
#print axioms FranklCover.fiveOne
#print axioms FranklCover.fiveBoth

/- Local row certificate. -/
namespace FranklCover
open Finset UnionClosed
variable {α : Type*} [DecidableEq α] {A : Finset (Finset α)}

set_option maxHeartbeats 2400000 in
lemma fiveOverlap {a b c d e : α}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hae : a ≠ e)
    (hbc : b ≠ c) (hbd : b ≠ d) (hbe : b ≠ e) (hcd : c ≠ d)
    (hce : c ≠ e) (hde : d ≠ e)
    (h : Local A {a,b,c,d,e})
    (hp : Meet A {a,b,c})
    (hq : Meet A {a,d,e})
    : 0 ≤ gain A 5 1 (0) := by
  rw [h.expand]
  have ma : a ∉ ({b,c,d,e} : Finset α) := by simp [hab, hac, had, hae]
  have mb : b ∉ ({c,d,e} : Finset α) := by simp [hbc, hbd, hbe]
  have mc : c ∉ ({d,e} : Finset α) := by simp [hcd, hce]
  have md : d ∉ ({e} : Finset α) := by simp [hde]
  have sone (g : Finset α → ℤ) : (∑ t ∈ ({e} : Finset α).powerset, g t) = g ∅ + g {e} := by
    simpa using sum_powerset_insert (notMem_empty e) g
  simp only [sum_powerset_insert ma, sum_powerset_insert mb, sum_powerset_insert mc, sum_powerset_insert md, sone, insert_empty_eq]
  have c3 : #({a,b} : Finset α) = 2 := by
    simp [hab]
  have c5 : #({a,c} : Finset α) = 2 := by
    simp [hac]
  have c6 : #({b,c} : Finset α) = 2 := by
    simp [hbc]
  have c7 : #({a,b,c} : Finset α) = 3 := by
    simp [hab, hac, hbc]
  have c9 : #({a,d} : Finset α) = 2 := by
    simp [had]
  have c10 : #({b,d} : Finset α) = 2 := by
    simp [hbd]
  have c11 : #({a,b,d} : Finset α) = 3 := by
    simp [hab, had, hbd]
  have c12 : #({c,d} : Finset α) = 2 := by
    simp [hcd]
  have c13 : #({a,c,d} : Finset α) = 3 := by
    simp [hac, had, hcd]
  have c14 : #({b,c,d} : Finset α) = 3 := by
    simp [hbc, hbd, hcd]
  have c15 : #({a,b,c,d} : Finset α) = 4 := by
    simp [hab, hac, had, hbc, hbd, hcd]
  have c17 : #({a,e} : Finset α) = 2 := by
    simp [hae]
  have c18 : #({b,e} : Finset α) = 2 := by
    simp [hbe]
  have c19 : #({a,b,e} : Finset α) = 3 := by
    simp [hab, hae, hbe]
  have c20 : #({c,e} : Finset α) = 2 := by
    simp [hce]
  have c21 : #({a,c,e} : Finset α) = 3 := by
    simp [hac, hae, hce]
  have c22 : #({b,c,e} : Finset α) = 3 := by
    simp [hbc, hbe, hce]
  have c23 : #({a,b,c,e} : Finset α) = 4 := by
    simp [hab, hac, hae, hbc, hbe, hce]
  have c24 : #({d,e} : Finset α) = 2 := by
    simp [hde]
  have c25 : #({a,d,e} : Finset α) = 3 := by
    simp [had, hae, hde]
  have c26 : #({b,d,e} : Finset α) = 3 := by
    simp [hbd, hbe, hde]
  have c27 : #({a,b,d,e} : Finset α) = 4 := by
    simp [hab, had, hae, hbd, hbe, hde]
  have c28 : #({c,d,e} : Finset α) = 3 := by
    simp [hcd, hce, hde]
  have c29 : #({a,c,d,e} : Finset α) = 4 := by
    simp [hac, had, hae, hcd, hce, hde]
  have c30 : #({b,c,d,e} : Finset α) = 4 := by
    simp [hbc, hbd, hbe, hcd, hce, hde]
  have c31 : #({a,b,c,d,e} : Finset α) = 5 := by
    simp [hab, hac, had, hae, hbc, hbd, hbe, hcd, hce, hde]
  have z0 := zero_of_miss hp (∅) (by simp)
  have z2 := zero_of_miss hq ({b}) (by simp [Ne.symm hab, hbd, hbe])
  have z4 := zero_of_miss hq ({c}) (by simp [Ne.symm hac, hcd, hce])
  have z6 := zero_of_miss hq ({b,c}) (by simp [Ne.symm hab, hbd, hbe, Ne.symm hac, hcd, hce])
  have z8 := zero_of_miss hp ({d}) (by simp [Ne.symm had, Ne.symm hbd, Ne.symm hcd])
  have z16 := zero_of_miss hp ({e}) (by simp [Ne.symm hae, Ne.symm hbe, Ne.symm hce])
  have z24 := zero_of_miss hp ({d,e}) (by simp [Ne.symm had, Ne.symm hbd, Ne.symm hcd, Ne.symm hae, Ne.symm hbe, Ne.symm hce])
  norm_num only [c3, c5, c6, c7, c9, c10, c11, c12, c13, c14, c15, c17, c18, c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, c29, c30, c31, card_empty, card_singleton, local_top h, z0, z2, z4, z6, z8, z16, z24]
  have u0 := vunion h.closed ({a}) ({b,d}) ({a,b,d}) (by
    ext x; grind)
  have u1 := vunion h.closed ({a}) ({c,d}) ({a,c,d}) (by
    ext x; grind)
  have u2 := vunion h.closed ({a}) ({b,e}) ({a,b,e}) (by
    ext x; grind)
  have u3 := vunion h.closed ({a}) ({c,e}) ({a,c,e}) (by
    ext x; grind)
  have u4 := vunion h.closed ({a,b}) ({a,c}) ({a,b,c}) (by
    ext x; grind)
  have u5 := vunion h.closed ({a,d}) ({a,e}) ({a,d,e}) (by
    ext x; grind)
  have u6 := vunion h.closed ({a,d}) ({c,e}) ({a,c,d,e}) (by
    ext x; grind)
  have u7 := vunion h.closed ({b,d}) ({c,d}) ({b,c,d}) (by
    ext x; grind)
  have u8 := vunion h.closed ({a,e}) ({b,e}) ({a,b,e}) (by
    ext x; grind)
  rcases vor A ({a}) with b1 | b1
  · linarith only [u4, u6, u7, u8, b1, vnn A ({a,b,d}), vnn A ({a,c,d}), vnn A ({a,b,c,d}), vnn A ({a,c,e}), vnn A ({b,c,e}), vnn A ({a,b,c,e}), vnn A ({a,d,e}), vnn A ({b,d,e}), vnn A ({a,b,d,e}), vnn A ({c,d,e}), vnn A ({a,c,d,e}), vnn A ({b,c,d,e})]
  · linarith only [u0, u1, u2, u3, u4, u5, b1, vnn A ({b,c,d}), vnn A ({a,b,c,d}), vnn A ({b,c,e}), vnn A ({a,b,c,e}), vnn A ({b,d,e}), vnn A ({a,b,d,e}), vnn A ({c,d,e}), vnn A ({a,c,d,e}), vnn A ({b,c,d,e})]

end FranklCover
#print axioms FranklCover.fiveOverlap

/- Exact local row certificates. -/
namespace FranklCover
open Finset UnionClosed
variable {α : Type*} [DecidableEq α] {A : Finset (Finset α)}

set_option maxHeartbeats 2400000 in
lemma sixBoth {a b c d e f : α}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hae : a ≠ e)
    (haf : a ≠ f) (hbc : b ≠ c) (hbd : b ≠ d) (hbe : b ≠ e)
    (hbf : b ≠ f) (hcd : c ≠ d) (hce : c ≠ e) (hcf : c ≠ f)
    (hde : d ≠ e) (hdf : d ≠ f) (hef : e ≠ f)
    (h : Local A {a,b,c,d,e,f})
    (hp : Meet A {a,b,c})
    (hq : Meet A {d,e,f})
    : 0 ≤ gain A 6 1 (0) := by
  rw [h.expand]
  have ma : a ∉ ({b,c,d,e,f} : Finset α) := by simp [hab, hac, had, hae, haf]
  have mb : b ∉ ({c,d,e,f} : Finset α) := by simp [hbc, hbd, hbe, hbf]
  have mc : c ∉ ({d,e,f} : Finset α) := by simp [hcd, hce, hcf]
  have md : d ∉ ({e,f} : Finset α) := by simp [hde, hdf]
  have me : e ∉ ({f} : Finset α) := by simp [hef]
  have sone (g : Finset α → ℤ) : (∑ t ∈ ({f} : Finset α).powerset, g t) = g ∅ + g {f} := by
    simpa using sum_powerset_insert (notMem_empty f) g
  simp only [sum_powerset_insert ma, sum_powerset_insert mb, sum_powerset_insert mc, sum_powerset_insert md, sum_powerset_insert me, sone, insert_empty_eq]
  have c3 : #({a,b} : Finset α) = 2 := by
    simp [hab]
  have c5 : #({a,c} : Finset α) = 2 := by
    simp [hac]
  have c6 : #({b,c} : Finset α) = 2 := by
    simp [hbc]
  have c7 : #({a,b,c} : Finset α) = 3 := by
    simp [hab, hac, hbc]
  have c9 : #({a,d} : Finset α) = 2 := by
    simp [had]
  have c10 : #({b,d} : Finset α) = 2 := by
    simp [hbd]
  have c11 : #({a,b,d} : Finset α) = 3 := by
    simp [hab, had, hbd]
  have c12 : #({c,d} : Finset α) = 2 := by
    simp [hcd]
  have c13 : #({a,c,d} : Finset α) = 3 := by
    simp [hac, had, hcd]
  have c14 : #({b,c,d} : Finset α) = 3 := by
    simp [hbc, hbd, hcd]
  have c15 : #({a,b,c,d} : Finset α) = 4 := by
    simp [hab, hac, had, hbc, hbd, hcd]
  have c17 : #({a,e} : Finset α) = 2 := by
    simp [hae]
  have c18 : #({b,e} : Finset α) = 2 := by
    simp [hbe]
  have c19 : #({a,b,e} : Finset α) = 3 := by
    simp [hab, hae, hbe]
  have c20 : #({c,e} : Finset α) = 2 := by
    simp [hce]
  have c21 : #({a,c,e} : Finset α) = 3 := by
    simp [hac, hae, hce]
  have c22 : #({b,c,e} : Finset α) = 3 := by
    simp [hbc, hbe, hce]
  have c23 : #({a,b,c,e} : Finset α) = 4 := by
    simp [hab, hac, hae, hbc, hbe, hce]
  have c24 : #({d,e} : Finset α) = 2 := by
    simp [hde]
  have c25 : #({a,d,e} : Finset α) = 3 := by
    simp [had, hae, hde]
  have c26 : #({b,d,e} : Finset α) = 3 := by
    simp [hbd, hbe, hde]
  have c27 : #({a,b,d,e} : Finset α) = 4 := by
    simp [hab, had, hae, hbd, hbe, hde]
  have c28 : #({c,d,e} : Finset α) = 3 := by
    simp [hcd, hce, hde]
  have c29 : #({a,c,d,e} : Finset α) = 4 := by
    simp [hac, had, hae, hcd, hce, hde]
  have c30 : #({b,c,d,e} : Finset α) = 4 := by
    simp [hbc, hbd, hbe, hcd, hce, hde]
  have c31 : #({a,b,c,d,e} : Finset α) = 5 := by
    simp [hab, hac, had, hae, hbc, hbd, hbe, hcd, hce, hde]
  have c33 : #({a,f} : Finset α) = 2 := by
    simp [haf]
  have c34 : #({b,f} : Finset α) = 2 := by
    simp [hbf]
  have c35 : #({a,b,f} : Finset α) = 3 := by
    simp [hab, haf, hbf]
  have c36 : #({c,f} : Finset α) = 2 := by
    simp [hcf]
  have c37 : #({a,c,f} : Finset α) = 3 := by
    simp [hac, haf, hcf]
  have c38 : #({b,c,f} : Finset α) = 3 := by
    simp [hbc, hbf, hcf]
  have c39 : #({a,b,c,f} : Finset α) = 4 := by
    simp [hab, hac, haf, hbc, hbf, hcf]
  have c40 : #({d,f} : Finset α) = 2 := by
    simp [hdf]
  have c41 : #({a,d,f} : Finset α) = 3 := by
    simp [had, haf, hdf]
  have c42 : #({b,d,f} : Finset α) = 3 := by
    simp [hbd, hbf, hdf]
  have c43 : #({a,b,d,f} : Finset α) = 4 := by
    simp [hab, had, haf, hbd, hbf, hdf]
  have c44 : #({c,d,f} : Finset α) = 3 := by
    simp [hcd, hcf, hdf]
  have c45 : #({a,c,d,f} : Finset α) = 4 := by
    simp [hac, had, haf, hcd, hcf, hdf]
  have c46 : #({b,c,d,f} : Finset α) = 4 := by
    simp [hbc, hbd, hbf, hcd, hcf, hdf]
  have c47 : #({a,b,c,d,f} : Finset α) = 5 := by
    simp [hab, hac, had, haf, hbc, hbd, hbf, hcd, hcf, hdf]
  have c48 : #({e,f} : Finset α) = 2 := by
    simp [hef]
  have c49 : #({a,e,f} : Finset α) = 3 := by
    simp [hae, haf, hef]
  have c50 : #({b,e,f} : Finset α) = 3 := by
    simp [hbe, hbf, hef]
  have c51 : #({a,b,e,f} : Finset α) = 4 := by
    simp [hab, hae, haf, hbe, hbf, hef]
  have c52 : #({c,e,f} : Finset α) = 3 := by
    simp [hce, hcf, hef]
  have c53 : #({a,c,e,f} : Finset α) = 4 := by
    simp [hac, hae, haf, hce, hcf, hef]
  have c54 : #({b,c,e,f} : Finset α) = 4 := by
    simp [hbc, hbe, hbf, hce, hcf, hef]
  have c55 : #({a,b,c,e,f} : Finset α) = 5 := by
    simp [hab, hac, hae, haf, hbc, hbe, hbf, hce, hcf, hef]
  have c56 : #({d,e,f} : Finset α) = 3 := by
    simp [hde, hdf, hef]
  have c57 : #({a,d,e,f} : Finset α) = 4 := by
    simp [had, hae, haf, hde, hdf, hef]
  have c58 : #({b,d,e,f} : Finset α) = 4 := by
    simp [hbd, hbe, hbf, hde, hdf, hef]
  have c59 : #({a,b,d,e,f} : Finset α) = 5 := by
    simp [hab, had, hae, haf, hbd, hbe, hbf, hde, hdf, hef]
  have c60 : #({c,d,e,f} : Finset α) = 4 := by
    simp [hcd, hce, hcf, hde, hdf, hef]
  have c61 : #({a,c,d,e,f} : Finset α) = 5 := by
    simp [hac, had, hae, haf, hcd, hce, hcf, hde, hdf, hef]
  have c62 : #({b,c,d,e,f} : Finset α) = 5 := by
    simp [hbc, hbd, hbe, hbf, hcd, hce, hcf, hde, hdf, hef]
  have c63 : #({a,b,c,d,e,f} : Finset α) = 6 := by
    simp [hab, hac, had, hae, haf, hbc, hbd, hbe, hbf, hcd, hce, hcf, hde, hdf, hef]
  have z0 := zero_of_miss hp (∅) (by simp)
  have z1 := zero_of_miss hq ({a}) (by simp [had, hae, haf])
  have z2 := zero_of_miss hq ({b}) (by simp [hbd, hbe, hbf])
  have z3 := zero_of_miss hq ({a,b}) (by simp [had, hae, haf, hbd, hbe, hbf])
  have z4 := zero_of_miss hq ({c}) (by simp [hcd, hce, hcf])
  have z5 := zero_of_miss hq ({a,c}) (by simp [had, hae, haf, hcd, hce, hcf])
  have z6 := zero_of_miss hq ({b,c}) (by simp [hbd, hbe, hbf, hcd, hce, hcf])
  have z8 := zero_of_miss hp ({d}) (by simp [Ne.symm had, Ne.symm hbd, Ne.symm hcd])
  have z16 := zero_of_miss hp ({e}) (by simp [Ne.symm hae, Ne.symm hbe, Ne.symm hce])
  have z24 := zero_of_miss hp ({d,e}) (by simp [Ne.symm had, Ne.symm hbd, Ne.symm hcd, Ne.symm hae, Ne.symm hbe, Ne.symm hce])
  have z32 := zero_of_miss hp ({f}) (by simp [Ne.symm haf, Ne.symm hbf, Ne.symm hcf])
  have z40 := zero_of_miss hp ({d,f}) (by simp [Ne.symm had, Ne.symm hbd, Ne.symm hcd, Ne.symm haf, Ne.symm hbf, Ne.symm hcf])
  have z48 := zero_of_miss hp ({e,f}) (by simp [Ne.symm hae, Ne.symm hbe, Ne.symm hce, Ne.symm haf, Ne.symm hbf, Ne.symm hcf])
  norm_num only [c3, c5, c6, c7, c9, c10, c11, c12, c13, c14, c15, c17, c18, c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, c29, c30, c31, c33, c34, c35, c36, c37, c38, c39, c40, c41, c42, c43, c44, c45, c46, c47, c48, c49, c50, c51, c52, c53, c54, c55, c56, c57, c58, c59, c60, c61, c62, c63, card_empty, card_singleton, local_top h, z0, z1, z2, z3, z4, z5, z6, z8, z16, z24, z32, z40, z48]
  have u0 := vunion h.closed ({a,d}) ({b,c,d}) ({a,b,c,d}) (by
    ext x; grind)
  have u1 := vunion h.closed ({a,d}) ({a,e}) ({a,d,e}) (by
    ext x; grind)
  have u2 := vunion h.closed ({a,d}) ({b,e}) ({a,b,d,e}) (by
    ext x; grind)
  have u3 := vunion h.closed ({a,d}) ({c,e}) ({a,c,d,e}) (by
    ext x; grind)
  have u4 := vunion h.closed ({a,d}) ({b,f}) ({a,b,d,f}) (by
    ext x; grind)
  have u5 := vunion h.closed ({a,d}) ({c,f}) ({a,c,d,f}) (by
    ext x; grind)
  have u6 := vunion h.closed ({b,d}) ({c,d}) ({b,c,d}) (by
    ext x; grind)
  have u7 := vunion h.closed ({b,d}) ({a,e}) ({a,b,d,e}) (by
    ext x; grind)
  have u8 := vunion h.closed ({b,d}) ({c,e}) ({b,c,d,e}) (by
    ext x; grind)
  have u9 := vunion h.closed ({b,d}) ({c,f}) ({b,c,d,f}) (by
    ext x; grind)
  have u10 := vunion h.closed ({b,d}) ({b,e,f}) ({b,d,e,f}) (by
    ext x; grind)
  have u11 := vunion h.closed ({c,d}) ({a,e}) ({a,c,d,e}) (by
    ext x; grind)
  have u12 := vunion h.closed ({c,d}) ({b,e}) ({b,c,d,e}) (by
    ext x; grind)
  have u13 := vunion h.closed ({c,d}) ({a,f}) ({a,c,d,f}) (by
    ext x; grind)
  have u14 := vunion h.closed ({c,d}) ({b,f}) ({b,c,d,f}) (by
    ext x; grind)
  have u15 := vunion h.closed ({c,d}) ({c,f}) ({c,d,f}) (by
    ext x; grind)
  have u16 := vunion h.closed ({a,e}) ({c,f}) ({a,c,e,f}) (by
    ext x; grind)
  have u17 := vunion h.closed ({b,e}) ({a,f}) ({a,b,e,f}) (by
    ext x; grind)
  have u18 := vunion h.closed ({b,e}) ({b,f}) ({b,e,f}) (by
    ext x; grind)
  have u19 := vunion h.closed ({c,e}) ({b,f}) ({b,c,e,f}) (by
    ext x; grind)
  have u20 := vunion h.closed ({c,e}) ({c,d,f}) ({c,d,e,f}) (by
    ext x; grind)
  have u21 := vunion h.closed ({a,d,e}) ({a,f}) ({a,d,e,f}) (by
    ext x; grind)
  rcases vor A ({a,d}) with b9 | b9
  · rcases vor A ({b,d}) with b10 | b10
    · rcases vor A ({c,d}) with b12 | b12
      · linarith only [u16, u17, u19, b9, b10, b12, vnn A ({a,b,c,d}), vnn A ({a,b,c,e}), vnn A ({a,b,d,e}), vnn A ({a,c,d,e}), vnn A ({b,c,d,e}), vnn A ({a,b,c,d,e}), vnn A ({a,b,c,f}), vnn A ({a,b,d,f}), vnn A ({a,c,d,f}), vnn A ({b,c,d,f}), vnn A ({a,b,c,d,f}), vnn A ({a,b,c,e,f}), vnn A ({a,d,e,f}), vnn A ({b,d,e,f}), vnn A ({a,b,d,e,f}), vnn A ({c,d,e,f}), vnn A ({a,c,d,e,f}), vnn A ({b,c,d,e,f})]
      · linarith only [u11, u12, u13, u14, u15, u20, b9, b10, b12, vnn A ({a,b,c,d}), vnn A ({a,b,c,e}), vnn A ({a,b,d,e}), vnn A ({a,b,c,d,e}), vnn A ({a,b,c,f}), vnn A ({a,b,d,f}), vnn A ({a,b,c,d,f}), vnn A ({a,b,e,f}), vnn A ({a,c,e,f}), vnn A ({b,c,e,f}), vnn A ({a,b,c,e,f}), vnn A ({a,d,e,f}), vnn A ({b,d,e,f}), vnn A ({a,b,d,e,f}), vnn A ({a,c,d,e,f}), vnn A ({b,c,d,e,f})]
    · linarith only [u7, u8, u9, u10, u13, u18, b9, b10, vnn A ({a,b,c,d}), vnn A ({a,b,c,e}), vnn A ({a,c,d,e}), vnn A ({a,b,c,d,e}), vnn A ({a,b,c,f}), vnn A ({a,b,d,f}), vnn A ({a,b,c,d,f}), vnn A ({a,b,e,f}), vnn A ({a,c,e,f}), vnn A ({b,c,e,f}), vnn A ({a,b,c,e,f}), vnn A ({a,d,e,f}), vnn A ({a,b,d,e,f}), vnn A ({c,d,e,f}), vnn A ({a,c,d,e,f}), vnn A ({b,c,d,e,f})]
  · linarith only [u0, u1, u2, u3, u4, u5, u6, u21, b9, vnn A ({a,b,c,e}), vnn A ({b,c,d,e}), vnn A ({a,b,c,d,e}), vnn A ({a,b,c,f}), vnn A ({b,c,d,f}), vnn A ({a,b,c,d,f}), vnn A ({a,b,e,f}), vnn A ({a,c,e,f}), vnn A ({b,c,e,f}), vnn A ({a,b,c,e,f}), vnn A ({b,d,e,f}), vnn A ({a,b,d,e,f}), vnn A ({c,d,e,f}), vnn A ({a,c,d,e,f}), vnn A ({b,c,d,e,f})]

end FranklCover
#print axioms FranklCover.sixBoth

/-
# Lifting a local score to Frankl's bound

Split the rows by their trace outside a selected minimal row R.
Every nonempty outside trace must pass the corresponding certificate.
The empty outside trace costs at most twice the external weight.
-/
namespace FranklCover
open Finset UnionClosed

variable {α : Type*} [DecidableEq α] {F A : Finset (Finset α)}
  {R S P Y : Finset α}

def Rare (F : Finset (Finset α)) := ∀ i : α, 2 * #{X ∈ F | i ∈ X} < #F

def Hits (F : Finset (Finset α)) (P : Finset α) :=
  ∀ X ∈ F, X.Nonempty → ∃ i ∈ X, i ∈ P

structure Atom (F : Finset (Finset α)) (R : Finset α) : Prop where
  mem : R ∈ F
  ne : R.Nonempty
  minimal : ∀ X ∈ F, X.Nonempty → X ⊆ R → X = R

def weight (S X : Finset α) : ℤ := 2 * (#(X ∩ S) : ℤ) - #S

lemma weight_bound (hr : Rare F) (S : Finset α) :
    (∑ X ∈ F, weight S X) ≤ -(#S : ℤ) := by
  have he (X : Finset α) :
      weight S X = ∑ i ∈ S, (2 * (if i ∈ X then (1:ℤ) else 0) - 1) := by
    simp [weight,sum_sub_distrib,inter_comm,mul_comm]
  simp_rw [he]
  rw [sum_comm]
  calc
    _ ≤ ∑ _i ∈ S, (-1:ℤ) := by
      apply sum_le_sum
      intro i _
      have hi := hr i
      simp only [sum_sub_distrib,← mul_sum,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
      omega
    _ = _ := by simp

def cuts (F : Finset (Finset α)) (R : Finset α) := F.image (· \ R)
def slot (F : Finset (Finset α)) (R Y : Finset α) := F.filter (fun X => X \ R = Y)
def pieces (F : Finset (Finset α)) (R Y : Finset α) :=
  (slot F R Y).image (· ∩ R)

lemma pieces_local (uc : IsUnionClosed F) (h : Atom F R) (hy : Y ∈ cuts F R) :
    Local (pieces F R Y) R := by
  constructor
  · intro s hs t ht
    obtain ⟨X,hX,rfl⟩ := mem_image.mp hs
    obtain ⟨Z,hZ,rfl⟩ := mem_image.mp ht
    obtain ⟨hX,hx⟩ := mem_filter.mp hX
    obtain ⟨hZ,hz⟩ := mem_filter.mp hZ
    refine mem_image.mpr ⟨X ∪ Z,mem_filter.mpr ⟨uc X hX Z hZ,?_⟩,union_inter_distrib_right _ _ _⟩
    rw [union_sdiff_distrib,hx,hz,union_idempotent]
  · intro s hs
    obtain ⟨_,_,rfl⟩ := mem_image.mp hs
    exact inter_subset_right
  obtain ⟨X,hX,rfl⟩ := mem_image.mp hy
  refine mem_image.mpr ⟨X ∪ R,mem_filter.mpr ⟨uc X hX R h.mem,union_sdiff_right _ _⟩,?_⟩
  exact inter_eq_right.mpr subset_union_right

lemma pieces_meet (hh : Hits F P) (hn : Y.Nonempty) (hs : ∀ i ∈ P, i ∉ Y)
    {T : Finset α} (ht : ∀ i ∈ P, i ∈ R → i ∈ T) : Meet (pieces F R Y) T := by
  intro s h
  obtain ⟨X,hX,rfl⟩ := mem_image.mp h
  obtain ⟨hf,rfl⟩ := mem_filter.mp hX
  obtain ⟨j,hj⟩ := hn
  obtain ⟨i,hi,hp⟩ := hh X hf ⟨j,(mem_sdiff.mp hj).1⟩
  have hr : i ∈ R := by
    by_contra he
    exact hs i hp (mem_sdiff.mpr ⟨hi,he⟩)
  exact ⟨i,mem_inter.mpr ⟨hi,hr⟩,ht i hp hr⟩

lemma cuts_disjoint (hy : Y ∈ cuts F R) : Disjoint R Y := by
  obtain ⟨X,_,rfl⟩ := mem_image.mp hy
  exact disjoint_sdiff_self_right

lemma transfer (F : Finset (Finset α)) (hd : Disjoint R S) (c d : ℤ) :
    ∑ X ∈ F, (c * weight R X + d * weight S X) =
      ∑ Y ∈ cuts F R, gain (pieces F R Y) (#R : ℤ) c (d * weight S Y) := by
  have hm (X : Finset α) (hx : X ∈ F) : X \ R ∈ cuts F R := mem_image_of_mem _ hx
  rw [← sum_fiberwise_of_maps_to hm]
  apply sum_congr rfl
  intro Y _
  rw [gain,pieces,sum_image]
  · apply sum_congr rfl
    intro X hx
    have he : X ∩ S = Y ∩ S := by
      have hy := (mem_filter.mp hx).2
      rw [← hy]
      ext i
      simp only [mem_inter,mem_sdiff]
      exact ⟨fun h => ⟨⟨h.1,fun hr => disjoint_left.mp hd hr h.2⟩,h.2⟩,
        fun h => ⟨h.1.1,h.2⟩⟩
    simp only [weight,he]
  intro X hx Z hz he
  have hX := (mem_filter.mp hx).2
  change X ∩ R = Z ∩ R at he
  have hZ := (mem_filter.mp hz).2
  calc
    X = X \ R ∪ X ∩ R := (sdiff_union_inter _ _).symm
    _ = Z \ R ∪ Z ∩ R := by rw [hX,hZ,he]
    _ = Z := sdiff_union_inter _ _

lemma empty_slot (h : Atom F R) :
    pieces F R ∅ = {R} ∨ pieces F R ∅ = {∅,R} := by
  have ht : R ∈ pieces F R ∅ := mem_image.mpr
    ⟨R,mem_filter.mpr ⟨h.mem,by simp⟩,inter_self _⟩
  have he (s : Finset α) (hs : s ∈ pieces F R ∅) : s = ∅ ∨ s = R := by
    obtain ⟨X,hX,rfl⟩ := mem_image.mp hs
    obtain ⟨hX,hx⟩ := mem_filter.mp hX
    have hu := sdiff_eq_empty_iff_subset.mp hx
    rw [inter_eq_left.mpr hu]
    exact or_iff_not_imp_left.mpr fun hn => h.minimal X hX (nonempty_iff_ne_empty.mpr hn) hu
  by_cases hn : ∅ ∈ pieces F R ∅
  · right
    ext s
    rw [mem_insert,mem_singleton]
    exact ⟨he s,fun e => e.elim (fun e => e.symm ▸ hn) (fun e => e.symm ▸ ht)⟩
  left
  ext s
  rw [mem_singleton]
  exact ⟨fun hs => (he s hs).resolve_left (fun e => hn (e ▸ hs)),fun e => e.symm ▸ ht⟩

lemma empty_lower (h : Atom F R) (S : Finset α) {c d : ℤ} (hc : 0 ≤ c) (hd : 0 ≤ d) :
    -(2*d*#S) ≤ gain (pieces F R ∅) (#R : ℤ) c (d * weight S ∅) := by
  have he : (∅ : Finset α) ≠ R := h.ne.ne_empty.symm
  rcases empty_slot h with hs | hs
  · rw [hs,gain,sum_singleton]
    simp only [weight,empty_inter,card_empty,Nat.cast_zero]
    nlinarith [mul_nonneg hc (Int.natCast_nonneg #R),mul_nonneg hd (Int.natCast_nonneg #S)]
  rw [hs,gain,sum_insert (show ∅ ∉ ({R} : Finset (Finset α)) by simp [he]),sum_singleton]
  simp only [weight,empty_inter,card_empty,Nat.cast_zero]
  exact le_of_eq (by ring)

theorem via_fibers (h : Atom F R) (hr : Rare F) (hd : Disjoint R S)
    {c d : ℤ} (hc : 0 ≤ c) (hd' : 0 ≤ d) (hgt : d * #S < c * #R)
    (hl : ∀ Y ∈ cuts F R, Y.Nonempty →
      0 ≤ gain (pieces F R Y) (#R : ℤ) c (d * weight S Y)) : False := by
  have ht : ∅ ∈ cuts F R := mem_image.mpr ⟨R,h.mem,by simp⟩
  have hu := transfer F hd c d
  rw [sum_add_distrib,← mul_sum,← mul_sum] at hu
  have h₁ := mul_le_mul_of_nonneg_left (weight_bound hr R) hc
  have h₂ := mul_le_mul_of_nonneg_left (weight_bound hr S) hd'
  have hw : 0 ≤ ∑ Y ∈ (cuts F R).erase ∅, gain (pieces F R Y) (#R : ℤ) c (d * weight S Y) :=
    sum_nonneg fun Y hy => hl Y (mem_erase.mp hy).2 (nonempty_iff_ne_empty.mpr (mem_erase.mp hy).1)
  have hb := empty_lower h S hc hd'
  rw [← add_sum_erase _ _ ht] at hu
  linarith

end FranklCover
#print axioms FranklCover.transfer
#print axioms FranklCover.via_fibers

/-
# Coordinate-free forms of the local certificates
-/
namespace FranklCover
open Finset UnionClosed

variable {α : Type*} [DecidableEq α] {F A : Finset (Finset α)}
  {R S P Q Y : Finset α}

omit [DecidableEq α] in
lemma gain_double {A : Finset (Finset α)} (n c d : ℤ) :
    gain A n (2*c) (2*d) = 2 * gain A n c d := by
  rw [gain,gain,mul_sum]
  exact sum_congr rfl (fun _ _ => by ring)

lemma local_three (h : Local A R) (hr : #R = 3) :
    0 ≤ gain A 3 3 1 ∧ (Meet A R → 0 ≤ gain A 3 3 (-1)) := by
  obtain ⟨a,b,c,hab,hac,hbc,rfl⟩ := card_eq_three.mp hr
  exact ⟨threeAll hab hac hbc h,threeMeet hab hac hbc h⟩

lemma local_four (h : Local A R) (hr : #R = 4) :
    0 ≤ gain A 4 2 2 := by
  obtain ⟨a,b,c,d,hab,hac,had,hbc,hbd,hcd,rfl⟩ := card_eq_four.mp hr
  have he := gain_double (A:=A) 4 1 1
  norm_num at he
  rw [he]
  exact mul_nonneg (by decide) (fourAll hab hac had hbc hbd hcd h)

lemma local_four_meet (h : Local A R) (hr : #R = 4) (hp : #P = 3) (hs : P ⊆ R)
    (hm : Meet A P) : 0 ≤ gain A 4 1 0 := by
  obtain ⟨d,hd⟩ := card_eq_one.mp (show #(R \ P) = 1 by rw [card_sdiff_of_subset hs,hr,hp])
  have he : P ∪ {d} = R := by rw [← hd,union_sdiff_of_subset hs]
  have hn : d ∉ P := (mem_sdiff.mp (hd.symm ▸ mem_singleton_self d : d ∈ R \ P)).2
  obtain ⟨a,b,c,hab,hac,hbc,rfl⟩ := card_eq_three.mp hp
  rw [← he] at h
  simp only [insert_union,singleton_union] at h
  exact fourMeet hab hac (by grind) hbc (by grind) (by grind) h hm

lemma local_four_one (h : Local A R) (hr : #R = 4) (hp : #P = 2) (hs : P ⊆ R)
    (hm : Meet A P) : 0 ≤ gain A 4 2 0 := by
  obtain ⟨Q,hq,hQ,hc⟩ := exists_subsuperset_card_eq hs (show #P ≤ 3 by omega)
    (show 3 ≤ #R by omega)
  have hm' : Meet A Q := by
    intro s hh
    obtain ⟨i,hi,hp⟩ := hm s hh
    exact ⟨i,hi,hq hp⟩
  have he := gain_double (A:=A) 4 1 0
  norm_num at he
  rw [he]
  exact mul_nonneg (by decide) (local_four_meet h hr hc hQ hm')

lemma local_four_both (h : Local A (P ∪ Q)) (hd : Disjoint P Q)
    (hp : #P = 2) (hq : #Q = 2) (hm : Meet A P) (hn : Meet A Q) :
    0 ≤ gain A 4 2 (-2) := by
  obtain ⟨a,b,hab,rfl⟩ := card_eq_two.mp hp
  obtain ⟨c,d,hcd,rfl⟩ := card_eq_two.mp hq
  simp only [insert_union,singleton_union] at h
  have he := gain_double (A:=A) 4 1 (-1)
  norm_num at he
  rw [he]
  simp at hd
  exact mul_nonneg (by decide)
    (fourBoth hab (by grind) (by grind) (by grind) (by grind) hcd h hm hn)

lemma local_five (h : Local A (P ∪ Q)) (hd : Disjoint P Q) (hp : #P = 2) (hq : #Q = 3)
    (hm : Meet A Q) : 0 ≤ gain A 5 4 3 ∧ (Meet A P → 0 ≤ gain A 5 4 (-3)) := by
  obtain ⟨a,b,hab,rfl⟩ := card_eq_two.mp hp
  obtain ⟨c,d,e,hcd,hce,hde,rfl⟩ := card_eq_three.mp hq
  simp only [insert_union,singleton_union] at h
  simp at hd
  have hac : a ≠ c := by grind
  have had : a ≠ d := by grind
  have hae : a ≠ e := by grind
  have hbc : b ≠ c := by grind
  have hbd : b ≠ d := by grind
  have hbe : b ≠ e := by grind
  exact ⟨fiveOne hab hac had hae hbc hbd hbe hcd hce hde h hm,
         fiveBoth hab hac had hae hbc hbd hbe hcd hce hde h hm⟩

lemma local_six (h : Local A (P ∪ Q)) (hd : Disjoint P Q) (hp : #P = 3) (hq : #Q = 3)
    (hm : Meet A P) (hn : Meet A Q) : 0 ≤ gain A 6 1 0 := by
  obtain ⟨a,b,c,hab,hac,hbc,rfl⟩ := card_eq_three.mp hp
  obtain ⟨d,e,f,hde,hdf,hef,rfl⟩ := card_eq_three.mp hq
  simp only [insert_union,singleton_union] at h
  simp at hd
  exact sixBoth hab hac (by grind) (by grind) (by grind)
    hbc (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) hde hdf hef h hm hn

end FranklCover
#print axioms FranklCover.local_four_both
#print axioms FranklCover.local_five
#print axioms FranklCover.local_six

/-
# Applying the certificates to a minimal row

Each point of an external marker set is fixed within a slot.
When a marker is absent, the associated part of a transversal
must be met by the projection on the selected row.
-/
namespace FranklCover
open Finset UnionClosed

variable {α : Type*} [DecidableEq α] {F A : Finset (Finset α)}
  {R S P Q Y : Finset α}

omit [DecidableEq α] in
lemma gain_mono {n c d e : ℤ} (hle : d ≤ e) : gain A n c d ≤ gain A n c e :=
  sum_le_sum (fun _ _ => add_le_add_right hle _)

lemma meet_inner (hp : Hits F P) (hy : Y ∈ cuts F R) (hn : Y.Nonempty)
    (he : Disjoint (P \ R) Y) : Meet (pieces F R Y) (P ∩ R) := by
  refine pieces_meet hp hn ?_ (fun _ hi hr => mem_inter.mpr ⟨hi,hr⟩)
  intro i hi hiY
  by_cases hr : i ∈ R
  · exact disjoint_left.mp (cuts_disjoint hy) hr hiY
  exact disjoint_left.mp he (mem_sdiff.mpr ⟨hi,hr⟩) hiY

lemma meet_inside (hp : Hits F P) (hy : Y ∈ cuts F R) (hn : Y.Nonempty)
    (he : P ⊆ R) : Meet (pieces F R Y) P :=
  pieces_meet hp hn (fun _ hi => disjoint_left.mp (cuts_disjoint hy) (he hi))
    (fun _ hi _ => hi)

lemma no_external (h : Atom F R) (hr : Rare F)
    (hl : ∀ Y ∈ cuts F R, Y.Nonempty → 0 ≤ gain (pieces F R Y) (#R : ℤ) 1 0) :
    False := by
  have hpos : (0:ℤ) < #R := by exact_mod_cast card_pos.mpr h.ne
  refine via_fibers (S:=∅) (c:=1) (d:=0) h hr (by simp) (by decide) (by decide)
    (by simpa using hpos) ?_
  intro Y hy hn
  simpa using hl Y hy hn

lemma short (h : Atom F R) (uc : IsUnionClosed F) (hr : Rare F) (hk : #R ≤ 2) :
    False := by
  apply no_external h hr
  intro Y hy _
  have hh := pieces_local uc h hy
  have hpos := card_pos.mpr h.ne
  by_cases he : #R = 1
  · obtain ⟨a,rfl⟩ := card_eq_one.mp he
    rw [hh.expand]
    have hs (f : Finset α → ℤ) : (∑ t ∈ ({a} : Finset α).powerset, f t) = f ∅ + f {a} := by
      simpa using sum_powerset_insert (notMem_empty a) f
    rw [hs]
    norm_num [local_top hh]
    linarith only [vle (pieces F {a} Y) ∅]
  obtain ⟨a,b,hab,rfl⟩ := card_eq_two.mp (show #R = 2 by omega)
  rw [hh.expand]
  have ha : a ∉ ({b} : Finset α) := by simp [hab]
  have hs (f : Finset α → ℤ) : (∑ t ∈ ({b} : Finset α).powerset, f t) = f ∅ + f {b} := by
    simpa using sum_powerset_insert (notMem_empty b) f
  simp only [sum_powerset_insert ha,hs,insert_empty_eq]
  norm_num [hab,local_top hh]
  linarith only [vle (pieces F {a,b} Y) ∅]

lemma three (h : Atom F R) (uc : IsUnionClosed F) (hr : Rare F)
    (hk : #R = 3) (hp : Hits F P) (hs : #(P \ R) ≤ 1) : False := by
  refine via_fibers (S:=P \ R) (c:=3) (d:=1) h hr disjoint_sdiff_self_right
    (by decide) (by decide) (by omega) ?_
  intro Y hy hn
  have hh := local_three (pieces_local uc h hy) hk
  rw [hk]
  norm_num only [Nat.cast_ofNat,one_mul]
  by_cases hd : Disjoint (P \ R) Y
  · have hm : Meet (pieces F R Y) R := by
      intro s hu
      obtain ⟨i,hi,hi'⟩ := meet_inner hp hy hn hd s hu
      exact ⟨i,hi,(mem_inter.mp hi').2⟩
    exact (hh.2 hm).trans (gain_mono (by unfold weight; omega))
  have hpos : 0 < #(Y ∩ (P \ R)) := card_pos.mpr (not_disjoint_iff_nonempty_inter.mp
    (fun hp => hd hp.symm))
  exact hh.1.trans (gain_mono (by unfold weight; omega))

lemma four_triple (h : Atom F R) (uc : IsUnionClosed F) (hr : Rare F)
    (hk : #R = 4) (hp : Hits F P) (hs : P ⊆ R) (hP : #P = 3) : False := by
  apply no_external h hr
  intro Y hy hn
  simpa only [hk,Nat.cast_ofNat] using
    local_four_meet (pieces_local uc h hy) hk hP hs (meet_inside hp hy hn hs)

lemma four_pairs (h : Atom F R) (uc : IsUnionClosed F) (hr : Rare F)
    (hk : #R = 4) (hp : Hits F P) (hq : Hits F Q)
    (hP : #(P ∩ R) = 2) (hQ : #(Q ∩ R) = 2)
    (hp' : #(P \ R) = 1) (hq' : #(Q \ R) = 1)
    (hs : (P ∩ R) ∪ (Q ∩ R) = R) (hd : Disjoint (P ∩ R) (Q ∩ R)) : False := by
  obtain ⟨x,hx⟩ := card_eq_one.mp hp'
  obtain ⟨y,hy⟩ := card_eq_one.mp hq'
  let S := ({x,y} : Finset α)
  let d : ℤ := if x = y then 2 else 1
  have hxs : x ∉ R := (mem_sdiff.mp (hx.symm ▸ mem_singleton_self x : x ∈ P \ R)).2
  have hys : y ∉ R := (mem_sdiff.mp (hy.symm ▸ mem_singleton_self y : y ∈ Q \ R)).2
  have hl : Disjoint R S := by simp [S,hxs,hys]
  have he : d * #S = 2 := by by_cases e : x = y <;> simp [S,d,e]
  refine via_fibers (c:=2) (d:=d) h hr hl (by decide)
    (by unfold d; split <;> decide) (by omega) ?_
  intro Y hY hn
  have l := pieces_local uc h hY
  have lu : Local (pieces F R Y) ((P ∩ R) ∪ (Q ∩ R)) := by rwa [hs]
  have h₁ (h : x ∉ Y) : Meet (pieces F R Y) (P ∩ R) := meet_inner hp hY hn (by simp [hx,h])
  have h₂ (h : y ∉ Y) : Meet (pieces F R Y) (Q ∩ R) := meet_inner hq hY hn (by simp [hy,h])
  rw [hk]
  norm_num only [Nat.cast_ofNat]
  by_cases ex : x ∈ Y
  · by_cases ey : y ∈ Y
    · have hj : Y ∩ S = S := inter_eq_right.mpr (insert_subset ex (singleton_subset_iff.mpr ey))
      have hu : d * weight S Y = 2 := by unfold weight; rw [hj]; linarith
      rw [hu]
      exact local_four l hk
    have hne : x ≠ y := fun e => ey (e ▸ ex)
    have hu : d * weight S Y = 0 := by
      simp [S,d,weight,hne,inter_insert_of_mem ex,inter_singleton_of_notMem ey]
    rw [hu]
    exact local_four_one l hk hQ inter_subset_right (h₂ ey)
  by_cases ey : y ∈ Y
  · have hne : x ≠ y := fun e => ex (e.symm ▸ ey)
    have hu : d * weight S Y = 0 := by
      simp [S,d,weight,hne,inter_insert_of_notMem ex,inter_singleton_of_mem ey]
    rw [hu]
    exact local_four_one l hk hP inter_subset_right (h₁ ex)
  have hj : Y ∩ S = ∅ := by simp [S,inter_insert_of_notMem ex,inter_singleton_of_notMem ey]
  have hu : d * weight S Y = -2 := by
    unfold weight
    rw [hj,card_empty,Nat.cast_zero]
    linarith
  rw [hu]
  exact local_four_both lu hd hP hQ (h₁ ex) (h₂ ey)

end FranklCover
#print axioms FranklCover.three
#print axioms FranklCover.four_pairs

/-
# Rows of size five and six
-/
namespace FranklCover
open Finset UnionClosed

variable {α : Type*} [DecidableEq α] {F A : Finset (Finset α)}
  {R S P Q Y : Finset α}

lemma five (h : Atom F R) (uc : IsUnionClosed F) (hr : Rare F)
    (hk : #R = 5) (hp : Hits F P) (hq : Hits F Q)
    (hP : #(P ∩ R) = 2) (hQ : #Q = 3) (hQ' : Q ⊆ R)
    (hp' : #(P \ R) = 1)
    (hs : (P ∩ R) ∪ Q = R) (hd : Disjoint (P ∩ R) Q) : False := by
  refine via_fibers (S:=P \ R) (c:=4) (d:=3) h hr disjoint_sdiff_self_right
    (by decide) (by decide) (by omega) ?_
  intro Y hy hn
  have lu : Local (pieces F R Y) ((P ∩ R) ∪ Q) := by
    rw [hs]
    exact pieces_local uc h hy
  have hh := local_five lu hd hP hQ (meet_inside hq hy hn hQ')
  rw [hk]
  norm_num only [Nat.cast_ofNat]
  by_cases he : Disjoint (P \ R) Y
  · exact (hh.2 (meet_inner hp hy hn he)).trans (gain_mono (by unfold weight; omega))
  have hpos : 0 < #(Y ∩ (P \ R)) := card_pos.mpr (not_disjoint_iff_nonempty_inter.mp
    (fun ht => he ht.symm))
  exact hh.1.trans (gain_mono (by unfold weight; omega))

lemma local_overlap (h : Local A (P ∪ Q)) (hp : #P = 3) (hq : #Q = 3)
    (ho : #(P ∩ Q) = 1) (hm : Meet A P) (hn : Meet A Q) :
    0 ≤ gain A 5 1 0 := by
  obtain ⟨a,ha⟩ := card_eq_one.mp ho
  have hpa : a ∈ P := (mem_inter.mp (ha.symm ▸ mem_singleton_self a : a ∈ P ∩ Q)).1
  have hqa : a ∈ Q := (mem_inter.mp (ha.symm ▸ mem_singleton_self a : a ∈ P ∩ Q)).2
  obtain ⟨b,c,hbc,he⟩ := card_eq_two.mp (show #(P.erase a) = 2 by
    rw [card_erase_of_mem hpa,hp])
  obtain ⟨d,e,hde,hf⟩ := card_eq_two.mp (show #(Q.erase a) = 2 by
    rw [card_erase_of_mem hqa,hq])
  have hP : P = {a,b,c} := by rw [← he,insert_erase hpa]
  have hQ : Q = {a,d,e} := by rw [← hf,insert_erase hqa]
  have hb : b ∈ P.erase a := by simp [he]
  have hc : c ∈ P.erase a := by simp [he]
  have hd : d ∈ Q.erase a := by simp [hf]
  have hi : e ∈ Q.erase a := by simp [hf]
  have hne (x y : α) (hx : x ∈ P.erase a) (hy : y ∈ Q.erase a) : x ≠ y := by
    intro hxy
    have he' : x ∈ P ∩ Q := mem_inter.mpr ⟨(mem_erase.mp hx).2,hxy.symm ▸ (mem_erase.mp hy).2⟩
    rw [ha,mem_singleton] at he'
    exact (mem_erase.mp hx).1 he'
  have hh : P ∪ Q = {a,b,c,d,e} := by rw [hP,hQ]; ext x; grind
  rw [hh] at h
  rw [hP] at hm
  rw [hQ] at hn
  exact fiveOverlap (mem_erase.mp hb).1.symm (mem_erase.mp hc).1.symm
    (mem_erase.mp hd).1.symm (mem_erase.mp hi).1.symm hbc (hne _ _ hb hd)
    (hne _ _ hb hi) (hne _ _ hc hd) (hne _ _ hc hi) hde h hm hn

lemma five_overlap (h : Atom F R) (uc : IsUnionClosed F) (hr : Rare F)
    (hk : #R = 5) (hp : Hits F P) (hq : Hits F Q)
    (hP : #P = 3) (hQ : #Q = 3) (hs : P ∪ Q = R) : False := by
  have ho := card_union_add_card_inter P Q
  rw [hs] at ho
  apply no_external h hr
  intro Y hy hn
  have hu : Local (pieces F R Y) (P ∪ Q) := by
    rw [hs]
    exact pieces_local uc h hy
  rw [hk]
  norm_num only [Nat.cast_ofNat]
  exact local_overlap hu hP hQ (by omega)
    (meet_inside hp hy hn (hs ▸ subset_union_left))
    (meet_inside hq hy hn (hs ▸ subset_union_right))

lemma six (h : Atom F R) (uc : IsUnionClosed F) (hr : Rare F)
    (hk : #R = 6) (hp : Hits F P) (hq : Hits F Q)
    (hP : #P = 3) (hQ : #Q = 3) (hs : P ∪ Q = R) : False := by
  have ho := card_union_add_card_inter P Q
  rw [hs] at ho
  have hd : Disjoint P Q := disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (by omega))
  apply no_external h hr
  intro Y hy hn
  have hu : Local (pieces F R Y) (P ∪ Q) := by
    rw [hs]
    exact pieces_local uc h hy
  rw [hk]
  norm_num only [Nat.cast_ofNat]
  exact local_six hu hd hP hQ
    (meet_inside hp hy hn (hs ▸ subset_union_left))
    (meet_inside hq hy hn (hs ▸ subset_union_right))

end FranklCover
#print axioms FranklCover.five
#print axioms FranklCover.five_overlap
#print axioms FranklCover.six

/-
# Two covers of size at most three

If a nonempty row lies inside their union, Frankl's conclusion follows.
No breadth or dimension bound is needed.
-/
namespace FranklCover
open Finset UnionClosed

variable {α : Type*} [DecidableEq α] {F : Finset (Finset α)}
  {R S P Q : Finset α}

lemma atom_exists (h : S ∈ F) (hn : S.Nonempty) :
    ∃ R ⊆ S, Atom F R := by
  let A := F.filter (fun X => X.Nonempty ∧ X ⊆ S)
  obtain ⟨R,hr,hm⟩ := exists_min_image A card
    ⟨S,mem_filter.mpr ⟨h,hn,Subset.rfl⟩⟩
  obtain ⟨hf,hr,hs⟩ := mem_filter.mp hr
  refine ⟨R,hs,hf,hr,?_⟩
  intro X hx hn hu
  exact eq_of_subset_of_card_le hu (hm X
    (mem_filter.mpr ⟨hx,hn,hu.trans hs⟩))

omit [DecidableEq α] in
lemma Hits.mono (hp : Hits F P) (hs : P ⊆ Q) : Hits F Q := by
  intro X hx hn
  obtain ⟨i,hi,hp⟩ := hp X hx hn
  exact ⟨i,hi,hs hp⟩

lemma joined (hs : R ⊆ P ∪ Q) : (P ∩ R) ∪ (Q ∩ R) = R :=
  (union_inter_distrib_right _ _ _).symm.trans (inter_eq_right.mpr hs)

lemma by_size (h : Atom F R) (uc : IsUnionClosed F) (hr : Rare F)
    (hp : Hits F P) (hq : Hits F Q) (hP : #P = 3) (hQ : #Q = 3)
    (hs : R ⊆ P ∪ Q) : False := by
  have hu := joined hs
  have hu' := card_union_add_card_inter (P ∩ R) (Q ∩ R)
  rw [hu] at hu'
  have ha : #(P ∩ R) ≤ 3 := (card_le_card inter_subset_left).trans hP.le
  have hb : #(Q ∩ R) ≤ 3 := (card_le_card inter_subset_left).trans hQ.le
  have hpa := card_sdiff_add_card_inter P R
  have hqa := card_sdiff_add_card_inter Q R
  have hf : #R ≤ 6 := by omega
  by_cases hm : #R ≤ 2
  · exact short h uc hr hm
  by_cases h₃ : #R = 3
  · by_cases ht : #(P \ R) ≤ 1
    · exact three h uc hr h₃ hp ht
    exact three h uc hr h₃ hq (by omega)
  by_cases h₄ : #R = 4
  · by_cases ht : #(P ∩ R) = 3
    · have he := eq_of_subset_of_card_le inter_subset_left (hP.trans ht.symm).le
      exact four_triple h uc hr h₄ hp (he ▸ inter_subset_right) hP
    by_cases ht' : #(Q ∩ R) = 3
    · have he := eq_of_subset_of_card_le inter_subset_left (hQ.trans ht'.symm).le
      exact four_triple h uc hr h₄ hq (he ▸ inter_subset_right) hQ
    exact four_pairs h uc hr h₄ hp hq (by omega) (by omega) (by omega) (by omega) hu
      (disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (by omega)))
  by_cases h₅ : #R = 5
  · by_cases ht : #(P ∩ R) = 2
    · have he : Q ∩ R = Q := eq_of_subset_of_card_le inter_subset_left (by omega)
      rw [he] at hu hu'
      exact five h uc hr h₅ hp hq ht hQ (inter_eq_left.mp he) (by omega) hu
        (disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (by omega)))
    have he : P ∩ R = P := eq_of_subset_of_card_le inter_subset_left (by omega)
    rw [he] at hu hu'
    by_cases ht' : #(Q ∩ R) = 2
    · exact five h uc hr h₅ hq hp ht' hP (inter_eq_left.mp he) (by omega)
        ((union_comm _ _).trans hu)
        (disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (by rw [inter_comm]; omega)))
    have he' : Q ∩ R = Q := eq_of_subset_of_card_le inter_subset_left (by omega)
    rw [he'] at hu
    exact five_overlap h uc hr h₅ hp hq hP hQ hu
  exact six h uc hr (by omega) hp hq hP hQ
    (eq_of_subset_of_card_le hs ((card_union_le P Q).trans (by omega))).symm

theorem no_inside (uc : IsUnionClosed F) (hr : Rare F)
    (hp : Hits F P) (hq : Hits F Q) (hP : #P ≤ 3) (hQ : #Q ≤ 3)
    (h : S ∈ F) (hn : S.Nonempty) : ¬ S ⊆ P ∪ Q := by
  intro hs
  obtain ⟨R,hu,ha⟩ := atom_exists h hn
  by_cases hm : #R ≤ 2
  · exact short ha uc hr hm
  have hp' : 3 ≤ #(P ∪ R) := (show 3 ≤ #R by omega).trans
    (card_le_card subset_union_right)
  have hq' : 3 ≤ #(Q ∪ R) := (show 3 ≤ #R by omega).trans
    (card_le_card subset_union_right)
  obtain ⟨P',hp₁,_,hp₂⟩ := exists_subsuperset_card_eq subset_union_left hP hp'
  obtain ⟨Q',hq₁,_,hq₂⟩ := exists_subsuperset_card_eq subset_union_left hQ hq'
  exact by_size ha uc hr (hp.mono hp₁) (hq.mono hq₁) hp₂ hq₂
    (hu.trans (hs.trans (union_subset_union hp₁ hq₁)))

/-- Two transversals of at most three points each suffice as soon as
their union contains a nonempty member. They may overlap. -/
theorem two_covers (uc : IsUnionClosed F) (hp : Hits F P) (hq : Hits F Q)
    (hP : #P ≤ 3) (hQ : #Q ≤ 3)
    (h : S ∈ F) (hn : S.Nonempty) (hs : S ⊆ P ∪ Q) :
    ∃ i : α, (1 / 2 : ℚ) * #F ≤ #{X ∈ F | i ∈ X} := by
  by_contra! he
  have hr : Rare F := by
    intro z
    have hz := he z
    have hlt : (2 : ℚ) * #{X ∈ F | z ∈ X} < #F := by linarith
    exact_mod_cast hlt
  exact no_inside uc hr hp hq hP hQ h hn hs

end FranklCover
#print axioms FranklCover.no_inside
#print axioms FranklCover.two_covers

/-
# A transversal consequence at breadth three

When every inclusion-minimal transversal has cardinality at most
three, any two triple transversals of a strict failure admit a third
avoiding both. This applies at join breadth at most three.
-/
namespace FranklCover
open Finset UnionClosed

variable {α : Type*} [DecidableEq α] {F : Finset (Finset α)} {S P Q : Finset α}

def SmallCovers (F : Finset (Finset α)) : Prop :=
  ∀ S, Hits F S → ∃ P ⊆ S, Hits F P ∧ #P ≤ 3

def BreadthThree (F : Finset (Finset α)) : Prop :=
  ∀ T : Finset α, #T = 4 → ¬ ∀ i ∈ T, ∃ X ∈ F, X ∩ T = {i}

def Triple (F : Finset (Finset α)) (P : Finset α) : Prop :=
  P ⊆ F.biUnion id ∧ Hits F P ∧ #P = 3

lemma BreadthThree.small (b : BreadthThree F) : SmallCovers F := by
  classical
  intro S hs
  let A := S.powerset.filter (Hits F)
  obtain ⟨P,hp,hm⟩ := exists_min_image A card
    ⟨S,mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,hs⟩⟩
  obtain ⟨hu,hP⟩ := mem_filter.mp hp
  have hsub := mem_powerset.mp hu
  refine ⟨P,hsub,hP,?_⟩
  by_contra! hgt
  obtain ⟨T,ht,h₄⟩ := exists_subset_card_eq (show 4 ≤ #P by omega)
  apply b T h₄
  intro i hi
  have he : ¬ Hits F (P.erase i) := by
    intro hh
    exact (card_erase_lt_of_mem (ht hi)).not_ge
      (hm _ (mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset _ _).trans hsub),hh⟩))
  unfold Hits at he
  push Not at he
  obtain ⟨X,hX,hn,hh⟩ := he
  have hw (j : α) (hj : j ∈ P) (hjx : j ∈ X) : j = i := by
    by_contra ne
    exact hh j hjx (mem_erase.mpr ⟨ne,hj⟩)
  obtain ⟨j,hjx,hj⟩ := hP X hX hn
  have hix : i ∈ X := hw j hj hjx ▸ hjx
  refine ⟨X,hX,?_⟩
  ext k
  rw [mem_inter,mem_singleton]
  exact ⟨fun h => hw k (ht h.2) h.1,fun e => e.symm ▸ ⟨hix,hi⟩⟩

lemma through_points (uc : IsUnionClosed F) (hF : F.Nonempty) (hs : S ⊆ F.biUnion id) :
    ∃ X ∈ F, S ⊆ X := by
  induction S using Finset.induction_on with
  | empty =>
    obtain ⟨X,hX⟩ := hF
    exact ⟨X,hX,empty_subset _⟩
  | @insert i S _ ih =>
    obtain ⟨X,hX,h⟩ := ih ((subset_insert _ _).trans hs)
    obtain ⟨Y,hY,hi⟩ := mem_biUnion.mp (hs (mem_insert_self i S))
    exact ⟨X ∪ Y,uc X hX Y hY,insert_subset (mem_union_right _ hi)
      (h.trans subset_union_left)⟩

lemma three_le (uc : IsUnionClosed F) (hr : Rare F) (hF : (F.biUnion id).Nonempty)
    (hp : Hits F P) (hs : P ⊆ F.biUnion id) : 3 ≤ #P := by
  obtain ⟨i,hi⟩ := hF
  obtain ⟨X,hX,hix⟩ := mem_biUnion.mp hi
  obtain ⟨j,_,hj⟩ := hp X hX ⟨i,hix⟩
  have hpos := card_pos.mpr (show P.Nonempty from ⟨j,hj⟩)
  obtain ⟨Y,hY,hy⟩ := through_points uc ⟨X,hX⟩ hs
  by_contra! hsmall
  have hsum : 0 < ∑ Z ∈ F.erase ∅, weight P Z := by
    apply sum_pos'
    · intro Z hz
      obtain ⟨hn,hZ⟩ := mem_erase.mp hz
      obtain ⟨k,hk,hkp⟩ := hp Z hZ (nonempty_iff_ne_empty.mpr hn)
      have hpos' := card_pos.mpr (show (Z ∩ P).Nonempty from ⟨k,mem_inter.mpr ⟨hk,hkp⟩⟩)
      unfold weight
      omega
    have hn : Y.Nonempty := ⟨j,hy hj⟩
    refine ⟨Y,mem_erase.mpr ⟨hn.ne_empty,hY⟩,?_⟩
    rw [weight,inter_eq_right.mpr hy]
    omega
  have hu := weight_bound hr P
  by_cases he : ∅ ∈ F
  · rw [← add_sum_erase _ _ he] at hu
    have he' : weight P ∅ = -(#P : ℤ) := by simp [weight]
    rw [he'] at hu
    omega
  rw [erase_eq_of_notMem he] at hsum
  omega

lemma first_triple (uc : IsUnionClosed F) (hr : Rare F) (hF : (F.biUnion id).Nonempty)
    (hs : SmallCovers F) : ∃ P, Triple F P := by
  have hm : Hits F (F.biUnion id) := by
    intro X hx hn
    obtain ⟨x,hx'⟩ := hn
    exact ⟨x,hx',mem_biUnion.mpr ⟨X,hx,hx'⟩⟩
  obtain ⟨P,hu,hp,hc⟩ := hs _ hm
  exact ⟨P,hu,hp,le_antisymm hc (three_le uc hr hF hp hu)⟩

theorem extend_pair (uc : IsUnionClosed F) (hr : Rare F) (hs : SmallCovers F)
    (hp : Triple F P) (hq : Triple F Q) :
    ∃ T, Triple F T ∧ Disjoint P T ∧ Disjoint Q T := by
  have hF : (F.biUnion id).Nonempty :=
    (card_pos.mp (show 0 < #P from hp.2.2.symm ▸ (by decide : 0 < 3))).mono hp.1
  have hh : Hits F (F.biUnion id \ (P ∪ Q)) := by
    intro X hx hn
    obtain ⟨i,hi,hi'⟩ := not_subset.mp
      (no_inside uc hr hp.2.1 hq.2.1 hp.2.2.le hq.2.2.le hx hn)
    exact ⟨i,hi,mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨X,hx,hi⟩,hi'⟩⟩
  obtain ⟨T,ht,hh,hc⟩ := hs _ hh
  have hu := ht.trans sdiff_subset
  refine ⟨T,⟨hu,hh,le_antisymm hc (three_le uc hr hF hh hu)⟩,?_,?_⟩
  · exact disjoint_left.mpr fun _ h h' => (mem_sdiff.mp (ht h')).2 (mem_union_left _ h)
  exact disjoint_left.mpr fun _ h h' => (mem_sdiff.mp (ht h')).2 (mem_union_right _ h)

theorem packing (uc : IsUnionClosed F) (hr : Rare F)
    (hF : (F.biUnion id).Nonempty) (b : BreadthThree F) :
    ∃ P Q T, Triple F P ∧ Triple F Q ∧ Triple F T ∧
      Disjoint P Q ∧ Disjoint P T ∧ Disjoint Q T := by
  obtain ⟨P,hp⟩ := first_triple uc hr hF b.small
  obtain ⟨Q,hq,hd,_⟩ := extend_pair uc hr b.small hp hp
  obtain ⟨T,ht,he,hf⟩ := extend_pair uc hr b.small hp hq
  exact ⟨P,Q,T,hp,hq,ht,hd,he,hf⟩

end FranklCover
#print axioms FranklCover.BreadthThree.small
#print axioms FranklCover.extend_pair
#print axioms FranklCover.packing

/-
# Further forms of the transversal criterion
-/
namespace FranklCover
open Finset UnionClosed

variable {α : Type*} [DecidableEq α] {F : Finset (Finset α)} {P R : Finset α}

/-- A three-point row with a common marker on all nonempty rows missing it. -/
theorem one_outside (uc : IsUnionClosed F) (h : R ∈ F) (hc : #R = 3)
    (hp : Hits F P) (hs : #(P \ R) ≤ 1) :
    ∃ i : α, (1 / 2 : ℚ) * #F ≤ #{X ∈ F | i ∈ X} := by
  by_contra! he
  have hr : Rare F := by
    intro z
    have hz := he z
    have hlt : (2 : ℚ) * #{X ∈ F | z ∈ X} < #F := by linarith
    exact_mod_cast hlt
  obtain ⟨S,hu,ha⟩ := atom_exists h (card_pos.mp (by omega))
  by_cases hh : #S ≤ 2
  · exact short ha uc hr hh
  have he := eq_of_subset_of_card_le hu (by omega)
  subst S
  exact three ha uc hr hc hp hs

/-- At join breadth at most three, Frankl follows if there are no three
pairwise disjoint triple transversals. -/
theorem no_packing_half [Nonempty α] (uc : IsUnionClosed F) (hn : F ≠ {∅})
    (b : BreadthThree F)
    (h : ¬ ∃ P Q T, Triple F P ∧ Triple F Q ∧ Triple F T ∧
      Disjoint P Q ∧ Disjoint P T ∧ Disjoint Q T) :
    ∃ i : α, (1 / 2 : ℚ) * #F ≤ #{X ∈ F | i ∈ X} := by
  by_contra! he
  have hr : Rare F := by
    intro z
    have hz := he z
    have hlt : (2 : ℚ) * #{X ∈ F | z ∈ X} < #F := by linarith
    exact_mod_cast hlt
  apply h
  apply packing uc hr _ b
  by_contra hh
  have hsub (X : Finset α) (hx : X ∈ F) : X = ∅ :=
    eq_empty_iff_forall_notMem.mpr fun i hi => hh ⟨i,mem_biUnion.mpr ⟨X,hx,hi⟩⟩
  obtain ⟨Y,hy⟩ := card_pos.mp
    ((Nat.zero_le _).trans_lt (hr (Classical.arbitrary α)))
  apply hn
  ext X
  rw [mem_singleton]
  exact ⟨hsub X,fun e => (e.trans (hsub Y hy).symm).symm ▸ hy⟩

end FranklCover
#print axioms FranklCover.one_outside
#print axioms FranklCover.no_packing_half
