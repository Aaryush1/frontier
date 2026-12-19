import Diagonal
import Coupled
/-!  The Krenn–Gu equation system. -/
open MonochromaticQuantumGraph
namespace OpenProblemsAttempt.KG
noncomputable section
variable {I : Type} [DecidableEq I] {S : Finset I} {c : Net I} {p q : I}
    {a b : Col}

structure Side (c : Net I) (S : Finset I) (p q : I) : Prop where
  pn : p ∉ S
  qn : q ∉ S
  pq : p ≠ q
  off : Diagonal c
  ev : Even S.card
  left : Base c (insert q S) p
  right : Base c (insert p S) q

lemma Side.rev (h : Side c S p q) : Side c S q p :=
  ⟨h.qn,h.pn,h.pq.symm,h.off,h.ev,h.right,h.left⟩

lemma Side.odd (h : Side c S p q) : Odd (insert q S).card := by
  rw [Finset.card_insert_of_notMem h.qn]
  exact h.ev.add_one

lemma eqK (ev : Even S.card) (c : Net I) (u v : Wd I) (l r : Rows I) :
    K c S u v l r = K c S u v r l := by
  rw [K_swap,ev.neg_one_pow,one_mul]

lemma K_colors (ev : Even S.card) (c : Net I) (u v : Wd I) :
    K c S u v = K c S v u := by
  funext l r
  rw [eqK ev c v u]
  unfold K form altSum
  apply Finset.sum_congr rfl
  intro t _
  dsimp only
  rw [mul_comm (mom c S l _)]

lemma Side.eval (hs : Side c S p q) (hba : b ≠ a) (L : Rows I) (l : Tokens) :
    K c S (solid b) (solid a) L ((q,a) ::ₘ rows p l) =
      token l a * mom c S L (solid b) -
      ↑(l.count a) * (c.w (q,a) (p,a) * K c S (solid b) (solid a) L (rows p (l.erase a))) := by
  rw [drop_form hs.qn hs.left hs.odd hba]
  congr 1
  apply each_at
  intro i t ht
  subst l
  by_cases h : i = a
  · subst i; rw [if_pos rfl,Multiset.erase_cons_head]
  rw [if_neg h,hs.off hs.pq.symm (Ne.symm h),zero_mul]

def spots (p q : I) (a : Col) (i : Bool) : Lab I := (if i then q else p,a)
def strip (p q : I) (a : Col) (l : Chain) := l.map (spots p q a)

omit [DecidableEq I] in
lemma strip_eq (p q : I) (a : Col) (l : Chain) (h : true ∉ l) :
    strip p q a l = rows p (Multiset.replicate l.card a) := by
  unfold strip rows
  induction l using Multiset.induction with
  | empty => simp
  | cons i l ih =>
    cases i with
    | false =>
      rw [Multiset.map_cons,ih (by simpa using h),Multiset.card_cons,
        Multiset.replicate_succ,Multiset.map_cons]
      rfl
    | true => simp at h

lemma kill_wrong (hs : Side c S p q) (hab : a ≠ b) (r : Chain) (hr : r ≠ 0)
    (L : Rows I) :
    mom c S (strip p q a r + L) (solid b) = 0 := by
  obtain ⟨i,hi⟩ := Multiset.exists_mem_of_ne_zero hr
  obtain ⟨t,ht⟩ := Multiset.exists_cons_of_mem hi
  subst r
  unfold strip mom
  rw [Multiset.map_cons,Multiset.cons_add,expand_row,textAt,each_map]
  apply each_zero
  intro j u h
  have hj : j ∈ S := by
    show j ∈ S.val
    rw [← h]; simp
  have hp : p ≠ j := by rintro rfl; exact hs.pn hj
  have hq : q ≠ j := by rintro rfl; exact hs.qn hj
  have z : c.w (spots p q a i) (j,solid b j) = 0 := by
    cases i
    · exact hs.off hp hab
    · exact hs.off hq hab
  rw [z,zero_mul]

lemma boundK (c : Net I) (S : Finset I) (x y : Wd I) (l r : Rows I)
    (h : 2*S.card < l.card + r.card) : K c S x y l r = 0 := by
  unfold K form altSum
  apply Finset.sum_eq_zero
  intro t _
  dsimp only
  unfold mom
  by_cases a : S.card < l.card
  · rw [too_many c l _ (by simpa [textAt] using a),zero_mul,mul_zero]
  · have b : S.card < r.card := by omega
    rw [too_many c r _ (by simpa [textAt] using b),mul_zero,mul_zero]
end
end OpenProblemsAttempt.KG

namespace OpenProblemsAttempt.KG
noncomputable section
variable {I : Type} [DecidableEq I] {S : Finset I} {c : Net I} {p q : I}
    {a b : Col}
def J (c : Net I) (S : Finset I) (a b : Col) := K c S (solid b) (solid a)

lemma symJ (hs : Even S.card) (c : Net I) (a b : Col) (L R : Rows I) :
    J c S a b L R = J c S a b R L := eqK hs _ _ _ _ _

lemma Jrev (hs : Even S.card) (c : Net I) (a b : Col) :
    J c S a b = J c S b a := K_colors hs _ _ _

lemma rep_empty (l : Chain) (a : Col) : Multiset.replicate l.card a = 0 ↔ l=0 := by
  constructor
  · intro e
    simpa using congrArg Multiset.card e
  · intro e; simp [e]

lemma Side.none (hs : Side c S p q) (h : a ≠ b) (L : Rows I)
    (l : Chain) (hl : true ∉ l) :
    J c S a b L ((q,b) ::ₘ strip p q a l) = 0 := by
  rw [Jrev hs.ev,strip_eq _ _ _ _ hl,J,hs.eval h]
  have z : b ∉ Multiset.replicate l.card a := by simp [Multiset.mem_replicate,h.symm]
  have nt : token (Multiset.replicate l.card a) b = 0 := by
    exact if_neg (by intro e; rw [e] at z; simp at z)
  rw [nt,Multiset.count_eq_zero_of_notMem z,zero_mul,Nat.cast_zero,zero_mul,sub_zero]

lemma Side.both (hs : Side c S p q) (h : a ≠ b) (L : Rows I)
    (l : Chain) (hl : true ∉ l) :
    total (J c S a b) (p,b) (q,b) (c.w (q,b) (p,b)) L (strip p q a l) =
      if l=0 then mom c S L (solid a) else 0 := by
  have z : b ∉ Multiset.replicate l.card a := by simp [Multiset.mem_replicate,h.symm]
  rw [total,Jrev hs.ev,strip_eq p q a l hl,Multiset.cons_swap (p,b) (q,b)]
  have e := hs.eval h L (b ::ₘ Multiset.replicate l.card a)
  have tok : token (b ::ₘ Multiset.replicate l.card a) b = if l=0 then 1 else 0 := by
    simp [token,← Multiset.cons_zero,rep_empty]
  rw [tok,Multiset.count_cons_self,Multiset.count_eq_zero_of_notMem z,
    Multiset.erase_cons_head] at e
  simp only [rows,Multiset.map_cons] at e
  unfold J rows
  rw [e]
  simp [ite_mul]

lemma Side.left_step (hs : Side c S p q) (h : a ≠ b) (L : Rows I)
    (l : Chain) (hl : true ∉ l) :
    J c S a b ((q,a) ::ₘ (p,a) ::ₘ strip p q a l) L =
      (if l=0 then mom c S L (solid b) else 0) -
        c.w (q,a) (p,a) * (l.card+1) * J c S a b (strip p q a l) L := by
  rw [symJ hs.ev,symJ hs.ev c a b (strip _ _ _ l) L,strip_eq p q a l hl]
  have e := hs.eval h.symm L (a ::ₘ Multiset.replicate l.card a)
  have tok : token (a ::ₘ Multiset.replicate l.card a) a = if l=0 then 1 else 0 := by
    simp [token,← Multiset.cons_zero,rep_empty]
  rw [tok,Multiset.count_cons_self,Multiset.count_replicate_self,Multiset.erase_cons_head] at e
  simp only [rows,Multiset.map_cons] at e
  unfold J rows
  rw [e,ite_mul,one_mul,zero_mul]
  push_cast
  ring

lemma Side.cross_step (hs : Side c S p q) (h : a ≠ b) (L : Rows I)
    (l : Chain) (hl : true ∉ l) :
    J c S a b ((p,b) ::ₘ (q,a) ::ₘ (p,a) ::ₘ strip p q a l) L =
      -(c.w (q,a) (p,a) * (l.card+1)) * J c S a b ((p,b) ::ₘ strip p q a l) L := by
  rw [symJ hs.ev,symJ hs.ev c a b ((p,b) ::ₘ strip _ _ _ l) L,strip_eq p q a l hl,
    Multiset.cons_swap (p,b) (q,a),Multiset.cons_swap (p,b) (p,a)]
  have e := hs.eval h.symm L (a ::ₘ b ::ₘ Multiset.replicate l.card a)
  have z : token (a ::ₘ b ::ₘ Multiset.replicate l.card a) a = 0 := by
    simp [token,← Multiset.cons_zero]
  rw [z,Multiset.count_cons_self,Multiset.count_cons_of_ne h,Multiset.count_replicate_self,
    Multiset.erase_cons_head] at e
  simp only [rows,Multiset.map_cons] at e
  unfold J rows
  rw [e]
  push_cast
  ring
end
end OpenProblemsAttempt.KG

