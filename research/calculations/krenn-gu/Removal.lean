import Vanish
/-!  The Krenn–Gu equation system. -/
open MonochromaticQuantumGraph
namespace OpenProblemsAttempt.KG
noncomputable section
variable {A I : Type}

lemma Cov.wick_odd (c : Cov A) (s : Multiset A) (h : Odd s.card) : c.wick s = 0 := by
  induction s using Cov.wick_ind with
  | nil => simp at h
  | step a s ih =>
    rw [c.wick_cons]
    apply each_zero
    intro b t ht
    have e := ih b t ht
    subst s
    simp only [Multiset.card_cons] at h
    rw [e (by rw [Nat.odd_iff] at h ⊢; omega),mul_zero]

def token (l : Tokens) (a : Col) : ℂ := if l={a} then 1 else 0

variable [DecidableEq I] {S : Finset I} {c : Net I} {p q : I} {a b : Col}

lemma binary_rule (hc : Base c S p) (ho : Odd S.card) (l : Tokens)
    (hq : q ∈ S) (w : Wd I) (hw : w q = a)
    (pal : ∀ i ∈ S, w i = a ∨ w i = b) :
    response c S p l w = token l a * delta S a w := by
  by_cases h : l.card = 1
  · obtain ⟨i,rfl⟩ := Multiset.card_eq_one.mp h
    rw [response_one hc]
    by_cases e : i=a
    · subst i; simp [token]
    have nm : ¬ Pure S w i := fun he => e ((he q hq).symm.trans hw)
    rw [delta_ne nm]
    simp [token,e]
  have z : token l a = 0 := by
    unfold token
    rw [if_neg (by rintro rfl; simp at h)]
  rw [z,zero_mul]
  by_cases he : l = 0
  · subst l
    unfold response rows
    rw [Multiset.map_zero,empty_rows]
    apply Cov.wick_odd
    simpa [textAt] using ho
  obtain ⟨d,hd,hd'⟩ := col_third a b
  have hpos := Multiset.card_pos.mpr he
  exact binary_vanish hc ho l (by omega) w (a := d) (fun i hi =>
    (pal i hi).elim (fun e h => hd (h.symm.trans e)) fun e h => hd' (h.symm.trans e))

lemma drop_vertex (hq : q ∉ S) (hc : Base c (insert q S) p)
    (ho : Odd (insert q S).card) (l : Tokens)
    (w : Wd I) (pal : ∀ i ∈ S, w i = a ∨ w i = b) :
    mom c S ((q,a) ::ₘ rows p l) w =
      token l a * delta S a w - each l (fun i t => c.w (q,a) (p,i) * response c S p t w) := by
  let u := Function.update w q a
  have hq' : u q = a := by simp [u]
  have same (i) (hi : i ∈ S) : u i = w i :=
    Function.update_of_ne (by rintro rfl; contradiction) _ _
  have both : ∀ i ∈ insert q S, u i = a ∨ u i = b := by
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | h
    · exact Or.inl hq'
    rw [same _ h]
    exact pal i h
  have h := binary_rule hc ho l (Finset.mem_insert_self q S) u hq' both
  have e : Pure (insert q S) u a ↔ Pure S w a := by
    constructor
    · exact fun g i hi => (same i hi).symm.trans (g i (Finset.mem_insert_of_mem hi))
    intro g i hi
    rcases Finset.mem_insert.mp hi with rfl|h
    · exact hq'
    exact (same _ h).trans (g _ h)
  have de : delta (insert q S) a u = delta S a w := by
    by_cases he : Pure S w a
    · rw [delta_eq he,delta_eq (e.mpr he)]
    rw [delta_ne he,delta_ne (mt e.mp he)]
  apply eq_sub_iff_add_eq.mpr
  unfold response mom at h
  rw [textAt_ins S hq,hq',textAt_congr S same,expand_site,de] at h
  unfold rows at h
  rw [each_map] at h
  exact h

end
end OpenProblemsAttempt.KG

namespace OpenProblemsAttempt.KG
noncomputable section
variable {I : Type} [DecidableEq I] {S : Finset I} {a b : Col}
  {c : Net I} {p q : I}

lemma form_repl (f : Wd I → ℂ) {g g' : Wd I → ℂ}
    (e : ∀ w : Wd I, (∀ i ∈ S, w i = a ∨ w i = b) → g w = g' w) :
    form S (solid b) (solid a) f g = form S (solid b) (solid a) f g' := by
  unfold form altSum
  apply Finset.sum_congr rfl
  intro T _
  dsimp only
  rw [e _ (by
    intro i _
    by_cases h : i ∈ T <;> simp [sel,h,solid])]

lemma drop_form (hq : q ∉ S) (hc : Base c (insert q S) p)
    (ho : Odd (insert q S).card) (hba : b ≠ a) (L : Rows I) (l : Tokens) :
    K c S (solid b) (solid a) L ((q,a) ::ₘ rows p l) =
      token l a * mom c S L (solid b) -
      each l (fun i t => c.w (q,a) (p,i) * K c S (solid b) (solid a) L (rows p t)) := by
  unfold K
  rw [form_repl _ (fun w hw => drop_vertex hq hc ho l w hw),form_sub,form_scale,
    form_hit (S := S) (w := solid b) (a := a) (fun _ _ => hba),form_each]
  congr 1
  apply each_eq
  intro i t _
  exact form_scale _ _ _ _ _ _

lemma drop_one (hq : q ∉ S) (hc : Base c (insert q S) p)
    (ho : Odd (insert q S).card) (hba : b ≠ a) (i : Col) (L : Rows I) :
    K c S (solid b) (solid a) L ((p,i) ::ₘ {(q,a)}) =
      (if i=a then mom c S L (solid b) else 0) -
        c.w (q,a) (p,i) * K c S (solid b) (solid a) 0 L := by
  have he : Even S.card := by rw [Finset.card_insert_of_notMem hq,Nat.odd_iff] at ho; rw [Nat.even_iff]; omega
  have h := drop_form hq hc ho hba L {i}
  rw [← Multiset.cons_zero i,each_cons,each_nil,add_zero] at h
  rw [K_swap c S (solid b) (solid a) L (rows p 0),he.neg_one_pow,one_mul] at h
  change K _ _ _ _ L ((p,i) ::ₘ (q,a) ::ₘ 0) = _
  rw [Multiset.cons_swap]
  simpa [token,rows,← Multiset.cons_zero,each_cons,ite_mul] using h

lemma omission (hq : q ∉ S) (hc : Base c (insert q S) p)
    (ho : Odd (insert q S).card) (b : Col) (l : Tokens) (hl : l ≠ 0) :
    response c S p l (solid b) = 0 := by
  obtain ⟨a,hab,_⟩ := col_third b b
  have he : Even S.card := by rw [Finset.card_insert_of_notMem hq,Nat.odd_iff] at ho; rw [Nat.even_iff]; omega
  let L := a ::ₘ l
  have key := ward c S (solid b) (solid a) (rows p L) {(q,a)}
  rw [move,sub_eq_zero,← Multiset.cons_zero (q,a),each_cons,each_nil,add_zero] at key
  rw [K_swap c S _ _ ((q,a) ::ₘ rows p L) 0,he.neg_one_pow,one_mul,
    drop_form hq hc ho hab.symm] at key
  have no : token L a = 0 := by
    simp [token,L,← Multiset.cons_zero,hl]
  rw [no,zero_mul] at key
  unfold rows at key
  rw [each_map] at key
  have ex (i : Col) (t : Tokens) := drop_one hq hc ho hab.symm i (rows p t)
  unfold rows at ex
  simp_rw [Multiset.cons_zero,ex] at key
  rw [each_minus] at key
  have id : each L (fun i t => if i=a then response c S p t (solid b) else 0) =
      ↑(L.count a) * response c S p l (solid b) := by
    apply each_at
    intro i t ht
    by_cases e : i=a
    · subst i; rw [(Multiset.cons_inj_right a).mp ht]
    rw [if_neg e,if_neg e]
  unfold response rows at id
  rw [id] at key
  have e := sub_left_inj.mp key
  have nz : (L.count a : ℂ) ≠ 0 := by unfold L; rw [Multiset.count_cons_self]; norm_cast
  exact (mul_eq_zero.mp e).resolve_left nz
end
end OpenProblemsAttempt.KG

namespace OpenProblemsAttempt.KG
noncomputable section
open Finset
variable {I : Type} [DecidableEq I]

lemma each_fin (S : Finset I) (f : I → Multiset I → ℂ) :
    each S.val f = ∑ i ∈ S, f i (S.erase i).val := by
  induction S using Finset.induction_on generalizing f with
  | empty => simp
  | @insert i S hi ih =>
    rw [Finset.insert_val_of_notMem hi,each_cons,ih,Finset.sum_insert hi,Finset.erase_insert hi]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    have h : j ≠ i := by rintro rfl; contradiction
    have ni : i ∉ S.erase j := by simp [hi]
    rw [Finset.erase_insert_of_ne h.symm,Finset.insert_val_of_notMem ni]

variable [Fintype I] {c : Net I}

def Mono (w : Wd I) := ∀ i j, w i = w j

def Exact (c : Net I) : Prop := ∀ w : Wd I,
  (Mono w → c.wick (textAt univ w) = 1) ∧ (¬ Mono w → c.wick (textAt univ w) = 0)

lemma exact_base (hc : Exact c) (p : I) : Base c (univ.erase p) p := by
  intro a w
  let u := Function.update w p a
  have up : u p = a := by simp [u]
  have rest (i : I) (hi : i ∈ univ.erase p) : u i = w i :=
    Function.update_of_ne (mem_erase.mp hi).1 _ _
  have eq : Mono u ↔ Pure (univ.erase p) w a := by
    constructor
    · intro h i hi
      exact (rest i hi).symm.trans ((h i p).trans up)
    intro h
    have all (i) : u i = a := by
      by_cases e : i=p
      · exact e ▸ up
      have hi : i ∈ univ.erase p := by simp [e]
      exact (rest i hi).trans (h _ hi)
    exact fun i j => (all i).trans (all j).symm
  have e : textAt univ u = (p,a) ::ₘ textAt (univ.erase p) w := by
    have h := textAt_ins (univ.erase p) (notMem_erase _ _) u
    rwa [insert_erase (mem_univ p),up,textAt_congr _ rest] at h
  rw [mom,one_row,← e]
  by_cases h : Mono u
  · rw [(hc u).1 h,delta_eq (eq.mp h)]
  rw [(hc u).2 h,delta_ne (mt eq.mpr h)]

lemma odd_erase (he : Even (Fintype.card I)) (p : I) : Odd (univ.erase p).card := by
  rw [Nat.odd_iff,card_erase_of_mem (mem_univ p),card_univ]
  rw [Nat.even_iff] at he
  have h : 0 < Fintype.card I := Fintype.card_pos_iff.mpr ⟨p⟩
  omega

lemma base2 (hc : Exact c) {p q : I} (hne : q ≠ p) :
    Base c (insert q ((univ.erase p).erase q)) p := by
  rw [insert_erase (by simp [hne])]
  exact exact_base hc p

lemma odd2 (he : Even (Fintype.card I)) {p q : I} (hne : q ≠ p) :
    Odd (insert q ((univ.erase p).erase q)).card := by
  rw [insert_erase (by simp [hne])]
  exact odd_erase he p

omit [Fintype I] in
lemma row_sum (c : Net I) (p : I) (a h : Col) (S : Finset I) (L : Rows I) :
    mom c S ((p,a) ::ₘ L) (solid h) =
    ∑ r ∈ S, c.w (p,a) (r,h) * mom c (S.erase r) L (solid h) := by
  unfold mom textAt
  rw [expand_row,each_map,each_fin]
  rfl
end
end OpenProblemsAttempt.KG

