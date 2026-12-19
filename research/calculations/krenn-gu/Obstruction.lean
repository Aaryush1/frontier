import Endgame
import Endpoint
/-!  The Krenn–Gu equation system. -/
open MonochromaticQuantumGraph
namespace OpenProblemsAttempt.KG
noncomputable section
open Finset
variable {I : Type} [Fintype I] [DecidableEq I] {c : Net I}

lemma side_full (hc : Exact c) (he : Even (Fintype.card I)) {p q : I} (hne : q ≠ p) :
    Side c ((univ.erase p).erase q) p q := by
  have ev := odd2 he hne
  rw [card_insert_of_notMem (notMem_erase _ _),Nat.odd_iff] at ev
  refine ⟨by simp,by simp,hne.symm,diagonal hc he,by rw [Nat.even_iff];omega,
    base2 hc hne,?_⟩
  have eq : (univ.erase p).erase q = (univ.erase q).erase p := by
    ext x; simp only [mem_erase,mem_univ]; tauto
  rw [eq]
  exact base2 hc hne.symm

def link (c : Net I) (a : Col) (p q : I) := q ≠ p ∧ c.w (p,a) (q,a) ≠ 0

lemma unique_partner (hc : Exact c) (he : Even (Fintype.card I)) (a : Col) (p : I) :
    ∃! q, link c a p q := by
  classical
  have h := singleton_pure (exact_base hc p) (odd_erase he p) a a
  simp only [pureVal,response,rows,Multiset.map_singleton] at h
  rw [← Multiset.cons_zero (p,a),row_sum,if_true] at h
  let s := (univ.erase p).filter (fun q => c.w (p,a) (q,a) ≠ 0)
  have e : (s.card : ℂ) = 1 := by
    rw [← h]
    unfold s
    rw [← Finset.sum_boole]
    apply Finset.sum_congr rfl
    intro q hq
    rw [empty_rows]
    by_cases hz : c.w (p,a) (q,a) = 0
    · rw [if_neg (not_not.mpr hz),hz,zero_mul]
    have side := side_full hc he (mem_erase.mp hq).1
    rw [if_pos hz, c.symm (p,a) (q,a)]
    exact (side.endpoint a (by rw [c.symm]; exact hz)).symm
  obtain ⟨q,hq⟩ := Finset.card_eq_one.mp (show s.card=1 by exact_mod_cast e)
  have eq (x : I) : link c a p x ↔ x=q := by
    rw [← Finset.mem_singleton,← hq]
    simp [s,link]
  exact ⟨q,(eq q).mpr rfl, fun x hx => (eq x).mp hx⟩

def Paired (c : Net I) (M : Col → I → I) : Prop :=
  ∀ a p q, link c a p q ↔ q = M a p

lemma matching (hc : Exact c) (he : Even (Fintype.card I)) : ∃ M, Paired c M := by
  choose M hm using fun a p => (unique_partner hc he a p).exists
  exact ⟨M, fun a p q => ⟨fun hx => (unique_partner hc he a p).unique hx (hm a p), fun e => e.symm ▸ hm a p⟩⟩

variable {M : Col → I → I}

omit [Fintype I] [DecidableEq I] in
lemma Paired.hit (h : Paired c M) (a : Col) (p : I) : link c a p (M a p) :=
  (h a p _).mpr rfl

omit [Fintype I] [DecidableEq I] in
lemma Paired.inv (h : Paired c M) (a : Col) : Function.Involutive (M a) := by
  intro p
  have e := h.hit a p
  apply Eq.symm
  rw [← h]
  exact ⟨e.1.symm,by rw [c.symm]; exact e.2⟩

omit [Fintype I] [DecidableEq I] in
lemma chosen_nonzero (h : Paired c M) (off : Diagonal c) (w : Wd I) (p q : I) (hne : q ≠ p)
    (hx : c.w (p,w p) (q,w q) ≠ 0) : q = M (w p) p := by
  have e : w p = w q := by by_contra he; exact hx (off hne.symm he)
  exact (h _ _ _).mp ⟨hne,by rw [← e] at hx; exact hx⟩

omit [Fintype I] in
lemma wick_sum_at (S : Finset I) {p : I} (hp : p ∈ S) (w : Wd I) :
    c.wick (textAt S w) =
      ∑ q ∈ S.erase p, c.w (p,w p) (q,w q) *
        c.wick (textAt ((S.erase p).erase q) w) := by
  have e := textAt_ins (S.erase p) (notMem_erase _ _) w
  rw [insert_erase hp] at e
  rw [e,Cov.wick_cons,textAt,each_map,each_fin]
  rfl
end
end OpenProblemsAttempt.KG

namespace OpenProblemsAttempt.KG
noncomputable section
open Finset
variable {I : Type} [DecidableEq I] [Fintype I] {c : Net I} {M : Col → I → I}

omit [Fintype I] in
lemma mixed_weight (h : Paired c M) (off : Diagonal c)
    (w : Wd I) (hw : ∀ i, w (M (w i) i) = w i) (S : Finset I)
    (stable : ∀ p ∈ S, M (w p) p ∈ S) : c.wick (textAt S w) ≠ 0 := by
  let f (x : I) := M (w x) x
  have inv (x : I) : f (f x) = x := by
    unfold f
    rw [hw]
    exact h.inv _ _
  have inj : Function.Injective f := Function.Involutive.injective inv
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases hs : S = ∅
    · subst S; simp [textAt]
    obtain ⟨p,hp⟩ := Finset.nonempty_iff_ne_empty.mpr hs
    have hq := h.hit (w p) p
    have hm : f p ∈ S.erase p := mem_erase.mpr ⟨hq.1,stable p hp⟩
    rw [wick_sum_at S hp w,Finset.sum_eq_single_of_mem (f p) hm]
    · apply mul_ne_zero
      · have e : w (f p) = w p := hw p
        rw [e]
        exact hq.2
      · apply ih
        · exact (Finset.erase_subset _ _).trans_ssubset (Finset.erase_ssubset hp)
        intro x hx
        obtain ⟨hxp,hxS⟩ := mem_erase.mp hx
        obtain ⟨hxp',hxS⟩ := mem_erase.mp hxS
        have ne : f x ≠ p := fun e => hxp ((inv x).symm.trans (congrArg f e))
        exact mem_erase.mpr ⟨fun e => hxp' (inj e),mem_erase.mpr ⟨ne,stable _ hxS⟩⟩
    · intro q hq ne
      rw [show c.w (p,w p) (q,w q) = 0 from
        Classical.byContradiction fun hx => ne (chosen_nonzero h off w p q (mem_erase.mp hq).1 hx),zero_mul]

theorem no_net (gt : 4 < Fintype.card I) (he : Even (Fintype.card I))
    (hc : Exact c) : False := by
  obtain ⟨M,h⟩ := matching hc he
  obtain ⟨w,⟨p,q,ne⟩,hw⟩ := mixedMatching gt M h.inv (fun k i => (h.hit k i).1)
  have z := (hc w).2 (fun eq => ne (eq p q))
  exact mixed_weight h (diagonal hc he) w hw univ (fun _ _ => mem_univ _) z
end
end OpenProblemsAttempt.KG

