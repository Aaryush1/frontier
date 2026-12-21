import RawTiles
import TilingBounds

/-!
# Periodic templates for the original 3x+1 step

No choice of the initial point is required. If a cycle starts at the
forced even successor of an odd input, that single letter is discarded
when converting its period to shortcut units.
-/
namespace CollatzPieces
open CollatzConjecture CollatzVisits

structure RawPrimitive (x t : ℕ) : Prop where
  pos : 0 < x
  length : 0 < t
  back : collatzStep^[t] x = x
  first : ∀ j, 0 < j → j < t → collatzStep^[j] x ≠ x

variable {x t k j p P n : ℕ}

lemma RawPrimitive.next (h : RawPrimitive x t) : RawPrimitive (collatzStep x) t := by
  have ht := h.length
  refine ⟨ordinaryDynamics.positive h.pos 1,ht,?_,?_⟩
  · rw [← Function.iterate_succ_apply,Function.iterate_succ_apply', h.back]
  intro j hj hjt he
  apply h.first j hj hjt
  have e := congrArg (collatzStep^[t-1]) he
  rw [← Function.iterate_add_apply collatzStep (t-1) j, Nat.add_comm (t-1),
    Function.iterate_add_apply, ← Function.iterate_succ_apply collatzStep (t-1),
    show (t-1).succ = t by omega,h.back] at e
  exact e

lemma RawPrimitive.aligned (h : RawPrimitive x t) (he : tick x k = t) :
    Primitive x k := by
  have ht := h.length
  refine ⟨h.pos,?_,?_,?_⟩
  · have := tick_upper x k; omega
  · rw [← read_tick,he,h.back]
  · intro j hj hjk
    rw [← read_tick]
    exact h.first _ (hj.trans_le (tick_lower _ _)) (((tick_strict _) hjk).trans_eq he)

/-- Transferring both the primitive period and a description of the
ordinary parity word, with the possible one-letter misalignment. -/
lemma RawPrimitive.transfer (h : RawPrimitive x t) (a : RawTiling P n x t) :
    ∃ y k m, Primitive y k ∧ Tiling P m y k ∧ t ≤ 2*k ∧ m ≤ 2*n+1 := by
  by_cases ha : ∃ q, tick x q = t
  · obtain ⟨q,hq⟩ := ha
    obtain ⟨m,hm,qm⟩ := a.compress (Cut.exact hq)
    exact ⟨x,q,m,h.aligned hq,qm,by have := tick_upper x q; omega,by omega⟩
  obtain ⟨q,⟨he,_⟩|⟨he,ho,_⟩⟩ := ordinary_represent x t
  · exact (ha ⟨q,he.symm⟩).elim
  have hq : tick x q = t+1 := he.symm
  have hx : Even x := by rwa [h.back] at ho
  have h1 : tick x 1 = 1 := by
    rw [tick_succ x 0,tick_zero,Function.iterate_zero_apply,if_pos hx]
  have heq : T x = collatzStep x := by simp [T,collatzStep,hx]
  cases q with
  | zero => simp at hq
  | succ q =>
    have hj : tick (collatzStep x) q = t := by
      rw [Nat.add_comm,tick_add,h1] at hq
      change 1 + tick (T x) q = t + 1 at hq
      rw [heq] at hq; omega
    have hc : Cut x t (q+1) := by
      refine ⟨?_,by omega⟩
      intro i hi
      have hh := (tick_strict x) hi
      have hn : tick x i ≠ t := fun e => ha ⟨i,e⟩
      omega
    obtain ⟨m,hm,qm⟩ := a.compress hc
    obtain ⟨l,r,hlr,_,hr⟩ := qm.split (show 1 ≤ q+1 by omega)
    change Tiling P r (T x) q at hr
    rw [heq] at hr
    exact ⟨collatzStep x,q,r,h.next.aligned hj,hr,
      by have := tick_upper (collatzStep x) q; omega,by omega⟩

end CollatzPieces
