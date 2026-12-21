import RadiusBudget
import RotationCuts
import CutGrowth
import CyclicPrefix

/-!
# Hamming separation for primitive cycles, uniformly in the origin

Move to the polynomially bounded state of the cycle. The rotated
finite comparison word costs at most one additional cut. Consequently
the bound applies even when the originally chosen state is large.
-/

namespace CollatzAlphabet.Novel
open Finset CollatzVisits CollatzConjecture
open CollatzPieces (Primitive RawPrimitive bits_pow)

def CycleDistance (P : ℕ → ℕ → Prop) (seq : ℕ → ℕ → Bool) : Prop :=
  ∀ A K : ℕ, ∃ H : ℕ, ∀ {x t : ℕ} {z : ℕ → Bool}, H < t → P x t →
    (∀ w > 0, #(finiteWords z t w) ≤ K*w) →
    A * Nat.log 2 t < hamming (seq x) z t

private lemma min_budget {t : ℕ} (ht : 5801^4*4^4 < t) :
    (5801*(Nat.log 2 t+1))^2 ≤ t := by
  apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
  rw [← pow_mul,mul_pow]
  have hh := bits_pow 4 t (by decide) ((Nat.zero_le _).trans_lt ht)
  calc
    _ ≤ 5801^4*(4^4*t) := Nat.mul_le_mul_left _ hh
    _ = 5801^4*4^4*t := by rw [Nat.mul_assoc]
    _ ≤ t^2 := by rw [sq t]; exact Nat.mul_le_mul_right _ ht.le

private lemma at_turn {f : ℕ → ℕ} {x t : ℕ} (hb : f^[t] x = x) (a : ℕ) :
    rotated (parityOf f x) t (a%t) = parityOf f (f^[a] x) := by
  have hp : Function.IsPeriodicPt f t x := hb
  funext i
  unfold rotated parityOf
  rw [hp.iterate_mod_apply (i+a%t), Function.iterate_add_apply, hp.iterate_mod_apply a]

theorem cyclic_distance {f : ℕ → ℕ} {P : ℕ → ℕ → Prop}
    (h : RichPrefixes f (parityOf f))
    (hs : ∀ {x t}, P x t → 0 < t ∧ f^[t] x = x ∧
      ∃ a : ℕ, f^[a] x ≤ 2^(5801*(Nat.log 2 t + 1)) ∧
      Set.InjOn (fun i => f^[i] (f^[a] x)) (Set.Iio t)) :
    CycleDistance P (parityOf f) := by
  intro A K
  obtain ⟨H,hh⟩ := h.cost (A+1) K
  refine ⟨max H (5801^4*4^4),?_⟩
  intro x t z ht hp hz
  obtain ⟨hH,hB⟩ := max_lt_iff.mp ht
  obtain ⟨ht',hb,a,ha,hi⟩ := hs hp
  have hf := rotated_first (parityOf f x) z (Nat.mod_lt a ht')
  rw [at_turn hb a] at hf
  have hu := hh hH (min_budget hB) ha hi (hf.bounds hz)
  have hl := hu.trans_le (rotated_card _ _ _ _)
  have hlog : 1 ≤ Nat.log 2 t :=
    Nat.le_log_of_pow_le (by decide) (by norm_num at hB ⊢;omega)
  rw [Nat.add_mul,one_mul] at hl
  omega

theorem shortcut_cyclic_distance : CycleDistance Primitive bits := by
  apply cyclic_distance (f:=T) shortcut_rich
  intro x t hp
  obtain ⟨a,ha,hmin⟩ := hp.minimum
  exact ⟨hp.length,hp.back,a,hmin.bits,(hp.shift ha.le).distinct⟩

theorem ordinary_cyclic_distance : CycleDistance RawPrimitive ordinaryBits :=
  cyclic_distance (f:=collatzStep) ordinary_rich
    fun hp ↦ ⟨hp.length,hp.back,CycleWindow.raw_small hp⟩

end CollatzAlphabet.Novel
