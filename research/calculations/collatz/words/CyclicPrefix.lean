import OrdinaryPrefix
import OrdinaryBounds

/-!
# Uniform growth of cyclic factor counts

For a primitive positive cycle of period t, count the length-n blocks
starting at each of the t positions, allowing wraparound. For each
C and J, one pair of thresholds works for all cycles with log₂ t ≤ Jn
and t sufficiently large compared with n. The polynomial bound on
the least element makes the result uniform in the point of origin.
-/

namespace CollatzAlphabet
open Finset CollatzVisits CollatzConjecture
open CollatzPieces (Primitive RawPrimitive Return tick tick_lower read_tick)

def parityOf (f : ℕ → ℕ) (x i : ℕ) := decide (Even (f^[i] x))

def CyclicGrowth (P : ℕ → ℕ → Prop) (seq : ℕ → ℕ → Bool) : Prop :=
  ∀ C J : ℕ, ∃ R t₀ : ℕ, 1 ≤ R ∧ ∀ {x t n : ℕ}, t₀ ≤ t → P x t →
    Nat.log 2 t ≤ J*n → R*n < t → C*n < prefixCount (seq x) n t

namespace CycleWindow

variable {f : ℕ → ℕ} {x t : ℕ}

lemma rotate (h : f^[t] x = x) (ht : 0 < t) (a n l : ℕ) :
    prefixCount (parityOf f (f^[a] x)) n l ≤ prefixCount (parityOf f x) n t := by
  have hp : Function.IsPeriodicPt f t x := h
  apply card_le_card
  intro z hz
  obtain ⟨i,_,rfl⟩ := mem_image.mp hz
  refine mem_image.mpr ⟨(i+a)%t,mem_range.mpr (Nat.mod_lt _ ht),?_⟩
  funext k
  simp only [Rauzy.word,parityOf]
  rw [Nat.add_comm ((i+a)%t),Function.iterate_add_apply,hp.iterate_mod_apply,
    Nat.add_comm i k.val,Function.iterate_add_apply f k.val i,Function.iterate_add_apply f i a]

lemma raw_shift (h : RawPrimitive x t) (a : ℕ) : RawPrimitive (collatzStep^[a] x) t := by
  induction a with
  | zero => exact h
  | succ a ih =>
    rw [Function.iterate_succ_apply']
    exact ih.next

lemma raw_distinct (h : RawPrimitive x t) :
    Set.InjOn (fun i => collatzStep^[i] x) (Set.Iio t) := by
  have one (i j : ℕ) (hj : j < t) (he : collatzStep^[i] x = collatzStep^[j] x) : j ≤ i := by
    by_contra! hi
    apply (raw_shift h i).first (j-i) (by omega) (by omega)
    rw [← Function.iterate_add_apply,Nat.sub_add_cancel hi.le]
    exact he.symm
  intro i hi j hj he
  exact Nat.le_antisymm (one j i hi he.symm) (one i j hj he)

lemma raw_small (h : RawPrimitive x t) :
    ∃ a : ℕ, collatzStep^[a] x ≤ 2^(5801*(Nat.log 2 t + 1)) ∧
      Set.InjOn (fun i => collatzStep^[i] (collatzStep^[a] x)) (Set.Iio t) := by
  obtain ⟨a,_,hm⟩ := exists_min_image (range t) (fun a => collatzStep^[a] x)
    (nonempty_range_iff.mpr h.length.ne')
  let z := collatzStep^[a] x
  have hz : RawPrimitive z t := raw_shift h a
  have hmin (i : ℕ) : z ≤ collatzStep^[i] z := by
    unfold z
    rw [← Function.iterate_add_apply]
    have per : Function.IsPeriodicPt collatzStep t x := h.back
    rw [← per.iterate_mod_apply (i+a)]
    exact hm _ (mem_range.mpr (Nat.mod_lt _ h.length))
  have ho : ¬Even z := by
    intro he
    have hh : z ≤ collatzStep z := hmin 1
    rw [collatzStep,if_pos he] at hh
    have := hz.pos
    omega
  refine ⟨a,?_,raw_distinct hz⟩
  obtain ⟨k,⟨hk,_⟩|⟨_,he,_⟩⟩ := ordinary_represent z t
  · have he : tick z k = t := hk.symm
    have hp := hz.aligned he
    have hret : Return z k :=
      ⟨hz.pos,hp.length,hp.back,fun i => by rw [← read_tick]; exact hmin _⟩
    have hkt : k ≤ t := (tick_lower z k).trans_eq he
    exact hret.bits.trans (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _
      (Nat.add_le_add (Nat.log_mono_right hkt) le_rfl)))
  exact (ho (hz.back ▸ he)).elim

theorem general {P : ℕ → ℕ → Prop} (h : PrefixGrowth f (parityOf f))
    (hs : ∀ {x t}, P x t → 0 < t ∧ f^[t] x = x ∧
      ∃ a : ℕ, f^[a] x ≤ 2^(5801*(Nat.log 2 t + 1)) ∧
      Set.InjOn (fun i => f^[i] (f^[a] x)) (Set.Iio t)) :
    CyclicGrowth P (parityOf f) := by
  intro C J
  obtain ⟨R,n₀,hR,hh⟩ := h C (5801*(J+1))
  refine ⟨R,2^((J+1)*(n₀+1)),hR,?_⟩
  intro x t n ht hp hn hr
  have hl : (J+1)*(n₀+1) ≤ Nat.log 2 t := Nat.le_log_of_pow_le (by decide) ht
  have hw : n₀+1 ≤ n := Nat.le_of_mul_le_mul_left
    (hl.trans (hn.trans (Nat.mul_le_mul_right n (Nat.le_succ J)))) (by omega)
  obtain ⟨ht',hb,a,ha,hi⟩ := hs hp
  have hx : f^[a] x ≤ 2^(5801*(J+1)*n) := by
    apply ha.trans
    apply Nat.pow_le_pow_right (by decide)
    rw [Nat.mul_assoc]
    apply Nat.mul_le_mul_left
    rw [Nat.add_mul,one_mul]
    omega
  have he := hh n (by omega) _ hx (hi.mono (fun _ h => lt_of_le_of_lt h hr))
  exact he.trans_le (rotate hb ht' _ _ _)

end CycleWindow

theorem PrefixGrowth.cycles (h : PrefixGrowth T bits) : CyclicGrowth Primitive bits := by
  apply CycleWindow.general (f:=T) h
  intro x t hp
  obtain ⟨a,ha,hmin⟩ := hp.minimum
  exact ⟨hp.length,hp.back,a,hmin.bits,(hp.shift ha.le).distinct⟩

theorem PrefixGrowth.ordinary_cycles (h : PrefixGrowth collatzStep ordinaryBits) :
    CyclicGrowth RawPrimitive ordinaryBits :=
  CycleWindow.general (f:=collatzStep) h fun hp => ⟨hp.length,hp.back,CycleWindow.raw_small hp⟩

end CollatzAlphabet
