import Alignment
import RadiusBudget
import CutGrowth
import CyclicPrefix

/-!
# Edit distance from every point of a primitive cycle

Move the cuts arising from an alignment by the rotation that takes the
cycle to a small state. Only the seam of the rotation needs one more
cut. The comparison word is allowed any length.
-/

namespace CollatzAlphabet.Novel
open Finset CollatzVisits CollatzConjecture
open CollatzPieces (Primitive RawPrimitive bits_pow)

theorem AvoidsOnly.turn {y : ℕ → Bool} {L : Language} {N a : ℕ} {S : Finset ℕ}
    (h : AvoidsOnly y N S L) (ha : a < N) :
    ∃ U : Finset ℕ, #U ≤ #S+1 ∧ AvoidsOnly (rotated y N a) N U L := by
  let B := (range N).filter fun i ↦ (i+a)%N ∈ S
  have hB : #B ≤ #S := by
    apply card_le_card_of_injOn (fun i : ℕ ↦ (i+a)%N)
    · exact fun _ hi ↦ (mem_filter.mp hi).2
    intro i hi j hj he
    exact (Nat.ModEq.add_right_cancel' a (show i+a ≡ j+a [MOD N] from he)).eq_of_lt_of_lt
      (mem_range.mp (mem_filter.mp hi).1) (mem_range.mp (mem_filter.mp hj).1)
  refine ⟨insert (N-a) B,(card_insert_le _ _).trans (Nat.add_le_add_right hB 1),?_⟩
  intro i w hw hi hc
  have hpiece : ∃ b : ℕ, b+w ≤ N ∧ ∀ j < w, (i+j+a)%N = b+j := by
    by_cases he : i+w ≤ N-a
    · refine ⟨i+a,by omega,?_⟩
      intro j hj
      rw [Nat.mod_eq_of_lt (by omega : i+j+a < N)]
      omega
    have hlt : N-a < i := by
      by_contra! hh
      exact hc _ hh (by omega) (mem_insert_self _ _)
    refine ⟨i+a-N,by omega,?_⟩
    intro j hj
    rw [Nat.mod_eq_sub_mod (by omega : N ≤ i+j+a),
      Nat.mod_eq_of_lt (by omega : i+j+a-N < N)]
    omega
  obtain ⟨b,hb,hr⟩ := hpiece
  have he : Rauzy.word (rotated y N a) w i = Rauzy.word y w b :=
    funext fun j ↦ congrArg y (hr j.val j.isLt)
  rw [he]
  apply h b w hw hb
  intro c hl hu hs
  apply hc (i+(c-b)) (by omega) (by omega)
  apply mem_insert_of_mem
  apply mem_filter.mpr
  refine ⟨mem_range.mpr (by omega),?_⟩
  rw [hr (c-b) (by omega),Nat.add_sub_of_le hl]
  exact hs

def CyclicEdits (P : ℕ → ℕ → Prop) (seq : ℕ → ℕ → Bool) : Prop :=
  ∀ A K : ℕ, ∃ H : ℕ, ∀ {x t M : ℕ} {z : ℕ → Bool}, H < t → P x t →
    (∀ w > 0, #(finiteWords z M w) ≤ K*w) →
    A * Nat.log 2 t < levenshtein (seq x) z t M

private lemma small_start {t : ℕ} (ht : 5801^4*4^4 < t) :
    (5801*(Nat.log 2 t+1))^2 ≤ t := by
  apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
  rw [← pow_mul,mul_pow]
  have hh := bits_pow 4 t (by decide) ((Nat.zero_le _).trans_lt ht)
  calc
    _ ≤ 5801^4*(4^4*t) := Nat.mul_le_mul_left _ hh
    _ = 5801^4*4^4*t := by rw [Nat.mul_assoc]
    _ ≤ t^2 := by rw [sq t]; exact Nat.mul_le_mul_right _ ht.le

theorem cyclic_edits {f : ℕ → ℕ} {P : ℕ → ℕ → Prop}
    (h : RichPrefixes f (parityOf f))
    (hs : ∀ {x t}, P x t → 0 < t ∧ f^[t] x = x ∧
      ∃ a : ℕ, f^[a] x ≤ 2^(5801*(Nat.log 2 t + 1)) ∧
      Set.InjOn (fun i => f^[i] (f^[a] x)) (Set.Iio t)) :
    CyclicEdits P (parityOf f) := by
  intro A K
  obtain ⟨H,hh⟩ := h.cost (A+1) K
  refine ⟨max H (5801^4*4^4),?_⟩
  intro x t M z ht hp hz
  obtain ⟨hH,hB⟩ := max_lt_iff.mp ht
  obtain ⟨ht',hb,a,ha,hi⟩ := hs hp
  obtain ⟨S,hS,hc⟩ := (levenshtein_alignment (parityOf f x) z t M).cuts
  obtain ⟨U,hU,hu⟩ := hc.turn (Nat.mod_lt a ht')
  have he : rotated (parityOf f x) t (a%t) = parityOf f (f^[a] x) := by
    have hp : Function.IsPeriodicPt f t x := hb
    funext i
    unfold rotated parityOf
    rw [hp.iterate_mod_apply (i+a%t),Function.iterate_add_apply,hp.iterate_mod_apply a]
  rw [he] at hu
  have hl := hh hH (small_start hB) ha hi (hu.first.bounds hz)
  have hlog : 1 ≤ Nat.log 2 t :=
    Nat.le_log_of_pow_le (by decide) (by norm_num at hB ⊢;omega)
  rw [Nat.add_mul,one_mul] at hl
  omega

theorem shortcut_cyclic_edits : CyclicEdits Primitive bits := by
  apply cyclic_edits (f:=T) shortcut_rich
  intro x t hp
  obtain ⟨a,ha,hmin⟩ := hp.minimum
  exact ⟨hp.length,hp.back,a,hmin.bits,(hp.shift ha.le).distinct⟩

theorem ordinary_cyclic_edits : CyclicEdits RawPrimitive ordinaryBits :=
  cyclic_edits (f:=collatzStep) ordinary_rich
    fun hp ↦ ⟨hp.length,hp.back,CycleWindow.raw_small hp⟩

end CollatzAlphabet.Novel
