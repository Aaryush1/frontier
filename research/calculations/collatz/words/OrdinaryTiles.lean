import DecodeTiles

/-!
# Repetitions following short tiles transfer to the shortcut clock

A repeated ordinary window may begin during the forced halving after an
odd step. Shift past the first bit when it is even. Both new starts are
then aligned, at the cost of a possible extra singleton tile.
-/

namespace CollatzAlphabet
open Finset CollatzVisits CollatzConjecture
open CollatzPieces (tick tick_succ tick_strict)
open scoped Classical

variable {x i t r : ℕ} {V : Finset (List Bool)}

private lemma even_before_tick (ht : tick x t = i+1) : ordinaryBits x i = true := by
  obtain ⟨j,h|h⟩ := ordinary_represent x i
  · have hi : tick x j = i := h.1.symm
    have hj : j < t := (tick_strict x).lt_iff_lt.mp (by omega)
    have he := (tick_strict x).monotone (Nat.succ_le_of_lt hj)
    rw [tick_succ,hi,ht] at he
    have hp : Even (T^[j] x) := by split at he <;> first | assumption | omega
    rw [←hi,ordinary_tick]
    exact decide_eq_true hp
  exact decide_eq_true h.2.1

private lemma aligned_prefix (h : Tiled (ordinaryBits x) V 0 i r) :
    ∃ j : ℕ, tick x j = i+(ordinaryBits x i).toNat ∧
      Tiled (bits x) (insert [true] (readTiles V)) 0 j (r+1) := by
  obtain ⟨j,s,hj,he⟩ := h.decode (t:=0) (s:=false) (by simp)
  simp only [zero_add] at he
  have hw : readTiles V ⊆ insert [true] (readTiles V) := subset_insert _ _
  cases s with
  | true =>
    have hi := even_before_tick he
    exact ⟨j,by rw [hi]; exact he,hj.mono hw (Nat.le_succ _)⟩
  | false =>
    have hi : tick x j = i := by simpa using he
    cases hu : ordinaryBits x i with
    | false => exact ⟨j,by simpa using hi,hj.mono hw (Nat.le_succ _)⟩
    | true =>
      have hb : bits x j = true := by rw [←ordinary_tick,hi,hu]
      have hp : Even (T^[j] x) := of_decide_eq_true hb
      refine ⟨j+1,by simp [tick_succ,hi,hp],?_⟩
      have ha : Reads (bits x) j [true] := by
        intro d
        have hd : d.val = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ d.isLt)
        simpa [hd] using hb
      have hs : Tiled (bits x) (insert [true] (readTiles V)) j 1 1 :=
        .cons (mem_insert_self _ _) ha .nil
      exact (hj.mono hw le_rfl).append (by simpa using hs)

theorem RepeatedTiles.shortcut (h : RepeatedTiles (ordinaryBits x)) :
    RepeatedTiles (bits x) := by
  obtain ⟨q,hq⟩ := h
  refine ⟨q+q+1,?_⟩
  intro K
  obtain ⟨R,hR⟩ := hq (2*K+1)
  refine ⟨R+1,?_⟩
  intro N
  obtain ⟨B,hB,V,hv,hb,i,j,hij,ti,tj,hrep⟩ := hR (max N 1)
  refine ⟨B,by omega,insert [true] (readTiles V),?_,?_,?_⟩
  · apply (card_insert_le _ _).trans
    exact Nat.succ_le_succ ((card_union_le _ _).trans
      (Nat.add_le_add (card_image_le.trans hv) (card_image_le.trans hv)))
  · intro u hu
    rcases mem_insert.mp hu with rfl|hu
    · change 1 ≤ B
      omega
    rcases mem_union.mp hu with hu|hu
    · obtain ⟨w,hw,rfl⟩ := mem_image.mp hu
      exact (readTile_length _ _).trans (hb w hw)
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hu
    exact (readTile_length _ _).trans (hb w hw)
  · obtain ⟨u,hu,wu⟩ := aligned_prefix ti
    obtain ⟨v,hv,wv⟩ := aligned_prefix tj
    rw [Nat.succ_mul,mul_assoc] at hrep
    have ha : ordinaryBits x i = ordinaryBits x j := hrep 0 (by omega)
    rw [ha] at hu
    refine ⟨u,v,(tick_strict x).lt_iff_lt.mp (by omega),wu,wv,?_⟩
    have hd (d : ℕ) (hd : d < 2*(K*B)-1) :
        ordinaryBits (T^[u] x) d = ordinaryBits (T^[v] x) d := by
      rw [←ordinary_at,←ordinary_at,hu,hv,add_assoc,add_assoc]
      apply hrep
      cases ordinaryBits x j <;> simp only [Bool.toNat_false,Bool.toNat_true] <;> omega
    intro d hl
    rw [bits_at,bits_at]
    exact Rauzy.decode_prefix (w:=K*B) hd d hl

theorem no_ordinary_repeated_tiles (height : HeightLaw) {x : ℕ}
    (hi : Function.Injective (fun i : ℕ ↦ collatzStep^[i] x)) :
    ¬RepeatedTiles (ordinaryBits x) :=
  fun h ↦ no_repeated_tiles height (shortcut_injective_of_ordinary hi) h.shortcut

end CollatzAlphabet
