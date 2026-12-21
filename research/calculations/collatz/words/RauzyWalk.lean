import BinaryFactors

/-!
# Forced walks in a Rauzy graph

A repeated factor on a walk entirely avoiding right-special factors
forces two infinite tails to coincide. Consequently a walk must encounter
a right-special factor within the total number of vertices. A complete
arc between them is specified by its starting vertex and the next bit.
-/

namespace CollatzAlphabet.Rauzy
open Finset
open scoped Classical
noncomputable section

variable {y : ℕ → Bool} {w i j a b : ℕ}

lemma repeated_forces_tail (hw : 0 < w) (hij : i < j)
    (he : block y i w = block y j w)
    (hs : ∀ k, i ≤ k → k ≤ j → block y k w ∉ special y w) :
    ∀ d : ℕ, y (i+d) = y (j+d) := by
  have follow (d : ℕ) : block y (i+d) w = block y (j+d) w ∧
      block y (i+d) w ∉ special y w := by
    induction d using Nat.strong_induction_on with
    | h d ih =>
      cases d with
      | zero => exact ⟨he,hs i le_rfl hij.le⟩
      | succ d =>
        obtain ⟨he',hs'⟩ := ih d (by omega)
        refine ⟨deterministic he' hs',?_⟩
        by_cases hd : i+(d+1) ≤ j
        · exact hs _ (by omega) hd
        let u := i+(d+1)-j
        obtain ⟨h₁,h₂⟩ := ih u (by unfold u;omega)
        rw [show i+d.succ = j+u by unfold u;omega,← h₁]
        exact h₂
  intro d
  simpa only [Nat.add_zero] using block_at (follow d).1 hw

theorem hit_special (hw : 0 < w) (ha : ∀ i j : ℕ, i < j → ∃ k, y (i+k) ≠ y (j+k))
    (i : ℕ) : ∃ j, i ≤ j ∧ j ≤ i+factors y w ∧ block y j w ∈ special y w := by
  by_contra! h
  let M := factors y w
  have hc : #(occurrences y w) < #(range (M+1)) := by
    rw [card_range,occurrence_count]
    exact Nat.lt_succ_self _
  obtain ⟨a,ha',b,hb',hab,he⟩ := exists_ne_map_eq_of_card_lt_of_maps_to hc
    (f:=fun d => word y w (i+d)) (fun d _ => word_mem _ _ _)
  have bad {x z : ℕ} (hz : z < M+1) (hxz : x < z)
      (he : word y w (i+x) = word y w (i+z)) : False := by
    obtain ⟨k,hk⟩ := ha (i+x) (i+z) (by omega)
    exact hk (repeated_forces_tail hw (by omega) (block_of_word he)
      (fun u hu hv => h u (by omega) (by unfold M at hz;omega)) k)
  rcases hab.lt_or_gt with hh|hh
  · exact bad (mem_range.mp hb') hh he
  · exact bad (mem_range.mp ha') hh he.symm

structure Arc (y : ℕ → Bool) (w i j : ℕ) : Prop where
  lt : i < j
  start : block y i w ∈ special y w
  finish : block y j w ∈ special y w
  inside : ∀ k, i < k → k < j → block y k w ∉ special y w

lemma Arc.bound (h : Arc y w i j) (hw : 0 < w)
    (ha : ∀ i j : ℕ, i < j → ∃ k, y (i+k) ≠ y (j+k)) :
    j-i ≤ factors y w+1 := by
  obtain ⟨k,hk,hu,hs⟩ := hit_special hw ha (i+1)
  have := h.inside k hk
  by_contra! hh
  exact this (by omega) hs

lemma Arc.follow (h : Arc y w i j) (he : block y i w = block y a w)
    (hb : y (i+w) = y (a+w)) (d : ℕ) (hd : d ≤ j-i) :
    block y (i+d) w = block y (a+d) w := by
  induction d with
  | zero => exact he
  | succ d ih =>
    rcases d.eq_zero_or_pos with rfl|hp
    · exact block_succ he hb
    exact deterministic (ih (by omega)) (h.inside (i+d) (by omega) (by omega))

lemma Arc.shorter (h : Arc y w i j) (h' : Arc y w a b)
    (he : block y i w = block y a w) (hb : y (i+w) = y (a+w)) :
    j-i ≤ b-a := by
  by_contra! hh
  have hab := h'.lt
  have hf := h.follow he hb (b-a) hh.le
  rw [Nat.add_sub_of_le hab.le] at hf
  apply h.inside (i+(b-a)) (by omega) (by omega)
  rw [hf]
  exact h'.finish

lemma Arc.unique (h : Arc y w i j) (h' : Arc y w a b) (hw : 0 < w)
    (he : block y i w = block y a w) (hb : y (i+w) = y (a+w)) :
    block y i (j-i) = block y a (b-a) := by
  have hlen := Nat.le_antisymm (h.shorter h' he hb) (h'.shorter h he.symm hb.symm)
  rw [← hlen]
  apply block_ext
  intro k hk
  simpa only [Nat.add_zero] using block_at (h.follow he hb k hk.le) hw

end
end CollatzAlphabet.Rauzy
