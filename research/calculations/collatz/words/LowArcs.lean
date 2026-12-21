import RauzyWalk

/-!
# A low Collatz state singles out its incoming marked arc

Consider the last right-special vertex before a low state. The vertex
and the next bit determine the parity path to that state, even if only
the first occurrence is known to avoid special vertices on the way.
The smaller of two start states remains smaller along the common path.
At a low state a sufficiently long parity block identifies both states.
-/

namespace CollatzAlphabet
open CollatzVisits Finset
open scoped Classical
variable {x w i j u : ℕ}

lemma state_bits (x w i : ℕ) :
    CollatzPieces.word w (T^[i] x) = Rauzy.word (bits x) w i := by
  funext j
  change decide (Even (T^[j.val] (T^[i] x))) = decide (Even (T^[i+j.val] x))
  rw [← Function.iterate_add_apply,Nat.add_comm]

lemma same_small_block (hx : Function.Injective (fun t : ℕ => T^[t] x))
    (hi : T^[i] x < 2^w) (hj : T^[j] x < 2^w)
    (he : block (bits x) i w = block (bits x) j w) : i = j := by
  apply hx
  apply CollatzPieces.word_injective hi hj
  rw [state_bits,state_bits]
  exact Rauzy.word_of_block he

lemma marked_distinct_tails (hx : Function.Injective (fun t : ℕ => T^[t] x))
    (a b : ℕ) (hab : a < b) : ∃ k, bits x (a+k) ≠ bits x (b+k) := by
  by_contra! h
  let w := T^[a] x + T^[b] x
  have hp := Nat.lt_two_pow_self (n:=w)
  have ha : T^[a] x < 2^w := (Nat.le_add_right _ _).trans_lt hp
  have hb : T^[b] x < 2^w := (Nat.le_add_left _ _).trans_lt hp
  exact hab.ne (same_small_block hx ha hb (Rauzy.block_ext fun k _ ↦ h k))

namespace Rauzy

def arcKey (y : ℕ → Bool) (w i : ℕ) : Letter × Bool :=
  (block y i w, y (i+w))

/-- Position u is reached from the marked start i before any further mark. -/
structure FromMark (y : ℕ → Bool) (w i u : ℕ) : Prop where
  le : i ≤ u
  start : block y i w ∈ special y w
  gap : ∀ k, i < k → k ≤ u → block y k w ∉ special y w

lemma last_mark {y : ℕ → Bool} {a : ℕ} (hw : 0 < w)
    (ha : ∀ i j : ℕ, i < j → ∃ k, y (i+k) ≠ y (j+k))
    (hu : a + factors y w ≤ u) :
    ∃ i, a ≤ i ∧ FromMark y w i u := by
  let X := (Icc a u).filter fun k => block y k w ∈ special y w
  obtain ⟨j,hj,hb,hs⟩ := hit_special hw ha a
  have hX : X.Nonempty :=
    ⟨j,mem_filter.mpr ⟨mem_Icc.mpr ⟨hj,hb.trans hu⟩,hs⟩⟩
  obtain ⟨hmem,hs⟩ := mem_filter.mp (X.max'_mem hX)
  obtain ⟨hl,hr⟩ := mem_Icc.mp hmem
  refine ⟨_,hl,hr,hs,fun k hk hku hsp ↦ ?_⟩
  exact hk.not_ge (X.le_max' k (mem_filter.mpr
    ⟨mem_Icc.mpr ⟨hl.trans hk.le,hku⟩,hsp⟩))

lemma FromMark.follow {y : ℕ → Bool} (h : FromMark y w i u)
    (he : arcKey y w i = arcKey y w j) (d : ℕ) (hd : i+d ≤ u) :
    block y (i+d) w = block y (j+d) w := by
  obtain ⟨hv,hb⟩ := Prod.mk.inj he
  induction d with
  | zero => exact hv
  | succ d ih =>
    rcases d.eq_zero_or_pos with rfl|hp
    · exact block_succ hv hb
    exact deterministic (ih (by omega)) (h.gap (i+d) (by omega) (by omega))

private lemma step_le {a b : ℕ} (hle : a ≤ b)
    (he : decide (Even a) = decide (Even b)) : T a ≤ T b := by
  have h : Even a ↔ Even b := by simpa using he
  unfold T
  by_cases ha : Even a
  · rw [if_pos ha,if_pos (h.mp ha)]
    omega
  rw [if_neg ha,if_neg (mt h.mpr ha)]
  omega

lemma FromMark.order (h : FromMark (bits x) w i u) (hw : 0 < w)
    (he : arcKey (bits x) w i = arcKey (bits x) w j)
    (hle : T^[j] x ≤ T^[i] x) (d : ℕ) (hd : i+d ≤ u) :
    T^[j+d] x ≤ T^[i+d] x := by
  induction d with
  | zero => exact hle
  | succ d ih =>
    rw [← Nat.add_assoc,← Nat.add_assoc,Function.iterate_succ_apply',
      Function.iterate_succ_apply']
    apply step_le (ih (by omega))
    exact block_at (h.follow he d (by omega)).symm hw

lemma FromMark.low_min (h : FromMark (bits x) w i u)
    (hx : Function.Injective (fun t : ℕ => T^[t] x)) (hw : 0 < w)
    (he : arcKey (bits x) w i = arcKey (bits x) w j)
    (hle : T^[j] x ≤ T^[i] x) (hu : T^[u] x < 2^w) : i = j := by
  have hleu := h.le
  have hb := h.follow he (u-i) (by omega)
  have hh := h.order hw he hle (u-i) (by omega)
  rw [Nat.add_sub_of_le h.le] at hb hh
  have := same_small_block hx hu (hh.trans_lt hu) hb
  omega

/-- Each key supports at most one occurrence containing any low state.
The low offsets within two occurrences may be completely different. -/
theorem low_unique {v : ℕ} (hx : Function.Injective (fun t : ℕ => T^[t] x))
    (hw : 0 < w) (hi : FromMark (bits x) w i u) (hj : FromMark (bits x) w j v)
    (hu : T^[u] x < 2^w) (hv : T^[v] x < 2^w)
    (he : arcKey (bits x) w i = arcKey (bits x) w j) : i = j := by
  rcases le_total (T^[j] x) (T^[i] x) with h|h
  · exact hi.low_min hx hw he h hu
  exact (hj.low_min hx hw he.symm h hv).symm

end Rauzy
end CollatzAlphabet
