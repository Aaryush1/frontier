import LowArcs

/-!
# Low-arc uniqueness in a finite agreement interval

The extended binary sequence used for parsing need agree with the
trajectory only through the two compared offsets and their windows.
The trajectory is assumed injective on that finite interval only.
-/

namespace CollatzAlphabet
open CollatzVisits Finset
open scoped Classical
variable {x N w i j u : ℕ} {z : ℕ → Bool}

structure TracePrefix (x N : ℕ) (z : ℕ → Bool) : Prop where
  match_bits : ∀ k < N, z k = bits x k
  inj : Set.InjOn (fun k => T^[k] x) (Set.Iic N)

namespace TracePrefix

lemma same_block (h : TracePrefix x N z) (hi : i+w ≤ N) :
    block z i w = block (bits x) i w := by
  unfold block
  congr 1
  funext k
  exact h.match_bits (i+k.val) (by omega)

lemma same_small (h : TracePrefix x N z) (hbi : i+w ≤ N) (hbj : j+w ≤ N)
    (hi : T^[i] x < 2^w) (hj : T^[j] x < 2^w)
    (he : block z i w = block z j w) : i = j := by
  apply h.inj (Set.mem_Iic.mpr (by omega)) (Set.mem_Iic.mpr (by omega))
  apply CollatzPieces.word_injective hi hj
  rw [state_bits,state_bits]
  rw [h.same_block hbi,h.same_block hbj] at he
  exact Rauzy.word_of_block he

private lemma step {a b : ℕ} (hle : a ≤ b)
    (he : decide (Even a) = decide (Even b)) : T a ≤ T b := by
  have h : Even a ↔ Even b := by simpa using he
  by_cases ha : Even a
  · have := peel_even ha
    have := peel_even (h.mp ha)
    omega
  have := peel_odd ha
  have := peel_odd (mt h.mpr ha)
  omega

open Rauzy in
lemma order (h : TracePrefix x N z) (hi : FromMark z w i u) (hw : 0 < w)
    (he : arcKey z w i = arcKey z w j)
    (hle : T^[j] x ≤ T^[i] x) (d : ℕ) (hd : i+d ≤ u)
    (hbi : i+d ≤ N) (hbj : j+d ≤ N) :
    T^[j+d] x ≤ T^[i+d] x := by
  induction d with
  | zero => exact hle
  | succ d ih =>
    rw [← Nat.add_assoc,← Nat.add_assoc,Function.iterate_succ_apply',
      Function.iterate_succ_apply']
    apply step (ih (by omega) (by omega) (by omega))
    change bits x (j+d) = bits x (i+d)
    rw [← h.match_bits _ (by omega),← h.match_bits _ (by omega)]
    exact block_at (k:=0) (i:=j+d) (j:=i+d) (hi.follow he d (by omega)).symm hw

open Rauzy in
lemma low_min (h : TracePrefix x N z) (hi : FromMark z w i u)
    (hw : 0 < w) (hb : u+j+w ≤ N) (he : arcKey z w i = arcKey z w j)
    (hle : T^[j] x ≤ T^[i] x) (hu : T^[u] x < 2^w) : i = j := by
  have hleu := hi.le
  have hf := hi.follow he (u-i) (by omega)
  have hh := h.order hi hw he hle (u-i) (by omega) (by omega) (by omega)
  rw [Nat.add_sub_of_le hi.le] at hf hh
  have := h.same_small (by omega) (by omega) hu (hh.trans_lt hu) hf
  omega

open Rauzy in
theorem low_unique {v : ℕ} (h : TracePrefix x N z)
    (hw : 0 < w) (hb : u+v+w ≤ N) (hi : FromMark z w i u) (hj : FromMark z w j v)
    (hu : T^[u] x < 2^w) (hv : T^[v] x < 2^w)
    (he : arcKey z w i = arcKey z w j) : i = j := by
  have := hi.le
  have := hj.le
  rcases le_total (T^[j] x) (T^[i] x) with hle|hle
  · exact h.low_min hi hw (by omega) he hle hu
  exact (h.low_min hj hw (by omega) he.symm hle hv).symm

/-- Transfer the marked parse back to the actual finite parity prefix. -/
lemma parses {V : Finset Letter} {a t s : ℕ} (h : TracePrefix x N z)
    (p : Parses z V a t s) (hb : a+t ≤ N) : Parses (bits x) V a t s := by
  induction p with
  | nil => exact .nil
  | @one a t p hp ht hd hv rep =>
    have hpt := Nat.le_of_dvd ht hd
    rw [h.same_block (by omega : a+p ≤ N)] at hv
    refine .one hp ht hd hv ?_
    intro i hi
    have := Nat.mod_le i p
    rw [← h.match_bits _ (by omega),← h.match_bits _ (by omega)]
    exact rep i hi
  | append _ _ ih₁ ih₂ => exact .append (ih₁ (by omega)) (ih₂ (by omega))

end TracePrefix
end CollatzAlphabet
