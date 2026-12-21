import BinaryFactors
import Clock

/-!
# Reading parity in the two Collatz clocks

Encoding an odd shortcut input inserts a forced even step. A block of
w shortcut inputs determines at least w ordinary inputs. Conversely
2w−1 ordinary inputs suffice to decode w shortcut inputs when the block
starts on the shortcut clock.
-/

namespace CollatzAlphabet
open CollatzConjecture CollatzVisits
open CollatzPieces (tick read_tick tick_succ tick_strict tick_lower tick_upper)

def ordinaryBits (x i : ℕ) : Bool := decide (Even (collatzStep^[i] x))

lemma ordinary_tick (x i : ℕ) : ordinaryBits x (tick x i) = bits x i := by
  rw [ordinaryBits,read_tick,bits]

lemma ordinary_at (x i k : ℕ) :
    ordinaryBits x (tick x i+k) = ordinaryBits (T^[i] x) k := by
  unfold ordinaryBits
  rw [Nat.add_comm,Function.iterate_add_apply,read_tick]

lemma bits_at (x i k : ℕ) : bits x (i+k) = bits (T^[i] x) k := by
  unfold bits
  rw [Nat.add_comm,Function.iterate_add_apply]

lemma shortcut_injective_of_ordinary {x : ℕ}
    (h : Function.Injective (fun i : ℕ => collatzStep^[i] x)) :
    Function.Injective (fun i : ℕ => T^[i] x) := by
  intro i j he
  apply (tick_strict x).injective
  apply h
  simpa only [read_tick] using he

namespace Rauzy
variable {x y i j w : ℕ}

private lemma advance_clock (ht : tick x i = tick y i) (hb : bits x i = bits y i) :
    tick x (i+1) = tick y (i+1) := by
  have he : Even (T^[i] x) ↔ Even (T^[i] y) := by simpa [bits] using hb
  simp only [tick_succ,ht,he]

lemma decode_prefix (h : ∀ k < 2*w-1, ordinaryBits x k = ordinaryBits y k) :
    ∀ k < w, bits x k = bits y k := by
  have step (k : ℕ) (hk : k < w) (ht : tick x k = tick y k) : bits x k = bits y k := by
    rw [← ordinary_tick,← ordinary_tick,← ht]
    exact h _ (by have := tick_upper x k;omega)
  have hs (k : ℕ) (hk : k ≤ w) : tick x k = tick y k := by
    induction k with
    | zero => simp
    | succ k ih =>
      have ht := ih (by omega)
      exact advance_clock ht (step k hk ht)
  exact fun k hk => step k hk (hs k hk.le)

private lemma one_aligned (h : ∀ k < w, bits x k = bits y k) (hk : i < w)
    (ht : i = tick x j) : ordinaryBits x i = ordinaryBits y i := by
  have hj : j < w := (tick_lower x j).trans_lt (ht ▸ hk)
  have hs (k : ℕ) (hk : k ≤ w) : tick x k = tick y k := by
    induction k with
    | zero => simp
    | succ k ih => exact advance_clock (ih (by omega)) (h k hk)
  rw [ht,ordinary_tick,hs j hj.le,ordinary_tick,h j hj]

lemma encode_prefix (h : ∀ k < w, bits x k = bits y k) :
    ∀ k < w, ordinaryBits x k = ordinaryBits y k := by
  intro k hk
  obtain ⟨i,hi|hi⟩ := ordinary_represent x k
  · exact one_aligned h hk hi.1
  obtain ⟨j,hj|hj⟩ := ordinary_represent y k
  · exact (one_aligned (fun k hk => (h k hk).symm) hk hj.1).symm
  simp [ordinaryBits,hi.2.1,hj.2.1]

lemma decode_word
    (h : word (ordinaryBits x) (2*w-1) (tick x i) =
         word (ordinaryBits x) (2*w-1) (tick x j)) :
    word (bits x) w i = word (bits x) w j := by
  have hh (k : ℕ) (hk : k < 2*w-1) :
      ordinaryBits (T^[i] x) k = ordinaryBits (T^[j] x) k := by
    rw [← ordinary_at,← ordinary_at]
    exact congrFun h ⟨k,hk⟩
  funext k
  simp only [word,bits_at]
  exact decode_prefix hh k.val k.isLt

lemma encode_word (h : word (bits x) w i = word (bits x) w j) :
    word (ordinaryBits x) w (tick x i) = word (ordinaryBits x) w (tick x j) := by
  have hh (k : ℕ) (hk : k < w) : bits (T^[i] x) k = bits (T^[j] x) k := by
    rw [← bits_at,← bits_at]
    exact congrFun h ⟨k,hk⟩
  funext k
  simp only [word,ordinary_at]
  exact encode_prefix hh k.val k.isLt

end Rauzy
end CollatzAlphabet
