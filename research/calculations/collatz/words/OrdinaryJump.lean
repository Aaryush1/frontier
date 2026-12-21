import OrdinaryFactors
import JumpDef

/-!
# Factor jumps are invariant under the Collatz clock change

In each direction the dilation K can be retained. Only the input
slope, requested output slope and eventual threshold need rescaling.
-/

namespace CollatzAlphabet
open CollatzVisits CollatzConjecture

lemma ordinary_factor_double (x n : ℕ) :
    factors (ordinaryBits x) n ≤ 2*factors (bits x) n := by
  have hm := Rauzy.factors_mono (bits x) (Nat.sub_le n 1)
  have hu := ordinary_factor_le x n
  omega

theorem Jumps.ordinary {x : ℕ} (h : Jumps (bits x)) : Jumps (ordinaryBits x) := by
  intro C
  obtain ⟨K,hK,hj⟩ := h (3*C)
  refine ⟨K,hK,?_⟩
  intro R
  obtain ⟨m₀,hm⟩ := hj (3*R)
  refine ⟨2*m₀+2,?_⟩
  intro n hn hc
  let m := n/2
  have hlow : m₀ ≤ m := by unfold m;omega
  have h₁ : 2*m ≤ n := by unfold m;omega
  have h₂ : n ≤ 3*m := by unfold m;omega
  have bound (r : ℕ) : r*n ≤ 3*r*m :=
    (Nat.mul_le_mul_left r h₂).trans_eq (by ring)
  have h₃ : factors (bits x) m ≤ 3*C*m :=
    (shortcut_factor_le x m).trans
      ((Rauzy.factors_mono _ (by omega : 2*m-1 ≤ n)).trans (hc.trans (bound C)))
  apply ((bound R).trans (hm _ hlow h₃)).trans
  apply (shortcut_factor_le x (K*m)).trans
  apply Rauzy.factors_mono
  exact (Nat.sub_le _ _).trans ((show 2*(K*m) = K*(2*m) by ring).le.trans
    (Nat.mul_le_mul_left _ h₁))

theorem Jumps.shortcut {x : ℕ} (h : Jumps (ordinaryBits x)) : Jumps (bits x) := by
  intro C
  obtain ⟨K,hK,hj⟩ := h (2*C)
  refine ⟨K,hK,?_⟩
  intro R
  obtain ⟨n₀,hn₀⟩ := hj (2*R)
  refine ⟨n₀,?_⟩
  intro n hn hc
  have hh : factors (ordinaryBits x) n ≤ 2*C*n := by
    rw [mul_assoc]
    exact (ordinary_factor_double x n).trans (Nat.mul_le_mul_left _ hc)
  have ht := (hn₀ _ hn hh).trans (ordinary_factor_double x (K*n))
  rw [mul_assoc 2 R] at ht
  omega

theorem ordinary_jumps_iff (x : ℕ) : Jumps (ordinaryBits x) ↔ Jumps (bits x) :=
  ⟨Jumps.shortcut,Jumps.ordinary⟩

theorem ordinary_jumps_of_shortcut
    (h : ∀ x : ℕ, Function.Injective (fun i : ℕ => T^[i] x) → Jumps (bits x))
    {x : ℕ} (hx : Function.Injective (fun i : ℕ => collatzStep^[i] x)) :
    Jumps (ordinaryBits x) :=
  (h x (shortcut_injective_of_ordinary hx)).ordinary

end CollatzAlphabet
