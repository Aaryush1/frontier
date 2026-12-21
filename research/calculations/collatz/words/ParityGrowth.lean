import PrefixFour
import RoundPrefix
import OrdinaryPrefix
import Dichotomy

/-!
# Superlinear factor complexity on every nonrepeating Collatz trajectory

At every fixed slope the factor count eventually beats that slope
times the word length. In fact the witness blocks can be found in a
linearly long prefix, uniformly even in the starting value when its
bit length is at most a fixed multiple of the word length.
-/
namespace CollatzAlphabet
open Filter CollatzVisits CollatzConjecture

theorem shortcut_prefix : PrefixGrowth T bits :=
  prefix_of_four prefix_four

theorem ordinary_prefix : PrefixGrowth collatzStep ordinaryBits :=
  shortcut_prefix.ordinary

theorem shortcut_limit {x : ℕ}
    (hi : Function.Injective (fun n : ℕ => T^[n] x)) :
    Tendsto (fun n => (factors (bits x) n:ℝ) / n) atTop atTop :=
  shortcut_prefix.growth hi

theorem ordinary_limit {x : ℕ}
    (hi : Function.Injective (fun n : ℕ => collatzStep^[n] x)) :
    Tendsto (fun n => (factors (ordinaryBits x) n:ℝ) / n) atTop atTop :=
  ordinary_prefix.growth hi

private theorem no_limit_of_periodic {y : ℕ → Bool} {m p : ℕ} (hp : 0 < p)
    (he : ∀ n ≥ m, y (n+p) = y n) :
    ¬Tendsto (fun n => (factors y n:ℝ) / n) atTop atTop := by
  intro h
  obtain ⟨n,hn,hl⟩ := ((eventually_ge_atTop 1).and
    (h.eventually (eventually_gt_atTop (m+p:ℝ)))).exists
  have hp' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have ha : (factors y n:ℝ) ≤ (m+p:ℝ) := by exact_mod_cast periodic_factors hp he n
  exact hl.not_ge ((div_le_self (by positivity) hp').trans ha)

theorem ordinary_limit_iff (x : ℕ) :
    Tendsto (fun n => (factors (ordinaryBits x) n:ℝ) / n) atTop atTop ↔
      ¬ ∃ B : ℕ, ∀ n : ℕ, collatzStep^[n] x ≤ B := by
  rw [bounded_iff_repeat,not_not]
  refine ⟨?_,ordinary_limit⟩
  intro hl
  by_contra hi
  obtain ⟨m,p,hp,he⟩ := period_of_repeat hi
  exact no_limit_of_periodic (m:=m) (y:=ordinaryBits x) hp (fun n hn => by
    rw [ordinaryBits,ordinaryBits,he _ hn]) hl

theorem shortcut_limit_iff (x : ℕ) :
    Tendsto (fun n => (factors (bits x) n:ℝ) / n) atTop atTop ↔
      ¬ ∃ B : ℕ, ∀ n : ℕ, T^[n] x ≤ B := by
  rw [bounded_iff_repeat,not_not]
  refine ⟨?_,shortcut_limit⟩
  intro hl
  by_contra hi
  obtain ⟨m,p,hp,he⟩ := period_of_repeat hi
  exact no_limit_of_periodic (m:=m) (y:=bits x) hp (fun n hn => by
    rw [bits,bits,he _ hn]) hl

end CollatzAlphabet
