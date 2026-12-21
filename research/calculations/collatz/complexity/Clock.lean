import Rotate
import MergeBarrier

/-!
# The ordinary and shortcut clocks

The j-th shortcut input is read at ordinary time j + odds(j). A segment
boundary can fall inside a combined odd step, so we keep track of the
possible one-step overshoot.
-/
namespace CollatzPieces
open CollatzConjecture CollatzVisits

def tick (x j : ℕ) := j + odds j x

@[simp] lemma tick_zero (x : ℕ) : tick x 0 = 0 := by simp [tick]

lemma read_tick (x i : ℕ) : collatzStep^[tick x i] x = T^[i] x :=
  ordinary i x

lemma tick_succ (x i : ℕ) :
    tick x (i+1) = tick x i + 1 + if Even (T^[i] x) then 0 else 1 := by
  unfold tick
  rw [odds_last]; omega

lemma tick_strict (x : ℕ) : StrictMono (tick x) := by
  apply strictMono_nat_of_lt_succ
  intro i
  rw [tick_succ]; omega

lemma tick_add (x i j : ℕ) : tick x (i+j) = tick x i + tick (T^[i] x) j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [← Nat.add_assoc,tick_succ,ih,tick_succ _ j, Nat.add_comm i j,
      Function.iterate_add_apply]
    omega

lemma tick_lower (x i : ℕ) : i ≤ tick x i := Nat.le_add_right _ _
lemma tick_upper (x i : ℕ) : tick x i ≤ 2*i := by
  unfold tick
  have := CollatzVisits.odds_le i x
  omega

/-- t is an ordinary word length and k the number of shortcut inputs
read strictly before time t. -/
structure Cut (x t k : ℕ) : Prop where
  before : ∀ i < k, tick x i < t
  end_ge : t ≤ tick x k

variable {x t k u v p q j : ℕ}

lemma chooseCut (x t : ℕ) : ∃ k, Cut x t k := by
  let h : ∃ k, t ≤ tick x k := ⟨t,tick_lower x t⟩
  exact ⟨Nat.find h,fun _ hi => lt_of_not_ge (Nat.find_min h hi),Nat.find_spec h⟩

lemma Cut.mono (h : Cut x u j) (h' : Cut x t k) (hle : u ≤ t) : j ≤ k := by
  by_contra! hc
  exact (h.before k hc).not_ge (hle.trans h'.end_ge)

lemma Cut.exact (h : tick x k = t) : Cut x t k :=
  ⟨fun _ hi => ((tick_strict x) hi).trans_eq h,h.ge⟩

lemma Cut.length (h : Cut x t k) : k ≤ t ∧ t ≤ 2*k := by
  refine ⟨?_,h.end_ge.trans (tick_upper x k)⟩
  by_contra! hc
  exact (h.before t hc).not_ge (tick_lower x t)

lemma Cut.excess (h : Cut x t k) : ∃ e ≤ 1, tick x k = t+e := by
  have hl := h.end_ge
  refine ⟨tick x k - t,?_,by omega⟩
  cases k with
  | zero => simp
  | succ k =>
    have hi := h.before k (Nat.lt_succ_self _)
    rw [tick_succ]
    split <;> omega

lemma Cut.tail (a : Cut x u j) (b : Cut x (u+v) k) {e : ℕ}
    (h : tick x j = u+e) : Cut (T^[j] x) (v-e) (k-j) := by
  have hj := a.mono b (Nat.le_add_right _ _)
  constructor
  · intro i hi
    have hh := b.before (j+i) (by omega)
    rw [tick_add,h] at hh
    omega
  · have hh := b.end_ge
    have hh' := tick_add x j (k-j)
    rw [Nat.add_sub_of_le hj,h] at hh'
    omega

/-- A period in the ordinary parity word, in shift notation. -/
def RawRepeats (x t p : ℕ) :=
  ∀ i, p+i < t → (Even (collatzStep^[p+i] x) ↔ Even (collatzStep^[i] x))

lemma RawRepeats.suffix (h : RawRepeats x t p) (d : ℕ) :
    RawRepeats (collatzStep^[d] x) (t-d) p := by
  intro i hi
  rw [← Function.iterate_add_apply,← Function.iterate_add_apply,Nat.add_assoc]
  exact h _ (by omega)

/-- A period whose first copy ends on a shortcut input. -/
lemma RawRepeats.aligned (h : RawRepeats x t p) (c : Cut x t k)
    (hq : tick x q = p) (hp : 0 < p) : Repeats x k q := by
  have qpos : 0 < q := by by_contra! e; rw [Nat.eq_zero_of_le_zero e,tick_zero] at hq; omega
  have step (i : ℕ) (hi : q+i < k) :
      tick x (q+i) = p + tick x i ∧ (Even (T^[q+i] x) ↔ Even (T^[i] x)) := by
    induction i with
    | zero =>
      have he := c.before _ hi
      simp only [Nat.add_zero,hq] at he
      refine ⟨by simp [hq],?_⟩
      have hp' := h 0 (by omega)
      rw [← hq, Nat.add_zero,read_tick] at hp'
      exact hp'
    | succ i ih =>
      obtain ⟨he,hr⟩ := ih (by omega)
      have hh : tick x (q+(i+1)) = p+tick x (i+1) := by
        rw [← Nat.add_assoc,tick_succ,tick_succ x i,he]
        simp only [hr]
        omega
      refine ⟨hh,?_⟩
      have hc := c.before _ hi
      rw [hh] at hc
      have ht := h _ hc
      rw [← hh,read_tick,read_tick] at ht
      exact ht
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hi
    by_cases he : i < q
    · rw [Nat.mod_eq_of_lt he]
    let a := i-q
    have e : q+a = i := by unfold a; omega
    have hstep := (step a (by omega)).2
    have em : i%q = a%q := by rw [← e,Nat.add_mod]; simp
    rw [e] at hstep
    rw [em]
    exact hstep.trans (ih a (by omega) (by omega))

end CollatzPieces
