import DigitClock

/-!
# Sparse ternary nonunits form a bounded cluster

A multiple of three can only have arisen by halving. Thus two such
states on the same trajectory differ by a pure power of two. Scaling
both by a large power of three preserves their ternary digit sums and
the entire halving path, so the spacing theorem bounds their time gap.
-/

namespace CollatzAlphabet.Digits
open CollatzVisits CollatzConjecture Finset
open scoped Classical
noncomputable section

lemma lift_weight (a x : ℕ) : weight 3 (3^a*x) = weight 3 x := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [pow_succ',mul_assoc,weight_step (by decide : 1 < 3)]
    simpa using ih

lemma halve (t x : ℕ) : T^[t] (2^t*x) = x := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ',mul_assoc,Function.iterate_succ_apply]
    have he : T (2*(2^t*x)) = 2^t*x := by simp [T]
    rw [he,ih]

theorem bounded_doublings (r : ℕ) :
    ∃ B : ℕ, ∀ y t : ℕ, 0 < y → weight 3 y ≤ r → weight 3 (2^t*y) ≤ r → t ≤ B := by
  obtain ⟨B,hB⟩ := spacing r 1
  refine ⟨B,?_⟩
  intro y t hy hu hv
  let x := 3^(2*t)*(2^t*y)
  have he : T^[t] x = 3^(2*t)*y := by
    unfold x
    rw [mul_left_comm,halve]
  apply hB x t
  · apply Or.inl
    rw [he]
    exact ⟨(lift_weight (2*t) _).le.trans hv,(lift_weight (2*t) _).le.trans hu⟩
  rw [one_mul]
  apply Nat.le_log_of_pow_le (by decide)
  exact (Nat.pow_le_pow_left (by decide : 2 ≤ 3) _).trans (Nat.le_mul_of_pos_right _ (by positivity))

def Backward (f : ℕ → ℕ) : Prop :=
  ∀ y, 3 ∣ f y → y = 2*f y ∧ 3 ∣ y

lemma backward_shortcut : Backward T := by
  intro y h
  by_cases he : Even y
  · have := peel_even he
    omega
  have := peel_odd he
  omega

lemma backward_ordinary : Backward collatzStep := by
  intro y h
  by_cases he : Even y
  · rw [Nat.even_iff] at he
    simp only [collatzStep,if_pos (Nat.even_iff.mpr he)] at h ⊢
    omega
  rw [collatzStep,if_neg he] at h
  omega

variable {f : ℕ → ℕ} {x t r N B : ℕ}

lemma Backward.chain (h : Backward f) (ht : 3 ∣ f^[t] x) :
    x = 2^t*f^[t] x ∧ 3 ∣ x := by
  induction t with
  | zero => exact ⟨by simp,ht⟩
  | succ t ih =>
    rw [Function.iterate_succ_apply'] at ht ⊢
    obtain ⟨he,hf⟩ := h _ ht
    obtain ⟨hi,hx⟩ := ih hf
    exact ⟨hi.trans (by rw [pow_succ,mul_assoc,← he]),hx⟩

def nonunits (f : ℕ → ℕ) (r x N : ℕ) :=
  (range N).filter fun i => 3 ∣ f^[i] x ∧ weight 3 (f^[i] x) ≤ r

lemma Backward.cluster (h : Backward f)
    (hB : ∀ y t : ℕ, 0 < y → weight 3 y ≤ r → weight 3 (2^t*y) ≤ r → t ≤ B)
    (hx : 0 < x) : #(nonunits f r x N) ≤ B+1 := by
  let S := nonunits f r x N
  by_cases hS : S = ∅
  · change #S ≤ _
    simp [hS]
  have hn := nonempty_iff_ne_empty.mpr hS
  let i := S.min' hn
  have hi : i ∈ S := min'_mem S hn
  have hsub : S ⊆ Icc i (i+B) := by
    intro j hj
    have hij : i ≤ j := min'_le _ _ hj
    obtain ⟨h₃,hj'⟩ := (mem_filter.mp hj).2
    have he : f^[j-i] (f^[i] x) = f^[j] x := by
      rw [← Function.iterate_add_apply,Nat.sub_add_cancel hij]
    have hu : f^[i] x = 2^(j-i)*f^[j] x := by
      have hc := h.chain (x:=f^[i] x) (t:=j-i) (by rw [he]; exact h₃)
      rw [he] at hc
      exact hc.1
    have hp : 0 < f^[j] x := Nat.pos_of_ne_zero (by
      intro hz
      have := (h.chain h₃).1
      rw [hz,mul_zero] at this
      omega)
    have hv := hB _ (j-i) hp hj' (by rw [← hu]; exact (mem_filter.mp hi).2.2)
    exact mem_Icc.mpr ⟨hij,by omega⟩
  exact (card_le_card hsub).trans (by rw [Nat.card_Icc]; omega)

end
end CollatzAlphabet.Digits
