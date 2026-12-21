import TernarySupport

/-!
# Testing the first ternary digit against an independent residue
-/
open Finset Real CollatzConjecture
namespace CollatzVisits.Transfer
open CollatzVisits.Twins
noncomputable section


open Filter Topology
open scoped Classical
variable {M X x y z j k d n R : ℕ}

variable {μ : BarrierLaw} {B : ℕ} {ε : ℝ}

lemma third_rule (h : 3 ∣ d) (hr : k < 3) :
    d ≤ 3 * ruleCount d (fun i ↦ i%3 = k) := by
  obtain ⟨t,rfl⟩ := h
  apply Nat.mul_le_mul_left 3
  have hh : #(range t) ≤ ruleCount (3*t) (fun i ↦ i%3 = k) := by
    apply card_le_card_of_injOn (fun i ↦ 3*i+k)
    · intro i hi
      have := mem_range.mp hi
      simp only [mem_coe,mem_filter,mem_range]
      omega
    exact fun i _ j _ e ↦ Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3) (Nat.add_right_cancel e)
  rwa [card_range] at hh

lemma third_rule_weight (hp : 0 < d) (h : 3 ∣ d) (hr : k < 3) :
    (1:ℝ)/3 ≤ (ruleCount d (fun i ↦ i%3 = k) : ℝ)/d := by
  rw [div_le_div_iff₀ (by norm_num) (by positivity),one_mul,mul_comm]
  exact_mod_cast third_rule h hr

lemma Balanced.third (s : FirstLaw M μ) (he : Balanced M j d B μ ε)
    (hm : 0 < M) (hd : 0 < d) (h : 3 ∣ d) (c : ℕ → ℕ) (hc : ∀ v, c v < 3) :
    (1 - μ {none})/3 ≤ ε + μ (onLanding (fun y ↦ y%3 = c (y%3^j))) := by
  let E (a : ℕ × ℕ) (r : ℕ) := r%3 = c a.1
  let g := fun _ : ℕ ↦ 0
  have e := (abs_le.mp (he g (const_cuts B 0) E)).1
  unfold bias at e
  have eq : eventFor d (marked j g) E = onLanding (fun y ↦ y%3 = c (y%3^j)) := by
    simp only [eventFor,E,marked,Nat.mod_mod_of_dvd _ h]
  rw [eq] at e
  have a : (1-μ {none})/3 ≤ independent M d μ (marked j g) E := by
    rw [←s.mass hm,s.mean_event]
    unfold independent meanAt
    rw [sum_div]
    apply sum_le_sum
    intro y _
    rw [mul_div_assoc,if_pos trivial]
    exact mul_le_mul_of_nonneg_left (third_rule_weight hd h (hc _)) (s.positive _)
  linarith

lemma Balanced.multiple (s : FirstLaw M μ) (he : Balanced M j d B μ ε)
    (hm : 0 < M) (hd : 0 < d) (h : 3 ∣ d) :
    (1 - μ {none})/3 ≤ ε + μ byThree := by
  simpa [byThree,Nat.dvd_iff_mod_eq_zero] using
    (he.third s hm hd h (fun _ ↦ 0) (fun _ ↦ by decide))

lemma Balanced.ternary_conflict (s : FirstLaw M μ) (he : Balanced M j d B μ ε)
    (hm : 0 < M) (hd : 0 < d) (h : 3 ∣ d) (hj : 0 < j) :
    (1 - μ {none})/3 ≤ ε := by
  let c (v : ℕ) := (v+1)%3
  have a := he.third s hm hd h c (fun _ ↦ Nat.mod_lt _ (by decide))
  have ha : (fun y : ℕ ↦ y%3 = c (y%3^j)) = fun _ ↦ False := by
    funext y
    have e := Nat.mod_mod_of_dvd y (dvd_pow_self 3 hj.ne')
    unfold c
    exact propext (iff_false_intro (by omega))
  rw [ha,s.mean_event] at a
  simpa [meanAt] using a

lemma Balanced.limit_conflict (he : Balanced M j d B (entrance M) ε)
    (hm : 0 < M) (hd : 0 < d) (h : 3 ∣ d) :
    (1 - entrance M {none})/3 ≤ ε := by
  have c := he.multiple (show FirstLaw M (entrance M) from limit_first M) hm hd h
  simpa only [three_null,add_zero] using c


end
end CollatzVisits.Transfer
