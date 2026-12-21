import LatticePressure
/-!
# Periodic continuation of trajectory weights

For a trajectory eventually on a nontrivial cycle, continue its logarithmic
cost backwards from the point of entry, using only the cycle. The resulting
positive weight agrees exactly with the actual weight from entry onwards.
-/
open CollatzVisits Finset Real Filter
open scoped Topology Classical
namespace CollatzLattice
noncomputable section

def Basin (x : ℕ) : Prop := ∃ i : ℕ, 2 < T^[i] x ∧ OnLoop (T^[i] x)

namespace Basin

variable {x : ℕ} (h : Basin x)

def entry : ℕ := Nat.find h

lemma high : 2 < T^[h.entry] x := (Nat.find_spec h).1

lemma periodic : OnLoop (T^[h.entry] x) := (Nat.find_spec h).2

include h in
lemma large (k : ℕ) : 2 < T^[k] x := by
  rcases le_total h.entry k with hle | hle
  · obtain ⟨p,hp,he⟩ := h.periodic
    obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le hle
    rw [add_comm,Function.iterate_add_apply]
    exact loop_large h.high hp he _
  by_contra! ht
  have hh := tiny ht (h.entry-k)
  rw [←Function.iterate_add_apply,Nat.sub_add_cancel hle] at hh
  exact h.high.not_ge hh

include h in
lemma positive : 0 < x := lt_trans (by decide : 0<2) (h.large 0)

lemma entry_cost : cost h.entry x ≤ 133 := by
  apply cost_simple h.positive
  by_contra hn
  obtain ⟨i,j,hij,hje,he⟩ := repeats hn
  exact Nat.find_min h (hij.trans hje) ⟨h.large i,loop_of_repeat he hij⟩

def period : ℕ := (best_period h.periodic).choose

lemma pos : 0 < h.period := (best_period h.periodic).choose_spec.1

lemma closes : T^[h.period] (T^[h.entry] x) = T^[h.entry] x :=
  (best_period h.periodic).choose_spec.2.1

def base : ℝ := cost h.period (T^[h.entry] x)

lemma base_le : h.base ≤ 133 :=
  cost_simple (orbit_pos h.positive _) (best_period h.periodic).choose_spec.2.2

def rate : ℝ := h.base / h.period

lemma base_eq : h.base = h.period * h.rate := by
  have hp := h.pos
  rw [rate]
  field_simp

lemma mean : Mean h.rate := ⟨_,_,h.high,h.pos,h.closes,h.base_eq⟩

def continuation (k : ℕ) : ℝ := cost (h.period*h.entry + k) x - h.entry*h.base

lemma advance (r j : ℕ) (hr : h.entry ≤ r) :
    cost (h.period*j + r) x = cost r x + j*h.base := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hr
  rw [show h.period*j + (h.entry+t) = h.entry+(h.period*j+t) by omega,cost_add,cost_add,
    cost_blocks h.closes j,iter_loop h.closes,cost_add]
  unfold base
  ring

lemma agrees {k : ℕ} (hk : h.entry ≤ k) : h.continuation k = cost k x := by
  rw [continuation,h.advance k h.entry hk,add_sub_cancel_right]

lemma before {k : ℕ} (hk : k ≤ h.entry) : h.continuation k ≤ 133 := by
  apply le_trans _ h.entry_cost
  have ha := h.agrees (le_refl h.entry)
  rw [←ha,continuation,continuation]
  have hb : cost (h.period*h.entry+k) x ≤ cost (h.period*h.entry+h.entry) x :=
    cost_mono x (by omega)
  linarith

lemma cycle (k j : ℕ) :
    h.continuation (h.period*j + k) = h.continuation k + j*h.base := by
  have hi : h.entry ≤ h.period*h.entry + k := by
    have ht := Nat.mul_le_mul_right h.entry (show 1 ≤ h.period from h.pos)
    omega
  rw [continuation,continuation,add_left_comm _ (h.period*j),h.advance _ j hi]
  ring

lemma profile (k : ℕ) :
    h.continuation k = k*h.rate + (h.continuation (k%h.period) - ((k%h.period:ℕ):ℝ)*h.rate) := by
  have hh := h.cycle (k%h.period) (k/h.period)
  rw [Nat.div_add_mod k h.period,h.base_eq] at hh
  have hr : ((h.period:ℝ)*(k/h.period:ℕ) + (k%h.period:ℕ)) = k := by
    exact_mod_cast Nat.div_add_mod k h.period
  rw [hh]
  linear_combination h.rate * hr

lemma phase_le (k : ℕ) :
    h.continuation (k%h.period) - ((k%h.period:ℕ):ℝ)*h.rate ≤ 266 := by
  have hp := h.mean.pos
  refine le_trans (sub_le_self _ (by positivity : 0 ≤ ((k%h.period:ℕ):ℝ)*h.rate)) ?_
  rcases le_total (k%h.period) h.entry with hle | hle
  · exact (h.before hle).trans (by norm_num)
  rw [h.agrees hle]
  have hk : k%h.period ≤ h.entry+h.period := by
    have hm := Nat.mod_lt k h.pos
    omega
  refine le_trans (cost_mono x hk) ?_
  change cost (h.entry+h.period) x ≤ 266
  rw [cost_add]
  exact (add_le_add h.entry_cost h.base_le).trans (by norm_num)

def coeff (k : ℕ) : ℝ := exp (2*(h.continuation (k%h.period) -
  ((k%h.period:ℕ):ℝ)*h.rate)) / (x:ℝ)^2

lemma coeff_pos (k : ℕ) : 0 < h.coeff k := by
  have hx := h.positive
  unfold coeff
  positivity

lemma coeff_le (k : ℕ) : h.coeff k ≤ exp 532 * (1 / (x:ℝ)^2) := by
  rw [coeff,mul_one_div]
  exact div_le_div_of_nonneg_right (exp_le_exp.mpr (by linarith [h.phase_le k])) (sq_nonneg _)

lemma coeff_periodic (k : ℕ) : h.coeff (k+h.period) = h.coeff k := by
  simp only [coeff,Nat.add_mod_right]

lemma profile_weight (k : ℕ) :
    exp (2 * (k:ℝ) * h.rate) * h.coeff k = exp (2 * h.continuation k) / (x:ℝ)^2 := by
  rw [coeff,←mul_div_assoc,←exp_add,h.profile k]
  ring_nf

end Basin

def seriesTerm (k x : ℕ) : ℝ :=
  if h : Basin x then exp (2*k*h.rate) * h.coeff k else 0

def spectrum (k : ℕ) : ℝ := ∑' x, seriesTerm k x

lemma series_nonneg (k x : ℕ) : 0 ≤ seriesTerm k x := by
  rw [seriesTerm]
  split
  · rename_i h
    exact mul_nonneg (exp_pos _).le (h.coeff_pos _).le
  exact le_rfl

lemma series_bound (k : ℕ) : Summable (seriesTerm k) := by
  have hz := (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)).mul_left (exp 532)
  refine Summable.of_nonneg_of_le (series_nonneg k) ?_ (hz.mul_left (exp (2*k*dominant)))
  intro x
  rw [seriesTerm]
  split
  · rename_i he
    exact mul_le_mul (exp_le_exp.mpr (mul_le_mul_of_nonneg_left he.mean.le (by positivity)))
      (he.coeff_le _) (he.coeff_pos _).le (exp_pos _).le
  positivity

end
end CollatzLattice
