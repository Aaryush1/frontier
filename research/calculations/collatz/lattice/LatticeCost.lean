import LatticeWords
/-!
# Tilted walk and trajectory weights

The density ratios needed in the two scores become opposite
exponentials of the accumulated logarithmic correction along a trajectory.
-/
open CollatzVisits Finset Filter Real
namespace CollatzLattice
noncomputable section

def cost (k x : ℕ) : ℝ := ∑ i ∈ range k, fee (T^[i] x)

def tiltProb (k : ℕ) (w : Finset ℕ) : ℝ := 3^w.card / 4^k

def ratio (k : ℕ) (w : Finset ℕ) : ℝ :=
  2^k * (residue k w : ℝ) / ((2^k * (residue k w : ℝ)) - payload k w)

def weight (k : ℕ) (w : Finset ℕ) : ℝ := 3^w.card / (residue k w : ℝ)^2

/-- A finite expectation of a function of the number of odd letters
and the least strictly positive residue alone. -/
def U (k : ℕ) : ℝ := ∑ w ∈ words k, tiltProb k w * weight k w

/-- A second expectation incorporating the real coordinate of the walk.
A lift of either 1 or 2 is scored zero. -/
def V (k : ℕ) : ℝ :=
  ∑ w ∈ words k, if 2 < residue k w then tiltProb k w * weight k w * ratio k w ^ 4 else 0

lemma tiltProb_total (k : ℕ) : ∑ w ∈ words k, tiltProb k w = 1 := by
  have he := sum_pow_mul_eq_add_pow (3:ℝ) 1 (range k)
  simp only [one_pow,mul_one,card_range,show (3:ℝ)+1 = 4 by norm_num] at he
  unfold tiltProb words
  rw [← sum_div,he,div_self (by positivity)]

lemma cost_nonneg (k x : ℕ) : 0 ≤ cost k x := sum_nonneg fun _ _ ↦ fee_nonneg _

lemma cost_add (i k x : ℕ) :
    cost (i+k) x = cost i x + cost k (T^[i] x) := by
  unfold cost
  rw [sum_range_add]
  refine congrArg (_ + ·) (sum_congr rfl (fun t _ ↦ ?_))
  rw [add_comm i t,Function.iterate_add_apply]

lemma cost_mono (x : ℕ) : Monotone (fun k ↦ cost k x) := by
  intro i j hij
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hij
  dsimp only
  rw [cost_add]
  exact le_add_of_nonneg_right (cost_nonneg _ _)

lemma cost_simple {k x : ℕ} (hx : 0 < x) (hinj : Set.InjOn (fun i ↦ T^[i] x) ↑(range k)) :
    cost k x ≤ 133 := by
  have ht := shortcutDynamics.tail hinj 0 (fun i _ ↦ by rw [pow_zero]; exact orbit_pos hx _)
  rw [pow_zero,mul_one] at ht
  exact ht.trans (by norm_num)

lemma scale_eq {x : ℕ} (hx : 0 < x) (k : ℕ) :
    2^k * (T^[k] x:ℝ) = 3^(code k x).card * x * exp (cost k x) := by
  rw [code_card,mul_comm (2^k),mul_assoc,mul_comm (3^_)]
  exact (div_eq_iff (by positivity : (3:ℝ)^(odds k x) ≠ 0)).mp
    (shortcutDynamics.relative_height (by norm_num) hx k)

lemma ratio_eq {k x : ℕ} (hx : x ∈ Icc 1 (2^k)) :
    ratio k (code k x) = exp (cost k x) := by
  have hp := (mem_Icc.mp hx).1
  have he : (2:ℝ)^k * T^[k] x = (3:ℝ)^(code k x).card * x + payload k (code k x) := by
    exact_mod_cast affine k x
  rw [ratio,residue_code hx,show (2:ℝ)^k * T^[k] x - payload k (code k x) =
    3^(code k x).card * x by rw [he,add_sub_cancel_right],scale_eq hp]
  field_simp

lemma score_eq {k x : ℕ} (hx : x ∈ Icc 1 (2^k)) :
    tiltProb k (code k x) * weight k (code k x) = exp (-2 * cost k x) / (x:ℝ)^2 := by
  have hp := (mem_Icc.mp hx).1
  have ht := orbit_pos hp k
  rw [tiltProb,weight,residue_code hx,show (4:ℝ)^k = (2^k:ℝ)^2 by
    rw [←pow_mul,mul_comm, pow_mul];norm_num,neg_mul,exp_neg,
    show exp (2*cost k x) = exp (cost k x)^2 by rw [two_mul,exp_add,pow_two]]
  rw [div_mul_div_comm,← pow_two,←mul_pow,scale_eq hp,mul_pow,mul_pow]
  field_simp

lemma score_eq' {k x : ℕ} (hx : x ∈ Icc 1 (2^k)) :
    tiltProb k (code k x) * weight k (code k x) * ratio k (code k x)^4 =
      exp (2 * cost k x) / (x:ℝ)^2 := by
  rw [score_eq hx,ratio_eq hx,div_mul_eq_mul_div,← exp_nat_mul,← exp_add]
  push_cast
  ring_nf

theorem U_exact (k : ℕ) : U k = ∑ x ∈ Icc 1 (2^k), exp (-2 * cost k x) / (x:ℝ)^2 := by
  rw [U,← word_image,sum_image (code_inj _)]
  exact sum_congr rfl fun _ hx ↦ score_eq hx

theorem V_exact (k : ℕ) :
    V k = ∑ x ∈ Icc 1 (2^k), if 2 < T^[k] x then exp (2 * cost k x) / (x:ℝ)^2 else 0 := by
  rw [V,← word_image,sum_image (code_inj _)]
  exact sum_congr rfl fun _ hx ↦ by rw [residue_code hx,score_eq' hx]

end
end CollatzLattice
