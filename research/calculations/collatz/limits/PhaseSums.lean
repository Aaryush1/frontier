import TernaryStep

/-!
# Harmonic sums after a prescribed number of odd departures
-/
open Finset Real CollatzConjecture
namespace CollatzVisits.Transfer
open CollatzVisits.Twins
noncomputable section


abbrev Process := (j : ℕ) → R3 j → ℕ → ℝ

def sums (f : ℕ → ℝ) (w : ℕ) : Process :=
  fun _ v l ↦ J (fun i ↦ f (phase v i)) l w

def flipProcess (w : ℕ) (F : Process) : Process :=
  fun j v l ↦ w - F j v l

structure Dynamics (Q : ℕ) (F : Process) : Prop where
  size : ∀ j v l, 0 ≤ F j v l ∧ F j v l ≤ (Q:ℝ)^3
  lip : ∀ j v l k, |F j v l - F j v k| ≤ |(l:ℝ)-k|
  evolve : ∀ j v l, 4*Q^4 ≤ l →
    |F j (halve v) l + F (j+1) (grow v) l - 2*F j v (l+1)| ≤ 2 * (1/(Q:ℝ)^2)

variable {j M l Q : ℕ} {f : ℕ → ℝ}

lemma Dynamics.flip {F : Process} (d : Dynamics Q F) : Dynamics Q (flipProcess (Q^3) F) := by
  unfold flipProcess
  push_cast
  constructor
  · intro j v l
    have h := d.size j v l
    constructor <;> linarith
  · intro j v l k
    rw [sub_sub_sub_cancel_left,abs_sub_comm]
    exact d.lip j v l k
  intro j v l hl
  rw [show (Q:ℝ)^3 - F j (halve v) l + ((Q:ℝ)^3 - F (j+1) (grow v) l) -
      2*((Q:ℝ)^3-F j v (l+1)) = -(F j (halve v) l + F (j+1) (grow v) l - 2*F j v (l+1))
    by ring,abs_neg]
  exact d.evolve j v l hl

lemma sums_zero (f : ℕ → ℝ) (w m : ℕ) : sums f w 0 0 m = J f m w := by
  simp [sums,phase]

lemma phase_big (v : R3 j) (i : ℕ) : i ≤ phase v i :=
  (Nat.le_mul_of_pos_left _ (by positivity : 0 < 3^j)).trans (Nat.le_add_right _ _)

lemma Test.sample_sum (p : Test M f) (v : R3 j) (hl : M < 2^l) (w e : ℕ) :
    J (fun i ↦ f (phase v (2*i+e))) l w =
      J (fun i ↦ f (T (phase v (2*i+e)))) l w := by
  unfold J H
  apply sum_congr rfl
  intro i hi
  have h := phase_big v (2*i+e)
  have h' := (mem_Ico.mp hi).1
  dsimp only
  rw [←p.step _ (show M < phase v (2*i+e) by omega)]

lemma Test.branch (p : Test M f) (v : R3 j) (hl : M < 2^l) (w : ℕ)
    {e d : ℕ} (he : e ≤ 1) (hd : d ≤ 1)
    (he' : Even (phase v e)) (hd' : ¬Even (phase v d)) :
    J (fun i ↦ f (phase v (2*i+e))) l w + J (fun i ↦ f (phase v (2*i+d))) l w =
    sums f w j (halve v) l + sums f w (j+1) (grow v) l := by
  rw [p.sample_sum v hl w e,p.sample_sum v hl w d]
  simp_rw [phase_even v he he',phase_odd v hd hd']
  rfl

lemma Test.sums_step (p : Test M f) (v : R3 j) (hl : M < 2^l) (w : ℕ) :
    |sums f w j (halve v) l + sums f w (j+1) (grow v) l - 2*sums f w j v (l+1)| ≤
      2 * (1/(2:ℝ)^l) := by
  have eq : J (fun i ↦ f (phase v (2*i+0))) l w + J (fun i ↦ f (phase v (2*i+1))) l w =
      sums f w j (halve v) l + sums f w (j+1) (grow v) l := by
    by_cases hp : Even (phase v 0)
    · exact p.branch v hl w (by decide) le_rfl hp ((phase_line v).split.mp hp)
    rw [add_comm]
    exact p.branch v hl w le_rfl (by decide)
      (not_not.mp (mt (phase_line v).split.mpr hp)) hp
  rw [←eq]
  exact J_parity (f:=fun i ↦ f (phase v i)) (fun _ ↦ ⟨p.lo _,p.hi _⟩) _ _

lemma small_weight (hq : 0 < Q) (hl : Q^2 ≤ l) : 1/(2:ℝ)^l ≤ 1/(Q:ℝ)^2 := by
  apply one_div_le_one_div_of_le (by positivity)
  exact_mod_cast hl.trans (Nat.lt_two_pow_self (n:=l)).le

lemma Test.dynamics (p : Test M f) (hq : 0 < Q) (hm : M ≤ 2^(Q^4)) :
    Dynamics Q (sums f (Q^3)) := by
  constructor
  · intro j v l
    rw [←Nat.cast_pow]
    exact J_size (f:=fun i ↦ f (phase v i))
      (fun _ ↦ ⟨p.lo _,p.hi _⟩) l (Q^3)
  · intro j v l k
    exact J_lip (f:=fun i ↦ f (phase v i)) (fun _ ↦ ⟨p.lo _,p.hi _⟩) _ _ _
  intro j v l hl
  have hp : 0 < Q^4 := by positivity
  have high : M < 2^l := hm.trans_lt (Nat.pow_lt_pow_right (by decide) (by omega))
  have h2 : Q^2 ≤ Q^4 := Nat.pow_le_pow_right hq (by decide)
  exact (p.sums_step v high _).trans (mul_le_mul_of_nonneg_left (small_weight hq
    (show Q^2 ≤ l by omega)) (by norm_num))

end
end CollatzVisits.Transfer
