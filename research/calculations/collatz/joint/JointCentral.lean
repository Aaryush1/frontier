import JointMaximal
import JointThreshold

/-!
# Locating a positive fraction of the joint clock histogram
-/
open Finset Real CollatzConjecture
namespace CollatzVisits.Clocks
open CollatzVisits.Twins CollatzVisits.Transfer
noncomputable section

def steps (s : ℕ) : ℕ := 2*s^2
def pivot (s : ℕ) : ℕ := s^2+2*s
def cutoff (s : ℕ) : ℕ := 2 * 3^pivot s
def spanX (s : ℕ) : ℕ := 2^steps s

variable {s t x y q : ℕ}

lemma calm_dev (h : Calm (4*(s:ℝ)) (steps s) x) (ht : t ≤ steps s) :
    t ≤ 2*odds t x + 4*s ∧ 2*odds t x ≤ t + 4*s := by
  have h' := h t ht
  have he := abs_le_of_sq_le_sq' h' (by positivity)
  unfold dev at he
  constructor
  · exact_mod_cast (show (t:ℝ) ≤ 2*(odds t x:ℝ) + 4*(s:ℝ) by linarith)
  · exact_mod_cast (show 2*(odds t x:ℝ) ≤ (t:ℝ) + 4*(s:ℝ) by linarith)

lemma landed (h : Calm (4*(s:ℝ)) (steps s) x) (hx : x ≤ spanX s) :
    T^[steps s] x ≤ cutoff s := by
  have h1 := (calm_dev h le_rfl).2
  have h2 : odds (steps s) x ≤ pivot s := by unfold pivot;unfold steps at h1 ⊢;omega
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 2^steps s)
  apply (upper _ _).trans
  calc
    _ ≤ 3^pivot s * (2*2^steps s) := by
      apply Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) h2)
      unfold spanX at hx; omega
    _ = _ := by unfold cutoff;ring

lemma distance_power {d q b : ℕ}
    (h : 3^q * 2^d ≤ 4*3^b) (ht : 2*b ≤ 2*q+d+8*s) :
    d ≤ 32*s + 12 := by
  have h1 : 3^(2*q)*4^d ≤ 3^(2*b+3) := by
    calc
      3^(2*q)*4^d = (3^q * 2^d)^2 := by
        rw [mul_pow,mul_comm 2 q,pow_mul,←pow_mul 2 d 2,mul_comm d 2,pow_mul]
        norm_num
      _ ≤ (4*3^b)^2 := Nat.pow_le_pow_left h _
      _ = 3^(2*b)*16 := by rw [mul_pow,mul_comm 2 b,pow_mul];ring
      _ ≤ _ := by rw [pow_add];exact Nat.mul_le_mul_left _ (by decide)
  have h2 : 4^d ≤ 3^(d+8*s+3) := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < 3^(2*q))
    rw [← pow_add]
    exact h1.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have h3 : 3^(5*d) ≤ 3^((d+8*s+3)*4) := by
    calc
      _ ≤ (4^d)^4 := by
        rw [←pow_mul 4 d 4,mul_comm d 4,pow_mul 3,pow_mul 4]
        exact Nat.pow_le_pow_left (by decide) _
      _ ≤ _ := by rw [pow_mul 3];exact Nat.pow_le_pow_left h2 _
  have := (Nat.pow_le_pow_iff_right (by decide : 1 < 3)).mp h3
  omega

/-- The two bounds on a candidate odd count at a fixed time
    come from the initial and final heights. -/
def possible (s t : ℕ) : Finset ℕ :=
  (range (steps s+1)).filter (fun q ↦ 3^q * spanX s ≤ 2 * (2^t * cutoff s) ∧
    2^t * cutoff s < 4 * (3^q * spanX s))

theorem central (h : Calm (4*(s:ℝ)) (steps s) x) (hx : x ≤ spanX s)
    (hbig : spanX s < 2*x) (hm : cutoff s ≤ spanX s) :
    ∃ y t q, stamp (cutoff s) x = some (y,t,q) ∧ t ∈ Icc (steps s-(32*s+12)) (steps s)
      ∧ q ∈ possible s t := by
  have endpt := landed h hx
  rcases he : stamp (cutoff s) x with _|⟨y,t,q⟩
  · exact False.elim ((stamp_none.mp he _).not_ge endpt)
  obtain ⟨ht,hy,hi,rfl⟩ := stamp_some.mp he
  have tn : t ≤ steps s := le_of_not_gt fun hh ↦ (hi _ hh).not_ge endpt
  have hq := Nat.lt_succ_of_le ((odds_le t x).trans tn)
  have by2 : cutoff s < 2*y := by
    by_contra! bad
    have := no_late_low he bad
    omega
  have lo := lower t x
  have up := upper t x
  rw [ht] at lo up
  have hleft : 3^odds t x * spanX s ≤ 2 * (2^t * cutoff s) := by
    calc
      _ ≤ 3^odds t x * (2*x) := Nat.mul_le_mul_left _ hbig.le
      _ = 2 * (3^odds t x * x) := by ring
      _ ≤ _ := Nat.mul_le_mul_left 2 (lo.trans (Nat.mul_le_mul_left _ hy))
  have hright : 2^t * cutoff s < 4 * (3^odds t x * spanX s) := by
    have pl : 2^t ≤ spanX s := Nat.pow_le_pow_right (by decide) tn
    calc
      _ < 2^t * (2*y) := Nat.mul_lt_mul_of_pos_left by2 (by positivity)
      _ = 2 * (2^t * y) := by ring
      _ ≤ 2 * (3^odds t x * (2*spanX s)) := Nat.mul_le_mul_left _ (up.trans
        (Nat.mul_le_mul_left _ (by omega)))
      _ = _ := by ring
  refine ⟨y,t,odds t x,rfl,mem_Icc.mpr ⟨?_,tn⟩,
    mem_filter.mpr ⟨mem_range.mpr hq,hleft,hright⟩⟩
  have dist : 3^odds t x * 2^(steps s-t) ≤ 4*3^pivot s := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < 2^t)
    rw [mul_left_comm,←pow_add,Nat.add_sub_of_le tn]
    apply hleft.trans
    unfold cutoff;exact le_of_eq (by ring)
  have et := (calm_dev h tn).1
  have hh : 2*pivot s ≤ 2*odds t x + (steps s-t) + 8*s := by
    unfold pivot;unfold steps at *;omega
  have := distance_power dist hh
  omega

end
end CollatzVisits.Clocks

#print axioms CollatzVisits.Clocks.central
