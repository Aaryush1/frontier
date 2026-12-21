import ClippedBins

/-!
# How excess height information reveals a residue
-/
open Finset Real CollatzConjecture
namespace CollatzVisits.Transfer
open CollatzVisits.Twins
noncomputable section


open Filter Topology
open scoped Classical
variable {M X x y z j k d n R : ℕ}

variable {μ : BarrierLaw} {ε : ℝ} {b B W N : ℕ}

def width (j d : ℕ) := 3^j*(d/2)

lemma width_pos (j : ℕ) (hd : 2 ≤ d) : 0 < width j d :=
  Nat.mul_pos (by positivity) (Nat.div_pos hd (by decide))

def choices (j d : ℕ) (p : ℕ × ℕ) : Finset ℕ :=
  (range (d/2)).image (fun i ↦ (width j d*p.2+(3^j*i+p.1))%d)

def predict (j d : ℕ) (p : ℕ × ℕ) (r : ℕ) := r ∈ choices j d p

lemma predict_count (j d : ℕ) (p : ℕ × ℕ) :
    ruleCount d (predict j d p) ≤ d/2 := by
  refine le_trans ?_ ((card_image_le (s:=range (d/2))
    (f:=fun i ↦ (width j d*p.2+(3^j*i+p.1))%d)).trans (card_range _).le)
  exact card_le_card (fun _ hi ↦ (mem_filter.mp hi).2)

lemma predict_actual (j : ℕ) (hd : 2 ≤ d) (h : y ≤ b*width j d) :
    predict j d (y%3^j,blockTag (width j d) b y) (y%d) := by
  let w := width j d
  have hp := width_pos j hd
  have le : y/w ≤ b := (Nat.div_le_div_right h).trans (Nat.mul_div_cancel b hp).le
  have hmod : y%w < d/2*3^j := by
    rw [mul_comm]
    exact Nat.mod_lt _ hp
  have e : (y%w)%3^j = y%3^j := Nat.mod_mod_of_dvd _ (dvd_mul_right _ _)
  have hq := Nat.div_add_mod (y%w) (3^j)
  rw [e] at hq
  refine mem_image.mpr ⟨y%w/3^j,mem_range.mpr ((Nat.div_lt_iff_lt_mul (by positivity)).mpr hmod),?_⟩
  change (w * min b (y/w) + (3^j * (y%w/3^j) + y%3^j))%d = y%d
  rw [min_eq_right le,hq,Nat.div_add_mod]

lemma reward_large (j : ℕ) (hd : 2 ≤ d) (h : y ≤ b*width j d) :
    1/2 ≤ reward j d (predict j d) y (blockTag (width j d) b y) := by
  let p := (y%3^j,blockTag (width j d) b y)
  have h' := predict_count j d p
  have a : 2*(ruleCount d (predict j d p):ℝ) ≤ d :=
    by exact_mod_cast (show 2*ruleCount d (predict j d p) ≤ d by omega)
  have c : (ruleCount d (predict j d p):ℝ)/d ≤ 1/2 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  unfold reward
  rw [if_pos (predict_actual j hd h)]
  change 1 / 2 ≤ 1 - (ruleCount d (predict j d p):ℝ)/d
  linarith

/-- Quantitative obstruction, with no coprimality assumption needed in this direction. -/
theorem bias_obstruction (s : FirstLaw M μ) (hm : 0 < M)
    (he : Balanced M j d B μ ε) (hd : 2 ≤ d) (h : M ≤ N*(B*(3^j*d))) :
    (1 - μ {none})/2 ≤ (6*(N:ℝ)+1)*ε := by
  have w := width_pos j hd
  have hi : M ≤ 3*N*B*width j d := by
    calc
      _ ≤ N*(B*(3^j*d)) := h
      _ ≤ N*(B*(3^j*(3*(d/2)))) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega)))
      _ = _ := by unfold width;ring
  have q := he.accumulate s w (predict j d) (3*N)
  have la : (1 - μ {none})/2 ≤ bias M j d μ (blockTag (width j d) (3*N*B)) (predict j d) := by
    rw [←s.mass hm,s.mean_event,s.bias_eq]
    unfold meanAt
    rw [sum_div]
    apply sum_le_sum
    intro y hy
    rw [mul_div_assoc,if_pos trivial]
    apply mul_le_mul_of_nonneg_left _ (s.positive _)
    exact reward_large j hd ((Nat.le_of_lt_succ (mem_range.mp hy)).trans hi)
  push_cast at q
  exact la.trans (by linarith)


end
end CollatzVisits.Transfer

#print axioms CollatzVisits.Transfer.bias_obstruction
