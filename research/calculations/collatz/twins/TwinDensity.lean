import TwinBlocks
import TwinLower
import TwinUpper
import TwinClocks
/-!
# Finite counts of failures to merge

For all odd steps d, compare simultaneous iterates from a + d i and
a + d i + h. The exact walk formula applies on every complete dyadic
block. It supplies estimates for either clock at a common deadline n.
-/
open Finset Real CollatzConjecture
namespace CollatzVisits.Twins
noncomputable section

/-- Number of pairs still distinct at the common time n. -/
def failures (f : ℕ → ℕ) (n a d h L : ℕ) :=
  ((range L).filter (fun i => f^[n] (a + d*i) ≠ f^[n] (a + d*i + h))).card

/-- Number of pairs with different shortcut states or different odd counts. -/
def apart (n a d h L : ℕ) :=
  ((range L).filter (fun i => ¬joint n (a + d*i) (a + d*i + h))).card

def chance (n h : ℕ) : ℝ := run n live (0,h)

lemma chance_nonneg (n h : ℕ) : 0 ≤ chance n h := run_nonneg n live_nonneg _

lemma apart_sum (n a d h L : ℕ) :
    (apart n a d h L:ℝ) =
    ∑ i ∈ range L, miss 0 n (a+d*i) (a+d*i+h) := by
  have eq (x y : ℕ) : miss 0 n x y = (if ¬joint n x y then 1 else 0) := by
    by_cases hp : joint n x y
    · rw [if_neg (not_not.mpr hp),miss,if_pos (by simpa only [joint,zero_add] using hp)]
    rw [if_pos hp,miss,if_neg (by simpa only [joint,zero_add] using hp)]
  simp only [eq,← sum_filter,apart,sum_const,nsmul_eq_mul,mul_one]

lemma apart_add (n a d h L R : ℕ) :
    (apart n a d h (L+R):ℝ) = apart n a d h L + (apart n (a+d*L) d h R:ℝ) := by
  rw [apart_sum,apart_sum,apart_sum,sum_range_add]
  simp only [mul_add,add_assoc]

lemma apart_exact (n a h : ℕ) {d : ℕ} (hd : Odd d) :
    (apart n a d h (2^n) : ℝ) = 2^n * chance n h := by
  rw [apart_sum]
  have hu : line (fun i => a+d*i) := ⟨d,a,hd,fun i => by ring⟩
  have hv : line (fun i => a+d*i+h) := ⟨d,a+h,hd,fun i => by ring⟩
  exact exact_walk n (0,h) _ _ hu hv (fun i => by simp [linked])

lemma apart_blocks {n r d : ℕ} (hd : Odd d) (hr : n ≤ r) (a h : ℕ) :
    (apart n a d h (2^r) : ℝ) = 2^r * chance n h := by
  induction r,hr using Nat.le_induction generalizing a with
  | base => exact apart_exact n a h hd
  | succ r _ ih =>
    rw [pow_succ, mul_two, apart_add, ih, ih, pow_succ]
    ring

variable {f : ℕ → ℕ} {n a d h L : ℕ}

lemma bound_above (hf : f = T ∨ f = collatzStep) :
    failures f n a d h L ≤ apart (n/2) a d h L := by
  apply card_le_card
  intro i hi
  obtain ⟨hi,he⟩ := mem_filter.mp hi
  refine mem_filter.mpr ⟨hi,fun hj => he ?_⟩
  rcases hf with rfl | rfl
  · exact (hj.advance (show n/2 ≤ n by omega)).1
  exact hj.to_ordinary (by omega)

lemma bound_below (hf : f = T ∨ f = collatzStep) (ha : h + 2^(n+1) ≤ a) :
    apart (n+1) a d h L ≤ failures f n a d h L := by
  apply card_le_card
  intro i hi
  obtain ⟨hi,he⟩ := mem_filter.mp hi
  refine mem_filter.mpr ⟨hi,fun hj => he ?_⟩
  rcases hf with rfl | rfl
  · have hx : h + 2^n ≤ a+d*i := by rw [pow_succ] at ha;omega
    exact (joint_of_shortcut hx hj).advance (by omega)
  exact joint_of_ordinary (by omega) hj

lemma chance_lo (n : ℕ) (hh : 0 < h) :
    1 ≤ 2 * √((n:ℝ)+1) * chance (n+1) h := by
  have hl := sharp_lower (n+1) (0,h) (by simp; omega)
  have hu : √(1+3*((n+1:ℕ):ℝ)) ≤ 2 * √((n:ℝ)+1) := by
    rw [sqrt_le_iff,mul_pow,sq_sqrt (by positivity : (0:ℝ) ≤ n+1)]
    push_cast
    exact ⟨by positivity,by linarith [Nat.cast_nonneg (α:=ℝ) n]⟩
  unfold chance
  rw [mul_comm _ (run _ _ _)]
  exact hl.trans (mul_le_mul_of_nonneg_left hu (run_nonneg _ live_nonneg _))

lemma chance_hi : ∃ C : ℝ, 1 ≤ C ∧ ∀ n h J : ℕ, h ≤ 2^J →
    √((n:ℝ)+1) * chance (n/2) h ≤ C * √((J:ℝ)+1) := by
  obtain ⟨C,hC,hc⟩ := walk_upper
  refine ⟨2*C,by linarith,fun n h J hj => ?_⟩
  have he := hc (n/2) J (0,h) (by simpa [small] using hj)
  simp only [height,Nat.cast_zero,zero_add] at he
  have ha : (n:ℝ) ≤ 2*((n/2:ℕ):ℝ)+1 := by
    exact_mod_cast (show n ≤ 2*(n/2)+1 by omega)
  have hu : √((n:ℝ)+1) ≤ 2*√(((n/2:ℕ):ℝ)+1) := by
    rw [sqrt_le_iff,mul_pow,sq_sqrt (by positivity : (0:ℝ) ≤ ((n/2:ℕ):ℝ)+1)]
    exact ⟨by positivity,by linarith [Nat.cast_nonneg (α:=ℝ) (n/2)]⟩
  unfold chance
  linarith [mul_le_mul_of_nonneg_right hu (run_nonneg (n/2) live_nonneg (0,h))]

lemma lower_block (hf : f = T ∨ f = collatzStep) (hd : Odd d)
    (hh : 0 < h) (ha : h + 2^(n+1) ≤ a) {r : ℕ} (hr : n+1 ≤ r) :
    (2:ℝ)^r ≤ 2 * √((n:ℝ)+1) * failures f n a d h (2^r) := by
  have hz := (Nat.cast_le (α:=ℝ)).mpr (bound_below (d:=d) (L:=2^r) hf ha)
  rw [apart_blocks hd hr] at hz
  have h1 := mul_le_mul_of_nonneg_left (chance_lo n hh) (by positivity : (0:ℝ) ≤ 2^r)
  linarith [mul_le_mul_of_nonneg_left hz (sqrt_nonneg ((n:ℝ)+1))]

lemma upper_block : ∃ C : ℝ, 1 ≤ C ∧ ∀ (f : ℕ → ℕ), f = T ∨ f = collatzStep →
    ∀ (n a d h r J : ℕ), Odd d → n/2 ≤ r → h ≤ 2^J →
      √((n:ℝ)+1) * failures f n a d h (2^r) ≤ C * √((J:ℝ)+1) * 2^r := by
  obtain ⟨C,hc,hC⟩ := chance_hi
  refine ⟨C,hc,fun f hf n a d h r J hd hr hj => ?_⟩
  have hz := (Nat.cast_le (α:=ℝ)).mpr
    (bound_above (n:=n) (a:=a) (d:=d) (h:=h) (L:=2^r) hf)
  rw [apart_blocks hd hr] at hz
  have h1 := mul_le_mul_of_nonneg_right (hC n h J hj) (by positivity : (0:ℝ) ≤ 2^r)
  linarith [mul_le_mul_of_nonneg_left hz (sqrt_nonneg ((n:ℝ)+1))]

end
end CollatzVisits.Twins
