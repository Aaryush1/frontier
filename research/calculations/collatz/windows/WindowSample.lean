import WindowClocks
/-!
# A sampling lemma for physical endpoints

Lower and upper bounds work on every odd arithmetic progression.
Only boundary intervals incur an error. Exact block lengths suffice
for the inequalities with full sampling mass.
-/
open Finset Real CollatzConjecture
namespace CollatzVisits.Windows
noncomputable section

def statistic (G : ℕ → ℝ) : Prop := Monotone G ∧ ∀ c, 0 < c → 0 ≤ G c

lemma multiple_stat : statistic multiple := by
  constructor
  · intro a b h
    unfold multiple
    split <;> split <;> first | norm_num;done | omega
  intro c _
  unfold multiple
  split <;> norm_num

lemma excess_stat : statistic excess := by
  constructor
  · intro a b h
    exact sub_le_sub (Nat.cast_le.mpr h) le_rfl
  intro c h
  exact sub_nonneg.mpr (by exact_mod_cast h : (1:ℝ) ≤ c)

def sample (G : ℕ → ℝ) (f : ℕ → ℕ) (n a d H L : ℕ) : ℝ :=
  ∑ i ∈ range L, G (actual f n (a+d*i) H)

variable {G : ℕ → ℝ} {f : ℕ → ℕ} {n a d H L r : ℕ}

lemma stat_nonneg (hg : statistic G) (hh : 0 < H) (n x : ℕ) :
    0 ≤ G (actual f n x H) :=
  hg.2 _ (card_pos.mpr ((nonempty_range_iff.mpr hh.ne').image _))

lemma batch_nonneg (hg : statistic G) (hh : 0 < H) (n : ℕ) :
    0 ≤ batch n (seen G) (window H) := by
  apply nonneg_of_mul_nonneg_right _ (by positivity : (0:ℝ) < 2^n)
  rw [← sum_plain]
  exact sum_nonneg (fun i _ => hg.2 _ (population_positive (window_nonempty hh) n i))

lemma sample_mono (hg : statistic G) (hh : 0 < H) {R : ℕ} (h : L ≤ R) :
    sample G f n a d H L ≤ sample G f n a d H R :=
  sum_le_sum_of_subset_of_nonneg (range_mono h) (fun _ _ _ => stat_nonneg hg hh _ _)

lemma sample_shift (hg : statistic G) (hh : 0 < H) {R B : ℕ} (h : B+L ≤ R) :
    sample G f n (a+d*B) d H L ≤ sample G f n a d H R := by
  apply le_trans _ (sample_mono hg hh h)
  rw [sample,sample,sum_range_add]
  simp only [mul_add,add_assoc]
  exact le_add_of_nonneg_left (sum_nonneg (fun _ _ => stat_nonneg hg hh _ _))

lemma full_blocks (G : ℕ → ℝ) (hr : n ≤ r) (B : Family) (a : ℕ) (hd : Odd d) (k : ℕ) :
    ∑ i ∈ range (2^r*k), G (population n (a+d*i) B) =
      ((2^r*k:ℕ):ℝ) * batch n (seen G) B := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ,sum_range_add,ih]
    have h (i : ℕ) : a + d*(2^r*k+i) = a+d*(2^r*k)+d*i := by ring
    simp only [h]
    rw [sum_long G hr B _ hd]
    push_cast
    ring

lemma lower_block (hg : statistic G) (hf : f = T ∨ f = collatzStep) (hd : Odd d)
    (hx : H + 2^(n+1) ≤ a) (hr : n+1 ≤ r) (k : ℕ) :
    ((2^r*k:ℕ):ℝ) * batch (n+1) (seen G) (window H) ≤ sample G f n a d H (2^r*k) := by
  rw [← full_blocks G hr _ a hd k]
  exact sum_le_sum (fun i _ => hg.1 (le_actual hf (by omega)))

lemma upper_block (hg : statistic G) (hf : f = T ∨ f = collatzStep) (hd : Odd d)
    (hr : n/2 ≤ r) (k : ℕ) :
    sample G f n a d H (2^r*k) ≤ ((2^r*k:ℕ):ℝ) * batch (n/2) (seen G) (window H) := by
  rw [← full_blocks G hr _ a hd k]
  exact sum_le_sum (fun i _ => hg.1 (actual_le hf _ _ _))

end
end CollatzVisits.Windows
