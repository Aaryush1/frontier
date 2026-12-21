import WindowLift
/-!
# Exact sampling of a family on every odd arithmetic progression

Iterating the two-branch average is the same as sampling all the dyadic
classes of the parameter. This works for any statistic of the final
cardinality, including excess population and the indicator of a failure
to merge the entire family.
-/
open Finset
namespace CollatzVisits.Windows
noncomputable section

def population (n x : ℕ) (B : Family) := (B.image (record n x)).card

def seen (G : ℕ → ℝ) (B : Family) := G B.card

def excess (c : ℕ) : ℝ := (c:ℝ) - 1

def multiple (c : ℕ) : ℝ := if 1 < c then 1 else 0

lemma sum_progression (G : ℕ → ℝ) (n : ℕ) (B : Family) (u : ℕ → ℕ) (hu : Twins.line u) :
    ∑ i ∈ range (2^n), G (population n (u i) B) = 2^n * batch n (seen G) B := by
  induction n generalizing B u with
  | zero => simp [population,image_zero_card,seen]
  | succ n ih =>
    obtain ⟨a,c,ha,h⟩ := hu
    have split (r : ℕ) :
        ∑ i ∈ range (2^n), G (population (n+1) (u (2*i+r)) B) =
        2^n * batch n (seen G) (advance (u r%2) B) := by
      let v := fun i => a*i+(u r)/2
      have hv (i : ℕ) : u (2*i+r) = 2*v i + u r%2 := by
        have he : u (2*i+r) = 2*(a*i)+u r := by rw [h,h r];ring
        unfold v
        omega
      have hl : Twins.line v := ⟨_,_,ha,fun _ => rfl⟩
      rw [← ih _ _ hl]
      apply sum_congr rfl
      intro i _
      rw [hv,population,image_step,population]
    rw [pow_succ' 2,Twins.pair_split,split,split,pow_succ,batch_succ]
    have ht : Even (u 0) ↔ ¬Even (u 1) := Twins.line.split ⟨a,c,ha,h⟩
    rw [Nat.even_iff,Nat.even_iff] at ht
    rcases (show (u 0%2=0 ∧ u 1%2=1) ∨ (u 0%2=1 ∧ u 1%2=0) by omega) with
      ⟨h0,h1⟩ | ⟨h0,h1⟩ <;> rw [h0,h1] <;> ring

lemma sum_long (G : ℕ → ℝ) {n r : ℕ} (hr : n ≤ r)
    (B : Family) (a : ℕ) {d : ℕ} (hd : Odd d) :
    ∑ i ∈ range (2^r), G (population n (a+d*i) B) = 2^r * batch n (seen G) B := by
  induction r,hr using Nat.le_induction generalizing a with
  | base => exact sum_progression G n B _ ⟨d,a,hd,fun _ => by ring⟩
  | succ r _ ih =>
    rw [pow_succ,mul_two,sum_range_add,ih]
    have h (i : ℕ) : a+d*(2^r+i) = a+d*2^r+d*i := by ring
    simp only [h]
    rw [ih,pow_succ]
    ring

lemma sum_plain (G : ℕ → ℝ) (n : ℕ) (B : Family) :
    ∑ i ∈ range (2^n), G (population n i B) = 2^n * batch n (seen G) B :=
  sum_progression G n B (fun i => i) ⟨1,0,by decide,fun _ => by simp⟩

lemma population_positive {B : Family} (hb : B.Nonempty) (n x : ℕ) :
    0 < population n x B := card_pos.mpr (hb.image _)

lemma multiple_le_excess {c : ℕ} (hc : 0 < c) : multiple c ≤ excess c := by
  unfold multiple excess
  split
  · have : 2 ≤ (c:ℝ) := by exact_mod_cast (show 2 ≤ c by omega)
    linarith
  have : 1 ≤ (c:ℝ) := by exact_mod_cast hc
  linarith

lemma multiple_to_excess (n : ℕ) {B : Family} (hb : B.Nonempty) :
    batch n (seen multiple) B ≤ batch n (seen excess) B := by
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < 2^n)
  rw [← sum_plain,← sum_plain]
  exact sum_le_sum (fun i _ => multiple_le_excess (population_positive hb n i))

lemma multiple_le_one (n : ℕ) (B : Family) : batch n (seen multiple) B ≤ 1 := by
  induction n generalizing B with
  | zero => simp only [batch_zero,seen,multiple]; split <;> norm_num
  | succ n ih =>
    rw [batch_succ]
    linarith [ih (advance 0 B),ih (advance 1 B)]

end
end CollatzVisits.Windows
