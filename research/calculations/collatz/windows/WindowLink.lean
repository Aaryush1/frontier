import WindowAverage
import WindowErrors
import TwinUpper
import TwinLower
/-!
# Comparing two labels

The difference m of the odd counts measures the vertical separation.
The normalized affine offset is controlled by the additive displacements
of the two individual labels.
-/
open Finset Real
namespace CollatzVisits.Windows
noncomputable section

def link (p q : Label) : Twins.S :=
  (q.1 - p.1, (q.2:ℤ) - 3^(q.1-p.1) * p.2)

def gap (n i : ℕ) (p q : Label) : ℝ :=
  if record n i p = record n i q then 0 else 1

variable {p q : Label} {r : ℝ}

lemma value_line (p : Label) : Twins.line (fun x => value x p) :=
  ⟨3^p.1,p.2,(show Odd (3:ℕ) by decide).pow,fun _ => rfl⟩

lemma value_link (hp : p.1 ≤ q.1) (i : ℕ) :
    Twins.linked (link p q) (value i p) (value i q) := by
  have he : (3:ℤ)^q.1 = 3^(q.1-p.1) * 3^p.1 := by
    rw [← pow_add,Nat.sub_add_cancel hp]
  simp only [Twins.linked,link,value]
  push_cast
  rw [he]
  ring

lemma gap_miss (hp : p.1 ≤ q.1) (n i : ℕ) :
    gap n i p q = Twins.miss (link p q).1 n (value i p) (value i q) := by
  have hm : (link p q).1 = q.1-p.1 := rfl
  rw [hm,gap,Twins.miss]
  split <;> split <;> simp only [record,Prod.mk.injEq] at * <;> grind

lemma gap_sum (hp : p.1 ≤ q.1) (n : ℕ) :
    ∑ i ∈ range (2^n), gap n i p q = 2^n * Twins.run n Twins.live (link p q) := by
  simp_rw [gap_miss hp]
  exact Twins.exact_walk n _ _ _ (value_line p) (value_line q) (value_link hp)

lemma link_offset (hp : p.1 ≤ q.1) (h1 : 0 ≤ residue r p) (h2 : 0 ≤ residue r q) :
    Twins.offset (link p q) ≤ residue r p + residue r q := by
  let m := q.1-p.1
  have he : (3:ℝ)^q.1 = 3^m * 3^p.1 := by
    rw [← pow_add,show m+p.1=q.1 from Nat.sub_add_cancel hp]
  have hd : ((link p q).2:ℝ) = residue r q - 3^m * residue r p := by
    simp only [link,residue]
    push_cast
    rw [he]
    unfold m
    ring
  have ha : (((link p q).2.natAbs):ℝ) = |((link p q).2:ℝ)| := by
    rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
  rw [Twins.offset,ha,hd,div_le_iff₀ (by positivity)]
  change _ ≤ _ * (3:ℝ)^m
  have hu : 1 ≤ (3:ℝ)^m := one_le_pow₀ (by norm_num)
  have ht := mul_le_mul_of_nonneg_left hu h2
  have hb := mul_nonneg h1 (zero_le_one.trans hu)
  rw [abs_le]
  constructor <;> linarith

lemma link_weight (hp : p.1 ≤ q.1) (h1 : 0 ≤ residue r p) (h2 : 0 ≤ residue r q) :
    Twins.weight (link p q) ≤ radius r p + radius r q := by
  have hx : radius r p ^ 2 = residue r p := sq_sqrt h1
  have hy : radius r q ^ 2 = residue r q := sq_sqrt h2
  rw [Twins.weight,sqrt_le_iff]
  constructor
  · exact add_nonneg (radius_nonneg _ _) (radius_nonneg _ _)
  nlinarith [link_offset hp h1 h2,mul_nonneg (radius_nonneg r p) (radius_nonneg r q)]

lemma price_gap (hp : p.1 ≤ q.1) (h1 : 0 ≤ residue r p) (h2 : 0 ≤ residue r q) :
    Twins.bulk (link p q) ≤ (q.1:ℝ) - p.1 + radius r p + radius r q + 1 := by
  have hm : Twins.height (link p q) = (q.1:ℝ) - p.1 := Nat.cast_sub hp
  rw [Twins.bulk,hm]
  linarith [link_weight hp h1 h2]

end
end CollatzVisits.Windows
