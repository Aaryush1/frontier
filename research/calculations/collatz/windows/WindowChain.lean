import WindowLink
import WindowPrice
/-!
# A chain through the labels

Remove a point of minimum odd count and join it to the next minimum.
The sum of the successive differences of odd counts telescopes. Each
radius need be charged at most twice.
-/
open Finset Real
namespace CollatzVisits.Windows
noncomputable section

variable {U : ℕ} {r C : ℝ} {B : Family} {p q : Label}

lemma extra (hq : q ∈ B) (n i : ℕ) (p : Label) :
    excess (population n i (insert p B)) ≤ excess (population n i B) + gap n i p q := by
  unfold excess population gap
  rw [image_insert]
  split
  next he =>
    rw [he,insert_eq_of_mem (mem_image_of_mem _ hq),add_zero]
  next =>
    have h := Nat.cast_le (α:=ℝ) |>.mpr (card_insert_le (record n i p) (B.image (record n i)))
    push_cast at h
    linarith

lemma extra_mean (hp : p.1 ≤ q.1) (hq : q ∈ B) (n : ℕ) :
    batch n (seen excess) (insert p B) ≤ batch n (seen excess) B +
      Twins.run n Twins.live (link p q) := by
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < 2^n)
  rw [mul_add,← sum_plain,← sum_plain,← gap_sum hp,← sum_add_distrib]
  exact sum_le_sum (fun i _ => extra hq n i p)

lemma singleton_cost (n : ℕ) (p : Label) : batch n (seen excess) {p} = 0 := by
  induction n generalizing p with
  | zero => simp [seen,excess]
  | succ n ih => simp [batch_succ,advance,ih]

lemma chain (n : ℕ) (hC : 0 ≤ C)
    (ht : ∀ s, √((n:ℝ)+1) * Twins.run n Twins.live s ≤ C * Twins.bulk s)
    (h : valid U r B) (hp : p ∈ B) (hl : ∀ q ∈ B, p.1 ≤ q.1) :
    √((n:ℝ)+1) * batch n (seen excess) B ≤
      C * ((U:ℝ)-p.1 + 2*area r B + B.card - radius r p) := by
  induction B using Finset.strongInductionOn generalizing p with
  | _ B ih =>
    rcases (B.erase p).eq_empty_or_nonempty with hb | hb
    · have he : B = {p} := by rw [← insert_erase hp,hb];rfl
      have hi : (p.1:ℝ) ≤ U := by exact_mod_cast (h p hp).1
      rw [he,singleton_cost,mul_zero]
      apply mul_nonneg hC
      simp only [area,sum_singleton,card_singleton,Nat.cast_one]
      linarith [radius_nonneg r p]
    obtain ⟨q,hq,hmin⟩ := exists_min_image (B.erase p) Prod.fst hb
    have hq' := (mem_erase.mp hq).2
    have hv : valid U r (B.erase p) := fun j hj => h j (mem_erase.mp hj).2
    have hi := ih (B.erase p) (erase_ssubset hp) hv hq hmin
    have hlq := hl q hq'
    have hx := mul_le_mul_of_nonneg_left (extra_mean hlq hq n) (sqrt_nonneg ((n:ℝ)+1))
    rw [insert_erase hp] at hx
    have hm := (ht (link p q)).trans
      (mul_le_mul_of_nonneg_left (price_gap hlq (h p hp).2 (h q hq').2) hC)
    have hc : (B.card:ℝ) = ((B.erase p).card:ℝ) + 1 := by
      exact_mod_cast (card_erase_add_one hp).symm
    have ha : area r B = area r (B.erase p) + radius r p := (sum_erase_add _ _ hp).symm
    rw [hc,ha]
    linarith

lemma chain_price (n : ℕ) (hC : 0 ≤ C)
    (ht : ∀ s, √((n:ℝ)+1) * Twins.run n Twins.live s ≤ C * Twins.bulk s)
    (h : valid U r B) (hb : B.Nonempty) :
    √((n:ℝ)+1) * batch n (seen excess) B ≤
      C * (20000*((U:ℝ)+1) + 3 * area r B) := by
  obtain ⟨p,hp,hmin⟩ := exists_min_image B Prod.fst hb
  apply (chain n hC ht h hp hmin).trans
  apply mul_le_mul_of_nonneg_left _ hC
  linarith [card_control h,radius_nonneg r p,area_nonneg r B,
    Nat.cast_nonneg (α:=ℝ) p.1,Nat.cast_nonneg (α:=ℝ) U]

end
end CollatzVisits.Windows
