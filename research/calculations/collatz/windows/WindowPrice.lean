import WindowErrors
/-!
# Number of groups at small additive displacement

At each odd count q the displacement takes values on a translate of
the integer lattice. Charge a bounded number of small displacements
directly and pay for the others with the square-root sum.
-/
open Finset Real
namespace CollatzVisits.Windows
noncomputable section

variable {U : ℕ} {r : ℝ} {B : Family}

lemma tiny_card (h : valid U r B) :
    (B.filter (fun p => residue r p < 10000)).card ≤ (U+1)*10000 := by
  let encode := fun p : Label => (p.1,⌊residue r p⌋₊)
  have ha : ((range (U+1)) ×ˢ (range 10000)).card = (U+1)*10000 := by simp
  rw [← ha]
  apply card_le_card_of_injOn encode
  · intro p hp
    obtain ⟨hp,ht⟩ := mem_filter.mp hp
    refine mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (h p hp).1),mem_range.mpr ?_⟩
    change ⌊residue r p⌋₊ < 10000
    exact (Nat.floor_lt (h p hp).2).mpr (by norm_num;exact ht)
  intro p hp q hq he
  obtain ⟨ha,hb⟩ := Prod.mk.inj he
  have h1 := Nat.floor_le (h p (mem_filter.mp hp).1).2
  have h2 := Nat.floor_le (h q (mem_filter.mp hq).1).2
  have h3 := Nat.lt_floor_add_one (residue r p)
  have h4 := Nat.lt_floor_add_one (residue r q)
  rw [hb] at h1 h3
  unfold residue at h1 h2 h3 h4
  rw [ha] at h1 h3
  apply Prod.ext ha
  have h5 : p.2 < q.2+1 := by
    exact_mod_cast (show (p.2:ℝ) < q.2+1 by linarith)
  have h6 : q.2 < p.2+1 := by
    exact_mod_cast (show (q.2:ℝ) < p.2+1 by linarith)
  omega

lemma large_card (r : ℝ) (B : Family) :
    ((B.filter (fun p => ¬residue r p < 10000)).card:ℝ) * 100 ≤ area r B := by
  let A := B.filter (fun p => ¬residue r p < 10000)
  have h (p : Label) (hp : p ∈ A) : 100 ≤ radius r p := by
    have hu : (100:ℝ)^2 ≤ residue r p := by
      linarith [le_of_not_gt (mem_filter.mp hp).2]
    simpa only [radius,sqrt_sq (by norm_num : (0:ℝ) ≤ 100)] using sqrt_le_sqrt hu
  have hs := sum_le_sum (s:=A) h
  rw [sum_const,nsmul_eq_mul] at hs
  exact hs.trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ B)
    (fun p _ _ => radius_nonneg r p))

lemma card_control (h : valid U r B) :
    (B.card:ℝ) ≤ 10000 * ((U:ℝ)+1) + area r B / 100 := by
  have ht : ((B.filter (fun p => residue r p < 10000)).card:ℝ) ≤
      ((U:ℝ)+1)*10000 := by exact_mod_cast tiny_card h
  have hs := congrArg (Nat.cast : ℕ → ℝ)
    (card_filter_add_card_filter_not (s:=B) (fun p => residue r p < 10000))
  rw [Nat.cast_add] at hs
  linarith [large_card r B]

lemma area_decay (h : valid U r B) :
    (area (centre r 0) (advance 0 B) + area (centre r 1) (advance 1 B))/2 ≤
    (99/100) * area r B + 10000*((U:ℝ)+1) := by
  linarith [area_mean h,card_control h,area_nonneg r B]

end
end CollatzVisits.Windows
