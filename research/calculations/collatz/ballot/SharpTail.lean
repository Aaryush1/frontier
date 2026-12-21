import Tiling

/-!
# Matching finite-sample upper and lower estimates on both Collatz clocks
-/

open Finset Real CollatzConjecture
open scoped Classical
namespace CollatzVisits.Critical.Edge.Ballot
noncomputable section

def scale (m : ℕ) := (2/R)^m * ((m:ℝ)+8)^(3/2:ℝ)

lemma scale_id (m : ℕ) : scale m = 2^m * rate m := by
  unfold scale rate weight
  rw [div_pow]
  ring

lemma scale_pos (m : ℕ) : 0 < scale m := by
  rw [scale_id]
  exact mul_pos (by positivity) (rate_pos m)

lemma lowerPrice_pos : 0 < lowerPrice := by
  unfold lowerPrice diameter
  positivity

variable {M N m d t : ℕ} {F : ℕ → ℕ}

lemma tiles_price (h : 2^m ≤ N) :
    (N:ℝ) ≤ (2:ℝ)^m * ((N/2^m:ℕ)+1:ℝ) ∧
    ((N/2^m:ℕ)+1:ℝ) ≤ 2*(N/2^m:ℕ) ∧
    (2:ℝ)^m*(N/2^m:ℕ) ≤ N := by
  have hl : 1 ≤ N/2^m := (Nat.le_div_iff_mul_le (by positivity)).mpr (by simpa)
  have ht := Nat.mod_add_div N (2^m)
  have hu := Nat.mod_lt N (show 0 < 2^m by positivity)
  refine ⟨?_,?_,?_⟩
  · exact_mod_cast (show N ≤ 2^m * (N/2^m+1) by rw [mul_add,mul_one];omega)
  · exact_mod_cast (show N/2^m+1 ≤ 2*(N/2^m) by omega)
  · exact_mod_cast (show 2^m * (N/2^m) ≤ N by omega)

lemma images_lower (hc : clock F m t) (hm : 2 ≤ m) (h : 2^m ≤ N) (hd : d ≤ t) (M : ℕ) :
    (N:ℝ) ≤ 2 * lowerPrice * scale m * (images F M N t d).card := by
  obtain ⟨ha,hb,_⟩ := tiles_price h
  have hh := (Nat.cast_le (α:=ℝ)).mpr (many_images hc hd M N)
  rw [Nat.cast_mul,Nat.cast_mul] at hh
  have hr := R_pos
  have hw := weight_pos (3/2) m
  have hu : ((N/2^m:ℕ):ℝ) ≤ lowerPrice*rate m*(images F M N t d).card := by
    unfold lowerPrice rate
    field_simp
    linarith [mul_le_mul_of_nonneg_left (light_bound hm) (Nat.cast_nonneg (α:=ℝ) (N/2^m)),
      mul_le_mul_of_nonneg_left hh hw.le]
  rw [scale_id]
  calc
    _ ≤ _ := ha
    _ ≤ 2^m * (2 * (lowerPrice * rate m * (images F M N t d).card)) :=
      mul_le_mul_of_nonneg_left (hb.trans (mul_le_mul_of_nonneg_left hu (by norm_num)))
        (by positivity)
    _ = _ := by ring

lemma survivors_upper (hc : clock F m t) (h : 2^m ≤ N) (M : ℕ) :
    scale m * (tile (survivors F t) M N).card ≤ 2 * survivalPrice * N := by
  obtain ⟨_,hb,he⟩ := tiles_price h
  rw [scale_id,mul_assoc]
  calc
    _ ≤ 2^m * (2*(N/2^m:ℕ)*survivalPrice) := by
      exact mul_le_mul_of_nonneg_left ((tile_upper hc.2 _ _).trans
        (mul_le_mul_of_nonneg_right hb survivalPrice_pos.le)) (by positivity)
    _ = 2 * survivalPrice * (2^m*(N/2^m:ℕ)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left he (by have := survivalPrice_pos;positivity)

/-- Both the endpoint count of the strictly rising inputs, and the number
of starts not dropping below 1/65536 of their initial value, have the
same order. Every intermediate count obeys both estimates. -/
def sharp (F : ℕ → ℕ) (M N m t d : ℕ) :=
  let E := (images F M N t d).card
  let A := (tile (rising F t) M N).card
  let B := (tile (survivors F t) M N).card
  (N:ℝ) ≤ 2*lowerPrice*scale m*E ∧ E ≤ A ∧ A ≤ B ∧
    scale m*B ≤ 2*survivalPrice*N

theorem clock.sharp_bound (hc : clock F m t) (hm : 2 ≤ m) (h : 2^m ≤ N) (hd : d ≤ t)
    (M : ℕ) : sharp F M N m t d := by
  refine ⟨images_lower hc hm h hd M,card_image_le,?_,survivors_upper hc h M⟩
  apply card_le_card
  intro x hx
  obtain ⟨hh,hr⟩ := mem_filter.mp hx
  refine mem_filter.mpr ⟨hh,fun i hi ↦ ?_⟩
  rcases Nat.eq_zero_or_pos i with rfl|hp
  · simp only [Function.iterate_zero_apply];omega
  have := hr i hp hi
  omega

theorem shortcut_tail (M : ℕ) (hm : 2 ≤ m) (h : 2^m ≤ N) (hd : d ≤ m) :
    sharp T M N m m d := (short_clock m).sharp_bound hm h hd M

theorem ordinary_tail (M : ℕ) (hm : 2 ≤ m) (h : 2^m ≤ N) (hd : d ≤ m+target m) :
    sharp collatzStep M N m (m+target m) d :=
  (long_clock m).sharp_bound hm h hd M

end
end CollatzVisits.Critical.Edge.Ballot

#print axioms CollatzVisits.Critical.Edge.Ballot.scale_pos
#print axioms CollatzVisits.Critical.Edge.Ballot.lowerPrice_pos
#print axioms CollatzVisits.Critical.Edge.Ballot.survivalPrice_pos
#print axioms CollatzVisits.Critical.Edge.Ballot.shortcut_tail
#print axioms CollatzVisits.Critical.Edge.Ballot.ordinary_tail
