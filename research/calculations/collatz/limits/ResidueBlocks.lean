import HighDigits

/-!
# A cyclic shift carrying a fixed low residue into a uniform sample
-/
open Finset Real CollatzConjecture
namespace CollatzVisits.Transfer
open CollatzVisits.Twins
noncomputable section


variable {j D : ℕ} {f : R3 j → ℝ} {δ : ℝ}

lemma digit_val (hd : D ∣ 3^j) {r : ℕ} (hr : r < D) (k : ℕ) :
    (((D*k+r:ℕ) : R3 j)).val = D*(k%(3^j/D)) + r := by
  let b := 3^j / D
  have h : D*b=3^j := Nat.mul_div_cancel' hd
  have hb : 0 < b := Nat.pos_of_mul_pos_left (by rw [h]; positivity)
  have hl : D*(k%b) + r < 3^j := by
    apply lt_of_lt_of_le _ ((Nat.mul_le_mul_left D (Nat.mod_lt k hb)).trans_eq h)
    rw [Nat.mul_succ]
    omega
  have he : D*k+r = D*(k%b)+r + 3^j*(k/b) := by
    conv => lhs; arg 1; arg 2; rw [←Nat.mod_add_div k b]
    rw [←h];ring
  have eq : (((D*k+r:ℕ) : R3 j)) = ((D*(k%b)+r : ℕ) : R3 j) := by
    have hz : ((3^j:ℕ) : R3 j) = 0 := (ZMod.natCast_eq_zero_iff ..).mpr dvd_rfl
    rw [he,Nat.cast_add,Nat.cast_mul,hz,zero_mul,add_zero]
  rw [eq,ZMod.val_natCast_of_lt hl]

def nearby (D : ℕ) (v a : R3 j) := v + ((D*(a.val/D):ℕ) : R3 j)

def offset (D : ℕ) (v : R3 j) := ((D*(v.val/D):ℕ) : R3 j)

lemma nearby_digit (hd : D ∣ 3^j) (v a : R3 j) :
    (nearby D v a).val = D*((v.val/D + a.val/D)%(3^j/D)) + v.val%D := by
  have hp : 0 < D := Nat.pos_of_dvd_of_pos hd (by positivity)
  have he : nearby D v a = ((D*(v.val/D + a.val/D) + v.val%D:ℕ) : R3 j) := by
    rw [mul_add,add_right_comm,Nat.div_add_mod,Nat.cast_add,ZMod.natCast_zmod_val,nearby]
  rw [he,digit_val hd (Nat.mod_lt _ hp)]

lemma offset_digit (hd : D ∣ 3^j) (v a : R3 j) :
    (offset D v + a).val = D*((v.val/D + a.val/D)%(3^j/D)) + a.val%D := by
  have hp : 0 < D := Nat.pos_of_dvd_of_pos hd (by positivity)
  have he : offset D v + a = ((D*(v.val/D + a.val/D) + a.val%D:ℕ) : R3 j) := by
    rw [mul_add,add_assoc,Nat.div_add_mod,Nat.cast_add,ZMod.natCast_zmod_val,offset]
  rw [he,digit_val hd (Nat.mod_lt _ hp)]

def LocalVariation (D : ℕ) (δ : ℝ) (f : R3 j → ℝ) : Prop :=
  ∀ v a, v.val ≤ a.val + D → a.val ≤ v.val + D → |f v - f a| ≤ δ

lemma card_three (j : ℕ) : ((Fintype.card (R3 j):ℕ) : ℝ) = 3^j := by
  rw [ZMod.card,Nat.cast_pow,Nat.cast_ofNat]

lemma LocalVariation.total (hv : LocalVariation D δ f) (hd : D ∣ 3^j) (v : R3 j) :
    |(∑ a, f (nearby D v a)) - ∑ a, f a| ≤ 3^j * δ := by
  have h₀ : ∑ a, f (offset D v + a) = ∑ a, f a := Equiv.sum_comp (Equiv.addLeft (offset D v)) f
  have h₁ : ∑ _ : R3 j, δ = (3:ℝ)^j*δ := by rw [sum_const,card_univ,nsmul_eq_mul,card_three]
  rw [←h₀,←h₁,←sum_sub_distrib]
  refine le_trans (abs_sum_le_sum_abs _ _) (sum_le_sum fun a _ ↦ ?_)
  have hp := Nat.pos_of_dvd_of_pos hd (by positivity)
  have av := Nat.mod_lt a.val hp
  have vv := Nat.mod_lt v.val hp
  apply hv <;> rw [nearby_digit hd,offset_digit hd] <;> omega

end
end CollatzVisits.Transfer
