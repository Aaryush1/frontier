import RoundScale

/-!
# Comparing two observables across binary and ternary scales
-/
open Finset Real CollatzConjecture
namespace CollatzVisits.Clocks
open CollatzVisits.Twins CollatzVisits.Transfer
noncomputable section

structure UnitBound (f : ℕ → ℝ) : Prop where
  lo : ∀ x, 0 ≤ f x
  hi : ∀ x, f x ≤ 1

structure Compare (M a b : ℕ) (f g : ℕ → ℝ) : Prop where
  left : UnitBound f
  right : UnitBound g
  pair : ∀ n x y : ℕ, 2^(a+n)*M < x → 2^n*M < y →
    T^[a+n] x = T^[n] y → odds (a+n) x = b + odds n y → f x = g y

variable {M a b X Y L : ℕ} {f g : ℕ → ℝ} {ε : ℝ}

lemma UnitBound.size (p : UnitBound f) (B L : ℕ) :
    0 ≤ block f B L ∧ block f B L ≤ L := by
  unfold block
  refine ⟨sum_nonneg (fun _ _ ↦ p.lo _),?_⟩
  simpa using sum_le_sum (s:=range L) (fun i _ ↦ p.hi (B+i))

lemma UnitBound.avg (p : UnitBound f) (B L : ℕ) :
    0 ≤ average f B L ∧ average f B L ≤ 1 := by
  obtain ⟨hl,hu⟩ := p.size B L
  unfold average
  refine ⟨div_nonneg hl (by positivity),?_⟩
  by_cases h : L = 0
  · simp [h]
  exact (div_le_one (by positivity)).mpr hu
lemma UnitBound.prefix_distance (p : UnitBound f) (X Y : ℕ) :
    (X:ℝ) * |average f 0 X - average f 0 Y| ≤ |(X:ℝ)-Y| := by
  by_cases hx : X = 0
  · simp [hx]
  have draw : (X:ℝ) * |average f 0 X - average f 0 Y| =
      |block f 0 X - X * average f 0 Y| := by
    rw [←abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) X),←abs_mul,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) X),
      mul_sub,average,mul_div_cancel₀ _ (by positivity)]
  have hY : Y * average f 0 Y = block f 0 Y := by
    by_cases h : Y = 0
    · simp [h,block]
    rw [average,mul_div_cancel₀ _ (by positivity)]
  rw [draw]
  rcases le_total X Y with h|h
  · obtain ⟨q,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [block_add,zero_add] at hY
    obtain ⟨low,high⟩ := p.size X q
    have hb := mul_nonneg (Nat.cast_nonneg (α:=ℝ) q) (p.avg 0 (X+q)).1
    have ht := mul_le_mul_of_nonneg_left (p.avg 0 (X+q)).2 (Nat.cast_nonneg (α:=ℝ) q)
    rw [abs_of_nonpos (sub_nonpos.mpr (Nat.cast_le.mpr h))]
    rw [Nat.cast_add] at hY ⊢
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  obtain ⟨q,rfl⟩ := Nat.exists_eq_add_of_le h
  have hy := p.avg 0 Y
  obtain ⟨low,high⟩ := p.size Y q
  have hb := mul_nonneg (Nat.cast_nonneg (α:=ℝ) q) hy.1
  have ht := mul_le_mul_of_nonneg_left hy.2 (Nat.cast_nonneg (α:=ℝ) q)
  rw [abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr h)),block_add,zero_add,Nat.cast_add]
  exact abs_le.mpr ⟨by linarith,by linarith⟩
lemma UnitBound.rounding (p : UnitBound f) (hl : 0 < L) (hx : 0 < X) (he : 0 ≤ ε)
    (hd : L * (X:ℝ) ≤ (1+ε) * (L+1:ℝ) * Y) (hy : Y ≤ X) :
    |average f 0 X - average f 0 Y| ≤ ε + (1+ε) / L := by
  have hx' : (0:ℝ) < X := by exact_mod_cast hx
  have hl' : (0:ℝ) < L := by exact_mod_cast hl
  have hy' : (Y:ℝ) ≤ X := by exact_mod_cast hy
  have h := p.prefix_distance X Y
  rw [abs_of_nonneg (sub_nonneg.mpr hy')] at h
  apply le_of_mul_le_mul_left _ (mul_pos hl' hx')
  calc
    _ ≤ L * ((X:ℝ) - Y) := by rw [mul_assoc];exact mul_le_mul_of_nonneg_left h hl'.le
    _ ≤ (ε * L + (1+ε)) * (X:ℝ) := by
      have hke : 0 ≤ ε * L + (1+ε) := by positivity
      linarith [mul_le_mul_of_nonneg_left hy' hke]
    _ = _ := by field_simp

lemma UnitBound.round_right (p : UnitBound f) (hl : 0 < L) (hY : 0 < Y)
    (hs : 3^b * L ≤ Y) (hl' : Y ≤ 3^b*(L+1)) :
    |average f 0 Y - average f 0 (3^b*L)| ≤ 1 / (L:ℝ) := by
  apply le_trans (p.rounding hl hY (le_refl 0) _ hs)
  · simp
  have le : (Y:ℝ) ≤ 3^b*(L+1:ℝ) := by exact_mod_cast hl'
  push_cast
  linarith [mul_le_mul_of_nonneg_left le (Nat.cast_nonneg (α:=ℝ) L)]

lemma UnitBound.round_left (p : UnitBound f) (hl : 0 < L) (hx : 0 < X) (hY : 0 < Y)
    (he : 0 < ε) (hs : 3^b * L ≤ Y) (hl' : Y ≤ 3^b*(L+1))
    (h₁ : ratio a b ≤ (X:ℝ)/Y) (h₂ : (X:ℝ)/Y < (1+ε)*ratio a b) :
    |average f 0 X - average f 0 (2^a * L)| ≤ ε + (1+ε)/L := by
  have hr : (0:ℝ) < Y := by exact_mod_cast hY
  rw [le_div_iff₀ hr] at h₁
  rw [div_lt_iff₀ hr] at h₂
  have le : (Y:ℝ) ≤ 3^b*(L+1:ℝ) := by exact_mod_cast hl'
  have ge : 3^b*(L:ℝ) ≤ Y := by exact_mod_cast hs
  have eq : ratio a b * 3^b = 2^a := div_mul_cancel₀ _ (by positivity)
  apply p.rounding hl hx he.le
  · have h := mul_le_mul_of_nonneg_left le
      (mul_nonneg (by linarith : 0 ≤ 1+ε) (ratio_pos a b).le)
    have hi := mul_le_mul_of_nonneg_left (h₂.le.trans h) (Nat.cast_nonneg (α:=ℝ) L)
    push_cast
    rw [←eq]
    linarith
  have ii := (mul_le_mul_of_nonneg_left ge (ratio_pos a b).le).trans h₁
  rw [←mul_assoc,eq] at ii
  exact_mod_cast ii


lemma Compare.row_estimate (p : Compare M a b f g) (n B u v i : ℕ) (hB : 2^n * M < B) :
    |f (2^a * (B+i) + u) - g (3^b * (B+i) + v)| ≤ row a b n B u v i := by
  rw [row,cost_formula]
  split
  next h =>
    have hx : 2^(a+n)*M < 2^a*(B+i)+u := by
      rw [pow_add,mul_assoc]
      have := Nat.mul_lt_mul_of_pos_left (hB.trans_le (Nat.le_add_right B i))
        (by positivity : 0 < 2^a)
      omega
    have hy : 2^n*M < 3^b*(B+i)+v := by
      have h := Nat.le_mul_of_pos_left (B+i) (by positivity : 0 < 3^b)
      omega
    rw [p.pair _ _ _ hx hy h.1 h.2,sub_self,abs_zero]
  apply abs_le.mpr
  constructor
  · linarith [p.left.lo (2^a * (B+i) + u),p.right.hi (3^b * (B+i) + v)]
  · linarith [p.left.hi (2^a * (B+i) + u),p.right.lo (3^b * (B+i) + v)]

end
end CollatzVisits.Clocks
