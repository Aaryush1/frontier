import Peaks

/-!
# How many parity words must occur?

Length-w shortcut parity blocks identify inputs below 2^w. Together
with peak savings, this yields injective windows for long trajectories.
The block can extend beyond the end of the interval of starting times.
-/

namespace CollatzPieces
open CollatzVisits

/-- The next w parity letters from a given input, true for an even step. -/
def word (w x : ℕ) : Fin w → Bool := fun j => decide (Even (T^[j.val] x))

lemma word_injective {w x y : ℕ} (hx : x < 2^w) (hy : y < 2^w)
    (h : word w x = word w y) : x = y := by
  have one {a b : ℕ} (hb : b < 2^w) (he : word w a = word w b) : b ≤ a := by
    obtain ⟨k,c,_,_,hf⟩ := affine a w
    have ha := hf a (fun _ _ => Iff.rfl)
    have hb' := hf b (by
      intro i hi
      have hw := congrFun he.symm ⟨i,hi⟩
      simpa [word] using hw)
    have hd : 2^w ∣ b-a := by
      refine (Nat.Coprime.pow w k (by decide : Nat.Coprime 2 3)).dvd_of_dvd_mul_left ?_
      refine ⟨T^[w] b - T^[w] a,?_⟩
      rw [Nat.mul_sub,Nat.mul_sub,ha,hb',Nat.add_sub_add_right]
    by_contra! hlt
    have := Nat.le_of_dvd (Nat.sub_pos_of_lt hlt) hd
    omega
  exact Nat.le_antisymm (one hx h.symm) (one hy h)

variable {x t : ℕ}

/-- If the first t+1 inputs are distinct, the parity words of length w
starting there are all distinct as soon as the height bound fits. -/
lemma ValuationBound.distinct_words (h : ValuationBound) (A D : ℕ) :
    ∃ H : ℕ, ∀ {x t w : ℕ}, H < t → 0 < x → x ≤ 2^(D*(Nat.log 2 t+1)) →
      Set.InjOn (fun i => T^[i] x) (Set.Iic t) →
      3^(odds t x) ≤ 2^(odds t x+w) * t^A →
      Set.InjOn (fun i => word w (T^[i] x)) (Set.Iic t) := by
  obtain ⟨H,hH⟩ := h.peak A D
  refine ⟨H,?_⟩
  intro x t w ht hx hb hs hw
  have hsmall (i : ℕ) (hi : i ≤ t) : T^[i] x < 2^w := by
    have hp := hH ht hx hb i hi
    rw [ratio,div_pow,le_div_iff₀ (by positivity)] at hp
    have hi' : t^A*(T^[i] x+1)*2^(odds t x) ≤ 3^(odds t x) := by exact_mod_cast hp
    have he : 0 < t := (Nat.zero_le H).trans_lt ht
    change T^[i] x+1 ≤ 2^w
    apply Nat.le_of_mul_le_mul_left _ (show 0 < t^A by positivity)
    apply Nat.le_of_mul_le_mul_right _ (show 0 < 2^(odds t x) by positivity)
    exact hi'.trans (hw.trans_eq (by rw [pow_add]; ring))
  intro i hi j hj he
  exact hs hi hj (word_injective (hsmall i hi) (hsmall j hj) he)

lemma Primitive.distinct (h : Primitive x t) :
    Set.InjOn (fun i => T^[i] x) (Set.Iio t) := by
  have one (i j : ℕ) (hj : j < t) (he : T^[i] x = T^[j] x) : j ≤ i := by
    by_contra! hi
    apply (h.shift (a:=i) (by omega)).first (j-i) (by omega) (by omega)
    rw [← Function.iterate_add_apply,Nat.sub_add_cancel hi.le]
    exact he.symm
  intro i hi j hj he
  exact Nat.le_antisymm (one j i hi he.symm) (one i j hj he)

/-- The whole cyclic parity word is distinguished at every offset.
One may subtract any fixed multiple of log₂ t from the elementary width
t − floor(log₃(2^t)), for all sufficiently long primitive cycles. -/
lemma ValuationBound.cyclic_words (h : ValuationBound) (A : ℕ) :
    ∃ H : ℕ, ∀ {x t w : ℕ}, H < t → Primitive x t →
      t ≤ w+Nat.log 3 (2^t)+A*Nat.log 2 t →
      Set.InjOn (fun i => word w (T^[i] x)) (Set.Iio t) := by
  obtain ⟨H,hH⟩ := h.cycle_peak A
  refine ⟨H,?_⟩
  intro x t w ht hx hw
  let e := Nat.log 3 (2^t)
  have hb (i : ℕ) : T^[i] x < 2^w := by
    have hpe := hH ht hx i
    have h3 : 3^e ≤ 2^t := Nat.pow_log_le_self 3 (by positivity)
    have he := Nat.pow_le_pow_left (Nat.pow_log_le_self 2 hx.length.ne') A
    change T^[i] x+1 ≤ 2^w
    apply Nat.le_of_mul_le_mul_left _ (show 0 < t^A by have := hx.length; positivity)
    apply Nat.le_of_mul_le_mul_right _ (show 0 < 2^e by positivity)
    calc
      _ ≤ 3^e := hpe
      _ ≤ 2^t := h3
      _ ≤ 2^(w+e+A*Nat.log 2 t) := Nat.pow_le_pow_right (by decide) hw
      _ = (2^(Nat.log 2 t))^A * 2^w * 2^e := by
        rw [pow_add,pow_add,Nat.mul_comm A, pow_mul]
        ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ he)
  intro i hi j hj he
  exact hx.distinct hi hj (word_injective (hb i) (hb j) he)

end CollatzPieces

/-
# How long before even one parity block can repeat?

Any injective initial trajectory has at least 1/log₂(3/2) times
the word length many distinct factors, with an additional term
larger than any fixed multiple of the logarithm. The estimate
holds for consecutive starting positions from zero, with no gaps.
-/
namespace CollatzPieces
open CollatzVisits Finset

noncomputable def linearLength (w : ℕ) : ℕ :=
  ⌊(w:ℝ)*Real.log 2 / Real.log (3/2)⌋₊

lemma linearPow (w : ℕ) : ratio^(linearLength w) ≤ 2^w := by
  have h : 0 < Real.log (3/2) := Real.log_pos (by norm_num)
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl : (linearLength w:ℝ)*Real.log (3/2) ≤ (w:ℝ)*Real.log 2 :=
    (le_div_iff₀ h).mp (Nat.floor_le (by positivity))
  have he : ((3:ℝ)/2)^(linearLength w) ≤ (2:ℝ)^w := by
    rw [← Real.log_le_log_iff (by positivity) (by positivity),Real.log_pow,Real.log_pow]
    exact hl
  rw [ratio,div_pow,div_le_iff₀ (by positivity)]
  rw [div_pow,div_le_iff₀ (by positivity)] at he
  exact_mod_cast he

lemma linearLower (w : ℕ) : w ≤ linearLength w := by
  have h : 0 < Real.log (3/2) := Real.log_pos (by norm_num)
  have h2 : Real.log (3/2) ≤ Real.log 2 := Real.log_le_log (by norm_num) (by norm_num)
  apply Nat.le_floor
  rw [le_div_iff₀ h]
  exact mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)

noncomputable def extent (A w : ℕ) : ℕ :=
  linearLength w + A*Nat.log 2 w

lemma extent_fit (A w k : ℕ) (hw : 0 < w) (hk : k ≤ extent A w) :
    3^k ≤ 2^(k+w)*(extent A w)^A := by
  have ht : w ≤ extent A w := (linearLower w).trans (Nat.le_add_right _ _)
  have h2 : ratio^(Nat.log 2 w) ≤ (extent A w:ℚ) := by
    calc
      _ ≤ (2:ℚ)^(Nat.log 2 w) :=
        pow_le_pow_left₀ ratio_pos.le (by norm_num [ratio]) _
      _ ≤ w := by exact_mod_cast Nat.pow_log_le_self 2 hw.ne'
      _ ≤ _ := by exact_mod_cast ht
  have hq : ratio^k ≤ (2:ℚ)^w*(extent A w:ℚ)^A := by
    refine (pow_le_pow_right₀ ratio_ge hk).trans ?_
    have e : ratio^(extent A w) = ratio^(linearLength w)*(ratio^(Nat.log 2 w))^A := by
      rw [extent, pow_add, Nat.mul_comm A, pow_mul]
    rw [e]
    exact mul_le_mul (linearPow w) (pow_le_pow_left₀ (pow_nonneg ratio_pos.le _) h2 _)
      (pow_nonneg (pow_nonneg ratio_pos.le _) _) (by positivity)
  rw [ratio,div_pow,div_le_iff₀ (by positivity)] at hq
  have he : 3^k ≤ 2^w*(extent A w)^A*2^k := by exact_mod_cast hq
  exact he.trans_eq (by rw [pow_add]; ring)

theorem ValuationBound.first_repeat (h : ValuationBound) (A D : ℕ) :
    ∃ H : ℕ, ∀ {x w : ℕ}, H < w → 0 < x → x ≤ 2^(D*(Nat.log 2 w+1)) →
      Set.InjOn (fun i => T^[i] x) (Set.Iic (extent A w)) →
      Set.InjOn (fun i => word w (T^[i] x)) (Set.Iic (extent A w)) := by
  obtain ⟨H,hH⟩ := h.distinct_words A D
  refine ⟨H,?_⟩
  intro x w hw hx hx' hi
  have ht : w ≤ extent A w := (linearLower w).trans (Nat.le_add_right _ _)
  apply hH (hw.trans_le ht) hx _ hi (extent_fit A w _ ((Nat.zero_le H).trans_lt hw) (odds_le _ _))
  exact hx'.trans (Nat.pow_le_pow_right (by decide)
    (Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.log_mono_right ht) _)))

/-- Count all distinct factors in the infinite shortcut parity sequence. -/
noncomputable def factorCount (x w : ℕ) : ℕ :=
  Set.ncard (Set.range (fun i : ℕ => word w (T^[i] x)))

theorem ValuationBound.factor_growth (h : ValuationBound) {x : ℕ}
    (hi : Function.Injective (fun i => T^[i] x)) (A : ℕ) :
    ∃ H : ℕ, ∀ w > H, linearLength w + A * Nat.log 2 w < factorCount x w := by
  have hx : 0 < x := by
    by_contra! he
    have e := hi (a₁:=1) (a₂:=0) (by simp [Nat.eq_zero_of_le_zero he,T])
    omega
  obtain ⟨H,hH⟩ := h.first_repeat A x
  refine ⟨H,?_⟩
  intro w hw
  have hi' := hH hw hx ((Nat.lt_two_pow_self (n:=x)).le.trans
    (Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_right _ (by omega)))) hi.injOn
  let f := fun i : ℕ => word w (T^[i] x)
  have hle := Set.ncard_le_ncard (s:=f '' Set.Iic (extent A w)) (t:=Set.range f)
    (Set.image_subset_range _ _) (Set.toFinite _)
  rw [Set.InjOn.ncard_image hi', Set.ncard_Iic_nat] at hle
  exact hle

end CollatzPieces
