import GrowthDefs

/-!
# A rational algebra of controlled germs

On clearing denominators in any finite family, all numerators are integral
and satisfy a single exponential bound. Adding two elements costs one unit
in the exponent once the growth parameter is positive.
-/

namespace Vocabulary
open Filter Finset
open scoped Classical
noncomputable section

variable {N : ℕ → ℕ} {x y : BoundaryField}

lemma common_ne_zero {D C : ℕ} (hD : 0 < D) : common N D C ≠ 0 := by
  intro h
  change (↑(fun n ↦ (D:ℚ) * 6^(C*N n)) : BoundaryField) = ↑(fun _ : ℕ ↦ (0:ℚ)) at h
  obtain ⟨n,hn⟩ := (Germ.coe_eq.mp h).exists
  exact (show (D:ℚ)*6^(C*N n) ≠ 0 by positivity) hn

lemma common_mul (N : ℕ → ℕ) (D C d c : ℕ) :
    common N D C * common N d c = common N (D*d) (C+c) := by
  change (↑(fun n ↦ (D:ℚ)*6^(C*N n) * ((d:ℚ)*6^(c*N n))) : BoundaryField) =
    ↑(fun n ↦ ((D*d:ℕ):ℚ)*6^((C+c)*N n))
  apply Germ.coe_eq.mpr
  filter_upwards [] with n
  rw [Nat.cast_mul,add_mul,pow_add]
  ring

lemma integral_mul_common (N : ℕ → ℕ) (d c : ℕ) (z : ℕ → ℤ) :
    integral z * common N d c = integral (fun n ↦ z n * (d:ℤ) * 6^(c*N n)) := by
  change (↑(fun n ↦ (z n:ℚ) * ((d:ℚ)*6^(c*N n))) : BoundaryField) =
    ↑(fun n ↦ ((z n * (d:ℤ) * 6^(c*N n) : ℤ):ℚ))
  apply Germ.coe_eq.mpr
  filter_upwards [] with n
  push_cast
  ring

lemma integral_mul (z w : ℕ → ℤ) :
    integral z * integral w = integral (fun n ↦ z n * w n) := by
  change (↑(fun n ↦ (z n:ℚ) * (w n:ℚ)) : BoundaryField) =
    ↑(fun n ↦ ((z n * w n : ℤ):ℚ))
  exact Germ.coe_eq.mpr (Eventually.of_forall fun n ↦ (Int.cast_mul _ _).symm)

lemma integral_add (z w : ℕ → ℤ) :
    integral z + integral w = integral (fun n ↦ z n + w n) := by
  change (↑(fun n ↦ (z n:ℚ) + (w n:ℚ)) : BoundaryField) =
    ↑(fun n ↦ ((z n + w n : ℤ):ℚ))
  exact Germ.coe_eq.mpr (Eventually.of_forall fun n ↦ (Int.cast_add _ _).symm)

private lemma fixed_le {n : ℕ} (hn : 1 ≤ n) (D : ℕ) : D ≤ 2^(D*n) :=
  Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_right D hn))

private lemma six_le (n C : ℕ) : 6^(C*n) ≤ 2^(3*C*n) := by
  rw [Nat.mul_assoc 3 C,pow_mul (2:ℕ)]
  exact Nat.pow_le_pow_left (by decide : 6 ≤ 2^3) _

lemma common_moderate (hN : Tendsto N (hyperfilter ℕ : Filter ℕ) atTop)
    (D C : ℕ) : Moderate N (common N D C) := by
  refine ⟨1,0,D+3*C,by decide,fun n ↦ (D:ℤ)*6^(C*N n),?_,?_⟩
  · filter_upwards [hN.eventually (eventually_ge_atTop 1)] with n hn
    rw [Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_pow,add_mul,pow_add]
    exact Nat.mul_le_mul (fixed_le hn _) (six_le _ _)
  · rw [common_mul,mul_one,add_zero]
    unfold common integral
    apply Germ.coe_eq.mpr
    filter_upwards [] with n
    push_cast
    rfl

lemma moderate_rat (hN : Tendsto N (hyperfilter ℕ : Filter ℕ) atTop)
    (q : ℚ) : Moderate N (algebraMap ℚ BoundaryField q) := by
  refine ⟨q.den,0,q.num.natAbs,q.den_pos,fun _ ↦ q.num,?_,?_⟩
  · filter_upwards [hN.eventually (eventually_ge_atTop 1)] with n hn
    exact fixed_le hn _
  · let U := (hyperfilter ℕ : Filter ℕ)
    let ρ : ℚ →+* Germ U ℚ := (Germ.coeRingHom U).comp (Pi.constRingHom ℕ ℚ)
    have hρ : algebraMap ℚ BoundaryField = ρ := Subsingleton.elim _ _
    rw [hρ]
    change (↑(fun n ↦ q * ((q.den:ℚ) * 6^(0*N n))) : BoundaryField) =
      ↑(fun _ : ℕ ↦ (q.num:ℚ))
    apply Germ.coe_eq.mpr
    filter_upwards [] with n
    simp

/-- The scale is common to the whole finite family, including a uniform bound
on the re-scaled integral representatives. -/
theorem clear_moderate (hN : Tendsto N (hyperfilter ℕ : Filter ℕ) atTop)
    {ι : Type} [Fintype ι] (x : ι → BoundaryField) (hx : ∀ i, Moderate N (x i)) :
    ∃ D C R : ℕ, 0 < D ∧ ∃ y : ι → ℕ → ℤ,
      (∀ i, ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), (y i n).natAbs ≤ 2^(R*N n)) ∧
      ∀ i, x i * common N D C = integral (y i) := by
  unfold Moderate at hx
  choose d c r h using hx
  choose z hz he using fun i ↦ (h i).2
  let D := ∏ i, d i
  let C := univ.sup c
  let R := univ.sup r
  let a := fun i ↦ D / d i
  let b := fun i ↦ C - c i
  have hD : 0 < D := prod_pos fun i _ ↦ (h i).1
  refine ⟨D,C,R+D+3*C,hD,fun i n ↦ z i n * (a i:ℤ) * 6^(b i*N n),?_,?_⟩
  · intro i
    filter_upwards [hz i, hN.eventually (eventually_ge_atTop 1)] with n hn hp
    have hr : r i ≤ R := le_sup (f := r) (mem_univ i)
    have hz' := hn.trans (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right (N n) hr))
    have ha : a i ≤ 2^(D*N n) := (Nat.div_le_self _ _).trans (fixed_le hp _)
    have hb : 6^(b i*N n) ≤ 2^(3*C*N n) :=
      (Nat.pow_le_pow_right (by decide : 0 < 6) (Nat.mul_le_mul_right _ (Nat.sub_le _ _))).trans
        (six_le _ _)
    rw [Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_pow,
      add_mul,add_mul,pow_add,pow_add]
    exact Nat.mul_le_mul (Nat.mul_le_mul hz' ha) hb
  · intro i
    have hd : d i * a i = D := Nat.mul_div_cancel' (dvd_prod_of_mem d (mem_univ i))
    have hc : c i + b i = C := Nat.add_sub_of_le (le_sup (f := c) (mem_univ i))
    have hm : common N D C = common N (d i) (c i) * common N (a i) (b i) := by
      rw [common_mul,hd,hc]
    rw [hm,←mul_assoc,he,integral_mul_common]

lemma Moderate.mul (hx : Moderate N x) (hy : Moderate N y) : Moderate N (x*y) := by
  obtain ⟨D,C,R,hD,z,hz,he⟩ := hx
  obtain ⟨d,c,r,hd,w,hw,hf⟩ := hy
  refine ⟨D*d,C+c,R+r,Nat.mul_pos hD hd,fun n ↦ z n * w n,?_,?_⟩
  · filter_upwards [hz,hw] with n h₁ h₂
    rw [Int.natAbs_mul,add_mul,pow_add]
    exact Nat.mul_le_mul h₁ h₂
  · rw [←common_mul,mul_mul_mul_comm,he,hf,integral_mul]

lemma Moderate.add (hx : Moderate N x) (hy : Moderate N y)
    (hN : Tendsto N (hyperfilter ℕ : Filter ℕ) atTop) : Moderate N (x+y) := by
  obtain ⟨D,C,R,hD,z,hz,he⟩ := clear_moderate hN (fun b : Bool ↦ if b then x else y)
    (by intro b; cases b; exact hy; exact hx)
  refine ⟨D,C,R+1,hD,fun n ↦ z true n + z false n,?_,?_⟩
  · filter_upwards [hz true,hz false,hN.eventually (eventually_ge_atTop 1)] with n ht hf hp
    refine (Int.natAbs_add_le _ _).trans ((Nat.add_le_add ht hf).trans ?_)
    rw [←Nat.mul_two,←pow_succ,add_mul,one_mul]
    exact Nat.pow_le_pow_right (by decide) (Nat.add_le_add_left hp _)
  · have ht : x * common N D C = integral (z true) := he true
    have hf : y * common N D C = integral (z false) := he false
    rw [add_mul,ht,hf,integral_add]

/-- Rational subalgebra of germs with controlled growth and denominators. -/
def moderateAlgebra (hN : Tendsto N (hyperfilter ℕ : Filter ℕ) atTop) :
    Subalgebra ℚ BoundaryField where
  carrier := {x | Moderate N x}
  mul_mem' hx hy := Moderate.mul hx hy
  add_mem' hx hy := Moderate.add hx hy hN
  algebraMap_mem' q := moderate_rat hN q
  zero_mem' := by simpa using moderate_rat hN 0
  one_mem' := by simpa using moderate_rat hN 1

@[simp] lemma mem_moderateAlgebra (hN : Tendsto N (hyperfilter ℕ : Filter ℕ) atTop) :
    x ∈ moderateAlgebra hN ↔ Moderate N x := Iff.rfl

lemma Moderate.neg (hx : Moderate N x) (hN : Tendsto N (hyperfilter ℕ : Filter ℕ) atTop) :
    Moderate N (-x) := (moderateAlgebra hN).neg_mem hx

lemma Moderate.sub (hx : Moderate N x) (hy : Moderate N y)
    (hN : Tendsto N (hyperfilter ℕ : Filter ℕ) atTop) : Moderate N (x-y) :=
  (moderateAlgebra hN).sub_mem hx hy

end
end Vocabulary
