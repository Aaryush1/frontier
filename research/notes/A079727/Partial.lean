import FormalConjectures.OEIS.«79727»
/-! Supporting lemmas for A079727 conjecture 3. Work in progress, no Frontier verdict. -/
open Finset

namespace CentralSquare
variable {R : Type*} [CommRing R]
def V (m k : ℕ) : R := (-4)^k * (m.choose k:R)
def W (m k : ℕ) : R := 4^k * ((m+k).choose k:R)

lemma vw_succ {p m k : ℕ} (hm : p=2*m+1) (hk : k < m) :
    ((k:R)+1) * V m (k+1) = (4*k+2-2*(p:R))*V m k ∧
    ((k:R)+1) * W m (k+1) = (4*k+2+2*(p:R))*W m k ∧
    ((k:R)+1)*((2*(k+1)).choose (k+1):R) = (4*k+2)*((2*k).choose k:R) := by
  have hv := congrArg (Nat.cast : ℕ → R) (Nat.choose_succ_right_eq m k)
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hk.le, Nat.cast_add_one] at hv
  have hw := congrArg (Nat.cast : ℕ → R) (Nat.add_one_mul_choose_eq (m+k) k)
  rw [show m+k+1=m+(k+1) by omega] at hw
  push_cast at hw
  have hc := congrArg (Nat.cast : ℕ → R) (Nat.succ_mul_centralBinom_succ k)
  push_cast at hc
  rw [hm]
  push_cast
  refine ⟨?_,?_,?_⟩
  · unfold V
    rw [pow_succ]
    linear_combination ((-4:R)^k * (-4)) * hv
  · unfold W
    rw [pow_succ]
    linear_combination -(4^k * (4:R)) * hw
  · change _ * (Nat.centralBinom (k+1):R) = _ * (Nat.centralBinom k:R)
    rw [hc]
    ring

end CentralSquare

namespace CentralSquare

def jumpFactor (p : ℕ) (t i : ℕ) : ZMod (p^2) :=
  (8 * (2 * ((t:ZMod (p^2)) * p + i) + 1)^3) * (((t:ZMod (p^2))*p+i+1)^3)⁻¹

def normalized (p t i : ℕ) : ZMod (p^2) :=
  ∏ j ∈ range i, jumpFactor p t j

end CentralSquare

namespace CentralSquare

lemma jump_unit (p t i : ℕ) (hp : p.Prime) (hi : i+1 < p) :
    IsUnit (((t:ZMod (p^2)) * p + i + 1)^3) := by
  have hn : ¬ p ∣ t*p+i+1 := by
    rw [Nat.add_assoc, ← Nat.dvd_add_iff_right (Nat.dvd_mul_left p t)]
    exact Nat.not_dvd_of_pos_of_lt (by omega) hi
  have hu := (ZMod.isUnit_natCast_iff_not_dvd_pow hp (by decide : 0 < 2)).mpr hn
  push_cast at hu
  exact hu.pow 3

lemma normalized_succ (p t i : ℕ) :
    normalized p t (i+1) = normalized p t i * jumpFactor p t i := by
  simp only [normalized, Finset.prod_range_succ]

end CentralSquare

namespace CentralSquare

lemma cube_block (p t i : ℕ) (hp : p.Prime) (hi : i < p) :
    (((2*(t*p+i)).choose (t*p+i) : ZMod (p^2))^3) =
      (((2*(t*p)).choose (t*p) : ZMod (p^2))^3) * normalized p t i := by
  simp only [← Nat.centralBinom_eq_two_mul_choose]
  induction i with
  | zero => simp [normalized]
  | succ i ih =>
    rw [← Nat.add_assoc, normalized_succ]
    have hstep := congrArg (fun y : ℕ => (y : ZMod (p^2))) (Nat.succ_mul_centralBinom_succ (t*p+i))
    push_cast at hstep
    have hu := jump_unit p t i hp hi
    apply hu.mul_left_cancel
    rw [← mul_pow, hstep]
    let x : ZMod (p^2) := t * (p : ZMod (p^2)) + i
    let y := ((t*p+i).centralBinom : ZMod (p^2))
    let z := ((t*p).centralBinom : ZMod (p^2))
    have hmul : (x + 1)^3 * ((x + 1)^3)⁻¹ = 1 := ZMod.mul_inv_of_unit _ hu
    calc
      (2 * (2*x+1) * y)^3 = y^3 * (8 * (2*x+1)^3) * ((x + 1)^3 * ((x + 1)^3)⁻¹) := by
        rw [hmul]
        ring
      _ = (x + 1)^3 * (z^3 * (normalized p t i * jumpFactor p t i)) := by
        have hrec : y^3 = z^3 * normalized p t i := ih (by omega)
        rw [hrec]
        unfold jumpFactor
        dsimp only [x]
        ring

lemma upper_block (p t i m : ℕ) (_hp : p.Prime) (hm : p = 2*m+1) (_hi : i < p) (hu : m < i) :
    normalized p t i = 0 := by
  apply Finset.prod_eq_zero (Finset.mem_range.mpr hu)
  have hm' : (p : ZMod (p^2)) = 2 * m + 1 := by
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat] using congrArg (fun j : ℕ => (j : ZMod (p^2))) hm
  have hf : 2 * ((t:ZMod (p^2)) * p + m) + 1 = (2 * t + 1) * (p : ZMod (p^2)) := by
    calc
      _ = 2 * t * (p : ZMod (p^2)) + (2 * m + 1) := by ring
      _ = _ := by rw [← hm']; ring
  unfold jumpFactor
  rw [hf, mul_pow, ZMod.natCast_pow_eq_zero_of_le p (by decide : 2 ≤ 3)]
  simp

end CentralSquare

namespace CentralSquare

/- Each function in this family has an affine expansion in t with slope a multiple
of p. Products and inverses of units stay in the family because p² vanishes. -/
def BlockLinear (p : ℕ) (f : ℕ → ZMod (p^2)) : Prop :=
  ∃ a b : ZMod (p^2), ∀ t : ℕ, f t = a + (t : ZMod (p^2)) * (p : ZMod (p^2)) * b

lemma BlockLinear.const (p : ℕ) (a : ZMod (p^2)) : BlockLinear p (fun _ => a) :=
  ⟨a, 0, fun _ => by simp⟩

lemma BlockLinear.mul {p : ℕ} {f g : ℕ → ZMod (p^2)}
    (hf : BlockLinear p f) (hg : BlockLinear p g) :
    BlockLinear p (fun t => f t * g t) := by
  obtain ⟨a, b, hf⟩ := hf
  obtain ⟨c, d, hg⟩ := hg
  refine ⟨a*c, a*d + b*c, fun t => ?_⟩
  dsimp only
  rw [hf t, hg t]
  have hsq : (p : ZMod (p^2))^2 = 0 := ZMod.natCast_pow_eq_zero_of_le _ le_rfl
  calc
    _ = a*c + (t : ZMod (p^2)) * (p : ZMod (p^2)) * (a*d + b*c) +
        (p : ZMod (p^2))^2 * (t : ZMod (p^2))^2 * b * d := by ring
    _ = _ := by rw [hsq]; ring

lemma BlockLinear.cube {p : ℕ} {f : ℕ → ZMod (p^2)}
    (hf : BlockLinear p f) : BlockLinear p (fun t => f t ^ 3) := by
  simpa only [pow_succ, pow_zero, one_mul] using (hf.mul hf).mul hf

lemma BlockLinear.inv {p : ℕ} {f : ℕ → ZMod (p^2)}
    (hf : BlockLinear p f) (hu : IsUnit (f 0)) : BlockLinear p (fun t => (f t)⁻¹) := by
  obtain ⟨a, b, hf⟩ := hf
  have hunit : IsUnit a := by simpa only [hf 0, Nat.cast_zero, zero_mul, add_zero] using hu
  have hsq : (p : ZMod (p^2))^2 = 0 := ZMod.natCast_pow_eq_zero_of_le _ le_rfl
  refine ⟨a⁻¹, -(b * (a⁻¹)^2), fun t => ?_⟩
  apply ZMod.inv_eq_of_mul_eq_one
  rw [hf]
  calc
    _ = a * a⁻¹ + (t : ZMod (p^2)) * (p : ZMod (p^2)) * b * a⁻¹ * (1 - a * a⁻¹)
        - (p : ZMod (p^2))^2 * (t : ZMod (p^2))^2 * b^2 * (a⁻¹)^2 := by ring
    _ = 1 := by rw [hsq, ZMod.mul_inv_of_unit _ hunit]; ring

lemma jump_linear (p i : ℕ) (hp : p.Prime) (hi : i+1 < p) :
    BlockLinear p (fun t => jumpFactor p t i) := by
  have hn : BlockLinear p (fun t => 2 * ((t:ZMod (p^2)) * p + i) + 1) := by
    exact ⟨2 * (i : ZMod (p^2)) + 1, 2, fun t => by ring⟩
  have hd : BlockLinear p (fun t => (t:ZMod (p^2)) * p + i + 1) := by
    exact ⟨(i : ZMod (p^2)) + 1, 1, fun t => by ring⟩
  exact ((BlockLinear.const p 8).mul hn.cube).mul
    (hd.cube.inv (jump_unit p 0 i hp hi))

lemma normalized_linear (p i : ℕ) (hp : p.Prime) (hi : i < p) :
    BlockLinear p (fun t => normalized p t i) := by
  induction i with
  | zero =>
    simpa only [normalized, Finset.range_zero, Finset.prod_empty] using BlockLinear.const p 1
  | succ i ih =>
    simp only [normalized_succ]
    exact (ih (by omega)).mul (jump_linear p i hp hi)


end CentralSquare

open Finset
namespace BalaCubic

def jumpFactor (p : ℕ) (t i : ℕ) : ZMod (p^3) :=
  (8 * (2 * ((t:ZMod (p^3)) * p + i) + 1)^3) * (((t:ZMod (p^3))*p+i+1)^3)⁻¹

def normalized (p t i : ℕ) : ZMod (p^3) :=
  ∏ j ∈ range i, jumpFactor p t j

end BalaCubic
namespace BalaCubic

lemma jump_unit (p t i : ℕ) (hp : p.Prime) (hi : i+1 < p) :
    IsUnit (((t:ZMod (p^3)) * p + i + 1)^3) := by
  have hn : ¬ p ∣ t*p+i+1 := by
    rw [Nat.add_assoc, ← Nat.dvd_add_iff_right (Nat.dvd_mul_left p t)]
    exact Nat.not_dvd_of_pos_of_lt (by omega) hi
  have hu := (ZMod.isUnit_natCast_iff_not_dvd_pow hp (by decide : 0 < 3)).mpr hn
  push_cast at hu
  exact hu.pow 3

lemma normalized_succ (p t i : ℕ) :
    normalized p t (i+1) = normalized p t i * jumpFactor p t i := by
  simp only [normalized, Finset.prod_range_succ]

end BalaCubic
namespace BalaCubic

lemma cube_block (p t i : ℕ) (hp : p.Prime) (hi : i < p) :
    (((2*(t*p+i)).choose (t*p+i) : ZMod (p^3))^3) =
      (((2*(t*p)).choose (t*p) : ZMod (p^3))^3) * normalized p t i := by
  simp only [← Nat.centralBinom_eq_two_mul_choose]
  induction i with
  | zero => simp [normalized]
  | succ i ih =>
    rw [← Nat.add_assoc, normalized_succ]
    have hstep := congrArg (fun y : ℕ => (y : ZMod (p^3))) (Nat.succ_mul_centralBinom_succ (t*p+i))
    push_cast at hstep
    have hu := jump_unit p t i hp hi
    apply hu.mul_left_cancel
    rw [← mul_pow, hstep]
    let x : ZMod (p^3) := t * (p : ZMod (p^3)) + i
    let y := ((t*p+i).centralBinom : ZMod (p^3))
    let z := ((t*p).centralBinom : ZMod (p^3))
    have hmul : (x + 1)^3 * ((x + 1)^3)⁻¹ = 1 := ZMod.mul_inv_of_unit _ hu
    calc
      (2 * (2*x+1) * y)^3 = y^3 * (8 * (2*x+1)^3) * ((x + 1)^3 * ((x + 1)^3)⁻¹) := by
        rw [hmul]
        ring
      _ = (x + 1)^3 * (z^3 * (normalized p t i * jumpFactor p t i)) := by
        have hrec : y^3 = z^3 * normalized p t i := ih (by omega)
        rw [hrec]
        unfold jumpFactor
        dsimp only [x]
        ring

lemma upper_block (p t i m : ℕ) (_hp : p.Prime) (hm : p = 2*m+1) (_hi : i < p) (hu : m < i) :
    normalized p t i = 0 := by
  apply Finset.prod_eq_zero (Finset.mem_range.mpr hu)
  have hm' : (p : ZMod (p^3)) = 2 * m + 1 := by
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat] using congrArg (fun j : ℕ => (j : ZMod (p^3))) hm
  have hf : 2 * ((t:ZMod (p^3)) * p + m) + 1 = (2 * t + 1) * (p : ZMod (p^3)) := by
    calc
      _ = 2 * t * (p : ZMod (p^3)) + (2 * m + 1) := by ring
      _ = _ := by rw [← hm']; ring
  unfold jumpFactor
  rw [hf, mul_pow, ZMod.natCast_pow_eq_zero_of_le p (by decide : 3 ≤ 3)]
  simp

end BalaCubic

namespace BalaCubic

def G (p m t : ℕ) : ZMod (p^3) := ∑ i ∈ range (m+1), normalized p t i
def H (p m t : ℕ) : ZMod (p^3) :=
  ∑ i ∈ range (m+1), ((i:ZMod (p^3)) + (t:ZMod (p^3)) * (p:ZMod (p^3))) * normalized p t i
def K (p m t : ℕ) : ZMod (p^3) :=
  ∑ i ∈ range (m+1), ((i:ZMod (p^3)) + (t:ZMod (p^3)) * (p:ZMod (p^3)))^2 * normalized p t i

def bilateral (p m : ℕ) : Prop := ∀ t : ℕ,
  -63 * (K p m 0 * G p m t - H p m 0 * H p m t + G p m 0 * K p m t)
    - 32 * (H p m 0 * G p m t + G p m 0 * H p m t) - 16 * G p m 0 * G p m t =
  (p:ZMod (p^3))^2 * (-16 - 32*(t:ZMod (p^3)) - 63*(t:ZMod (p^3))^2)

def regular (p m : ℕ) : Prop :=
  (∀ t, (p:ZMod (p^3))^2 ∣ G p m t) ∧
  (∀ t : ℕ, (p:ZMod (p^3))^2 ∣ H p m t -
      ((1-(t:ZMod (p^3)))*H p m 0 + (t:ZMod (p^3))*H p m 1)) ∧
  (∀ t, (p:ZMod (p^3)) ∣ K p m t - K p m 0)

end BalaCubic


namespace BalaCubic

lemma nz_step (p t i : ℕ) (hp : p.Prime) (hi : i+1 < p) :
    ((i:ZMod (p^3)) + (t:ZMod (p^3))*p + 1)^3 * normalized p t (i+1) =
    8 * (2*((i:ZMod (p^3)) + (t:ZMod (p^3))*p)+1)^3 * normalized p t i := by
  rw [normalized_succ, jumpFactor, add_comm (i:ZMod (p^3)) ((t:ZMod (p^3))*p)]
  have h := ZMod.mul_inv_of_unit _ (jump_unit p t i hp hi)
  linear_combination
    (8 * (2*((t:ZMod (p^3))*p+i)+1)^3 * normalized p t i) * h

lemma norm_zero (p i : ℕ) (hp : p.Prime) (hi : i < p) :
    normalized p 0 i = ((2*i).choose i : ZMod (p^3))^3 := by
  simpa using (cube_block p 0 i hp hi).symm

lemma kernel1 (p : ℕ) (hp : p.Prime) (z : ZMod (p^3)) :
    (p:ZMod (p^3)) ∣ z ↔ ZMod.castHom (show p ∣ p^3 by exact dvd_pow_self _ (by decide))
      (ZMod p) z = 0 := by
  let _ : NeZero p := ⟨hp.ne_zero⟩
  constructor
  · rintro ⟨w,rfl⟩
    rw [map_mul, map_natCast, ZMod.natCast_self, zero_mul]
  · intro h
    rw [← ZMod.natCast_zmod_val z, map_natCast, ZMod.natCast_eq_zero_iff] at h
    rw [← ZMod.natCast_zmod_val z]
    obtain ⟨c,hc⟩ := h
    exact ⟨c, by rw [hc, Nat.cast_mul]⟩

lemma kernel2 (p : ℕ) (hp : p.Prime) (z : ZMod (p^3)) :
    (p:ZMod (p^3))^2 ∣ z ↔ ZMod.castHom (show p^2 ∣ p^3 from pow_dvd_pow _ (by decide))
      (ZMod (p^2)) z = 0 := by
  let _ : NeZero p := ⟨hp.ne_zero⟩
  constructor
  · rintro ⟨w,rfl⟩
    rw [map_mul, ← Nat.cast_pow, map_natCast, ZMod.natCast_self, zero_mul]
  · intro h
    rw [← ZMod.natCast_zmod_val z, map_natCast, ZMod.natCast_eq_zero_iff] at h
    rw [← ZMod.natCast_zmod_val z, ← Nat.cast_pow]
    obtain ⟨c,hc⟩ := h
    exact ⟨c, by rw [hc, Nat.cast_mul]⟩

end BalaCubic


namespace BalaCubic

/- Reduced residues and translated factorial blocks. -/
def res (p m : ℕ) : Finset ℕ := (range m).filter fun i => ¬p ∣ i

lemma mem_res {p m i : ℕ} : i ∈ res p m ↔ i < m ∧ ¬p ∣ i := by
  simp [res]

lemma refl_res {p m : ℕ} (hm : p ∣ m) {i : ℕ} (hi : i ∈ res p m) :
    m-i ∈ res p m := by
  obtain ⟨h,h'⟩ := mem_res.mp hi
  have hn : i ≠ 0 := by rintro rfl; exact h' (dvd_zero _)
  refine mem_res.mpr ⟨by omega, fun h0 => ?_⟩
  exact h' (by simpa [Nat.sub_sub_self h.le] using Nat.dvd_sub hm h0)

def dbl (m i : ℕ) : ℕ := if 2*i < m then 2*i else 2*i-m

lemma dbl_res {p m : ℕ} (hp : p.Prime) (h3 : 3 < p) (hm : p ∣ m)
    {i : ℕ} (hi : i ∈ res p m) : dbl m i ∈ res p m := by
  obtain ⟨h,h'⟩ := mem_res.mp hi
  have hn := hp.not_dvd_mul (Nat.not_dvd_of_pos_of_lt (by omega) (by omega) : ¬ p ∣ 2) h'
  unfold dbl
  split_ifs with hh
  · exact mem_res.mpr ⟨hh,hn⟩
  · refine mem_res.mpr ⟨by omega, fun h0 => ?_⟩
    exact hn (by simpa [Nat.sub_add_cancel (by omega : m ≤ 2*i)] using Nat.dvd_add h0 hm)

lemma dbl_sum {p m : ℕ} (hp : p.Prime) (h3 : 3 < p) (hm : p ∣ m)
    (hodd : Odd m) {R : Type*} [AddCommMonoid R] (f : ℕ → R) :
    (∑ i ∈ res p m, f (dbl m i)) = ∑ i ∈ res p m, f i := by
  obtain ⟨u,hu⟩ := hodd
  refine sum_bij (fun i _ => dbl m i) (fun _ h => dbl_res hp h3 hm h) ?_ ?_ (by intros; rfl)
  · intro i hi j hj he
    have := (mem_res.mp hi).1
    have := (mem_res.mp hj).1
    unfold dbl at he
    split_ifs at he <;> omega
  · intro j hj
    obtain ⟨h,hn⟩ := mem_res.mp hj
    by_cases he : j%2=0
    · refine ⟨j/2, mem_res.mpr ⟨by omega, fun h0 => ?_⟩, by unfold dbl; split <;> omega⟩
      exact hn (by simpa [show 2*(j/2) = j by omega] using dvd_mul_of_dvd_right h0 2)
    · refine ⟨(j+m)/2, mem_res.mpr ⟨by omega, fun h0 => ?_⟩, by unfold dbl; split <;> omega⟩
      have : p ∣ j+m := by
        simpa [show 2*((j+m)/2) = j+m by omega] using dvd_mul_of_dvd_right h0 2
      exact hn ((Nat.dvd_add_iff_left hm).mpr this)

lemma zero_products {R : Type*} [CommRing R] {d : R} (hd : d^3=0) (w : R)
    (f : ℕ → R) (s : Finset ℕ) :
    (∏ i ∈ s, (1 - w * (d^2 * f i))) = 1 - w * ∑ i ∈ s, d^2 * f i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [prod_insert ha, ih, sum_insert ha, ← mul_sum]
    linear_combination (d * w^2 * f a * ∑ i ∈ s, f i) * hd

lemma diff_prod_dvd {R : Type*} [CommRing R] (d w : R) (f : ℕ → R) (s : Finset ℕ) :
    d ∣ (∏ i ∈ s, (f i + d*w)) - ∏ i ∈ s, f i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [prod_insert ha, prod_insert ha]
    obtain ⟨y,hy⟩ := ih
    exact ⟨f a*y + w * ∏ i ∈ s, (f i + d*w), by linear_combination (f a)*hy⟩

lemma square_cancel {R : Type*} [CommRing R] {d x y : R} (hd : d^3=0)
    (h : d ∣ x-y) (h2 : x^2=y^2) (hu : IsUnit (2:R)) (hy : IsUnit y) : x=y := by
  have h3 : (x-y)^3=0 := by
    obtain ⟨w,hw⟩ := h
    rw [hw, mul_pow, hd, zero_mul]
  apply ((hu.mul hy).pow 2).mul_right_cancel
  linear_combination h3 - (x-3*y)*h2

lemma zunit {p m i : ℕ} (hp : p.Prime) (hm : ∃ r : ℕ, m=p^r) (hi : ¬p ∣ i) :
    IsUnit (i : ZMod (m^3)) := by
  obtain ⟨r,rfl⟩ := hm
  exact (ZMod.isUnit_iff_coprime _ _).mpr (((hp.coprime_iff_not_dvd.mpr hi).symm.pow_right r).pow_right 3)

lemma invsq_zero {p m : ℕ} (hp : p.Prime) (h3 : 3<p) (hm : p ∣ m)
    (hpow : ∃ r : ℕ, m=p^r) (hodd : Odd m) :
    (∑ i ∈ res p m, (m:ZMod (m^3))^2 * ((i:ZMod (m^3))⁻¹)^2) = 0 := by
  let f : ℕ → ZMod (m^3) := fun i => (m:ZMod (m^3))^2 * ((i:ZMod (m^3))⁻¹)^2
  have hd : (m:ZMod (m^3))^3 = 0 := by rw [← Nat.cast_pow, ZMod.natCast_self]
  have he (i : ℕ) (hi : i ∈ res p m) : 4 * f (dbl m i) = f i := by
    have hiu := zunit hp hpow (mem_res.mp hi).2
    have hju := zunit hp hpow (mem_res.mp (dbl_res hp h3 hm hi)).2
    apply ((hiu.mul hju).pow 2).mul_right_cancel
    let j := dbl m i
    have ha : (m:ZMod (m^3))^2 * (j:ZMod (m^3))^2 = (m:ZMod (m^3))^2 * (2*i)^2 := by
      unfold j dbl
      split_ifs with h
      · norm_cast
      · rw [Nat.cast_sub (by omega)]
        push_cast
        linear_combination ((m:ZMod (m^3)) - 4*i)*hd
    unfold f
    have hi' := ZMod.mul_inv_of_unit _ hiu
    have hj' := ZMod.mul_inv_of_unit _ hju
    calc
      _ = (m:ZMod (m^3))^2 * (2*i)^2 *
          ((j:ZMod (m^3))*(j:ZMod (m^3))⁻¹)^2 := by unfold j; ring
      _ = (m:ZMod (m^3))^2 * (j:ZMod (m^3))^2 := by rw [hj', one_pow, mul_one, ha]
      _ = _ := by
        conv_lhs => rw [← mul_one (_ * _), ← one_pow 2, ← hi']
        unfold j
        ring
  have hs := sum_congr (rfl : res p m = res p m) he
  rw [← mul_sum, dbl_sum hp h3 hm hodd f] at hs
  have hu : IsUnit (3 : ZMod (m^3)) := by
    simpa using zunit (i:=3) hp hpow (Nat.not_dvd_of_pos_of_lt (by omega) h3)
  change (∑ i ∈ res p m, f i) = 0
  apply hu.mul_right_cancel
  linear_combination hs

lemma block_reflect {p m : ℕ} (hm : p ∣ m) (w : ZMod (m^3)) :
    (∏ i ∈ res p m, ((i:ZMod (m^3)) + (m:ZMod (m^3))*w))^2 =
      ∏ i ∈ res p m, (((i:ZMod (m^3)) + (m:ZMod (m^3))*w) * ((m:ZMod (m^3))-(i:ZMod (m^3)) + (m:ZMod (m^3))*w)) := by
  rw [pow_two, prod_mul_distrib]
  congr 1
  symm
  refine prod_nbij' (fun i => m-i) (fun i => m-i) (fun _ => refl_res hm) (fun _ => refl_res hm)
    (fun _ h => Nat.sub_sub_self (mem_res.mp h).1.le)
    (fun _ h => Nat.sub_sub_self (mem_res.mp h).1.le) ?_
  intro i hi
  rw [Nat.cast_sub (mem_res.mp hi).1.le]

lemma block_translate {p m : ℕ} (hp : p.Prime) (h3 : 3<p) (hm : p ∣ m)
    (hpow : ∃ r : ℕ, m=p^r) (hodd : Odd m) (w : ZMod (m^3)) :
    (∏ i ∈ res p m, ((i:ZMod (m^3)) + (m:ZMod (m^3))*w)) = ∏ i ∈ res p m, (i:ZMod (m^3)) := by
  have hd : (m:ZMod (m^3))^3=0 := by rw [← Nat.cast_pow, ZMod.natCast_self]
  have hu : IsUnit (2 : ZMod (m^3)) := by
    simpa using zunit (i:=2) hp hpow (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
  refine square_cancel hd (diff_prod_dvd _ _ _ _) ?_ hu
    (IsUnit.prod_iff.mpr fun i hi => zunit hp hpow (mem_res.mp hi).2)
  have hb := block_reflect hm 0
  simp only [mul_zero, add_zero] at hb
  rw [block_reflect hm w, hb]
  have he (i : ℕ) (hi : i ∈ res p m) :
      ((i:ZMod (m^3)) + (m:ZMod (m^3))*w) * ((m:ZMod (m^3))-(i:ZMod (m^3)) + (m:ZMod (m^3))*w) =
      ((i:ZMod (m^3)) * ((m:ZMod (m^3))-(i:ZMod (m^3)))) *
        (1-(w*(w+1)) * ((m:ZMod (m^3))^2 * ((i:ZMod (m^3))⁻¹)^2)) := by
    have hi' := ZMod.mul_inv_of_unit _ (zunit hp hpow (mem_res.mp hi).2)
    linear_combination ((i:ZMod (m^3)) * w * (w+1) * ((i:ZMod (m^3))⁻¹)^2)*hd -
      ((m:ZMod (m^3))^2 * w * (w+1) * ((i:ZMod (m^3)) * (i:ZMod (m^3))⁻¹+1)) * hi'
  rw [prod_congr rfl he, prod_mul_distrib, zero_products hd _ (fun i => ((i:ZMod (m^3))⁻¹)^2), invsq_zero hp h3 hm hpow hodd,
      mul_zero, sub_zero, mul_one]

def stripped (p n : ℕ) : ℕ := ∏ i ∈ res p n, i

lemma strip_fact {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (p*k).factorial = p^k * k.factorial * stripped p (p*k) := by
  have he : (p*k).factorial = ∏ i ∈ range (p*k+1), if i=0 then 1 else i := by
    rw [prod_range_succ', Nat.factorial_eq_prod_range_add_one]
    simp
  have hf : (∏ i ∈ range (p*k+1) with p ∣ i, if i=0 then 1 else i) =
      ∏ j ∈ range (k+1), if j=0 then 1 else p*j := by
    symm
    refine prod_bij (fun j _ => p*j) ?_ ?_ ?_ ?_
    · intro j hj
      exact mem_filter.mpr ⟨mem_range_succ_iff.mpr (Nat.mul_le_mul_left p
        (mem_range_succ_iff.mp hj)), dvd_mul_right p j⟩
    · intro i hi j hj he
      exact Nat.eq_of_mul_eq_mul_left hp.pos he
    · intro i hi
      obtain ⟨h,⟨j,rfl⟩⟩ := mem_filter.mp hi
      exact ⟨j, mem_range_succ_iff.mpr (Nat.le_of_mul_le_mul_left
        (mem_range_succ_iff.mp h) hp.pos), rfl⟩
    · intro i hi
      simp [hp.ne_zero]
  have hg : (∏ i ∈ range (p*k+1) with ¬p ∣ i, if i=0 then 1 else i) =
      stripped p (p*k) := by
    have eq : (range (p*k+1)).filter (fun i => ¬ p ∣ i) = res p (p*k) := by
      ext i
      simp only [mem_filter, mem_range_succ_iff, mem_res]
      exact ⟨fun h => ⟨lt_of_le_of_ne h.1 (by rintro rfl; exact h.2 (dvd_mul_right _ _)), h.2⟩,
        fun h => ⟨h.1.le,h.2⟩⟩
    rw [eq]
    unfold stripped
    apply prod_congr rfl
    intro i hi
    exact if_neg (by rintro rfl; exact (mem_res.mp hi).2 (dvd_zero _))
  rw [he, ← prod_filter_mul_prod_filter_not _ (fun i => p ∣ i), hf, hg, prod_range_succ']
  simp only [Nat.succ_ne_zero, if_false, if_true, mul_one, prod_mul_distrib, prod_const,
    card_range, prod_range_add_one_eq_factorial]

lemma strip_choose {p n k : ℕ} (hp : p.Prime) (hk : k ≤ n) :
    (p*n).choose (p*k) * (stripped p (p*k) * stripped p (p*(n-k))) =
      n.choose k * stripped p (p*n) := by
  have he := Nat.choose_mul_factorial_mul_factorial (Nat.mul_le_mul_left p hk)
  rw [← Nat.mul_sub_left_distrib, strip_fact hp n, strip_fact hp k, strip_fact hp (n-k)] at he
  have hpow : p^k * p^(n-k) = p^n := by rw [← pow_add, Nat.add_sub_of_le hk]
  apply Nat.eq_of_mul_eq_mul_left (show 0 < p^n * k.factorial * (n-k).factorial by
    have := hp.pos; positivity)
  calc
    _ = (p*n).choose (p*k) * (p^k * k.factorial * stripped p (p*k)) *
          (p^(n-k) * (n-k).factorial * stripped p (p*(n-k))) := by
      conv_lhs => rw [← hpow]
      ring
    _ = _ := by
      rw [he, ← Nat.choose_mul_factorial_mul_factorial hk]
      ring

lemma strip_blocks {p m : ℕ} (hp : p.Prime) (h3 : 3<p) (hm : p ∣ m)
    (hpow : ∃ r : ℕ, m=p^r) (hodd : Odd m) (n : ℕ) :
    (stripped p (m*n) : ZMod (m^3)) = (stripped p m : ZMod (m^3))^n := by
  induction n with
  | zero => simp [stripped, res]
  | succ n ih =>
    have he : stripped p (m*(n+1)) = stripped p (m*n) * (∏ i ∈ res p m, (i + m*n)) := by
      unfold stripped res
      rw [Nat.mul_succ, prod_filter, prod_range_add, prod_filter, prod_filter]
      congr 1
      apply prod_congr rfl
      intro i hi
      simp only [← Nat.dvd_add_iff_right (dvd_mul_of_dvd_left hm n)]
      rw [Nat.add_comm]
    rw [he, Nat.cast_mul, ih, pow_succ (stripped p m : ZMod (m^3)) n]
    congr 1
    rw [Nat.cast_prod]
    simp only [Nat.cast_add, Nat.cast_mul]
    rw [block_translate hp h3 hm hpow hodd (n : ZMod (m^3)), stripped, Nat.cast_prod]

lemma strip_add {p m a b : ℕ} (hp : p.Prime) (h3 : 3<p) (hm : p ∣ m)
    (hpow : ∃ r : ℕ, m=p^r) (hodd : Odd m) (ha : m ∣ a) (hb : m ∣ b) :
    (stripped p (a+b) : ZMod (m^3)) = (stripped p a : ZMod (m^3)) * stripped p b := by
  obtain ⟨i,rfl⟩ := ha
  obtain ⟨j,rfl⟩ := hb
  rw [← mul_add, strip_blocks hp h3 hm hpow hodd, strip_blocks hp h3 hm hpow hodd,
    strip_blocks hp h3 hm hpow hodd, pow_add]

lemma dvd_times_choose (n k : ℕ) : n ∣ n.choose k * k := by
  cases k with
  | zero => simp
  | succ k =>
    cases n with
    | zero => simp
    | succ n =>
      rw [← Nat.add_one_mul_choose_eq]
      exact dvd_mul_right _ _

lemma stripped_unit {p : ℕ} (hp : p.Prime) (s n : ℕ) :
    IsUnit (stripped p n : ZMod ((p^s)^3)) := by
  rw [stripped, Nat.cast_prod]
  exact IsUnit.prod_iff.mpr fun _ hi => zunit hp ⟨s,rfl⟩ (mem_res.mp hi).2

/-- Jacobsthal's congruence with enough divisibility to compare the cubes. -/
lemma choose_cube {p n k s : ℕ} (hp : p.Prime) (h3 : 3<p) (hs : 0<s)
    (hn : p^s ∣ p*n) (hk : k ≤ n) :
    ((p*n).choose (p*k) : ZMod ((p^s)^3)) ^ 3 = (n.choose k : ZMod ((p^s)^3)) ^ 3 := by
  let m := Nat.gcd (p^s) (p*k)
  have hmd : m ∣ p^s := Nat.gcd_dvd_left _ _
  have hm : p ∣ m := Nat.dvd_gcd (dvd_pow_self _ hs.ne') (dvd_mul_right _ _)
  obtain ⟨r,hr,he⟩ := (Nat.dvd_prime_pow hp).mp hmd
  have hodd : Odd m := he ▸ (hp.odd_of_ne_two (by omega)).pow
  have hmk : m ∣ p*k := Nat.gcd_dvd_right _ _
  have hmk' : m ∣ p*(n-k) := by
    rw [Nat.mul_sub_left_distrib]
    exact Nat.dvd_sub (hmd.trans hn) hmk
  have hpow : p^s ∣ n.choose k * m := by
    unfold m
    rw [← Nat.gcd_mul_left]
    refine Nat.dvd_gcd (dvd_mul_left _ _) ?_
    apply hn.trans
    rw [mul_left_comm]
    exact Nat.mul_dvd_mul_left _ (dvd_times_choose n k)
  let V := stripped p (p*n)
  let U := stripped p (p*k) * stripped p (p*(n-k))
  have hVU : V ≡ U [MOD m^3] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    unfold U V
    rw [Nat.cast_mul, ← strip_add hp h3 hm ⟨r,he⟩ hodd hmk hmk', ← mul_add,
      Nat.add_sub_of_le hk]
  have hVU3 := (hVU.pow 3).mul_left' ((n.choose k)^3)
  have hc : (p^s)^3 ∣ n.choose k^3 * m^3 := by
    rw [← mul_pow]
    exact pow_dvd_pow_of_dvd hpow 3
  have heq := (ZMod.natCast_eq_natCast_iff _ _ _).mpr (hVU3.of_dvd hc)
  have he' : (p*n).choose (p*k) * U = n.choose k * V := strip_choose hp hk
  rw [← mul_pow, ← he', mul_pow] at heq
  simp only [Nat.cast_pow, Nat.cast_mul] at heq
  have hu : IsUnit (U : ZMod ((p^s)^3)) := by
    unfold U
    rw [Nat.cast_mul]
    exact (stripped_unit hp _ _).mul (stripped_unit hp _ _)
  exact (hu.pow 3).mul_right_cancel heq


lemma endpoint (p : ℕ) (hp : p.Prime) (h3 : 3 < p) :
    ((2*(p^2)).choose (p^2) : ZMod (p^3))^3 = 8 := by
  have hA := choose_cube (n:=2*p) (k:=p) (s:=1) hp h3 (by decide)
    (by rw [pow_one]; exact dvd_mul_right _ _) (by omega)
  have hB := choose_cube (n:=2) (k:=1) (s:=1) hp h3 (by decide)
    (by rw [pow_one]; exact dvd_mul_right _ _) (by decide)
  rw [show 2*p^2 = p*(2*p) by ring, pow_two p]
  rw [Nat.mul_comm p 2, mul_one, Nat.choose_one_right, Nat.cast_two] at hB
  have hh (r : ℕ) (hr : r=p^1) : ((p*(2*p)).choose (p*p) : ZMod (r^3))^3 = 8 := by
    subst r
    rw [hA, hB]
    ring
  exact hh p (pow_one p).symm

end BalaCubic

namespace Rectangular

variable {R : Type*} [CommRing R]

def cube (R : Type*) [CommRing R] (k : ℕ) := ((2*k).choose k : R)^3
def G (R : Type*) [CommRing R] (n : ℕ) := ∑ i ∈ range (n+1), cube R i
def H (R : Type*) [CommRing R] (n : ℕ) := ∑ i ∈ range (n+1), (i:R) * cube R i
def K (R : Type*) [CommRing R] (n : ℕ) := ∑ i ∈ range (n+1), (i:R)^2 * cube R i

lemma cube_succ (i : ℕ) :
    ((i:R)+1)^3 * cube R (i+1) = 8*(2*i+1)^3 * cube R i := by
  have h := congrArg (Nat.cast : ℕ → R) (Nat.succ_mul_centralBinom_succ i)
  push_cast at h
  change _ * (Nat.centralBinom (i+1):R)^3 = _ * (Nat.centralBinom i:R)^3
  rw [← mul_pow, h]
  ring

lemma shift (m : ℕ) (f : ℕ → R) :
    (∑ i ∈ range (m+1), (8*(2*(i:R)+1)^3 * cube R i * f (i+1) -
       (i:R)^3 * cube R i * f i)) = 8*(2*(m:R)+1)^3 * cube R m * f (m+1) := by
  rw [sum_sub_distrib, sum_range_succ _ m, sum_range_succ' _ m]
  simp only [Nat.cast_zero, zero_pow (by decide : 3 ≠ 0), zero_mul, add_zero, Nat.cast_add_one, cube_succ]
  ring

def delta (r : ℕ → R) (i j : ℕ) : R :=
  8*(2*(i:R)+1)^3 * cube R i * (cube R j * r (i+j+1)) -
       (i:R)^3 * cube R i * (cube R j * r (i+j))

lemma boundary (m n : ℕ) (r : ℕ → R) :
    (∑ i ∈ range (m+1), ∑ j ∈ range (n+1), delta r i j) =
    8*(2*(m:R)+1)^3 * cube R m * ∑ j ∈ range (n+1), cube R j * r (m+j+1) := by
  rw [sum_comm, mul_sum]
  apply sum_congr rfl
  intro j _
  simpa only [delta, Nat.add_right_comm _ 1 j] using shift m (fun i => cube R j * r (i+j))

def form (x y : R) := x^2 - x*y + y^2

lemma difference (r : ℕ → R) (p : R) (i j : ℕ)
    (h : ∀ s : ℕ, 0 < s → s ≤ i+j+1 → (s:R) * r s = p) :
    delta r i j + delta r j i = p * (cube R i * cube R j *
    (63*(i:R)^2 + 32*i + 16 + 32*j - 63*i*j + 63*(j:R)^2)) := by
  have h1 := h (i+j+1) (by omega) le_rfl
  push_cast at h1
  have h2 : ((i:R)^3+(j:R)^3) * r (i+j) = p * form (i:R) j := by
    by_cases h0 : i+j = 0
    · obtain ⟨rfl,rfl⟩ := Nat.add_eq_zero_iff.mp h0
      simp [form]
    have h0' := h (i+j) (by omega) (by omega)
    push_cast at h0'
    unfold form
    linear_combination ((i:R)^2-i*j+(j:R)^2)*h0'
  unfold delta
  rw [Nat.add_comm j i]
  unfold form at h2
  linear_combination cube R i * cube R j *
    (16 * ((2*(i:R)+1)^2-(2*(i:R)+1)*(2*(j:R)+1)+(2*(j:R)+1)^2)*h1-h2)

lemma rectangle (m n : ℕ) (p : R) (r : ℕ → R)
    (h : ∀ s : ℕ, 0 < s → s ≤ m+n+1 → (s:R) * r s = p) :
    p*((63*K R m + 32*H R m + 16*G R m)*G R n +
    (32*G R m - 63*H R m)*H R n + 63*G R m*K R n) =
    8*(2*(m:R)+1)^3 * cube R m * (∑ j ∈ range (n+1), cube R j * r (m+j+1)) +
    8*(2*(n:R)+1)^3 * cube R n * (∑ i ∈ range (m+1), cube R i * r (n+i+1)) := by
  rw [← boundary, ← boundary, sum_comm (s:=range (n+1)), ← sum_add_distrib]
  simp only [G, H, K, mul_sum, sum_mul, ← sum_add_distrib, ← sum_sub_distrib]
  rw [sum_comm]
  apply sum_congr rfl
  intro i hi
  apply sum_congr rfl
  intro j hj
  rw [difference r p i j (by
    intro s hs hs'
    exact h s hs (by rw [mem_range] at hi hj; omega))]
  ring


lemma end_sum (p m : ℕ) (hp : p.Prime) (hm : p = 2*m+1) :
    8*(∑ i ∈ range (m+1), cube (ZMod (p^2)) i * ((i+1:ZMod (p^2)))⁻¹) =
      63*K (ZMod (p^2)) m + 32*H (ZMod (p^2)) m + 16*G (ZMod (p^2)) m := by
  have hu (i : ℕ) (hi : i ≤ m) : IsUnit (i+1 : ZMod (p^2)) := by
    have := hp.two_le
    simpa using (ZMod.isUnit_natCast_iff_not_dvd_pow hp (by decide : 0<2)).mpr
      (Nat.not_dvd_of_pos_of_lt (show 0 < i+1 by omega) (by omega))
  have hz : ((m:ZMod (p^2))+1)^2 * cube (ZMod (p^2)) (m+1) = 0 := by
    apply (hu m le_rfl).mul_left_cancel
    rw [← mul_assoc, ← pow_succ', cube_succ, mul_zero]
    have h : (p:ZMod (p^2))=2*m+1 := by simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, Nat.cast_mul] using congrArg (Nat.cast : ℕ → ZMod (p^2)) hm
    rw [← h, ZMod.natCast_pow_eq_zero_of_le p (by decide : 2 ≤ 3)]
    ring
  have he := sum_range_sub (fun i : ℕ => (i:ZMod (p^2))^2 * cube (ZMod (p^2)) i) (m+1)
  rw [Nat.cast_add_one, hz] at he
  simp only [Nat.cast_zero, zero_pow (by decide : 2 ≠ 0), zero_mul, sub_zero] at he
  rw [← add_zero (8 * _), ← he]
  simp only [K, H, G, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  rw [Nat.cast_add_one]
  have h := hu i (by rw [mem_range] at hi; omega)
  apply h.mul_left_cancel
  have hi' := ZMod.mul_inv_of_unit _ h
  linear_combination 8*cube (ZMod (p^2)) i * hi' + cube_succ (R:=ZMod (p^2)) i

end Rectangular

open Finset
namespace Lift4

def oddRecip (p i : ℕ) : ZMod p := ∑ j ∈ range i, (((2*j+1 : ℕ) : ZMod p))⁻¹
def harm (p i : ℕ) : ZMod p := ∑ j ∈ range i, (((j+1 : ℕ) : ZMod p))⁻¹
def fcoef (p i : ℕ) : ZMod p := 4 * oddRecip p i - 2 * harm p i

variable {R : Type*} [CommRing R]

def P (m : ℕ) (z : R) : R := ∑ i ∈ range (m+1), (m.choose i : R)^2 * z^i
def Pder (m : ℕ) (z : R) : R :=
  ∑ i ∈ range (m+1), (m.choose i : R)^2 * i * z^(i-1)
def J (p m : ℕ) (c : ZMod p →+* R) (z : R) : R :=
  ∑ i ∈ range (m+1), (m.choose i : R)^2 * c (oddRecip p i) * z^i
def F (p m : ℕ) (c : ZMod p →+* R) (z : R) : R :=
  ∑ i ∈ range (m+1), (m.choose i : R)^2 * c (fcoef p i) * z^i

end Lift4

namespace Lift4

open CentralSquare

def divPiece (p s : ℕ) := if p ∣ s then s / p else s
def numPiece (p s : ℕ) := if p ∣ s then p else p^2

lemma divPiece_unit {R : Type*} [CommRing R] {p b s : ℕ}
    (hp : p.Prime) (hz : (p:R)^b = 0) (hs : 0 < s) (hl : s < p^2) :
    IsUnit (divPiece p s : R) := by
  have h : ¬ p ∣ divPiece p s := by
    unfold divPiece
    split_ifs with hd
    · intro h
      apply Nat.not_dvd_of_pos_of_lt hs hl
      rw [pow_two]
      have hy := Nat.mul_dvd_mul_left p h
      rwa [Nat.mul_div_cancel' hd] at hy
    · exact hd
  have hu := ((hp.coprime_iff_not_dvd.mpr h).symm.pow_right b).cast (R:=R)
  rwa [Nat.cast_pow, hz, isCoprime_zero_right] at hu

lemma pieces (p s : ℕ) :
    (s:ℤ) * (numPiece p s : ℤ) = (p:ℤ)^2 * (divPiece p s : ℤ) := by
  suffices s*numPiece p s = p^2*divPiece p s by exact_mod_cast this
  unfold numPiece divPiece
  split_ifs with h
  · rw [pow_two, mul_assoc, Nat.mul_div_cancel' h, mul_comm]
  · ring

lemma int_products (p n : ℕ) (hn : p^2=2*n+1) (k : ℕ) (hk : k ≤ n) :
    let U := fun j : ℕ => (divPiece p (2*j+1):ℤ)
    let B := fun j : ℕ => (numPiece p (2*j+1):ℤ)
    (V n k : ℤ) * (∏ j ∈ range k, U j) =
      ((2*k).choose k:ℤ) * (∏ j ∈ range k, (U j - B j)) ∧
    (W n k : ℤ) * (∏ j ∈ range k, U j) =
      ((2*k).choose k:ℤ) * (∏ j ∈ range k, (U j + B j)) := by
  intro U B
  induction k with
  | zero => simp [V,W]
  | succ k ih =>
    obtain ⟨hv,hw,hc⟩ := vw_succ (R:=ℤ) hn (show k<n by omega)
    obtain ⟨iv,iw⟩ := ih (by omega)
    have he := pieces p (2*k+1)
    push_cast at hv hw he
    change (2*(k:ℤ)+1)*B k = (p:ℤ)^2 * U k at he
    simp only [prod_range_succ]
    constructor
    · apply mul_left_cancel₀ (show ((k:ℤ)+1) ≠ 0 by omega)
      linear_combination (∏ j ∈ range k, U j)*U k*hv -
        (∏ j ∈ range k, (U j - B j))*(U k-B k)*hc +
        (4*k+2-2*(p:ℤ)^2)*U k*iv + 2*((2*k).choose k:ℤ)*(∏ j ∈ range k, (U j - B j))*he
    · apply mul_left_cancel₀ (show ((k:ℤ)+1) ≠ 0 by omega)
      linear_combination (∏ j ∈ range k, U j)*U k*hw -
        (∏ j ∈ range k, (U j + B j))*(U k+B k)*hc +
        (4*k+2+2*(p:ℤ)^2)*U k*iw - 2*((2*k).choose k:ℤ)*(∏ j ∈ range k, (U j + B j))*he

end Lift4
namespace Lift4
open CentralSquare

variable {R : Type*} [CommRing R]

lemma ring_products (p n : ℕ) (hn : p^2=2*n+1) (k : ℕ) (hk : k ≤ n) :
    let U := fun j : ℕ => (divPiece p (2*j+1):R)
    let B := fun j : ℕ => (numPiece p (2*j+1):R)
    (V n k : R) * (∏ j ∈ range k, U j) =
      ((2*k).choose k:R) * (∏ j ∈ range k, (U j - B j)) ∧
    (W n k : R) * (∏ j ∈ range k, U j) =
      ((2*k).choose k:R) * (∏ j ∈ range k, (U j + B j)) := by
  obtain ⟨h1,h2⟩ := int_products p n hn k hk
  have h1' := congrArg (Int.cast : ℤ → R) h1
  have h2' := congrArg (Int.cast : ℤ → R) h2
  simp only [V, W, Int.cast_mul, Int.cast_prod, Int.cast_natCast, Int.cast_add, Int.cast_sub,
    Int.cast_pow, Int.cast_neg, Int.cast_ofNat] at h1' h2'
  exact ⟨h1',h2'⟩

lemma lift_eq {p a b : ℕ} {x : R} (hz : x*p=0) (he : (a:ZMod p) = (b:ZMod p)) :
    x*(a:R) = x*b := by
  have h := (ZMod.natCast_eq_natCast_iff _ _ _).mp he
  have e (i : ℕ) : x*(i:R) = x*((i%p:ℕ):R) := by
    have he' := congrArg (Nat.cast : ℕ → R) (Nat.mod_add_div i p)
    rw [Nat.cast_add, Nat.cast_mul] at he'
    rw [← he', mul_add, ← mul_assoc x (p:R), hz, zero_mul, add_zero]
  rw [e a, e b, show a%p = b%p from h]

def coeff (p s : ℕ) : ℕ :=
  if p ∣ s then (((s/p:ℕ):ZMod p)⁻¹).val else 0

lemma piece_eq {p s : ℕ} (hp : p.Prime) (hs : 0 < s) (hl : s < p^2)
    (x : R) (hz : x*(p:R)^2 = 0) :
    x*(numPiece p s : R) = x*p*(divPiece p s : R)*coeff p s := by
  let _ : NeZero p := ⟨hp.ne_zero⟩
  by_cases hd : p ∣ s
  · have h := divPiece_unit hp (b:=1) (by rw [pow_one, ZMod.natCast_self] : (p:ZMod p)^1=0) hs hl
    have he := (ZMod.mul_inv_of_unit _ h).symm
    rw [divPiece, if_pos hd] at he
    unfold divPiece numPiece coeff
    rw [if_pos hd, if_pos hd, if_pos hd, mul_assoc (x*(p:R)), ← Nat.cast_mul]
    conv_lhs => rw [← mul_one (x*(p:R)), ← Nat.cast_one (R:=R)]
    apply lift_eq
    · rwa [mul_assoc, ← pow_two]
    · rw [Nat.cast_one, Nat.cast_mul, ZMod.natCast_zmod_val]
      exact he
  · simp [numPiece, coeff, hd, hz]

lemma sqzero_product (s : Finset ℕ) (f : ℕ → R) (x : R) (hx : x^2=0) :
    ∏ i ∈ s, (1+x*f i) = 1+x*∑ i ∈ s, f i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi, sum_insert hi, ih]
    linear_combination f i * (∑ j ∈ s, f j) * hx

lemma pieces_unit {p n k b : ℕ} (hp : p.Prime) (hn : p^2=2*n+1)
    (hz : (p:R)^b = 0) (hk : k ≤ n) :
    IsUnit (∏ j ∈ range k, (divPiece p (2*j+1):R)) := by
  apply IsUnit.prod_iff.mpr
  intro j hj
  rw [mem_range] at hj
  exact divPiece_unit hp hz (by omega) (by omega)

end Lift4
namespace Lift4

lemma exceptional (p m : ℕ) (hp : p.Prime) (hm : p=2*m+1) (t j : ℕ) (hj : j < p) :
    coeff p (2*(p*t+j)+1) = if j=m then (((2*t+1:ℕ):ZMod p)⁻¹).val else 0 := by
  unfold coeff
  by_cases h : j=m
  · rw [if_pos h, h, show 2*(p*t+m)+1=p*(2*t+1) by nlinarith,
        if_pos (dvd_mul_right _ _), Nat.mul_div_cancel_left _ hp.pos]
  · have he : ¬ p ∣ 2*j+1 := by
      intro hd
      by_cases hl : j < m
      · exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega) hd
      · exact Nat.not_dvd_of_pos_of_lt (by omega : 0 < 2*j+1-p) (by omega)
          (Nat.dvd_sub hd (dvd_refl p))
    rw [if_neg h, show 2*(p*t+j)+1=p*(2*t)+(2*j+1) by ring,
        if_neg (mt (Nat.dvd_add_iff_right (dvd_mul_right p (2*t))).mpr he)]

lemma coeff_chunk {R : Type*} [AddCancelCommMonoid R] (p m : ℕ) (hp : p.Prime)
    (hm : p=2*m+1) (f : ℕ → R) (hf : f 0 = 0) (t i : ℕ) (hi : i ≤ m) :
    ∑ j ∈ range (p*t+i), f (coeff p (2*j+1)) =
    ∑ j ∈ range t, f ((((2*j+1:ℕ):ZMod p)⁻¹).val) := by
  have chunk (u : ℕ) :
      (∑ j ∈ range (p*u), f (coeff p (2*j+1))) =
      ∑ j ∈ range u, f ((((2*j+1:ℕ):ZMod p)⁻¹).val) := by
    induction u with
    | zero => simp
    | succ u ih =>
      rw [Nat.mul_succ, sum_range_add, ih, sum_range_succ]
      congr 1
      rw [sum_eq_single_of_mem m (mem_range.mpr (by omega : m < p))]
      · rw [exceptional p m hp hm u m (by omega), if_pos rfl]
      · intro j hj hjm
        rw [exceptional p m hp hm u j (mem_range.mp hj), if_neg hjm, hf]
  rw [sum_range_add, chunk, add_eq_left]
  apply sum_eq_zero
  intro j hj
  rw [mem_range] at hj
  rw [exceptional p m hp hm t j (by omega), if_neg (by omega), hf]

end Lift4
namespace Lift4
open CentralSquare

variable {R : Type*} [CommRing R]

lemma vw_expand (p n : ℕ) (hp : p.Prime) (hn : p^2=2*n+1)
    (hz : (p:R)^2=0) (k : ℕ) (hk : k ≤ n) :
    let L := (∑ j ∈ range k, coeff p (2*j+1):ℕ)
    (V n k : R) = ((2*k).choose k:R)*(1-p*(L:R)) ∧
    (W n k : R) = ((2*k).choose k:R)*(1+p*(L:R)) := by
  let U := fun j : ℕ => (divPiece p (2*j+1):R)
  let B := fun j : ℕ => (numPiece p (2*j+1):R)
  let f := fun j : ℕ => (coeff p (2*j+1) : R)
  have he (j : ℕ) (hj : j ∈ range k) : B j = (p:R)*U j*f j := by
    rw [mem_range] at hj
    have h := piece_eq hp (s:=2*j+1) (by omega) (by omega) (1:R) (by rw [hz,mul_zero])
    simpa only [one_mul] using h
  have hu := pieces_unit hp hn hz hk
  obtain ⟨hv,hw⟩ := ring_products (R:=R) p n hn k hk
  intro L
  change V n k * (∏ j ∈ range k, U j) = _ * (∏ j ∈ range k, (U j - B j)) at hv
  change W n k * (∏ j ∈ range k, U j) = _ * (∏ j ∈ range k, (U j + B j)) at hw
  have eL : (L:R)=∑ j ∈ range k, f j := by simp only [L, Nat.cast_sum, f]
  constructor
  · apply hu.mul_right_cancel
    have e : (∏ j ∈ range k, (U j - B j)) = ∏ j ∈ range k, U j*(1+(-(p:R))*f j) := by
      apply prod_congr rfl
      intro j hj
      rw [he j hj]
      ring
    rw [hv, e, prod_mul_distrib, sqzero_product _ _ _ (by rw [neg_sq,hz]), eL]
    ring
  · apply hu.mul_right_cancel
    have e : (∏ j ∈ range k, (U j + B j)) = ∏ j ∈ range k, U j*(1+(p:R)*f j) := by
      apply prod_congr rfl
      intro j hj
      rw [he j hj]
      ring
    rw [hw, e, prod_mul_distrib, sqzero_product _ _ _ hz, eL]
    ring

lemma vw_sum (p m n : ℕ) (hp : p.Prime) (hm : p=2*m+1) (hn : n=p*m+m)
    (hz : (p:R)^2=0) (k : ℕ) (hk : k ≤ n) :
    V n k + W n k = 2 * ((2*k).choose k : R) := by
  obtain ⟨h1,h2⟩ := vw_expand p n hp (by nlinarith) hz k hk
  rw [h1,h2]
  ring

lemma vw_diff (p m n : ℕ) (hp : p.Prime) (hm : p=2*m+1) (hn : n=p*m+m)
    (hz : (p:R)^2=0) (t i : ℕ) (ht : t ≤ m) (hi : i ≤ m) :
    (V n (p*t+i) : R) - W n (p*t+i) =
      -2 * (p:R) * ((oddRecip p t).val:R) * V n (p*t+i) := by
  let _ : NeZero p := ⟨hp.ne_zero⟩
  have hk : p*t+i ≤ n := by nlinarith
  let L := (∑ j ∈ range (p*t+i), coeff p (2*j+1):ℕ)
  have hL : (p:R)*L = (p:R)*(oddRecip p t).val := by
    apply lift_eq (by rwa [← pow_two])
    unfold L
    rw [coeff_chunk p m hp hm (fun x => x) rfl t i hi, ZMod.natCast_zmod_val]
    simp only [Nat.cast_sum, ZMod.natCast_zmod_val, oddRecip]
  obtain ⟨h1,h2⟩ := vw_expand p n hp (by nlinarith) hz (p*t+i) hk
  rw [h1,h2, show (p:R)*(∑ j ∈ range (p*t+i), coeff p (2*j+1) : ℕ) =
     (p:R)*(oddRecip p t).val from hL]
  linear_combination -2*((oddRecip p t).val:R)^2*((2*(p*t+i)).choose (p*t+i):R)*hz

end Lift4

namespace Lift4
open CentralSquare
variable {R : Type*} [CommRing R]

lemma piece_eq_square {p s : ℕ} (hp : p.Prime) (hs : 0 < s) (hl : s < p^2)
    (hz : (p:R)^3=0) :
    (numPiece p s : R)^2 = (divPiece p s : R)^2 * ((p:R)^2 * (coeff p s:R)^2) := by
  have h := piece_eq hp hs hl (p:R) (by rw [← pow_succ', hz])
  by_cases hd : p ∣ s
  · rw [numPiece, if_pos hd] at h ⊢
    linear_combination (1 + (divPiece p s:R)*coeff p s)*h
  · simp only [numPiece, coeff, if_neg hd, Nat.cast_pow, Nat.cast_zero]
    linear_combination (p:R)*hz

lemma vw_pair (p n : ℕ) (hp : p.Prime) (hn : p^2=2*n+1)
    (hz : (p:R)^3=0) (k : ℕ) (hk : k ≤ n) :
    V n k * W n k = ((2*k).choose k:R)^2 *
      (1 - (p:R)^2 * ∑ j ∈ range k, (coeff p (2*j+1):R)^2) := by
  let U := fun j : ℕ => (divPiece p (2*j+1):R)
  let B := fun j : ℕ => (numPiece p (2*j+1):R)
  let f := fun j : ℕ => (coeff p (2*j+1) : R)^2
  have hu := pieces_unit hp hn hz hk
  obtain ⟨hv,hw⟩ := ring_products (R:=R) p n hn k hk
  change V n k * (∏ j ∈ range k, U j) = _ * (∏ j ∈ range k, (U j - B j)) at hv
  change W n k * (∏ j ∈ range k, U j) = _ * (∏ j ∈ range k, (U j + B j)) at hw
  have e : (∏ j ∈ range k, (U j - B j)) * (∏ j ∈ range k, (U j + B j)) =
      (∏ j ∈ range k, U j)^2 * (1 - (p:R)^2 * ∑ j ∈ range k, f j) := by
    have h0 : (-(p:R)^2)^2=0 := by rw [neg_sq]; linear_combination (p:R)*hz
    have heq : (1-(p:R)^2 * ∑ j ∈ range k, f j) =
        ∏ j ∈ range k, (1+(-(p:R)^2)*f j) := by rw [sqzero_product _ _ _ h0]; ring
    rw [heq, ← prod_pow, ← prod_mul_distrib, ← prod_mul_distrib]
    apply prod_congr rfl
    intro j hj
    rw [mem_range] at hj
    have h : B j ^2 = U j ^2 * ((p:R)^2 * f j) :=
      piece_eq_square hp (by omega : 0 < 2*j+1) (by omega) hz
    linear_combination -h
  apply (hu.pow 2).mul_right_cancel
  change _ * (∏ j ∈ range k, U j)^2 = _ * (∏ j ∈ range k, U j)^2
  rw [pow_two (∏ j ∈ range k, U j), mul_mul_mul_comm, hv, hw, mul_mul_mul_comm, e]
  unfold f
  ring

def correction (p t : ℕ) : ZMod (p^3) :=
   (1 - (p:ZMod (p^3))^2 * ∑ j ∈ range t, ((((2*j+1:ℕ):ZMod p)⁻¹).val:ZMod (p^3))^2)

lemma low_weight (p m n : ℕ) (hp : p.Prime) (hm : p=2*m+1) (hn : n=p*m+m)
    (t i : ℕ) (ht : t ≤ m) (hi : i ≤ m) :
    let k := p*t+i
    (n.choose k:ZMod (p^3)) * (n+k).choose k * (2*k).choose k * (-16)^k =
      ((2*k).choose k:ZMod (p^3))^3 * correction p t := by
  intro k
  have hk : k ≤ n := by unfold k; nlinarith
  have h := vw_pair p n hp (by nlinarith) (by rw [← Nat.cast_pow,ZMod.natCast_self] :
    (p:ZMod (p^3))^3=0) k hk
  unfold V W at h
  rw [mul_mul_mul_comm, ← mul_pow, show (-4:ZMod (p^3))*4 = -16 by norm_num] at h
  have e : (∑ j ∈ range k, (coeff p (2*j+1):ZMod (p^3))^2) =
      ∑ j ∈ range t, ((((2*j+1:ℕ):ZMod p)⁻¹).val:ZMod (p^3))^2 :=
    coeff_chunk p m hp hm (fun x => (x:ZMod (p^3))^2) (by simp) t i hi
  rw [e] at h
  unfold correction
  linear_combination ((2*k).choose k:ZMod (p^3))*h

end Lift4

open Finset
namespace Lift4
variable {R : Type*} [CommRing R]
def thetaE (n : ℕ) (z : R) : R :=
  ∑ k ∈ range (n+1), (k:R) * ((n.choose k:R) * (n+k).choose k * (2*k).choose k * z^k)
end Lift4

namespace Rectangular

lemma sum_blocks {R : Type*} [AddCommMonoid R] (p m n : ℕ) (hm : p=2*m+1)
    (hn : n=p*m+m) (f : ℕ → R)
    (h : ∀ (t i : ℕ), t < m → m < i → i < p → f (p*t+i)=0) :
    (∑ k ∈ range (n+1), f k) =
    ∑ t ∈ range (m+1), ∑ i ∈ range (m+1), f (p*t+i) := by
  have hc (t : ℕ) (ht : t ≤ m) :
      (∑ k ∈ range (p*t), f k) = ∑ j ∈ range t, ∑ i ∈ range (m+1), f (p*j+i) := by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [Nat.mul_succ, sum_range_add, ih (by omega), sum_range_succ]
      congr 1
      symm
      refine sum_subset (range_mono (by omega)) ?_
      intro i hi hi'
      simp only [mem_range] at hi hi'
      exact h t i (by omega) (by omega) hi
  rw [hn, Nat.add_assoc, sum_range_add, hc m le_rfl]
  conv_rhs => rw [sum_range_succ]

lemma high_cube (p m : ℕ) (hp : p.Prime) (hm : p=2*m+1)
    (t i : ℕ) (hl : m < i) (hu : i < p) :
    cube (ZMod (p^3)) (p*t+i) = 0 := by
  unfold cube
  rw [Nat.mul_comm p t, BalaCubic.cube_block p t i hp hu,
      BalaCubic.upper_block p t i m hp hm hu hl, mul_zero]

lemma high_cube₂ (p m : ℕ) (hp : p.Prime) (hm : p=2*m+1)
    (t i : ℕ) (hl : m < i) (hu : i < p) :
    cube (ZMod (p^2)) (p*t+i) = 0 := by
  unfold cube
  rw [Nat.mul_comm p t, CentralSquare.cube_block p t i hp hu,
      CentralSquare.upper_block p t i m hp hm hu hl, mul_zero]

end Rectangular

namespace Rectangular

lemma digits (p m t i : ℕ) (hp : p.Prime) (hm : p=2*m+1) (hi : i ≤ m) :
    cube (ZMod p) (p*t+i) = cube (ZMod p) i * cube (ZMod p) t := by
  let _ : Fact p.Prime := ⟨hp⟩
  have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p:=p) (n:=2*(p*t+i)) (k:=p*t+i)
  rw [show 2*(p*t+i)=2*i+p*(2*t) by ring, Nat.add_comm (p*t) i,
      Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega : 2*i < p),
      Nat.mod_eq_of_lt (by omega : i < p), Nat.add_mul_div_left _ _ hp.pos, Nat.add_mul_div_left _ _ hp.pos,
      Nat.div_eq_of_lt (by omega : 2*i < p), Nat.div_eq_of_lt (by omega : i < p),
      zero_add, zero_add] at h
  rw [cube,cube,cube, Nat.add_comm (p*t) i, show 2*(i+p*t)=2*i+p*(2*t) by ring,
      (ZMod.natCast_eq_natCast_iff _ _ _).mpr h, Nat.cast_mul, mul_pow]

lemma high_p (p m t : ℕ) (hp : p.Prime) (hm : p=2*m+1) (hh : H (ZMod p) m = 0) :
    (p:ZMod (p^3)) ∣ ∑ i ∈ range (m+1), ((p*t+i:ℕ):ZMod (p^3))*cube (ZMod (p^3)) (p*t+i) := by
  rw [BalaCubic.kernel1 p hp]
  simp only [map_sum, map_mul, cube, map_natCast, map_pow]
  change (∑ i ∈ range (m+1), ((p*t+i:ℕ):ZMod p)*cube (ZMod p) (p*t+i)) = 0
  rw [← zero_mul (cube (ZMod p) t), ← hh, H, sum_mul]
  apply sum_congr rfl
  intro i hi
  rw [digits p m t i hp hm (by rw [mem_range] at hi; omega),
    Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add, mul_assoc]

open Lift4

lemma third_power_H (p m n : ℕ) (hp : p.Prime) (hm : p=2*m+1) (hn : n=p*m+m)
    (hh : H (ZMod p) m = 0) (htheta : thetaE n (-16 : ZMod (p^3))=0) :
    H (ZMod (p^3)) n = 0 := by
  have hhi (t i : ℕ) (ht : t < m) (hi : m < i) (hu : i < p) :
      let k := p*t+i
      (k:ZMod (p^3)) * ((n.choose k:ZMod (p^3))*(n+k).choose k*(2*k).choose k*(-16)^k) = 0 := by
    intro k
    have hk : k ≤ n := by unfold k; nlinarith
    have h := vw_pair p n hp (by nlinarith) (by rw [← Nat.cast_pow,ZMod.natCast_self] :
      (p:ZMod (p^3))^3=0) k hk
    unfold CentralSquare.V CentralSquare.W at h
    rw [mul_mul_mul_comm, ← mul_pow, show (-4:ZMod (p^3))*4 = -16 by norm_num] at h
    have he : ((2*k).choose k:ZMod (p^3))^3=0 := high_cube p m hp hm t i hi hu
    rw [← mul_zero (k:ZMod (p^3))]
    congr 1
    linear_combination ((2*k).choose k:ZMod (p^3))*h +
      (1 - (p:ZMod (p^3))^2 * ∑ j ∈ range k, (coeff p (2*j+1):ZMod (p^3))^2)*he
  rw [H, ← htheta, thetaE, sum_blocks p m n hm hn _ (by
      intro t i _ h1 h2
      rw [high_cube p m hp hm t i h1 h2, mul_zero]), sum_blocks p m n hm hn _ hhi]
  apply sum_congr rfl
  intro t ht
  rw [mem_range] at ht
  let v := ∑ i ∈ range (m+1), ((p*t+i:ℕ):ZMod (p^3))*cube (ZMod (p^3)) (p*t+i)
  trans v * correction p t
  · have hv : (p:ZMod (p^3)) ∣ v := high_p p m t hp hm hh
    obtain ⟨b,hb⟩ := hv
    change v = _
    rw [hb, correction]
    have hz : (p:ZMod (p^3))^3=0 := by rw [← Nat.cast_pow,ZMod.natCast_self]
    linear_combination b*(∑ j ∈ range t, ((((2*j+1:ℕ):ZMod p)⁻¹).val:ZMod (p^3))^2)*hz
  · unfold v
    rw [sum_mul]
    apply sum_congr rfl
    intro i hi
    have h := low_weight p m n hp hm hn t i (by omega) (by rw [mem_range] at hi; omega)
    dsimp only at h
    rw [h, cube, mul_assoc]

end Rectangular

