import ResidueWeights

/-!
# Residue maps for the two parities of a Collatz step
-/
open Finset Real CollatzConjecture
namespace CollatzVisits.Transfer
open CollatzVisits.Twins
noncomputable section


abbrev R3 (j : ℕ) := ZMod (3^j)

variable {j : ℕ}

def halve (v : R3 j) : R3 j := 2⁻¹ * v

def grow (v : R3 j) : R3 (j+1) := halve (1 + 3*(v.val : R3 (j+1)))

def phase (v : R3 j) (i : ℕ) := 3^j * i + v.val

lemma two_invertible (j : ℕ) : IsUnit (2 : R3 j) := by
  have h : Nat.Coprime 2 (3^j) := Nat.Coprime.pow_right j (by decide)
  simpa using (ZMod.isUnit_iff_coprime 2 (3^j)).mpr h

lemma double_halve (v : R3 j) : 2 * halve v = v := by
  rw [halve,←mul_assoc,ZMod.mul_inv_of_unit _ (two_invertible j),one_mul]

lemma halve_double (v : R3 j) : halve (2*v) = v := by
  rw [halve,←mul_assoc,ZMod.inv_mul_of_unit _ (two_invertible j),one_mul]

lemma double_grow (v : R3 j) : 2 * grow v = 1 + 3*(v.val : R3 (j+1)) :=
  double_halve _

lemma phase_line (v : R3 j) : line (phase v) :=
  ⟨3^j,v.val,Odd.pow (by decide),fun _ ↦ rfl⟩

lemma phase_small (v : R3 j) {e : ℕ} (he : e ≤ 1) : phase v e < 2*3^j := by
  have h := v.val_lt
  have ha : 3^j * e ≤ 3^j := (Nat.mul_le_mul_left _ he).trans_eq (mul_one _)
  unfold phase
  omega

lemma phase_mod (v : R3 j) (e : ℕ) : ((phase v e : ℕ) : R3 j) = v := by
  have h : ((3^j:ℕ) : R3 j) = 0 := ZMod.natCast_eq_zero_iff .. |>.mpr dvd_rfl
  rw [phase,Nat.cast_add,Nat.cast_mul,h,zero_mul,zero_add,ZMod.natCast_zmod_val]

lemma phase_mod_next (v : R3 j) (e : ℕ) :
    (3:R3 (j+1)) * phase v e + 1 = 1 + 3*(v.val : R3 (j+1)) := by
  have h : (3:R3 (j+1))*((3^j:ℕ) : R3 (j+1)) = 0 := by
    have e : ((3^(j+1):ℕ) : R3 (j+1)) = 0 := (ZMod.natCast_eq_zero_iff ..).mpr dvd_rfl
    conv at e => lhs; arg 1; rw [pow_succ']
    simpa only [Nat.cast_mul,Nat.cast_ofNat] using e
  rw [phase,Nat.cast_add,Nat.cast_mul,mul_add,←mul_assoc,h,zero_mul,zero_add,add_comm _ (1:R3 (j+1))]

lemma residue_even (v : R3 j) {e : ℕ} (he : e ≤ 1) (p : Even (phase v e)) :
    T (phase v e) = (halve v).val := by
  have ht : T (phase v e) < 3^j := by
    have := phase_small v he
    have := peel_even p
    omega
  have h : 2 * (T (phase v e) : R3 j) = v := by
    rw [←Nat.cast_ofNat (n:=2),←Nat.cast_mul,peel_even p,phase_mod]
  conv => rhs; rw [←h,halve_double,ZMod.val_natCast_of_lt ht]

lemma residue_odd (v : R3 j) {e : ℕ} (he : e ≤ 1) (p : ¬Even (phase v e)) :
    T (phase v e) = (grow v).val := by
  have ht : T (phase v e) < 3^(j+1) := by
    have := phase_small v he
    have := peel_odd p
    rw [pow_succ']
    omega
  have h : 2 * (T (phase v e) : R3 (j+1)) = 1 + 3*(v.val : R3 (j+1)) := by
    rw [←Nat.cast_ofNat (n:=2),←Nat.cast_mul,peel_odd p,Nat.cast_add,Nat.cast_mul,
      Nat.cast_ofNat,Nat.cast_one,phase_mod_next]
  rw [grow,←h,halve_double,ZMod.val_natCast_of_lt ht]

lemma phase_lift (v : R3 j) (e i : ℕ) : phase v (2*i+e) = 2*(3^j*i) + phase v e := by
  unfold phase
  ring

lemma phase_even (v : R3 j) {e : ℕ} (he : e ≤ 1) (p : Even (phase v e)) (i : ℕ) :
    T (phase v (2*i+e)) = phase (halve v) i := by
  have h : 2 * T (phase v (2*i+e)) = phase v (2*i+e) :=
    peel_even (((phase_line v).parity e i).mpr p)
  conv at h => rhs; rw [phase_lift]
  change _ = 3^j * i + (halve v).val
  rw [←residue_even v he p]
  have := peel_even p
  omega

lemma phase_odd (v : R3 j) {e : ℕ} (he : e ≤ 1) (p : ¬Even (phase v e)) (i : ℕ) :
    T (phase v (2*i+e)) = phase (grow v) i := by
  have h : 2 * T (phase v (2*i+e)) = 3*phase v (2*i+e)+1 :=
    peel_odd (mt ((phase_line v).parity e i).mp p)
  conv at h => rhs; rw [phase_lift]
  change _ = 3^(j+1) * i + (grow v).val
  rw [←residue_odd v he p,pow_succ',mul_assoc]
  have := peel_odd p
  omega

end
end CollatzVisits.Transfer
