import TransportLaw

/-!
# The incoming residue class and its density
-/
open Finset Real CollatzConjecture
namespace CollatzVisits.Transfer
open CollatzVisits.Twins
noncomputable section


variable {j : ℕ}

/-- Transfer the mass of each v to 1 + 3v. -/
def birth (g : R3 j → ℝ) (x : R3 (j+1)) :=
  ∑ v : R3 j, if 1 + 3*(v.val : R3 (j+1)) = x then g v else 0

lemma inject_residues (x y : R3 j)
    (e : (1 : R3 (j+1)) + 3*(x.val : R3 (j+1)) = 1 + 3*(y.val : R3 (j+1))) :
    x = y := by
  have u := ZMod.val_lt x
  have v := ZMod.val_lt y
  have h : ((1 + 3*x.val : ℕ) : R3 (j+1)) = ((1 + 3*y.val : ℕ) : R3 (j+1)) := by
    push_cast
    exact e
  have hx : 1 + 3*x.val < 3^(j+1) := by rw [pow_succ']; omega
  have hy : 1 + 3*y.val < 3^(j+1) := by rw [pow_succ']; omega
  have eq := congrArg ZMod.val h
  rw [ZMod.val_natCast_of_lt hx,ZMod.val_natCast_of_lt hy] at eq
  exact ZMod.val_injective _ (by omega)

lemma birth_eq (g : R3 j → ℝ) (v : R3 j) :
    birth g (1+3*(v.val : R3 (j+1))) = g v := by
  unfold birth
  rw [sum_eq_single v]
  · simp
  · intro i _ hi
    rw [if_neg (mt (inject_residues i v) hi)]
  intro hv
  exact False.elim (hv (mem_univ v))

lemma triple_lift (b : ℕ) :
    (3 : R3 (j+1)) * (((b : R3 j).val : ℕ) : R3 (j+1)) = 3*(b : R3 (j+1)) := by
  have e := phase_mod_next (b : R3 j) (b / 3^j)
  have he : phase (b : R3 j) (b / 3^j) = b := by
    rw [phase,ZMod.val_natCast]
    exact Nat.div_add_mod _ _
  rw [he,add_comm _ (1:R3 (j+1))] at e
  exact (add_left_cancel e).symm

lemma birth_nat (g : R3 j → ℝ) (n : ℕ) :
    birth g (n : R3 (j+1)) =
    if n%3=1 then g (((n-1)/3:ℕ) : R3 j) else 0 := by
  by_cases hn : n%3=1
  · rw [if_pos hn]
    let r := (n-1)/3
    have he : (n : R3 (j+1)) = 1+3*((r:R3 j).val : R3 (j+1)) := by
      rw [triple_lift]
      have hr : n = 1+3*r := by unfold r; omega
      rw [hr];push_cast;rfl
    exact (congrArg (birth g) he).trans (birth_eq g _)
  rw [if_neg hn]
  apply sum_eq_zero
  intro i _
  apply if_neg
  intro h
  have hc : ((1+3*i.val:ℕ) : R3 (j+1)) = (n : R3 (j+1)) := by push_cast; exact h
  have hd := (ZMod.natCast_eq_natCast_iff ..).mp hc
  have he : 1+3*i.val ≡ n [MOD 3] := hd.of_dvd (dvd_pow_self _ (by omega))
  unfold Nat.ModEq at he
  omega

lemma period_two (j : ℕ) : (2 : R3 (j+1))^(2*3^j) = 1 := by
  have hc : Nat.Coprime 2 (3^(j+1)) := Nat.Coprime.pow_right _ (by decide)
  have hh := Nat.ModEq.pow_totient hc
  rw [Nat.totient_prime_pow_succ (by decide : Nat.Prime 3),
    show (3:ℕ)-1=2 by decide,mul_comm] at hh
  have h := (ZMod.natCast_eq_natCast_iff _ _ _).mpr hh
  push_cast at h
  exact h

lemma birth_sum (g : R3 j → ℝ) (u : R3 (j+1) → ℝ) :
    ∑ x : R3 (j+1), birth g (2*x) * u x =
    ∑ v : R3 j, g v * u (grow v) := by
  simp only [birth,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro v _
  rw [sum_eq_single (grow v)]
  · rw [double_grow,if_pos rfl]
  · intro i _ hi
    have h : (1 : R3 (j+1)) + 3*(v.val : R3 (j+1)) ≠ 2*i := by
      intro e
      exact hi (by rw [grow,e,halve_double])
    rw [if_neg h,zero_mul]
  exact fun h ↦ False.elim (h (mem_univ _))

end
end CollatzVisits.Transfer
