import Alphabet

/-!
# A shared denominator for a finite family of repeated parity words

Each word has a fixed affine change of coordinates. Inside those coordinates
an arbitrary number of repetitions acts by the corresponding product of
powers of 2 and 3. The argument also holds when the starting point is fixed
by the affine map, as no cancellation of a trajectory value is necessary.
-/

namespace CollatzAlphabet
open Finset CollatzVisits CollatzPieces
open scoped Classical
noncomputable section

/-- The change of coordinates for a single word is y ↦ d·y+c. -/
structure WordAxis (v : Letter) where
  k : ℕ
  d : ℕ
  c : ℤ
  hk : k ≤ v.1
  hd : 0 < d
  hd' : d ≤ 2^(2*v.1)
  hc : c.natAbs ≤ 2^(2*v.1)
  eqn : ∀ y : ℕ, 0 < v.1 → word v.1 y = v.2 →
    (2:ℤ)^v.1 * (d*T^[v.1] y+c) = 3^k * (d*y+c)

lemma wordAxis_exists (v : Letter) : Nonempty (WordAxis v) := by
  by_cases hv : 0<v.1 ∧ ∃ z, word v.1 z = v.2
  · obtain ⟨hp,z,hz⟩ := hv
    obtain ⟨k,c,hk,hc,ha⟩ := affine z v.1
    let d : ℤ := 3^k-2^v.1
    have h3 : 3^v.1 ≤ (2:ℕ)^(2*v.1) := by
      rw [pow_mul]
      exact Nat.pow_le_pow_left (by decide) _
    have h2 : 2^v.1 ≤ (2:ℕ)^(2*v.1) := Nat.pow_le_pow_right (by decide) (by omega)
    have hc' := hc.trans h3
    have hd : d ≠ 0 := by
      have ho : Odd ((3:ℤ)^k) := (show Odd (3:ℤ) by decide).pow
      have he : Even ((2:ℤ)^v.1) := even_two.pow_of_ne_zero hp.ne'
      intro hh
      exact Int.not_even_iff_odd.mpr ho (by rw [show (3:ℤ)^k=2^v.1 from sub_eq_zero.mp hh]; exact he)
    have hd' : d.natAbs ≤ 2^(2*v.1) := by
      have hb := (Nat.pow_le_pow_right (by decide : 0<3) hk).trans h3
      have b3 : (3:ℤ)^k ≤ (↑(2^(2*v.1):ℕ):ℤ) := by exact_mod_cast hb
      have b2 : (2:ℤ)^v.1 ≤ (↑(2^(2*v.1):ℕ):ℤ) := by exact_mod_cast h2
      have n3 : (0:ℤ) ≤ 3^k := by positivity
      have n2 : (0:ℤ) ≤ 2^v.1 := by positivity
      unfold d
      omega
    have he (y : ℕ) (hy : word v.1 y = v.2) :
        (2:ℤ)^v.1 * (d*T^[v.1] y+c) = 3^k * (d*y+c) := by
      have heq : (2:ℤ)^v.1 * T^[v.1] y = 3^k * y+c := by
        have hh := ha y (by
          intro i hi
          have hh := congrFun (hy.trans hz.symm) ⟨i,hi⟩
          simpa [word] using hh)
        exact_mod_cast hh
      unfold d
      linear_combination ((3:ℤ)^k-2^v.1) * heq
    by_cases hs : 0 ≤ d
    · refine ⟨⟨k,d.natAbs,c,hk,Int.natAbs_pos.mpr hd,hd',hc',?_⟩⟩
      intro y _ hy
      rw [show (d.natAbs:ℤ) = d by omega]
      exact he y hy
    refine ⟨⟨k,d.natAbs,-(c:ℤ),hk,Int.natAbs_pos.mpr hd,hd',?_,?_⟩⟩
    · rwa [Int.natAbs_neg,Int.natAbs_natCast]
    intro y _ hy
    rw [show (d.natAbs:ℤ) = -d by omega]
    linear_combination -he y hy
  refine ⟨⟨0,1,0,Nat.zero_le _,by decide,Nat.one_le_two_pow,by simp,?_⟩⟩
  intro y hp hy
  exact (hv ⟨hp,y,hy⟩).elim

def axis (v : Letter) : WordAxis v := Classical.choice (wordAxis_exists v)

def denom (V : Finset Letter) : ℕ := ∏ v ∈ V, (axis v).d

def coeff (V : Finset Letter) (v : Letter) : ℤ :=
  ((denom V / (axis v).d : ℕ):ℤ) * (axis v).c

lemma denom_pos (V : Finset Letter) : 0 < denom V := prod_pos fun v _ ↦ (axis v).hd

lemma scaled_word {V : Finset Letter} {v : Letter} (hv : v ∈ V) (hp : 0<v.1)
    {y : ℕ} (hy : word v.1 y = v.2) :
    (2:ℤ)^v.1 * (denom V*T^[v.1] y+coeff V v) =
      3^(axis v).k * (denom V*y+coeff V v) := by
  let e : ℤ := (denom V / (axis v).d : ℕ)
  have hd : e * (axis v).d = (denom V : ℤ) := by
    unfold e
    exact_mod_cast Nat.div_mul_cancel (show (axis v).d ∣ denom V from
      dvd_prod_of_mem (fun w ↦ (axis w).d) hv)
  have hs (x : ℕ) : (denom V:ℤ)*x+coeff V v = e*((axis v).d*x+(axis v).c) := by
    rw [mul_add,←mul_assoc,hd]
    rfl
  rw [hs,hs,mul_left_comm,mul_left_comm ((3:ℤ)^(axis v).k),(axis v).eqn y hp hy]

end
end CollatzAlphabet
