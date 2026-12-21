import JointGrid

/-!
# A short representative of each residue pair near a rational slope
-/
open Finset Real CollatzConjecture
namespace CollatzVisits.Clocks
open CollatzVisits.Twins CollatzVisits.Transfer
noncomputable section

/-- Adjust a displacement in its congruence class. Bézout controls its
    determinant, then a translation parallel to (p,q) controls its size. -/
lemma int_box {p q m : ℤ} (hm : 0 < m) (hp : 4 ≤ q) (hl : q ≤ p) (hh : p ≤ 2*q)
    {u v : ℤ} (h : p*u+q*v = 1) (a b : ℤ) :
    ∃ A B : ℤ, 0 ≤ A ∧ A ≤ 4*m*q ∧ 0 ≤ B ∧ B ≤ 2*m*q ∧
      3*m ≤ p*B-q*A ∧ p*B-q*A < 4*m ∧
      (∃ j : ℤ, A = a + j*m) ∧ (∃ j : ℤ, B = b + j*m) := by
  let d := p*b-q*a
  let k := 3-d/m
  let w := b+u*k*m
  let t := 1 - w/(m*q)
  let A := a + (-v*k+t*p)*m
  let B := b + (u*k+t*q)*m
  have hq : 0 < q := by omega
  have hmq := mul_pos hm hq
  have he : p*B-q*A = d%m+3*m := by
    calc
      _ = d + (p*u+q*v)*k*m := by dsimp [A,B,d]; ring
      _ = _ := by rw [h,Int.emod_def]; dsimp [k]; ring
  have hB : B = m*q + w%(m*q) := by
    rw [Int.emod_def];dsimp [B,t,w];ring
  have hd0 := Int.emod_nonneg d hm.ne'
  have hd1 := Int.emod_lt_of_pos d hm
  have hw0 := Int.emod_nonneg w hmq.ne'
  have hw1 := Int.emod_lt_of_pos w hmq
  have hb : m*q ≤ B ∧ B ≤ 2*m*q := by rw [hB];constructor <;> linarith
  have hb' : 0 < B := hmq.trans_le hb.1
  have ha : 0 ≤ A := by
    apply nonneg_of_mul_nonneg_right _ hq
    have hp4 : 4 ≤ p := le_trans hp hl
    have hdp := mul_le_mul_of_nonneg_right hp4 hb'.le
    have hbm : m ≤ B := le_trans (le_mul_of_one_le_right hm.le (by omega)) hb.1
    linarith
  have ha' : A ≤ 4*m*q := by
    apply le_of_mul_le_mul_left _ hq
    have hn := mul_le_mul hh hb.2 hb'.le (by omega)
    linarith
  exact ⟨A,B,ha,ha',hb'.le,hb.2,by omega,by omega,⟨_,rfl⟩,⟨_,rfl⟩⟩

variable {G : Type*} [AddCommGroup G] {p q m : ℕ} {u v : G}

lemma period {a b : ℕ} (hu : m • u = 0) (h : ∃ j : ℤ, (a:ℤ) = b + j*m) :
    a • u = b • u := by
  obtain ⟨j,hj⟩ := h
  have h' : (a:ℤ) • u = (b:ℤ) • u := by
    rw [hj,add_smul,mul_smul]
    simp [hu]
  simpa using h'

lemma tag_box (hs : Spans u v) (hu : m • u = 0) (hv : m • v = 0)
    (hm : 0 < m) (hq : 4 ≤ q) (hl : q ≤ p) (hh : p ≤ 2*q) (hc : p.Coprime q) (z : G) :
    ∃ a b, a ≤ 4*m*q ∧ b ≤ 2*m*q ∧ tag u v a b = z ∧
      3*(m:ℝ) ≤ p*(b:ℝ)-q*(a:ℝ) ∧ p*(b:ℝ)-q*(a:ℝ) < 4*(m:ℝ) := by
  obtain ⟨s,t,rfl⟩ := hs z
  have h := (Nat.gcd_eq_gcd_ab p q).symm
  rw [hc.gcd_eq_one,Nat.cast_one] at h
  obtain ⟨A,B,hA,ha,hB,hb,hlo,hhi,ea,eb⟩ :=
    int_box (by exact_mod_cast hm : 0 < (m:ℤ)) (by exact_mod_cast hq)
      (by exact_mod_cast hl) (by exact_mod_cast hh) h s t
  have ax : (↑A.toNat:ℤ) = A := Int.toNat_of_nonneg hA
  have bx : (↑B.toNat:ℤ) = B := Int.toNat_of_nonneg hB
  refine ⟨A.toNat,B.toNat,?_,?_,?_,?_,?_⟩
  · rw [←ax] at ha
    exact_mod_cast ha
  · rw [←bx] at hb
    exact_mod_cast hb
  · rw [←ax] at ea
    rw [←bx] at eb
    rw [tag,period hu ea,period hv eb,tag]
  · have r : 3*(m:ℝ) ≤ p*(B:ℝ)-q*(A:ℝ) := by exact_mod_cast hlo
    rw [←ax,←bx] at r
    exact_mod_cast r
  · have r : p*(B:ℝ)-q*(A:ℝ) < 4*(m:ℝ) := by exact_mod_cast hhi
    rw [←ax,←bx] at r
    exact_mod_cast r

end
end CollatzVisits.Clocks

#print axioms CollatzVisits.Clocks.tag_box
