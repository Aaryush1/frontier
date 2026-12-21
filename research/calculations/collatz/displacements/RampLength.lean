import RampLimit
import RampOrbit
/-!
# A length on affine pairs

Apply the ordinary triangle inequality to the three odd-count records
along any three compatible odd-slope progressions. In particular the
restriction to translations gives a translation-invariant metric on
the integers.
-/
open Finset Real
namespace CollatzVisits.Twins
noncomputable section

def tau (k : ℤ) := heightLimit (0,k)

lemma height_triangle (n : ℕ) {u v w : ℕ → ℕ}
    (hu : line u) (hv : line v) (hw : line w) {m p : ℕ} {k l : ℤ}
    (h : ∀ i, linked (m,k) (u i) (v i)) (h' : ∀ i, linked (p,l) (v i) (w i)) :
    run n height (m+p,3^p*k+l) ≤ run n height (m,k) + run n height (p,l) ∧
    run n height (p,l) ≤ run n height (m,k) + run n height (m+p,3^p*k+l) := by
  have hz (i : ℕ) : linked (m+p,3^p*k+l) (u i) (w i) := by
    have hx := h i
    have hy := h' i
    simp only [linked] at hx hy ⊢
    rw [hy,hx,pow_add]
    ring
  have hd (i : ℕ) : (odds n (u i):ℝ)-((m+p:ℕ):ℝ)-odds n (w i) =
      ((odds n (u i):ℝ)-m-odds n (v i))+((odds n (v i):ℝ)-p-odds n (w i)) := by
    push_cast
    ring
  constructor
  · apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < 2^n)
    rw [mul_add,← exact_height n _ _ _ hu hw hz,← exact_height n _ _ _ hu hv h,
      ← exact_height n _ _ _ hv hw h',heightSum,heightSum,heightSum,← sum_add_distrib]
    apply sum_le_sum
    intro i _
    simp only [delta,hd]
    exact abs_add_le _ _
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < 2^n)
  rw [mul_add,← exact_height n _ _ _ hv hw h',← exact_height n _ _ _ hu hv h,
    ← exact_height n _ _ _ hu hw hz,heightSum,heightSum,heightSum,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  simp only [delta,hd]
  generalize ((odds n (u i):ℝ)-m-odds n (v i)) = a
  generalize ((odds n (v i):ℝ)-p-odds n (w i)) = b
  simpa [abs_neg] using abs_add_le (-a) (a+b)

lemma affine_triangle (m p : ℕ) (k l : ℤ) :
    heightLimit (m+p,3^p*k+l) ≤ heightLimit (m,k) + heightLimit (p,l) ∧
    heightLimit (p,l) ≤ heightLimit (m,k) + heightLimit (m+p,3^p*k+l) := by
  let a := k.natAbs+l.natAbs
  let b := ((3:ℤ)^m*a+k).toNat
  let c := ((3:ℤ)^p*b+l).toNat
  let u (i : ℕ) := i+a
  let v (i : ℕ) := 3^m*i+b
  let w (i : ℕ) := 3^p*3^m*i+c
  have hb : (b:ℤ) = (3:ℤ)^m*a+k := by
    have h := le_mul_of_one_le_left (Int.natCast_nonneg a) (one_le_pow₀ (by decide : (1:ℤ) ≤ 3)
      (n:=m))
    unfold b a at *
    omega
  have hc : (c:ℤ) = (3:ℤ)^p*b+l := by
    have h1 := le_mul_of_one_le_left (Int.natCast_nonneg a) (one_le_pow₀ (by decide : (1:ℤ) ≤ 3)
      (n:=m))
    have h2 := le_mul_of_one_le_left (Int.natCast_nonneg b) (one_le_pow₀ (by decide : (1:ℤ) ≤ 3)
      (n:=p))
    unfold c a at *
    omega
  have hu : line u := ⟨1,a,by decide,fun i => by simp [u]⟩
  have ho : Odd (3:ℕ) := by decide
  have hv : line v := ⟨3^m,b,ho.pow,fun _ => rfl⟩
  have hw : line w := ⟨3^p*3^m,c,ho.pow.mul ho.pow,fun _ => rfl⟩
  have hx (i : ℕ) : linked (m,k) (u i) (v i) := by
    simp only [linked,u,v]
    push_cast
    rw [hb]
    ring
  have hy (i : ℕ) : linked (p,l) (v i) (w i) := by
    simp only [linked,v,w]
    push_cast
    rw [hc]
    ring
  constructor
  · exact ciSup_le (fun n => (height_triangle n hu hv hw hx hy).1.trans
      (add_le_add (le_limit _ _) (le_limit _ _)))
  exact ciSup_le (fun n => (height_triangle n hu hv hw hx hy).2.trans
    (add_le_add (le_limit _ _) (le_limit _ _)))

@[simp] lemma tau_zero : tau 0 = 0 := limit_absorbed

lemma tau_nonzero {k : ℤ} (h : k ≠ 0) : 1 ≤ tau k := limit_unit (by simp [h])

lemma tau_add (k l : ℤ) : tau (k+l) ≤ tau k + tau l := by
  simpa only [tau,pow_zero,one_mul,zero_add] using (affine_triangle 0 0 k l).1

lemma tau_neg (k : ℤ) : tau (-k) = tau k := by
  apply le_antisymm
  · simpa [tau] using (affine_triangle 0 0 k (-k)).2
  simpa [tau] using (affine_triangle 0 0 (-k) k).2

lemma tau_double (k : ℤ) : tau (2*k) = (tau k + tau (3*k))/2 := by
  have h := limit_harmonic (0,2*k)
  rw [show 2*k=2^(0+1)*k by norm_num,(pause 0 k).1,(pause 0 k).2] at h
  simpa [tau,mul_comm] using h

end
end CollatzVisits.Twins
