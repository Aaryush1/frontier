import WindowWarm
/-!
# A whole range of initial odd counts survives the first m steps

Each branch leaves a choice of even or odd input in every label
progression of length at least two and odd step. Iterating through m
binary digits leaves a representative of every height from zero to m.
-/
open Finset Real
namespace CollatzVisits.Windows
noncomputable section

def band (t j : ℕ) (B : Family) : Prop :=
  ∃ a d : ℕ, Odd d ∧ ∀ i < 2^t, (j,a+d*i) ∈ B

def wide (t m : ℕ) (B : Family) : Prop := ∀ j ≤ m, band t j B

variable {B : Family} {m n t j H : ℕ}

lemma choose_digit (c : ℕ) {d : ℕ} (hd : Odd d) {e : ℕ} (he : e ≤ 1) :
    ∃ l < 2, oddBit (c+d*l) = e := by
  have hh : oddBit (c+d*0) + oddBit (c+d*1) = 1 := by
    rw [Nat.odd_iff] at hd
    simp only [oddBit,Nat.even_iff,mul_zero,mul_one,add_zero]
    split <;> split <;> omega
  by_cases h : oddBit (c+d*0) = e
  · exact ⟨0,by decide,h⟩
  exact ⟨1,by decide,by omega⟩

lemma band.next (h : band (t+1) j B) (b : ℕ) {e : ℕ} (he : e ≤ 1) :
    band t (j+e) (advance b B) := by
  obtain ⟨a,d,hd,h⟩ := h
  obtain ⟨l,hl,he⟩ := choose_digit (3^j*b+a) hd he
  let c := 3^j*b+a+d*l
  refine ⟨T c,3^e*d,Odd.mul ((show Odd (3:ℕ) by decide).pow) hd,?_⟩
  intro i hi
  have hj : 2*i+l < 2^(t+1) := by rw [pow_succ];omega
  have hx : value b (j,a+d*(2*i+l)) = 2*(d*i) + c := by
    unfold value c
    dsimp only
    ring
  have ho : oddBit (value b (j,a+d*(2*i+l))) = e := by
    rw [hx]
    simpa only [oddBit,double_even] using (show oddBit c = e from he)
  refine mem_image.mpr ⟨_,h _ hj,?_⟩
  rw [child,ho,hx,double_step,show oddBit c = e from he]
  simp only [mul_assoc,add_comm]

lemma wide.next (h : wide (t+1) m B) (b : ℕ) : wide t (m+1) (advance b B) := by
  intro j hj
  rcases Nat.eq_zero_or_pos j with rfl | hj'
  · exact (h 0 (Nat.zero_le _)).next b (show 0 ≤ 1 by decide)
  simpa only [Nat.sub_add_cancel hj'] using (h (j-1) (by omega)).next b (le_refl 1)

lemma wide_window (hh : 2^m ≤ H) : wide m 0 (window H) := by
  intro j hj
  refine ⟨0,1,by decide,fun i hi => mem_window.mpr ⟨by simp [Nat.eq_zero_of_le_zero hj],?_⟩⟩
  simpa using (lt_of_lt_of_le hi hh)

lemma wide.point (h : wide 0 m B) (j : ℕ) (hj : j ≤ m) :
    ∃ p ∈ B, p.1 = j := by
  obtain ⟨a,d,_,ha⟩ := h j hj
  exact ⟨_,ha 0 (by decide),rfl⟩

lemma wide.propagate {F : Family → ℝ} {c : ℝ} (hw : wide t j B)
    (h : ∀ D, wide 0 (j+t) D → c ≤ batch n F D) :
    c ≤ batch (t+n) F B := by
  induction t generalizing j B with
  | zero => simpa using h B hw
  | succ t ih =>
    have hh : ∀ D, wide 0 (j+1+t) D → c ≤ batch n F D := by
      rw [show j+1+t=j+(t+1) by omega]
      exact h
    rw [Nat.succ_add,batch_succ]
    linarith [ih (hw.next 0) hh,ih (hw.next 1) hh]

lemma window.propagate {F : Family → ℝ} {c : ℝ} (hh : 2^m ≤ H)
    (h : ∀ D, wide 0 m D → c ≤ batch n F D) :
    c ≤ batch (m+n) F (window H) :=
  (wide_window hh).propagate (by simpa using h)

end
end CollatzVisits.Windows
