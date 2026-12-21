import ParseGraphApi

/-!
# Least periods of overlapping returns

A return to a width-w factor after at most w/2 steps is an integral
power of the shortest period of that factor. For such short periods a
subtraction argument suffices.
-/

namespace CollatzAlphabet.Rauzy
open scoped Classical
noncomputable section

def IsPeriod (y : ℕ → Bool) (a w p : ℕ) : Prop :=
  ∀ i, i+p < w → y (a+i) = y (a+(i+p))

variable {y : ℕ → Bool} {a w p q : ℕ}

lemma IsPeriod.sub (hp : IsPeriod y a w p) (hq : IsPeriod y a w q)
    (hpq : p ≤ q) (hw : p+q ≤ w) : IsPeriod y a w (q-p) := by
  intro i hi
  by_cases h : i+q < w
  · have hh := hp (i+(q-p)) (by omega)
    rw [show i+(q-p)+p=i+q by omega] at hh
    exact (hq i h).trans hh.symm
  have h₁ := hp (i-p) (by omega)
  have h₂ := hq (i-p) (by omega)
  rw [show i-p+p=i by omega] at h₁
  rw [show i-p+q=i+(q-p) by omega] at h₂
  exact h₁.symm.trans h₂

lemma IsPeriod.repeat (hp : IsPeriod y a w p) (hp' : 0 < p) (i : ℕ) (hi : i < w) :
    y (a+i) = y (a+i%p) := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    rcases lt_or_ge i p with h|h
    · rw [Nat.mod_eq_of_lt h]
    have hh := hp (i-p) (by omega)
    rw [Nat.sub_add_cancel h] at hh
    rw [Nat.mod_eq_sub_mod h]
    exact hh.symm.trans (ih _ (by omega : i-p < i) (by omega))

private lemma exists_period (y : ℕ → Bool) (a w : ℕ) :
    ∃ p : ℕ, 0 < p ∧ IsPeriod y a w p :=
  ⟨w+1, by omega, fun i hi => by omega⟩

def leastPeriod (y : ℕ → Bool) (a w : ℕ) : ℕ :=
  Nat.find (exists_period y a w)

lemma least_spec (y : ℕ → Bool) (a w : ℕ) :
    0 < leastPeriod y a w ∧ IsPeriod y a w (leastPeriod y a w) :=
  Nat.find_spec (exists_period y a w)

lemma least_le (hq : IsPeriod y a w q) (hpos : 0 < q) :
    leastPeriod y a w ≤ q :=
  Nat.find_min' (exists_period y a w) ⟨hpos,hq⟩

lemma least_dvd (hq : IsPeriod y a w q) (hpos : 0 < q) (hw : 2*q ≤ w) :
    leastPeriod y a w ∣ q := by
  obtain ⟨hp,hper⟩ := least_spec y a w
  induction q using Nat.strong_induction_on with
  | h q ih =>
    rcases (least_le hq hpos).eq_or_lt with he|he
    · exact dvd_of_eq he
    have hs := hper.sub hq he.le (by omega)
    have hd := ih _ (by omega : q-leastPeriod y a w < q) hs (by omega) (by omega)
    simpa only [Nat.sub_add_cancel he.le] using dvd_add hd (dvd_refl _)

end
end CollatzAlphabet.Rauzy
