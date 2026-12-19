import FormalConjectures.GreensOpenProblems.«21»

/-!
# An obstruction with positive coefficients for the 2-adic colouring question

The Ramsey pattern and square-zero construction follow the published
counterexample credited to @bufoproover in Open Math Agents PR 185601
(commit e3a4bf6bfe02920959003444001d9f7e89b07a95).
See also Palomar PALOMAR-2026-12-04-000030 for the refutation registered by
wiseguy325. This proof uses the coefficient list (1,1,q-1) for q = 2^d,
so the subset depth estimate follows from positivity and the total sum q+1.
-/

open Green21 Filter Finset

namespace OpenProblemsAttempt

noncomputable abbrev U := (hyperfilter ℕ).toFilter

theorem stabilize {K : ℕ} (g : ℕ → Fin K) : ∃ c, ∀ᶠ n in U, g n = c :=
  (Ultrafilter.eventually_exists_iff (f := hyperfilter ℕ)
    (P := fun c n => g n = c)).mp (Eventually.of_forall fun _n => ⟨_, rfl⟩)

theorem tail (j : ℕ) : ∀ᶠ i in U, j < i :=
  (eventually_gt_atTop j).filter_mono Nat.hyperfilter_le_atTop

/-- Select a pattern simultaneously for an entire family of colourings.
The final coordinate d is chosen only after the low digits b and c. -/
theorem shape {K : ℕ} (f : ℕ → ℕ → ℕ → ℕ → ℕ → Fin K) :
    ∃ a b m c e d, 0 < d ∧ b < c ∧ c < 2^d ∧
      f a b m c d = f a b c e d ∧ f b m c e d = f a b c e d := by
  choose g hg using fun a b c e => stabilize (f a b c e)
  choose h hh using fun a b c => stabilize (g a b c)
  choose j hj using fun a b => stabilize (h a b)
  choose k hk using fun a => stabilize (j a)
  obtain ⟨col,hcol⟩ := stabilize k
  obtain ⟨a,ha⟩ := hcol.exists
  obtain ⟨b,hb,hab⟩ := (hcol.and (hk a)).exists
  obtain ⟨m,habm,hbm⟩ := ((hj a b).and (hk b)).exists
  obtain ⟨c,hbc,habmc,habc,hbmc⟩ :=
    ((tail b).and ((hh a b m).and ((hj a b).and (hj b m)))).exists
  obtain ⟨e,habce,hbmce⟩ := ((hh a b c).and (hh b m c)).exists
  obtain ⟨d,hcd,h₀,h₁,h₂⟩ :=
    ((tail c).and ((hg a b m c).and ((hg b m c e).and (hg a b c e)))).exists
  refine ⟨a,b,m,c,e,d,by omega,hbc,lt_trans hcd Nat.lt_two_pow_self,?_⟩
  rw [h₀, h₁, h₂, habmc, habce, hbmce, habm, habc, hbmc, hab, hbm, ha, hb]
  exact ⟨rfl,rfl⟩

abbrev R (d : ℕ) := ZMod (2^(d+d))

def weight (d : ℕ) : Fin 3 → ℕ := ![1,1,2^d-1]
def row (d : ℕ) (i : Fin 3) : R d := ↑(weight d i)

theorem small_depth {d : ℕ} (hd : 0 < d) :
    maxDepth (r := d+d) (row d) ≤ d := by
  have hq : 1 < (2 : ℕ)^d := Nat.one_lt_two_pow hd.ne'
  have hw : ∀ i, 0 < weight d i := by
    intro i
    fin_cases i <;> simp [weight]
    omega
  have hsum : ∑ i, weight d i = 2^d + 1 := by
    simp [weight, Fin.sum_univ_succ]
    omega
  apply csSup_le'
  rintro j ⟨_,I,hI,hdiv⟩
  let n := ∑ i ∈ I, weight d i
  have hn : 0 < n := Finset.sum_pos (fun i _ => hw i) hI
  have hle : n ≤ 2^d+1 := by
    rw [← hsum]
    exact Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
  have hlt : n < 2^(d+d) := by
    rw [pow_add]
    nlinarith
  have cast_eq : (∑ i ∈ I, row d i) = (n : R d) := by
    simp [n, row, Nat.cast_sum]
  rw [cast_eq, ZMod.val_natCast_of_lt hlt] at hdiv
  by_contra! hj
  have hi : 2^(d+1) ≤ n :=
    (Nat.pow_le_pow_right (by decide) hj).trans (Nat.le_of_dvd hn hdiv)
  rw [pow_succ] at hi
  omega

def pt (d a b c e : ℕ) : R d :=
  (c : R d) - b + ((2^d : ℕ) : R d) * (a - (e : R d))

theorem sum_zero {d : ℕ} (a b m c e : ℕ) :
    ∑ i, row d i * (![pt d a b m c, pt d b m c e, pt d a b c e] i) = 0 := by
  have hq : ((2^d : ℕ) : R d)^2 = 0 := by
    rw [← Nat.cast_pow, ← pow_mul, Nat.mul_two]
    exact ZMod.natCast_self (2^(d+d))
  have hp : 1 ≤ (2:ℕ)^d := Nat.one_le_two_pow
  simp only [Fin.sum_univ_succ, row, weight, Matrix.cons_val_zero, Matrix.cons_val_succ,
    Fin.sum_univ_zero, add_zero, Nat.cast_one, Nat.cast_sub hp, pt]
  linear_combination ((a : R d) - e) * hq

theorem not_divisible {d a b c e : ℕ} (hbc : b < c) (hc : c < 2^d) :
    ¬ 2^d ∣ (pt d a b c e).val := by
  intro hdiv
  let φ : R d →+* ZMod (2^d) :=
    ZMod.castHom (pow_dvd_pow 2 (Nat.le_add_right d d)) _
  have hz : φ (pt d a b c e) = 0 := by
    rw [← ZMod.natCast_zmod_val (pt d a b c e), map_natCast]
    exact (ZMod.natCast_eq_zero_iff ..).mpr hdiv
  rw [pt, map_add, map_sub, map_natCast, map_natCast, map_mul, map_natCast,
    ZMod.natCast_self, zero_mul, add_zero, sub_eq_zero] at hz
  have hv := congrArg ZMod.val hz
  rw [ZMod.val_natCast_of_lt hc, ZMod.val_natCast_of_lt (hbc.trans hc)] at hv
  omega

theorem solution : ¬ (∀ k : ℕ, ∃ K : ℕ, ∀ r : ℕ, 0 < r →
    ∀ a : Fin k → ZMod (2 ^ r), ∃ col : ZMod (2 ^ r) → Fin K,
      ∀ x : Fin k → ZMod (2 ^ r), (∀ i j, col (x i) = col (x j)) →
        ∑ i, a i * x i = 0 → ∀ i, 2 ^ (r - maxDepth a) ∣ (x i).val) := by
  intro hc
  obtain ⟨K,hK⟩ := hc 3
  classical
  have hc' (d : ℕ) : ∃ f : R d → Fin K,
      ∀ x : Fin 3 → R d, 0 < d → (∀ i j, f (x i) = f (x j)) →
        ∑ i, row d i * x i = 0 → ∀ i, 2^((d+d)-maxDepth (r := d+d) (row d)) ∣ (x i).val := by
    by_cases hd : 0 < d
    · obtain ⟨f,hf⟩ := hK (d+d) (by omega) (row d)
      exact ⟨f, fun x _ => hf x⟩
    · obtain ⟨f,-⟩ := hK 2 (by decide) (row 1)
      exact ⟨fun _ => f 0, fun _ ht => (hd ht).elim⟩
  choose f hf using hc'
  obtain ⟨a,b,m,c,e,d,hd,hbc,hlt,ha,hb⟩ :=
    shape (fun a b c e d => f d (pt d a b c e))
  let x : Fin 3 → R d := ![pt d a b m c, pt d b m c e, pt d a b c e]
  have hx (i : Fin 3) : f d (x i) = f d (pt d a b c e) := by
    fin_cases i
    · exact ha
    · exact hb
    · rfl
  have hdiv := hf d x hd (fun i j => (hx i).trans (hx j).symm) (sum_zero (d := d) a b m c e) 2
  have hdep := small_depth hd
  exact not_divisible (a := a) (e := e) hbc hlt ((pow_dvd_pow 2 (by omega)).trans hdiv)

end OpenProblemsAttempt
