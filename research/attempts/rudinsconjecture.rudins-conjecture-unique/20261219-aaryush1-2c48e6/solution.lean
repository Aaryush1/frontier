import FormalConjectures.Wikipedia.RudinsConjecture

/-!
At length seven the progression 8n+1 has four squares. No admissible
progression of step 24 can have more, since the square roots inject into
the four reduced residue classes modulo 12. Thus either 8n+1 is maximal
or every maximizer has step different from 24.
-/

open RudinsConjecture
open Filter Asymptotics Real

namespace OpenProblemsAttempt

lemma finite_hits (q a : ℕ) :
    {n : ℕ | n < 7 ∧ IsSquare (q * n + a)}.Finite :=
  (Set.finite_Iio 7).subset (fun _ h => h.1)

lemma step_eight : 4 ≤ Q 7 8 1 := by
  have h : (↑({0, 1, 3, 6} : Finset ℕ) : Set ℕ) ⊆
      {n : ℕ | n < 7 ∧ IsSquare (8 * n + 1)} := by
    intro n hn
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hn
    rcases hn with rfl | rfl | rfl | rfl
    · exact ⟨by decide, 1, rfl⟩
    · exact ⟨by decide, 3, rfl⟩
    · exact ⟨by decide, 5, rfl⟩
    · exact ⟨by decide, 7, rfl⟩
  have hc := Set.ncard_le_ncard h (finite_hits 8 1)
  rw [Set.ncard_coe_finset] at hc
  exact hc

lemma step_twentyfour (a : ℕ) (ha : IsNontrivial 24 a) : Q 7 24 a ≤ 4 := by
  have ha1 := ha.2.1
  have ha2 : ¬ 2 ∣ a :=
    Nat.prime_two.coprime_iff_not_dvd.mp (ha.2.2.1.of_dvd_left (by decide : 2 ∣ 24))
  have ha3 : ¬ 3 ∣ a :=
    Nat.prime_three.coprime_iff_not_dvd.mp (ha.2.2.1.of_dvd_left (by decide : 3 ∣ 24))
  let U := ({1, 5, 7, 11} : Finset ℕ)
  have hu : (U : Set ℕ).ncard = 4 := by rw [Set.ncard_coe_finset]; decide
  rw [← hu]
  refine Set.ncard_le_ncard_of_injOn (fun i => Nat.sqrt (24 * i + a) % 12) ?_ ?_ U.finite_toSet
  · rintro i ⟨_, r, hr⟩
    rw [hr, Nat.sqrt_eq]
    have h2 : ¬ 2 ∣ r := fun h => by
      have : 2 ∣ r * r := dvd_mul_of_dvd_left h _
      omega
    have h3 : ¬ 3 ∣ r := fun h => by
      have : 3 ∣ r * r := dvd_mul_of_dvd_left h _
      omega
    simp only [U, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton]
    omega
  · rintro i ⟨hi, r, hr⟩ j ⟨hj, s, hs⟩ he
    dsimp only at he
    rw [hr, hs, Nat.sqrt_eq, Nat.sqrt_eq] at he
    have hr0 : 0 < r := by nlinarith
    have hs0 : 0 < s := by nlinarith
    have h₁ : r < s + 12 := by
      by_contra! h
      nlinarith [Nat.mul_self_le_mul_self h]
    have h₂ : s < r + 12 := by
      by_contra! h
      nlinarith [Nat.mul_self_le_mul_self h]
    have h : r = s := by omega
    subst r
    omega

theorem solution : ¬ (∀ (N : ℕ) (hN : 6 ≤ N) (q a : ℕ)
    (hqa : IsNontrivial q a) (hmax : Q N q a = Qmax N), q = 24) := by
  intro unique
  let S := {m : ℕ | ∃ q a : ℕ, IsNontrivial q a ∧ Q 7 q a = m}
  have h81 : IsNontrivial 8 1 := by unfold IsNontrivial; decide
  have hmem : Q 7 8 1 ∈ S := ⟨8, 1, h81, rfl⟩
  have hb : BddAbove S := by
    refine ⟨7, ?_⟩
    rintro m ⟨q, a, _, rfl⟩
    have hu : {n : ℕ | n < 7 ∧ IsSquare (q * n + a)} ⊆
        (↑(Finset.range 7) : Set ℕ) := fun n h => Finset.mem_range.mpr h.1
    simpa only [Set.ncard_coe_finset, Finset.card_range] using
      Set.ncard_le_ncard hu (Finset.range 7).finite_toSet
  obtain ⟨q, a, hqa, hq⟩ := Nat.sSup_mem (show S.Nonempty from ⟨_, hmem⟩) hb
  have hq24 := unique 7 (by decide) q a hqa hq
  subst q
  have h8 : Q 7 8 1 = Qmax 7 :=
    le_antisymm (le_csSup hb hmem) (by
      rw [← show Q 7 24 a = Qmax 7 from hq]
      exact (step_twentyfour a hqa).trans step_eight)
  exact (by decide : (8 : ℕ) ≠ 24) (unique 7 (by decide) 8 1 h81 h8)

end OpenProblemsAttempt
