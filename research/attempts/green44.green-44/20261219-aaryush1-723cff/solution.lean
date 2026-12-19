import FormalConjectures.GreensOpenProblems.«44»

/-!
# A finite counterexample to Green 44

The common initial segment survives because all chosen primes exceed twice its size.
This directly refutes the universal statement in the pinned file.
Price's related construction for Erdős 1202 is noted in
[Formal Conjectures issue 6702](https://github.com/google-deepmind/formal-conjectures/issues/6702)
and in [the problem bibliography](https://www.erdosproblems.com/1202).
-/

open Green44
open scoped Nat

namespace OpenProblemsAttempt

/- Deleting the upper half of each modulus preserves a common initial segment.
We only need 1000 primes in [40000,56384), well below 198000^(9/10).
Coprimality to 240! suffices because the whole interval lies below 240². -/
def eligible (x : ℕ) := Nat.gcd x (Nat.factorial 240) = 1

instance (x : ℕ) : Decidable (eligible x) := by unfold eligible; infer_instance

/-- Count eligible numbers by splitting a power-of-two interval in half. -/
noncomputable def tally : ℕ → ℕ → ℕ
  | 0, a => if eligible a then 1 else 0
  | k+1, a => tally k a + tally k (a + 2^k)

theorem tally_eq (k a : ℕ) :
    tally k a = ((Finset.Ico a (a + 2^k)).filter eligible).card := by
  induction k generalizing a with
  | zero => simp [tally, Finset.filter_singleton]; split <;> simp_all
  | succ k ih =>
    have h₁ : a ≤ a + 2^k := Nat.le_add_right _ _
    have h₂ : a + 2^k ≤ a + 2^k + 2^k := Nat.le_add_right _ _
    rw [tally, ih, ih, show a + 2^(k+1) = a + 2^k + 2^k by ring,
      ← Finset.Ico_union_Ico_eq_Ico h₁ h₂, Finset.filter_union,
      Finset.card_union_of_disjoint]
    exact (Finset.Ico_disjoint_Ico_consecutive _ _ _).mono
      (Finset.filter_subset _ _) (Finset.filter_subset _ _)

set_option maxHeartbeats 0 in
theorem enough : 1000 ≤ tally 14 40000 := by decide +kernel

theorem prime_list :
    ∃ p : Fin 1000 → ℕ, StrictMono p ∧
      ∀ i, (p i).Prime ∧ 40000 ≤ p i ∧ p i < 56384 := by
  let S := (Finset.Ico 40000 (40000 + 2^14)).filter eligible
  have hs : 1000 ≤ S.card := by rw [← tally_eq]; exact enough
  refine ⟨S.orderEmbOfCardLe hs, (S.orderEmbOfCardLe hs).strictMono, ?_⟩
  intro i
  have h := S.orderEmbOfCardLe_mem hs i
  generalize S.orderEmbOfCardLe hs i = x at h ⊢
  obtain ⟨hx, hg⟩ := Finset.mem_filter.mp h
  obtain ⟨hl, hu⟩ := Finset.mem_Ico.mp hx
  change x < 56384 at hu
  refine ⟨Nat.prime_def_le_sqrt.mpr ⟨by omega, ?_⟩, hl, hu⟩
  intro m hm hmx hd
  have hsq : x.sqrt < 240 := Nat.sqrt_lt.mpr (by omega)
  have hdiv := Nat.dvd_gcd hd (Nat.dvd_factorial (by omega) (show m ≤ 240 by omega))
  rw [show Nat.gcd x (Nat.factorial 240) = 1 from hg] at hdiv
  have := Nat.eq_one_of_dvd_one hdiv
  omega

def removed (p : ℕ) : Finset (ZMod p) :=
  (Finset.Ico (p - p / 2) p).image (fun x : ℕ ↦ (x : ZMod p))

theorem removed_card (p : ℕ) : (removed p).card = p / 2 := by
  unfold removed
  rw [Finset.card_image_of_injOn, Nat.card_Ico]
  · omega
  intro a ha b hb he
  have h := congrArg ZMod.val he
  rw [ZMod.val_natCast_of_lt (Finset.mem_Ico.mp ha).2,
      ZMod.val_natCast_of_lt (Finset.mem_Ico.mp hb).2] at h
  exact h

theorem survive {x p : ℕ} (hx : x ≤ 19900) (hp : 40000 ≤ p) :
    (x : ZMod p) ∉ removed p := by
  intro hm
  obtain ⟨y, hy, he⟩ := Finset.mem_image.mp hm
  obtain ⟨hl, hu⟩ := Finset.mem_Ico.mp hy
  have h := congrArg ZMod.val he
  rw [ZMod.val_natCast_of_lt hu,
      ZMod.val_natCast_of_lt (show x < p by omega)] at h
  omega

theorem solution : ¬ (∀ (N : ℕ) (p : Fin 1000 → ℕ) (A : (i : Fin 1000) → Finset (ZMod (p i))),
      let remaining := (Finset.Icc 1 N).filter (fun x => ∀ i, (x : ZMod (p i)) ∉ A i)
      (∀ i, (p i).Prime) →
      StrictMono p →
      (p 999) ^ 10 < N ^ 9 →
      (∀ i, (A i).card = (p i) / 2) →
      10 * remaining.card ≤ N) := by
  intro h
  obtain ⟨p, hmono, hp⟩ := prime_list
  have hpow : (p 999)^10 < (198000 : ℕ)^9 :=
    lt_of_le_of_lt (Nat.pow_le_pow_left (hp 999).2.2.le 10) (by decide)
  have hub := h 198000 p (fun i => removed (p i)) (fun i => (hp i).1) hmono hpow
    (fun i => removed_card (p i))
  let R := (Finset.Icc 1 198000).filter fun x => ∀ i, (x : ZMod (p i)) ∉ removed (p i)
  change 10 * R.card ≤ 198000 at hub
  have hsub : Finset.Icc 1 19900 ⊆ R := by
    intro x hx
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h1, by omega⟩,
      fun i => survive h2 (hp i).2.1⟩
  have hcard := Finset.card_le_card hsub
  rw [Nat.card_Icc] at hcard
  omega

end OpenProblemsAttempt
