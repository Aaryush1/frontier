import SharpBins

/-!
# The binary coding at a landing value
-/
open Finset Real CollatzConjecture
namespace CollatzVisits.Transfer
open CollatzVisits.Twins
noncomputable section


open Filter Topology
open scoped Classical
variable {M X x y z j k d n R : ℕ}

abbrev Parities (k : ℕ) := Fin k → Bool

/-- True represents an odd shortcut departure. The first bit records the landing itself. -/
def coinWord (k y : ℕ) : Parities k := fun i ↦ decide (¬Even (T^[i.val] y))

lemma head_and_tail (k x y : ℕ) :
    coinWord (k+1) x = coinWord (k+1) y ↔ (Even x ↔ Even y) ∧
      coinWord k (T x) = coinWord k (T y) := by
  have h (i : Fin k) (a : ℕ) : coinWord (k+1) a i.succ = coinWord k (T a) i := by
    simp [coinWord,Function.iterate_succ_apply]
  constructor
  · intro e
    refine ⟨?_,funext fun i ↦ by rw [←h,←h,e]⟩
    have he := congrFun e 0
    have hh : Odd x ↔ Odd y := by simpa [coinWord] using he
    rw [Nat.odd_iff,Nat.odd_iff] at hh
    rw [Nat.even_iff,Nat.even_iff]
    omega
  rintro ⟨e,t⟩
  funext i
  refine Fin.cases ?_ (fun a ↦ ?_) i
  · simp [coinWord,e]
  rw [h,h,t]

lemma even_and_shift (k x y : ℕ) :
    (Even x ↔ Even y) ∧ T x ≡ T y [MOD 2^k] ↔ x ≡ y [MOD 2^(k+1)] := by
  have iff2 : T x ≡ T y [MOD 2^k] ↔ 2*T x ≡ 2*T y [MOD 2^(k+1)] := by
    rw [pow_succ',Nat.ModEq.mul_left_cancel_iff' (by decide : 2 ≠ 0)]
  rw [iff2]
  have par (h : x ≡ y [MOD 2^(k+1)]) : Even x ↔ Even y := by
    rw [pow_succ] at h
    have he : x%2 = y%2 := h.of_mul_left _
    rw [Nat.even_iff,Nat.even_iff,he]
  have c : Nat.Coprime (2^(k+1)) 3 := Nat.Coprime.pow_left _ (by decide)
  constructor
  · rintro ⟨p,h⟩
    by_cases e : Even x
    · rwa [peel_even e,peel_even (p.mp e)] at h
    rw [peel_odd e,peel_odd (mt p.mpr e)] at h
    exact Nat.ModEq.cancel_left_of_coprime c (Nat.ModEq.add_right_cancel' 1 h)
  intro h
  refine ⟨par h,?_⟩
  by_cases e : Even x
  · rwa [peel_even e,peel_even ((par h).mp e)]
  rw [peel_odd e,peel_odd (mt (par h).mpr e)]
  exact (h.mul_left 3).add_right _

lemma coinWord_eq (k x y : ℕ) : coinWord k x = coinWord k y ↔ x ≡ y [MOD 2^k] := by
  induction k generalizing x y with
  | zero =>
    exact iff_of_true (funext (fun i ↦ Fin.elim0 i)) (by simp [Nat.ModEq,Nat.mod_one])
  | succ k ih => rw [head_and_tail,ih,even_and_shift]

lemma coin_reduced (k x : ℕ) : coinWord k (x%2^k) = coinWord k x :=
  (coinWord_eq ..).mpr (Nat.mod_mod _ _)

lemma coin_injective (k : ℕ) : Set.InjOn (coinWord k) (range (2^k)) :=
  fun _ hi _ hj he ↦ ((coinWord_eq ..).mp he).eq_of_lt_of_lt (mem_range.mp hi) (mem_range.mp hj)

def wordsEquiv (k : ℕ) : Fin (2^k) ≃ Parities k :=
  Equiv.ofBijective (fun i ↦ coinWord k i.val) (by
    apply (Fintype.bijective_iff_injective_and_card _).mpr
    exact ⟨fun i j he ↦ Fin.ext (coin_injective k (mem_range.mpr i.isLt) (mem_range.mpr j.isLt) he),
      by simp [Parities]⟩)

def indexOfWord (k : ℕ) (w : Parities k) : ℕ := ((wordsEquiv k).symm w).val

lemma index_of_coin (k y : ℕ) : indexOfWord k (coinWord k y) = y%2^k := by
  let i : Fin (2^k) := ⟨y%2^k,Nat.mod_lt _ (by positivity)⟩
  have he : wordsEquiv k i = coinWord k y := coin_reduced k y
  rw [←he,indexOfWord,Equiv.symm_apply_apply]

def wordCount (k : ℕ) (P : Parities k → Prop) := #(univ.filter P)

lemma word_count (k : ℕ) (P : Parities k → Prop) :
    wordCount k P = ruleCount (2^k) (fun r ↦ P (coinWord k r)) := by
  have h : (range (2^k)).image (coinWord k) = univ :=
    eq_of_subset_of_card_le (subset_univ _) (by
      rw [card_image_of_injOn (coin_injective k)]
      simp [Parities])
  unfold wordCount ruleCount
  rw [←h,filter_image,card_image_of_injOn ((coin_injective k).mono (filter_subset _ _))]


end
end CollatzVisits.Transfer
