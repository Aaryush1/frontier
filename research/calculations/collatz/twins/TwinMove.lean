import TwinHold
/-!
# Affine transitions of a pair of genuine trajectories

The two inputs have a prescribed odd-count difference m on arrival.
At the next step this difference stays fixed or changes by one, with
a possible reordering when the two counts were equal.
-/
namespace CollatzVisits.Twins
noncomputable section

def linked (s : S) (x y : ℕ) : Prop := (y:ℤ) = 3^s.1 * x + s.2

def miss (m n x y : ℕ) : ℝ :=
  if T^[n] x = T^[n] y ∧ odds n x = m + odds n y then 0 else 1

variable {s : S} {m n x y : ℕ} {k : ℤ}

lemma linked_parity (h : linked (m,k) x y) :
    (Even y ↔ Even x) ↔ k % 2 = 0 := by
  change (y:ℤ) = 3^m * x + k at h
  have ho := power_odd m
  have : (y:ℤ) % 2 = ((x:ℤ) + k) % 2 := by
    rw [h,Int.add_emod,Int.mul_emod,ho,one_mul,Int.emod_emod,← Int.add_emod]
  rw [Nat.even_iff,Nat.even_iff]
  omega

lemma start_miss (h : linked s x y) : miss s.1 0 x y = live s := by
  obtain ⟨m,k⟩ := s
  simp only [linked] at h
  have h0 : (x = y ∧ (0:ℕ) = m + 0) ↔ (m,k) = ((0,0):S) := by
    by_cases hm : m = 0
    · simp [hm] at h ⊢
      omega
    simp [hm,Ne.symm hm]
  simp only [miss,Function.iterate_zero_apply,odds_zero,h0,live]

lemma peelE (hx : Even x) : 2*(T x:ℤ) = x := by exact_mod_cast peel_even hx
lemma peelO (hx : ¬Even x) : 2*(T x:ℤ) = 3*x + 1 := by exact_mod_cast peel_odd hx

lemma move_left (h : linked s x y) (hx : Even x) (n : ℕ) :
    linked (left s) (T x) (T y) ∧
    miss s.1 (n+1) x y = miss (left s).1 n (T x) (T y) := by
  obtain ⟨m,k⟩ := s
  have hp := linked_parity h
  simp only [linked] at h
  have he := congrArg (fun z : ℤ => 3^m * z) (peelE hx)
  by_cases hk : k % 2 = 0
  · have hy := (hp.mpr hk).mpr hx
    simp only [left,hk,if_true,linked]
    constructor
    · have : 2*(k/2) = k := by omega
      linarith [peelE hy]
    simp [miss,Function.iterate_succ_apply,odds_succ,hx,hy]
  have hy : ¬ Even y := fun hy => hk (hp.mp (iff_of_true hy hx))
  simp only [left,hk,if_false,linked,pow_succ]
  constructor
  · have : 2*((3*k+1)/2) = 3*k+1 := by omega
    linarith [peelO hy]
  simp only [miss,Function.iterate_succ_apply,odds_succ,hx,hy,if_true,if_false]
  split <;> split <;> grind

def flip (s : S) : Prop := s.1 = 0 ∧ s.2 % 2 ≠ 0

instance (s : S) : Decidable (flip s) := by unfold flip; infer_instance

lemma move_right_flip (h : linked s x y) (hx : ¬ Even x) (hf : flip s) (n : ℕ) :
    linked (right s) (T y) (T x) ∧
    miss s.1 (n+1) x y = miss (right s).1 n (T y) (T x) := by
  obtain ⟨m,k⟩ := s
  obtain ⟨hm,hk⟩ : m = 0 ∧ k % 2 ≠ 0 := hf
  subst m
  have hp := linked_parity h
  have hy : Even y := by
    by_contra b
    exact hk (hp.mp (iff_of_false b hx))
  simp only [linked,pow_zero,one_mul] at h
  simp only [right,hk,if_false,if_true,linked,pow_one]
  constructor
  · have : 2*((1-3*k)/2) = 1-3*k := by omega
    linarith [peelO hx,peelE hy]
  simp only [miss,Function.iterate_succ_apply,odds_succ,hx,hy,if_true,if_false]
  split <;> split <;> grind

lemma move_right (h : linked s x y) (hx : ¬ Even x) (hf : ¬ flip s) (n : ℕ) :
    linked (right s) (T x) (T y) ∧
    miss s.1 (n+1) x y = miss (right s).1 n (T x) (T y) := by
  obtain ⟨m,k⟩ := s
  have hp := linked_parity h
  simp only [linked] at h
  by_cases hk : k % 2 = 0
  · have hy : ¬Even y := mt (hp.mpr hk).mp hx
    simp only [right,hk,if_true,linked]
    constructor
    · have ho := power_odd m
      have : 2*((3*k+1-3^m)/2) = 3*k+1-3^m := by omega
      have he := congrArg (fun z : ℤ => 3^m * z) (peelO hx)
      linarith [peelO hy]
    simp only [miss,Function.iterate_succ_apply,odds_succ,hx,hy,if_false]
    split <;> split <;> grind
  have hy : Even y := by
    by_contra b
    exact hk (hp.mp (iff_of_false b hx))
  cases m with
  | zero => exact False.elim (hf ⟨rfl,hk⟩)
  | succ m =>
    simp only [right,hk,if_false,Nat.succ_ne_zero,Nat.succ_sub_one,linked]
    constructor
    · have ho := power_odd m
      have : 2*((k-3^m)/2) = k-3^m := by omega
      have he := congrArg (fun z : ℤ => 3^m * z) (peelO hx)
      rw [pow_succ] at h
      linarith [peelE hy]
    simp only [miss,Function.iterate_succ_apply,odds_succ,hx,hy,if_true,if_false]
    split <;> split <;> grind

end
end CollatzVisits.Twins
