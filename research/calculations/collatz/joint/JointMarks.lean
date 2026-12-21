import JointBlock

/-!
# Joint clocks at a first landing
-/
open Finset Real CollatzConjecture
namespace CollatzVisits.Clocks
open CollatzVisits.Twins CollatzVisits.Transfer
noncomputable section

open scoped Classical

/-- Carry the landing, shortcut clock and number of odd departures.
    The unrecorded outcome means that no entry occurs. -/
abbrev Stamp := Option (ℕ × ℕ × ℕ)

def stamp (M x : ℕ) : Stamp :=
  if h : ∃ n, T^[n] x ≤ M then some (T^[Nat.find h] x, Nat.find h, odds (Nat.find h) x)
  else none

def shift (a b : ℕ) (v : Stamp) : Stamp :=
  v.map (fun p ↦ (p.1, a + p.2.1, b + p.2.2))

variable {M x y t q : ℕ}

lemma zero_shift (v : Stamp) : shift 0 0 v = v := by
  cases v <;> simp [shift]

lemma compose_shift (a b c d : ℕ) (v : Stamp) :
    shift a b (shift c d v) = shift (a+c) (b+d) v := by
  cases v <;> simp [shift,add_assoc]

lemma stamp_none : stamp M x = none ↔ ∀ n, M < T^[n] x := by
  simp [stamp]

lemma stamp_some :
    stamp M x = some (y,t,q) ↔
    T^[t] x = y ∧ y ≤ M ∧ (∀ j < t, M < T^[j] x) ∧ odds t x = q := by
  constructor
  · unfold stamp
    split
    next h =>
      intro eq
      rcases Prod.mk.inj (Option.some.inj eq) with ⟨rfl,h'⟩
      rcases Prod.mk.inj h' with ⟨rfl,rfl⟩
      exact ⟨rfl,Nat.find_spec h,fun j hj ↦ lt_of_not_ge (Nat.find_min h hj),rfl⟩
    simp
  rintro ⟨rfl,ht,hq,rfl⟩
  have h : ∃ n, T^[n] x ≤ M := ⟨_,ht⟩
  have hf : Nat.find h = t := le_antisymm (Nat.find_min' h ht)
    (le_of_not_gt fun he ↦ (hq _ he).not_ge (Nat.find_spec h))
  rw [stamp,dif_pos h,hf]

lemma stamp_step (h : M < x) :
    stamp M x = shift 1 (if Even x then 0 else 1) (stamp M (T x)) := by
  cases e : stamp M (T x) with
  | none =>
    apply stamp_none.mpr
    rintro (_|n)
    · exact h
    · exact stamp_none.mp e n
  | some p =>
    obtain ⟨z,k,r⟩ := p
    obtain ⟨hz,hk,he,hr⟩ := stamp_some.mp e
    change stamp M x = some (z,1+k,(if Even x then 0 else 1)+r)
    rw [add_comm 1,stamp_some,Function.iterate_succ_apply,odds_succ,hr,add_comm r]
    refine ⟨hz,hk,?_,rfl⟩
    rintro (_|n) hn
    · exact h
    exact he n (by omega)

lemma stamp_long (h : 2^t*M < x) :
    stamp M x = shift t (odds t x) (stamp M (T^[t] x)) := by
  induction t generalizing x with
  | zero => simp [zero_shift]
  | succ t ih =>
    have hm : M ≤ 2^(t+1)*M := Nat.le_mul_of_pos_left _ (by positivity)
    have hk : x ≤ 2 * T x := by
      by_cases e : Even x
      · exact (peel_even e).symm.le
      have := peel_odd e
      omega
    have ht : 2^t*M < T x := by rw [pow_succ',mul_assoc] at h; omega
    rw [stamp_step (hm.trans_lt h),ih ht,compose_shift,Function.iterate_succ_apply,
      odds_succ,add_comm 1,add_comm (odds t (T x))]

lemma stamp_pair (M a b : ℕ) (g : Stamp → ℝ) (hg : ∀ v, 0 ≤ g v ∧ g v ≤ 1) :
    Compare M a b (g ∘ stamp M) (g ∘ shift a b ∘ stamp M) := by
  refine ⟨⟨fun _ ↦ (hg _).1,fun _ ↦ (hg _).2⟩,⟨fun _ ↦ (hg _).1,fun _ ↦ (hg _).2⟩,?_⟩
  intro n x y hx hy hxy hq
  simp only [Function.comp_apply]
  rw [stamp_long hx,stamp_long hy,hxy,hq,compose_shift]

end
end CollatzVisits.Clocks

#print axioms CollatzVisits.Clocks.stamp_some
#print axioms CollatzVisits.Clocks.stamp_pair
