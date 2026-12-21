import PassageRetain
/-!
# Two opposite parity words in every consecutive dyadic window

Select the start divisible by 2^m and the start congruent to −1.
After m turns their heights are 0 and m. Conditional on a fixed
position r, the two outputs form odd progressions in the block number.
-/
open Finset Real
namespace CollatzVisits.Passage
noncomputable section

def offset (r : ℕ) := if r = 0 then 0 else 1

def leftLine (r q : ℕ) := q + offset r

def rightLine (m q : ℕ) := 3^m * q + (3^m-1)

def signal (m k d x : ℕ) :=
  live (stopped k d (leftLine (x%2^m) (x/2^m)) (rightLine m (x/2^m)))

def lead (m k B x : ℕ) : Prop := ∃ u ∈ Ico x (x+2^m), ∃ v ∈ Ico x (x+2^m),
  ∀ j, m ≤ j → j ≤ m+k → odds j u+B < odds j v

variable {m a x r d k B : ℕ}

lemma left_line (r : ℕ) : Twins.line (leftLine r) :=
  ⟨1,offset r,by decide,by intro i;simp [leftLine]⟩

lemma right_line (m : ℕ) : Twins.line (rightLine m) :=
  ⟨3^m,3^m-1,(by decide : Odd (3:ℕ)).pow,fun _ => rfl⟩

lemma signal_digits (hr : r < 2^m) (q k d : ℕ) :
    signal m k d (2^m*q+r) = live (stopped k d (leftLine r q) (rightLine m q)) := by
  have hp : 0 < 2^m := by positivity
  rw [signal,add_comm,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hr,
      Nat.add_mul_div_left _ _ hp,Nat.div_eq_of_lt hr,zero_add]

lemma all_even (m a : ℕ) : odds m (2^m*a) = 0 ∧ T^[m] (2^m*a) = a := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h : Even (2*(2^m*a)) := ⟨2^m*a,by omega⟩
    have e : T (2*(2^m*a)) = 2^m*a := by have := peel_even h;omega
    rw [pow_succ',mul_assoc,odds_succ,if_pos h,add_zero,
        Function.iterate_succ_apply,e]
    exact ih

lemma all_odd (h : x+1=2^m*a) : odds m x = m ∧ T^[m] x + 1 = 3^m*a := by
  induction m generalizing x a with
  | zero => simpa using h
  | succ m ih =>
    rw [pow_succ',mul_assoc] at h
    have ho : ¬Even x := by rw [Nat.even_iff];omega
    have e : T x+1 = 2^m*(3*a) := by
      rw [mul_left_comm]
      have := peel_odd ho
      omega
    obtain ⟨h₁,h₂⟩ := ih e
    rw [odds_succ,if_neg ho,h₁,Function.iterate_succ_apply,h₂,pow_succ,mul_assoc]
    exact ⟨rfl,rfl⟩

lemma signal_lead (hb : B ≤ m) (hs : signal m k (m-B) x ≠ 0) : lead m k B x := by
  let q := x/2^m
  let r := x%2^m
  have hq : x = 2^m*q+r := (Nat.div_add_mod x (2^m)).symm
  have hr : r < 2^m := Nat.mod_lt x (by positivity)
  let u := 2^m * leftLine r q
  let v := 2^m * (q+1)-1
  have hu : u ∈ Ico x (x+2^m) := by
    unfold u leftLine offset
    rw [mem_Ico]
    split
    · rw [add_zero]
      omega
    rw [Nat.mul_succ]
    omega
  have hv : v ∈ Ico x (x+2^m) := by
    unfold v
    rw [mem_Ico,Nat.mul_succ]
    omega
  have ha : v+1=2^m*(q+1) := Nat.sub_add_cancel (by exact Nat.one_le_iff_ne_zero.mpr (by positivity))
  obtain ⟨h₁,h₂⟩ := all_even m (leftLine r q)
  obtain ⟨h₃,h₄⟩ := all_odd ha
  have he : T^[m] v = rightLine m q := by
    rw [Nat.mul_succ] at h₄
    unfold rightLine
    have : 0 < 3^m := by positivity
    omega
  have ht : 0 < stopped k (m-B) (T^[m] u) (T^[m] v) := by
    rw [he,show T^[m] u = leftLine r q from h₂]
    by_contra! h
    have hz := Nat.eq_zero_of_le_zero h
    change live (stopped k (m-B) (leftLine r q) (rightLine m q)) ≠ 0 at hs
    simp [hz,live] at hs
  refine ⟨u,hu,v,hv,?_⟩
  intro j hj hj'
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hj
  have := never_equal ht i (by omega)
  rw [odds_cat,odds_cat,show odds m u=0 from h₁,h₃]
  omega

end
end CollatzVisits.Passage
