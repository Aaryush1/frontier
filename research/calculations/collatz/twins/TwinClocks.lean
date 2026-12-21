import MergeBarrier
/-!
# Joint meetings on both Collatz clocks

On the shortcut clock retain the number of odd departures together with
the state. Joint equality implies a meeting on the ordinary clock. In
the reverse direction a sufficiently large pair at a fixed displacement
cannot meet via different affine slopes.
-/
open CollatzConjecture
namespace CollatzVisits.Twins

def joint (n x y : ℕ) : Prop := T^[n] x = T^[n] y ∧ odds n x = odds n y

instance (n x y : ℕ) : Decidable (joint n x y) := by unfold joint;infer_instance

variable {n t u p x y h : ℕ}

lemma preserve {f : ℕ → ℕ} (h : f^[t] x = f^[t] y) (ht : t ≤ n) :
    f^[n] x = f^[n] y := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le ht
  rw [Nat.add_comm,Function.iterate_add_apply,Function.iterate_add_apply,h]

lemma joint.advance (h : joint t x y) (ht : t ≤ n) : joint n x y := by
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le ht
  refine ⟨preserve h.1 ht,?_⟩
  rw [hj,odds_cat,odds_cat,h.1,h.2]

lemma joint.to_ordinary (h : joint t x y) (ht : 2*t ≤ n) :
    collatzStep^[n] x = collatzStep^[n] y := by
  have a : t + odds t x ≤ n := by have := odds_le t x; omega
  apply preserve _ a
  rw [ordinary,h.2,ordinary,h.1]

def boundary (x p : ℕ) := ∃ t, t + odds t x = p

lemma next_boundary (h : boundary x p) (he : Even (collatzStep^[p] x)) :
    boundary x (p+1) := by
  obtain ⟨t,rfl⟩ := h
  rw [ordinary] at he
  refine ⟨t+1,?_⟩
  rw [odds_last,if_pos he]
  omega

lemma boundary_or (x p : ℕ) :
    boundary x p ∨ (boundary x (p+1) ∧ Even (collatzStep^[p] x)) := by
  induction p with
  | zero => exact Or.inl ⟨0,by simp⟩
  | succ p ih =>
    rcases ih with ⟨t,ht⟩ | h
    · subst p
      by_cases he : Even (T^[t] x)
      · exact Or.inl (next_boundary ⟨t,rfl⟩ (by rwa [ordinary]))
      right
      constructor
      · refine ⟨t+1,?_⟩
        rw [odds_last,if_neg he]
        omega
      rw [Function.iterate_succ_apply',ordinary,collatzStep,if_neg he,Nat.even_iff]
      rw [Nat.even_iff] at he
      omega
    exact Or.inl h.1

lemma common_boundary (h : collatzStep^[n] x = collatzStep^[n] y) :
    ∃ t u, t + odds t x = u + odds u y ∧ t + odds t x ≤ n+1 ∧
      T^[t] x = T^[u] y := by
  have hcommon : ∃ p, n ≤ p ∧ p ≤ n+1 ∧ boundary x p ∧ boundary y p := by
    rcases boundary_or x n with hx | ⟨hx,he⟩ <;>
      rcases boundary_or y n with hy | ⟨hy,hf⟩
    · exact ⟨n,by omega,by omega,hx,hy⟩
    · exact ⟨n+1,by omega,le_rfl,next_boundary hx (by rwa [h]),hy⟩
    · exact ⟨n+1,by omega,le_rfl,hx,next_boundary hy (by rwa [← h])⟩
    exact ⟨n+1,by omega,le_rfl,hx,hy⟩
  obtain ⟨p,hp,hpn,⟨t,ht⟩,⟨u,hu⟩⟩ := hcommon
  refine ⟨t,u,by omega,by omega,?_⟩
  rw [← ordinary,← ordinary,ht,hu]
  exact preserve h hp

lemma distinct_slopes {a b q r X D : ℕ}
    (hb : 1 < b) (h1 : a+D < b*y) (h2 : y+D < b*a)
    (ha : b^q * a ≤ X) (ha' : X ≤ b^q * (a+D))
    (hy : b^r * y ≤ X) (hy' : X ≤ b^r * (y+D)) : q = r := by
  rcases lt_trichotomy q r with h | h | h
  · have hc := Nat.pow_le_pow_right (by omega : 0 < b) (show q+1 ≤ r from h)
    have hd := Nat.mul_lt_mul_of_pos_left h1 (by positivity : 0 < b^q)
    rw [← mul_assoc (b^q) b,← pow_succ] at hd
    have := Nat.mul_le_mul_right y hc
    omega
  · exact h
  have hc := Nat.pow_le_pow_right (by omega : 0 < b) (show r+1 ≤ q from h)
  have hd := Nat.mul_lt_mul_of_pos_left h2 (by positivity : 0 < b^r)
  rw [← mul_assoc (b^r) b,← pow_succ] at hd
  have := Nat.mul_le_mul_right a hc
  omega

lemma joint_of_shortcut (hx : h + 2^n ≤ x) (he : T^[n] x = T^[n] (x+h)) :
    joint n x (x+h) := by
  refine ⟨he,?_⟩
  have hy := lower n (x+h)
  have hz := upper n (x+h)
  rw [← he] at hy hz
  have : 0 < 2^n := by positivity
  exact distinct_slopes (by decide : 1 < 3) (by omega) (by omega)
    (lower n x) (upper n x) hy hz

lemma raw_envelope (x t D : ℕ) (hD : t ≤ D) :
    6^(odds t x)*x ≤ 2^(t+odds t x)*T^[t] x ∧
    2^(t+odds t x)*T^[t] x ≤ 6^(odds t x)*(x+2^D) := by
  have hu := (upper t x).trans (Nat.mul_le_mul_left _ (Nat.add_le_add_left
    (Nat.pow_le_pow_right (by decide : 0 < 2) hD) x))
  rw [show 6 = 2*3 by decide,mul_pow,mul_assoc,mul_assoc _ (3^_),
    Nat.add_comm t,pow_add,mul_assoc]
  exact ⟨Nat.mul_le_mul_left _ (lower t x),Nat.mul_le_mul_left _ hu⟩

lemma joint_of_ordinary (hx : h + 2^(n+1) ≤ x)
    (he : collatzStep^[n] x = collatzStep^[n] (x+h)) :
    joint (n+1) x (x+h) := by
  obtain ⟨t,u,ht,hp,hu⟩ := common_boundary he
  obtain ⟨a,b⟩ := raw_envelope x t (n+1) (by omega)
  obtain ⟨c,d⟩ := raw_envelope (x+h) u (n+1) (by omega)
  rw [← ht,← hu] at c d
  have : 0 < 2^(n+1) := by positivity
  have hq : odds t x = odds u (x+h) :=
    distinct_slopes (by decide : 1 < 6) (by omega) (by omega) a b c d
  have : t = u := by omega
  subst u
  exact joint.advance ⟨hu,hq⟩ (by omega)

end CollatzVisits.Twins
