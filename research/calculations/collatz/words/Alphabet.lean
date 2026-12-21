import Factors
/-!
# A bounded vocabulary and a prospective height estimate
-/
namespace CollatzAlphabet
open Finset

abbrev Letter := Σ p : ℕ, Fin p → Bool

def block (y : ℕ → Bool) (a p : ℕ) : Letter :=
  ⟨p, fun i => y (a+i.val)⟩

noncomputable def factors (y : ℕ → Bool) (p : ℕ) : ℕ :=
  Set.ncard (Set.range (fun a : ℕ => fun i : Fin p => y (a+i.val)))

inductive Parses (y : ℕ → Bool) (V : Finset Letter) : ℕ → ℕ → ℕ → Prop
  | nil {a : ℕ} : Parses y V a 0 0
  | one {a t p : ℕ} (hp : 0 < p) (ht : 0 < t) (hd : p ∣ t) (hv : block y a p ∈ V)
      (rep : ∀ i < t, y (a+i) = y (a+i%p)) : Parses y V a t 1
  | append {a t u n m : ℕ} (s : Parses y V a t n) (r : Parses y V (a+t) u m) :
      Parses y V a (t+u) (n+m)

def ParsingLaw : Prop := ∀ (y : ℕ → Bool) (C : ℕ),
  (∀ n : ℕ, 0 < n → factors y n ≤ C*n) →
  (∀ i j : ℕ, i < j → ∃ k, y (i+k) ≠ y (j+k)) →
    ∃ q H : ℕ, ∀ R : ℕ, ∃ r n₀ : ℕ, ∀ n ≥ n₀, ∀ t ≤ R*n,
      ∃ (V : Finset Letter) (s : ℕ), #V ≤ q ∧ (∀ v ∈ V, v.1 ≤ H*n) ∧
        s ≤ r ∧ Parses y V 0 t s

def HeightLaw : Prop := ∀ q H : ℕ, ∃ L : ℕ, ∀ r R : ℕ, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ t ≤ R*n,
    ∀ (ι : Type) [Fintype ι], Fintype.card ι ≤ r →
    ∀ (a b : ι → ℕ) (c : ι → ℤ), (∀ i, a i + b i ≤ t) →
      #(univ.image c) ≤ q → (∀ i, (c i).natAbs ≤ 2^(H*n)) →
    ∀ y : ℕ, (∑ i, (2:ℤ)^(a i) * 3^(b i) * c i) = 2^t * (y:ℤ) →
      y ≤ 2^(L*n)

def bits (x i : ℕ) := decide (Even (CollatzVisits.T^[i] x))

def CodingLaw : Prop := ∀ x q H : ℕ, ∃ q' H' : ℕ, ∀ r : ℕ, ∃ r' : ℕ,
  ∀ (n : ℕ), 0 < n → ∀ (V : Finset Letter) (t s : ℕ), #V ≤ q →
    (∀ v ∈ V, v.1 ≤ H*n) → s ≤ r → Parses (bits x) V 0 t s →
    ∃ (ι : Type) (_ : Fintype ι) (a b : ι → ℕ) (c : ι → ℤ) (y : ℕ),
      Fintype.card ι ≤ r' ∧ (∀ i, a i + b i ≤ t) ∧
      #(univ.image c) ≤ q' ∧ (∀ i, (c i).natAbs ≤ 2^(H'*n)) ∧
      (∑ i, (2:ℤ)^(a i) * 3^(b i) * c i) = 2^t * (y:ℤ) ∧
      CollatzVisits.T^[t] x ≤ y

end CollatzAlphabet
