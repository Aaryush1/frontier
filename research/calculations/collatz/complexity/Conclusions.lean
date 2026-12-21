import Evertse
import RawComplexity
import Factors

/-!
# Unconditional Collatz trajectory bounds

The names in this file discharge the common arithmetic hypothesis once.
The bounds are uniform in the quantified parameters. The thresholds
coming from the Subspace Theorem are existential.
-/

namespace CollatzPieces
open CollatzVisits

theorem sharp (d : ℕ) (r : ℕ) :
    ∃ G : ℕ, ∀ {L n x y t N : ℕ}, Chain L 0 n x y t → n ≤ r → x ≤ 2^N →
      d*t ≤ (d+1)*N + G*(L+1) :=
  (valuation_cost (p:=3*d+2) (by omega)).sharp r

theorem sharp_templates (d : ℕ) (r : ℕ) :
    ∃ G : ℕ, ∀ {P n x t N : ℕ}, Tiling P n x t → NoLocal P x t → n ≤ r → x ≤ 2^N →
      d*t ≤ (d+1)*N + G*(P+1) :=
  (valuation_cost (p:=3*d+2) (by omega)).sharp_templates r

theorem budget (A b W : ℕ) :
    ∃ H : ℕ, ∀ {P n x t N : ℕ}, H < t → Tiling P n x t → NoLocal P x t → x ≤ 2^N →
      (N+2*P+1)^(b+1) ≤ W*t^b → A*Nat.log 2 t < n :=
  valuation_bound.budget A b W

theorem templates (A b D : ℕ) :
    ∃ H : ℕ, ∀ {P n x t : ℕ}, H < t → Tiling P n x t → NoLocal P x t →
      x ≤ 2^(D*(Nat.log 2 t + 1)) → P^(b+1) ≤ t^b → A*Nat.log 2 t < n :=
  valuation_bound.templates A b D

theorem nonrepeating {x : ℕ}
    (hi : Function.Injective (fun i => T^[i] x)) (A b : ℕ) :
    ∃ H : ℕ, ∀ {P n t : ℕ}, H < t → Tiling P n x t → P^(b+1) ≤ t^b →
      A*Nat.log 2 t < n :=
  valuation_bound.nonrepeating hi A b

theorem cycles (A b : ℕ) :
    ∃ H : ℕ, ∀ {P n x t : ℕ}, H < t → Primitive x t → Tiling P n x t →
      P^(b+1) ≤ t^b → A*Nat.log 2 t < n :=
  valuation_bound.cycles A b

theorem raw_prefix (A b W : ℕ) :
    ∃ H : ℕ, ∀ {P n x t N : ℕ}, H < t → RawTiling P n x t →
      NoRawReturn (2*P) x (t+1) → x ≤ 2^N →
      (N+2*P+1)^(b+1) ≤ W*t^b → A*Nat.log 2 t < n :=
  valuation_bound.raw_prefix A b W

theorem raw_cycles (A b : ℕ) :
    ∃ H : ℕ, ∀ {P n x t : ℕ}, H < t → RawPrimitive x t → RawTiling P n x t →
      P^(b+1) ≤ t^b → A*Nat.log 2 t < n :=
  valuation_bound.raw_cycles A b

theorem raw_sharp (d : ℕ) (r : ℕ) :
    ∃ G : ℕ, ∀ {P n x t N : ℕ}, RawTiling P n x t → NoRawReturn (2*P) x (t+1) →
      n ≤ r → x ≤ 2^N → d*t ≤ 2*((d+1)*N + G*(P+1)) :=
  (valuation_cost (p:=3*d+2) (by omega)).raw_sharp r

theorem local_minima (A : ℕ) :
    ∃ H : ℕ, ∀ {x t : ℕ}, H < t → Primitive x t → A*Nat.log 2 t < valleys x t :=
  valuation_bound.local_minima A

theorem frequent (A D : ℕ) :
    ∃ H : ℕ, ∀ {x t : ℕ}, H < t → 0 < x →
      x ≤ 2^(D*(Nat.log 2 t+1)) → A*Nat.log 2 t < valleys x t :=
  valuation_bound.frequent A D

theorem peak (A D : ℕ) :
    ∃ H : ℕ, ∀ {x t : ℕ}, H < t → 0 < x → x ≤ 2^(D*(Nat.log 2 t+1)) →
      ∀ j ≤ t, (t:ℚ)^A * ((T^[j] x:ℚ)+1) ≤ ratio^(odds t x) :=
  valuation_bound.peak A D

theorem cycle_peak (A : ℕ) :
    ∃ H : ℕ, ∀ {x t : ℕ}, H < t → Primitive x t →
      ∀ j : ℕ, t^A * (T^[j] x+1) * 2^(Nat.log 3 (2^t)) ≤ 3^(Nat.log 3 (2^t)) :=
  valuation_bound.cycle_peak A

theorem distinct_words (A D : ℕ) :
    ∃ H : ℕ, ∀ {x t w : ℕ}, H < t → 0 < x → x ≤ 2^(D*(Nat.log 2 t+1)) →
      Set.InjOn (fun i => T^[i] x) (Set.Iic t) →
      3^(odds t x) ≤ 2^(odds t x+w) * t^A →
      Set.InjOn (fun i => word w (T^[i] x)) (Set.Iic t) :=
  valuation_bound.distinct_words A D

theorem cyclic_words (A : ℕ) :
    ∃ H : ℕ, ∀ {x t w : ℕ}, H < t → Primitive x t →
      t ≤ w+Nat.log 3 (2^t)+A*Nat.log 2 t →
      Set.InjOn (fun i => word w (T^[i] x)) (Set.Iio t) :=
  valuation_bound.cyclic_words A

theorem first_repeat (A D : ℕ) :
    ∃ H : ℕ, ∀ {x w : ℕ}, H < w → 0 < x → x ≤ 2^(D*(Nat.log 2 w+1)) →
      Set.InjOn (fun i => T^[i] x) (Set.Iic (extent A w)) →
      Set.InjOn (fun i => word w (T^[i] x)) (Set.Iic (extent A w)) :=
  valuation_bound.first_repeat A D

theorem factor_growth {x : ℕ}
    (hi : Function.Injective (fun i => T^[i] x)) (A : ℕ) :
    ∃ H : ℕ, ∀ w > H, linearLength w + A * Nat.log 2 w < factorCount x w :=
  valuation_bound.factor_growth hi A

end CollatzPieces

#print axioms Collatz.ThirdParty.EvanOman.two_log_power_bound
#print axioms CollatzPieces.Return.polynomial
#print axioms CollatzPieces.sharp
#print axioms CollatzPieces.sharp_templates
#print axioms CollatzPieces.budget
#print axioms CollatzPieces.templates
#print axioms CollatzPieces.nonrepeating
#print axioms CollatzPieces.cycles
#print axioms CollatzPieces.raw_prefix
#print axioms CollatzPieces.raw_cycles
#print axioms CollatzPieces.raw_sharp
#print axioms CollatzPieces.local_minima
#print axioms CollatzPieces.frequent
#print axioms CollatzPieces.peak
#print axioms CollatzPieces.cycle_peak
#print axioms CollatzPieces.distinct_words
#print axioms CollatzPieces.cyclic_words
#print axioms CollatzPieces.first_repeat
#print axioms CollatzPieces.factor_growth
