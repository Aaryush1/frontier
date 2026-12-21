import LocalMag

/-!
# Sequences of rationals with controlled denominators
-/
noncomputable section
namespace Vocabulary
open Filter

abbrev BoundaryField := Filter.Germ (hyperfilter ℕ : Filter ℕ) ℚ

def integral (y : ℕ → ℤ) : BoundaryField := ↑(fun n => (y n:ℚ))

def common (N : ℕ → ℕ) (D C : ℕ) : BoundaryField :=
  ↑(fun n => (D:ℚ) * 6^(C*N n))

def Moderate (N : ℕ → ℕ) (x : BoundaryField) : Prop :=
  ∃ D C R : ℕ, 0 < D ∧ ∃ y : ℕ → ℤ,
    (∀ᶠ n in (hyperfilter ℕ : Filter ℕ), (y n).natAbs ≤ 2^(R*N n)) ∧
    x * common N D C = integral y

def growth (N : ℕ → ℕ) (v : Fin 3) (f : ℕ → ℚ) (n : ℕ) : ℝ :=
  Real.logb 2 (localMag v (f n)) / (N n:ℝ)

def speed (N : ℕ → ℕ) (v : Fin 3) (x : BoundaryField) : ℝ :=
  x.liftOn (fun f => limUnder (hyperfilter ℕ : Filter ℕ) (growth N v f)) <| by
    intro f g h
    unfold limUnder
    apply congrArg lim
    apply Filter.map_congr
    filter_upwards [show f =ᶠ[(hyperfilter ℕ : Filter ℕ)] g from h] with n hn
    simp only [growth,hn]

end Vocabulary
