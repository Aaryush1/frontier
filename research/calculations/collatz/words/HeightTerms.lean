import HeightFailure
import GroupPower
import ModeratePower

/-!
# Germ of a hypothetical large sum

The terms of a counterexample have bounded signed-power denominators
and bounded integer coefficients. Its sum is nonzero by the strict
lower bound on the given natural quotient.
-/
noncomputable section
namespace Vocabulary.LargeHeight
open Filter Finset

variable {q H L : ℕ}

def total (h : LargeHeight q H L) : BoundaryField :=
  ∑ i, movingPower (h.a i) (h.b i) * integral (h.c i)

lemma total_eq (h : LargeHeight q H L) :
    h.total = (↑(fun n => (2:ℚ)^(h.t n) * (h.y n:ℚ)) : BoundaryField) := by
  let f (i : Fin h.r) := fun n => (2:ℚ)^(h.a i n) * 3^(h.b i n) * (h.c i n:ℚ)
  let ρ : (ℕ → ℚ) →+ BoundaryField := Germ.coeAddHom (hyperfilter ℕ : Filter ℕ)
  change (∑ i, ρ (f i)) = _
  rw [← map_sum]
  change (↑(∑ i, f i) : BoundaryField) = _
  apply Germ.coe_eq.mpr
  filter_upwards with n
  rw [Finset.sum_apply]
  unfold f
  exact_mod_cast h.he n

lemma total_ne (h : LargeHeight q H L) : h.total ≠ 0 := by
  intro hz
  rw [h.total_eq] at hz
  change (↑(fun n => (2:ℚ)^(h.t n) * (h.y n:ℚ)) : BoundaryField) = ↑(fun _ : ℕ => (0:ℚ)) at hz
  obtain ⟨n,hn⟩ := (Germ.coe_eq.mp hz).exists
  have hy : 0 < h.y n := Nat.zero_lt_of_lt (h.hy n)
  exact (show (2:ℚ)^(h.t n) * (h.y n:ℚ) ≠ 0 by positivity) hn

lemma moderate_coeff (h : LargeHeight q H L) (i : Fin h.r) :
    Moderate h.N (integral (h.c i)) := by
  refine ⟨1,0,H,by decide,h.c i,Eventually.of_forall (h.hc i),?_⟩
  have he : common h.N 1 0 = 1 := by
    change (↑(fun n => ((1:ℕ):ℚ) * 6^(0*h.N n)) : BoundaryField) = ↑(fun _ : ℕ => (1:ℚ))
    apply Germ.coe_eq.mpr
    filter_upwards with n
    simp
  rw [he,mul_one]

lemma moderate_moving (h : LargeHeight q H L) (i : Fin h.r) :
    Moderate h.N (movingPower (h.a i) (h.b i)) := by
  have hh := moderate_power h.N (fun n => (h.a i n : ℤ)) (fun n => (h.b i n : ℤ)) h.R
    (fun n => by simpa using (h.hab i n).trans (h.ht n))
  simpa only [movingPower,zpow_natCast] using hh

lemma total_mem (h : LargeHeight q H L) (g : Scale BoundaryField)
    (hmem : ∀ x, Moderate h.N x → x ∈ g.ring) : h.total ∈ g.ring :=
  g.ring.sum_mem fun i _ => g.ring.mul_mem
    (hmem _ (h.moderate_moving i)) (hmem _ (h.moderate_coeff i))

end Vocabulary.LargeHeight
