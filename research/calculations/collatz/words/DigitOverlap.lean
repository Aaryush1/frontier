import PureRate
import GroupPower
import PowerBridge
import ModeratePower
import ActualScale

/-!
# Near equality forces a common pair of exponents

Let the two sides of an exponentially accurate approximation be short
sums of powers 2^a·3^b. In the common polynomial coordinates of these
moving powers, a monomial from the first side must also occur on the
second side. Otherwise some maximal term survives subtraction and the
rate of the difference cannot drop. A shared monomial forces constant
differences between both exponents along the ultrafilter.
-/

namespace Vocabulary.DigitOverlap
open Filter Finset MvPolynomial SequenceLattice
open scoped Classical

variable {σ K : Type} [Fintype σ] [LinearOrder σ] [Field K] [Algebra ℚ K]
    {g : Scale K} {φ : Poly σ →ₐ[ℚ] K} {w : Place → Weight σ}

lemma overlap (U : UnitMap g φ w) {P Q : Poly σ} {A B Z : K}
    (hA : A ∈ g.ring) (hn : A ≠ 0) (hZ : Z ∈ g.ring) (hz : Z ≠ 0)
    (hc : AtMost g 0 (g.rate 0 A - 1/2) (A-B))
    (hP : φ P = Z*A) (hQ : φ Q = Z*B) :
    ∃ e, e ∈ P.support ∧ e ∈ Q.support := by
  by_contra! h
  have hs : P.support ⊆ (P-Q).support := by
    intro e he
    have heq : coeff e Q = 0 := not_not.mp (fun hh => h e he (mem_support_iff.mpr hh))
    rw [mem_support_iff,coeff_sub,heq,sub_zero]
    exact mem_support_iff.mp he
  have hne : φ P ≠ 0 := hP ▸ mul_ne_zero hz hn
  have hk : φ (P-Q) ≠ 0 := by
    intro hk
    have he : P-Q = 0 := U.inj (hk.trans (map_zero φ).symm)
    have hp : P ≠ 0 := fun hp => hne (hp ▸ map_zero _)
    obtain ⟨e,he'⟩ := (show P.support.Nonempty by simpa using hp)
    have := hs he'
    simp [he] at this
  have hl := (U.rate_le (P:=P) 0 (M:=g.rate 0 (φ (P-Q)))
    (fun e he => U.rate_ge _ (hs he))).2.resolve_left hne
  rw [map_sub,hP,hQ,← mul_sub] at hk
  have hab : A-B ≠ 0 := right_ne_zero_of_mul hk
  rw [map_sub,hP,hQ,← mul_sub,g.mul _ _ hZ _ hA hz hn,g.mul _ _ hZ _ hc.1 hz hab] at hl
  linarith only [hl,hc.2.resolve_left hab]

def gap (a b c d : ℕ) : ℕ := ((a:ℤ)-c).natAbs + ((b:ℤ)-d).natAbs

lemma power_ratio {a b c d : ℕ → ℕ} {r : ℚ} (hr : r ≠ 0)
    (he : movingPower a b = algebraMap ℚ BoundaryField r * movingPower c d) :
    ∃ D : ℕ, ∀ᶠ n in horizon, gap (a n) (b n) (c n) (d n) ≤ D := by
  let ρ : ℚ →+* BoundaryField :=
    (Germ.coeRingHom (hyperfilter ℕ : Filter ℕ)).comp (Pi.constRingHom ℕ ℚ)
  have hρ : algebraMap ℚ BoundaryField = ρ := Subsingleton.elim _ _
  rw [hρ] at he
  have hh : ∀ᶠ n in horizon,
      (2:ℚ)^(a n) * 3^(b n) = r * (2^(c n)*3^(d n)) := Germ.coe_eq.mp he
  refine ⟨(padicValRat 2 r).natAbs + (padicValRat 3 r).natAbs,?_⟩
  filter_upwards [hh] with n hn
  have hu : rationalPower (a n) (b n) = r*rationalPower (c n) (d n) := by
    simpa only [rationalPower,zpow_natCast] using hn
  have hv := congrArg (padicValRat 2) hu
  have hw := congrArg (padicValRat 3) hu
  rw [padicValRat.mul hr (rationalPower_ne _ _),val_two,val_two] at hv
  rw [padicValRat.mul hr (rationalPower_ne _ _),val_three,val_three] at hw
  rw [gap,sub_eq_iff_eq_add.mpr hv,sub_eq_iff_eq_add.mpr hw]

variable {ι κ : Type} [Fintype ι] [Fintype κ]

omit [Fintype σ] in
lemma index_support {d : ι → Expn σ} {r : ι → ℚ} {e : Expn σ}
    (he : e ∈ (∑ i, monomial (d i) (r i)).support) : ∃ i, d i = e := by
  by_contra! h
  apply mem_support_iff.mp he
  rw [coeff_sum]
  exact sum_eq_zero (fun i _ => by simp [coeff_monomial,h i])

omit [Fintype σ] [LinearOrder σ] in
lemma shifted_sum (φ : Poly σ →ₐ[ℚ] BoundaryField)
    {a b : ι → ℕ → ℕ} {e : Expn σ} {d : ι → Expn σ} {r : ι → ℚ}
    (he : ∀ i, mv φ e * movingPower (a i) (b i) =
      algebraMap ℚ BoundaryField (r i) * mv φ (d i)) :
    φ (∑ i, monomial (d i) (r i)) = mv φ e * ∑ i, movingPower (a i) (b i) := by
  rw [map_sum,mul_sum]
  exact sum_congr rfl fun i _ => by rw [he,mon_eval,Algebra.smul_def]

theorem matching_sums {N : ℕ → ℕ} {R : ℕ} (hN : Tendsto N horizon atTop)
    (hn : ∀ n, 1 ≤ N n) (a b : ι → ℕ → ℕ) (c d : κ → ℕ → ℕ)
    (hab : ∀ i n, a i n + b i n ≤ R*N n) (hcd : ∀ j n, c j n + d j n ≤ R*N n)
    {A B Z : BoundaryField}
    (hA : Moderate N A) (hA' : A ≠ 0) (hZ : Moderate N Z) (hZ' : Z ≠ 0)
    (hc : AtMost (actualScale hN) 0 (speed N 0 A - 1/2) (A-B))
    (ha : ∑ i, movingPower (a i) (b i) = Z*A)
    (hb : ∑ j, movingPower (c j) (d j) = Z*B) :
    ∃ i j D, ∀ᶠ n in horizon, gap (a i n) (b i n) (c j n) (d j n) ≤ D := by
  let g := actualScale hN
  have hbound (p : ι ⊕ κ) (n : ℕ) :
      Sum.elim a c p n + Sum.elim b d p n ≤ R*N n := by
    cases p with
    | inl i => exact hab i n
    | inr j => exact hcd j n
  obtain ⟨s,ψ,W,e,v,r,U,hr,he⟩ := power_unit_map (Sum.elim a c) (Sum.elim b d)
    N hn hbound g (moderate_power N)
  have hP := shifted_sum ψ (a:=a) (b:=b) (e:=e) (d:=fun i => v (.inl i))
    (r:=fun i => r (.inl i)) (fun i => he (.inl i))
  have hQ := shifted_sum ψ (a:=c) (b:=d) (e:=e) (d:=fun j => v (.inr j))
    (r:=fun j => r (.inr j)) (fun j => he (.inr j))
  rw [ha,← mul_assoc] at hP
  rw [hb,← mul_assoc] at hQ
  obtain ⟨u,hu,hu'⟩ := overlap U hA hA' (g.ring.mul_mem (U.mem e) hZ)
    (mul_ne_zero (U.nz e) hZ') hc hP hQ
  obtain ⟨i,hi⟩ := index_support hu
  obtain ⟨j,hj⟩ := index_support hu'
  refine ⟨i,j,power_ratio (div_ne_zero (hr (.inl i)) (hr (.inr j))) ?_⟩
  have hei : mv ψ e * movingPower (a i) (b i) =
      algebraMap ℚ BoundaryField (r (.inl i)) * mv ψ (v (.inl i)) := he (.inl i)
  have hej : mv ψ e * movingPower (c j) (d j) =
      algebraMap ℚ BoundaryField (r (.inr j)) * mv ψ (v (.inr j)) := he (.inr j)
  apply mul_left_cancel₀ (U.nz e)
  rw [hei,mul_left_comm (mv ψ e),hej,← mul_assoc,← map_mul,
    div_mul_cancel₀ _ (hr (.inr j)),hi,hj]

end Vocabulary.DigitOverlap
