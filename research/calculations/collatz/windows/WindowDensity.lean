import WindowPlateau
/-!
# Growing intervals whose members all synchronize on both clocks

The whole interval has a common endpoint for each of the two maps.
The estimate is uniform in the odd step, progression location and
sample length, once the latter exceeds the dyadic threshold.
-/
open Finset Real CollatzConjecture Filter
open scoped Topology
namespace CollatzVisits.Windows
noncomputable section

def unified (n x H : ℕ) : Prop :=
  ∀ j < H, T^[n] (x+j) = T^[n] x ∧ collatzStep^[n] (x+j) = collatzStep^[n] x

open scoped Classical in
def exceptions (n a d H L : ℕ) :=
  ((range L).filter (fun i => ¬unified n (a+d*i) H)).card

lemma union_le (n a d H L : ℕ) :
    exceptions n a d H L ≤ breaks T n a d H L + breaks collatzStep n a d H L := by
  classical
  unfold exceptions breaks
  apply le_trans _ (card_union_le _ _)
  apply card_le_card
  intro i hi
  obtain ⟨hi,h⟩ := mem_filter.mp hi
  by_cases ho : 1 < actual T n (a+d*i) H
  · exact mem_union_left _ (mem_filter.mpr ⟨hi,ho⟩)
  refine mem_union_right _ (mem_filter.mpr ⟨hi,?_⟩)
  by_contra hx
  apply h
  intro j hj
  exact ⟨Classical.byContradiction (fun he => ho ((break_iff _ _ _ _).mpr ⟨j,hj,he⟩)),
    Classical.byContradiction (fun he => hx ((break_iff _ _ _ _).mpr ⟨j,hj,he⟩))⟩

theorem both : ∃ D : ℝ, 1 ≤ D ∧ ∀ n a d H L m : ℕ,
    Odd d → 0 < m → 0 < H → H ≤ 2^m → 2^(n/2) ≤ L →
    √((n:ℝ)+1) * exceptions n a d H L ≤ D*m*L := by
  obtain ⟨C,hc,hC⟩ := shortfall
  refine ⟨2*C,by linarith,fun n a d H L m hd hm hh hu hl => ?_⟩
  have h : (exceptions n a d H L:ℝ) ≤
      breaks T n a d H L + (breaks collatzStep n a d H L:ℝ) := by exact_mod_cast union_le n a d H L
  linarith [mul_le_mul_of_nonneg_left h (sqrt_nonneg ((n:ℝ)+1)),
    hC T (Or.inl rfl) n a d H L m hd hm hh hu hl,
    hC collatzStep (Or.inr rfl) n a d H L m hd hm hh hu hl]

theorem growing (M : ℕ → ℕ) (hm : ∀ᶠ n in atTop, 0 < M n)
    (hsmall : Tendsto (fun n => (M n:ℝ) / √((n:ℝ)+1)) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ a d H L : ℕ, Odd d → 0 < H → H ≤ 2^(M n) → 2^(n/2) ≤ L →
      (exceptions n a d H L:ℝ) < ε*L := by
  obtain ⟨D,hd',hD⟩ := both
  have hp : 0 < D := by linarith
  filter_upwards [hm,hsmall.eventually (gt_mem_nhds (div_pos hε hp))] with n hpos hs
  intro a d H L hd hh hu hl
  have h1 : 0 < √((n:ℝ)+1) := by positivity
  have h2 : (0:ℝ) < L := by exact_mod_cast (lt_of_lt_of_le (by positivity) hl)
  have h := (div_lt_div_iff₀ h1 hp).mp hs
  apply lt_of_mul_lt_mul_left _ h1.le
  linarith [hD n a d H L (M n) hd hpos hh hu hl,mul_lt_mul_of_pos_right h h2]

end
end CollatzVisits.Windows
