import FairParity

/-!
# Vanishing mass at multiples of three in the limiting entrance law
-/
open Finset Real CollatzConjecture
namespace CollatzVisits.Transfer
open CollatzVisits.Twins
noncomputable section


open Filter Topology
open scoped Classical
variable {M X x y z j k d n R : ℕ}

def byThree := onLanding (3 ∣ ·)

def entrance (M : ℕ) := law (entry collatzStep M)

lemma divisible_ancestor (h : 3 ∣ T^[n] x) : 3 ∣ x := by
  induction n generalizing x with
  | zero => exact h
  | succ n ih =>
    rw [Function.iterate_succ_apply] at h
    have h' : 3 ∣ 2*T x := dvd_mul_of_dvd_right (ih h) _
    by_cases e : Even x
    · rwa [peel_even e] at h'
    rw [peel_odd e] at h'
    omega

lemma three_even (hx : M < x) (h : entry collatzStep M x ∈ byThree) : Even x := by
  rw [entry_stable M x hx,same_entry] at h
  obtain ⟨y,he,hy⟩ := h
  obtain ⟨_,i,hi,_⟩ := entry_some he
  have dy : 3 ∣ T x := divisible_ancestor (n:=i) (by rwa [hi])
  have d : 3 ∣ 2*T x := dvd_mul_of_dvd_right dy _
  by_contra e
  rw [peel_odd e] at d
  omega

lemma three_count (M X : ℕ) :
    #(accepted M (2*X) byThree) ≤ M + #(accepted M X byThree) := by
  have c : accepted M (2*X) byThree ⊆ Icc 1 M ∪ (accepted M X byThree).image (2*·) := by
    intro x hx
    obtain ⟨ht,he⟩ := mem_filter.mp hx
    obtain ⟨xl,xu⟩ := mem_Icc.mp ht
    by_cases h : x ≤ M
    · exact mem_union.mpr (.inl (mem_Icc.mpr ⟨xl,h⟩))
    have gt := lt_of_not_ge h
    have ev := three_even gt he
    have et := peel_even ev
    rw [entry_stable M x gt] at he
    exact mem_union.mpr (.inr (mem_image.mpr
      ⟨T x,mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,he⟩,et⟩))
  have t := (card_le_card c).trans ((card_union_le _ _).trans
    (Nat.add_le_add le_rfl card_image_le))
  simpa using t

lemma three_rec (M X : ℕ) (hx : 0 < X) :
    2 * sampleLaw M (2*X) byThree ≤ (M:ℝ)/X + sampleLaw M X byThree := by
  unfold sampleLaw frequency
  rw [←add_div,Nat.cast_mul,Nat.cast_ofNat,←mul_div_assoc,div_le_div_iff₀
    (by positivity) (by positivity)]
  have t : (#(accepted M (2*X) byThree):ℝ) ≤ M + (#(accepted M X byThree):ℝ) :=
    by exact_mod_cast three_count M X
  change 2 * (#(accepted M (2*X) byThree):ℝ)*X ≤ ((M:ℝ)+#(accepted M X byThree))*(2*X)
  linarith [mul_le_mul_of_nonneg_right t (by positivity : (0:ℝ) ≤ X)]

theorem three_null (M : ℕ) : entrance M byThree = 0 := by
  have c := (entry_stable M).converges.limit byThree
  have hi : Tendsto (fun X : ℕ ↦ 2*X) atTop atTop :=
    tendsto_atTop_mono (fun X ↦ show X ≤ 2*X by omega) tendsto_id
  have hm : Tendsto (fun X : ℕ ↦ (M:ℝ)/X) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have h : 2*entrance M byThree ≤ 0 + entrance M byThree :=
    le_of_tendsto_of_tendsto ((c.comp hi).const_mul 2) (hm.add c)
      (eventually_atTop.mpr ⟨1,fun X hx ↦ three_rec M X hx⟩)
  exact le_antisymm (by linarith) ((limit_first M).positive _)


end
end CollatzVisits.Transfer

#print axioms CollatzVisits.Transfer.three_null
