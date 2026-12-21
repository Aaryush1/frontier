import TwinCount

/-!
# Matching order for the number of endpoints lost

For every sufficiently large test window, the excess of the rising
input count over its image count has the same order as both counts.
-/
open Finset Real CollatzConjecture
open scoped Classical
namespace CollatzVisits.Critical.Edge.Ballot
noncomputable section

variable {F : ℕ → ℕ} {M N m n t d a : ℕ}

def paired (F : ℕ → ℕ) (m t a : ℕ) :=
  ∀ x, twin m x → rising F t x ∧ rising F t (x+4) ∧ F^[a] x = F^[a] (x+4)

lemma paired_short (m : ℕ) : paired T m (35+m) 35 := by
  rintro _ ⟨k,rfl,h⟩
  obtain ⟨ha,hb⟩ := collision k
  exact ⟨(time_for_twins ha h).1,(time_for_twins hb h).1,
    ha.2.2.2.2.1.trans hb.2.2.2.2.1.symm⟩

lemma paired_long (m : ℕ) :
    paired collatzStep m (35+m+target (35+m)) 58 := by
  rintro _ ⟨k,rfl,h⟩
  obtain ⟨ha,hb⟩ := collision k
  exact ⟨(time_for_twins ha h).2,(time_for_twins hb h).2,
    ha.2.2.2.2.2.trans hb.2.2.2.2.2.symm⟩

def lost (F : ℕ → ℕ) (M N t d : ℕ) :=
  (tile (rising F t) M N).card - (images F M N t d).card

lemma losses (h : paired F m t a) (hd : a ≤ d) (M N : ℕ) :
    (insideTwins M N m).card ≤ lost F M N t d := by
  let A := tile (rising F t) M N
  let B := insideTwins M N m
  have hb : B ⊆ A := by
    intro x hx
    obtain ⟨hx,_⟩ := mem_filter.mp hx
    obtain ⟨hx,hs⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hx,(h x hs).1⟩
  have he : images F M N t d ⊆ (A \ B).image (F^[d]) := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    by_cases hx' : x ∈ B
    · obtain ⟨hx',hr⟩ := mem_filter.mp hx'
      obtain ⟨hx',hs⟩ := mem_filter.mp hx'
      have hv := mem_Ico.mp hx'
      have hu := h x hs
      apply mem_image.mpr
      refine ⟨x+4,mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_Ico.mpr (by omega),hu.2.1⟩,?_⟩,
        permanent hd hu.2.2.symm⟩
      exact fun hc ↦ hs.next (mem_filter.mp (mem_filter.mp hc).1).2
    exact mem_image_of_mem _ (mem_sdiff.mpr ⟨hx,hx'⟩)
  have hl := (card_le_card he).trans card_image_le
  have hu := card_sdiff_add_card_eq_card hb
  change B.card ≤ A.card - _
  omega

def lossPrice := 1600*R^35

lemma lossPrice_pos : 0 < lossPrice := by
  unfold lossPrice
  have := R_pos
  positivity

lemma lost_lower (h : paired F m t a) (hd : a ≤ d) (hm : 3 ≤ m)
    (hN : 2^(35+m) ≤ N) (M : ℕ) :
    (N:ℝ) ≤ lossPrice * scale (35+m) * (lost F M N t d) := by
  have hu := (twins_lower M hm hN).trans (Nat.mul_le_mul_left _ (losses h hd M N))
  have hv := (Nat.cast_le (α:=ℝ)).mpr hu
  push_cast at hv
  have hw := weight_mono (by norm_num : (0:ℝ) ≤ 3/2) (Nat.le_add_left m 35)
  have hr := R_pos
  have he : ((N/2^(35+m):ℕ):ℝ) ≤ 800 * rate (35+m) * R^35 * (lost F M N t d) := by
    rw [rate,pow_add R]
    have hx := weight_pos (3/2) m
    field_simp
    linarith [mul_le_mul_of_nonneg_left (suffix_mass (show 2 ≤ m by omega))
        (Nat.cast_nonneg (α:=ℝ) (N/2^(35+m))),
      mul_le_mul_of_nonneg_left hv hx.le,
      mul_le_mul_of_nonneg_right hw (Nat.cast_nonneg (α:=ℝ) (lost F M N t d))]
  obtain ⟨ha,hb,_⟩ := tiles_price hN
  rw [lossPrice,scale_id]
  apply ha.trans
  apply (mul_le_mul_of_nonneg_left (hb.trans (mul_le_mul_of_nonneg_left he
    (by norm_num : (0:ℝ) ≤ 2))) (by positivity : (0:ℝ) ≤ 2^(35+m))).trans_eq
  ring

theorem shortcut_loss (M : ℕ) (hm : 38 ≤ n) (hN : 2^n ≤ N) (hd : 35 ≤ d) :
    (N:ℝ) ≤ lossPrice * scale n * (lost T M N n d) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le (show 35 ≤ n by omega)
  exact lost_lower (paired_short m) hd (by omega) hN M

theorem ordinary_loss (M : ℕ) (hm : 38 ≤ n) (hN : 2^n ≤ N) (hd : 58 ≤ d) :
    (N:ℝ) ≤ lossPrice * scale n *
      (lost collatzStep M N (n+target n) d) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le (show 35 ≤ n by omega)
  exact lost_lower (paired_long m) hd (by omega) hN M

end
end CollatzVisits.Critical.Edge.Ballot

#print axioms CollatzVisits.Critical.Edge.Ballot.shortcut_loss
#print axioms CollatzVisits.Critical.Edge.Ballot.ordinary_loss
