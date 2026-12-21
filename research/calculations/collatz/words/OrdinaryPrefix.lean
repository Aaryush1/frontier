import OrdinaryFactors
import PrefixDef

/-!
# Uniform prefix growth in both time conventions

An ordinary block of length n contains the information of at least
⌈n/2⌉ shortcut steps at an aligned starting point. The aligned starts
occur at intervals of at most two. This suffices even when both the
number of factors and injectivity are restricted to finite prefixes.
-/

namespace CollatzAlphabet
open Finset Filter CollatzVisits CollatzConjecture
open CollatzPieces (tick read_tick tick_strict tick_upper)

lemma decode_prefix_count {x w n a b : ℕ} (hw : 2*w-1 ≤ n) (ha : 2*a ≤ b) :
    prefixCount (bits x) w a ≤ prefixCount (ordinaryBits x) n b := by
  let F := fun z : Fin n → Bool => Rauzy.decode x w (fun k => z (Fin.castLE hw k))
  have hs : (range a).image (Rauzy.word (bits x) w) ⊆
      ((range b).image (Rauzy.word (ordinaryBits x) n)).image F := by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    have ht : tick x i < b := by
      have := tick_upper x i
      have := mem_range.mp hi
      omega
    exact mem_image.mpr ⟨_,mem_image_of_mem (Rauzy.word (ordinaryBits x) n)
      (mem_range.mpr ht),Rauzy.decode_at x w i⟩
  exact (card_le_card hs).trans card_image_le

lemma aligned_prefix_inj {x a b : ℕ} (ha : 2*a ≤ b)
    (hi : Set.InjOn (fun t : ℕ => collatzStep^[t] x) (Set.Iic b)) :
    Set.InjOn (fun t : ℕ => T^[t] x) (Set.Iic a) := by
  have hh (i : ℕ) (h : i ∈ Set.Iic a) : tick x i ∈ Set.Iic b :=
    (tick_upper x i).trans ((Nat.mul_le_mul_left 2 h).trans ha)
  intro i hi' j hj' he
  apply (tick_strict x).injective
  apply hi (hh i hi') (hh j hj')
  simpa only [read_tick] using he

theorem PrefixGrowth.ordinary (h : PrefixGrowth T bits) :
    PrefixGrowth collatzStep ordinaryBits := by
  intro C J
  obtain ⟨R,n₀,hR,hh⟩ := h (C*2) (J*2)
  refine ⟨2*R,2*n₀,by omega,?_⟩
  intro n hn x hx hi
  let w := (n+1)/2
  have hw₀ : n₀ ≤ w := by unfold w; omega
  have hw₁ : n ≤ 2*w := by unfold w; omega
  have hw₂ : 2*w-1 ≤ n := by unfold w; omega
  have hs : 2*(R*w) ≤ 2*R*n := by
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (by unfold w; omega)
  have hx' : x ≤ 2^(J*2*w) := hx.trans (Nat.pow_le_pow_right (by decide)
    (by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ hw₁))
  have hp := hh w hw₀ x hx' (aligned_prefix_inj hs hi)
  exact (Nat.mul_le_mul_left C hw₁).trans_lt
    ((by rwa [← Nat.mul_assoc] : C*(2*w) < prefixCount (bits x) w (R*w)).trans_le
      (decode_prefix_count hw₂ hs))

lemma prefix_below_factors (y : ℕ → Bool) (n l : ℕ) :
    prefixCount y n l ≤ factors y n := by
  rw [prefixCount,← Rauzy.occurrence_count]
  apply card_le_card
  intro z hz
  obtain ⟨i,_,rfl⟩ := mem_image.mp hz
  exact Rauzy.word_mem _ _ _

variable {f : ℕ → ℕ} {seq : ℕ → ℕ → Bool} {x : ℕ}

theorem PrefixGrowth.eventual (h : PrefixGrowth f seq)
    (hi : Function.Injective (fun i : ℕ => f^[i] x)) (C : ℕ) :
    ∀ᶠ n in atTop, C*n < factors (seq x) n := by
  obtain ⟨R,n₀,_,hh⟩ := h C x
  filter_upwards [eventually_ge_atTop n₀,eventually_gt_atTop (0:ℕ)] with n hn hp
  have hx : x ≤ 2^(x*n) := Nat.lt_two_pow_self.le.trans
    (Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_right _ hp))
  exact (hh n hn x hx hi.injOn).trans_le (prefix_below_factors _ _ _)

theorem PrefixGrowth.growth (h : PrefixGrowth f seq)
    (hi : Function.Injective (fun i : ℕ => f^[i] x)) :
    Tendsto (fun n => (factors (seq x) n : ℝ) / n) atTop atTop := by
  apply tendsto_atTop.mpr
  intro c
  obtain ⟨C,hC⟩ := exists_nat_gt c
  filter_upwards [h.eventual hi C,eventually_gt_atTop (0:ℕ)] with n hn hp
  exact hC.le.trans ((le_div_iff₀ (by positivity : (0:ℝ) < n)).mpr (by exact_mod_cast hn.le))

end CollatzAlphabet
