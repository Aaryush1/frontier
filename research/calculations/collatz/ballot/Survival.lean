import EndpointLower

/-!
# Upper estimate for a fixed fractional drop

A point which has yet to drop even by a factor of 65536 has no deeply
contracting prefix, except possibly for starts in a shorter initial interval.
The same estimate applies on the ordinary clock, because deeply contracting
prefixes arrive early.
-/

open Finset Real CollatzConjecture
open scoped Classical
namespace CollatzVisits.Critical.Edge.Ballot
noncomputable section

variable {M m x i : ℕ}

def shield (m x : ℕ) := ∀ i ≤ m, position i x < -level 0 → x ≤ 65536 * T^[i] x

lemma shield_safe (hm : 8 ≤ m) (hx : 2^(m-8) ≤ x) (hb : shield m x) :
    safe m m x := by
  intro i hi
  have hp : 0 < x := lt_of_lt_of_le (by positivity) hx
  suffices hv : -level 0 ≤ position i x by
    have hl : level 0 = 17 := by norm_num [level,depth]
    exact ⟨le_trans (neg_le_neg (hl.symm ▸ wall_pos i)) hv,
      le_trans (neg_le_neg (hl.symm ▸ wall_pos (m-i))) hv⟩
  by_contra! hv
  have hh := hb i hi hv
  have ht := contraction hv
  have hu : 2^i ≤ 256*x := calc
    _ ≤ 2^m := Nat.pow_le_pow_right (by decide) hi
    _ = 256*2^(m-8) := by rw [show (256:ℕ) = 2^8 by decide,←pow_add,Nat.add_sub_of_le hm]
    _ ≤ _ := Nat.mul_le_mul_left _ hx
  have hl : 3^(odds i x)*(65536*(x+2^i)) < 2^i*x := calc
    _ < 3^(odds i x)*(2^(lag 0+1)*x) := by
      apply Nat.mul_lt_mul_of_pos_left _ (by positivity)
      rw [show (2:ℕ)^(lag 0+1) = 33554432 by decide];omega
    _ ≤ _ := by rw [←mul_assoc];exact Nat.mul_le_mul_right _ ht
  apply (not_le_of_gt hl)
  calc
    _ ≤ 2^i * (65536 * T^[i] x) := Nat.mul_le_mul_left _ hh
    _ = 65536 * (2^i*T^[i] x) := by ring
    _ ≤ 65536 * (3^(odds i x)*(x+2^i)) := Nat.mul_le_mul_left _ (upper _ _)
    _ = _ := by ring

def hardy (M m : ℕ) := (Ico M (M+2^m)).filter (shield m)

lemma hardy_small (M m : ℕ) : (hardy M m).card ≤ 2^m := by
  apply (card_le_card (filter_subset _ _)).trans
  simp

lemma hardy_split (M : ℕ) (hm : 8 ≤ m) :
    (hardy M m).card ≤ (bridges m).card + (hardy 0 (m-8)).card := by
  have hc : close m (Ico M (M+2^m)) := by
    intro y hy z hz
    simp only [mem_Ico] at hy hz
    omega
  apply le_trans _ (Nat.add_le_add_right (local_safe hc) _)
  apply le_trans _ (card_union_le _ _)
  apply card_le_card
  intro x hx
  obtain ⟨hx,hb⟩ := mem_filter.mp hx
  rcases le_or_gt (2^(m-8)) x with hl|hl
  · exact mem_union_left _ (mem_filter.mpr ⟨hx,shield_safe hm hl hb⟩)
  exact mem_union_right _ (mem_filter.mpr ⟨mem_Ico.mpr (by omega),
    fun i hi ↦ hb i (by omega)⟩)

def survivalPrice := 2*(125*bridgePrice+1000+256*16^5)

lemma survivalPrice_pos : 0 < survivalPrice := by
  unfold survivalPrice
  have := bridgePrice_pos
  positivity

theorem survival (M m : ℕ) : rate m * (hardy M m).card ≤ survivalPrice := by
  induction m using Nat.strong_induction_on generalizing M with
  | h m ih =>
    have hr := rate_pos m
    have hh := bridgePrice_pos
    by_cases hm : 8 ≤ m
    · have hx := (Nat.cast_le (α:=ℝ)).mpr (hardy_split M hm)
      rw [Nat.cast_add] at hx
      have hv := mul_le_mul_of_nonneg_right (rate_eight hm)
        (Nat.cast_nonneg (α:=ℝ) (hardy 0 (m-8)).card)
      have ht := ih (m-8) (by omega) 0
      unfold survivalPrice at ht ⊢
      linarith [bridge_cost m,mul_le_mul_of_nonneg_left hx hr.le]
    have hl : (hardy M m).card ≤ 256 :=
      (hardy_small M m).trans (Nat.pow_le_pow_right (by decide : 0<2) (by omega : m ≤ 8))
    have hk : ((hardy M m).card:ℝ) ≤ 256 := by exact_mod_cast hl
    have hu : rate m ≤ 16^5 := by
      apply le_trans _ (rate_error m)
      exact le_mul_of_one_le_right hr.le (one_le_pow₀ (by linarith [Nat.cast_nonneg (α:=ℝ) m]))
    unfold survivalPrice
    linarith [mul_le_mul_of_nonneg_left hk hr.le]

def survives (F : ℕ → ℕ) (M m t : ℕ) :=
  (Ico M (M+2^m)).filter fun x ↦ ∀ i ≤ t, x ≤ 65536*F^[i] x

lemma ordinary_shield (hx : x ∈ survives collatzStep M m (m+target m)) :
    shield m x := by
  intro i hi hv
  have hu : (odds i x:ℝ) ≤ target m := by
    rw [position] at hv
    have ht : (i:ℝ) ≤ m := by exact_mod_cast hi
    linarith [level_ge 0,mul_le_mul_of_nonneg_left ht p_pos.le,target_lower m]
  have hl : odds i x ≤ target m := by exact_mod_cast hu
  rw [←ordinary]
  exact (mem_filter.mp hx).2 _ (Nat.add_le_add hi hl)

theorem shortcut_survival (M m : ℕ) :
    rate m * (survives T M m m).card ≤ survivalPrice := by
  apply le_trans _ (survival M m)
  apply mul_le_mul_of_nonneg_left _ (rate_pos _).le
  apply Nat.cast_le.mpr
  apply card_le_card
  intro x hx
  exact mem_filter.mpr ⟨(mem_filter.mp hx).1,fun i hi _ ↦ (mem_filter.mp hx).2 _ hi⟩

theorem ordinary_survival (M m : ℕ) :
    rate m * (survives collatzStep M m (m+target m)).card ≤ survivalPrice := by
  apply le_trans _ (survival M m)
  apply mul_le_mul_of_nonneg_left _ (rate_pos _).le
  apply Nat.cast_le.mpr
  apply card_le_card
  intro x hx
  exact mem_filter.mpr ⟨(mem_filter.mp hx).1,ordinary_shield hx⟩

end
end CollatzVisits.Critical.Edge.Ballot

#print axioms CollatzVisits.Critical.Edge.Ballot.shortcut_survival
#print axioms CollatzVisits.Critical.Edge.Ballot.ordinary_survival
