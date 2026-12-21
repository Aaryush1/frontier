import Twins

/-!
# Realize the same merger inside every translated interval
-/
open Finset Real CollatzConjecture
open scoped Classical
namespace CollatzVisits.Critical.Edge.Ballot
noncomputable section

variable {M N m x y : ℕ}

lemma scaled_interval {D B L u j : ℕ} (h : D*u+B ∈ Ico M (M+D)) (hj : j ∈ Ico u (u+L)) :
    D*j+B ∈ Ico M (M+D*L) := by
  obtain ⟨ha,hb⟩ := mem_Ico.mp h
  obtain ⟨hc,hd⟩ := mem_Ico.mp hj
  refine mem_Ico.mpr ⟨ha.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ hc) _),?_⟩
  have hh := Nat.mul_le_mul_left D (show j+1 ≤ u+L from hd)
  rw [mul_add,mul_one,mul_add] at hh
  omega

lemma twin_block (M m : ℕ) :
    (suffixes m).card ≤ (tile (twin m) M (2^(35+m))).card := by
  let A := offset M 35 32411320059
  have ha : start A ∈ Ico M (M+2^35) := rep_range (by decide)
  have choose (y : ℕ) (hy : y ∈ suffixes m) :
      ∃ k ∈ Ico A (A+2^m), joint k % 2^m = y := joint_surjective A m (mem_filter.mp hy).1
  choose! f hf he using choose
  apply card_le_card_of_injOn (fun y ↦ start (f y))
  · intro y hy
    have hk := hf y hy
    refine mem_filter.mpr ⟨?_,f y,rfl,stays.modulus ?_⟩
    · rw [pow_add]
      exact scaled_interval (D:=2^35) (B:=32411320059) ha hk
    rw [he _ hy]
    exact (mem_filter.mp hy).2
  intro x hx y hy hxy
  have hh : f x = f y := by
    change start (f x) = start (f y) at hxy
    exact Nat.eq_of_mul_eq_mul_left (show 0 < 2^35 by positivity)
      (Nat.add_right_cancel hxy)
  rw [←he x hx,←he y hy,hh]

def insideTwins (M N m : ℕ) :=
  (tile (twin m) M N).filter fun x ↦ x+4 < M+N

lemma twin_spacing (hx : twin m x) (hy : twin m y) (h : x ≤ y+4) : x ≤ y := by
  obtain ⟨j,rfl,_⟩ := hx
  obtain ⟨k,rfl,_⟩ := hy
  apply mod_order (p:=2^35)
  · exact lt_of_le_of_lt h (Nat.add_lt_add_left (by decide) _)
  rw [start,start,Nat.mul_add_mod,Nat.mul_add_mod]

lemma twin_count (M N m : ℕ) :
    N/2^(35+m) * (suffixes m).card ≤ (insideTwins M N m).card+1 := by
  apply (tile_lower (fun a ↦ twin_block a m) M N).trans
  have h : insideTwins M N m ⊆ tile (twin m) M N := filter_subset _ _
  have hu := card_sdiff_add_card_eq_card h
  have hh : (tile (twin m) M N \ insideTwins M N m).card ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    obtain ⟨hx,ha⟩ := mem_sdiff.mp hx
    obtain ⟨hy,hb⟩ := mem_sdiff.mp hy
    have he : M+N ≤ x+4 := le_of_not_gt fun hh ↦ ha (mem_filter.mpr ⟨hx,hh⟩)
    have hf : M+N ≤ y+4 := le_of_not_gt fun hh ↦ hb (mem_filter.mpr ⟨hy,hh⟩)
    obtain ⟨hu,hx⟩ := mem_filter.mp hx
    obtain ⟨hv,hy⟩ := mem_filter.mp hy
    rw [mem_Ico] at hu hv
    exact le_antisymm (twin_spacing hx hy (by omega)) (twin_spacing hy hx (by omega))
  omega

lemma twins_lower (M : ℕ) (hm : 3 ≤ m) (hN : 2^(35+m) ≤ N) :
    N/2^(35+m) * (suffixes m).card ≤ 2*(insideTwins M N m).card := by
  have ht : 1 ≤ N/2^(35+m) := (Nat.le_div_iff_mul_le (by positivity)).mpr (by simpa)
  have hh := Nat.mul_le_mul ht (two_suffixes hm)
  have := twin_count M N m
  omega

lemma slope_36 : 36*p < 23 := by
  have hu : (2:ℝ)^36 < 3^23 := by norm_num
  rw [←log_lt_log_iff (by positivity) (by positivity),log_pow,log_pow] at hu
  rw [p,←mul_div_assoc,div_lt_iff₀ (log_pos (by norm_num))]
  norm_num at hu
  exact hu

lemma time_for_twins {x k : ℕ} (ha : samplePath k x) (hb : stays m (joint k)) :
    rising T (35+m) (2^35*k+x) ∧
    rising collatzStep (35+m+target (35+m)) (2^35*k+x) := by
  obtain ⟨hs,_,_,hq,hv,_⟩ := ha
  change _ = joint k at hv
  have hy : stays (35+m) (2^35*k+x) := hs.cat (by rwa [hv])
  have hh : target (35+m) ≤ odds (35+m) (2^35*k+x) := by
    rw [odds_cat,hq,target_35,hv,target]
    have hc := lower_c (35+m)
    have ht := hb.nonneg le_rfl
    rw [position] at ht
    have he : (central (35+m):ℝ) < 23 + odds m (joint k) := by
      push_cast at hc
      linarith [slope_36]
    exact Nat.succ_le_of_lt (by exact_mod_cast he)
  exact ⟨hy.grows,fun i hi ht ↦ rising.ordinary_clock hy.grows i hi (by omega)⟩

end
end CollatzVisits.Critical.Edge.Ballot
