import Endpoint

/-!
# Paying for a lower wall by prepending odd inputs

A sequence of d odd letters can precede any parity word. This compares
the count at a relaxed barrier with the count already proved for a longer
word at the original barrier.
-/

open Finset Real
open scoped Classical
namespace CollatzVisits.Critical.Edge.Synchronous
noncomputable section

lemma prefix_mod (d m y : ℕ) :
    odds d y = odds d (y%2^(d+m)) ∧
    T^[d] y ≡ T^[d] (y%2^(d+m)) [MOD 2^m] := by
  let k := y/2^(d+m)
  have he : 2^d*(2^m*k)+y%2^(d+m)=y := by
    rw [←mul_assoc,←pow_add,add_comm]
    exact Nat.mod_add_div _ _
  obtain ⟨ho,ht⟩ := lift_block d (2^m*k) (y%2^(d+m))
  rw [he] at ho ht
  refine ⟨ho,?_⟩
  rw [ht,Nat.add_modEq_right_iff]
  exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _

lemma odd_seed (d m y : ℕ) :
    ∃ z : ℕ, 2^d ∣ z+1 ∧ T^[d] z ≡ y [MOD 2^m] := by
  have co : (2^m).Coprime (3^d) :=
    ((by decide : Nat.Coprime 2 3).pow_left _).pow_right _
  obtain ⟨r,hr,hz⟩ := Nat.chineseRemainder co (y+1) 0
  obtain ⟨a,rfl⟩ := Nat.modEq_zero_iff_dvd.mp hz
  let b := a+2^m
  let z := 2^d*b-1
  have hp : 0 < 2^d*b := by unfold b; positivity
  have he : z+1 = 2^d*b := by unfold z; omega
  have hd : 2^d ∣ z+1 := he ▸ dvd_mul_right _ _
  refine ⟨z,hd,?_⟩
  have hh := forced_odd hd
  rw [he,mul_left_comm] at hh
  have hv := Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2^d) hh
  apply Nat.ModEq.add_right_cancel' 1
  rw [hv,show 3^d*b = 3^d*a+3^d*2^m by unfold b;ring]
  exact Nat.ModEq.trans (Nat.add_modEq_left_iff.mpr (dvd_mul_left _ _)) hr

def relaxed (L m y : ℕ) := ∀ i ≤ m, fence m i (position i y + 16*(L:ℝ))

lemma wing_up {s t : ℝ} {i j : ℕ} (h : wing i s) (hi : i ≤ j) (ht : s ≤ t) :
    wing j t :=
  (neg_le_neg (wall_mono hi)).trans (h.trans ht)

lemma pad_works {L m y z : ℕ} (hy : relaxed L m y)
    (hd : 2^(48*L) ∣ z+1) (hz : T^[48*L] z ≡ y [MOD 2^m]) :
    safe (48*L+m) (48*L+m) z := by
  let d := 48*L
  intro i hi
  rcases le_or_gt i d with he|he
  · have hh := forced_odds (dvd_trans (Nat.pow_dvd_pow 2 he) hd)
    have hp : 0 ≤ position i z := by
      rw [position,hh]
      nlinarith [mul_le_mul_of_nonneg_right p_small.le (Nat.cast_nonneg (α:=ℝ) i)]
    exact ⟨(by unfold wing;linarith [wall_pos i]),
      (by unfold wing;linarith [wall_pos (48*L+m-i)])⟩
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le he.le
  have ha : a ≤ m := by unfold d at *;omega
  have hu : odds a (T^[d] z) = odds a y := by
    have hb (x : ℕ) : odds a x = odds a (x%2^m) := by
      simpa only [Nat.add_sub_of_le ha] using (prefix_mod a (m-a) x).1
    exact (hb _).trans ((congrArg (odds a) (show T^[d] z%2^m=y%2^m from hz)).trans (hb _).symm)
  have hv : position a y+16*(L:ℝ) ≤ position (d+a) z := by
    rw [position,position,odds_cat,hu,forced_odds hd]
    unfold d
    push_cast
    linarith [mul_le_mul_of_nonneg_right p_range.2.le (Nat.cast_nonneg (α:=ℝ) L)]
  obtain ⟨h1,h2⟩ := hy a ha
  exact ⟨wing_up h1 (Nat.le_add_left _ _) hv, wing_up h2 (by unfold d;omega) hv⟩

lemma relaxed_count {m : ℕ} {S : Finset ℕ} (hc : close m S) (L : ℕ) :
    (S.filter (relaxed L m)).card ≤ (bridges (48*L+m)).card := by
  let d := 48*L
  choose z hd hz using odd_seed d m
  apply card_le_card_of_injOn (fun y ↦ z y%2^(d+m))
  · intro y hy
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ (by positivity)),
      safe_mod (pad_works (mem_filter.mp hy).2 (hd y) (hz y))⟩
  intro y hy w hw he
  have hh : T^[d] (z y) ≡ T^[d] (z w) [MOD 2^m] := by
    have hm := (prefix_mod d m (z y)).2
    rw [show z y%2^(d+m) = z w%2^(d+m) from he] at hm
    exact hm.trans (prefix_mod d m (z w)).2.symm
  have heq := (hz y).symm.trans (hh.trans (hz w))
  have h1 := (mem_filter.mp hy).1
  have h2 := (mem_filter.mp hw).1
  exact le_antisymm (mod_order (hc _ h1 _ h2) heq) (mod_order (hc _ h2 _ h1) heq.symm)

end
end CollatzVisits.Critical.Edge.Synchronous
