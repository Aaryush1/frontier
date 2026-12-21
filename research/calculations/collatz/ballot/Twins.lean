import Collision

/-!
# A positive fraction of the surviving starts coalesce

A fixed synchronized merger can be followed by every word of positive
prefix slopes. The suffix can be realized in any complete input block.
-/
open Finset Real CollatzConjecture
open scoped Classical
namespace CollatzVisits.Critical.Edge.Ballot
noncomputable section

variable {m x y i k : ℕ}

lemma stays.cat (h : stays i x) (h' : stays m (T^[i] x)) :
    stays (i+m) x := by
  intro j hj ht
  rcases le_or_gt j i with hu|hu
  · exact h _ hj hu
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le hu.le
  have ha := h' a (by omega) (by omega)
  rw [odds_cat,Nat.cast_add,Nat.cast_add]
  have hb := h.nonneg le_rfl
  unfold position at hb
  linarith

lemma stays.modulus (hy : stays m (y%2^m)) : stays m y := by
  intro i hi ht
  obtain ⟨a,ha⟩ := Nat.pow_dvd_pow 2 ht
  have he : 2^i * (a*(y/2^m)) + y%2^m = y := by
    rw [←mul_assoc,←ha,add_comm,Nat.mod_add_div]
  have hv := (lift_block i (a*(y/2^m)) (y%2^m)).1
  rw [he] at hv
  rw [hv]
  exact hy i hi ht

def suffixes (m : ℕ) := (range (2^m)).filter (stays m)

lemma suffix_mass (hm : 2 ≤ m) :
    R^m ≤ 400 * weight (3/2) m * (suffixes m).card := by
  apply (positive_many hm).trans
  apply mul_le_mul_of_nonneg_left _ (by have := weight_pos (3/2) m;positivity)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro y hy
  exact mem_filter.mpr ⟨(mem_filter.mp hy).1,(mem_filter.mp hy).2.1⟩

lemma two_suffixes (hm : 3 ≤ m) : 2 ≤ (suffixes m).card := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 by omega)
  let z := 2^r-1
  have hp : 0 < 2^r := by positivity
  have hz : 2^r ∣ z+1 := by rw [show z+1 = 2^r by unfold z;omega]
  have h1 : stays r z := by
    intro i hi ht
    rw [forced_odds (dvd_trans (Nat.pow_dvd_pow 2 ht) hz)]
    exact mul_lt_of_lt_one_left (by positivity) p_small
  have hs : stays (r+1) z := by
    rw [stays_extend]
    refine ⟨h1,?_⟩
    rw [odds_last,forced_odds hz]
    push_cast
    have hh : (2:ℝ) ≤ r := by exact_mod_cast (show 2 ≤ r by omega)
    split <;> nlinarith [p_range.2]
  have he : stays (r+1) (2^r+z) := by
    rw [stays_extend,stays_lift]
    refine ⟨h1,?_⟩
    have ho : odds r (2^r+z) = odds r z := by simpa using (lift_block r 1 z).1
    rw [odds_last,ho,forced_odds hz]
    push_cast
    have hh : (2:ℝ) ≤ r := by exact_mod_cast (show 2 ≤ r by omega)
    split <;> nlinarith [p_range.2]
  conv_lhs => rw [show 2 = ({z,2^r+z} : Finset ℕ).card by simp]
  apply card_le_card
  intro y hy
  simp only [suffixes,mem_filter,mem_range,pow_succ]
  rcases mem_insert.mp hy with rfl|hy
  · exact ⟨by unfold z;omega,hs⟩
  rw [mem_singleton.mp hy]
  exact ⟨by unfold z;omega,he⟩

def start (k : ℕ) := 2^35*k+32411320059
def joint (k : ℕ) := 3^23*k+88804654685

def twin (m x : ℕ) := ∃ k, x = start k ∧ stays m (joint k)

lemma twin.next (hx : twin m x) : ¬ twin m (x+4) := by
  obtain ⟨k,rfl,_⟩ := hx
  rintro ⟨l,he,_⟩
  norm_num [start] at he
  omega

lemma joint_surjective (M m : ℕ) :
    Set.SurjOn (fun k ↦ joint k % 2^m) (Ico M (M+2^m) : Finset ℕ) (range (2^m)) := by
  apply surjOn_of_injOn_of_card_le
  · exact fun _ _ ↦ mem_range.mpr (Nat.mod_lt _ (by positivity))
  · intro j hj k hk he
    have co : (2^m).Coprime (3^23) :=
      ((by decide : Nat.Coprime 2 3).pow_left _).pow_right _
    have hn : joint j ≡ joint k [MOD 2^m] := he
    have hm : j ≡ k [MOD 2^m] := Nat.ModEq.cancel_left_of_coprime co
      (Nat.ModEq.add_right_cancel' 88804654685 hn)
    have hl := mem_Ico.mp hj
    have hr := mem_Ico.mp hk
    exact le_antisymm (mod_order (by omega) hm) (mod_order (by omega) hm.symm)
  simp

end
end CollatzVisits.Critical.Edge.Ballot
