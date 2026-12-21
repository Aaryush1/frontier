import PassageBlocks
import PassageJump
import PassageBand
/-!
# Simultaneous first-time separation on the two physical clocks
-/
open Finset Real
namespace CollatzVisits.Passage
noncomputable section
open scoped Classical

def cutoff (M s m : ℕ) := 2^m*(M+1) + 4*2^(m+50*s)

def spread (N M H B : ℕ) := (range N).filter (splitTimes M H B)

variable {N M s m B x : ℕ}

lemma split_of_signal (h : Band N M s) (hm : m ≤ s) (hb : B ≤ m)
    (hg : Good (24*s) s x) (hx : cutoff M s m ≤ x) (hn : x < N)
    (he : signal m (50*s) (m-B) x ≠ 0) : splitTimes M (2^m) B x := by
  obtain ⟨u,hu,v,hv,hq⟩ := signal_lead hb he
  by_cases hr : ∃ t ≤ 50*s, first T (Set.Iic M) u t
  · obtain ⟨t,ht,ht'⟩ := hr
    have h₁ := Nat.pow_le_pow_right (by decide : 0 < 2) (show m ≤ m+50*s by omega)
    have h₂ := Nat.pow_le_pow_right (by decide : 0 < 2) (show t ≤ m+50*s by omega)
    unfold cutoff at hx
    exact delayed hu hv (by omega) (by omega) ht' (fun j hj hj' => hq j hj (by omega))
  obtain ⟨t,ht,ht'⟩ := has_first (show T^[24*s] x ∈ Set.Iic M from h.cross hn le_rfl hg)
  exact against_centre hu ht' (by have := odds_le t x;omega) hr

lemma signal_sum (h : Band N M s) (hm : m ≤ s) (hb : B ≤ m) :
    (∑ i ∈ range N,signal m (50*s) (m-B) i) ≤
      ((spread N M (2^m) B).card:ℝ) + cutoff M s m + (failures N (24*s) s).card := by
  let P := (range N).filter (fun i => signal m (50*s) (m-B) i ≠ 0)
  have he : (∑ i ∈ range N,signal m (50*s) (m-B) i) ≤ (P.card:ℝ) := by
    rw [←sum_filter_ne_zero]
    exact (sum_le_sum (fun i _ => signal_bound m (50*s) (m-B) i)).trans (by simp [P])
  have hs : P ⊆ (spread N M (2^m) B ∪ range (cutoff M s m)) ∪ failures N (24*s) s := by
    intro i hi
    obtain ⟨hi,hh⟩ := mem_filter.mp hi
    by_cases hg : Good (24*s) s i
    · by_cases hx : cutoff M s m ≤ i
      · have ht := split_of_signal h hm hb hg hx (mem_range.mp hi) hh
        exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inl (mem_filter.mpr ⟨hi,ht⟩))))
      exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inr (mem_range.mpr (by omega)))))
    exact mem_union.mpr (Or.inr (mem_filter.mpr ⟨hi,hg⟩))
  have hc := (card_le_card hs).trans
    ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
  rw [card_range] at hc
  exact he.trans (by exact_mod_cast hc)

lemma cutoff_le (h : Band N M s) (hm : m ≤ s) :
    ((cutoff M s m):ℝ) + 2^(m+50*s) ≤ 6*N/(2:ℝ)^s := by
  rw [le_div_iff₀ (by positivity : 0 < (2:ℝ)^s)]
  have h₁ : 2^m*(M+1)*2^s ≤ N := by
    rw [mul_right_comm,←pow_add]
    exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega : m+s ≤ 2*s))).trans h.low
  have h₂ : 2^(m+50*s)*2^s ≤ N := by rw [←pow_add];exact h.fits (by omega)
  exact_mod_cast (show (cutoff M s m + 2^(m+50*s))*2^s ≤ 6*N by unfold cutoff;linarith)

lemma exp_dyad (s : ℕ) : (1:ℝ)/2^s ≤ exp (-(s:ℝ)/48) := by
  have h : (1:ℝ)/2 ≤ exp (-1/48) := by linarith [add_one_le_exp (-1/48)]
  have hp := pow_le_pow_left₀ (by norm_num) h s
  rw [div_pow,one_pow,←exp_nat_mul,show (s:ℝ)*(-1/48)= -s/48 by ring] at hp
  exact hp

theorem window_separation (h : Band N M s) (hm : m ≤ s) (hb : B ≤ m) :
    (N:ℝ)*retain (m-B) (50*s) ≤
      (spread N M (2^m) B).card + 10*N*exp (-(s:ℝ)/48) := by
  have hp : 0 < s := by have := h.base;omega
  have h₀ := prefix_survival (by positivity : 0 < 50*s) (m-B) m N
  have h₁ := signal_sum h hm hb
  have h₂ := cutoff_le h hm
  have h₃ := mul_le_mul_of_nonneg_left (exp_dyad s) (Nat.cast_nonneg (α:=ℝ) N)
  have h₄ := deviation (by positivity : 0 < 24*s) (h.fits (by omega)) s
  have he : loss (24*s) s = exp (-(s:ℝ)/48) := by
    unfold loss
    congr 1
    push_cast
    field_simp
    ring
  rw [he] at h₄
  rw [div_eq_mul_inv] at h₂ h₃
  linarith

end
end CollatzVisits.Passage
