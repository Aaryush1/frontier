import CutGrowth

/-!
# Growth relative to the bit budget of the initial integer

Rescale all geometric windows by J+1. The observation horizon may then
be as short as a sufficiently large constant times the input bit budget.
The lower bound is measured by the logarithm of their ratio.
-/

namespace CollatzAlphabet.Novel
open Finset
variable {f : ℕ → ℕ} {seq : ℕ → ℕ → Bool}

theorem RichPrefixes.relative_cost (h : RichPrefixes f seq) (A K : ℕ) :
    ∃ H : ℕ, ∀ {N J x : ℕ} {S : Finset ℕ}, H*(J+1) < N → x ≤ 2^J →
      Set.InjOn (fun i : ℕ => f^[i] x) (Set.Iio N) →
      BoundsFactors (seq x) N K S → A * Nat.log 2 (N/(J+1)) < #S := by
  obtain ⟨d,hd⟩ := choose_slope A K
  obtain ⟨R,n₀,hR,hp⟩ := h d
  let E := step d
  have hE : 0 < E := by unfold E step; omega
  refine ⟨2^(4*E*(n₀+2))+1,?_⟩
  intro N J x S hN hx hi hs
  have hM : 2^(4*E*(n₀+2)) < N/(J+1) :=
    (Nat.le_div_iff_mul_le (Nat.succ_pos J)).mpr hN.le
  obtain ⟨k,hk,hlog,hmin,_,hend⟩ := window_index (n₀:=n₀) hE hM
  let W (i : ℕ) := window E k i * (J+1)
  have hm : Monotone W := fun _ _ hij ↦ Nat.mul_le_mul_right _ (window_mono E k hij)
  have hlast : W k ≤ N := (Nat.le_div_iff_mul_le (Nat.succ_pos J)).mp hend
  have local_cost (i : ℕ) (hik : i < k) :
      8*A*E < #(S ∩ Ico (W i) (W (i+1))) := by
    have hpos : 0 < window E k i := by unfold window; positivity
    have hJ : J+1 ≤ W i := Nat.le_mul_of_pos_left _ hpos
    have hni : n₀ ≤ W i :=
      (hmin.trans (window_mono E k (Nat.zero_le i))).trans (Nat.le_mul_of_pos_right _ (by omega))
    have hu : R*W i + 8*W i ≤ W (i+1) := by
      unfold W
      rw [← Nat.add_mul,window_next,Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ hR
    have hn : R*W i+8*W i ≤ N := hu.trans ((hm hik).trans hlast)
    have hsub : Set.Iic (R*W i) ⊆ Set.Iio N := by
      intro j hj
      rw [Set.mem_Iic] at hj
      rw [Set.mem_Iio]
      omega
    have hsize : x ≤ 2^(W i) := hx.trans (Nat.pow_le_pow_right (by decide) (by omega))
    have hbig := hp (W i) hni x hsize (hi.mono hsub)
    have hle : S ∩ Ico (W i) (R*W i+8*W i) ⊆ S ∩ Ico (W i) (W (i+1)) := by
      intro j hj
      obtain ⟨hS,hj⟩ := mem_inter.mp hj
      obtain ⟨hl,hr⟩ := mem_Ico.mp hj
      exact mem_inter.mpr ⟨hS,mem_Ico.mpr ⟨hl,hr.trans_le hu⟩⟩
    by_contra! hsmall
    have hc := (card_le_card hle).trans hsmall
    have hb := (Nat.mul_le_mul_left (K+1) (Nat.add_le_add_right hc 1)).trans hd
    exact hbig.not_ge ((hs (W i) (R*W i) (by omega) hn).trans (Nat.mul_le_mul_right _ hb))
  apply lt_of_lt_of_le _ (sum_windows S W hm _ k local_cost)
  have hh := Nat.mul_le_mul_left A hlog.le
  rw [show (8*A*E+1)*k = A*(8*E*k)+k by ring]
  omega

end CollatzAlphabet.Novel
