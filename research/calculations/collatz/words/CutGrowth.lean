import CutWindows
import WindowCover

/-!
# More than logarithmically many selected positions

A polynomial horizon permits a slope whose size dominates the logarithm
of that horizon. The first occurrences in disjoint windows can therefore
be charged to disjoint sets of selected positions.
-/

namespace CollatzAlphabet.Novel
open Finset
variable {f : ℕ → ℕ} {seq : ℕ → ℕ → Bool}

theorem RichPrefixes.cost (h : RichPrefixes f seq) (A K : ℕ) :
    ∃ H : ℕ, ∀ {N J x : ℕ} {S : Finset ℕ}, H < N → J^2 ≤ N → x ≤ 2^J →
      Set.InjOn (fun i : ℕ => f^[i] x) (Set.Iio N) →
      BoundsFactors (seq x) N K S → A * Nat.log 2 N < #S := by
  obtain ⟨d,hd⟩ := choose_slope A K
  obtain ⟨R,n₀,hR,hp⟩ := h d
  let E := step d
  have hE : 0 < E := by unfold E step; omega
  refine ⟨2^(4*E*(n₀+2)),?_⟩
  intro N J x S hN hJ hx hi hs
  obtain ⟨k,hk,hlog,hmin,hmax,hend⟩ := window_index (n₀:=n₀) hE hN
  have hm := window_mono E k
  have hJ' : J ≤ window E k 0 :=
    (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp (hJ.trans hmax)
  have local_cost (i : ℕ) (hik : i < k) :
      8*A*E < #(S ∩ Ico (window E k i) (window E k (i+1))) := by
    let n := window E k i
    have hpos : 0 < n := by unfold n window; positivity
    have hni : window E k 0 ≤ n := hm (Nat.zero_le _)
    have hu : R*n + 8*n ≤ window E k (i+1) := by
      rw [← Nat.add_mul,window_next]
      exact Nat.mul_le_mul_right _ hR
    have hn : R*n+8*n ≤ N := hu.trans ((hm hik).trans hend)
    have hsub : Set.Iic (R*n) ⊆ Set.Iio N := by
      intro j hj
      rw [Set.mem_Iic] at hj
      rw [Set.mem_Iio]
      omega
    have hsize : x ≤ 2^n := hx.trans (Nat.pow_le_pow_right (by decide) (hJ'.trans hni))
    have hbig := hp n (hmin.trans hni) x hsize (hi.mono hsub)
    have hle : S ∩ Ico n (R*n+8*n) ⊆ S ∩ Ico (window E k i) (window E k (i+1)) := by
      intro j hj
      obtain ⟨hS,hj⟩ := mem_inter.mp hj
      obtain ⟨hl,hr⟩ := mem_Ico.mp hj
      exact mem_inter.mpr ⟨hS,mem_Ico.mpr ⟨hl,hr.trans_le hu⟩⟩
    by_contra! hsmall
    have hc := (card_le_card hle).trans hsmall
    have hb := (Nat.mul_le_mul_left (K+1) (Nat.add_le_add_right hc 1)).trans hd
    exact hbig.not_ge ((hs n (R*n) hpos hn).trans (Nat.mul_le_mul_right _ hb))
  apply lt_of_lt_of_le _ (sum_windows S (window E k) hm _ k local_cost)
  have hh := Nat.mul_le_mul_left A hlog.le
  rw [show (8*A*E+1)*k = A*(8*E*k)+k by ring]
  omega

end CollatzAlphabet.Novel
