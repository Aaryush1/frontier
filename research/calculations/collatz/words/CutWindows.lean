import ScalePrefix

/-!
# Disjoint observation intervals approaching a finite horizon

The lower endpoint of every interval is at least the square root of
the final horizon. This allows a finite injectivity assumption and
initial values whose logarithms grow as fast as that square root.
-/

namespace CollatzAlphabet.Novel
open Finset

private lemma square_exp (d : ℕ) (h : 4 ≤ d) : d^2 ≤ 2^d := by
  induction d, h using Nat.le_induction with
  | base => decide
  | succ d hd ih =>
    rw [pow_succ (2:ℕ) d]
    nlinarith

lemma choose_slope (A K : ℕ) :
    ∃ d : ℕ, (K+1)*(8*A*step d+1) ≤ 2^d := by
  let d := 4+(K+1)*(8*A*52+1)
  have hd : 4 ≤ d := Nat.le_add_right _ _
  have he : step d ≤ 52*d := by unfold step; omega
  refine ⟨d, le_trans ?_ (square_exp d hd)⟩
  calc
    _ ≤ (K+1)*((8*A*52+1)*d) := by
      apply Nat.mul_le_mul_left
      rw [Nat.add_mul,one_mul,Nat.mul_assoc (8*A) 52 d]
      exact Nat.add_le_add (Nat.mul_le_mul_left _ he) (by omega)
    _ ≤ d^2 := by
      rw [← Nat.mul_assoc,sq]
      exact Nat.mul_le_mul_right _ (Nat.le_add_left _ 4)

def window (E k i : ℕ) := 2^(E*(3*k+i))

lemma window_mono (E k : ℕ) : Monotone (window E k) := by
  intro i j hij
  exact Nat.pow_le_pow_right (by decide)
    (Nat.mul_le_mul_left _ (Nat.add_le_add_left hij _))

lemma window_next (E k i : ℕ) : window E k (i+1) = 2^E*window E k i := by
  unfold window
  rw [← pow_add]
  congr 1
  ring

lemma window_index {E N n₀ : ℕ} (hE : 0 < E)
    (hN : 2^(4*E*(n₀+2)) < N) :
    ∃ k : ℕ, 0 < k ∧ Nat.log 2 N < 8*E*k ∧ n₀ ≤ window E k 0 ∧
      N ≤ (window E k 0)^2 ∧ window E k k ≤ N := by
  let k := Nat.log 2 N / (4*E)
  have h4 : 0 < 4*E := by omega
  have hl := Nat.le_log_of_pow_le (by decide : 1 < 2) hN.le
  have hk : n₀+2 ≤ k := (Nat.le_div_iff_mul_le h4).mpr (by rwa [Nat.mul_comm])
  have hdiv : Nat.log 2 N % (4*E) + 4*E*k = Nat.log 2 N := Nat.mod_add_div _ _
  have hmod := Nat.mod_lt (Nat.log 2 N) h4
  have hk' := Nat.mul_le_mul_left E (show 2 ≤ k by omega)
  refine ⟨k,by omega,by nlinarith only [hdiv,hmod,hk',hE],?_,?_,?_⟩
  · apply le_trans (show n₀ ≤ k by omega)
    apply Nat.lt_two_pow_self.le.trans
    exact Nat.pow_le_pow_right (by decide)
      ((by omega : k ≤ 3*k+0).trans (Nat.le_mul_of_pos_left _ hE))
  · apply (Nat.lt_pow_succ_log_self (by decide : 1 < 2) N).le.trans
    unfold window
    rw [← pow_mul]
    apply Nat.pow_le_pow_right (by decide)
    nlinarith only [hdiv,hmod,hk',hE]
  · apply le_trans _ (Nat.pow_log_le_self 2 (ne_of_gt ((Nat.zero_le _).trans_lt hN)))
    apply Nat.pow_le_pow_right (by decide)
    rw [show E*(3*k+k)=4*E*k by ring]
    omega

lemma sum_windows (S : Finset ℕ) (F : ℕ → ℕ) (hF : Monotone F) (M k : ℕ)
    (h : ∀ i < k, M < #(S ∩ Ico (F i) (F (i+1)))) : (M+1)*k ≤ #S := by
  have aux (j : ℕ) (hj : j ≤ k) : (M+1)*j ≤ #(S ∩ Iio (F j)) := by
    induction j with
    | zero => simp
    | succ j ih =>
      have hd : Disjoint (S ∩ Iio (F j)) (S ∩ Ico (F j) (F (j+1))) := by
        apply disjoint_left.mpr
        intro c hc hc'
        exact (mem_Iio.mp (mem_inter.mp hc).2).not_ge (mem_Ico.mp (mem_inter.mp hc').2).1
      have hs : (S ∩ Iio (F j)) ∪ (S ∩ Ico (F j) (F (j+1))) ⊆ S ∩ Iio (F (j+1)) := by
        intro c hc
        apply mem_inter.mpr
        rcases mem_union.mp hc with hc|hc
        · obtain ⟨hc,hu⟩ := mem_inter.mp hc
          exact ⟨hc,mem_Iio.mpr ((mem_Iio.mp hu).trans_le (hF (Nat.le_succ _)))⟩
        obtain ⟨hc,hu⟩ := mem_inter.mp hc
        exact ⟨hc,mem_Iio.mpr (mem_Ico.mp hu).2⟩
      have hh := card_le_card hs
      rw [card_union_of_disjoint hd] at hh
      rw [Nat.mul_succ]
      exact (Nat.add_le_add (ih (by omega)) (h j hj)).trans hh
  exact (aux k le_rfl).trans (card_le_card inter_subset_left)

end CollatzAlphabet.Novel
