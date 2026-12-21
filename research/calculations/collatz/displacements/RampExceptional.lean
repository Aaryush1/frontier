import RampPacking
import RampMetricTail
/-!
# Few gaps have low synchronization cost

The same small exception set works at every deadline and for every
allowed physical sample. It can be constructed from a single finite
dyadic average without computing the limiting length.
-/
open Finset Real CollatzConjecture
namespace CollatzVisits.Twins
noncomputable section

def cheap (J M : ℕ) (u : ℕ → ℕ) :=
  (range (2^J)).filter (fun j => 10*run J height (0,u j) ≤ M)

variable {J M h n a d L : ℕ} {u : ℕ → ℕ} {f : ℕ → ℕ}

theorem cheap_count {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (hm : 0 < M) (hu : line u)
    (J : ℕ) : ((cheap J M u).card:ℝ)*p^(M^2) ≤ 2*(1+p)^J :=
  packing hp hp' hm J u hu _ (filter_subset _ _) (fun _ h => (mem_filter.mp h).2)

lemma cheap_miss (hj : h < 2^J) (hb : h ∉ cheap J M u) :
    (M:ℝ) < 10*run J height (0,u h) :=
  lt_of_not_ge (fun h' => hb (mem_filter.mpr ⟨mem_range.mpr hj,h'⟩))

lemma count_example (hm : 0 < M) (hu : line u) (hj : 64*M^2 ≤ J) :
    ((cheap J M u).card:ℝ) ≤ 2*(9/8)^J := by
  have h := cheap_count (by norm_num : (0:ℝ) ≤ 1/16) (by norm_num) hm hu J
  have h1 : (16:ℝ)^(M^2) ≤ (18/17)^J := by
    have hh : (16:ℝ) ≤ (18/17)^64 := by norm_num
    apply (pow_le_pow_left₀ (by norm_num) hh (M^2)).trans
    rw [← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) hj
  have hh := mul_le_mul_of_nonneg_right h (by positivity : (0:ℝ) ≤ 16^(M^2))
  rw [mul_assoc _ ((1/16:ℝ)^(M^2)),← mul_pow,show (1/16:ℝ)*16=1 by norm_num,
    one_pow,mul_one] at hh
  apply hh.trans
  apply (mul_le_mul_of_nonneg_left h1 (by positivity : (0:ℝ) ≤ 2*(1+1/16)^J)).trans
  rw [mul_assoc,← mul_pow,show ((1+1/16:ℝ)*(18/17))=9/8 by norm_num]

lemma height_to_physical (hf : f = T ∨ f = collatzStep) (hd : Odd d)
    (hL : 2*(h+2^(n+1)) ≤ L) (J : ℕ) :
    run J height (0,h) * L ≤ 8 * √((n:ℝ)+J+1) * failures f n a d h L := by
  have he := (height_times (Nat.le_add_left J (n+1)) (0,h)).trans (first_le _ _)
  have hs : √((floorH (0,h))^2+3*((n+1+J:ℕ):ℝ)) ≤ 2*√((n:ℝ)+J+1) := by
    rw [sqrt_le_iff,mul_pow,sq_sqrt (by positivity : (0:ℝ) ≤ n+J+1)]
    have hh : floorH (0,h) = 1 := by simp [floorH,height]
    rw [hh]
    push_cast
    exact ⟨by positivity,by linarith [Nat.cast_nonneg (α:=ℝ) n,Nat.cast_nonneg (α:=ℝ) J]⟩
  have hx : run J height (0,h) ≤ chance (n+1) h * (2*√((n:ℝ)+J+1)) :=
    he.trans (mul_le_mul (alive_anti (Nat.le_add_right _ _) _) hs
      (sqrt_nonneg _) (run_nonneg _ live_nonneg _))
  apply (mul_le_mul_of_nonneg_right hx (Nat.cast_nonneg L)).trans
  linarith [mul_le_mul_of_nonneg_left (lower_from_chance (a:=a) hf hd hL)
    (sqrt_nonneg ((n:ℝ)+J+1))]

lemma choose_M (hJ : 64 ≤ J) :
    ∃ M : ℕ, 0 < M ∧ 64*M^2 ≤ J ∧ √(J:ℝ) ≤ 16*M := by
  let M := Nat.sqrt (J/64)
  have hp : 1 ≤ M := Nat.le_sqrt'.mpr (by norm_num;omega)
  have hx : M^2 ≤ J/64 := Nat.le_sqrt'.mp le_rfl
  have hy : J/64 < (M+1)^2 := Nat.lt_succ_sqrt' _
  have hz : J ≤ (16*M)^2 := by nlinarith [show J ≤ 64*(J/64)+63 by omega]
  exact ⟨M,hp,by omega,sqrt_le_iff.mpr ⟨by positivity,by exact_mod_cast hz⟩⟩

theorem typical_gaps (hJ : 64 ≤ J) (hu : line u) :
    ∃ A : Finset ℕ, A ⊆ range (2^J) ∧ (A.card:ℝ) ≤ 2*(9/8)^J ∧
    ∀ j < 2^J, j ∉ A → √(J:ℝ) ≤ 160*tau (u j) ∧
      ∀ f : ℕ → ℕ, f = T ∨ f = collatzStep → ∀ n a d L : ℕ,
      Odd d → 2*(u j+2^(n+1)) ≤ L →
      √(J:ℝ)*L ≤ 1280 * √((n:ℝ)+J+1) * failures f n a d (u j) L := by
  obtain ⟨M,hm,hj,hx⟩ := choose_M hJ
  refine ⟨cheap J M u,filter_subset _ _,count_example hm hu hj,fun j hj' ha => ?_⟩
  have h : √(J:ℝ) ≤ 160*run J height (0,u j) := by linarith [cheap_miss hj' ha]
  constructor
  · unfold tau
    linarith [le_limit J (0,u j)]
  intro f hf n a d L hd hL
  linarith [mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α:=ℝ) L),
    height_to_physical (a:=a) hf hd hL J]

end
end CollatzVisits.Twins
