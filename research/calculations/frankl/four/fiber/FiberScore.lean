import fiber.FiberBalance
import fiber.FiberZero

/-!
# Local inequality on a four-coordinate fibre

For nonempty roots use the small aggregate count certificate. Without
roots, sum the per-row bound, using union closure to compensate distinct
pairs through the light set. A fibre consisting only of the top has no
positive contribution.
-/

namespace FranklFiber
open Finset
open scoped Classical
noncomputable section

variable {n : Type*} [DecidableEq n]
variable {x l u h s : Finset n} {F : Finset (Finset n)} {p : n}

def nearTop (x : Finset n) (F : Finset (Finset n)) (l : Finset n) :=
  #(l.filter fun p ↦ x.erase p ∈ F)

theorem Valid.nearTop_eq (v : Valid x F l u h) :
    nearTop x F l = ∑ s ∈ F, if #s=3 then #(l \ s) else 0 := by
  calc
    _ = ∑ p ∈ l, ∑ s ∈ F, if s=x.erase p then (1:ℕ) else 0 := by
      simp only [sum_ite_eq',sum_boole,Nat.cast_id,nearTop]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro s hs
      have hsx := v.sub s hs
      have eq : ∀ p ∈ l, s=x.erase p ↔ #s=3 ∧ p ∉ s := by
        intro p hp
        constructor
        · intro he
          rw [he]
          exact ⟨by rw [card_erase_of_mem (v.lights hp),v.four], notMem_erase _ _⟩
        · rintro ⟨sc,ps⟩
          apply eq_of_subset_of_card_le (subset_erase.mpr ⟨hsx,ps⟩)
          rw [card_erase_of_mem (v.lights hp),v.four,sc]
      by_cases he : #s=3
      · rw [if_pos he]
        have e : (l.filter fun p ↦ s=x.erase p) = l \ s := by
          ext p
          by_cases hp : p ∈ l
          · simp [hp,eq p hp,he]
          · simp [hp]
        rw [sum_boole,Nat.cast_id,e]
      · rw [if_neg he]
        exact sum_eq_zero fun p hp ↦ if_neg fun e ↦ he ((eq p hp).mp e).1

local notation "α₀" => lightNum #l #u
local notation "β₀" => heavyNum #l #u #h
local notation "P₀" => ZeroRow.Data.pair (rowData x l u h x)
local notation "S₀" => ZeroRow.Data.sole (rowData x l u h x)
local notation "H₀" => heavy x l u

theorem Valid.row_bound (v : Valid x F l u h) (hs : s ∈ F) :
    2*α₀*#(l \ s) + 2*β₀*#(H₀ \ s) + 180*(if #s=3 then #(l \ s) else 0) +
        (if l ⊆ s ∧ #s=3 then 2*P₀ else 0) + (if s=x then P₀+S₀ else 0) ≤
    α₀*#l + β₀*#H₀ + 180*#(l \ s) + (if s=l then S₀ else 0) +
        (if l ⊆ s ∧ #s=2 then P₀ else 0) := by
  have a := v.row_ok hs
  unfold ZeroRow.Data.lhs ZeroRow.Data.rhs at a
  rw [v.d_count hs] at a
  have hle : #s ≤ 4 := (card_le_card (v.sub s hs)).trans v.four.le
  have h0 : 4-#s=0 ↔ s=x := by
    constructor
    · intro e
      exact eq_of_subset_of_card_le (v.sub s hs) (by rw [v.four]; omega)
    · rintro rfl
      rw [v.four]
  have h1 : 4-#s=1 ↔ #s=3 := by omega
  have h2 : 4-#s=2 ↔ #s=2 := by omega
  have h3 : #(l \ s)=0 ↔ l ⊆ s := by rw [card_eq_zero,sdiff_eq_empty_iff_subset]
  have ep : (rowData x l u h s).pair = P₀ := rfl
  have es : (rowData x l u h s).sole = S₀ := rfl
  rw [ep,es] at a
  change 2*α₀*#(l \ s) + 2*β₀*#(H₀ \ s) +
      (if #(l \ s)=0 ∧ 4-#s=1 then 2*P₀ else 0) + (if 4-#s=0 then P₀+S₀ else 0) ≤
    α₀*#l + β₀*#H₀ + 180*(if 4-#s=1 then 0 else #(l \ s)) +
      (if #(l \ s)=0 ∧ #(H₀ \ s)=#H₀ ∧ #(u \ s)=#u then S₀ else 0) +
      (if #(l \ s)=0 ∧ 4-#s=2 then P₀ else 0) at a
  simp only [v.sole_iff hs] at a
  simp only [h0,h1,h2,h3] at a
  by_cases he : #s=3
  · rw [if_pos he] at a ⊢
    omega
  · rw [if_neg he] at a ⊢
    omega

theorem layer_sum (F : Finset (Finset n)) (l : Finset n) (j r : ℕ) :
    (∑ s ∈ F, if l ⊆ s ∧ #s=j then r else 0) = #(layer F l j)*r := by
  rw [←sum_filter,sum_const,smul_eq_mul]
  rfl

theorem Valid.aggregate_rows (v : Valid x F l u h) :
    2*α₀*misses F l + 2*β₀*misses F H₀ + 180*nearTop x F l ≤
      #F*(α₀*#l + β₀*#H₀) + 180*misses F l := by
  have a := sum_le_sum (fun _ hs ↦ v.row_bound hs)
  simp only [sum_add_distrib, ←mul_sum, ←misses_diag, ←v.nearTop_eq,
    layer_sum, sum_ite_eq', if_pos v.top, sum_const,smul_eq_mul] at a
  have h1 : P₀ * #(layer F l 2) ≤ P₀ * (2*#(layer F l 3)+1) :=
    Nat.mul_le_mul_left P₀ v.layer_bound
  have h2 : (if l ∈ F then S₀ else 0) ≤ S₀ := by split <;> omega
  rw [mul_add]
  linarith only [a,h1,h2]

theorem Valid.rootless (v : Valid x F l u h) (hr : ¬(roots x F).Nonempty) :
    balance x F l u h + adjustment x F l u h ≤ 0 := by
  have hb : balance x F l u h = 0 := if_neg fun he ↦ hr he.1
  have ht : (∑ p ∈ l, ((1 + flag (roots x F) p)*FranklFiber.top x F p - toggles F p)) =
      (nearTop x F l:ℚ) - misses F l := by
    calc
      _ = ∑ p ∈ l, ((if x.erase p ∈ F then (1:ℚ) else 0) - missing F p) := by
        apply sum_congr rfl
        intro p hp
        have hn : p ∉ roots x F := fun e ↦ hr ⟨p,e⟩
        simp only [flag,if_neg hn,add_zero,one_mul,v.toggles_light hp hn,FranklFiber.top]
      _ = _ := by rw [sum_sub_distrib,sum_boole,←Nat.cast_sum]; rfl
  have a := Nat.cast_le (α:=ℚ) |>.mpr v.aggregate_rows
  push_cast at a
  rw [hb,adjustment,v.coefficients,ht]
  linarith only [a]

theorem Valid.no_proper (v : Valid x F l u h) (hn : ¬(F.erase x).Nonempty) :
    balance x F l u h + adjustment x F l u h ≤ 0 := by
  have top_only : ∀ s ∈ F, s=x := fun s hs ↦ by
    by_contra ne
    exact hn ⟨s,mem_erase.mpr ⟨ne,hs⟩⟩
  have hl : losses x F = ∅ := by
    refine eq_empty_of_forall_notMem fun p hp ↦ ?_
    obtain ⟨px,s,hs,np⟩ := mem_filter.mp hp
    exact np ((top_only s hs).symm ▸ px)
  have hb : balance x F l u h = 0 := by
    simp [balance,enabled,hl]
  rw [hb,zero_add,adjustment]
  apply add_nonpos
  · apply sum_nonpos
    intro p hp
    rw [deficit_sub_locks]
    have he : missing F p = 0 := by
      apply card_eq_zero.mpr
      apply eq_empty_of_forall_notMem
      intro s hs
      exact (mem_filter.mp hs).2 ((top_only s (mem_filter.mp hs).1).symm ▸ hp)
    rw [he,Nat.cast_zero,mul_zero,zero_sub]
    exact mul_nonpos_of_nonneg_of_nonpos (coeff_nonneg _ _ _ _) (by simp)
  · apply mul_nonpos_of_nonneg_of_nonpos (by norm_num)
    apply sum_nonpos
    intro p hp
    have ht : FranklFiber.top x F p = 0 := by
      unfold FranklFiber.top
      exact if_neg fun he ↦ notMem_erase p x (by rw [top_only _ he]; exact v.lights hp)
    rw [ht,mul_zero,zero_sub]
    unfold toggles
    simp

/-- The local fibre score is nonpositive for every admissible trace family. -/
theorem score_nonpos {x : Finset n} {F : Finset (Finset n)} {l u h : Finset n}
    (hv : Valid x F l u h) :
    balance x F l u h + adjustment x F l u h ≤ 0 := by
  by_cases hn : (F.erase x).Nonempty
  · by_cases hr : (roots x F).Nonempty
    · exact hv.score_with_root hn hr
    · exact hv.rootless hr
  · exact hv.no_proper hn

end
end FranklFiber
