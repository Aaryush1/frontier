import study.Prices

/-!
# Constant per-petal weights for a triple with just one intersection

A petal disjoint from the others takes 9/25. Each of the remaining two
takes 8/25. The only nonempty code counted twice is the common singleton.
-/

namespace FranklFour.High.Fork
open Finset
open scoped Classical
noncomputable section

def lone : Cell := {1,2,3}
def sideL : Cell := {0,4,5}
def sideR : Cell := {0,6,7}
def star : Finset Cell := {lone,sideL,sideR}

def w (e : Cell) : ℚ := if e = lone then 9/25 else 8/25

def cost (R : Cell) := ∑ e ∈ star.filter (fun e => R ⊆ e), w e

lemma amount : (∑ e ∈ star, w e) = 1 := by
  rw [star,sum_insert (by decide),sum_insert (by decide),sum_singleton]
  norm_num [w,show sideL ≠ lone by decide,show sideR ≠ lone by decide]

lemma formula (R : Cell) : cost R =
    (if R ⊆ lone then 9/25 else 0) + ((if R ⊆ sideL then 8/25 else 0) +
      (if R ⊆ sideR then 8/25 else 0)) := by
  rw [cost,sum_filter,star,sum_insert (by decide),sum_insert (by decide),sum_singleton]
  simp [w,show sideL ≠ lone by decide,show sideR ≠ lone by decide]

variable {R : Cell}

lemma away (hr : R.Nonempty) (ha : R ≠ {0}) :
    cost R ≤ 9/25 ∧ (Disjoint R lone → cost R ≤ 8/25) := by
  have h0 : ¬(R ⊆ sideL ∧ R ⊆ sideR) := by
    intro h
    have hsub := (subset_inter h.1 h.2).trans (show sideL ∩ sideR ⊆ {(0:Point)} by decide)
    exact ha (eq_of_subset_of_card_le hsub (by rw [card_singleton];exact card_pos.mpr hr))
  obtain ⟨a,ha⟩ := hr
  rw [formula]
  by_cases hl : R ⊆ lone
  · have hL : ¬R ⊆ sideL := fun hx =>
      disjoint_left.mp (show Disjoint lone sideL by decide) (hl ha) (hx ha)
    have hR : ¬R ⊆ sideR := fun hx =>
      disjoint_left.mp (show Disjoint lone sideR by decide) (hl ha) (hx ha)
    have hd : ¬Disjoint R lone := fun hd => disjoint_left.mp hd ha (hl ha)
    norm_num [hl,hL,hR,hd]
  rw [if_neg hl]
  by_cases hL : R ⊆ sideL
  · have hR : ¬R ⊆ sideR := fun hx => h0 ⟨hL,hx⟩
    norm_num [hL,hR]
  rw [if_neg hL]
  split <;> norm_num

lemma center : cost {0} = 16/25 := by
  rw [formula,if_neg (by decide),if_pos (by decide),if_pos (by decide)]
  norm_num

lemma mixed {a : Point} (ha : a ∈ lone) : cost {0,a} = 0 := by
  have hl : ¬({0,a}:Cell) ⊆ lone := fun h => (show (0:Point) ∉ lone by decide)
    (h (mem_insert_self _ _))
  have hL : ¬({0,a}:Cell) ⊆ sideL := fun h =>
    disjoint_left.mp (show Disjoint lone sideL by decide) ha (h (by simp))
  have hR : ¬({0,a}:Cell) ⊆ sideR := fun h =>
    disjoint_left.mp (show Disjoint lone sideR by decide) ha (h (by simp))
  simp [formula,hl,hL,hR]

lemma inherited {U : Cell} {h : Point → Option Point}
    (hm : Marked star U h) (hu : 0 ∈ U) : h 0 = none := by
  cases he : h 0 with
  | none => rfl
  | some a =>
    obtain ⟨ha,ne⟩ := (hm 0 hu sideL (by decide) (by decide)).2.2 a he
    obtain ⟨hb,_⟩ := (hm 0 hu sideR (by decide) (by decide)).2.2 a he
    have ht : a ∈ sideL ∩ sideR := mem_inter.mpr ⟨ha,hb⟩
    rw [show sideL ∩ sideR = {(0:Point)} by decide,mem_singleton] at ht
    exact (ne ht).elim

lemma budget_one (E : Finset Cell) (c d : ℚ) (hd : 0 ≤ d) (hc : 16/25 ≤ c+d)
    (hs : ∀ R ∈ E, R ≠ {0} → cost R ≤ c) :
    (∑ R ∈ E, cost R) ≤ E.card * c + d := by
  apply le_trans (b:=∑ R ∈ E, (c + if R = {0} then d else 0))
  · refine sum_le_sum fun R hR => ?_
    by_cases he : R = {0}
    · rw [if_pos he,he,center]
      exact hc
    rw [if_neg he,add_zero]
    exact hs _ hR he
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,sum_ite_eq']
  split <;> linarith

end
end FranklFour.High.Fork
