import FiveEdges
import FiveAtoms

/-!
# Rootless score of one point

Express the scaled spread as a sum over nonempty rows minus the
empty row's cost. Combine the fixed and rowwise sender and toggle
estimates before summing over points.
-/

namespace FranklFive.M
open Finset
noncomputable section
open scoped Classical

variable {n : Type*} [DecidableEq n] {x U D y z : Finset n} {Y : Finset (Finset n)}
  {h : n → n} {f : n → ℕ} {s : Shape} {p : n} {i l u : ℕ}

def visible (s : Shape) (l i : ℕ) : ℚ := if l &&& s.axis i != 0 then s.pin i else 0
def isolated (s : Shape) (y i : ℕ) : ℚ :=
  if y = bit i then (s.pin i : ℚ) + s.edge i else 0
def deltaAt (s : Shape) (l u y i : ℕ) : ℚ :=
  2 * (if y.testBit i then (s.cost i : ℚ) else 0) + isolated s y i + atAward s l y i -
    ((s.cost i : ℚ) + atCut s u y i + borderAt s l y i)

lemma Label.pin_eq (lab : Label s x U h f) (px : p ∈ x) :
    (s.pin (f p) : ℚ) = 60 * deduction U p := by
  simp only [Shape.pin,deduction,lab.sub _ px]
  split <;> norm_num

lemma Label.visible_le (lab : Label s x U h f) (v : Valid x Y U D h)
    (a : View (codes f Y) l u) (px : p ∈ x) :
    visible s l (f p) ≤ if SeenIn Y p then 60 * deduction U p else 0 := by
  rw [visible,←lab.pin_eq px]
  split
  · rename_i e
    rw [if_pos (lab.visited v a px (bne_iff_ne.mp e))]
  split <;> simp

lemma Label.isolated_eq (lab : Label s x U h f) (v : Valid x Y U D h) (px : p ∈ x) :
    (∑ y ∈ Rest Y, isolated s (code f y) (f p)) =
      (60 * deduction U p + 60 * toll U p) * vtop Y p := by
  calc
    _ = ∑ y ∈ Rest Y, if y = {p} then (s.pin (f p) : ℚ) + s.edge (f p) else 0 := by
      refine sum_congr rfl ?_
      intro y hy
      simp only [isolated,lab.bit_row px (rest_sub v hy)]
    _ = _ := by
      rw [sum_ite_eq',lab.pin_eq px,lab.edge_toll px]
      simp [vtop,rest_mem]

lemma spread_count (v : Valid x Y U D h) (p : n) :
    (spread Y p) = 2 * ((Rest Y).filter (p ∈ ·)).card - (Rest Y).card - (1 : ℚ) := by
  have eq : ((Rest Y).filter (p ∈ ·)) = Y.filter (p ∈ ·) := by
    ext y
    simp only [mem_filter,rest_mem]
    exact ⟨fun e => ⟨e.1.1,e.2⟩,fun e => ⟨⟨e.1,⟨_,e.2⟩⟩,e.2⟩⟩
  have r : ((Rest Y).card : ℚ) + 1 = Y.card := by
    exact_mod_cast card_erase_add_one v.zero
  have c : ((Y.filter (p ∈ ·)).card : ℚ) + (Y.filter (p ∉ ·)).card = Y.card := by
    exact_mod_cast card_filter_add_card_filter_not (s:=Y) (p ∈ ·)
  rw [eq,spread]
  linarith only [r,c]

lemma Label.spread_eq (lab : Label s x U h f) (v : Valid x Y U D h) (px : p ∈ x) :
    (∑ y ∈ Rest Y, 2 * (if (code f y).testBit (f p) then (s.cost (f p) : ℚ) else 0)) -
      (∑ _ ∈ Rest Y, (s.cost (f p) : ℚ)) - s.cost (f p) =
        60 * alpha x U ∅ h p * spread Y p := by
  have eq : (∑ y ∈ Rest Y, if (code f y).testBit (f p) then (s.cost (f p) : ℚ) else 0) =
      ∑ y ∈ Rest Y, if p ∈ y then (s.cost (f p) : ℚ) else 0 := by
    refine sum_congr rfl ?_
    intro y hy
    simp only [lab.inj.at_point (rest_sub v hy) px]
  rw [←mul_sum,eq,←sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,
    lab.role_alpha px,spread_count v]
  ring

lemma soft_eq (Y : Finset (Finset n)) (U : Finset n) (p : n) :
    60 * soft Y U p = 60 * bid U p * degree Y p +
      (60 * deduction U p + 60 * toll U p) * vtop Y p + 60 * toll U p * vtop Y p -
      (if SeenIn Y p then 60 * deduction U p else 0) -
      if SeenIn Y p ∧ {p} ∉ Y ∧ 0 < degree Y p then 60 * rebate U p else 0 := by
  by_cases pt : {p} ∈ Y
  · have se : SeenIn Y p := ⟨_,pt,mem_singleton_self _⟩
    simp [soft,vtop,pt,se]
    ring
  by_cases se : SeenIn Y p
  · by_cases m : 0 < degree Y p <;> simp [soft,vtop,pt,se,m] <;> ring
  simp [soft,vtop,pt,se]
  ring

lemma Label.point_le (lab : Label s x U h f) (v : Valid x Y U ∅ h)
    (a : View (codes f Y) l u) (px : p ∈ x) :
    60 * (soft Y U p + adj x Y U ∅ h p) ≤
      (∑ y ∈ Rest Y, deltaAt s l u (code f y) (f p)) - (s.cost (f p) : ℚ) -
        visible s l (f p) := by
  simp only [deltaAt,sum_add_distrib,sum_sub_distrib]
  rw [adj,mul_add,soft_eq]
  linarith only [lab.visible_le v a px,lab.spread_eq v px,lab.isolated_eq v px,
    lab.border_le v a px,lab.award_le v a px,lab.cut_le v a px]

end
end FranklFive.M
#print axioms FranklFive.M.Label.point_le
