import FiveEncode

/-!
# The lower bound on toggle pairs

At a leaf we count an edge if at least one endpoint is mandatory.
A mandatory lower endpoint is counted at the upper endpoint. Otherwise
a mandatory upper endpoint is counted at the lower endpoint. The map to
the upper endpoint is therefore injective.
-/

namespace FranklFive.M
open Finset
noncomputable section
open scoped Classical

variable {n : Type*} [DecidableEq n] {x U D y z : Finset n} {Y : Finset (Finset n)}
  {h : n → n} {f : n → ℕ} {s : Shape} {p : n} {i l u : ℕ}

def neighbor (l y i : ℕ) := l.testBit (y ^^^ bit i) && (y.testBit i || !l.testBit y)

def turn (p : n) (y : Finset n) := if p ∈ y then y.erase p else insert p y
def counted (f : n → ℕ) (l : ℕ) (p : n) (y : Finset n) :=
  neighbor l (code f y) (f p) = true

lemma Inject.turn_code (inj : Inject x f) (sy : y ⊆ x) (px : p ∈ x) :
    code f (turn p y) = code f y ^^^ bit (f p) := by
  unfold turn
  split
  · exact inj.erase sy ‹p ∈ y›
  rename_i np
  have e := inj.erase (insert_subset px sy) (mem_insert_self p y)
  rw [erase_insert np] at e
  rw [e,Nat.xor_assoc]
  simp

lemma turn_subset (px : p ∈ x) (sy : y ⊆ x) : turn p y ⊆ x := by
  unfold turn
  split
  · exact (erase_subset _ _).trans sy
  exact insert_subset px sy

lemma Label.edge_end (lab : Label s x U h f) (v : Valid x Y U D h) (a : View (codes f Y) l u)
    (px : p ∈ x) (hy : y ∈ Rest Y) (e : counted f l p y) :
    insert p y ∈ Y ∧ (insert p y).erase p ∈ Rest Y := by
  have sy := rest_sub v hy
  have ht : turn p y ∈ Rest Y := by
    apply lab.known_mem v a (turn_subset px sy)
    rw [lab.inj.turn_code sy px]
    rw [counted,neighbor,Bool.and_eq_true] at e
    exact e.1
  by_cases py : p ∈ y
  · rw [insert_eq_of_mem py]
    exact ⟨(rest_mem.mp hy).1,by simpa only [turn,if_pos py] using ht⟩
  rw [erase_insert py]
  exact ⟨(rest_mem.mp (show insert p y ∈ Rest Y by simpa only [turn,if_neg py] using ht)).1,hy⟩

lemma Label.edge_cross (lab : Label s x U h f) (v : Valid x Y U D h)
    (px : p ∈ x) (hy : y ∈ Rest Y) (ey : counted f l p y)
    (ez : counted f l p z) (py : p ∈ y) (pz : p ∉ z)
    (eq : insert p y = insert p z) (sz : z ⊆ x) : False := by
  have e : y.erase p = z := by
    rw [insert_eq_of_mem py] at eq
    rw [eq,erase_insert pz]
  rw [counted,neighbor,Bool.and_eq_true] at ey ez
  have he := ey.1
  rw [←lab.inj.erase (rest_sub v hy) py,e] at he
  have hu := ez.2
  have no : (code f z).testBit (f p) = false := by
    simp [←Bool.not_eq_true,lab.inj.at_point sz px,pz]
  simp [he,no] at hu

lemma Label.edge_inj (lab : Label s x U h f) (v : Valid x Y U D h) (px : p ∈ x) :
    Set.InjOn (fun y : Finset n => insert p y) ↑((Rest Y).filter (counted f l p)) := by
  intro y hy z hz eq
  change insert p y = insert p z at eq
  obtain ⟨my,ey⟩ := mem_filter.mp hy
  obtain ⟨mz,ez⟩ := mem_filter.mp hz
  by_cases py : p ∈ y
  · by_cases pz : p ∈ z
    · rwa [insert_eq_of_mem py,insert_eq_of_mem pz] at eq
    exact (lab.edge_cross v px my ey ez py pz eq (rest_sub v mz)).elim
  by_cases pz : p ∈ z
  · exact (lab.edge_cross v px mz ez ey pz py eq.symm (rest_sub v my)).elim
  have e := congrArg (fun w : Finset n => w.erase p) eq
  simpa only [erase_insert py,erase_insert pz] using e

lemma Label.edge_card (lab : Label s x U h f) (v : Valid x Y U D h)
    (a : View (codes f Y) l u) (px : p ∈ x) :
    (((Rest Y).filter (counted f l p)).card : ℚ) + vtop Y p ≤ pairs Y p := by
  let T := Y.filter fun y => p ∈ y ∧ y.erase p ∈ Y
  have le : ((Rest Y).filter (counted f l p)).card ≤ (T.erase {p}).card := by
    refine card_le_card_of_injOn (insert p) ?_ (lab.edge_inj v px)
    intro y hy
    obtain ⟨my,ey⟩ := mem_filter.mp hy
    obtain ⟨m,e⟩ := lab.edge_end v a px my ey
    refine mem_erase.mpr ⟨?_,mem_filter.mpr ⟨m,mem_insert_self _ _,(rest_mem.mp e).1⟩⟩
    intro h
    rw [h,erase_singleton] at e
    exact (mem_erase.mp e).1 rfl
  change _ + _ ≤ (T.card : ℚ)
  by_cases top : {p} ∈ Y
  · have tp : {p} ∈ T := mem_filter.mpr
      ⟨top,mem_singleton_self _,by rw [erase_singleton];exact v.zero⟩
    rw [vtop,if_pos top]
    exact_mod_cast (Nat.add_le_add_right le 1).trans_eq (card_erase_add_one tp)
  rw [vtop,if_neg top,add_zero]
  exact_mod_cast le.trans card_erase_le

def borderAt (s : Shape) (l y i : ℕ) : ℚ :=
  if neighbor l y i then s.edge i else 0

lemma Label.edge_toll (lab : Label s x U h f) (px : p ∈ x) :
    (s.edge (f p) : ℚ) = 60 * toll U p := by
  simp only [Shape.edge,toll,lab.sub _ px]
  split <;> norm_num

lemma Label.border_le (lab : Label s x U h f) (v : Valid x Y U D h)
    (a : View (codes f Y) l u) (px : p ∈ x) :
    (∑ y ∈ Rest Y, borderAt s l (code f y) (f p)) + 60 * toll U p * vtop Y p ≤
      60 * toll U p * pairs Y p := by
  have eq : (∑ y ∈ Rest Y, borderAt s l (code f y) (f p)) =
      (((Rest Y).filter (counted f l p)).card : ℚ) * (s.edge (f p) : ℚ) := by
    rw [←nsmul_eq_mul,←sum_const,sum_filter]
    simp [borderAt,counted]
    refine sum_congr rfl (fun y _ => ?_)
    by_cases h : neighbor l (code f y) (f p) = true <;> simp [h]
  rw [eq,lab.edge_toll px,mul_comm _ (60 * toll U p),←mul_add]
  exact mul_le_mul_of_nonneg_left (lab.edge_card v a px) (by unfold toll;split <;> norm_num)

end
end FranklFive.M
#print axioms FranklFive.M.Label.border_le
