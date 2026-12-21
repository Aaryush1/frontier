import FiveRootBoard
import FiveEncode

/-! # Rooted deficit families produce valid frames -/

namespace FranklFive.M
open Finset
noncomputable section
open scoped Classical

variable {n : Type*} [DecidableEq n] {x U D y : Finset n} {Y : Finset (Finset n)}
  {h : n → n} {f : n → ℕ} {s : Shape} {c : ℕ}

def frame (s : Shape) (f : n → ℕ) (x : Finset n) (Y : Finset (Finset n)) (D : Finset n)
    (c : ℕ) : Frame := ⟨s,code f D,code f (roots x Y),code f (lost x Y),c⟩

omit [DecidableEq n] in
lemma roots_sub : roots x Y ⊆ x := filter_subset _ _
omit [DecidableEq n] in
lemma lost_sub : lost x Y ⊆ x := filter_subset _ _

lemma Label.count (lab : Label s x U h f) (sy : y ⊆ x) :
    s.count (code f y) = y.card := by
  rw [Shape.count,plus_eq,←lab.range_eq,sum_image lab.inj]
  calc
    _ = ∑ p ∈ x, if p ∈ y then 1 else 0 := by
      refine sum_congr rfl ?_
      intro p px
      simp only [lab.inj.at_point sy px]
    _ = _ := by
      rw [←sum_filter,filter_mem_eq_inter,inter_eq_right.mpr sy]
      simp

lemma Label.lost_compatible (lab : Label s x U h f) (v : Valid x Y U D h) :
    s.compat (code f (lost x Y)) = true := by
  rw [Shape.compat,allIdx_iff]
  intro i hi
  have hki := mem_range.mp hi
  have le : s.k ≤ s.d := by rw [←lab.d,←lab.k];exact card_le_card v.sub
  obtain ⟨p,px,rfl⟩ := lab.onto (hki.trans_le le)
  have pu := (lab.sub p px).mpr hki
  have hx := (mem_sdiff.mp (v.dom _ pu)).1
  rw [←lab.dom _ pu]
  by_cases hg : (code f (lost x Y)).testBit (f (h p)) = true
  · have hp := (lab.inj.at_point lost_sub hx).mp hg
    obtain ⟨y,hy,py⟩ := (mem_filter.mp hp).2
    have e := (lab.inj.at_point lost_sub px).mpr (lost_in v hy (v.forces _ hy _ pu py))
    simp [e]
  simp [hg]

lemma Label.priv_le (lab : Label s x U h f) (v : Valid x Y U D h) :
    code f D ≤ s.k := by
  by_cases e : D = ∅
  · simp [e]
  have h1 := v.one
  have h2 := card_pos.mpr (nonempty_iff_ne_empty.mpr e)
  obtain ⟨p,rfl⟩ := card_eq_one.mp (show D.card = 1 by omega)
  have pu : p ∈ U := v.priv (mem_singleton_self _)
  have hp := (lab.sub p (v.sub pu)).mp pu
  have le : s.k ≤ 2 := by rw [←lab.k];exact (Shape.bounds (tested_of_valid v)).2.2.1
  rw [code_singleton]
  rcases (show f p = 0 ∨ f p = 1 by omega) with e|e <;> rw [e,bit] <;> norm_num <;> omega

lemma Label.framed (lab : Label s x U h f) (v : Valid x Y U D h)
    (ny : (Rest Y).Nonempty) (nr : (roots x Y).Nonempty)
    (hc : c = 1 ∨ (c = 3 ∧ D = ∅ ∧ (lost x Y).card ≠ 5)) :
    Framed (frame s f x Y D c) (codes f Y) := by
  refine ⟨lab.board v,lab.admitted v,code_row (rest_mem.mpr ⟨root_mem v ny nr,nr⟩) f,?_,?_,?_,
    lab.row_lt lost_sub,lab.lost_compatible v,lab.priv_le v,
    (lab.inj.sub (v.priv.trans v.sub) roots_sub).mpr v.rare,?_⟩
  · intro a ha
    obtain ⟨y,hy,rfl⟩ := mem_image.mp ha
    exact (lab.inj.sub roots_sub (rest_sub v hy)).mpr
      (root_in (rest_mem.mp hy).1 (rest_mem.mp hy).2)
  · intro a ha
    obtain ⟨y,hy,rfl⟩ := mem_image.mp ha
    exact (lab.inj.sub (rest_sub v hy) lost_sub).mpr (lost_in v (rest_mem.mp hy).1)
  · intro i hi hb
    obtain ⟨p,px,rfl⟩ := lab.onto hi
    have pl := (lab.inj.at_point lost_sub px).mp hb
    obtain ⟨y,hy,py⟩ := (mem_filter.mp pl).2
    exact ⟨_,code_row (rest_mem.mpr ⟨hy,⟨_,py⟩⟩) f,(lab.inj.at_point (v.rows _ hy) px).mpr py⟩
  rcases hc with hc|⟨hc,e,nb⟩
  · exact Or.inl hc
  exact Or.inr ⟨hc,by simp [frame,e],by simpa only [frame,lab.count lost_sub] using nb⟩

end
end FranklFive.M
#print axioms FranklFive.M.Label.framed
