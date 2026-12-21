import PairScore

/-!
# Uniqueness of a partner in a strict counterexample
-/
open Finset UnionClosed FranklGraph FranklLinear FranklResidual FranklWeights FranklOverlap
open scoped Classical
namespace FranklTwin
noncomputable section

variable {n : Type*} [DecidableEq n] {A G H : Finset (Finset n)}
variable {K U Y s t u v w x y z : Finset n} {a b c d i j : n}

def closeTo (u v : Finset n) := #(u \ v) = 1 ∧ #(v \ u) = 1

lemma closeTo.symm (h : closeTo u v) : closeTo v u := ⟨h.2,h.1⟩
lemma closeTo.ne (h : closeTo u v) : v ≠ u := fun e ↦ by simp [closeTo,e] at h

lemma separate (e : u \ v = {a}) : u = insert a (u ∩ v) ∧ a ∉ v ∧ a ∈ u := by
  obtain ⟨au,av⟩ := mem_sdiff.mp (show a ∈ u \ v by simp [e])
  refine ⟨?_,av,au⟩
  ext j
  have f : (j ∈ u ∧ j ∉ v) ↔ j = a := by
    rw [←mem_sdiff,e,mem_singleton]
  simp only [mem_insert,mem_inter]
  grind

lemma make_pair (rank : RankThree G) (thin : Thin G) (hu : u ∈ G) (hv : v ∈ G)
    (e : u \ v = {a}) (f : v \ u = {b}) :
    Pair G (u ∩ v) a b := by
  obtain ⟨ua,av,au⟩ := separate e
  obtain ⟨vb,bu,_⟩ := separate f
  rw [inter_comm] at vb
  exact ⟨rank,thin,ua ▸ hu,vb ▸ hv,fun g ↦ av (mem_inter.mp g).2,
    fun g ↦ bu (mem_inter.mp g).1,fun h ↦ bu (h ▸ au)⟩

theorem closeTo.pos (e : closeTo u v) (gen : Generates A G) (uc : IsUnionClosed A)
    (rare : Rare A) (rank : RankThree G) (thin : Thin G) (hu : u ∈ G) (hv : v ∈ G) :
    0 < value A G u + value A G v := by
  obtain ⟨a,ea⟩ := card_eq_one.mp e.1
  obtain ⟨b,eb⟩ := card_eq_one.mp e.2
  have nu : u ≠ ∅ := fun x ↦ by simp [x] at ea
  have hc := min_three uc rare (gen.1 hu) nu
  have big : 2 ≤ #(u ∩ v) := by
    have := card_sdiff_add_card_inter u v
    have := e.1
    omega
  have g := (make_pair rank thin hu hv ea eb).value_pos gen uc rare big
  rwa [←(separate ea).1,inter_comm u v,←(separate eb).1] at g

lemma exclusive (gen : Generates A G) (uc : IsUnionClosed A) (rare : Rare A)
    (rank : RankThree G) (thin : Thin G) (hu : u ∈ G) (hv : v ∈ G) (hw : w ∈ G)
    (uv : #(u \ v) = 1) (uw : #(u \ w) = 1) : v = w := by
  by_contra vw
  obtain ⟨a,ea⟩ := card_eq_one.mp uv
  obtain ⟨b,eb⟩ := card_eq_one.mp uw
  obtain ⟨_,av,au⟩ := separate ea
  obtain ⟨_,bw,bu⟩ := separate eb
  have nv : u ≠ v := by rintro rfl; simp at uv
  have nw : u ≠ w := by rintro rfl; simp at uw
  have fv {i} (hi : i ∈ u) (ne : i ≠ a) : i ∈ v := by
    by_contra no
    exact ne (mem_singleton.mp (ea ▸ mem_sdiff.mpr ⟨hi,no⟩))
  have fw {i} (hi : i ∈ u) (ne : i ≠ b) : i ∈ w := by
    by_contra no
    exact ne (mem_singleton.mp (eb ▸ mem_sdiff.mpr ⟨hi,no⟩))
  have ne : a ≠ b := by
    intro e
    have q : u ∩ v ⊆ u ∩ v ∩ w := by
      intro i hi
      obtain ⟨iu,iv⟩ := mem_inter.mp hi
      exact mem_inter.mpr ⟨hi,fw iu (fun f ↦ av ((f.trans e.symm) ▸ iv))⟩
    have := (card_le_card q).trans (thin _ hu _ hv _ hw nv nw vw)
    have := min_three uc rare (gen.1 hu) (nonempty_iff_ne_empty.mp ⟨_,au⟩)
    have := card_sdiff_add_card_inter u v
    omega
  apply FranklTransversal.no_two_hits uc rare (gen.1 hu) au bu
  intro s hs i si iu
  by_cases ia : i = a
  · exact .inl (ia ▸ si)
  by_cases ib : i = b
  · exact .inr (ib ▸ si)
  obtain ⟨z,gz,iz,zs⟩ := gen.2 s hs i si
  by_cases zu : z = u
  · exact .inl (zs (zu.symm ▸ au))
  by_cases zv : z = v
  · exact .inr (zs (zv.symm ▸ fv bu ne.symm))
  by_cases zw : z = w
  · exact .inl (zs (zw.symm ▸ fw au ne))
  have sub : ({z,u,v,w} : Finset (Finset n)) ⊆ G.filter (i ∈ ·) := by
    simp [insert_subset_iff,gz,hu,hv,hw,iz,iu,fv iu ia,fw iu ib]
  have l := (card_le_card sub).trans (rank i)
  simp [nv,nw,vw,zu,zv,zw] at l

end
end FranklTwin

#print axioms FranklTwin.exclusive
#print axioms FranklTwin.closeTo.pos
