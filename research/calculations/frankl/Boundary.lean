import FranklQuotient

/-!
# Boundary structure with five surviving edges

When the five-edge bound is tight, two distinct original columns are each
one row short of twice their frequency, and disagree on the surviving edges.
-/

open Finset UnionClosed
namespace FranklQuotient
universe u
variable {n : Type u} [DecidableEq n] {A : Finset (Finset n)} {M J : Finset n} {x y : n}

/-- Pick a smallest y-row in the x-free slice outside the surviving edges. -/
lemma pick_row (c : Core A x M) (hJ : J ⊆ M)
    (more : deg (edge A x J) y < (slice A x y).card) :
    ∃ U ∈ slice A x y, U ∉ edge A x J ∧ U ≠ M ∧
      IsUnionClosed (A \ {U}) ∧ edge (A \ {U}) x J = edge A x J := by
  let D := edge A x J
  let P := slice A x y
  have h : (P \ D).Nonempty := by
    by_contra hn
    have sub : P ⊆ D.filter (y ∈ ·) := by
      intro U hu
      refine mem_filter.mpr ⟨?_,(mem_filter.mp hu).2.2⟩
      by_contra hd
      exact hn ⟨U,Finset.mem_sdiff.mpr ⟨hu,hd⟩⟩
    exact more.not_ge (card_le_card sub)
  obtain ⟨U,hu,hmin⟩ := exists_min_image (P \ D) card h
  obtain ⟨hp,hd⟩ := Finset.mem_sdiff.mp hu
  obtain ⟨ha,hx,hy⟩ := mem_filter.mp hp
  refine ⟨U,hp,hd,fun e ↦ hd (e.symm ▸ c.topEdge hJ),?_,?_⟩
  · intro S hs T ht
    obtain ⟨hsA,hsU⟩ := Finset.mem_sdiff.mp hs
    obtain ⟨htA,htU⟩ := Finset.mem_sdiff.mp ht
    refine Finset.mem_sdiff.mpr ⟨c.uc _ hsA _ htA,fun he ↦ ?_⟩
    have e := mem_singleton.mp he
    have aux (V W : Finset n) (hv : V ∈ A) (hw : W ∈ A) (hne : V ∉ ({U} : Finset _))
        (eq : V ∪ W = U) (hvy : y ∈ V) : False := by
      have sub : V ⊆ U := eq ▸ subset_union_left
      have sub' : W ⊆ U := eq ▸ subset_union_right
      have vout : V ∉ D := fun vh ↦ hd (eq ▸ edge_up c.uc vh hw (fun h ↦ hx (sub' h)))
      have vp : V ∈ P := mem_filter.mpr ⟨hv,fun h ↦ hx (sub h),hvy⟩
      have vne : V ≠ U := fun h ↦ hne (mem_singleton.mpr h)
      exact (card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨sub,vne⟩)).not_ge
        (hmin V (Finset.mem_sdiff.mpr ⟨vp,vout⟩))
    rcases mem_union.mp (show y ∈ S ∪ T by rw [e]; exact hy) with h|h
    · exact aux S T hsA htA hsU e h
    exact aux T S htA hsA htU ((union_comm _ _).trans e) h
  apply subset_antisymm
  · intro T ht
    obtain ⟨ta,tx,ti,tj⟩ := mem_filter.mp ht
    exact mem_filter.mpr ⟨(Finset.mem_sdiff.mp ta).1,tx,(Finset.mem_sdiff.mp ti).1,tj⟩
  intro T ht
  obtain ⟨ta,tx,ti,tj⟩ := mem_filter.mp ht
  have lo : T ∉ ({U} : Finset _) := fun h ↦ hd ((mem_singleton.mp h) ▸ ht)
  have hi : insert x T ∉ ({U} : Finset _) := by
    intro h
    rw [← mem_singleton.mp h] at hx
    exact hx (mem_insert_self _ _)
  exact mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨ta,lo⟩,tx,Finset.mem_sdiff.mpr ⟨ti,hi⟩,tj⟩

theorem Residual.five_forces_pair (r : Residual A x M J)
    (eq : (edge A x J).card = 5) :
    ∃ y ∈ M, ∃ z ∈ M, y ≠ z ∧
      2 * deg A y + 1 = A.card ∧ 2 * deg A z + 1 = A.card ∧
      deg (edge A x J) y = 2 ∧ deg (edge A x J) z = 2 ∧
      ∃ T ∈ edge A x J, y ∈ T ∧ z ∉ T := by
  have c := r.core
  have hJ : J ⊆ M := by rw [r.threshold_eq]; exact filter_subset _ _
  have bound : ∀ z ∈ J, 2*together A x z ≤ A.card + 1 := by
    rw [r.threshold_eq]; exact fun _ hz ↦ (mem_filter.mp hz).2
  obtain ⟨y,hym,_,hy⟩ := r.minority
  have := r.twice y hym
  have := c.rare y
  have cy : 2 * deg A y + 1 = A.card := by omega
  have dy : deg (edge A x J) y = 2 := by omega
  have hne : y ≠ x := by rintro rfl; exact c.xout hym
  have more : deg (edge A x J) y < (slice A x y).card := by
    have := count_upper (A := A) (z := y) hne (fun _ _ _ h ↦ h) J
    have := slice_count A x y
    have := r.least y hym
    omega
  obtain ⟨U,hU,hd,hm,uc,same⟩ := pick_row c hJ more
  obtain ⟨ha,hx,hyu⟩ := mem_filter.mp hU
  have size : ({U} : Finset _).card + 2 ≤ (edge A x J).card := by simp [eq]
  have low : ¬ ∀ z ∈ M, 2*deg A z + ({U} : Finset _).card + (edge A x J).card <
      A.card + 2*(deg {U} z + deg (edge A x J) z) := by
    intro h
    exact c.impossible (singleton_subset_iff.mpr ha)
      (fun e ↦ hm (mem_singleton.mp e).symm) uc same size h bound
  push Not at low
  obtain ⟨z,hzm,hz⟩ := low
  rw [card_singleton] at hz
  have := c.rare z
  have := r.twice z hzm
  have cz : 2 * deg A z + 1 = A.card := by omega
  have dz : deg (edge A x J) z = 2 := by omega
  have zn : z ∉ U := by
    intro h
    have : 0 < deg {U} z := card_pos.mpr
      ⟨U,mem_filter.mpr ⟨mem_singleton_self _,h⟩⟩
    omega
  refine ⟨y,hym,z,hzm,fun e ↦ zn (e ▸ hyu),cy,cz,dy,dz,?_⟩
  obtain ⟨S,hs,hsz⟩ : ∃ S ∈ edge A x J, z ∉ S := by
    by_contra! all
    have h : deg (edge A x J) z = (edge A x J).card :=
      congrArg card (filter_true_of_mem all)
    omega
  by_contra! incl
  exact zn (propagate c.uc hs hsz incl U ha hx hyu)

end FranklQuotient
#print axioms FranklQuotient.Residual.five_forces_pair
