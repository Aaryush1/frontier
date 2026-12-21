import GraphLinear

/-!
# Small relative intersections at generator multiplicity three

In the residual argument a singleton is replaced by an arbitrary
minimal nonempty residual. A residual of size above one can have
at most one strictly larger parent by the common intersection bound.
-/
namespace FranklResidual
open Finset UnionClosed FranklGraph FranklLinear
variable {n : Type*} [DecidableEq n] {A G : Finset (Finset n)}
variable {s t u v w x : Finset n} {i j p : n}
noncomputable section
open scoped Classical

/-- The overlap of any two distinct generators occupies at most half
of each participating generator. -/
def HalfOverlap (G : Finset (Finset n)) :=
  ∀ u ∈ G, ∀ v ∈ G, u ≠ v → 2*(u ∩ v).card ≤ u.card

/-- Any three distinct generators share at most one point.
Automatic at multiplicity three when active columns are distinct. -/
def Thin (G : Finset (Finset n)) :=
  ∀ u ∈ G, ∀ v ∈ G, ∀ w ∈ G, u ≠ v → u ≠ w → v ≠ w → (u ∩ v ∩ w).card ≤ 1

def Parent (s x u : Finset n) := (x \ s).Nonempty ∧ x \ s ⊂ u \ s

def Clean (G : Finset (Finset n)) (u s : Finset n) :=
  ¬ ∃ x ∈ G, Parent s x u

def Fresh (G : Finset (Finset n)) (u s : Finset n) :=
  Clean G u s ∧ ∀ x ∈ G, x \ s = u \ s → x = u

def Regular (G : Finset (Finset n)) (u : Finset n) (i : n) (s : Finset n) :=
  i ∉ s ∧ Clean G u s

def Double (G : Finset (Finset n)) (u : Finset n) (i : n) (s : Finset n) :=
  i ∈ s ∧ ¬ u ⊆ s ∧ Fresh G u s

def total (G : Finset (Finset n)) (u s : Finset n) :=
  (u.filter fun i ↦ Regular G u i s).card + (u.filter fun i ↦ Double G u i s).card +
    (u.filter fun i ↦ PartialRow u i s).card

def debt (G : Finset (Finset n)) (u s : Finset n) :=
  if Clean G u s then 0 else 1

def credit (G : Finset (Finset n)) (u s : Finset n) :=
  if Clean G u s then (G.filter (Parent s u)).card else 0

def fee (G : Finset (Finset n)) (u s : Finset n) :=
  if height u s = u.card then debt G u s else 0

def reserve (u s : Finset n) :=
  if 2 ≤ height u s ∧ height u s < u.card then 1 else 0

lemma fresh_recover (gen : Generates A G) (hs : s ∈ A) (miss : ¬ u ⊆ s)
    (fresh : Fresh G u t) (e : s ∪ u = t ∪ u) : s ⊆ t := by
  refine gen.recover hs ?_
  intro x hx xs
  by_contra bad
  have sub : x \ t ⊆ u \ t := by
    intro i hi
    obtain ⟨ix,it⟩ := mem_sdiff.mp hi
    have m : i ∈ t ∪ u := e ▸ mem_union_left _ (xs ix)
    exact mem_sdiff.mpr ⟨(mem_union.mp m).resolve_left it,it⟩
  rcases eq_or_ssubset_of_subset sub with eq | lt
  · exact miss (fresh.2 _ hx eq ▸ xs)
  exact fresh.1 ⟨x,hx,sdiff_nonempty.mpr bad,lt⟩

lemma clean_recover (gen : Generates A G) (hs : s ∈ A) (miss : i ∉ s)
    (good : Clean G u t) (iu : i ∈ u) (it : i ∉ t) (e : s ∪ u = t ∪ u) : s ⊆ t := by
  refine gen.recover hs ?_
  intro x hx xs
  by_contra bad
  apply good
  refine ⟨x,hx,sdiff_nonempty.mpr bad,?_,?_⟩
  · intro j hj
    obtain ⟨jx,jt⟩ := mem_sdiff.mp hj
    have m : j ∈ t ∪ u := e ▸ mem_union_left _ (xs jx)
    exact mem_sdiff.mpr ⟨(mem_union.mp m).resolve_left jt,jt⟩
  intro sub
  exact miss (xs (mem_sdiff.mp (sub (mem_sdiff.mpr ⟨iu,it⟩))).1)

lemma disjoint_double (gen : Generates A G) (iu : i ∈ u) (hs : s ∈ A) (ht : t ∈ A)
    (b : Double G u i s) (a : Regular G u i t) (e : s ∪ u = t ∪ u) : False := by
  have st := fresh_recover gen ht (fun h ↦ a.1 (h iu)) b.2.2 e.symm
  obtain ⟨j,ju,js⟩ := not_subset.mp b.2.1
  have sub := clean_recover gen hs js a.2 ju (fun h ↦ js (st h)) e
  exact a.1 (sub b.1)
/-- Three disjoint contributions to the rows containing i. -/
lemma row_bound (gen : Generates A G) (uc : IsUnionClosed A)
    (hu : u ∈ G) (iu : i ∈ u) :
    (A.filter (Regular G u i)).card + (A.filter (Double G u i)).card +
      (A.filter (PartialRow u i)).card ≤ (A.filter (i ∈ ·)).card := by
  let E := A.filter (Regular G u i)
  let B := A.filter (Double G u i)
  let P := A.filter (PartialRow u i)
  let f := fun s ↦ s ∪ u
  have einj : Set.InjOn f (↑E) := by
    intro s h t k e
    obtain ⟨hs,a⟩ := mem_filter.mp h
    obtain ⟨ht,b⟩ := mem_filter.mp k
    exact Subset.antisymm
      (clean_recover gen hs a.1 b.2 iu b.1 e) (clean_recover gen ht b.1 a.2 iu a.1 e.symm)
  have binj : Set.InjOn f (↑B) := by
    intro s h t k e
    obtain ⟨hs,_,ma,a⟩ := mem_filter.mp h
    obtain ⟨ht,_,mb,b⟩ := mem_filter.mp k
    exact Subset.antisymm (fresh_recover gen hs ma b e) (fresh_recover gen ht mb a e.symm)
  have dis : Disjoint (E.image f) (B.image f) := by
    refine disjoint_left.mpr ?_
    intro r h k
    obtain ⟨t,ht,rfl⟩ := mem_image.mp h
    obtain ⟨s,hs,e⟩ := mem_image.mp k
    obtain ⟨hs,b⟩ := mem_filter.mp hs
    obtain ⟨ht,a⟩ := mem_filter.mp ht
    exact disjoint_double gen iu hs ht b a e
  have uab : E.image f ∪ B.image f ⊆ A.image f := union_subset
    (image_mono _ (filter_subset _ _)) (image_mono _ (filter_subset _ _))
  have dp : Disjoint (E.image f ∪ B.image f) P := by
    refine disjoint_left.mpr ?_
    intro r h k
    obtain ⟨s,_,rfl⟩ := mem_image.mp (uab h)
    exact (mem_filter.mp k).2.2 subset_union_right
  have sub : E.image f ∪ B.image f ∪ P ⊆ A.filter (i ∈ ·) := by
    intro r h
    rcases mem_union.mp h with w|w
    · obtain ⟨s,hs,rfl⟩ := mem_image.mp (uab w)
      exact mem_filter.mpr ⟨uc _ hs _ (gen.1 hu),mem_union_right _ iu⟩
    exact mem_filter.mpr ⟨(mem_filter.mp w).1,(mem_filter.mp w).2.1⟩
  have cap := card_le_card sub
  rw [card_union_of_disjoint dp,card_union_of_disjoint dis,
      card_image_of_injOn einj,card_image_of_injOn binj] at cap
  exact cap

lemma total_lt (gen : Generates A G) (uc : IsUnionClosed A)
    (rare : Rare A) (hu : u ∈ G) (ne : u.Nonempty) :
    (∑ s ∈ A, total G u s) < ∑ s ∈ A, height u s := by
  have each (i) (h : i ∈ u) :
      (A.filter (Regular G u i)).card + (A.filter (Double G u i)).card +
        (A.filter (PartialRow u i)).card < (A.filter (i ∉ ·)).card := by
    have b := row_bound gen uc hu h
    have r := rare i
    have c := card_filter_add_card_filter_not (s:=A) (i ∈ ·)
    omega
  have high := sum_lt_sum_of_nonempty ne each
  rw [sum_add_distrib,sum_add_distrib,swap_card u A (Regular G u),swap_card u A (Double G u),
      swap_card u A (PartialRow u),swap_card u A (fun i s ↦ i ∉ s)] at high
  have e (s : Finset n) : (u.filter fun i ↦ i ∉ s) = u \ s := by ext; simp
  simp only [total,sum_add_distrib,height]
  simpa only [e] using high

lemma Parent.ne (p : Parent s u x) : u ≠ x := by
  intro e
  exact (ne_of_ssubset p.2) (e ▸ rfl)

lemma Parent.sub (p : Parent s u x) : u \ s ⊆ x :=
  p.2.1.trans sdiff_subset

lemma credit_data (rank : RankThree G) (thin : Thin G) (half : HalfOverlap G)
    (hu : u ∈ G) (pos : 0 < credit G u s) :
    0 < height u s ∧ 2 * height u s ≤ u.card ∧
    (credit G u s = 1 ∨ (credit G u s = 2 ∧ height u s = 1 ∧ Fresh G u s)) ∧
    (2 ≤ height u s → Fresh G u s) := by
  have c : Clean G u s := by by_contra h; simp [credit,h] at pos
  rw [credit,if_pos c] at pos ⊢
  let C := G.filter (Parent s u)
  obtain ⟨x,hx⟩ := card_pos.mp pos
  obtain ⟨gx,pa⟩ := mem_filter.mp hx
  have hp : 0 < height u s := card_pos.mpr pa.1
  have sub : u \ s ⊆ u ∩ x := subset_inter sdiff_subset pa.sub
  have bound := (Nat.mul_le_mul_left 2 (card_le_card sub)).trans (half _ hu _ gx pa.ne)
  refine ⟨hp,bound,?_⟩
  have large (big : 2 ≤ height u s) {y} (gy : y ∈ G) (uy : u ≠ y)
      (sy : u \ s ⊆ y) : y = x := by
    by_contra h
    have high : height u s ≤ 1 :=
      (card_le_card (subset_inter sub sy)).trans (thin _ hu _ gx _ gy pa.ne uy (Ne.symm h))
    omega
  have fresh (big : 2 ≤ height u s) : Fresh G u s := by
    refine ⟨c,?_⟩
    intro y gy eq
    by_contra ne
    have yx := large big gy (Ne.symm ne) (by rw [← eq]; exact sdiff_subset)
    exact ne_of_ssubset pa.2 (yx ▸ eq.symm)
  refine ⟨?_,fresh⟩
  by_cases big : 2 ≤ height u s
  · left
    apply card_eq_one.mpr
    refine ⟨x,Subset.antisymm ?_ (singleton_subset_iff.mpr hx)⟩
    intro y hy
    obtain ⟨gy,py⟩ := mem_filter.mp hy
    exact mem_singleton.mpr (large big gy py.ne py.sub)
  obtain ⟨p,hp'⟩ := pa.1
  let D := G.filter (p ∈ ·)
  have hD : D.card ≤ 3 := rank p
  have sub' : insert u C ⊆ D := by
    apply insert_subset (mem_filter.mpr ⟨hu,(mem_sdiff.mp hp').1⟩)
    intro y hy
    obtain ⟨gy,py⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨gy,py.sub hp'⟩
  have miss {y} (eq : y \ s = u \ s) : y ∉ C := by
    intro h
    exact ne_of_ssubset (mem_filter.mp h).2.2 eq.symm
  have cap := card_le_card sub'
  rw [card_insert_of_notMem (miss rfl)] at cap
  change C.card = 1 ∨ (C.card = 2 ∧ _)
  change 0 < C.card at pos
  by_cases eq : C.card = 1
  · exact Or.inl eq
  right
  refine ⟨by omega,by omega,c,?_⟩
  intro y gy ey
  by_contra ney
  have my : y ∉ insert u C := by simp [ney,miss ey]
  have py : p ∈ y := (mem_sdiff.mp (show p ∈ y \ s by rw [ey]; exact hp')).1
  have cap' := card_le_card (insert_subset (show y ∈ D from mem_filter.mpr ⟨gy,py⟩) sub')
  rw [card_insert_of_notMem my,card_insert_of_notMem (miss rfl)] at cap'
  omega

lemma regular_count (c : Clean G u s) :
    (u.filter fun i ↦ Regular G u i s).card = height u s := by
  have e : (u.filter fun i ↦ Regular G u i s) = u \ s := by ext; simp [Regular,c]
  rw [e,height]

lemma double_count (pos : 0 < height u s) (f : Fresh G u s) :
    height u s + (u.filter fun i ↦ Double G u i s).card = u.card := by
  have miss : ¬ u ⊆ s := sdiff_nonempty.mp (card_pos.mp pos)
  have eq : (u.filter fun i ↦ Double G u i s) = u ∩ s := by ext; simp [Double,f,miss]
  rw [eq,incidence]

lemma charge (rank : RankThree G) (thin : Thin G) (half : HalfOverlap G)
    (hu : u ∈ G) (s : Finset n) :
    height u s + (u.card-1) * credit G u s + reserve u s ≤
      total G u s + (u.card-1) * debt G u s + fee G u s := by
  have hk := incidence u s
  have res : reserve u s ≤ 1 := by unfold reserve; split <;> omega
  have zero (h : height u s ≤ 1) : reserve u s = 0 := by
    unfold reserve
    rw [if_neg (by omega)]
  unfold total
  by_cases c : Clean G u s
  · rw [regular_count c]
    by_cases pos : 0 < credit G u s
    · obtain ⟨pk,bound,e,f⟩ := credit_data rank thin half hu pos
      have part := partial_count pk
      rcases e with one | ⟨two,t,fr⟩
      · rw [one,mul_one]
        by_cases big : 2 ≤ height u s
        · have aux := double_count pk (f big)
          omega
        rw [zero (by omega)]
        omega
      rw [two,zero (by omega)]
      have aux := double_count pk fr
      omega
    rw [show credit G u s = 0 by omega,mul_zero]
    by_cases r : 2 ≤ height u s ∧ height u s < u.card
    · have part := partial_count (show 0 < height u s by omega)
      omega
    rw [reserve,if_neg r]
    omega
  rw [credit,if_neg c,mul_zero,fee,debt,if_neg c,mul_one]
  by_cases eq : height u s = u.card
  · rw [if_pos eq,reserve,if_neg (by omega)]
    omega
  rw [if_neg eq]
  by_cases z : height u s = 0
  · rw [zero (by omega)]
    omega
  have part := partial_count (show 0 < height u s by omega)
  omega

/-- A dirty row missing u entirely can be recovered from the
row obtained by adjoining any smaller nonempty residual. -/
lemma toggle (gen : Generates A G) (uc : IsUnionClosed A)
    (half : HalfOverlap G) (hu : u ∈ G) (hd : 3 ≤ u.card) :
    (∑ s ∈ A, fee G u s) ≤ ∑ s ∈ A, reserve u s := by
  let T := A.filter fun s ↦ ¬ Clean G u s ∧ height u s = u.card
  let R := A.filter fun s ↦ 2 ≤ height u s ∧ height u s < u.card
  have sizes : (∑ s ∈ A, fee G u s) = T.card := by
    have e (s : Finset n) : fee G u s = if ¬ Clean G u s ∧ height u s = u.card then 1 else 0 := by
      by_cases h : Clean G u s <;> simp [fee,debt,h]
    simp [T,e]
  have sizes' : (∑ s ∈ A, reserve u s) = R.card := by simp [reserve,R]
  rw [sizes,sizes']
  have sub : T ⊆ R.image (· \ u) := by
    intro s hs
    obtain ⟨hs,dirty,full⟩ := mem_filter.mp hs
    have ie : u ∩ s = ∅ := card_eq_zero.mp (by have h := incidence u s; omega)
    have sep {p} (ps : p ∈ s) : p ∉ u := by
      intro pu
      have m := mem_inter.mpr (show p ∈ u ∧ p ∈ s from ⟨pu,ps⟩)
      rw [ie] at m
      exact notMem_empty _ m
    obtain ⟨x,hx,pa⟩ := not_not.mp dirty
    have eq : u ∩ (s ∪ x) = x \ s := by
      ext i
      constructor
      · intro h
        obtain ⟨iu,e⟩ := mem_inter.mp h
        have h' : i ∉ s := fun z ↦ sep z iu
        exact mem_sdiff.mpr ⟨(mem_union.mp e).resolve_left h',h'⟩
      intro h
      exact mem_inter.mpr ⟨pa.sub h,mem_union_right _ (mem_sdiff.mp h).1⟩
    have sk : 2 * (x \ s).card ≤ u.card :=
      (Nat.mul_le_mul_left 2 (card_le_card (subset_inter pa.sub sdiff_subset))).trans
        (half _ hu _ hx (Ne.symm pa.ne))
    have nk := card_pos.mpr pa.1
    have add := incidence u (s ∪ x)
    rw [eq] at add
    refine mem_image.mpr ⟨s ∪ x,mem_filter.mpr ⟨uc _ hs _ (gen.1 hx),by omega⟩,?_⟩
    ext i
    constructor
    · intro h
      obtain ⟨m,nu⟩ := mem_sdiff.mp h
      by_contra ns
      exact nu (pa.sub (mem_sdiff.mpr ⟨(mem_union.mp m).resolve_left ns,ns⟩))
    intro h
    exact mem_sdiff.mpr ⟨mem_union_left _ h,sep h⟩
  exact (card_le_card sub).trans card_image_le

lemma clean_below (dirty : ¬ Clean G u s) :
    ∃ x ∈ G, Clean G x s ∧ Parent s x u := by
  let T := G.filter fun x ↦ Parent s x u
  obtain ⟨x,hx,p⟩ := not_not.mp dirty
  obtain ⟨y,hy,low⟩ := exists_min_image T (fun x ↦ height x s)
    ⟨x,mem_filter.mpr ⟨hx,p⟩⟩
  obtain ⟨gy,py⟩ := mem_filter.mp hy
  refine ⟨y,gy,?_,py⟩
  rintro ⟨z,gz,pz⟩
  have zt : z ∈ T := mem_filter.mpr ⟨gz,pz.1,ssubset_trans pz.2 py.2⟩
  exact not_lt_of_ge (low z zt) (card_lt_card pz.2)

lemma balance (G : Finset (Finset n)) (s : Finset n) :
    (∑ u ∈ G, debt G u s) ≤ ∑ u ∈ G, credit G u s := by
  let P := fun u x ↦ Clean G x s ∧ Parent s x u
  have cost (u : Finset n) (_ : u ∈ G) : debt G u s ≤ (G.filter (P u)).card := by
    unfold debt
    split
    · exact Nat.zero_le _
    next h =>
      obtain ⟨x,hx,f⟩ := clean_below h
      exact card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,f⟩⟩
  have h := sum_le_sum cost
  rw [swap_card G G P] at h
  refine h.trans_eq (sum_congr rfl ?_)
  intro x _
  by_cases c : Clean G x s <;> simp [P,credit,c]

lemma loss (gen : Generates A G) (rank : RankThree G) (thin : Thin G)
    (half : HalfOverlap G) (uc : IsUnionClosed A)
    (rare : Rare A) (hu : u ∈ G) (ne : u ≠ ∅) :
    (∑ s ∈ A, credit G u s) < ∑ s ∈ A, debt G u s := by
  have hd := min_three uc rare (gen.1 hu) ne
  have cost := sum_le_sum (s:=A) (fun s _ ↦ charge rank thin half hu s)
  simp only [sum_add_distrib,← mul_sum] at cost
  have partials := total_lt gen uc rare hu (nonempty_iff_ne_empty.mpr ne)
  have full := toggle gen uc half hu hd
  by_contra! le
  have weak := Nat.mul_le_mul_left (u.card-1) le
  omega

/-- The union-closed sets conjecture when each point occurs in at most
three generators, distinct generators overlap in at most half their
points, and three distinct generators share at most one point. -/
theorem half_overlap_three [Nonempty n] (ha : A ≠ {∅}) (uc : IsUnionClosed A)
    (gen : Generates A G) (rank : RankThree G) (thin : Thin G)
    (half : HalfOverlap G) :
    ∃ i : n, (1 / 2 : ℚ) * #A ≤ #{x ∈ A | i ∈ x} := by
  by_contra! bad
  have small : ∀ i, 2*(A.filter (i ∈ ·)).card < A.card := by
    intro i
    have h : 2*((A.filter (i ∈ ·)).card:ℚ) < A.card := by linarith [bad i]
    exact_mod_cast h
  have low : A.Nonempty := by
    obtain ⟨i⟩ := ‹Nonempty n›
    exact card_pos.mp (by have := small i;omega)
  have nontrivial : ∃ s ∈ A, s ≠ ∅ := by
    by_contra! h
    obtain ⟨s,hs⟩ := low
    exact ha (Subset.antisymm (fun _ g ↦ mem_singleton.mpr (h _ g))
      (singleton_subset_iff.mpr ((h _ hs) ▸ hs)))
  obtain ⟨s,hs,ne⟩ := nontrivial
  obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr ne
  obtain ⟨a,ha,ai,_⟩ := gen.2 s hs i hi
  have weak (u) (hu : u ∈ G) : (∑ s ∈ A, credit G u s) ≤ ∑ s ∈ A, debt G u s := by
    by_cases z : u = ∅
    · subst u
      have h (s : Finset n) : G.filter (Parent s ∅) = ∅ := by ext; simp [Parent]
      simp [credit,h]
    exact (loss gen rank thin half uc small hu z).le
  have high := sum_lt_sum weak ⟨a,ha,
    loss gen rank thin half uc small ha (nonempty_iff_ne_empty.mp ⟨i,ai⟩)⟩
  have low' := sum_le_sum (s:=A) (fun s _ ↦ balance G s)
  rw [sum_comm, sum_comm (f:=fun x s ↦ debt G x s) (s:=G)] at high
  exact not_lt_of_ge low' high

lemma thin_of_separating (rank : RankThree G)
    (sep : ∀ i j, (∀ x ∈ G, i ∈ x ↔ j ∈ x) → i = j) : Thin G := by
  intro u hu v hv w hw uv uw vw
  have exactly {i} (h : i ∈ u ∩ v ∩ w) :
      G.filter (i ∈ ·) = {u,v,w} := by
    obtain ⟨a,iw⟩ := mem_inter.mp h
    obtain ⟨iu,iv⟩ := mem_inter.mp a
    symm
    apply eq_of_subset_of_card_le
    · refine insert_subset (mem_filter.mpr ⟨hu,iu⟩) ?_
      exact insert_subset (mem_filter.mpr ⟨hv,iv⟩)
        (singleton_subset_iff.mpr (mem_filter.mpr ⟨hw,iw⟩))
    simpa [uv,uw,vw] using rank i
  refine card_le_one.mpr ?_
  intro i hi j hj
  apply sep
  intro x hx
  have equal := (exactly hi).trans (exactly hj).symm
  simpa [hx] using (show x ∈ G.filter (i ∈ ·) ↔ x ∈ G.filter (j ∈ ·) by rw [equal])
end
end FranklResidual
#print axioms FranklResidual.half_overlap_three
#print axioms FranklResidual.thin_of_separating
