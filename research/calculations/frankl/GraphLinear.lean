import FranklGraph

/-!
# Linear systems with generator multiplicity at most three

Consider a row s and the residuals u ∖ s of the generating members u.
A strict decrease to a nonempty residual of another generator is possible
only through a singleton. Count the singleton residuals in two ways.
-/
namespace FranklLinear
open Finset UnionClosed FranklGraph
variable {n : Type*} [DecidableEq n] {A G : Finset (Finset n)}
variable {s t u v w x : Finset n} {i j p : n}

/-- Distinct generators meet in at most one point. -/
def Linear (G : Finset (Finset n)) :=
  ∀ u ∈ G, ∀ v ∈ G, u ≠ v → (u ∩ v).card ≤ 1

def RankThree (G : Finset (Finset n)) :=
  ∀ i, (G.filter (i ∈ ·)).card ≤ 3

lemma Linear.eq (lin : Linear G) (hu : u ∈ G) (hv : v ∈ G) (ne : u ≠ v)
    (iu : i ∈ u) (iv : i ∈ v) (ju : j ∈ u) (jv : j ∈ v) : i = j :=
  card_le_one.mp (lin _ hu _ hv ne) i (mem_inter.mpr ⟨iu,iv⟩) j (mem_inter.mpr ⟨ju,jv⟩)

def height (u s : Finset n) := (u \ s).card

def Solo (x s : Finset n) (p : n) := x \ s = {p}

def Lone (G : Finset (Finset n)) (x s : Finset n) :=
  ∃ p, Solo x s p ∧ ∀ y ∈ G, Solo y s p → y=x

lemma Solo.data (h : Solo x s p) : p ∈ x ∧ p ∉ s ∧ x ⊆ insert p s ∧ height x s = 1 := by
  unfold Solo at h
  have m := mem_sdiff.mp (show p ∈ x \ s by rw [h]; simp)
  refine ⟨m.1,m.2,?_,by rw [height,h,card_singleton]⟩
  intro a ha
  by_cases e : a ∈ s
  · exact mem_insert_of_mem e
  have f : a ∈ x \ s := mem_sdiff.mpr ⟨ha,e⟩
  rw [h,mem_singleton] at f
  exact mem_insert.mpr (Or.inl f)

lemma Solo.point (h : Solo x s p) (hx : i ∈ x) (hs : i ∉ s) : i = p :=
  mem_singleton.mp (h ▸ mem_sdiff.mpr ⟨hx,hs⟩)

lemma solo_of_added (px : p ∈ x) (ps : p ∉ s) (sub : x ⊆ insert p s) : Solo x s p := by
  unfold Solo
  ext j
  constructor
  · intro h
    obtain ⟨a,b⟩ := mem_sdiff.mp h
    exact mem_singleton.mpr ((mem_insert.mp (sub a)).resolve_right b)
  intro h
  obtain rfl := mem_singleton.mp h
  exact mem_sdiff.mpr ⟨px,ps⟩

lemma Solo.union (h : Solo x s p) : s ∪ x = insert p s := by
  obtain ⟨px,_,sub,_⟩ := h.data
  exact Subset.antisymm (union_subset (subset_insert _ _) sub)
    (insert_subset (mem_union_right _ px) subset_union_left)

lemma Lone.one (h : Lone G x s) : height x s = 1 := by
  obtain ⟨_,a,_⟩ := h
  exact a.data.2.2.2

lemma Lone.recover (l : Lone G x s) (hy : u ∈ G) (ne : u ≠ x) (sub : u ⊆ s ∪ x) :
    u ⊆ s := by
  obtain ⟨p,hp,c⟩ := l
  obtain ⟨_,ns,_,_⟩ := hp.data
  rw [hp.union] at sub
  intro a ha
  rcases mem_insert.mp (sub ha) with eq|hs
  · exact False.elim (ne (c _ hy (solo_of_added (eq ▸ ha) ns sub)))
  exact hs

def Eligible (G : Finset (Finset n)) (u : Finset n) (i : n) (s : Finset n) :=
  i ∉ s ∧ (4 ≤ u.card → height u s ≠ 2) ∧ ∀ x ∈ G, i ∉ x → x ⊆ s ∪ u → x ⊆ s

def Bonus (G : Finset (Finset n)) (u : Finset n) (i : n) (s : Finset n) :=
  4 ≤ u.card ∧ i ∈ s ∧ Lone G u s

def PartialRow (u : Finset n) (i : n) (s : Finset n) := i ∈ s ∧ ¬ u ⊆ s

def Attack (G : Finset (Finset n)) (u s : Finset n) (p : n) :=
  p ∈ u ∧ 2 ≤ height u s ∧ ∃ x ∈ G, Solo x s p

noncomputable section
open scoped Classical

def load (G : Finset (Finset n)) (u s : Finset n) := (u.filter (Attack G u s)).card

def extra (G : Finset (Finset n)) (u s : Finset n) :=
  if height u s = u.card then load G u s else 0

def supply (G : Finset (Finset n)) (u s : Finset n) :=
  (if height u s = 1 then 1 else 0) + (if Lone G u s then 1 else 0)

lemma eligible_decodes (gen : Generates A G) (hs : s ∈ A)
    (miss : i ∉ s) (good : Eligible G u i t) (e : s ∪ u = t ∪ u) : s ⊆ t := by
  refine gen.recover hs ?_
  intro x hx le
  exact good.2.2 _ hx (fun a ↦ miss (le a)) (e ▸ le.trans subset_union_left)

lemma lone_decodes (gen : Generates A G) (hs : s ∈ A)
    (miss : ¬ u ⊆ s) (good : Lone G u t) (e : s ∪ u = t ∪ u) : s ⊆ t := by
  refine gen.recover hs ?_
  intro x hx le
  exact good.recover hx (fun eq ↦ miss (eq ▸ le)) (e ▸ le.trans subset_union_left)

lemma Lone.miss (h : Lone G u s) : ¬ u ⊆ s := by
  obtain ⟨_,a,_⟩ := h
  obtain ⟨i,j,_⟩ := a.data
  exact fun g ↦ j (g i)

lemma disjoint_bonus (gen : Generates A G) (lin : Linear G) (hu : u ∈ G)
    (iu : i ∈ u) (hs : s ∈ A) (ht : t ∈ A)
    (b : Bonus G u i s) (a : Eligible G u i t) (e : s ∪ u = t ∪ u) : False := by
  obtain ⟨d,si,l⟩ := b
  have st := lone_decodes gen ht (fun h ↦ a.1 (h iu)) l e.symm
  have miss := l.miss
  obtain ⟨p,sp,_⟩ := l
  obtain ⟨pu,ps,_,_⟩ := sp.data
  have pi : p ≠ i := by rintro rfl;exact ps si
  have eq : u \ t = {p,i} := by
    ext j
    constructor
    · intro h
      obtain ⟨ju,jt⟩ := mem_sdiff.mp h
      by_cases js : j ∈ s
      · obtain ⟨x,hx,jx,xs⟩ := gen.2 _ hs _ js
        have xu : x ≠ u := fun e ↦ miss (e ▸ xs)
        by_cases ji : j = i
        · exact mem_insert_of_mem (mem_singleton.mpr ji)
        have ix : i ∉ x := fun q ↦ ji (lin.eq hx hu xu jx ju q iu)
        have xt := a.2.2 _ hx ix (e ▸ xs.trans subset_union_left)
        exact False.elim (jt (xt jx))
      exact mem_insert.mpr (Or.inl (sp.point ju js))
    intro h
    rcases mem_insert.mp h with jp|h
    · subst j
      exact mem_sdiff.mpr ⟨pu,fun z ↦ ps (st z)⟩
    obtain rfl := mem_singleton.mp h
    exact mem_sdiff.mpr ⟨iu,a.1⟩
  apply a.2.1 d
  simp [height,eq,pi]

/-- Three disjoint contributions to the rows containing i. -/
lemma local_injection (gen : Generates A G) (lin : Linear G) (uc : IsUnionClosed A)
    (hu : u ∈ G) (iu : i ∈ u) :
    (A.filter (Eligible G u i)).card + (A.filter (Bonus G u i)).card +
      (A.filter (PartialRow u i)).card ≤ (A.filter (i ∈ ·)).card := by
  let E := A.filter (Eligible G u i)
  let B := A.filter (Bonus G u i)
  let P := A.filter (PartialRow u i)
  let f := fun s ↦ s ∪ u
  have einj : Set.InjOn f (↑E) := by
    intro s h t k e
    obtain ⟨hs,a⟩ := mem_filter.mp h
    obtain ⟨ht,b⟩ := mem_filter.mp k
    exact Subset.antisymm (eligible_decodes gen hs a.1 b e) (eligible_decodes gen ht b.1 a e.symm)
  have binj : Set.InjOn f (↑B) := by
    intro s h t k e
    obtain ⟨hs,_,_,a⟩ := mem_filter.mp h
    obtain ⟨ht,_,_,b⟩ := mem_filter.mp k
    exact Subset.antisymm (lone_decodes gen hs a.miss b e) (lone_decodes gen ht b.miss a e.symm)
  have dis : Disjoint (E.image f) (B.image f) := by
    refine disjoint_left.mpr ?_
    intro r h k
    obtain ⟨t,ht,rfl⟩ := mem_image.mp h
    obtain ⟨s,hs,e⟩ := mem_image.mp k
    obtain ⟨hs,b⟩ := mem_filter.mp hs
    obtain ⟨ht,a⟩ := mem_filter.mp ht
    exact disjoint_bonus gen lin hu iu hs ht b a e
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

def paid (G : Finset (Finset n)) (u s : Finset n) :=
  (u.filter fun i ↦ Eligible G u i s).card + (u.filter fun i ↦ Bonus G u i s).card +
    (u.filter fun i ↦ PartialRow u i s).card

lemma swap_card {α β : Type*} (I : Finset α) (J : Finset β) (P : α → β → Prop)
    [∀ i, DecidablePred (P i)] [∀ j, DecidablePred (fun i ↦ P i j)] :
    (∑ i ∈ I, (J.filter (P i)).card) = ∑ j ∈ J, (I.filter fun i ↦ P i j).card := by
  calc
    _ = ∑ i ∈ I, ∑ j ∈ J, if P i j then 1 else 0 := by simp
    _ = ∑ j ∈ J, ∑ i ∈ I, if P i j then 1 else 0 := sum_comm
    _ = _ := by simp

def Rare (A : Finset (Finset n)) := ∀ i, 2*(A.filter (i ∈ ·)).card < A.card

lemma paid_lt (gen : Generates A G) (lin : Linear G) (uc : IsUnionClosed A)
    (rare : Rare A) (hu : u ∈ G) (ne : u.Nonempty) :
    (∑ s ∈ A, paid G u s) < ∑ s ∈ A, height u s := by
  have each (i) (h : i ∈ u) :
      (A.filter (Eligible G u i)).card + (A.filter (Bonus G u i)).card +
        (A.filter (PartialRow u i)).card < (A.filter (i ∉ ·)).card := by
    have b := local_injection gen lin uc hu h
    have r := rare i
    have c := card_filter_add_card_filter_not (s:=A) (i ∈ ·)
    omega
  have high := sum_lt_sum_of_nonempty ne each
  rw [sum_add_distrib,sum_add_distrib,swap_card u A (Eligible G u),swap_card u A (Bonus G u),
      swap_card u A (PartialRow u),swap_card u A (fun i s ↦ i ∉ s)] at high
  have e (s : Finset n) : (u.filter fun i ↦ i ∉ s) = u \ s := by ext; simp
  simp only [paid,sum_add_distrib,height]
  simpa only [e] using high

lemma eligible_if (lin : Linear G) (hu : u ∈ G) (ok : 4 ≤ u.card → height u s ≠ 2)
    (im : i ∈ u \ s) (only : ∀ p ∈ u.filter (Attack G u s), p=i) : Eligible G u i s := by
  obtain ⟨iu, is'⟩ := mem_sdiff.mp im
  refine ⟨is',ok,?_⟩
  intro x hx ix sub p px
  by_contra ps
  have pu := (mem_union.mp (sub px)).resolve_left ps
  have xu : x ≠ u := fun e ↦ ix (e.symm ▸ iu)
  have solo : Solo x s p := by
    refine solo_of_added px ps ?_
    intro a ax
    rcases mem_union.mp (sub ax) with hs|au
    · exact mem_insert_of_mem hs
    exact mem_insert.mpr (Or.inl (lin.eq hx hu xu ax au px pu))
  have big : 2 ≤ height u s := by
    by_contra! h
    have pi := card_le_one.mp (show (u \ s).card ≤ 1 from Nat.le_of_lt_succ h)
      p (mem_sdiff.mpr ⟨pu,ps⟩) i im
    exact ix (pi ▸ px)
  have pi := only p (mem_filter.mpr ⟨pu,pu,big,x,hx,solo⟩)
  exact ix (pi ▸ px)

lemma eligible_lower (lin : Linear G) (hu : u ∈ G) (ok : 4 ≤ u.card → height u s ≠ 2) :
    (load G u s = 0 → height u s ≤ (u.filter fun i ↦ Eligible G u i s).card) ∧
    (load G u s = 1 → 1 ≤ (u.filter fun i ↦ Eligible G u i s).card) := by
  constructor
  · intro zero
    have e := card_eq_zero.mp zero
    refine card_le_card ?_
    intro i im
    exact mem_filter.mpr ⟨(mem_sdiff.mp im).1,eligible_if lin hu ok im (by simp [e])⟩
  intro one
  obtain ⟨p,e⟩ := card_eq_one.mp one
  have f : p ∈ u.filter (Attack G u s) := by rw [e]; simp
  obtain ⟨pu,_,_,x,_,a⟩ := mem_filter.mp f
  have ps := a.data.2.1
  exact card_pos.mpr ⟨p,mem_filter.mpr ⟨pu,
    eligible_if lin hu ok (mem_sdiff.mpr ⟨pu,ps⟩) (by simp [e])⟩⟩

lemma incidence (u s : Finset n) : height u s + (u ∩ s).card = u.card :=
  card_sdiff_add_card_inter u s

lemma partial_count (pos : 0 < height u s) :
    height u s + (u.filter fun i ↦ PartialRow u i s).card = u.card := by
  have miss : ¬ u ⊆ s := by
    intro e
    simp [height,sdiff_eq_empty_iff_subset.mpr e] at pos
  have eq : (u.filter fun i ↦ PartialRow u i s) = u ∩ s := by ext; simp [PartialRow,miss]
  rw [eq,incidence]

lemma bonus_count (large : 4 ≤ u.card) (l : Lone G u s) :
    1 + (u.filter fun i ↦ Bonus G u i s).card = u.card := by
  have e : (u.filter fun i ↦ Bonus G u i s) = u ∩ s := by ext; simp [Bonus,large,l]
  rw [e,← l.one,incidence]

lemma load_cost {k d L E : ℕ} (hd : k ≤ d) (big : 2 ≤ k)
    (zero : L = 0 → k ≤ E) (one : L = 1 → 1 ≤ E) :
    k ≤ E + (d-2)*L + (if k=d then L else 0) := by
  have factor : (k-1)*L ≤ (d-2)*L + (if k=d then L else 0) := by
    split
    · next eq =>
        rw [show k-1=d-2+1 by omega, Nat.add_mul,one_mul]
    · next ne =>
        simp only [add_zero]
        exact Nat.mul_le_mul_right _ (by omega)
  by_cases h : L=0
  · have b := zero h
    omega
  by_cases h' : L=1
  · have b := one h'
    rw [h',mul_one] at factor
    rw [h',mul_one]
    omega
  have b := Nat.mul_le_mul_left (k-1) (show 2 ≤ L by omega)
  omega

/-- Pointwise bookkeeping before summing over rows. -/
lemma charge (lin : Linear G) (hu : u ∈ G) (hd : 3 ≤ u.card) (s : Finset n) :
    height u s + (u.card-2) * supply G u s + (if height u s + 1 = u.card then 1 else 0) ≤
      paid G u s + (u.card-2) * load G u s + extra G u s := by
  have balance := incidence u s
  have sone : height u s ≠ 1 → supply G u s = 0 := by
    intro h
    have n : ¬ Lone G u s := fun a ↦ h a.one
    simp [supply,h,n]
  unfold paid
  by_cases z : height u s = 0
  · rw [sone (by omega),mul_zero,if_neg (by omega)]
    omega
  have part := partial_count (show 0 < height u s by omega)
  by_cases b : height u s = 1
  · have hzero : load G u s = 0 := by
      unfold load
      apply card_eq_zero.mpr
      ext p
      simp [Attack,b]
    have good := (eligible_lower lin hu (s:=s) (by omega)).1 hzero
    rw [if_neg (by omega)]
    by_cases l : Lone G u s
    · have sup : supply G u s = 2 := by simp [supply,b,l]
      rw [sup]
      by_cases large : 4 ≤ u.card
      · have bonus := bonus_count large l
        omega
      omega
    have sup : supply G u s = 1 := by simp [supply,b,l]
    rw [sup,mul_one]
    omega
  rw [sone b,mul_zero]
  by_cases ok : 4 ≤ u.card → height u s ≠ 2
  · obtain ⟨zero,one⟩ := eligible_lower lin hu ok
    have price := load_cost (show height u s ≤ u.card by omega) (by omega) zero one
    unfold extra
    split_ifs at * <;> omega
  push Not at ok
  rw [if_neg (by omega)]
  omega

/-- A charged point in a fully missing generator toggles on by union.
The image identifies the point by intersection with u. -/
lemma toggle (gen : Generates A G) (uc : IsUnionClosed A) (u : Finset n) :
    (∑ s ∈ A, extra G u s) ≤ ∑ s ∈ A, if height u s + 1 = u.card then 1 else 0 := by
  let F := fun s ↦ u.filter fun p ↦ height u s = u.card ∧ Attack G u s p
  let R := A.filter fun s ↦ height u s + 1 = u.card
  have card : (A.sigma F).card = ∑ s ∈ A, extra G u s := by
    rw [card_sigma]
    refine sum_congr rfl ?_
    intro s _
    by_cases e : height u s = u.card <;> simp [F,extra,e,load]
  have attr {s p} (a : (⟨s,p⟩ : Σ _ : Finset n, n) ∈ A.sigma F) :
      insert p s ∈ R ∧ u ∩ insert p s = {p} ∧ p ∉ s := by
    obtain ⟨hs,mem⟩ := mem_sigma.mp a
    obtain ⟨pu,e,_,_,x,hx,sp⟩ := mem_filter.mp mem
    change height u s = u.card at e
    have ie : u ∩ s = ∅ := card_eq_zero.mp (by have d := incidence u s;omega)
    have eq : u ∩ insert p s = {p} := by
      ext j
      simp only [mem_inter,mem_insert,mem_singleton]
      constructor
      · rintro ⟨ju,rfl|js⟩
        · rfl
        have m : j ∈ u ∩ s := mem_inter.mpr ⟨ju,js⟩
        rw [ie] at m
        exact False.elim (notMem_empty j m)
      rintro rfl
      exact ⟨pu,Or.inl rfl⟩
    have h := incidence u (insert p s)
    rw [eq,card_singleton] at h
    refine ⟨mem_filter.mpr ⟨?_,h⟩,eq,sp.data.2.1⟩
    rw [← sp.union]
    exact uc _ hs _ (gen.1 hx)
  have size : (A.sigma F).card ≤ R.card := by
    apply card_le_card_of_injOn (fun a : Σ _ : Finset n, n ↦ insert a.2 a.1)
    · rintro ⟨s,p⟩ h
      exact (attr h).1
    rintro ⟨s,p⟩ hs ⟨t,q⟩ ht e
    change insert p s = insert q t at e
    obtain ⟨_,a,b⟩ := attr hs
    obtain ⟨_,c,d⟩ := attr ht
    rw [e,c] at a
    obtain rfl : q = p := singleton_inj.mp a
    have f := congrArg (·.erase q) e
    rw [erase_insert b,erase_insert d] at f
    subst t
    rfl
  rw [card] at size
  simpa [R] using size

def Cand (u s x : Finset n) := 2 ≤ height u s ∧ ∃ p ∈ u, Solo x s p

lemma load_le (G : Finset (Finset n)) (u s : Finset n) :
    load G u s ≤ (G.filter (Cand u s)).card := by
  let C := G.filter (Cand u s)
  have sub : u.filter (Attack G u s) ⊆ C.biUnion fun x ↦ x \ s := by
    intro p hp
    obtain ⟨pu,_,big,x,hx,sp⟩ := mem_filter.mp hp
    exact mem_biUnion.mpr ⟨x,mem_filter.mpr ⟨hx,big,p,pu,sp⟩,by rw [sp]; simp⟩
  refine (card_le_card sub).trans (card_biUnion_le.trans ?_)
  have eq : (∑ x ∈ C, (x \ s).card) = ∑ _ ∈ C, 1 := by
    apply sum_congr rfl
    intro x hx
    obtain ⟨_,_,_,_,sp⟩ := mem_filter.mp hx
    exact sp.data.2.2.2
  rw [eq]
  simp [C]

lemma cand_le (rank : RankThree G) (hx : x ∈ G) (s : Finset n) :
    (G.filter fun u ↦ Cand u s x).card ≤ supply G x s := by
  let C := G.filter fun u ↦ Cand u s x
  change C.card ≤ _
  by_cases z : C = ∅
  · simp [z]
  obtain ⟨v,hv⟩ := nonempty_iff_ne_empty.mpr z
  obtain ⟨_,_,p,_,sp⟩ := mem_filter.mp hv
  obtain ⟨px,ps,_,one⟩ := sp.data
  let D := G.filter (p ∈ ·)
  have sub : C ⊆ D := by
    intro u hu
    obtain ⟨gu,_,q,qu,sq⟩ := mem_filter.mp hu
    have eq := sq.point px ps
    exact mem_filter.mpr ⟨gu,eq.symm ▸ qu⟩
  have bound : D.card ≤ 3 := rank p
  have miss {y} (sy : Solo y s p) : y ∉ C := by
    intro h
    have high := (mem_filter.mp h).2.1
    have low := sy.data.2.2.2
    omega
  have sub' : insert x C ⊆ D := insert_subset (mem_filter.mpr ⟨hx,px⟩) sub
  by_cases l : Lone G x s
  · have cap := card_le_card sub'
    rw [card_insert_of_notMem (miss sp)] at cap
    simp [supply,one,l]
    omega
  have bad : ¬ ∀ y ∈ G, Solo y s p → y = x := fun h ↦ l ⟨p,sp,h⟩
  push Not at bad
  obtain ⟨y,hy,sy,ne⟩ := bad
  have my : y ∉ insert x C := by simp [ne,miss sy]
  have cap := card_le_card (insert_subset (show y ∈ D from
    mem_filter.mpr ⟨hy,sy.data.1⟩) sub')
  rw [card_insert_of_notMem my,card_insert_of_notMem (miss sp)] at cap
  simp [supply,one,l]
  omega

lemma capacity (rank : RankThree G) (s : Finset n) :
    (∑ u ∈ G, load G u s) ≤ ∑ x ∈ G, supply G x s := by
  have h := sum_le_sum (s:=G) (fun u _ ↦ load_le G u s)
  rw [swap_card G G (fun u ↦ Cand u s)] at h
  exact h.trans (sum_le_sum (fun x hx ↦ cand_le rank hx s))
lemma no_pair (uc : IsUnionClosed A) (hr : Rare A) (x y : n) : ({x,y} : Finset n) ∉ A := by
  intro pair
  let X := A.filter (x ∈ ·)
  let Y := A.filter (y ∈ ·)
  have count : (A \ (X ∪ Y)).card ≤ (X ∩ Y).card := by
    apply card_le_card_of_injOn (fun s ↦ s ∪ {x,y})
    · intro s hs
      have g := uc _ (mem_sdiff.mp hs).1 _ pair
      exact mem_inter.mpr ⟨mem_filter.mpr ⟨g,by simp⟩,mem_filter.mpr ⟨g,by simp⟩⟩
    intro s hs t ht e
    have absent : ∀ r ∈ A \ (X ∪ Y), x ∉ r ∧ y ∉ r := by
      intro r h
      obtain ⟨ha,hn⟩ := mem_sdiff.mp h
      exact ⟨fun z ↦ hn (mem_union_left _ (mem_filter.mpr ⟨ha,z⟩)),
        fun z ↦ hn (mem_union_right _ (mem_filter.mpr ⟨ha,z⟩))⟩
    ext z
    by_cases zx : z = x
    · subst z
      simp [(absent _ hs).1,(absent _ ht).1]
    by_cases zy : z = y
    · subst z
      simp [(absent _ hs).2,(absent _ ht).2]
    change s ∪ ({x,y}:Finset n) = t ∪ {x,y} at e
    simpa [zx,zy] using (show z ∈ s ∪ ({x,y}:Finset n) ↔ z ∈ t ∪ {x,y} by rw [e])
  have eq := card_sdiff_add_card_eq_card
    (show X ∪ Y ⊆ A from union_subset (filter_subset _ _) (filter_subset _ _))
  have ie := card_union_add_card_inter X Y
  have hx : 2*X.card < A.card := hr x
  have hy : 2*Y.card < A.card := hr y
  omega

lemma min_three (uc : IsUnionClosed A) (hr : Rare A) {s : Finset n} (hs : s ∈ A)
    (ne : s ≠ ∅) : 3 ≤ s.card := by
  have hp := card_pos.mpr (nonempty_iff_ne_empty.mpr ne)
  by_contra! lt
  rcases (show s.card = 1 ∨ s.card = 2 by omega) with h|h
  · obtain ⟨x,rfl⟩ := card_eq_one.mp h
    exact no_pair uc hr x x (by simpa)
  · obtain ⟨x,y,_,rfl⟩ := card_eq_two.mp h
    exact no_pair uc hr _ _ hs

lemma imbalance (gen : Generates A G) (lin : Linear G) (uc : IsUnionClosed A)
    (rare : Rare A) (hu : u ∈ G) (ne : u ≠ ∅) :
    (∑ s ∈ A, supply G u s) < ∑ s ∈ A, load G u s := by
  have hd := min_three uc rare (gen.1 hu) ne
  have cost := sum_le_sum (s:=A) (fun s _ ↦ charge lin hu hd s)
  simp only [sum_add_distrib,← mul_sum] at cost
  have partials := paid_lt gen lin uc rare hu (nonempty_iff_ne_empty.mpr ne)
  have full := toggle gen uc u
  by_contra! le
  have weak := Nat.mul_le_mul_left (u.card-2) le
  omega

/-- The union-closed sets conjecture when distinct generators meet in
at most one point and each point occurs in at most three generators.
Both the number and sizes of the generators may be arbitrarily large. -/
theorem linear_three_half [Nonempty n] (ha : A ≠ {∅}) (uc : IsUnionClosed A)
    (gen : Generates A G) (lin : Linear G) (rank : RankThree G) :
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
  have weak (u) (hu : u ∈ G) : (∑ s ∈ A, supply G u s) ≤ ∑ s ∈ A, load G u s := by
    by_cases z : u = ∅
    · subst u
      have no (s : Finset n) : ¬ Lone G ∅ s := by
        intro h
        have := h.one
        simp [height] at this
      simp [supply,height,no,load]
    exact (imbalance gen lin uc small hu z).le
  have high := sum_lt_sum weak ⟨a,ha,
    imbalance gen lin uc small ha (nonempty_iff_ne_empty.mp ⟨i,ai⟩)⟩
  have low' := sum_le_sum (s:=A) (fun s _ ↦ capacity rank s)
  rw [sum_comm, sum_comm (f:=fun x s ↦ load G x s) (s:=G)] at high
  exact not_lt_of_ge low' high
end
end FranklLinear
#print axioms FranklLinear.linear_three_half
