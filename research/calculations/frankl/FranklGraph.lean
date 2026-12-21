import FormalConjectures.Wikipedia.UnionClosed

/-!
# Frankl for generators with multiplicity at most two

Associate generators sharing a point to adjacent vertices. A pair
of injections gives a strict comparison of outgoing and incoming
counts at each oriented edge of a putative counterexample.
-/
namespace FranklGraph
open Finset UnionClosed
variable {n : Type*} [DecidableEq n]
variable {A G : Finset (Finset n)} {s t u v w x : Finset n} {i : n}

section Matrix
variable {α : Type*}

/-- If each positive entry has a larger row sum than column sum,
some positive column must correspond to a zero row. -/
lemma flow_contradiction (K : Finset α) (D : α → α → ℕ)
    (pos : ∃ u ∈ K, 0 < ∑ v ∈ K, D u v)
    (dom : ∀ u ∈ K, ∀ v ∈ K, 0 < D u v →
       (∑ w ∈ K, D w v) < (∑ x ∈ K, D u x) ∧ 0 < (∑ x ∈ K, D v x)) : False := by
  classical
  let O := fun u ↦ ∑ x ∈ K, D u x
  let I := fun v ↦ ∑ w ∈ K, D w v
  have inc (u) (hu : u ∈ K) (v) (hv : v ∈ K) : D u v ≤ I v :=
    single_le_sum (f:=fun w ↦ D w v) (fun _ _ ↦ Nat.zero_le _) hu
  have point (u) (hu : u ∈ K) (v) (hv : v ∈ K) (h : 0 < D u v) :
      (D u v:ℚ)/O u < (D u v:ℚ)/I v :=
    div_lt_div_of_pos_left (by exact_mod_cast h)
      (by exact_mod_cast h.trans_le (inc u hu v hv))
      (by exact_mod_cast (dom u hu v hv h).1)
  have weak (u) (hu : u ∈ K) (v) (hv : v ∈ K) :
      (D u v:ℚ)/O u ≤ (D u v:ℚ)/I v := by
    by_cases h : D u v = 0
    · simp [h]
    exact (point u hu v hv (Nat.pos_of_ne_zero h)).le
  obtain ⟨a,ha,high⟩ := pos
  obtain ⟨b,hb,ab⟩ := exists_ne_zero_of_sum_ne_zero (Nat.ne_of_gt high)
  have strict : (∑ u ∈ K, ∑ v ∈ K, (D u v:ℚ)/O u) <
      ∑ u ∈ K, ∑ v ∈ K, (D u v:ℚ)/I v :=
    sum_lt_sum (fun u h ↦ sum_le_sum (weak u h))
      ⟨a,ha,sum_lt_sum (weak a ha) ⟨b,hb,point a ha b hb (Nat.pos_of_ne_zero ab)⟩⟩
  apply (not_le.mpr strict)
  rw [sum_comm]
  refine sum_le_sum ?_
  intro u hu
  rw [← Finset.sum_div,← Finset.sum_div,← Nat.cast_sum,← Nat.cast_sum]
  change (I u:ℚ)/I u ≤ (O u:ℚ)/O u
  by_cases z : I u = 0
  · simp only [z,Nat.cast_zero,zero_div]
    positivity
  obtain ⟨w,hw,h⟩ := exists_ne_zero_of_sum_ne_zero (show (∑ w ∈ K, D w u) ≠ 0 from z)
  have ou : 0 < O u := (dom w hw u hu (Nat.pos_of_ne_zero h)).2
  rw [div_self (by exact_mod_cast z),div_self (by exact_mod_cast ou.ne')]

end Matrix

/-- G is a generating subfamily. The empty union is allowed. -/
def Generates (A G : Finset (Finset n)) :=
  G ⊆ A ∧ ∀ s ∈ A, ∀ i ∈ s, ∃ u ∈ G, i ∈ u ∧ u ⊆ s

/-- No point occurs in more than two generators. -/
def RankTwo (G : Finset (Finset n)) :=
  ∀ i, (G.filter (i ∈ ·)).card ≤ 2

def Edge (G : Finset (Finset n)) (u v : Finset n) :=
  u ∈ G ∧ v ∈ G ∧ u ≠ v ∧ ∃ i, i ∈ u ∧ i ∈ v

omit [DecidableEq n] in
lemma Edge.symm (h : Edge G u v) : Edge G v u := by
  obtain ⟨hu,hv,ne,i,a,b⟩ := h
  exact ⟨hv,hu,ne.symm,i,b,a⟩

lemma RankTwo.only (g : RankTwo G) (hu : u ∈ G) (hv : v ∈ G) (ne : u ≠ v)
    (iu : i ∈ u) (iv : i ∈ v) (hw : w ∈ G) (iw : i ∈ w) : w = u ∨ w = v := by
  have sub : ({u,v} : Finset (Finset n)) ⊆ G.filter (i ∈ ·) := by
    intro r h
    simp only [mem_insert,mem_singleton] at h
    rcases h with rfl|rfl
    · exact mem_filter.mpr ⟨hu,iu⟩
    exact mem_filter.mpr ⟨hv,iv⟩
  have eq := eq_of_subset_of_card_le sub (by simpa [ne] using g i)
  have h : w ∈ ({u,v}:Finset (Finset n)) := eq.symm ▸ mem_filter.mpr ⟨hw,iw⟩
  simpa using h

omit [DecidableEq n] in
lemma Generates.recover (gen : Generates A G) (hs : s ∈ A)
    (h : ∀ x ∈ G, x ⊆ s → x ⊆ t) : s ⊆ t := by
  intro j hj
  obtain ⟨x,hx,a,b⟩ := gen.2 s hs j hj
  exact h x hx b a

/-- Adding u to s activates x. Adding x to s leaves u inactive. -/
def moved (A : Finset (Finset n)) (u x : Finset n) :=
  A.filter fun s ↦ ¬ x ⊆ s ∧ x ⊆ s ∪ u ∧ ¬ u ⊆ s ∪ x

lemma moved_edge (hu : u ∈ G) (hx : x ∈ G) (h : s ∈ moved A u x) : Edge G u x := by
  obtain ⟨_,miss,sub,ne⟩ := mem_filter.mp h
  obtain ⟨i,hi,ni⟩ := not_subset.mp miss
  exact ⟨hu,hx,fun eq ↦ ne (eq.symm ▸ subset_union_right),i,
    (mem_union.mp (sub hi)).resolve_left ni,hi⟩

lemma moved_unique (g : RankTwo G) (hu : u ∈ G) (hx : x ∈ G)
    (hw : w ∈ G) (h : s ∈ moved A u x) (k : s ∈ moved A w x) : w = u := by
  obtain ⟨_,miss,sub,_⟩ := mem_filter.mp h
  obtain ⟨i,hi,ni⟩ := not_subset.mp miss
  have a := (mem_union.mp (sub hi)).resolve_left ni
  have b := (mem_union.mp ((mem_filter.mp k).2.2.1 hi)).resolve_left ni
  exact (g.only hu hx (moved_edge hu hx h).2.2.1 a hi hw b).resolve_right
    (moved_edge hw hx k).2.2.1

/-- The exceptional inputs for adjoining u at a point shared with v. -/
def exceptions (A G : Finset (Finset n)) (u v : Finset n) :=
  (G.erase v).biUnion (moved A u)

/-- Each row in this family provides a separate available output. -/
def reserve (A G : Finset (Finset n)) (u v : Finset n) :=
  (G.erase u).biUnion fun w ↦ moved A w v

def goodRows (A G : Finset (Finset n)) (u v : Finset n) (i : n) :=
  A.filter (i ∉ ·) \ exceptions A G u v

lemma reserve_card (g : RankTwo G) (u : Finset n) (hv : v ∈ G) :
    (reserve A G u v).card = ∑ w ∈ G.erase u, (moved A w v).card := by
  apply card_biUnion
  intro w hw x hx ne
  exact disjoint_left.mpr (fun _ a b ↦ ne
    (moved_unique g (mem_erase.mp hx).2 hv (mem_erase.mp hw).2 b a))

lemma reserve_info (g : RankTwo G) (gen : Generates A G)
    (hu : u ∈ G) (hv : v ∈ G) (ne : u ≠ v) (iu : i ∈ u) (iv : i ∈ v)
    (ht : t ∈ reserve A G u v) :
    t ∈ A ∧ ¬ v ⊆ t ∧ u ⊆ t ∧ ∀ x ∈ G, x ≠ v → x ⊆ t ∪ v → x ⊆ t := by
  obtain ⟨w,hw,m⟩ := mem_biUnion.mp ht
  obtain ⟨wu,hw⟩ := mem_erase.mp hw
  have wv := (moved_edge hw hv m).2.2.1
  obtain ⟨ha,miss,sub,nw⟩ := mem_filter.mp m
  have it : i ∈ t := by
    refine (mem_union.mp (sub iv)).resolve_right ?_
    intro h
    exact wv ((g.only hu hv ne iu iv hw h).resolve_left wu)
  obtain ⟨a,ag,ai,at'⟩ := gen.2 t ha i it
  have au := (g.only hu hv ne iu iv ag ai).resolve_right (by intro e; exact miss (e ▸ at'))
  refine ⟨ha,miss,au ▸ at',?_⟩
  intro x hx xv le
  by_contra bad
  obtain ⟨j,hj,nj⟩ := not_subset.mp bad
  have jv := (mem_union.mp (le hj)).resolve_left nj
  have jw := (mem_union.mp (sub jv)).resolve_left nj
  have xw := (g.only hw hv wv jw jv hx hj).resolve_right xv
  exact nw (xw ▸ le)

lemma good_info (g : RankTwo G) (hu : u ∈ G) (hv : v ∈ G) (ne : u ≠ v)
    (iu : i ∈ u) (iv : i ∈ v)
    (hs : s ∈ goodRows A G u v i) :
    s ∈ A ∧ i ∉ s ∧ ∀ x ∈ G, x ≠ u → x ≠ v → x ⊆ s ∪ u → x ⊆ s := by
  obtain ⟨h,left⟩ := mem_sdiff.mp hs
  obtain ⟨ha,miss⟩ := mem_filter.mp h
  refine ⟨ha,miss,?_⟩
  intro x hx xu xv sub
  by_contra out
  apply left
  refine mem_biUnion.mpr ⟨x,mem_erase.mpr ⟨xv,hx⟩,mem_filter.mpr ⟨ha,out,sub,?_⟩⟩
  intro back
  have ix := (mem_union.mp (back iu)).resolve_left miss
  exact xv ((g.only hu hv ne iu iv hx ix).resolve_left xu)

lemma double_injection (g : RankTwo G) (gen : Generates A G) (uc : IsUnionClosed A)
    (hu : u ∈ G) (hv : v ∈ G) (ne : u ≠ v) (iu : i ∈ u) (iv : i ∈ v) :
    (goodRows A G u v i).card + (reserve A G u v).card ≤ (A.filter (i ∈ ·)).card := by
  let B := goodRows A G u v i
  let R := reserve A G u v
  have b := fun {s} (h : s ∈ B) ↦ good_info g hu hv ne iu iv h
  have r := fun {t} (h : t ∈ R) ↦ reserve_info g gen hu hv ne iu iv h
  have recover {s t : Finset n} (hs : s ∈ B) (ht : t ∈ B)
      (e : s ∪ u = t ∪ u) : s ⊆ t := by
    refine gen.recover (b hs).1 ?_
    intro x hx xs
    have xu : x ≠ u := by intro h;exact (b hs).2.1 (xs (h.symm ▸ iu))
    have xv : x ≠ v := by intro h;exact (b hs).2.1 (xs (h.symm ▸ iv))
    exact (b ht).2.2 x hx xu xv (e ▸ xs.trans subset_union_left)
  have recover' {s t : Finset n} (hs : s ∈ R) (ht : t ∈ R)
      (e : s ∪ v = t ∪ v) : s ⊆ t := by
    refine gen.recover (r hs).1 ?_
    intro x hx xs
    have xv : x ≠ v := by intro h;exact (r hs).2.1 (h ▸ xs)
    exact (r ht).2.2.2 x hx xv (e ▸ xs.trans subset_union_left)
  have ib : Set.InjOn (· ∪ u) (↑B) := fun _ h _ k e ↦
    Subset.antisymm (recover h k e) (recover k h e.symm)
  have ir : Set.InjOn (· ∪ v) (↑R) := fun _ h _ k e ↦
    Subset.antisymm (recover' h k e) (recover' k h e.symm)
  have dis : Disjoint (B.image (· ∪ u)) (R.image (· ∪ v)) := by
    refine disjoint_left.mpr ?_
    intro z h k
    obtain ⟨s,hs,rfl⟩ := mem_image.mp h
    obtain ⟨t,ht,e⟩ := mem_image.mp k
    have sub : s ⊆ t := by
      refine gen.recover (b hs).1 ?_
      intro x hx xs
      have xv : x ≠ v := by intro h;exact (b hs).2.1 (xs (h.symm ▸ iv))
      exact (r ht).2.2.2 x hx xv (e.symm ▸ xs.trans subset_union_left)
    apply (r ht).2.1
    exact (show v ⊆ t ∪ v from subset_union_right).trans (e.symm ▸ union_subset sub (r ht).2.2.1)
  have sub : B.image (· ∪ u) ∪ R.image (· ∪ v) ⊆ A.filter (i ∈ ·) := by
    intro z hz
    rcases mem_union.mp hz with h|h
    · obtain ⟨s,hs,rfl⟩ := mem_image.mp h
      exact mem_filter.mpr ⟨uc _ (b hs).1 _ (gen.1 hu),mem_union_right _ iu⟩
    obtain ⟨s,hs,rfl⟩ := mem_image.mp h
    exact mem_filter.mpr ⟨uc _ (r hs).1 _ (gen.1 hv),mem_union_right _ iv⟩
  have cnt := card_le_card sub
  rw [card_union_of_disjoint dis,card_image_of_injOn ib,card_image_of_injOn ir] at cnt
  exact cnt

lemma edge_imbalance (g : RankTwo G) (gen : Generates A G) (uc : IsUnionClosed A)
    (rare : ∀ i, 2*(A.filter (i ∈ ·)).card < A.card)
    (e : Edge G u v) :
    (∑ w ∈ G, (moved A w v).card) < ∑ x ∈ G, (moved A u x).card := by
  obtain ⟨hu,hv,ne,i,iu,iv⟩ := e
  have bound := double_injection g gen uc hu hv ne iu iv
  rw [reserve_card g u hv] at bound
  have sum := card_filter_add_card_filter_not (s:=A) (i ∈ ·)
  have mis : (A.filter (i ∉ ·)).card ≤
      (goodRows A G u v i).card + (exceptions A G u v).card :=
    card_le_card_sdiff_add_card
  have bad : (exceptions A G u v).card ≤ ∑ x ∈ G.erase v, (moved A u x).card :=
    card_biUnion_le
  have left := add_sum_erase G (fun w ↦ (moved A w v).card) hu
  have right := add_sum_erase G (fun x ↦ (moved A u x).card) hv
  have small := rare i
  omega

lemma absent_no_edge (gen : Generates A G) (uc : IsUnionClosed A)
    (hu : u ∈ G) (hi : i ∈ u) (no : ∀ v, ¬ Edge G u v) :
    (A.filter (i ∉ ·)).card ≤ (A.filter (i ∈ ·)).card := by
  have sub {s t : Finset n} (hs : s ∈ A.filter (i ∉ ·)) (e : s ∪ u = t ∪ u) :
      s ⊆ t := by
    obtain ⟨ha,ni⟩ := mem_filter.mp hs
    refine gen.recover ha ?_
    intro x hx le
    have ne : u ≠ x := by intro h;exact ni (le (h ▸ hi))
    intro j hj
    have jt : j ∈ t ∪ u := e ▸ mem_union_left u (le hj)
    exact (mem_union.mp jt).resolve_right (fun ju ↦ no x ⟨hu,hx,ne,j,ju,hj⟩)
  apply card_le_card_of_injOn (· ∪ u)
  · exact fun _ h ↦ mem_filter.mpr ⟨uc _ (mem_filter.mp h).1 _ (gen.1 hu),mem_union_right _ hi⟩
  exact fun _ h _ k e ↦ Subset.antisymm (sub h e) (sub k e.symm)

/-- Frankl's half-frequency bound for any family generated by members
in which each point occurs at most twice. There is no size restriction. -/
theorem rank_two_half [Nonempty n] (ha : A ≠ {∅}) (uc : IsUnionClosed A)
    (gen : Generates A G) (g : RankTwo G) :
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
  have yes : ∃ b, Edge G a b := by
    by_contra! h
    have := absent_no_edge gen uc ha ai h
    have := card_filter_add_card_filter_not (s:=A) (i ∈ ·)
    have := small i
    omega
  obtain ⟨b,e⟩ := yes
  have high := edge_imbalance g gen uc small e
  refine flow_contradiction G (fun u v ↦ (moved A u v).card)
    ⟨a,ha,Nat.zero_lt_of_lt high⟩ ?_
  intro u hu v hv p
  obtain ⟨s,h⟩ := card_pos.mp p
  have f := moved_edge hu hv h
  exact ⟨edge_imbalance g gen uc small f,Nat.zero_lt_of_lt (edge_imbalance g gen uc small f.symm)⟩

/-- Rows missing i can use only the generators missing i. -/
lemma absent_codes (gen : Generates A G) (i : n) :
    (A.filter (i ∉ ·)).card ≤ 2 ^ (G.filter (i ∉ ·)).card := by
  let code := fun s : Finset n ↦ G.filter (· ⊆ s)
  have recover {s t : Finset n} (h : s ∈ A.filter (i ∉ ·)) (e : code s = code t) :
      s ⊆ t := by
    refine gen.recover (mem_filter.mp h).1 ?_
    intro x hx le
    have q : x ∈ code t := e ▸ (show x ∈ code s from mem_filter.mpr ⟨hx,le⟩)
    exact (mem_filter.mp q).2
  rw [← card_powerset]
  apply card_le_card_of_injOn code
  · intro s hs
    refine mem_powerset.mpr ?_
    intro x hx
    obtain ⟨g,l⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨g,fun h ↦ (mem_filter.mp hs).2 (l h)⟩
  exact fun _ h _ k e ↦ Subset.antisymm (recover h e) (recover k e.symm)

/-- A generated family with at least one quarter as many members as
there are subsets of its generators satisfies Frankl's conjecture. -/
theorem dense_generators_half [Nonempty n] (ha : A ≠ {∅}) (uc : IsUnionClosed A)
    (gen : Generates A G) (big : 2^G.card ≤ 4*A.card) :
    ∃ i : n, (1 / 2 : ℚ) * #A ≤ #{x ∈ A | i ∈ x} := by
  by_cases rank : RankTwo G
  · exact rank_two_half ha uc gen rank
  unfold RankTwo at rank
  push Not at rank
  obtain ⟨i,hi⟩ := rank
  have cap := absent_codes gen i
  have cnt := card_filter_add_card_filter_not (s:=G) (i ∈ ·)
  have exp : 2 ^ ((G.filter (i ∉ ·)).card+3) ≤ (2:ℕ)^G.card :=
    Nat.pow_le_pow_right (by decide) (by omega)
  rw [pow_add] at exp
  have sum := card_filter_add_card_filter_not (s:=A) (i ∈ ·)
  have t : A.card ≤ 2*(A.filter (i ∈ ·)).card := by omega
  have tr : (A.card:ℚ) ≤ 2*((A.filter (i ∈ ·)).card:ℚ) := by exact_mod_cast t
  exact ⟨i,by linarith⟩
end FranklGraph
#print axioms FranklGraph.rank_two_half
#print axioms FranklGraph.dense_generators_half
