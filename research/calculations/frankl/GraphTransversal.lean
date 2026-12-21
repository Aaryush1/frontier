import GraphLinear

/-!
# Union-closed sets via local transversals

The minimum number of other points hitting every generator through a
given point controls the number of minimal extensions of an absent row.
At an output row, group these extensions by the coordinates they can lose.
-/
namespace FranklTransversal
open Finset UnionClosed FranklGraph FranklLinear
variable {n : Type*} [DecidableEq n] {A G : Finset (Finset n)}
variable {s t u v x B C : Finset n} {i j p q r : n} {D h : ℕ}
noncomputable section
open scoped Classical

def Active (A : Finset (Finset n)) := A.biUnion id

/-- Every transversal of the generators containing p, formed without
using p itself, must contain at least h points. -/
def High (G : Finset (Finset n)) (p : n) (h : ℕ) :=
  ∀ H : Finset n, p ∉ H → (∀ x ∈ G, p ∈ x → (x ∩ H).Nonempty) → h ≤ H.card

def Unavailable (A : Finset (Finset n)) (p : n) (s : Finset n) :=
  p ∉ s ∧ insert p s ∉ A

def Locked (A : Finset (Finset n)) (p : n) (t : Finset n) :=
  p ∈ t ∧ t.erase p ∉ A

def Extends (A : Finset (Finset n)) (s : Finset n) (p : n) (t : Finset n) :=
  Unavailable A p s ∧ s ⊆ t ∧ p ∈ t ∧
    ∀ v ∈ A, s ⊆ v → p ∈ v → v ⊆ t → v = t

def Inputs (A : Finset (Finset n)) (p : n) (t : Finset n) :=
  A.filter (fun s ↦ Extends A s p t)

def Pairs (A : Finset (Finset n)) (t : Finset n) :=
  (Active A).sigma (fun p ↦ Inputs A p t)

def Lost (A : Finset (Finset n)) (t : Finset n) (p : n) :=
  (Inputs A p t).biUnion (fun s ↦ t \ s)

def Locks (A : Finset (Finset n)) (t : Finset n) :=
  t.filter fun p ↦ Locked A p t

lemma locked_lt (rare : Rare A) (p : n) :
    (A.filter (Locked A p)).card < (A.filter (Unavailable A p)).card := by
  let X := A.filter fun s ↦ p ∈ s
  let Y := A.filter fun s ↦ p ∉ s
  have e : X.card + Y.card = A.card := card_filter_add_card_filter_not (s:=A) (p ∈ ·)
  have sz : 2*X.card < A.card := rare p
  let L := A.filter (Locked A p)
  let U := A.filter (Unavailable A p)
  have left : L ⊆ X := fun _ h ↦ mem_filter.mpr ⟨(mem_filter.mp h).1,(mem_filter.mp h).2.1⟩
  have right : U ⊆ Y := fun _ h ↦ mem_filter.mpr ⟨(mem_filter.mp h).1,(mem_filter.mp h).2.1⟩
  have inj : (Y \ U).card ≤ (X \ L).card := by
    apply card_le_card_of_injOn (insert p)
    · intro s hs
      obtain ⟨a,b⟩ := mem_sdiff.mp hs
      obtain ⟨ha,np⟩ := mem_filter.mp a
      have m : insert p s ∈ A := by
        by_contra h
        exact b (mem_filter.mpr ⟨ha,np,h⟩)
      refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨m,mem_insert_self _ _⟩,?_⟩
      intro t
      exact (mem_filter.mp t).2.2 (by rw [erase_insert np]; exact ha)
    intro s hs t ht eq
    have a := (mem_filter.mp (mem_sdiff.mp hs).1).2
    have b := (mem_filter.mp (mem_sdiff.mp ht).1).2
    have f := congrArg (·.erase p) eq
    rw [erase_insert a,erase_insert b] at f
    exact f
  have q := card_sdiff_add_card_eq_card left
  have z := card_sdiff_add_card_eq_card right
  change L.card < U.card
  omega

lemma extension_exists (ha : Unavailable A p s)
    (ht : t ∈ A) (st : s ⊆ t) (pt : p ∈ t) :
    ∃ x ∈ A, Extends A s p x ∧ x ⊆ t := by
  let J := A.filter fun x ↦ s ⊆ x ∧ p ∈ x ∧ x ⊆ t
  have ne : J.Nonempty := ⟨t,mem_filter.mpr ⟨ht,st,pt,Subset.rfl⟩⟩
  obtain ⟨x,hx,low⟩ := exists_min_image J card ne
  obtain ⟨ax,sx,px,xt⟩ := mem_filter.mp hx
  refine ⟨x,ax,⟨ha,sx,px,?_⟩,xt⟩
  intro v av sv pv vx
  exact eq_of_subset_of_card_le vx (low v (mem_filter.mpr ⟨av,sv,pv,vx.trans xt⟩))

lemma extension_extra (ht : t ∈ A) (e : Extends A s p t) : (t \ insert p s).Nonempty := by
  refine sdiff_nonempty.mpr ?_
  intro sub
  have eq := Subset.antisymm sub (insert_subset e.2.2.1 e.2.1)
  exact e.1.2 (eq ▸ ht)

lemma many_targets (gen : Generates A G) (uc : IsUnionClosed A)
    (high : High G p h) (hs : s ∈ A) (ha : Unavailable A p s) :
    h ≤ (A.filter (Extends A s p)).card := by
  let T := A.filter (Extends A s p)
  have ex (t) (ht : t ∈ T) : ∃ q, q ∈ t \ insert p s :=
    extension_extra (mem_filter.mp ht).1 (mem_filter.mp ht).2
  let _ : Nonempty n := ⟨p⟩
  choose! f hf using ex
  refine le_trans (high (T.image f) ?_ ?_) card_image_le
  · intro hp
    obtain ⟨t,ht,e⟩ := mem_image.mp hp
    exact (mem_sdiff.mp (hf _ ht)).2 (mem_insert.mpr (Or.inl e))
  intro x hx px
  obtain ⟨t,ht,e,sub⟩ :=
    extension_exists ha (uc _ hs _ (gen.1 hx)) subset_union_left (mem_union_right _ px)
  have m : t ∈ T := mem_filter.mpr ⟨ht,e⟩
  obtain ⟨a,b⟩ := mem_sdiff.mp (hf _ m)
  have fx := (mem_union.mp (sub a)).resolve_left (fun d ↦ b (mem_insert_of_mem d))
  exact ⟨f t,mem_inter.mpr ⟨fx,mem_image_of_mem f m⟩⟩

lemma by_point (A : Finset (Finset n)) :
    (∑ t ∈ A, (Pairs A t).card) =
      ∑ p ∈ Active A, ∑ s ∈ A, (A.filter (Extends A s p)).card := by
  simp only [Pairs,card_sigma,Inputs]
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro p _
  exact swap_card A A (fun t s ↦ Extends A s p t)

lemma all_locked (A : Finset (Finset n)) :
    (∑ t ∈ A, (Locks A t).card) = ∑ p ∈ Active A, (A.filter (Locked A p)).card := by
  rw [swap_card (Active A) A (Locked A)]
  refine sum_congr rfl ?_
  intro t ht
  congr 1
  ext p
  have incl : p ∈ t → p ∈ Active A := fun hp ↦ mem_biUnion.mpr ⟨t,ht,hp⟩
  constructor
  · intro h
    obtain ⟨a,b⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨incl a,b⟩
  intro h
  obtain ⟨_,b⟩ := mem_filter.mp h
  exact mem_filter.mpr ⟨b.1,b⟩

lemma count_inputs (gen : Generates A G) (uc : IsUnionClosed A)
    (high : ∀ p ∈ Active A, High G p h) :
    h * (∑ p ∈ Active A, (A.filter (Unavailable A p)).card) ≤ ∑ t ∈ A, (Pairs A t).card := by
  rw [by_point,mul_sum]
  refine sum_le_sum ?_
  intro p hp
  have e : h * (A.filter (Unavailable A p)).card =
      ∑ s ∈ A, if Unavailable A p s then h else 0 := by
    rw [← sum_filter,sum_const,smul_eq_mul,mul_comm]
  rw [e]
  refine sum_le_sum ?_
  intro s hs
  split
  · next ha => exact many_targets gen uc (high p hp) hs ha
  exact Nat.zero_le _

abbrev Entry (n : Type*) := Σ _ : n, Finset n

def Group (A : Finset (Finset n)) (t B : Finset n) :=
  (Pairs A t).filter fun a ↦ Lost A t a.1 = B

def Blocks (A : Finset (Finset n)) (t : Finset n) :=
  (Pairs A t).image fun a ↦ Lost A t a.1

lemma requires (uc : IsUnionClosed A) (rq : q ∈ Lost A t p)
    (hv : v ∈ A) (vt : v ⊆ t) (pv : p ∈ v) : q ∈ v := by
  obtain ⟨s,hs,m⟩ := mem_biUnion.mp rq
  obtain ⟨hs,e⟩ := mem_filter.mp hs
  obtain ⟨qt,qs⟩ := mem_sdiff.mp m
  have eq := e.2.2.2 _ (uc _ hs _ hv) subset_union_left (mem_union_right _ pv)
    (union_subset e.2.1 vt)
  exact (mem_union.mp (show q ∈ s ∪ v by rw [eq]; exact qt)).resolve_left qs

lemma lost_subset (rq : q ∈ Lost A t p) : q ∈ t := by
  obtain ⟨_,_,a⟩ := mem_biUnion.mp rq
  exact (mem_sdiff.mp a).1

lemma must_lock (uc : IsUnionClosed A) (rq : q ∈ Lost A t p) (ne : q ≠ p) :
    Locked A q t :=
  ⟨lost_subset rq,fun h ↦ notMem_erase _ _ (requires uc rq h (erase_subset _ _)
      (mem_erase.mpr ⟨Ne.symm ne,by
        obtain ⟨_,w,_⟩ := mem_biUnion.mp rq
        exact (mem_filter.mp w).2.2.2.1⟩))⟩

lemma shared (uc : IsUnionClosed A) (rp : r ∈ Lost A t p) (rq : r ∈ Lost A t q) :
    p ∈ Lost A t q := by
  obtain ⟨s,hs,m⟩ := mem_biUnion.mp rq
  obtain ⟨a,e⟩ := mem_filter.mp hs
  have pt : p ∈ t := by
    obtain ⟨_,w,_⟩ := mem_biUnion.mp rp
    exact (mem_filter.mp w).2.2.2.1
  exact mem_biUnion.mpr ⟨s,hs,mem_sdiff.mpr ⟨pt,
    fun h ↦ (mem_sdiff.mp m).2 (requires uc rp a e.2.1 h)⟩⟩

lemma lost_le (uc : IsUnionClosed A) (pq : p ∈ Lost A t q) (qt : q ∈ t) :
    Lost A t p ⊆ Lost A t q := by
  intro r hr
  obtain ⟨s,hs,m⟩ := mem_biUnion.mp hr
  obtain ⟨a,e⟩ := mem_filter.mp hs
  have nq : q ∉ s := fun h ↦ e.1.1 (requires uc pq a e.2.1 h)
  have low (v) (hv : v ∈ A) (sv : s ⊆ v) (qv : q ∈ v) (vt : v ⊆ t) : v = t :=
    e.2.2.2 _ hv sv (requires uc pq hv vt qv) vt
  have b : insert q s ∉ A := by
    intro w
    have u := requires uc pq w (insert_subset qt e.2.1) (mem_insert_self _ _)
    have eq := (mem_insert.mp u).resolve_right e.1.1
    exact e.1.2 (eq.symm ▸ w)
  exact mem_biUnion.mpr ⟨s,mem_filter.mpr ⟨a,⟨nq,b⟩,e.2.1,qt,low⟩,m⟩

lemma disjoint_blocks (uc : IsUnionClosed A)
    (hb : B ∈ Blocks A t) (hc : C ∈ Blocks A t) (ne : B ≠ C) : Disjoint B C := by
  obtain ⟨a,_,rfl⟩ := mem_image.mp hb
  obtain ⟨b,_,rfl⟩ := mem_image.mp hc
  refine disjoint_left.mpr ?_
  intro r hp hq
  have x := shared uc hp hq
  have y := shared uc hq hp
  exact ne (Subset.antisymm (lost_le uc x (lost_subset y)) (lost_le uc y (lost_subset x)))

variable {a b : Entry n}

lemma group_nonempty (hb : B ∈ Blocks A t) : (Group A t B).Nonempty := by
  obtain ⟨a,w,eq⟩ := mem_image.mp hb
  exact ⟨a,mem_filter.mpr ⟨w,eq⟩⟩

lemma group_data (ha : a ∈ Group A t B) :
    a.2 ∈ A ∧ Extends A a.2 a.1 t ∧ Lost A t a.1 = B ∧
      t \ a.2 ⊆ B ∧ a.1 ∈ B := by
  obtain ⟨h,e⟩ := mem_filter.mp ha
  obtain ⟨_,hs⟩ := mem_sigma.mp h
  obtain ⟨m,r⟩ := mem_filter.mp hs
  have sub : t \ a.2 ⊆ B := by
    rw [← e]
    exact fun _ w ↦ mem_biUnion.mpr ⟨_,hs,w⟩
  exact ⟨m,r,e,sub,sub (mem_sdiff.mpr ⟨r.2.2.1,r.1.1⟩)⟩

lemma group_miss (uc : IsUnionClosed A) (ha : a ∈ Group A t B) (hb : b ∈ Group A t B) :
    a.1 ∉ b.2 := by
  obtain ⟨_,_,a',_⟩ := group_data ha
  obtain ⟨m,r,_,_,b'⟩ := group_data hb
  rw [← a'] at b'
  exact fun h ↦ r.1.1 (requires uc b' m r.2.1 h)

def code (t : Finset n) (r : n) (a : Entry n) :=
  ((t \ a.2).erase r).erase a.1

lemma code_inj (uc : IsUnionClosed A) (hr : a ∈ Group A t B) :
    Set.InjOn (code t a.1) (↑(Group A t B)) := by
  have coord {v w : Entry n} (hv : v ∈ Group A t B) (hw : w ∈ Group A t B)
      (he : code t a.1 v = code t a.1 w) : v.1 = w.1 ∨ v.1 = a.1 := by
    by_contra! ne
    have h := (group_data hv).2.1.2.2.1
    have mem : v.1 ∈ code t a.1 w := mem_erase.mpr
      ⟨ne.1,mem_erase.mpr ⟨ne.2,mem_sdiff.mpr ⟨h,group_miss uc hv hw⟩⟩⟩
    rw [← he] at mem
    exact notMem_erase _ _ mem
  have sub {v w : Entry n} (hv : v ∈ Group A t B) (hw : w ∈ Group A t B)
      (he : code t a.1 v = code t a.1 w) : v.2 ⊆ w.2 := by
    intro p pv
    have pt := (group_data hv).2.1.2.1 pv
    have pw : p ≠ w.1 := fun e ↦ group_miss uc hw hv (e ▸ pv)
    have pr : p ≠ a.1 := fun e ↦ group_miss uc hr hv (e ▸ pv)
    by_contra nw
    have m : p ∈ code t a.1 w := mem_erase.mpr
      ⟨pw,mem_erase.mpr ⟨pr,mem_sdiff.mpr ⟨pt,nw⟩⟩⟩
    rw [← he] at m
    exact (mem_sdiff.mp (mem_erase.mp (mem_erase.mp m).2).2).2 pv
  intro v hv w hw he
  have eq : v.1 = w.1 := by
    rcases coord hv hw he with a | b
    · exact a
    rcases coord hw hv he.symm with c | d
    · exact c.symm
    exact b.trans d.symm
  exact Sigma.ext eq (heq_of_eq (Subset.antisymm (sub hv hw he) (sub hw hv he.symm)))

lemma code_sub (hr : a ∈ Group A t B) :
    code t r a ⊆ B.erase r := by
  exact (erase_subset _ _).trans (erase_subset_erase _ (group_data hr).2.2.2.1)

lemma code_nonempty (uc : IsUnionClosed A) (ht : t ∈ A) (hr : a ∈ Group A t B)
    (free : ¬ Locked A a.1 t) (hb : b ∈ Group A t B) :
    (code t a.1 b).Nonempty := by
  obtain ⟨_,e,z,_,_⟩ := group_data hb
  have ar := (group_data hr).2.2.2.2
  rw [← z] at ar
  have eq : a.1 = b.1 := by by_contra h; exact free (must_lock uc ar h)
  obtain ⟨p,hp⟩ := extension_extra ht e
  obtain ⟨pt,ns⟩ := mem_sdiff.mp hp
  rw [eq]
  have ne : p ≠ b.1 := fun h ↦ ns (mem_insert.mpr (Or.inl h))
  exact ⟨p,mem_erase.mpr ⟨ne,mem_erase.mpr ⟨ne,mem_sdiff.mpr
    ⟨pt,fun q ↦ ns (mem_insert_of_mem q)⟩⟩⟩⟩

lemma block_size (gen : Generates A G) (uc : IsUnionClosed A) (ht : t ∈ A)
    (small : ∀ x ∈ G, x.card ≤ D) (hr : a ∈ Group A t B) :
    2 ≤ B.card ∧ B.card ≤ D := by
  obtain ⟨_,e,z,sub,ar⟩ := group_data hr
  obtain ⟨p,hp⟩ := extension_extra ht e
  obtain ⟨pt,ns⟩ := mem_sdiff.mp hp
  have pb := sub (mem_sdiff.mpr ⟨pt,fun q ↦ ns (mem_insert_of_mem q)⟩)
  have ne : p ≠ a.1 := fun h ↦ ns (mem_insert.mpr (Or.inl h))
  obtain ⟨x,gx,rx,xt⟩ := gen.2 _ ht _ e.2.2.1
  have incl : B ⊆ x := by
    rw [← z]
    exact fun _ m ↦ requires uc m (gen.1 gx) xt rx
  refine ⟨?_,(card_le_card incl).trans (small _ gx)⟩
  have b := card_le_card (insert_subset pb (singleton_subset_iff.mpr ar))
  simpa [ne] using b

omit [DecidableEq n] in
lemma ratio {j k : ℕ} (jpos : 1 ≤ j) (le : j ≤ k) :
    k * (2^j - 1) ≤ (2^k - 1) * j := by
  induction k, le using Nat.le_induction with
  | base => exact le_of_eq (mul_comm _ _)
  | succ k le ih =>
    have mono := Nat.pow_le_pow_right (n:=2) (by decide) le
    have pos : 0 < 2^k := by positivity
    have x := Nat.mul_le_mul_left (2^k) jpos
    rw [Nat.mul_one] at x
    rw [Nat.add_mul,one_mul,pow_succ,
      show 2^k*2-1 = 2^k-1 + 2^k by omega,Nat.add_mul]
    omega

omit [DecidableEq n] in
lemma exp_ge (k : ℕ) : k ≤ 2^k - 1 := by
  induction k with
  | zero => omega
  | succ k ih =>
    have pos : 0 < 2^k := by positivity
    rw [pow_succ]
    omega

lemma block_capacity (gen : Generates A G) (uc : IsUnionClosed A) (ht : t ∈ A)
    (small : ∀ x ∈ G, x.card ≤ D) (hb : B ∈ Blocks A t) :
    (D-1) * (Group A t B).card ≤ (2^(D-1)-1) * (B ∩ Locks A t).card := by
  obtain ⟨a,ha⟩ := group_nonempty hb
  obtain ⟨lo,hi⟩ := block_size gen uc ht small ha
  obtain ⟨_,_,e,_,ab⟩ := group_data ha
  have base := ratio (show 1 ≤ B.card-1 by omega) (show B.card-1 ≤ D-1 by omega)
  have ip (b : Entry n) (h : b ∈ Group A t B) :
      code t a.1 b ∈ (B.erase a.1).powerset := mem_powerset.mpr (code_sub h)
  have lock : B.erase a.1 ⊆ B ∩ Locks A t := by
    intro q hq
    obtain ⟨ne,qb⟩ := mem_erase.mp hq
    have ql := must_lock uc (show q ∈ Lost A t a.1 by rw [e];exact qb) ne
    exact mem_inter.mpr ⟨qb,mem_filter.mpr ⟨ql.1,ql⟩⟩
  by_cases c : Locked A a.1 t
  · have cap : (Group A t B).card ≤ (B.erase a.1).powerset.card :=
      card_le_card_of_injOn (code t a.1) ip (code_inj uc ha)
    rw [card_powerset,card_erase_of_mem ab] at cap
    have bl : B ⊆ B ∩ Locks A t := by
      intro q hq
      by_cases h : q = a.1
      · subst q
        exact mem_inter.mpr ⟨ab,mem_filter.mpr ⟨c.1,c⟩⟩
      exact lock (mem_erase.mpr ⟨h,hq⟩)
    refine (Nat.mul_le_mul_left (D-1) cap).trans
      (le_trans ?_ (Nat.mul_le_mul_left (2^(D-1)-1) (card_le_card bl)))
    have x := exp_ge (D-1)
    have eq : 2^(B.card-1) = 2^(B.card-1)-1+1 := by
      have pos : 0 < 2^(B.card-1) := by positivity
      omega
    calc
      _ = (D-1) * (2^(B.card-1)-1) + (D-1) := by
        conv => lhs; rw [eq,Nat.mul_add,mul_one]
      _ ≤ (2^(D-1)-1) * (B.card-1) + (2^(D-1)-1) := Nat.add_le_add base x
      _ = _ := by rw [← Nat.mul_succ,Nat.succ_eq_add_one,show B.card-1+1 = B.card by omega]
  have cap : (Group A t B).card ≤ ((B.erase a.1).powerset.erase ∅).card := by
    refine card_le_card_of_injOn (code t a.1) ?_ (code_inj uc ha)
    intro b h
    exact mem_erase.mpr ⟨nonempty_iff_ne_empty.mp (code_nonempty uc ht ha c h),ip b h⟩
  rw [card_erase_of_mem (by simp),card_powerset,card_erase_of_mem ab] at cap
  have sub := card_le_card lock
  rw [card_erase_of_mem ab] at sub
  exact (Nat.mul_le_mul_left _ cap).trans (base.trans (Nat.mul_le_mul_left _ sub))

lemma output_capacity (gen : Generates A G) (uc : IsUnionClosed A) (ht : t ∈ A)
    (small : ∀ x ∈ G, x.card ≤ D) :
    (D-1) * (Pairs A t).card ≤ (2^(D-1)-1) * (Locks A t).card := by
  have count : (Pairs A t).card = ∑ B ∈ Blocks A t, (Group A t B).card :=
    card_eq_sum_card_fiberwise (f:=fun a : Entry n ↦ Lost A t a.1)
      (fun _ h ↦ mem_image_of_mem _ h)
  let K := fun B ↦ B ∩ Locks A t
  have dis : Set.PairwiseDisjoint (↑(Blocks A t)) K := by
    intro B hb C hc ne
    exact (disjoint_blocks uc hb hc ne).mono inter_subset_left inter_subset_left
  have sum : (∑ B ∈ Blocks A t, (B ∩ Locks A t).card) ≤ (Locks A t).card := by
    rw [← card_biUnion dis]
    apply card_le_card
    intro p hp
    obtain ⟨_,_,m⟩ := mem_biUnion.mp hp
    exact (mem_inter.mp m).2
  rw [count,mul_sum]
  refine (sum_le_sum (fun _ hb ↦ block_capacity gen uc ht small hb)).trans ?_
  rw [← mul_sum]
  exact Nat.mul_le_mul_left _ sum

/-- If generators have size at most D and meeting all generators
through any active point requires at least h other points, this
numerical inequality suffices for Frankl's half-frequency conclusion. -/
theorem transversal_half [Nonempty n] (ha : A ≠ {∅}) (uc : IsUnionClosed A)
    (gen : Generates A G) (small : ∀ x ∈ G, x.card ≤ D)
    (high : ∀ p ∈ Active A, High G p h) (hd : 2 ≤ D)
    (threshold : 2^(D-1)-1 ≤ (D-1)*h) :
    ∃ i : n, (1 / 2 : ℚ) * #A ≤ #{x ∈ A | i ∈ x} := by
  by_contra! bad
  have rare : Rare A := by
    intro i
    have b : 2*((A.filter (i ∈ ·)).card:ℚ) < A.card := by linarith [bad i]
    exact_mod_cast b
  have ne : (Active A).Nonempty := by
    by_contra no
    obtain ⟨i⟩ := ‹Nonempty n›
    obtain ⟨t,ht⟩ := card_pos.mp (Nat.zero_lt_of_lt (rare i))
    have emp (s) (hs : s ∈ A) : s = ∅ := by
      by_contra e
      obtain ⟨p,hp⟩ := nonempty_iff_ne_empty.mpr e
      exact no ⟨p,mem_biUnion.mpr ⟨s,hs,hp⟩⟩
    exact ha (Subset.antisymm (fun _ m ↦ mem_singleton.mpr (emp _ m))
      (singleton_subset_iff.mpr ((emp _ ht) ▸ ht)))
  have low := sum_lt_sum_of_nonempty ne (fun p _ ↦ locked_lt rare p)
  have cap := sum_le_sum (s:=A) (fun _ ht ↦ output_capacity gen uc ht small)
  rw [← mul_sum,← mul_sum,all_locked] at cap
  have pos : 0 < 2^(D-1)-1 := by have h := exp_ge (D-1); omega
  have strict := Nat.mul_lt_mul_of_pos_left low pos
  apply not_lt_of_ge cap
  refine strict.trans_le ((Nat.mul_le_mul_right _ threshold).trans ?_)
  rw [Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (count_inputs gen uc high)
end
end FranklTransversal
#print axioms FranklTransversal.transversal_half
