import GraphTransversal

/-!
# Weighted lock charges at size at most four

Restrict the minimal-extension argument to points supported by at least
two generators. A lock at a minimal output accepts a higher charge
because all the shared points in its block must then be locked.
-/
namespace FranklQuartic
open Finset UnionClosed FranklGraph FranklLinear FranklTransversal
variable {n : Type*} [DecidableEq n] {A G : Finset (Finset n)}
variable {s t u v x B C : Finset n} {i j p q r : n} {a b : Entry n}
noncomputable section
open scoped Classical

def rank (G : Finset (Finset n)) (p : n) := (G.filter (p ∈ ·)).card
def Shared (G : Finset (Finset n)) (p : n) := 2 ≤ rank G p
def Limit (G : Finset (Finset n)) := ∀ x ∈ G, x.card ≤ 4
def fee (A : Finset (Finset n)) (p : n) (t : Finset n) :=
  if Locked A p t then 504 else 432

def senders (G A : Finset (Finset n)) (t B : Finset n) :=
  (FranklTransversal.Group A t B).filter fun a ↦ Shared G a.1

def sharedCode (G : Finset (Finset n)) (t : Finset n) (r : n) (a : Entry n) :=
  (code t r a).filter (Shared G)

lemma private_forces (gen : Generates A G) (uc : IsUnionClosed A)
    (ht : t ∈ A) (ha : a ∈ senders G A t B) (qB : q ∈ B) (pr : ¬ Shared G q)
    (hs : s ∈ A) (qs : q ∈ s) : a.1 ∈ s := by
  obtain ⟨_,e,eq,_⟩ := group_data (mem_filter.mp ha).1
  obtain ⟨x,hx,px,xt⟩ := gen.2 _ ht _ e.2.2.1
  rw [← eq] at qB
  have qx := requires uc qB (gen.1 hx) xt px
  obtain ⟨y,hy,qy,ys⟩ := gen.2 _ hs _ qs
  have small : (G.filter (q ∈ ·)).card ≤ 1 := by
    unfold Shared rank at pr
    omega
  have xy := card_le_one.mp small x (mem_filter.mpr ⟨hx,qx⟩) y (mem_filter.mpr ⟨hy,qy⟩)
  exact ys (xy ▸ px)

lemma shared_inj (gen : Generates A G) (uc : IsUnionClosed A)
    (ht : t ∈ A) (hr : a ∈ senders G A t B) :
    Set.InjOn (sharedCode G t a.1) (↑(senders G A t B)) := by
  have root := (mem_filter.mp hr).1
  have sub {v w : Entry n} (hv : v ∈ senders G A t B) (hw : w ∈ senders G A t B)
      (eq : sharedCode G t a.1 v = sharedCode G t a.1 w) :
      code t a.1 v ⊆ code t a.1 w := by
    intro q hq
    by_cases sh : Shared G q
    · have h : q ∈ sharedCode G t a.1 v := mem_filter.mpr ⟨hq,sh⟩
      rw [eq] at h
      exact (mem_filter.mp h).1
    have qb := (mem_erase.mp (code_sub (mem_filter.mp hv).1 hq)).2
    obtain ⟨wh,ws⟩ := mem_filter.mp hw
    have ne : q ≠ w.1 := fun e ↦ sh (e.symm ▸ ws)
    obtain ⟨_,h⟩ := mem_erase.mp hq
    obtain ⟨nr,h'⟩ := mem_erase.mp h
    refine mem_erase.mpr ⟨ne,mem_erase.mpr ⟨nr,mem_sdiff.mpr ⟨(mem_sdiff.mp h').1,?_⟩⟩⟩
    exact fun m ↦ group_miss uc root wh
      (private_forces gen uc ht hr qb sh (group_data wh).1 m)
  intro v hv w hw eq
  exact code_inj uc root (mem_filter.mp hv).1 (mem_filter.mp hw).1
    (Subset.antisymm (sub hv hw eq) (sub hw hv eq.symm))

def blockLocks (G A : Finset (Finset n)) (t B : Finset n) :=
  B ∩ (Locks A t).filter (Shared G)

lemma shared_free (gen : Generates A G) (uc : IsUnionClosed A) (ht : t ∈ A)
    (ha : a ∈ senders G A t B) (free : ¬ Locked A a.1 t) :
    B.filter (Shared G) = B := by
  refine filter_eq_self.mpr ?_
  intro q hq
  by_contra pr
  obtain ⟨ha',sh⟩ := mem_filter.mp ha
  have ne : q ≠ a.1 := fun e ↦ pr (e.symm ▸ sh)
  obtain ⟨_,e,eq,_⟩ := group_data ha'
  have step : t.erase a.1 ∈ A := by by_contra h;exact free ⟨e.2.2.1,h⟩
  have qt := lost_subset (show q ∈ Lost A t a.1 by rw [eq];exact hq)
  exact notMem_erase _ _ (private_forces gen uc ht ha hq pr step (mem_erase.mpr ⟨ne,qt⟩))

lemma block_charge (gen : Generates A G) (uc : IsUnionClosed A)
    (ht : t ∈ A) (small : Limit G) (B : Finset n) :
    (∑ a ∈ senders G A t B, fee A a.1 t) ≤ 1008 * (blockLocks G A t B).card := by
  by_cases z : senders G A t B = ∅
  · simp [z]
  obtain ⟨a,ha⟩ := nonempty_iff_ne_empty.mpr z
  obtain ⟨h,sh⟩ := mem_filter.mp ha
  obtain ⟨_,_,e,_,ab⟩ := group_data h
  obtain ⟨lo,hi⟩ := block_size gen uc ht small h
  let K := B.filter (Shared G)
  have ak : a.1 ∈ K := mem_filter.mpr ⟨ab,sh⟩
  have other : K.erase a.1 ⊆ blockLocks G A t B := by
    intro q hq
    obtain ⟨ne,qk⟩ := mem_erase.mp hq
    obtain ⟨qb,w⟩ := mem_filter.mp qk
    have l := must_lock uc (show q ∈ Lost A t a.1 by rw [e];exact qb) ne
    exact mem_inter.mpr ⟨qb,mem_filter.mpr ⟨mem_filter.mpr ⟨l.1,l⟩,w⟩⟩
  have upper : K.card ≤ 4 := (card_filter_le _ _).trans hi
  have lower := card_pos.mpr (show K.Nonempty from ⟨a.1,ak⟩)
  by_cases lock : Locked A a.1 t
  · have sub : K ⊆ blockLocks G A t B := by
      intro q qk
      by_cases ne : q = a.1
      · subst q
        exact mem_inter.mpr ⟨ab,mem_filter.mpr ⟨mem_filter.mpr ⟨lock.1,lock⟩,sh⟩⟩
      exact other (mem_erase.mpr ⟨ne,qk⟩)
    have cap : (senders G A t B).card ≤ (K.erase a.1).powerset.card := by
      refine card_le_card_of_injOn (sharedCode G t a.1) ?_ (shared_inj gen uc ht ha)
      intro b hb
      refine mem_powerset.mpr ?_
      intro p hp
      obtain ⟨hc,hs⟩ := mem_filter.mp hp
      obtain ⟨np,pb⟩ := mem_erase.mp (code_sub (mem_filter.mp hb).1 hc)
      exact mem_erase.mpr ⟨np,mem_filter.mpr ⟨pb,hs⟩⟩
    rw [card_powerset,card_erase_of_mem ak] at cap
    have bound : (∑ a ∈ senders G A t B, fee A a.1 t) ≤ ∑ _ ∈ senders G A t B, 504 :=
      sum_le_sum (by intro b _; unfold fee;split <;> omega)
    rw [sum_const,smul_eq_mul] at bound
    have m := card_le_card sub
    have num : 2^(K.card-1) ≤ 2*K.card := by
      generalize K.card = k at lower upper ⊢
      interval_cases k <;> decide
    omega
  have only (b : Entry n) (hb : b ∈ senders G A t B) : b.1 = a.1 := by
    have eq := (group_data (mem_filter.mp hb).1).2.2.1
    by_contra ne
    exact lock (must_lock uc (show a.1 ∈ Lost A t b.1 by rw [eq];exact ab) (Ne.symm ne))
  have fee_eq (b : Entry n) (hb : b ∈ senders G A t B) : fee A b.1 t = 432 := by
    rw [only b hb,fee,if_neg lock]
  have cap : (senders G A t B).card ≤ ((B.erase a.1).powerset.erase ∅).card := by
    refine card_le_card_of_injOn (code t a.1) ?_ ?_
    · intro b hb
      have p := (mem_filter.mp hb).1
      exact mem_erase.mpr ⟨nonempty_iff_ne_empty.mp (code_nonempty uc ht h lock p),
        mem_powerset.mpr (code_sub p)⟩
    exact fun _ i _ j ↦ code_inj uc h (mem_filter.mp i).1 (mem_filter.mp j).1
  rw [card_erase_of_mem (by simp),card_powerset,card_erase_of_mem ab] at cap
  have eq : K = B := shared_free gen uc ht ha lock
  have m := card_le_card other
  rw [eq,card_erase_of_mem ab] at m
  rw [sum_congr rfl fee_eq,sum_const,smul_eq_mul]
  have num : 432 * (2^(B.card-1)-1) ≤ 1008*(B.card-1) := by
    generalize B.card = k at lo hi ⊢
    interval_cases k <;> decide
  omega

def sharedPoints (G A : Finset (Finset n)) := (Active A).filter (Shared G)

lemma output_fee (gen : Generates A G) (uc : IsUnionClosed A)
    (ht : t ∈ A) (small : Limit G) :
    (∑ p ∈ sharedPoints G A, ∑ _ ∈ Inputs A p t, fee A p t) ≤
      1008 * ((Locks A t).filter (Shared G)).card := by
  let f := fun a : Entry n ↦ if Shared G a.1 then fee A a.1 t else 0
  have h (a : Entry n) (ha : a ∈ Pairs A t) : Lost A t a.1 ∈ Blocks A t :=
    mem_image_of_mem _ ha
  have eq : (∑ p ∈ sharedPoints G A, ∑ _ ∈ Inputs A p t, fee A p t) = ∑ a ∈ Pairs A t, f a := by
    unfold Pairs
    rw [sum_sigma,sharedPoints,sum_filter]
    apply sum_congr rfl
    intro p _
    by_cases e : Shared G p <;> simp [f,e]
  rw [eq,← sum_fiberwise_of_maps_to h]
  have each (B : Finset n) (_ : B ∈ Blocks A t) :
      (∑ a ∈ FranklTransversal.Group A t B, f a) ≤ 1008*(blockLocks G A t B).card := by
    have x := block_charge gen uc ht small B
    rw [senders,sum_filter] at x
    exact x
  refine (sum_le_sum each).trans ?_
  rw [← mul_sum]
  apply Nat.mul_le_mul_left
  have dis : Set.PairwiseDisjoint (↑(Blocks A t)) (blockLocks G A t) := by
    intro B hb C hc ne
    exact (disjoint_blocks uc hb hc ne).mono inter_subset_left inter_subset_left
  rw [← card_biUnion dis]
  refine card_le_card ?_
  intro p hp
  obtain ⟨_,_,h⟩ := mem_biUnion.mp hp
  exact (mem_inter.mp h).2

def Root (G : Finset (Finset n)) (t u : Finset n) (p : n) :=
  ∀ x ∈ G, p ∈ x → x ⊆ t → x = u

lemma root_of_unavailable (gen : Generates A G) (uc : IsUnionClosed A)
    (lin : Linear G) (hs : s ∈ A) (ha : Unavailable A p s) (hu : u ∈ G) (pu : p ∈ u) :
    Root G (s ∪ u) u p := by
  intro x hx px sub
  by_contra ne
  have xs : x ⊆ insert p s := by
    intro q qx
    rcases mem_union.mp (sub qx) with m|m
    · exact mem_insert_of_mem m
    exact mem_insert.mpr (Or.inl (lin.eq hx hu ne qx m px pu))
  have e := solo_of_added px ha.1 xs
  exact ha.2 (e.union ▸ uc _ hs _ (gen.1 hx))

lemma per_input_fee (gen : Generates A G) (uc : IsUnionClosed A)
    (lin : Linear G) (hs : s ∈ A) (ha : Unavailable A p s) :
    (∑ u ∈ G.filter (p ∈ ·), fee A p (s ∪ u)) ≤
      ∑ t ∈ A.filter (Extends A s p), fee A p t := by
  let K := G.filter (p ∈ ·)
  let g := fun u ↦ s ∪ u
  have sub : K.image g ⊆ A.filter (Extends A s p) := by
    intro t ht
    obtain ⟨u,h,rfl⟩ := mem_image.mp ht
    obtain ⟨hu,pu⟩ := mem_filter.mp h
    refine mem_filter.mpr ⟨uc _ hs _ (gen.1 hu),ha,subset_union_left,mem_union_right _ pu,?_⟩
    intro v hv sv pv vt
    obtain ⟨x,hx,px,xv⟩ := gen.2 _ hv _ pv
    have eq := root_of_unavailable gen uc lin hs ha hu pu _ hx px (xv.trans vt)
    exact Subset.antisymm vt (union_subset sv (eq ▸ xv))
  have inj : Set.InjOn g (↑K) := by
    intro u hu x hx eq
    change s ∪ u = s ∪ x at eq
    obtain ⟨hu,pu⟩ := mem_filter.mp hu
    obtain ⟨hx,px⟩ := mem_filter.mp hx
    exact root_of_unavailable gen uc lin hs ha hx px _ hu pu
      (eq ▸ (show u ⊆ g u from subset_union_right))
  have b := sum_le_sum_of_subset_of_nonneg (f:=fee A p) sub (by intros;omega)
  rw [sum_image inj] at b
  exact b

def chargeAt (A : Finset (Finset n)) (u : Finset n) (p : n) (s : Finset n) :=
  if Unavailable A p s then fee A p (s ∪ u) else 0

lemma all_fees (gen : Generates A G) (uc : IsUnionClosed A) (lin : Linear G) (small : Limit G) :
    (∑ p ∈ sharedPoints G A, ∑ u ∈ G.filter (p ∈ ·), ∑ s ∈ A, chargeAt A u p s) ≤
      1008 * ∑ p ∈ sharedPoints G A, (A.filter (Locked A p)).card := by
  have lock (t) (ht : t ∈ A) :
      ((Locks A t).filter (Shared G)) = (sharedPoints G A).filter (fun p ↦ Locked A p t) := by
    ext p
    simp only [mem_filter,Locks,sharedPoints]
    constructor
    · rintro ⟨⟨pt,l⟩,m⟩
      exact ⟨⟨mem_biUnion.mpr ⟨t,ht,pt⟩,m⟩,l⟩
    rintro ⟨⟨_,m⟩,l⟩
    exact ⟨⟨l.1,l⟩,m⟩
  have high := sum_le_sum (s:=A) (fun _ ht ↦ output_fee gen uc ht small)
  rw [sum_comm,← mul_sum,sum_congr rfl (fun t ht ↦ congrArg card (lock t ht)),
    ← swap_card (sharedPoints G A) A (Locked A)] at high
  refine le_trans (sum_le_sum ?_) high
  intro p _
  simp only [Inputs,sum_filter (s:=A)]
  rw [sum_comm,sum_comm (s:=A) (f:=fun t s ↦ if Extends A s p t then fee A p t else 0)]
  refine sum_le_sum ?_
  intro s hs
  by_cases ha : Unavailable A p s
  · simpa only [chargeAt,ha,if_true,sum_filter] using per_input_fee gen uc lin hs ha
  simp [chargeAt,ha]

def Toggle (A : Finset (Finset n)) (p : n) (s : Finset n) :=
  p ∉ s ∧ insert p s ∈ A

def bonus (G A : Finset (Finset n)) (u : Finset n) (p : n) (s : Finset n) :=
  if Toggle A p s ∧ s ∪ u = insert p s then
    (if Root G (insert p s) u p then 2 else 1) else 0

def wt (r : ℕ) : ℤ := if r ≤ 3 then 49 else 315
def levy (r : ℕ) : ℤ := if r = 2 then 504 else if r = 3 then 336 else 252
def factor (r : ℕ) : ℤ := if r ≤ 3 then 49 else 0

def raw (r D L N B C : ℕ) : ℤ :=
  wt r * D - wt r * L + levy r * D - C + (factor r * r) * B - (2 * factor r) * N

def score (G A : Finset (Finset n)) (u : Finset n) (p : n) (s : Finset n) :=
  raw (rank G p) (if Unavailable A p s then 1 else 0) (if Locked A p s then 1 else 0)
    (if Toggle A p s then 1 else 0) (bonus G A u p s) (chargeAt A u p s)

lemma visit (gen : Generates A G) (p : n) (s : Finset n) :
    (if Toggle A p s then 2 else 0) ≤
      ∑ u ∈ G.filter (p ∈ ·), bonus G A u p s := by
  split
  · next e =>
      obtain ⟨u,hu,pu,sub⟩ := gen.2 _ e.2 _ (mem_insert_self _ _)
      let H := G.filter (p ∈ ·)
      have h : u ∈ H := mem_filter.mpr ⟨hu,pu⟩
      have eq := (solo_of_added pu e.1 sub).union
      have total := add_sum_erase H (fun x ↦ bonus G A x p s) h
      rw [← total]
      rw [bonus,if_pos ⟨e,eq⟩]
      split
      · omega
      next no =>
        unfold Root at no
        push Not at no
        obtain ⟨v,hv,pv,stv,ne⟩ := no
        have m : v ∈ H.erase u := mem_erase.mpr ⟨ne,mem_filter.mpr ⟨hv,pv⟩⟩
        have lt := single_le_sum (f:=fun x ↦ bonus G A x p s) (fun _ _ ↦ Nat.zero_le _) m
        have vb : 1 ≤ bonus G A v p s := by
          rw [bonus,if_pos ⟨e,(solo_of_added pv e.1 stv).union⟩]
          split <;> omega
        omega
  exact Nat.zero_le _

lemma visits (gen : Generates A G) (p : n) :
    2 * (A.filter (Toggle A p)).card ≤
      ∑ u ∈ G.filter (p ∈ ·), ∑ s ∈ A, bonus G A u p s := by
  have b := sum_le_sum (s:=A) (fun s _ ↦ visit gen p s)
  rwa [← sum_filter,sum_const,smul_eq_mul,mul_comm,sum_comm] at b

lemma total_score (G A F : Finset (Finset n)) (u : Finset n) (p : n) :
    (∑ s ∈ F, score G A u p s) =
      raw (rank G p) (F.filter (Unavailable A p)).card (F.filter (Locked A p)).card
        (F.filter (Toggle A p)).card (∑ s ∈ F, bonus G A u p s)
          (∑ s ∈ F, chargeAt A u p s) := by
  simp only [score,raw,sum_sub_distrib,sum_add_distrib,← mul_sum,← Nat.cast_sum]
  simp

lemma point_score (gen : Generates A G) (rare : Rare A) (sh : Shared G p) :
    1008 * ((A.filter (Unavailable A p)).card : ℤ) ≤
      (∑ u ∈ G.filter (p ∈ ·), ∑ s ∈ A, score G A u p s) +
        ((∑ u ∈ G.filter (p ∈ ·), ∑ s ∈ A, chargeAt A u p s : ℕ) : ℤ) := by
  let r := rank G p
  have hr : 2 ≤ r := sh
  have v := visits gen p
  have dv :
      2 * ((A.filter (Toggle A p)).card : ℤ) ≤
        ↑(∑ u ∈ G.filter (p ∈ ·), ∑ s ∈ A, bonus G A u p s : ℕ) := by exact_mod_cast v
  have rate : 1008 ≤ (r:ℤ)*levy r := by
    unfold levy
    split_ifs <;> omega
  have W : 0 ≤ wt r := by unfold wt; split <;> omega
  have F : 0 ≤ factor r := by unfold factor;split <;> omega
  have R : 0 ≤ (r : ℤ) := by positivity
  have diff : ((A.filter (Locked A p)).card : ℤ) ≤ ((A.filter (Unavailable A p)).card : ℤ) :=
    by exact_mod_cast (locked_lt rare p).le
  have d := mul_le_mul_of_nonneg_left diff (mul_nonneg R W)
  have m := mul_le_mul_of_nonneg_left dv (mul_nonneg R F)
  have q := mul_le_mul_of_nonneg_right rate
    (show 0 ≤ ((A.filter (Unavailable A p)).card : ℤ) by positivity)
  simp only [total_score,raw,sum_sub_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum,
    ← Nat.cast_sum,show (G.filter (p ∈ ·)).card = r from rfl]
  change 1008 * _ ≤ _ + _
  unfold r at *
  unfold rank at *
  linarith only [d,m,q]

def cell (A : Finset (Finset n)) (u t : Finset n) := A.filter fun s ↦ s ∪ u = t
def roots (G : Finset (Finset n)) (u t : Finset n) := u.filter (Root G t u)
def opts (G : Finset (Finset n)) (u t : Finset n) := u \ roots G u t
def M (A : Finset (Finset n)) (u t : Finset n) := ((cell A u t).erase t).card

lemma root_opt (G : Finset (Finset n)) (u t : Finset n) :
    (opts G u t).card + (roots G u t).card = u.card :=
  card_sdiff_add_card_eq_card (filter_subset _ _)

lemma in_cell (ht : t ∈ A) (ut : u ⊆ t) : t ∈ cell A u t :=
  mem_filter.mpr ⟨ht,union_eq_left.mpr ut⟩

lemma cell_size (ht : t ∈ A) (ut : u ⊆ t) : (cell A u t).card = M A u t + 1 :=
  (card_erase_add_one (in_cell ht ut)).symm

lemma row_subset (hs : s ∈ cell A u t) : s ⊆ t :=
  (mem_filter.mp hs).2 ▸ subset_union_left

lemma root_absent (gen : Generates A G) (hp : p ∈ roots G u t)
    (hs : s ∈ (cell A u t).erase t) : p ∉ s := by
  obtain ⟨ne,m⟩ := mem_erase.mp hs
  obtain ⟨a,e⟩ := mem_filter.mp m
  intro ps
  obtain ⟨x,hx,px,xs⟩ := gen.2 _ a _ ps
  have eq := (mem_filter.mp hp).2 x hx px (xs.trans (row_subset m))
  exact ne ((union_eq_left.mpr (show u ⊆ s from eq ▸ xs)).symm.trans e)

lemma partial_bound (gen : Generates A G) (u t : Finset n) :
    M A u t ≤ 2^(opts G u t).card := by
  rw [← card_powerset]
  have sub {s v} (hs : s ∈ (cell A u t).erase t) (hv : v ∈ (cell A u t).erase t)
      (e : s ∩ u = v ∩ u) : s ⊆ v := by
    intro i hi
    have m := row_subset (mem_erase.mp hs).2 hi
    rw [← (mem_filter.mp (mem_erase.mp hv).2).2] at m
    rcases mem_union.mp m with iv|iu
    · exact iv
    exact (mem_inter.mp (show i ∈ v ∩ u by rw [← e];exact mem_inter.mpr ⟨hi,iu⟩)).1
  apply card_le_card_of_injOn (fun s ↦ s ∩ u)
  · intro s hs
    refine mem_powerset.mpr ?_
    intro i hi
    obtain ⟨is',iu⟩ := mem_inter.mp hi
    exact mem_sdiff.mpr ⟨iu,fun h ↦ root_absent gen h hs is'⟩
  exact fun _ h _ k e ↦ Subset.antisymm (sub h k e) (sub k h e.symm)

lemma option_data (hu : u ∈ G) (hp : p ∈ opts G u t) :
    p ∈ u ∧ Shared G p ∧ ∃ x ∈ G, p ∈ x ∧ x ⊆ t ∧ x ≠ u := by
  obtain ⟨pu,no⟩ := mem_sdiff.mp hp
  have n : ¬ Root G t u p := fun h ↦ no (mem_filter.mpr ⟨pu,h⟩)
  unfold Root at n
  push Not at n
  obtain ⟨x,hx,px,xt,ne⟩ := n
  refine ⟨pu,?_,x,hx,px,xt,ne⟩
  by_contra f
  have sm : (G.filter (p ∈ ·)).card ≤ 1 := by unfold Shared rank at f;omega
  exact ne (card_le_one.mp sm x (mem_filter.mpr ⟨hx,px⟩) u (mem_filter.mpr ⟨hu,pu⟩))

lemma option_toggle (gen : Generates A G) (uc : IsUnionClosed A)
    (lin : Linear G) (hu : u ∈ G) (hp : p ∈ opts G u t) (hs : s ∈ cell A u t)
    (ps : p ∉ s) : Toggle A p s := by
  obtain ⟨pu,_,x,hx,px,xt,ne⟩ := option_data hu hp
  obtain ⟨a,e⟩ := mem_filter.mp hs
  have incl : x ⊆ insert p s := by
    intro i ix
    have it := xt ix
    rw [← e] at it
    rcases mem_union.mp it with is' | iu
    · exact mem_insert_of_mem is'
    exact mem_insert.mpr (Or.inl (lin.eq hx hu ne ix iu px pu))
  exact ⟨ps,(solo_of_added px ps incl).union ▸ uc _ a _ (gen.1 hx)⟩

lemma on_cell (pu : p ∈ u) (hs : s ∈ cell A u t) (tog : Toggle A p s) :
    insert p s ∈ cell A u t := by
  refine mem_filter.mpr ⟨tog.2,?_⟩
  rw [insert_union,insert_eq_of_mem (mem_union_right _ pu),(mem_filter.mp hs).2]

lemma off_cell (pu : p ∈ u) (hs : s ∈ cell A u t) (e : s.erase p ∈ A) :
    s.erase p ∈ cell A u t := by
  refine mem_filter.mpr ⟨e,?_⟩
  rw [← (mem_filter.mp hs).2]
  ext i
  by_cases eq : i = p
  · subst i
    simp [pu]
  simp [eq]

lemma other_lock (gen : Generates A G) (ht : t ∈ A) (ut : u ⊆ t)
    (hp : p ∈ u) (hq : q ∈ roots G u t) (ne : q ≠ p) : Locked A p t := by
  refine ⟨ut hp,?_⟩
  intro h
  have er : t.erase p ∈ (cell A u t).erase t := mem_erase.mpr
    ⟨erase_ne_self.mpr (ut hp),off_cell hp (in_cell ht ut) h⟩
  exact root_absent gen hq er (mem_erase.mpr ⟨ne,ut (mem_filter.mp hq).1⟩)

lemma sole_free (gen : Generates A G) (uc : IsUnionClosed A) (lin : Linear G)
    (hu : u ∈ G) (single : roots G u t = {p}) (pos : 0 < M A u t) : t.erase p ∈ A := by
  have hp : p ∈ roots G u t := by rw [single];simp
  obtain ⟨s,hs,hi⟩ := exists_max_image _ card (card_pos.mp pos)
  have m := (mem_erase.mp hs).2
  have ps := root_absent gen hp hs
  have eq : t.erase p = s := by
    refine Subset.antisymm ?_ (subset_erase.mpr ⟨row_subset m,ps⟩)
    intro q hq
    obtain ⟨ne,qt⟩ := mem_erase.mp hq
    by_contra no
    rw [← (mem_filter.mp m).2] at qt
    have qu := (mem_union.mp qt).resolve_left no
    have opt : q ∈ opts G u t := mem_sdiff.mpr ⟨qu,by rw [single];simpa⟩
    have tog := option_toggle gen uc lin hu opt m no
    have ne' : insert q s ≠ t := by
      intro e
      have pt : p ∈ t := by rw [← (mem_filter.mp m).2];exact mem_union_right _ (mem_filter.mp hp).1
      rw [← e] at pt
      exact ne ((mem_insert.mp pt).resolve_right ps).symm
    have bound := hi (insert q s) (mem_erase.mpr ⟨ne',on_cell qu m tog⟩)
    rw [card_insert_of_notMem no] at bound
    omega
  rw [eq]
  exact (mem_filter.mp m).1

def absent (A : Finset (Finset n)) (u t : Finset n) (p : n) :=
  (cell A u t |>.filter (p ∉ ·)).card
def Dcnt (A : Finset (Finset n)) (u t : Finset n) (p : n) :=
  (cell A u t |>.filter (Unavailable A p)).card
def Ncnt (A : Finset (Finset n)) (u t : Finset n) (p : n) :=
  (cell A u t |>.filter (Toggle A p)).card
def Lcnt (A : Finset (Finset n)) (u t : Finset n) (p : n) :=
  (cell A u t |>.filter (Locked A p)).card

def value (G A : Finset (Finset n)) (u t : Finset n) (p : n) :=
  if Shared G p then ∑ s ∈ cell A u t, score G A u p s else 0

lemma cell_stats (ht : t ∈ A) (ut : u ⊆ t) (pu : p ∈ u) :
    Dcnt A u t p + Ncnt A u t p = absent A u t p ∧
    Lcnt A u t p + Ncnt A u t p + absent A u t p = M A u t + 1 := by
  let T := cell A u t
  let X := T.filter (p ∉ ·)
  let Y := T.filter (p ∈ ·)
  let J := T.filter (Toggle A p)
  let Z := Y.filter fun s ↦ s.erase p ∈ A
  have sizes : Y.card + X.card = M A u t + 1 :=
    (card_filter_add_card_filter_not (s:=T) (p ∈ ·)).trans (cell_size ht ut)
  have x : Dcnt A u t p + Ncnt A u t p = X.card := by
    have eq := card_filter_add_card_filter_not (s:=X) (fun s ↦ insert p s ∉ A)
    have du : X.filter (fun s ↦ insert p s ∉ A) = T.filter (Unavailable A p) := by
      ext
      simp [X,Unavailable,and_assoc]
    have dn : X.filter (fun s ↦ ¬ insert p s ∉ A) = T.filter (Toggle A p) := by
      ext
      simp [X,Toggle,and_assoc]
    rw [du,dn] at eq
    exact eq
  have y : Lcnt A u t p + Z.card = Y.card := by
    have eq := card_filter_add_card_filter_not (s:=Y) (fun s ↦ s.erase p ∉ A)
    have dl : Y.filter (fun s ↦ s.erase p ∉ A) = T.filter (Locked A p) := by
      ext
      simp [Y,Locked,and_assoc]
    have dz : Y.filter (fun s ↦ ¬ s.erase p ∉ A) = Z := by
      ext
      simp [Z]
    rw [dl,dz] at eq
    exact eq
  have count : J.card = Z.card := by
    apply Nat.le_antisymm
    · apply card_le_card_of_injOn (insert p)
      · intro s hs
        obtain ⟨a,e⟩ := mem_filter.mp hs
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨on_cell pu a e,mem_insert_self _ _⟩,
          by rw [erase_insert e.1]; exact (mem_filter.mp a).1⟩
      intro s hs v hv eq
      have a := (mem_filter.mp hs).2.1
      have b := (mem_filter.mp hv).2.1
      have e := congrArg (·.erase p) eq
      rwa [erase_insert a,erase_insert b] at e
    apply card_le_card_of_injOn (fun s ↦ s.erase p)
    · intro s hs
      obtain ⟨y,e⟩ := mem_filter.mp hs
      obtain ⟨a,m⟩ := mem_filter.mp y
      exact mem_filter.mpr ⟨off_cell pu a e,notMem_erase _ _,
        by rw [insert_erase m];exact (mem_filter.mp a).1⟩
    intro s hs v hv eq
    have a := (mem_filter.mp (mem_filter.mp hs).1).2
    have b := (mem_filter.mp (mem_filter.mp hv).1).2
    have e := congrArg (insert p) eq
    rwa [insert_erase a,insert_erase b] at e
  refine ⟨x,?_⟩
  change Lcnt A u t p + J.card + X.card = _
  rw [count,y,sizes]

lemma no_absent (gen : Generates A G) (uc : IsUnionClosed A)
    (lin : Linear G) (hu : u ∈ G) (hp : p ∈ opts G u t) : Dcnt A u t p = 0 := by
  unfold Dcnt
  refine card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp ?_)
  rintro ⟨s,hs⟩
  obtain ⟨m,e⟩ := mem_filter.mp hs
  exact e.2 (option_toggle gen uc lin hu hp m e.1).2

lemma erase_count (ht : t ∈ A) (ut : u ⊆ t) (pu : p ∈ u) (free : t.erase p ∈ A) :
    1 ≤ Ncnt A u t p := by
  have m := in_cell ht ut
  exact card_pos.mpr ⟨t.erase p,mem_filter.mpr ⟨off_cell pu m free,notMem_erase _ _,
    by rw [insert_erase (ut pu)];exact ht⟩⟩

lemma lock_count (ht : t ∈ A) (ut : u ⊆ t) (l : Locked A p t) :
    1 ≤ Lcnt A u t p :=
  card_pos.mpr ⟨t,mem_filter.mpr ⟨in_cell ht ut,l⟩⟩

lemma root_count (gen : Generates A G) (ut : u ⊆ t) (hp : p ∈ roots G u t) :
    absent A u t p = M A u t := by
  have eq : ((cell A u t).filter (p ∉ ·)) = (cell A u t).erase t := by
    ext s
    constructor
    · intro h
      obtain ⟨m,b⟩ := mem_filter.mp h
      exact mem_erase.mpr ⟨fun e ↦ b (e.symm ▸ ut (mem_filter.mp hp).1),m⟩
    intro h
    exact mem_filter.mpr ⟨(mem_erase.mp h).2,root_absent gen hp h⟩
  exact congrArg card eq

lemma cell_value (ht : t ∈ A) (ut : u ⊆ t) (pu : p ∈ u) (sh : Shared G p) :
    value G A u t p = raw (rank G p) (Dcnt A u t p) (Lcnt A u t p) (Ncnt A u t p)
      (if t.erase p ∈ A then (if Root G t u p then 2 else 1) else 0)
      (Dcnt A u t p * fee A p t) := by
  have bonus_eq (s) (hs : s ∈ cell A u t) :
      bonus G A u p s = if s = t.erase p then (if Root G t u p then 2 else 1) else 0 := by
    unfold bonus
    have e := (mem_filter.mp hs).2
    rw [e]
    by_cases b : s = t.erase p
    · subst s
      simp [Toggle,insert_erase (ut pu),ht]
    rw [if_neg b,if_neg]
    rintro ⟨m,h⟩
    apply b
    have rw' := congrArg (·.erase p) h
    rw [erase_insert m.1] at rw'
    exact rw'.symm
  have sum : (∑ s ∈ cell A u t, bonus G A u p s) =
      if t.erase p ∈ A then (if Root G t u p then 2 else 1) else 0 := by
    rw [sum_congr rfl bonus_eq]
    have iff : t.erase p ∈ cell A u t ↔ t.erase p ∈ A :=
      ⟨fun h ↦ (mem_filter.mp h).1,fun h ↦ off_cell pu (in_cell ht ut) h⟩
    simp [iff]
  have charge (s) (hs : s ∈ cell A u t) : chargeAt A u p s =
      if Unavailable A p s then fee A p t else 0 := by rw [chargeAt,(mem_filter.mp hs).2]
  rw [value,if_pos sh,total_score,sum,sum_congr rfl charge,← sum_filter,sum_const,smul_eq_mul]
  rfl

def refund (m : ℕ) : ℤ := if m ≤ 5 then 49*((m:ℤ)+1) else 315
def peak (a m : ℕ) : ℤ :=
  if a=1 then (if m=0 then 0 else if m=1 then 196 else 121*((m:ℤ)-1)+98) else 49 * (↑(m-1) : ℤ)

lemma peak_nonneg (a m : ℕ) : 0 ≤ peak a m := by unfold peak; split_ifs <;> omega

lemma root_alone {r m : ℕ} (hr : 2 ≤ r) (lo : 1 ≤ m) (hi : m ≤ 8) :
    raw r (m-1) 0 1 2 ((m-1)*432) ≤ peak 1 m := by
  rcases (show r=2 ∨ r=3 ∨ 3<r by omega) with rfl | rfl | h
  · simp [raw,wt,levy,factor,peak];split_ifs <;> omega
  · simp [raw,wt,levy,factor,peak];split_ifs <;> omega
  simp [raw,wt,levy,factor,peak,not_le.mpr h,show r ≠ 2 by omega,show r ≠ 3 by omega]
  split_ifs <;> omega

lemma root_multiple {r m a : ℕ} (hr : 2 ≤ r) (lo : 2 ≤ a) (hi : m ≤ 4) :
    raw r m 1 0 0 (m*504) ≤ peak a m := by
  rcases (show r=2 ∨ r=3 ∨ 3<r by omega) with rfl | rfl | h
  · simp [raw,wt,levy,factor,peak,show a ≠ 1 by omega];omega
  · simp [raw,wt,levy,factor,peak,show a ≠ 1 by omega];omega
  simp [raw,wt,levy,factor,peak,not_le.mpr h,show r ≠ 2 by omega,show r ≠ 3 by omega,
    show a ≠ 1 by omega]
  omega

set_option maxRecDepth 4096 in
lemma option_paid {r m l k : ℕ} (lock : 1 ≤ l) (bal : l + k + k = m+1) :
    raw r 0 l k 0 0 ≤ -refund m := by
  by_cases h : r ≤ 3 <;> simp [raw,wt,factor,refund,h] <;> split_ifs <;> omega

lemma option_other {r m l k : ℕ} (b : Prop) [Decidable b]
    (bal : l+k+k=m+1) (on : b → 1 ≤ k) (off : ¬ b → 1 ≤ l) :
    raw r 0 l k (if b then 1 else 0) 0 ≤
      if m = 1 then ((if b then 147 else 0) - 98 : ℤ) else 0 := by
  by_cases e : b
  · have hk := on e
    by_cases h : r ≤ 3 <;> simp [raw,wt,factor,h,e] <;> split_ifs <;> omega
  have hl := off e
  by_cases h : r ≤ 3 <;> simp [raw,wt,factor,h,e] <;> split_ifs <;> omega

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
lemma net_cap {a b m : ℕ} (lo : 3 ≤ a+b) (hi : a+b ≤ 4)
    (apos : 0 < a) (sz : m ≤ 2^b) :
    (a:ℤ) * peak a m ≤ (b:ℤ) * refund m := by
  have aa : a ≤ 4 := by omega
  have bb : b ≤ 3 := by omega
  interval_cases a <;> interval_cases b <;> norm_num [peak,refund] at * <;>
    omega

lemma root_value (gen : Generates A G) (uc : IsUnionClosed A) (lin : Linear G)
    (small : Limit G) (hu : u ∈ G) (ht : t ∈ A) (ut : u ⊆ t) (hp : p ∈ roots G u t) :
    value G A u t p ≤ peak (roots G u t).card (M A u t) := by
  by_cases sh : Shared G p
  · obtain ⟨pu,root⟩ := mem_filter.mp hp
    have ⟨d,l⟩ := cell_stats ht ut pu
    have e := root_count gen ut hp
    have sz := partial_bound gen u t
    have ct := root_opt G u t
    have four := small _ hu
    have pos := card_pos.mpr (show (roots G u t).Nonempty from ⟨p,hp⟩)
    rw [cell_value ht ut pu sh,if_pos root]
    by_cases only : (roots G u t).card = 1
    · rw [only]
      by_cases z : M A u t = 0
      · have no : t.erase p ∉ A := by intro g; have := erase_count ht ut pu g;omega
        have lock : Locked A p t := ⟨ut pu,no⟩
        rw [if_neg no,fee,if_pos lock,z,show Dcnt A u t p = 0 by omega,
          show Lcnt A u t p = 1 by omega,show Ncnt A u t p = 0 by omega]
        by_cases h : rank G p ≤ 3 <;> norm_num [raw,peak,wt,h]
      have single : roots G u t = {p} := by
        symm
        exact eq_of_subset_of_card_le (singleton_subset_iff.mpr hp) (by rw [only];simp)
      have free := sole_free gen uc lin hu single (Nat.pos_of_ne_zero z)
      have hk := erase_count ht ut pu free
      have m8 : M A u t ≤ 8 :=
        sz.trans (Nat.pow_le_pow_right (n:=2) (by decide) (show (opts G u t).card ≤ 3 by omega))
      rw [if_pos free,fee,if_neg (show ¬ Locked A p t from fun h ↦ h.2 free),
        show Dcnt A u t p = M A u t - 1 by omega,show Lcnt A u t p = 0 by omega,
        show Ncnt A u t p = 1 by omega]
      exact root_alone sh (Nat.pos_of_ne_zero z) m8
    have more : 2 ≤ (roots G u t).card := by omega
    have ne : ((roots G u t).erase p).Nonempty := by
      apply card_pos.mp
      rw [card_erase_of_mem hp]
      omega
    obtain ⟨q,hq⟩ := ne
    obtain ⟨qp,qr⟩ := mem_erase.mp hq
    have lock := other_lock gen ht ut pu qr qp
    have hl := lock_count ht ut lock
    have m4 : M A u t ≤ 4 :=
      sz.trans (Nat.pow_le_pow_right (n:=2) (by decide) (show (opts G u t).card ≤ 2 by omega))
    rw [if_neg lock.2,fee,if_pos lock,show Dcnt A u t p = M A u t by omega,
      show Lcnt A u t p = 1 by omega,show Ncnt A u t p = 0 by omega]
    exact root_multiple sh more m4
  rw [value,if_neg sh]
  exact peak_nonneg _ _

lemma option_value (gen : Generates A G) (uc : IsUnionClosed A) (lin : Linear G)
    (hu : u ∈ G) (ht : t ∈ A) (ut : u ⊆ t) (hp : p ∈ opts G u t)
    (ne : (roots G u t).Nonempty) :
    value G A u t p ≤ -refund (M A u t) := by
  obtain ⟨pu,sh,_⟩ := option_data hu hp
  obtain ⟨q,hq⟩ := ne
  have qp : q ≠ p := fun eq ↦ (mem_sdiff.mp hp).2 (eq ▸ hq)
  have locked := other_lock gen ht ut pu hq qp
  have c := lock_count ht ut locked
  have ⟨d,l⟩ := cell_stats ht ut pu
  have z := no_absent gen uc lin hu hp
  rw [cell_value ht ut pu sh,if_neg locked.2,z,zero_mul]
  exact option_paid c (by omega)

lemma free_value (gen : Generates A G) (uc : IsUnionClosed A) (lin : Linear G)
    (hu : u ∈ G) (ht : t ∈ A) (ut : u ⊆ t) (hp : p ∈ opts G u t) :
    value G A u t p ≤
    if M A u t = 1 then ((if t.erase p ∈ A then 147 else 0) - 98 : ℤ) else 0 := by
  obtain ⟨pu,sh,_⟩ := option_data hu hp
  have ⟨d,l⟩ := cell_stats ht ut pu
  have z := no_absent gen uc lin hu hp
  have no : ¬ Root G t u p := fun h ↦ (mem_sdiff.mp hp).2 (mem_filter.mpr ⟨pu,h⟩)
  rw [cell_value ht ut pu sh,if_neg no,z,zero_mul]
  exact option_other _ (by omega) (erase_count ht ut pu)
    (fun h ↦ lock_count ht ut ⟨ut pu,h⟩)

lemma free_count (ht : t ∈ A) (ut : u ⊆ t) :
    (u.filter fun p ↦ t.erase p ∈ A).card ≤ M A u t := by
  apply card_le_card_of_injOn (fun p ↦ t.erase p)
  · intro p hp
    obtain ⟨pu,e⟩ := mem_filter.mp hp
    exact mem_erase.mpr ⟨erase_ne_self.mpr (ut pu),off_cell pu (in_cell ht ut) e⟩
  intro p hp q hq eq
  change t.erase p = t.erase q at eq
  by_contra ne
  have pt := ut (mem_filter.mp hp).1
  have m := mem_erase.mpr (show p ≠ q ∧ p ∈ t from ⟨ne,pt⟩)
  rw [← eq] at m
  exact notMem_erase _ _ m

lemma cell_nonpos (gen : Generates A G) (uc : IsUnionClosed A) (lin : Linear G)
    (small : Limit G) (hu : u ∈ G) (ht : t ∈ A) (ut : u ⊆ t)
    (big : 3 ≤ u.card) : (∑ p ∈ u, value G A u t p) ≤ 0 := by
  by_cases ne : (roots G u t).Nonempty
  · have a := sum_le_sum (s:=roots G u t) (fun _ hp ↦ root_value gen uc lin small hu ht ut hp)
    have b := sum_le_sum (s:=opts G u t) (fun _ hp ↦ option_value gen uc lin hu ht ut hp ne)
    rw [sum_const,nsmul_eq_mul] at a b
    have ct := root_opt G u t
    have high := small _ hu
    have n := net_cap (a:=(roots G u t).card) (b:=(opts G u t).card)
      (by omega) (by omega) (card_pos.mpr ne) (partial_bound gen u t)
    have eq : (∑ p ∈ opts G u t, value G A u t p) +
        (∑ p ∈ roots G u t, value G A u t p) = ∑ p ∈ u, value G A u t p :=
      sum_sdiff (filter_subset _ _)
    rw [mul_neg] at b
    omega
  have sub (p) (hp : p ∈ u) : p ∈ opts G u t :=
    mem_sdiff.mpr ⟨hp,fun h ↦ ne ⟨p,h⟩⟩
  have a := sum_le_sum (s:=u) (fun p hp ↦ free_value gen uc lin hu ht ut (sub p hp))
  refine a.trans ?_
  by_cases one : M A u t = 1
  · have count := free_count ht ut
    simp only [if_pos one,sum_sub_distrib]
    rw [← sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]
    omega
  simp [one]

lemma generator_nonpos (gen : Generates A G) (uc : IsUnionClosed A) (lin : Linear G)
    (small : Limit G) (rare : Rare A) (hu : u ∈ G) :
    (∑ p ∈ u, if Shared G p then ∑ s ∈ A, score G A u p s else 0) ≤ 0 := by
  by_cases ne : u = ∅
  · simp [ne]
  let J := A.filter (u ⊆ ·)
  have each (t) (ht : t ∈ J) :
      (∑ p ∈ u, value G A u t p) ≤ 0 := by
    obtain ⟨a,b⟩ := mem_filter.mp ht
    exact cell_nonpos gen uc lin small hu a b (min_three uc rare (gen.1 hu) ne)
  have incl (s) (hs : s ∈ A) : s ∪ u ∈ J :=
    mem_filter.mpr ⟨uc _ hs _ (gen.1 hu),subset_union_right⟩
  have eq (p) (_ : p ∈ u) :
      (if Shared G p then ∑ s ∈ A, score G A u p s else 0) = ∑ t ∈ J, value G A u t p := by
    by_cases sh : Shared G p
    · simp only [value,sh,if_true,cell]
      exact (sum_fiberwise_of_maps_to incl _).symm
    simp [value,sh]
  rw [sum_congr rfl eq,sum_comm]
  exact sum_nonpos each

lemma total_nonpos (gen : Generates A G) (uc : IsUnionClosed A) (lin : Linear G)
    (small : Limit G) (rare : Rare A) :
    (∑ p ∈ sharedPoints G A, ∑ u ∈ G.filter (p ∈ ·), ∑ s ∈ A, score G A u p s) ≤ 0 := by
  simp only [sum_filter]
  rw [sum_comm]
  refine sum_nonpos ?_
  intro u hu
  have eq : (sharedPoints G A).filter (· ∈ u) = u.filter (Shared G) := by
    ext p
    constructor
    · intro h
      obtain ⟨m,pu⟩ := mem_filter.mp h
      exact mem_filter.mpr ⟨pu,(mem_filter.mp m).2⟩
    intro h
    obtain ⟨pu,w⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_biUnion.mpr ⟨u,gen.1 hu,pu⟩,w⟩,pu⟩
  rw [← sum_filter,eq,sum_filter]
  exact generator_nonpos gen uc lin small rare hu

/-- Frankl's half-frequency conclusion for union-closed families
generated by members of size at most four, assuming distinct generators
meet in at most one point. There is no bound on the number of
generators containing each point. -/
theorem linear_four_half [Nonempty n] (ha : A ≠ {∅}) (uc : IsUnionClosed A)
    (gen : Generates A G) (lin : Linear G) (small : Limit G) :
    ∃ i : n, (1 / 2 : ℚ) * #A ≤ #{x ∈ A | i ∈ x} := by
  by_cases r : RankTwo G
  · exact rank_two_half ha uc gen r
  unfold RankTwo at r
  push Not at r
  obtain ⟨p,hp⟩ := r
  obtain ⟨x,hx⟩ := card_pos.mp (Nat.zero_lt_of_lt hp)
  obtain ⟨gx,px⟩ := mem_filter.mp hx
  have ne : (sharedPoints G A).Nonempty :=
    ⟨p,mem_filter.mpr ⟨mem_biUnion.mpr ⟨x,gen.1 gx,px⟩,hp.le⟩⟩
  by_contra! bad
  have rare : Rare A := by
    intro i
    have h : 2*((A.filter (i ∈ ·)).card:ℚ) < A.card := by linarith [bad i]
    exact_mod_cast h
  have less := sum_lt_sum_of_nonempty ne (fun q _ ↦ locked_lt rare q)
  have cap := all_fees gen uc lin small
  have a := sum_le_sum (s:=sharedPoints G A)
    (fun _ h ↦ point_score gen rare (mem_filter.mp h).2)
  rw [sum_add_distrib,← mul_sum,← Nat.cast_sum,← Nat.cast_sum] at a
  have b := total_nonpos gen uc lin small rare
  omega
end
end FranklQuartic
#print axioms FranklQuartic.linear_four_half
