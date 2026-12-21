import GraphQuartic

/-!
# Linear generation by members of size at most five

At an output row, charge a locked point directly whenever a generator
has a uniquely supported point and the locked point can be absent in
the corresponding fibre. Each lock can be charged at most once.
-/
namespace FranklQuintic
open Finset UnionClosed FranklGraph FranklLinear FranklTransversal FranklQuartic
variable {n : Type*} [DecidableEq n] {A G : Finset (Finset n)}
variable {s t u v x : Finset n} {i j p q : n}
noncomputable section
open scoped Classical

/-- Mark a lock when the generator has a root and p is absent
somewhere in its fibre at t. -/
def Mark (G A : Finset (Finset n)) (u : Finset n) (p : n) (t : Finset n) :=
  u ⊆ t ∧ Locked A p t ∧ (roots G u t).Nonempty ∧ 0 < absent A u t p

lemma mark_unique (gen : Generates A G) (hu : u ∈ G)
    (pv : p ∈ v) (a : Mark G A u p t) (b : Mark G A v p t) : u = v := by
  obtain ⟨q,hq⟩ := b.2.2.1
  obtain ⟨qv,e⟩ := mem_filter.mp hq
  obtain ⟨s,hs⟩ := card_pos.mp a.2.2.2
  obtain ⟨hs,np⟩ := mem_filter.mp hs
  have st := row_subset hs
  obtain ⟨hs,h⟩ := mem_filter.mp hs
  have nots : q ∉ s := by
    intro qs
    obtain ⟨x,hx,qx,xs⟩ := gen.2 _ hs _ qs
    have xv := e x hx qx (xs.trans st)
    exact np (xs (xv.symm ▸ pv))
  have qt := b.1 qv
  rw [← h] at qt
  exact e _ hu ((mem_union.mp qt).resolve_left nots) a.1

lemma marked_bound (gen : Generates A G) (p : n) :
    (∑ u ∈ G.filter (p ∈ ·), (A.filter (Mark G A u p)).card) ≤
      (A.filter (Locked A p)).card := by
  rw [swap_card _ A (fun u ↦ Mark G A u p)]
  have each (t) (_ : t ∈ A) :
      ((G.filter (p ∈ ·)).filter fun u ↦ Mark G A u p t).card ≤
        if Locked A p t then 1 else 0 := by
    split
    · refine card_le_one.mpr ?_
      intro u hu v hv
      obtain ⟨gu,a⟩ := mem_filter.mp hu
      obtain ⟨gv,b⟩ := mem_filter.mp hv
      exact mark_unique gen (mem_filter.mp gu).1 (mem_filter.mp gv).2 a b
    next no =>
      rw [nonpos_iff_eq_zero,card_eq_zero]
      exact not_nonempty_iff_eq_empty.mp (by
        rintro ⟨u,hu⟩
        exact no (mem_filter.mp hu).2.2.1)
  simpa using (sum_le_sum each)

/-- Coefficients by the number of generators supporting the point. -/
def tune (r : ℕ) : ℤ := if r=2 then 1 else if r=3 then 2 else if r=4 then 3 else 4
def award (r : ℕ) : ℤ := if r=2 then 3 else if r=3 then 3 else if r=4 then 2 else 0
def worth (r : ℕ) : ℤ := tune r * tune r - 1

def net (r D L N B H : ℕ) : ℤ :=
  tune r * D - L - (4-tune r) * N + award r * B - worth r * H

def entry (G A : Finset (Finset n)) (u : Finset n) (p : n) (s : Finset n) :=
  net (rank G p) (if Unavailable A p s then 1 else 0) (if Locked A p s then 1 else 0)
    (if Toggle A p s then 1 else 0) (bonus G A u p s) (if Mark G A u p s then 1 else 0)

def points (G A : Finset (Finset n)) (u t : Finset n) (p : n) :=
  if Shared G p then ∑ s ∈ cell A u t, entry G A u p s else 0

lemma entry_sum (G A F : Finset (Finset n)) (u : Finset n) (p : n) :
    (∑ s ∈ F, entry G A u p s) =
      net (rank G p) (F.filter (Unavailable A p)).card (F.filter (Locked A p)).card
        (F.filter (Toggle A p)).card (∑ s ∈ F, bonus G A u p s)
          (F.filter (Mark G A u p)).card := by
  simp only [entry,net,sum_sub_distrib,sum_add_distrib,← mul_sum,← Nat.cast_sum]
  simp

lemma coefficients {r : ℕ} (hr : 2 ≤ r) :
    0 ≤ award r ∧ 0 ≤ worth r ∧ 2*award r = (r:ℤ)*(4-tune r) ∧
      (r:ℤ)+worth r ≤ (r:ℤ)*tune r := by
  unfold worth tune award
  split_ifs <;> norm_num <;> omega

lemma positive (gen : Generates A G) (rare : Rare A) (sh : Shared G p) :
    0 < ∑ u ∈ G.filter (p ∈ ·), ∑ s ∈ A, entry G A u p s := by
  let r := rank G p
  have hr : 2 ≤ r := sh
  have dv :
      2 * ((A.filter (Toggle A p)).card : ℤ) ≤
        ↑(∑ u ∈ G.filter (p ∈ ·), ∑ s ∈ A, bonus G A u p s : ℕ) := by
    exact_mod_cast visits gen p
  have hm : ((∑ u ∈ G.filter (p ∈ ·), (A.filter (Mark G A u p)).card : ℕ):ℤ) ≤
      (A.filter (Locked A p)).card := by exact_mod_cast marked_bound gen p
  obtain ⟨aw,mw,ce,cv⟩ := coefficients hr
  have rpos : 0 < (r:ℤ) := by omega
  have diff : ((A.filter (Locked A p)).card : ℤ) < ((A.filter (Unavailable A p)).card : ℤ) :=
    by exact_mod_cast locked_lt rare p
  have d := mul_lt_mul_of_pos_left diff (show 0 < (r:ℤ) + worth r by omega)
  have b := mul_le_mul_of_nonneg_left dv aw
  have q := mul_le_mul_of_nonneg_right cv
    (show 0 ≤ ((A.filter (Unavailable A p)).card : ℤ) by positivity)
  have c := congrArg (fun a : ℤ ↦ a * (A.filter (Toggle A p)).card) ce
  have h := mul_le_mul_of_nonneg_left hm mw
  simp only [entry_sum,net,sum_sub_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum,
    ← Nat.cast_sum]
  unfold r at *
  unfold rank at *
  linarith only [d,b,q,c,h]

lemma partial_with (gen : Generates A G) (uc : IsUnionClosed A) (lin : Linear G)
    (hu : u ∈ G) (hp : p ∈ opts G u t) :
    M A u t ≤ 2^((opts G u t).card-1) + Ncnt A u t p := by
  let T := (cell A u t).erase t
  let Y := T.filter (p ∈ ·)
  have low : (T.filter (p ∉ ·)).card ≤ Ncnt A u t p := by
    apply card_le_card
    intro s hs
    obtain ⟨m,ns⟩ := mem_filter.mp hs
    have h := (mem_erase.mp m).2
    exact mem_filter.mpr ⟨h,option_toggle gen uc lin hu hp h ns⟩
  have sub {s v} (hs : s ∈ Y) (hv : v ∈ Y)
      (e : (s ∩ u).erase p = (v ∩ u).erase p) : s ⊆ v := by
    obtain ⟨hs,_⟩ := mem_filter.mp hs
    obtain ⟨hv,pv⟩ := mem_filter.mp hv
    intro i hi
    have m := row_subset (mem_erase.mp hs).2 hi
    rw [← (mem_filter.mp (mem_erase.mp hv).2).2] at m
    rcases mem_union.mp m with iv|iu
    · exact iv
    by_cases ne : i = p
    · exact ne.symm ▸ pv
    have w : i ∈ (s ∩ u).erase p := mem_erase.mpr ⟨ne,mem_inter.mpr ⟨hi,iu⟩⟩
    rw [e] at w
    exact (mem_inter.mp (mem_erase.mp w).2).1
  have high : Y.card ≤ ((opts G u t).erase p).powerset.card := by
    apply card_le_card_of_injOn (fun s ↦ (s ∩ u).erase p)
    · intro s hs
      refine mem_powerset.mpr ?_
      intro i hi
      obtain ⟨ne,m⟩ := mem_erase.mp hi
      obtain ⟨is',iu⟩ := mem_inter.mp m
      exact mem_erase.mpr ⟨ne,mem_sdiff.mpr ⟨iu,fun a ↦ root_absent gen a
        (mem_filter.mp hs).1 is'⟩⟩
    exact fun _ h _ k e ↦ Subset.antisymm (sub h k e) (sub k h e.symm)
  rw [card_powerset,card_erase_of_mem hp] at high
  have d : Y.card + (T.filter (p ∉ ·)).card = M A u t :=
    card_filter_add_card_filter_not (s:=T) (p ∈ ·)
  omega

lemma point_formula (ht : t ∈ A) (ut : u ⊆ t) (pu : p ∈ u) (sh : Shared G p) :
    points G A u t p = net (rank G p) (Dcnt A u t p) (Lcnt A u t p) (Ncnt A u t p)
      (if t.erase p ∈ A then (if Root G t u p then 2 else 1) else 0)
      (if Mark G A u p t then 1 else 0) := by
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
  have take : ((cell A u t).filter (Mark G A u p)).card =
      if Mark G A u p t then 1 else 0 := by
    have top {s} (h : s ∈ (cell A u t).filter (Mark G A u p)) : s = t := by
      obtain ⟨hs,m⟩ := mem_filter.mp h
      exact (union_eq_left.mpr m.1).symm.trans (mem_filter.mp hs).2
    split
    · next b =>
        exact card_eq_one.mpr ⟨t,Subset.antisymm (fun _ z ↦ mem_singleton.mpr (top z))
          (singleton_subset_iff.mpr (mem_filter.mpr ⟨in_cell ht ut,b⟩))⟩
    next no =>
      refine card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp ?_)
      rintro ⟨s,hs⟩
      exact no (top hs ▸ (mem_filter.mp hs).2)
  rw [points,if_pos sh,entry_sum,sum,take]
  rfl

def envelope (z : ℕ) : ℤ :=
  if z ≤ 1 then 0 else if z ≤ 3 then (z:ℤ)-1 else if z ≤ 5 then 2*(z:ℤ)-4
  else if z ≤ 7 then 3*(z:ℤ)-9 else 4*(z:ℤ)-16

def roof (a m : ℕ) := envelope (if a=1 then m+3 else m)

def credit (b m : ℕ) : ℤ :=
  let l := m - 2^(b-1)
  let pay := m + 1 + (if l ≤ 2 then l else 2)
  if pay ≤ 16 then pay else 16

lemma roof_nonneg (a m : ℕ) : 0 ≤ roof a m := by
  unfold roof envelope
  split_ifs <;> omega

lemma alone_bound {r m : ℕ} (_hr : 2 ≤ r) (lo : 1 ≤ m) :
    net r (m-1) 0 1 2 0 ≤ roof 1 m := by
  unfold net roof envelope tune award
  split_ifs <;> omega

lemma several_bound {r m a : ℕ} (_hr : 2 ≤ r) (lo : 2 ≤ a) :
    net r m 1 0 0 1 ≤ roof a m := by
  unfold net roof envelope worth
  unfold tune
  split_ifs <;> omega

lemma option_bound {r m b l k : ℕ}
    (lock : 1 ≤ l) (bal : l+k+k=m+1) (prior : m ≤ 2^(b-1)+k) :
    net r 0 l k 0 (if 0 < k then 1 else 0) ≤ -credit b m := by
  unfold net worth credit
  unfold tune
  dsimp only
  split_ifs <;> omega

lemma trivial_bound {r m l k : ℕ} (b : Prop) [Decidable b]
    (bal : l+k+k=m+1) (on : b → 1 ≤ k) (off : ¬ b → 1 ≤ l) :
    net r 0 l k (if b then 1 else 0) 0 ≤
      if m = 1 then ((if b then 2 else 0) - 1 : ℤ) else 0 := by
  unfold net tune award
  by_cases e : b
  · have hk := on e
    split_ifs <;> omega
  have hl := off e
  split_ifs <;> omega

set_option maxHeartbeats 1500000 in
lemma budget {a b m : ℕ} (lo : 3 ≤ a+b) (hi : a+b ≤ 5)
    (apos : 0 < a) (sz : m ≤ 2^b) :
    (a:ℤ) * roof a m ≤ (b:ℤ) * credit b m := by
  have aa : a ≤ 5 := by omega
  have bb : b ≤ 4 := by omega
  interval_cases a <;> interval_cases b <;> norm_num [roof,envelope,credit] at * <;> omega

lemma root_points (gen : Generates A G) (uc : IsUnionClosed A) (lin : Linear G)
    (hu : u ∈ G) (ht : t ∈ A) (ut : u ⊆ t) (hp : p ∈ roots G u t) :
    points G A u t p ≤ roof (roots G u t).card (M A u t) := by
  by_cases sh : Shared G p
  · obtain ⟨pu,root⟩ := mem_filter.mp hp
    have ⟨d,l⟩ := cell_stats ht ut pu
    have e := root_count gen ut hp
    have rn : (roots G u t).Nonempty := ⟨p,hp⟩
    have pos := card_pos.mpr rn
    rw [point_formula ht ut pu sh,if_pos root]
    by_cases z : M A u t = 0
    · have no : t.erase p ∉ A := by intro g;have := erase_count ht ut pu g;omega
      have off : ¬ Mark G A u p t := by intro a;have := a.2.2.2;omega
      rw [if_neg no,if_neg off,show Dcnt A u t p = 0 by omega,
        show Lcnt A u t p = 1 by omega,show Ncnt A u t p = 0 by omega]
      have bound := roof_nonneg (roots G u t).card (M A u t)
      simp only [net,Nat.cast_zero,mul_zero,sub_zero,zero_sub,add_zero,Nat.cast_one]
      omega
    by_cases only : (roots G u t).card = 1
    · rw [only]
      have single : roots G u t = {p} := by
        symm
        exact eq_of_subset_of_card_le (singleton_subset_iff.mpr hp) (by rw [only];simp)
      have free := sole_free gen uc lin hu single (Nat.pos_of_ne_zero z)
      have off : ¬ Mark G A u p t := fun a ↦ a.2.1.2 free
      have hk := erase_count ht ut pu free
      rw [if_pos free,if_neg off,show Dcnt A u t p = M A u t - 1 by omega,
        show Lcnt A u t p = 0 by omega,show Ncnt A u t p = 1 by omega]
      exact alone_bound sh (Nat.pos_of_ne_zero z)
    have more : 2 ≤ (roots G u t).card := by omega
    have ne : ((roots G u t).erase p).Nonempty := by
      apply card_pos.mp
      rw [card_erase_of_mem hp]
      omega
    obtain ⟨q,hq⟩ := ne
    obtain ⟨qp,qr⟩ := mem_erase.mp hq
    have lock := other_lock gen ht ut pu qr qp
    have hl := lock_count ht ut lock
    have on : Mark G A u p t := ⟨ut,lock,rn,by omega⟩
    rw [if_neg lock.2,if_pos on,show Dcnt A u t p = M A u t by omega,
      show Lcnt A u t p = 1 by omega,show Ncnt A u t p = 0 by omega]
    exact several_bound sh more
  rw [points,if_neg sh]
  exact roof_nonneg _ _

lemma opt_points (gen : Generates A G) (uc : IsUnionClosed A) (lin : Linear G)
    (hu : u ∈ G) (ht : t ∈ A) (ut : u ⊆ t) (hp : p ∈ opts G u t)
    (ne : (roots G u t).Nonempty) :
    points G A u t p ≤ -credit (opts G u t).card (M A u t) := by
  obtain ⟨pu,sh,_⟩ := option_data hu hp
  obtain ⟨q,hq⟩ := ne
  have qp : q ≠ p := fun eq ↦ (mem_sdiff.mp hp).2 (eq ▸ hq)
  have locked := other_lock gen ht ut pu hq qp
  have c := lock_count ht ut locked
  have ⟨d,l⟩ := cell_stats ht ut pu
  have z := no_absent gen uc lin hu hp
  have iff : Mark G A u p t ↔ 0 < Ncnt A u t p :=
    ⟨fun h ↦ by have := h.2.2.2;omega,fun _ ↦ ⟨ut,locked,⟨q,hq⟩,by omega⟩⟩
  rw [point_formula ht ut pu sh,if_neg locked.2,z,if_congr iff rfl rfl]
  exact option_bound c (by omega) (partial_with gen uc lin hu hp)

lemma none_points (gen : Generates A G) (uc : IsUnionClosed A) (lin : Linear G)
    (hu : u ∈ G) (ht : t ∈ A) (ut : u ⊆ t) (hp : p ∈ opts G u t)
    (no : ¬ (roots G u t).Nonempty) :
    points G A u t p ≤
    if M A u t = 1 then ((if t.erase p ∈ A then 2 else 0) - 1 : ℤ) else 0 := by
  obtain ⟨pu,sh,_⟩ := option_data hu hp
  have ⟨d,l⟩ := cell_stats ht ut pu
  have z := no_absent gen uc lin hu hp
  have nr : ¬ Root G t u p := fun h ↦ (mem_sdiff.mp hp).2 (mem_filter.mpr ⟨pu,h⟩)
  have off : ¬ Mark G A u p t := fun h ↦ no h.2.2.1
  rw [point_formula ht ut pu sh,if_neg nr,z,if_neg off]
  exact trivial_bound _ (by omega) (erase_count ht ut pu)
    (fun h ↦ lock_count ht ut ⟨ut pu,h⟩)

lemma fibre_bound (gen : Generates A G) (uc : IsUnionClosed A) (lin : Linear G)
    (small : ∀ x ∈ G, x.card ≤ 5) (hu : u ∈ G) (ht : t ∈ A) (ut : u ⊆ t)
    (big : 3 ≤ u.card) : (∑ p ∈ u, points G A u t p) ≤ 0 := by
  by_cases ne : (roots G u t).Nonempty
  · have a := sum_le_sum (s:=roots G u t) (fun _ hp ↦ root_points gen uc lin hu ht ut hp)
    have b := sum_le_sum (s:=opts G u t) (fun _ hp ↦ opt_points gen uc lin hu ht ut hp ne)
    rw [sum_const,nsmul_eq_mul] at a b
    have ct := root_opt G u t
    have high := small _ hu
    have n := budget (a:=(roots G u t).card) (b:=(opts G u t).card)
      (by omega) (by omega) (card_pos.mpr ne) (partial_bound gen u t)
    have eq : (∑ p ∈ opts G u t, points G A u t p) +
        (∑ p ∈ roots G u t, points G A u t p) = ∑ p ∈ u, points G A u t p :=
      sum_sdiff (filter_subset _ _)
    rw [mul_neg] at b
    omega
  have sub (p) (hp : p ∈ u) : p ∈ opts G u t :=
    mem_sdiff.mpr ⟨hp,fun h ↦ ne ⟨p,h⟩⟩
  have a := sum_le_sum (s:=u) (fun p hp ↦ none_points gen uc lin hu ht ut (sub p hp) ne)
  refine a.trans ?_
  by_cases one : M A u t = 1
  · have count := free_count ht ut
    simp only [if_pos one,sum_sub_distrib]
    rw [← sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]
    omega
  simp [one]

lemma generator_bound (gen : Generates A G) (uc : IsUnionClosed A) (lin : Linear G)
    (small : ∀ x ∈ G, x.card ≤ 5) (rare : Rare A) (hu : u ∈ G) :
    (∑ p ∈ u, if Shared G p then ∑ s ∈ A, entry G A u p s else 0) ≤ 0 := by
  by_cases ne : u = ∅
  · simp [ne]
  let J := A.filter (u ⊆ ·)
  have each (t) (ht : t ∈ J) :
      (∑ p ∈ u, points G A u t p) ≤ 0 := by
    obtain ⟨a,b⟩ := mem_filter.mp ht
    exact fibre_bound gen uc lin small hu a b (min_three uc rare (gen.1 hu) ne)
  have incl (s) (hs : s ∈ A) : s ∪ u ∈ J :=
    mem_filter.mpr ⟨uc _ hs _ (gen.1 hu),subset_union_right⟩
  have eq (p) (_ : p ∈ u) :
      (if Shared G p then ∑ s ∈ A, entry G A u p s else 0) = ∑ t ∈ J, points G A u t p := by
    by_cases sh : Shared G p
    · simp only [points,sh,if_true,cell]
      exact (sum_fiberwise_of_maps_to incl _).symm
    simp [points,sh]
  rw [sum_congr rfl eq,sum_comm]
  exact sum_nonpos each

lemma upper_bound (gen : Generates A G) (uc : IsUnionClosed A) (lin : Linear G)
    (small : ∀ x ∈ G, x.card ≤ 5) (rare : Rare A) :
    (∑ p ∈ sharedPoints G A, ∑ u ∈ G.filter (p ∈ ·), ∑ s ∈ A, entry G A u p s) ≤ 0 := by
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
  exact generator_bound gen uc lin small rare hu


/-- Frankl's half-frequency conclusion for union-closed families
generated by members of size at most five, assuming distinct generators
meet in at most one point. There is no bound on the number of
generators containing each point. -/
theorem linear_five_half [Nonempty n] (ha : A ≠ {∅}) (uc : IsUnionClosed A)
    (gen : Generates A G) (lin : Linear G) (small : ∀ x ∈ G, x.card ≤ 5) :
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
  have pos := sum_pos (s:=sharedPoints G A)
    (fun _ h ↦ positive gen rare (mem_filter.mp h).2) ne
  exact not_lt_of_ge (upper_bound gen uc lin small rare) pos
end
end FranklQuintic
#print axioms FranklQuintic.linear_five_half
