import GraphQuintic

/-!
# Linear generation by members of size at most six

Weights depending on generator size and the number of generators
through a point combine with direct lock marking. Small fibres without
any uniquely supported point satisfy a separate incidence bound.
-/
namespace FranklSix
open Finset UnionClosed FranklGraph FranklLinear FranklTransversal FranklQuartic FranklQuintic
variable {n : Type*} [DecidableEq n] {A G : Finset (Finset n)}
variable {s t u v x : Finset n} {i j p q : n}
noncomputable section
open scoped Classical

/-- Each incidence receives a coefficient depending on the generator size. -/
def scale (d : ℕ) : ℤ := if d ≤ 4 then 6 else 4

/-- Remaining coefficients are determined by the number of generators
through the point. -/
def rates (r : ℕ) : ℤ × ℤ × ℤ × ℤ :=
  if r=2 then (2,14,14,4)
  else if r=3 then (2,12,18,6)
  else if r=4 then (6,8,16,24)
  else if r=5 then (10,4,10,50)
  else if r=6 then (10,4,12,60)
  else if r=7 then (10,2,7,70)
  else (12,0,0,96)

def pay (r : ℕ) := (rates r).1
def tax (r : ℕ) := (rates r).2.1
def gain (r : ℕ) := (rates r).2.2.1
def cost (r : ℕ) := (rates r).2.2.2

def extra (r D N B H : ℕ) : ℤ :=
  pay r * D - tax r * N + gain r * B - cost r * H

def tally (d r D L N B H : ℕ) : ℤ :=
  scale d * ((D:ℤ) - L) + extra r D N B H

def term (G A : Finset (Finset n)) (u : Finset n) (p : n) (s : Finset n) :=
  tally u.card (rank G p) (if Unavailable A p s then 1 else 0) (if Locked A p s then 1 else 0)
    (if Toggle A p s then 1 else 0) (bonus G A u p s) (if Mark G A u p s then 1 else 0)

def total (G A : Finset (Finset n)) (u t : Finset n) (p : n) :=
  if Shared G p then ∑ s ∈ cell A u t, term G A u p s else 0

lemma term_sum (G A F : Finset (Finset n)) (u : Finset n) (p : n) :
    (∑ s ∈ F, term G A u p s) =
      tally u.card (rank G p) (F.filter (Unavailable A p)).card (F.filter (Locked A p)).card
        (F.filter (Toggle A p)).card (∑ s ∈ F, bonus G A u p s)
          (F.filter (Mark G A u p)).card := by
  simp only [term,tally,extra,mul_sub,sum_sub_distrib,sum_add_distrib,← mul_sum,← Nat.cast_sum]
  simp

lemma rate_laws {r : ℕ} (hr : 2 ≤ r) :
    0 ≤ gain r ∧ 0 ≤ cost r ∧ 2*gain r = (r:ℤ)*tax r ∧ cost r ≤ (r:ℤ)*pay r := by
  unfold gain cost pay tax rates
  split_ifs <;> norm_num <;> omega

lemma positive_term (gen : Generates A G) (rare : Rare A) (sh : Shared G p) :
    0 < ∑ u ∈ G.filter (p ∈ ·), ∑ s ∈ A, term G A u p s := by
  let r := rank G p
  have hr : 2 ≤ r := sh
  have dv :
      2 * ((A.filter (Toggle A p)).card : ℤ) ≤
        ↑(∑ u ∈ G.filter (p ∈ ·), ∑ s ∈ A, bonus G A u p s : ℕ) := by
    exact_mod_cast visits gen p
  have hm : ((∑ u ∈ G.filter (p ∈ ·), (A.filter (Mark G A u p)).card : ℕ):ℤ) ≤
      (A.filter (Locked A p)).card := by exact_mod_cast marked_bound gen p
  obtain ⟨aw,mw,ce,cv⟩ := rate_laws hr
  have diff : ((A.filter (Locked A p)).card : ℤ) < ((A.filter (Unavailable A p)).card : ℤ) :=
    by exact_mod_cast locked_lt rare p
  have b := mul_le_mul_of_nonneg_left dv aw
  have q := mul_le_mul_of_nonneg_right cv
    (show 0 ≤ ((A.filter (Unavailable A p)).card : ℤ) by positivity)
  have c := congrArg (fun a : ℤ ↦ a * (A.filter (Toggle A p)).card) ce
  have h := mul_le_mul_of_nonneg_left (hm.trans diff.le) mw
  simp only [term_sum,tally,sum_add_distrib]
  refine add_pos_of_pos_of_nonneg ?_ ?_
  · have ne : (G.filter (p ∈ ·)).Nonempty := card_pos.mp (show 0 < r by omega)
    exact sum_pos (fun _ _ ↦ mul_pos (by unfold scale; split <;> omega) (sub_pos.mpr diff)) ne
  simp only [extra,sum_sub_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum,
    ← Nat.cast_sum]
  unfold r at *
  unfold rank at *
  linarith only [b,q,c,h]
lemma term_formula (ht : t ∈ A) (ut : u ⊆ t) (pu : p ∈ u) (sh : Shared G p) :
    total G A u t p = tally u.card (rank G p) (Dcnt A u t p) (Lcnt A u t p) (Ncnt A u t p)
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
  rw [total,if_pos sh,term_sum,sum,take]
  rfl

def topBill (d a m : ℕ) : ℤ :=
  let w := scale d
  let z : ℤ := m
  if a=1 then
    if m≤2 then (w+6)*(z-1)+24
    else if m≤11 then (w+10)*(z-1)+20
    else (w+12)*(z-1)
  else
    if m≤1 then 0
    else if m≤5 then w*(z-1)+2*z-4
    else if m≤6 then w*(z-1)+6*z-24
    else w*(z-1)+10*z-50

def refund (d b m : ℕ) : ℤ :=
  let z : ℤ := m
  let l := m - 2^(b-1)
  if d≤4 then 6*(z+1)+(if l=0 then 0 else 6)
  else if b=5 then 3*z+4
  else 4*(z+1)+(if l=0 then 0 else if b≤3 ∨ l≤3 then 4*(l:ℤ)+6 else 18)

lemma top_nonneg (d a m : ℕ) : 0 ≤ topBill d a m := by
  simp only [topBill,scale]
  split_ifs <;> omega

set_option maxHeartbeats 800000 in
lemma alone {r m : ℕ} (d : ℕ) (lo : 1 ≤ m) :
    tally d r (m-1) 0 1 2 0 ≤ topBill d 1 m := by
  simp only [tally,extra,topBill,scale,pay,tax,gain,cost,rates]
  split_ifs <;> norm_num <;> omega

set_option maxHeartbeats 800000 in
lemma many {m a : ℕ} (d r : ℕ) (lo : 2 ≤ a) (hi : m ≤ 16) :
    tally d r m 1 0 0 1 ≤ topBill d a m := by
  simp only [tally,extra,topBill,scale,pay,tax,gain,cost,rates]
  split_ifs <;> norm_num <;> omega

set_option maxHeartbeats 1800000 in
lemma opt_loss {r m d b l k : ℕ} (dl : d ≤ 6) (bd : b < d) (sz : m ≤ 2^b)
    (lock : 1 ≤ l) (bal : l+k+k=m+1) (prior : m ≤ 2^(b-1)+k) :
    tally d r 0 l k 0 (if 0 < k then 1 else 0) ≤ -refund d b m := by
  have val : d ≤ 4 → m ≤ 8 := by
    intro h
    exact sz.trans (Nat.pow_le_pow_right (n:=2) (by decide) (show b ≤ 3 by omega))
  have val' : b ≤ 3 → m ≤ 8 := fun h ↦ sz.trans (Nat.pow_le_pow_right (n:=2) (by decide) h)
  have val4 : b < 5 → m ≤ 16 := fun h ↦ sz.trans
    (Nat.pow_le_pow_right (n:=2) (by decide) (show b ≤ 4 by omega))
  have val5 : m ≤ 32 := sz.trans
    (Nat.pow_le_pow_right (n:=2) (by decide) (show b ≤ 5 by omega))
  have lower : b ≤ 3 → m - 2^(b-1) ≤ 4 := by
    intro hb
    interval_cases b <;> norm_num at * <;> omega
  simp only [tally,extra,refund,scale,pay,tax,gain,cost,rates]
  split_ifs <;> norm_num <;> omega

set_option maxHeartbeats 1200000 in
lemma small_cell {r m d l k : ℕ} (b : Prop) [Decidable b]
    (bal : l+k+k=m+1) (on : b → 1 ≤ k) (off : ¬ b → 1 ≤ l) (zero : ¬ b → k = 0) :
    3 * tally d r 0 l k (if b then 1 else 0) 0 ≤
      if m ≤ 5 then scale d * (4*(k:ℤ) + (if b then 8 else 0) - 3*((m:ℤ)+1)) else 0 := by
  simp only [tally,extra,scale,pay,tax,gain,cost,rates]
  by_cases h : b
  · have := on h
    rw [if_pos h,if_pos h]
    split_ifs <;> norm_num <;> omega
  have := zero h
  have := off h
  rw [if_neg h,if_neg h]
  split_ifs <;> norm_num <;> omega

set_option maxHeartbeats 2000000 in
lemma fibre_budget {a b m : ℕ} (lo : 3 ≤ a+b) (hi : a+b ≤ 6)
    (apos : 0 < a) (sz : m ≤ 2^b) :
    (a:ℤ) * topBill (a+b) a m ≤ (b:ℤ) * refund (a+b) b m := by
  have aa : a ≤ 6 := by omega
  have bb : b ≤ 5 := by omega
  interval_cases a <;> interval_cases b <;> norm_num [topBill,refund,scale] at * <;> omega

lemma all_opts (no : ¬ (roots G u t).Nonempty) (q : n) (qu : q ∈ u) : q ∈ opts G u t :=
  mem_sdiff.mpr ⟨qu,fun a ↦ no ⟨q,a⟩⟩

lemma close_cell (gen : Generates A G) (uc : IsUnionClosed A) (lin : Linear G)
    (hu : u ∈ G) (no : ¬ (roots G u t).Nonempty) (hs : s ∈ cell A u t)
    {B : Finset n} (sub : B ⊆ u) : s ∪ B ∈ cell A u t := by
  induction B using Finset.induction_on with
  | empty => simpa using hs
  | @insert q B _ ih =>
    have qu := sub (mem_insert_self q B)
    have prior := ih ((subset_insert q B).trans sub)
    rw [union_insert]
    by_cases has : q ∈ s ∪ B
    · rwa [insert_eq_of_mem has]
    exact on_cell qu prior (option_toggle gen uc lin hu (all_opts no q qu) prior has)

lemma no_removal (gen : Generates A G) (uc : IsUnionClosed A) (lin : Linear G)
    (hu : u ∈ G) (no : ¬ (roots G u t).Nonempty) (h : t.erase p ∉ A) :
    Ncnt A u t p = 0 := by
  unfold Ncnt
  refine card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp ?_)
  rintro ⟨s,hs⟩
  obtain ⟨m,e⟩ := mem_filter.mp hs
  have eq : t.erase p = s ∪ u.erase p := by
    rw [← (mem_filter.mp m).2]
    ext q
    by_cases ne : q = p
    · subst q
      simp [e.1]
    simp [ne]
  apply h
  rw [eq]
  exact (mem_filter.mp (close_cell gen uc lin hu no m (erase_subset _ _))).1

lemma short_missing (gen : Generates A G) (uc : IsUnionClosed A) (lin : Linear G)
    (hu : u ∈ G) (ht : t ∈ A) (ut : u ⊆ t) (no : ¬ (roots G u t).Nonempty)
    (sz : M A u t ≤ 5) (hs : s ∈ cell A u t) : height u s ≤ 2 := by
  have bound : (u \ s).powerset.card ≤ (cell A u t).card := by
    apply card_le_card_of_injOn (fun B ↦ s ∪ B)
    · exact fun _ m ↦ close_cell gen uc lin hu no hs ((mem_powerset.mp m).trans sdiff_subset)
    intro B hB C hC e
    have recover (X) (hX : X ∈ (u \ s).powerset) : (s ∪ X) \ s = X := by
      ext q
      constructor
      · intro h
        obtain ⟨a,b⟩ := mem_sdiff.mp h
        exact (mem_union.mp a).resolve_left b
      intro h
      exact mem_sdiff.mpr ⟨mem_union_right _ h,(mem_sdiff.mp (mem_powerset.mp hX h)).2⟩
    exact (recover _ hB).symm.trans ((congrArg (· \ s) e).trans (recover _ hC))
  rw [card_powerset,cell_size ht ut] at bound
  by_contra! h
  have large := Nat.pow_le_pow_right (n:=2) (by decide)
    (show 3 ≤ (u \ s).card from h)
  omega

lemma count_thin (ht : t ∈ A) (ut : u ⊆ t) :
    (u.filter fun p ↦ t.erase p ∈ A).card ≤
      (((cell A u t).erase t).filter fun s ↦ height u s = 1).card := by
  apply card_le_card_of_injOn (fun p ↦ t.erase p)
  · intro p hp
    obtain ⟨pu,pt⟩ := mem_filter.mp hp
    have e : u \ t.erase p = {p} := by
      ext q
      by_cases ne : q = p
      · subst q
        simp [pu]
      simp [ne]
      exact fun h ↦ ut h
    refine mem_filter.mpr ⟨mem_erase.mpr ⟨erase_ne_self.mpr (ut pu),
      off_cell pu (in_cell ht ut) pt⟩,?_⟩
    simp [height,e]
  intro p hp q _ eq
  change t.erase p = t.erase q at eq
  by_contra ne
  have m := mem_erase.mpr (show p ≠ q ∧ p ∈ t from ⟨ne,ut (mem_filter.mp hp).1⟩)
  rw [← eq] at m
  exact notMem_erase _ _ m

lemma small_incidence (gen : Generates A G) (uc : IsUnionClosed A) (lin : Linear G)
    (hu : u ∈ G) (ht : t ∈ A) (ut : u ⊆ t) (no : ¬ (roots G u t).Nonempty)
    (sz : M A u t ≤ 5) :
    (∑ p ∈ u, Ncnt A u t p) + (u.filter fun p ↦ t.erase p ∈ A).card ≤ 2 * M A u t := by
  let P := (cell A u t).erase t
  have ne (s) (hs : s ∈ P) :
      height u s + (if height u s = 1 then 1 else 0) ≤ 2 := by
    have := short_missing gen uc lin hu ht ut no sz (mem_erase.mp hs).2
    split <;> omega
  have bound := sum_le_sum ne
  rw [sum_add_distrib,← sum_filter,sum_const,sum_const,smul_eq_mul,smul_eq_mul,mul_one,
    mul_comm _ 2] at bound
  have each (p) (hp : p ∈ u) : Ncnt A u t p = absent A u t p := by
    have e := (cell_stats ht ut hp).1
    rw [no_absent gen uc lin hu (all_opts no p hp),zero_add] at e
    exact e
  have sum : (∑ p ∈ u, Ncnt A u t p) = ∑ s ∈ P, height u s := by
    rw [sum_congr rfl each]
    change (∑ p ∈ u, ((cell A u t).filter (p ∉ ·)).card) = _
    rw [swap_card u (cell A u t) (fun p s ↦ p ∉ s)]
    have e (s : Finset n) : (u.filter fun p ↦ p ∉ s) = u \ s := by ext; simp
    simp only [e]
    change (∑ s ∈ cell A u t, height u s) = _
    have top : height u t = 0 := by simp [height,sdiff_eq_empty_iff_subset.mpr ut]
    rw [← add_sum_erase _ _ (in_cell ht ut),top,zero_add]
  rw [sum]
  exact (Nat.add_le_add_left (count_thin ht ut) _).trans bound

lemma root_total (gen : Generates A G) (uc : IsUnionClosed A) (lin : Linear G)
    (small : u.card ≤ 6)
    (hu : u ∈ G) (ht : t ∈ A) (ut : u ⊆ t) (hp : p ∈ roots G u t) :
    total G A u t p ≤ topBill u.card (roots G u t).card (M A u t) := by
  by_cases sh : Shared G p
  · obtain ⟨pu,root⟩ := mem_filter.mp hp
    have ⟨d,l⟩ := cell_stats ht ut pu
    have e := root_count gen ut hp
    have rn : (roots G u t).Nonempty := ⟨p,hp⟩
    have pos := card_pos.mpr rn
    rw [term_formula ht ut pu sh,if_pos root]
    by_cases z : M A u t = 0
    · have no : t.erase p ∉ A := by intro g;have := erase_count ht ut pu g;omega
      have off : ¬ Mark G A u p t := by intro a;have := a.2.2.2;omega
      rw [if_neg no,if_neg off,show Dcnt A u t p = 0 by omega,
        show Lcnt A u t p = 1 by omega,show Ncnt A u t p = 0 by omega]
      have bound := top_nonneg u.card (roots G u t).card (M A u t)
      simp only [tally,extra,Nat.cast_zero,mul_zero,sub_zero,zero_sub,add_zero,Nat.cast_one]
      unfold scale
      split <;> omega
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
      exact alone u.card (Nat.pos_of_ne_zero z)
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
    have ct := root_opt G u t
    have m16 : M A u t ≤ 16 := (partial_bound gen u t).trans
      (Nat.pow_le_pow_right (n:=2) (by decide) (show (opts G u t).card ≤ 4 by omega))
    exact many _ _ more m16
  rw [total,if_neg sh]
  exact top_nonneg _ _ _

lemma opt_total (gen : Generates A G) (uc : IsUnionClosed A) (lin : Linear G)
    (small : u.card ≤ 6)
    (hu : u ∈ G) (ht : t ∈ A) (ut : u ⊆ t) (hp : p ∈ opts G u t)
    (ne : (roots G u t).Nonempty) :
    total G A u t p ≤ -refund u.card (opts G u t).card (M A u t) := by
  obtain ⟨pu,sh,_⟩ := option_data hu hp
  obtain ⟨q,hq⟩ := ne
  have qp : q ≠ p := fun eq ↦ (mem_sdiff.mp hp).2 (eq ▸ hq)
  have locked := other_lock gen ht ut pu hq qp
  have c := lock_count ht ut locked
  have ⟨d,l⟩ := cell_stats ht ut pu
  have z := no_absent gen uc lin hu hp
  have iff : Mark G A u p t ↔ 0 < Ncnt A u t p :=
    ⟨fun h ↦ by have := h.2.2.2;omega,fun _ ↦ ⟨ut,locked,⟨q,hq⟩,by omega⟩⟩
  rw [term_formula ht ut pu sh,if_neg locked.2,z,if_congr iff rfl rfl]
  have ct := root_opt G u t
  have rn := card_pos.mpr (show (roots G u t).Nonempty from ⟨q,hq⟩)
  exact opt_loss small (by omega) (partial_bound gen u t) c (by omega) (partial_with gen uc lin hu hp)

lemma none_total (gen : Generates A G) (uc : IsUnionClosed A) (lin : Linear G)
    (hu : u ∈ G) (ht : t ∈ A) (ut : u ⊆ t) (hp : p ∈ opts G u t)
    (no : ¬ (roots G u t).Nonempty) :
    3 * total G A u t p ≤
      if M A u t ≤ 5 then scale u.card * (4*(Ncnt A u t p:ℤ) +
        (if t.erase p ∈ A then 8 else 0) - 3*((M A u t:ℤ)+1)) else 0 := by
  obtain ⟨pu,sh,_⟩ := option_data hu hp
  have ⟨d,l⟩ := cell_stats ht ut pu
  have z := no_absent gen uc lin hu hp
  have nr : ¬ Root G t u p := fun h ↦ (mem_sdiff.mp hp).2 (mem_filter.mpr ⟨pu,h⟩)
  have off : ¬ Mark G A u p t := fun h ↦ no h.2.2.1
  rw [term_formula ht ut pu sh,if_neg nr,z,if_neg off]
  exact small_cell _ (by omega) (erase_count ht ut pu)
    (fun h ↦ lock_count ht ut ⟨ut pu,h⟩) (no_removal gen uc lin hu no)

lemma fibre_bound_six (gen : Generates A G) (uc : IsUnionClosed A) (lin : Linear G)
    (small : ∀ x ∈ G, x.card ≤ 6) (hu : u ∈ G) (ht : t ∈ A) (ut : u ⊆ t)
    (big : 3 ≤ u.card) : (∑ p ∈ u, total G A u t p) ≤ 0 := by
  by_cases ne : (roots G u t).Nonempty
  · have a := sum_le_sum (s:=roots G u t) (fun _ hp ↦ root_total gen uc lin (small _ hu) hu ht ut hp)
    have b := sum_le_sum (s:=opts G u t) (fun _ hp ↦ opt_total gen uc lin (small _ hu) hu ht ut hp ne)
    rw [sum_const,nsmul_eq_mul] at a b
    have ct := root_opt G u t
    have high := small _ hu
    have n := fibre_budget (a:=(roots G u t).card) (b:=(opts G u t).card)
      (by omega) (by omega) (card_pos.mpr ne) (partial_bound gen u t)
    have eq : (∑ p ∈ opts G u t, total G A u t p) +
        (∑ p ∈ roots G u t, total G A u t p) = ∑ p ∈ u, total G A u t p :=
      sum_sdiff (filter_subset _ _)
    rw [show (roots G u t).card + (opts G u t).card = u.card by omega] at n
    rw [mul_neg] at b
    omega
  have sub (p) (hp : p ∈ u) : p ∈ opts G u t :=
    mem_sdiff.mpr ⟨hp,fun h ↦ ne ⟨p,h⟩⟩
  have a := sum_le_sum (s:=u) (fun p hp ↦ none_total gen uc lin hu ht ut (sub p hp) ne)
  rw [← mul_sum] at a
  by_cases sm : M A u t ≤ 5
  · have thin := small_incidence gen uc lin hu ht ut ne sm
    have f := free_count ht ut
    have subf := card_filter_le u (fun p ↦ t.erase p ∈ A)
    simp only [if_pos sm] at a
    rw [← mul_sum,sum_sub_distrib,sum_add_distrib,← mul_sum,← Nat.cast_sum,
      ← sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul] at a
    have nb : 4 * (∑ p ∈ u, Ncnt A u t p) + 8 * (u.filter fun p ↦ t.erase p ∈ A).card ≤
        u.card * (3 * (M A u t + 1)) := by
      generalize M A u t = m at thin f sm ⊢
      interval_cases m <;> omega
    have nb' : 4 * ((∑ p ∈ u, Ncnt A u t p : ℕ):ℤ) +
        ((u.filter fun p ↦ t.erase p ∈ A).card:ℤ) * 8 ≤ (u.card:ℤ)*(3*((M A u t:ℤ)+1)) := by
      rw [mul_comm _ 8]
      exact_mod_cast nb
    have h := mul_nonpos_of_nonneg_of_nonpos
      (show 0 ≤ scale u.card by unfold scale; split <;> omega) (sub_nonpos.mpr nb')
    omega
  simp only [if_neg sm,sum_const_zero] at a
  omega

lemma generator_bound_six (gen : Generates A G) (uc : IsUnionClosed A) (lin : Linear G)
    (small : ∀ x ∈ G, x.card ≤ 6) (rare : Rare A) (hu : u ∈ G) :
    (∑ p ∈ u, if Shared G p then ∑ s ∈ A, term G A u p s else 0) ≤ 0 := by
  by_cases ne : u = ∅
  · simp [ne]
  let J := A.filter (u ⊆ ·)
  have each (t) (ht : t ∈ J) :
      (∑ p ∈ u, total G A u t p) ≤ 0 := by
    obtain ⟨a,b⟩ := mem_filter.mp ht
    exact fibre_bound_six gen uc lin small hu a b (min_three uc rare (gen.1 hu) ne)
  have incl (s) (hs : s ∈ A) : s ∪ u ∈ J :=
    mem_filter.mpr ⟨uc _ hs _ (gen.1 hu),subset_union_right⟩
  have eq (p) (_ : p ∈ u) :
      (if Shared G p then ∑ s ∈ A, term G A u p s else 0) = ∑ t ∈ J, total G A u t p := by
    by_cases sh : Shared G p
    · simp only [total,sh,if_true,cell]
      exact (sum_fiberwise_of_maps_to incl _).symm
    simp [total,sh]
  rw [sum_congr rfl eq,sum_comm]
  exact sum_nonpos each

lemma upper_bound_six (gen : Generates A G) (uc : IsUnionClosed A) (lin : Linear G)
    (small : ∀ x ∈ G, x.card ≤ 6) (rare : Rare A) :
    (∑ p ∈ sharedPoints G A, ∑ u ∈ G.filter (p ∈ ·), ∑ s ∈ A, term G A u p s) ≤ 0 := by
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
  exact generator_bound_six gen uc lin small rare hu


/-- Frankl's half-frequency conclusion for union-closed families
generated by members of size at most six, assuming distinct generators
meet in at most one point. There is no bound on the number of
generators containing each point. -/
theorem linear_six_half [Nonempty n] (ha : A ≠ {∅}) (uc : IsUnionClosed A)
    (gen : Generates A G) (lin : Linear G) (small : ∀ x ∈ G, x.card ≤ 6) :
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
    (fun _ h ↦ positive_term gen rare (mem_filter.mp h).2) ne
  exact not_lt_of_ge (upper_bound_six gen uc lin small rare) pos
end
end FranklSix
#print axioms FranklSix.linear_six_half
