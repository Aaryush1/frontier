import GraphSix

/-!
# Linear generation by members of size at most seven

Count supporting generators at each toggle. A toggle represented by
two generators in a fibre's top row must be paid for by singly
supported toggles in the lower rows. This distinction improves the
local inequalities without a bound on point multiplicity.
-/
namespace FranklSeven
open Finset UnionClosed FranklGraph FranklLinear FranklTransversal FranklQuartic FranklQuintic
open FranklSix (no_removal small_incidence all_opts)
variable {n : Type*} [DecidableEq n] {A G : Finset (Finset n)}
variable {s t u v x : Finset n} {i j p q : n}
noncomputable section
open scoped Classical

def weight (d : ℕ) : ℤ :=
  if d=3 then 9 else if d=4 then 6 else if d=5 then 5 else if d=6 then 4 else 3

/-- Extra unavailable credit, debit for a single or multiple supports,
and awards for two or at least three supports. -/
def levels (r : ℕ) : ℤ × ℤ × ℤ × ℤ × ℤ :=
  if r=2 then (1,16,16,0,0)
  else if r=3 then (2,14,14,7,0)
  else if r=4 then (3,11,11,11,4)
  else if r=5 then (5,7,7,11,5)
  else if r=6 then (6,6,6,12,6)
  else if r=7 then (7,5,5,13,7)
  else if r=8 then (8,5,4,12,7)
  else if r=9 then (9,4,3,11,6)
  else if r=10 then (10,3,2,8,5)
  else if r=11 then (9,3,2,9,6)
  else if r=12 then (11,2,1,5,3)
  else (12,0,0,0,0)

def nu (r : ℕ) := (levels r).1
def oneFee (r : ℕ) := (levels r).2.1
def moreFee (r : ℕ) := (levels r).2.2.1
def twoPrize (r : ℕ) := (levels r).2.2.2.1
def morePrize (r : ℕ) := (levels r).2.2.2.2
def mu (r : ℕ) : ℤ := (min r 13 : ℕ) * nu r

def fee (r k : ℕ) := if k = 1 then oneFee r else moreFee r
def prize (r k : ℕ) :=
  if k = 1 then ((r:ℤ) - 1) * oneFee r
  else if k = 2 then twoPrize r else morePrize r

def through (G : Finset (Finset n)) (p : n) (t : Finset n) :=
  (G.filter (p ∈ ·)).filter (· ⊆ t)

def transfer (G A : Finset (Finset n)) (u : Finset n) (p : n) (s : Finset n) :=
  let k := (through G p (insert p s)).card
  let r := rank G p
  if Toggle A p s then
    if u ⊆ insert p s then prize r k else -fee r k
  else 0

def valueOf (d r D L H : ℕ) (b : ℤ) : ℤ :=
  weight d * ((D:ℤ)-L) + (nu r * D - mu r * H) + b

def line (G A : Finset (Finset n)) (u : Finset n) (p : n) (s : Finset n) :=
  valueOf u.card (rank G p) (if Unavailable A p s then 1 else 0)
    (if Locked A p s then 1 else 0) (if Mark G A u p s then 1 else 0)
    (transfer G A u p s)

def valueAt (G A : Finset (Finset n)) (u t : Finset n) (p : n) :=
  if Shared G p then ∑ s ∈ cell A u t, line G A u p s else 0

lemma weight_pos (d : ℕ) : 0 < weight d := by unfold weight;split_ifs <;> omega

lemma levels_high {r : ℕ} (h : 13 ≤ r) : levels r = (12,0,0,0,0) := by
  have h2 : r ≠ 2 := by omega
  have h3 : r ≠ 3 := by omega
  have h4 : r ≠ 4 := by omega
  have h5 : r ≠ 5 := by omega
  have h6 : r ≠ 6 := by omega
  have h7 : r ≠ 7 := by omega
  have h8 : r ≠ 8 := by omega
  have h9 : r ≠ 9 := by omega
  have h10 : r ≠ 10 := by omega
  have h11 : r ≠ 11 := by omega
  have h12 : r ≠ 12 := by omega
  simp [levels,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12]

lemma rate_rules (r : ℕ) :
    0 ≤ nu r ∧ 0 ≤ moreFee r ∧ moreFee r ≤ oneFee r ∧
    0 ≤ morePrize r ∧ ((r:ℤ)-2)*moreFee r ≤ 2*twoPrize r ∧
    ((r:ℤ)-3)*moreFee r ≤ 3*morePrize r := by
  by_cases h : r ≤ 12
  · interval_cases r <;> decide
  simp [nu,oneFee,moreFee,twoPrize,morePrize,levels_high (show 13 ≤ r by omega)]

lemma funds (r k : ℕ) (hk : 1 ≤ k) :
    ((r:ℤ)-k) * fee r k ≤ (k:ℤ) * prize r k := by
  obtain ⟨_,a,_,b,c,d⟩ := rate_rules r
  unfold fee prize
  split_ifs
  · next h => subst k; simp
  · next _ h => subst k; exact_mod_cast c
  have lo : 3 ≤ k := by omega
  have low : (3:ℤ) ≤ k := by exact_mod_cast lo
  exact (mul_le_mul_of_nonneg_right (sub_le_sub_left low _) a).trans
    (d.trans (mul_le_mul_of_nonneg_right low b))

lemma transfer_sum (gen : Generates A G) (p : n) (s : Finset n) :
    0 ≤ ∑ u ∈ G.filter (p ∈ ·), transfer G A u p s := by
  by_cases tg : Toggle A p s
  · let H := G.filter (p ∈ ·)
    let k := (through G p (insert p s)).card
    let r := rank G p
    obtain ⟨u,hu,pu,sub⟩ := gen.2 _ tg.2 _ (mem_insert_self _ _)
    have pos : 1 ≤ k := card_pos.mpr ⟨u,mem_filter.mpr ⟨mem_filter.mpr ⟨hu,pu⟩,sub⟩⟩
    have eq (x : Finset n) (_ : x ∈ H) :
        transfer G A x p s =
          (if x ⊆ insert p s then prize r k + fee r k else 0) - fee r k := by
      simp only [transfer,if_pos tg]
      split <;> simp [r,k]
    rw [sum_congr rfl eq,sum_sub_distrib,← sum_filter,sum_const,sum_const,
      nsmul_eq_mul,nsmul_eq_mul]
    change 0 ≤ (k:ℤ) * (prize r k + fee r k) - (r:ℤ) * fee r k
    linarith only [funds r k pos]
  simp [transfer,tg]

lemma line_sum (G A F : Finset (Finset n)) (u : Finset n) (p : n) :
    (∑ s ∈ F, line G A u p s) =
      valueOf u.card (rank G p) (F.filter (Unavailable A p)).card
        (F.filter (Locked A p)).card (F.filter (Mark G A u p)).card
        (∑ s ∈ F, transfer G A u p s) := by
  simp only [line,valueOf,mul_sub,sum_sub_distrib,sum_add_distrib,← mul_sum]
  simp

lemma positive_line (gen : Generates A G) (rare : Rare A) (sh : Shared G p) :
    0 < ∑ u ∈ G.filter (p ∈ ·), ∑ s ∈ A, line G A u p s := by
  let r := rank G p
  have hr : 2 ≤ r := sh
  have hm : ((∑ u ∈ G.filter (p ∈ ·), (A.filter (Mark G A u p)).card : ℕ):ℤ) ≤
      (A.filter (Locked A p)).card := by exact_mod_cast marked_bound gen p
  have diff : ((A.filter (Locked A p)).card : ℤ) < ((A.filter (Unavailable A p)).card : ℤ) :=
    by exact_mod_cast locked_lt rare p
  have nv := (rate_rules r).1
  have mn : 0 ≤ mu r := mul_nonneg (by positivity) nv
  have bound : mu r ≤ (r:ℤ) * nu r :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast min_le_left r 13) nv
  have q := mul_le_mul_of_nonneg_right bound
    (show 0 ≤ ((A.filter (Unavailable A p)).card : ℤ) by positivity)
  have h := mul_le_mul_of_nonneg_left (hm.trans diff.le) mn
  simp only [line_sum,valueOf,sum_add_distrib]
  refine add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg ?_ ?_) ?_
  · have ne : (G.filter (p ∈ ·)).Nonempty := card_pos.mp (show 0 < r by omega)
    exact sum_pos (fun _ _ ↦ mul_pos (weight_pos _) (sub_pos.mpr diff)) ne
  · simp only [sum_sub_distrib,sum_const,nsmul_eq_mul,← mul_sum,← Nat.cast_sum]
    unfold r at *
    unfold rank at *
    linarith only [q,h]
  rw [sum_comm]
  exact sum_nonneg (fun s _ ↦ transfer_sum gen p s)

/-- Piecewise affine bounds multiplied by eight. The breakpoints are
powers of two. -/
def peak1 (m : ℕ) : ℤ :=
  let z : ℤ := m
  if m ≤ 4 then 64*z+216 else if m ≤ 8 then 80*z+152
  else if m ≤ 22 then 88*z+88 else 96*z-96

def peak2 (m : ℕ) : ℤ :=
  let z : ℤ := m
  if m ≤ 2 then 0 else if m ≤ 4 then 8*z-16
  else if m ≤ 8 then 26*z-88 else if m ≤ 16 then 49*z-272 else 82*z-800

def floorN (k : ℕ) : ℤ :=
  let z : ℤ := k
  if k=0 then 0 else if k ≤ 2 then 128*z+16 else if k ≤ 4 then 76*z+120
  else if k ≤ 8 then 56*z+200 else if k ≤ 16 then 47*z+272 else 14*z+800

def ceiling (d a m : ℕ) : ℤ :=
  if m=0 then 0 else 8*weight d*((m:ℤ)-1) + if a=1 then peak1 m else peak2 m

def lower (d l k : ℕ) := 8*weight d*l + floorN k

lemma ceiling_nonneg (d a m : ℕ) : 0 ≤ ceiling d a m := by
  have h : 0 ≤ 8 * weight d := by have := weight_pos d; omega
  by_cases z : m = 0
  · simp [ceiling,z]
  rw [ceiling,if_neg z]
  apply add_nonneg (mul_nonneg h (by omega))
  simp only [peak1,peak2]
  split_ifs <;> omega

set_option maxHeartbeats 1000000 in
lemma one_peak (r : ℕ) {m : ℕ} (lo : 1 ≤ m) :
    8 * (nu r * ((m:ℤ)-1) + prize r 1) ≤ peak1 m := by
  by_cases hi : r ≤ 12
  · interval_cases r <;> norm_num [peak1,nu,prize,oneFee,levels] <;> omega
  simp [peak1,nu,prize,oneFee,levels_high (show 13 ≤ r by omega)]
  omega

set_option maxHeartbeats 1000000 in
lemma two_peak {m r : ℕ} (lo : 2 ≤ r) (sz : m ≤ 32) :
    8 * (nu r * m - mu r) ≤ peak2 m := by
  by_cases hi : r ≤ 12
  · interval_cases r <;> norm_num [peak2,mu,nu,levels] <;> omega
  have big : 13 ≤ r := by omega
  simp [peak2,mu,nu,min_eq_right big,levels_high big]
  omega

set_option maxHeartbeats 1000000 in
lemma debit {k r : ℕ} (lo : 2 ≤ r) (sz : k ≤ 32) :
    floorN k ≤ 8 * (moreFee r * k + if k=0 then 0 else mu r) := by
  by_cases hi : r ≤ 12
  · interval_cases r <;> norm_num [floorN,mu,nu,moreFee,levels] <;> omega
  have big : 13 ≤ r := by omega
  simp [floorN,mu,nu,moreFee,min_eq_right big,levels_high big]
  omega

set_option maxHeartbeats 2000000 in
lemma budget7 {a b m l k : ℕ} (lo : 3 ≤ a+b) (hi : a+b ≤ 7)
    (apos : 0 < a) (sz : m ≤ 2^b) (lock : 1 ≤ l) (bal : l+k+k=m+1)
    (prior : m ≤ 2^(b-1)+k) :
    (a:ℤ) * ceiling (a+b) a m ≤ (b:ℤ) * lower (a+b) l k := by
  have aa : a ≤ 7 := by omega
  have bb : b ≤ 6 := by omega
  interval_cases a <;> interval_cases b <;>
    norm_num [ceiling,weight,peak1,peak2,lower,floorN] at * <;> omega

/-- Debit paid by each lower toggle, according to the support count
of the fibre's top row. -/
def minFee (r k : ℕ) :=
  if k ≤ 2 then oneFee r else moreFee r

def movement (r k n : ℕ) (b : Prop) [Decidable b] :=
  (if b then prize r k + minFee r k else 0) - (n:ℤ) * minFee r k

lemma root_support (hu : u ∈ G) (ut : u ⊆ t) (pu : p ∈ u) (h : Root G t u p) :
    (through G p t).card = 1 := by
  apply card_eq_one.mpr
  refine ⟨u,Subset.antisymm ?_ (singleton_subset_iff.mpr
    (mem_filter.mpr ⟨mem_filter.mpr ⟨hu,pu⟩,ut⟩))⟩
  intro v hv
  obtain ⟨m,sub⟩ := mem_filter.mp hv
  exact mem_singleton.mpr (h _ (mem_filter.mp m).1 (mem_filter.mp m).2 sub)

lemma opt_support (hu : u ∈ G) (ut : u ⊆ t) (hp : p ∈ opts G u t) :
    2 ≤ (through G p t).card := by
  obtain ⟨pu,_,v,hv,pv,sub,ne⟩ := option_data hu hp
  apply one_lt_card.mpr
  exact ⟨v,mem_filter.mpr ⟨mem_filter.mpr ⟨hv,pv⟩,sub⟩,
    u,mem_filter.mpr ⟨mem_filter.mpr ⟨hu,pu⟩,ut⟩,ne⟩

lemma inactive_debit (gen : Generates A G) (hu : u ∈ G) (ut : u ⊆ t)
    (pu : p ∈ u) (hs : s ∈ cell A u t) (tg : Toggle A p s)
    (miss : ¬ u ⊆ insert p s) (r : ℕ) :
    minFee r (through G p t).card ≤ fee r (through G p (insert p s)).card := by
  have sub : insert p s ⊆ t := insert_subset (ut pu) (row_subset hs)
  have strict : through G p (insert p s) ⊂ through G p t := by
    refine ⟨fun v h ↦ ?_,fun bad ↦ miss ?_⟩
    · obtain ⟨m,e⟩ := mem_filter.mp h
      exact mem_filter.mpr ⟨m,e.trans sub⟩
    exact (mem_filter.mp (bad (mem_filter.mpr ⟨mem_filter.mpr ⟨hu,pu⟩,ut⟩))).2
  obtain ⟨v,hv,pv,e⟩ := gen.2 _ tg.2 _ (mem_insert_self _ _)
  have pos : 0 < (through G p (insert p s)).card :=
    card_pos.mpr ⟨v,mem_filter.mpr ⟨mem_filter.mpr ⟨hv,pv⟩,e⟩⟩
  have := card_lt_card strict
  have := (rate_rules r).2.2.1
  unfold minFee fee
  split_ifs <;> omega

lemma transfers (gen : Generates A G) (hu : u ∈ G) (ht : t ∈ A) (ut : u ⊆ t)
    (pu : p ∈ u) :
    (∑ s ∈ cell A u t, transfer G A u p s) ≤
      movement (rank G p) (through G p t).card (Ncnt A u t p) (t.erase p ∈ A) := by
  let r := rank G p
  let k := (through G p t).card
  let g := minFee r k
  have each (s) (hs : s ∈ cell A u t) :
      transfer G A u p s ≤ (if s = t.erase p then prize r k + g else 0) -
        (if Toggle A p s then g else 0) := by
    by_cases e : s = t.erase p
    · subst s
      simp [transfer,Toggle,insert_erase (ut pu),ut,ht,r,k]
    rw [if_neg e]
    by_cases tg : Toggle A p s
    · have miss : ¬ u ⊆ insert p s := by
        intro sub
        apply e
        have tt : t = insert p s :=
          (mem_filter.mp hs).2.symm.trans (solo_of_added pu tg.1 sub).union
        rw [tt,erase_insert tg.1]
      simp only [transfer,if_pos tg,if_neg miss,zero_sub,neg_le_neg_iff]
      exact inactive_debit gen hu ut pu hs tg miss r
    simp [transfer,tg]
  have h := sum_le_sum each
  have iff : t.erase p ∈ cell A u t ↔ t.erase p ∈ A :=
    ⟨fun h ↦ (mem_filter.mp h).1,fun h ↦ off_cell pu (in_cell ht ut) h⟩
  rw [sum_sub_distrib,sum_ite_eq',if_congr iff rfl rfl,← sum_filter,sum_const,nsmul_eq_mul] at h
  exact h

lemma value_le (gen : Generates A G) (hu : u ∈ G) (ht : t ∈ A) (ut : u ⊆ t)
    (pu : p ∈ u) (sh : Shared G p) :
    valueAt G A u t p ≤
      valueOf u.card (rank G p) (Dcnt A u t p) (Lcnt A u t p) (if Mark G A u p t then 1 else 0)
        (movement (rank G p) (through G p t).card (Ncnt A u t p) (t.erase p ∈ A)) := by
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
  rw [valueAt,if_pos sh,line_sum,take]
  exact add_le_add (le_refl _) (transfers gen hu ht ut pu)

def slope (d : ℕ) : ℤ := if d = 3 then 12 else 2 * weight d
def rebate (d : ℕ) : ℤ := if d = 3 then 24 else 13

lemma prizes (r : ℕ) {k : ℕ} (hk : 2 ≤ k) :
    0 ≤ minFee r k ∧ prize r k ≤ 13 ∧ prize r k ≤ 3 * minFee r k ∧
    prize r k ≤ 3 + 2 * minFee r k := by
  have hi : k ≠ 1 := by omega
  by_cases h : r ≤ 12
  · by_cases eq : k = 2
    · subst k
      interval_cases r <;> decide
    simp only [minFee,prize,if_neg hi,if_neg eq,if_neg (show ¬ k ≤ 2 by omega)]
    interval_cases r <;> decide
  simp [minFee,prize,hi,oneFee,moreFee,twoPrize,morePrize,
    levels_high (show 13 ≤ r by omega)]

lemma small_open {k l n m : ℕ} (d r : ℕ) (hk : 2 ≤ k)
    (bal : l+n+n = m+1) (on : 1 ≤ n) :
    -(weight d * l) + (prize r k - ((n:ℤ)-1) * minFee r k) ≤
      if m ≤ 5 then slope d * n + rebate d - weight d * ((m:ℤ)+1) else 0 := by
  obtain ⟨c,a,b,e⟩ := prizes r hk
  have w : 3 ≤ weight d := by unfold weight;split_ifs <;> omega
  have pay := mul_nonneg (show 0 ≤ (n:ℤ) - 1 by omega) c
  have h := mul_le_mul_of_nonneg_right w (Nat.cast_nonneg (α:=ℤ) l)
  split
  · by_cases eq : d = 3
    · subst d
      have hi : n ≤ 3 := by omega
      interval_cases n <;> norm_num [weight,slope,rebate] <;> omega
    have eqb : (l:ℤ)+n+n=(m:ℤ)+1 := by exact_mod_cast bal
    have g := congrArg (fun z : ℤ ↦ weight d * z) eqb
    rw [slope,rebate,if_neg eq,if_neg eq]
    linarith only [g,pay,a]
  by_cases hi : 4 ≤ n
  · have q := mul_le_mul_of_nonneg_right (show (3:ℤ) ≤ (n:ℤ)-1 by omega) c
    omega
  interval_cases n <;> norm_num <;> omega

lemma no_root_bill {k l n m : ℕ} (d r : ℕ) (b : Prop) [Decidable b]
    (hk : 2 ≤ k) (bal : l+n+n=m+1) (on : b → 1 ≤ n) (zero : ¬ b → n = 0) :
    valueOf d r 0 l 0 (movement r k n b) ≤
      if m ≤ 5 then slope d * n + (if b then rebate d else 0) - weight d * ((m:ℤ)+1)
      else 0 := by
  simp only [valueOf,movement,Nat.cast_zero,mul_zero,sub_zero,zero_sub,add_zero,mul_neg]
  by_cases hb : b
  · rw [if_pos hb,if_pos hb]
    have h := small_open d r hk bal (on hb)
    linarith only [h]
  rw [if_neg hb,if_neg hb,zero hb,show l=m+1 by have := zero hb;omega]
  have w := weight_pos d
  split <;> simp
  nlinarith

lemma small_budget {d m z v : ℕ} (lo : 3 ≤ d) (hi : d ≤ 7)
    (thin : z+v ≤ 2*m) (row : v ≤ m) (col : v ≤ d) :
    slope d * z + (v:ℤ) * rebate d ≤ (d:ℤ) * (weight d * ((m:ℤ)+1)) := by
  interval_cases d <;> norm_num [slope,rebate,weight] <;> omega

lemma root7 (gen : Generates A G) (uc : IsUnionClosed A) (lin : Linear G)
    (small : u.card ≤ 7)
    (hu : u ∈ G) (ht : t ∈ A) (ut : u ⊆ t) (hp : p ∈ roots G u t) :
    8 * valueAt G A u t p ≤ ceiling u.card (roots G u t).card (M A u t) := by
  by_cases sh : Shared G p
  · obtain ⟨pu,root⟩ := mem_filter.mp hp
    have ⟨d,l⟩ := cell_stats ht ut pu
    have e := root_count gen ut hp
    have rn : (roots G u t).Nonempty := ⟨p,hp⟩
    have pos := card_pos.mpr rn
    have a := value_le gen hu ht ut pu sh
    rw [root_support hu ut pu root] at a
    refine (mul_le_mul_of_nonneg_left a (by decide : (0:ℤ) ≤ 8)).trans ?_
    by_cases z : M A u t = 0
    · have no : t.erase p ∉ A := by intro g;have := erase_count ht ut pu g;omega
      have off : ¬ Mark G A u p t := by intro a;have := a.2.2.2;omega
      rw [if_neg off,show Dcnt A u t p = 0 by omega,
        show Lcnt A u t p = 1 by omega,show Ncnt A u t p = 0 by omega]
      simp [movement,no,valueOf,ceiling,z]
      exact (weight_pos _).le
    rw [ceiling,if_neg z]
    by_cases only : (roots G u t).card = 1
    · have single : roots G u t = {p} := by
        symm
        exact eq_of_subset_of_card_le (singleton_subset_iff.mpr hp) (by rw [only];simp)
      have free := sole_free gen uc lin hu single (Nat.pos_of_ne_zero z)
      have off : ¬ Mark G A u p t := fun a ↦ a.2.1.2 free
      have hk := erase_count ht ut pu free
      rw [if_neg off,if_pos only,show Dcnt A u t p = M A u t - 1 by omega,
        show Lcnt A u t p = 0 by omega,show Ncnt A u t p = 1 by omega]
      have peak := one_peak (rank G p) (Nat.pos_of_ne_zero z)
      simp only [valueOf,movement,if_pos free,Nat.cast_one,Nat.cast_zero,
        Nat.cast_sub (Nat.pos_of_ne_zero z)]
      linarith only [peak]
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
    rw [if_pos on,if_neg only,show Dcnt A u t p = M A u t by omega,
      show Lcnt A u t p = 1 by omega,show Ncnt A u t p = 0 by omega]
    have ct := root_opt G u t
    have m32 : M A u t ≤ 32 := (partial_bound gen u t).trans
      (Nat.pow_le_pow_right (n:=2) (by decide) (show (opts G u t).card ≤ 5 by omega))
    have peak := two_peak (r:=rank G p) sh m32
    simp only [valueOf,movement,if_neg lock.2,Nat.cast_one,Nat.cast_zero]
    linarith only [peak]
  rw [valueAt,if_neg sh,mul_zero]
  exact ceiling_nonneg _ _ _

lemma opt7 (gen : Generates A G) (uc : IsUnionClosed A) (lin : Linear G)
    (small : u.card ≤ 7) (big : 3 ≤ u.card)
    (hu : u ∈ G) (ht : t ∈ A) (ut : u ⊆ t) (hp : p ∈ opts G u t)
    (ne : (roots G u t).Nonempty) :
    ((opts G u t).card:ℤ) * (8 * valueAt G A u t p) ≤
      -((roots G u t).card:ℤ) * ceiling u.card (roots G u t).card (M A u t) := by
  obtain ⟨pu,sh,_⟩ := option_data hu hp
  obtain ⟨q,hq⟩ := ne
  have qp : q ≠ p := fun eq ↦ (mem_sdiff.mp hp).2 (eq ▸ hq)
  have locked := other_lock gen ht ut pu hq qp
  have c := lock_count ht ut locked
  have ⟨d,l⟩ := cell_stats ht ut pu
  have z := no_absent gen uc lin hu hp
  have iff : Mark G A u p t ↔ 0 < Ncnt A u t p :=
    ⟨fun h ↦ by have := h.2.2.2;omega,fun _ ↦ ⟨ut,locked,⟨q,hq⟩,by omega⟩⟩
  have ct := root_opt G u t
  have rn := card_pos.mpr (show (roots G u t).Nonempty from ⟨q,hq⟩)
  have sz := partial_bound gen u t
  have cap : M A u t ≤ 64 := sz.trans
    (Nat.pow_le_pow_right (n:=2) (by decide) (show (opts G u t).card ≤ 6 by omega))
  have b := budget7 (a:=(roots G u t).card) (by omega) (by omega) rn sz c
    (show Lcnt A u t p + Ncnt A u t p + Ncnt A u t p = M A u t + 1 by omega)
    (partial_with gen uc lin hu hp)
  rw [show (roots G u t).card + (opts G u t).card = u.card by omega] at b
  rw [neg_mul]
  refine le_trans ?_ (neg_le_neg b)
  rw [← mul_neg]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have raw := value_le gen hu ht ut pu sh
  rw [if_congr iff rfl rfl,z] at raw
  have bound := debit (r:=rank G p) sh (show Ncnt A u t p ≤ 32 by omega)
  have low : moreFee (rank G p) ≤ minFee (rank G p) (through G p t).card := by
    unfold minFee
    split
    · exact (rate_rules _).2.2.1
    exact le_rfl
  have cash := mul_le_mul_of_nonneg_left low (Nat.cast_nonneg (α:=ℤ) (Ncnt A u t p))
  simp only [valueOf,movement,if_neg locked.2,Nat.cast_zero] at raw
  unfold lower
  by_cases on : 0 < Ncnt A u t p
  · rw [if_pos on,Nat.cast_one] at raw
    rw [if_neg (Nat.ne_of_gt on)] at bound
    linarith only [raw,bound,cash]
  rw [if_neg on,Nat.cast_zero] at raw
  rw [if_pos (show Ncnt A u t p = 0 by omega)] at bound
  linarith only [raw,bound,cash]

lemma none7 (gen : Generates A G) (uc : IsUnionClosed A) (lin : Linear G)
    (hu : u ∈ G) (ht : t ∈ A) (ut : u ⊆ t) (hp : p ∈ opts G u t)
    (no : ¬ (roots G u t).Nonempty) :
    valueAt G A u t p ≤
      if M A u t ≤ 5 then slope u.card * Ncnt A u t p +
        (if t.erase p ∈ A then rebate u.card else 0) - weight u.card * ((M A u t:ℤ)+1)
      else 0 := by
  obtain ⟨pu,sh,_⟩ := option_data hu hp
  have ⟨d,l⟩ := cell_stats ht ut pu
  have z := no_absent gen uc lin hu hp
  have off : ¬ Mark G A u p t := fun h ↦ no h.2.2.1
  have h := value_le gen hu ht ut pu sh
  rw [if_neg off,z] at h
  exact h.trans (no_root_bill _ _ _ (opt_support hu ut hp) (by omega)
    (erase_count ht ut pu) (no_removal gen uc lin hu no))

lemma fibre_bound7 (gen : Generates A G) (uc : IsUnionClosed A) (lin : Linear G)
    (small : ∀ x ∈ G, x.card ≤ 7) (hu : u ∈ G) (ht : t ∈ A) (ut : u ⊆ t)
    (big : 3 ≤ u.card) : (∑ p ∈ u, valueAt G A u t p) ≤ 0 := by
  by_cases ne : (roots G u t).Nonempty
  · have a := sum_le_sum (s:=roots G u t) (fun _ hp ↦ root7 gen uc lin (small _ hu) hu ht ut hp)
    rw [← mul_sum,sum_const,nsmul_eq_mul] at a
    have ct := root_opt G u t
    have eq : (∑ p ∈ opts G u t, valueAt G A u t p) +
        (∑ p ∈ roots G u t, valueAt G A u t p) = ∑ p ∈ u, valueAt G A u t p :=
      sum_sdiff (filter_subset _ _)
    by_cases z : (opts G u t).card = 0
    · have sz := partial_bound gen u t
      rw [z,pow_zero] at sz
      have large : (roots G u t).card ≠ 1 := by omega
      have e : ceiling u.card (roots G u t).card (M A u t) = 0 := by
        interval_cases M A u t <;> simp [ceiling,large,peak2]
      rw [e,mul_zero] at a
      rw [card_eq_zero.mp z,sum_empty] at eq
      omega
    have b := sum_le_sum (s:=opts G u t)
      (fun _ hp ↦ opt7 gen uc lin (small _ hu) big hu ht ut hp ne)
    rw [← mul_sum,← mul_sum,sum_const,nsmul_eq_mul] at b
    have pos : 0 < ((opts G u t).card:ℤ) := by omega
    have g := (mul_le_mul_iff_right₀ pos).mp b
    rw [neg_mul] at g
    omega
  have a := sum_le_sum (s:=u)
    (fun p hp ↦ none7 gen uc lin hu ht ut (all_opts ne p hp) ne)
  by_cases sm : M A u t ≤ 5
  · have thin := small_incidence gen uc lin hu ht ut ne sm
    have f := free_count ht ut
    have subf := card_filter_le u (fun p ↦ t.erase p ∈ A)
    simp only [if_pos sm] at a
    rw [sum_sub_distrib,sum_add_distrib,← mul_sum,← Nat.cast_sum,
      ← sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul] at a
    exact a.trans (sub_nonpos.mpr (small_budget big (small _ hu) thin f subf))
  simpa [sm] using a
lemma generator_bound7 (gen : Generates A G) (uc : IsUnionClosed A) (lin : Linear G)
    (small : ∀ x ∈ G, x.card ≤ 7) (rare : Rare A) (hu : u ∈ G) :
    (∑ p ∈ u, if Shared G p then ∑ s ∈ A, line G A u p s else 0) ≤ 0 := by
  by_cases ne : u = ∅
  · simp [ne]
  let J := A.filter (u ⊆ ·)
  have each (t) (ht : t ∈ J) :
      (∑ p ∈ u, valueAt G A u t p) ≤ 0 := by
    obtain ⟨a,b⟩ := mem_filter.mp ht
    exact fibre_bound7 gen uc lin small hu a b (min_three uc rare (gen.1 hu) ne)
  have incl (s) (hs : s ∈ A) : s ∪ u ∈ J :=
    mem_filter.mpr ⟨uc _ hs _ (gen.1 hu),subset_union_right⟩
  have eq (p) (_ : p ∈ u) :
      (if Shared G p then ∑ s ∈ A, line G A u p s else 0) = ∑ t ∈ J, valueAt G A u t p := by
    by_cases sh : Shared G p
    · simp only [valueAt,sh,if_true,cell]
      exact (sum_fiberwise_of_maps_to incl _).symm
    simp [valueAt,sh]
  rw [sum_congr rfl eq,sum_comm]
  exact sum_nonpos each

lemma upper_bound7 (gen : Generates A G) (uc : IsUnionClosed A) (lin : Linear G)
    (small : ∀ x ∈ G, x.card ≤ 7) (rare : Rare A) :
    (∑ p ∈ sharedPoints G A, ∑ u ∈ G.filter (p ∈ ·), ∑ s ∈ A, line G A u p s) ≤ 0 := by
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
  exact generator_bound7 gen uc lin small rare hu


/-- Frankl's half-frequency conclusion for union-closed families
generated by members of size at most seven, assuming distinct generators
meet in at most one point. There is no bound on the number of
generators containing each point. -/
theorem linear_seven_half [Nonempty n] (ha : A ≠ {∅}) (uc : IsUnionClosed A)
    (gen : Generates A G) (lin : Linear G) (small : ∀ x ∈ G, x.card ≤ 7) :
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
    (fun _ h ↦ positive_line gen rare (mem_filter.mp h).2) ne
  exact not_lt_of_ge (upper_bound7 gen uc lin small rare) pos
end
end FranklSeven
#print axioms FranklSeven.linear_seven_half
