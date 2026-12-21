import aggregate.WeightedFlow
import minor.MinorCodes

/-!
# A weighted exponential moment criterion for union-closed families

At a point p split a nonnegative price among the generators through p.
On a nonempty part B of one generator, the expected number of subsets of
the intersection, after deleting p, times its price, must not exceed the
sum of prices on B. The criterion is independent of the output rows.
-/

namespace FranklMoment
open Finset UnionClosed FranklGraph FranklLinear FranklTransversal FranklFour
noncomputable section
open scoped Classical
variable {n : Type*} [DecidableEq n] {A G : Finset (Finset n)}
    {B x t s : Finset n} {p q : n} {μ : n → Finset n → ℚ}

def col (G : Finset (Finset n)) (p : n) := G.filter (p ∈ ·)

def price (G : Finset (Finset n)) (μ : n → Finset n → ℚ) (p : n) :=
  ∑ x ∈ col G p, μ p x

def amount (G : Finset (Finset n)) (μ : n → Finset n → ℚ) (p : n) (s t : Finset n) :=
  ∑ x ∈ col G p, if t ⊆ s ∪ x then μ p x else 0

structure Fits (G : Finset (Finset n)) (μ : n → Finset n → ℚ) : Prop where
  nonneg : ∀ p, ∀ x ∈ col G p, 0 ≤ μ p x
  budget : ∀ x ∈ G, ∀ B ⊆ x, ∀ p ∈ B,
    (∑ z ∈ col G p, μ p z * (2:ℚ)^((B ∩ z).card - 1)) ≤ ∑ q ∈ B, price G μ q

lemma Fits.price_nonneg (f : Fits G μ) (p : n) : 0 ≤ price G μ p :=
  sum_nonneg (f.nonneg p)

lemma Fits.outgoing (f : Fits G μ) (uc : IsUnionClosed A) (gen : Generates A G)
    (hs : s ∈ A) (ha : Unavailable A p s) :
    price G μ p ≤ ∑ t ∈ A.filter (Extends A s p), amount G μ p s t := by
  unfold price amount
  rw [sum_comm (s:=A.filter _)]
  refine sum_le_sum ?_
  intro x hx
  obtain ⟨gx,px⟩ := mem_filter.mp hx
  obtain ⟨t,ht,he,hl⟩ := extension_exists ha (uc _ hs _ (gen.1 gx)) subset_union_left
    (mem_union_right _ px)
  have hle := single_le_sum (s:=A.filter (Extends A s p))
    (f:=fun u => if u ⊆ s ∪ x then μ p x else 0)
    (fun u _ => by split <;> first | exact f.nonneg p _ hx | exact le_rfl)
    (mem_filter.mpr ⟨ht,he⟩)
  rwa [if_pos hl] at hle

lemma charge_eq (A G : Finset (Finset n)) (μ : n → Finset n → ℚ) (p : n) (t : Finset n) :
    charge A (amount G μ) t p = ∑ z ∈ col G p, μ p z * ((Minor.rows A p t z).card : ℚ) := by
  unfold FranklFour.charge amount
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro z _
  rw [←sum_filter,sum_const,nsmul_eq_mul,Minor.rows,mul_comm]

lemma record_data (H : IsUnionClosed A) (ht : t ∈ A) (hp : p ∈ senders A t B)
    (hs : s ∈ Minor.rows A p t x) :
    s ⊆ t ∧ senders A t B ⊆ t \ s ∧ t \ s ⊆ B ∩ x ∧
      ((senders A t B).card = 1 → senders A t B ⊂ t \ s) := by
  obtain ⟨hi,hx⟩ := mem_filter.mp hs
  obtain ⟨ha,hb,_⟩ := Minor.sender_data hp
  have hh : (⟨p,s⟩ : Entry n) ∈ FranklTransversal.Group A t B :=
    mem_filter.mpr ⟨mem_sigma.mpr ⟨ha,hi⟩,hb⟩
  obtain ⟨_,he,_,hsub,_⟩ := group_data hh
  have hm : senders A t B ⊆ t \ s := by
    intro q hq
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hq
    exact mem_sdiff.mpr ⟨(group_data hz).2.1.2.2.1,group_miss H hz hh⟩
  refine ⟨he.2.1,hm,?_,?_⟩
  · intro q hq
    obtain ⟨qt,qs⟩ := mem_sdiff.mp hq
    exact mem_inter.mpr ⟨hsub hq,(mem_union.mp (hx qt)).resolve_left qs⟩
  intro hc
  obtain ⟨u,hu⟩ := extension_extra ht he
  obtain ⟨ut,us⟩ := mem_sdiff.mp hu
  have ne : u ≠ p := fun h => us (mem_insert.mpr (.inl h))
  refine ⟨hm,fun hle => ?_⟩
  have hs' := hle (mem_sdiff.mpr ⟨ut,fun h => us (mem_insert_of_mem h)⟩)
  exact (show 1 < (senders A t B).card from one_lt_card.mpr ⟨u,hs',p,hp,ne⟩).ne hc.symm

lemma records {m : ℕ} (H : IsUnionClosed A) (ht : t ∈ A) (hp : p ∈ senders A t B)
    (hm : (B ∩ x).card ≤ m) :
    (Minor.rows A p t x).card ≤ Minor.cap m (senders A t B).card := by
  by_cases he : (Minor.rows A p t x).Nonempty
  · obtain ⟨s,hs⟩ := he
    obtain ⟨_,h₁,h₂,_⟩ := record_data H ht hp hs
    have hsub := h₁.trans h₂
    have hinj : Set.InjOn (fun u => t \ u) ↑(Minor.rows A p t x) := by
      intro u hu v hv heq
      change t \ u = t \ v at heq
      rw [←Finset.sdiff_sdiff_eq_self (record_data H ht hp hu).1,heq,
        Finset.sdiff_sdiff_eq_self (record_data H ht hp hv).1]
    have hpow := Nat.pow_le_pow_right (by decide : (0:ℕ) < 2)
      (Nat.sub_le_sub_right hm (senders A t B).card)
    rw [Minor.cap]
    split
    · rename_i hc
      apply le_trans (b:=(Ioc (senders A t B) (B ∩ x)).card)
      · refine card_le_card_of_injOn (fun u => t \ u) ?_ hinj
        intro u hu
        obtain ⟨_,_,hs',hlt⟩ := record_data H ht hp hu
        exact mem_Ioc.mpr ⟨hlt hc,hs'⟩
      rw [card_Ioc_finset hsub]
      exact Nat.sub_le_sub_right hpow _
    apply le_trans (b:=(Icc (senders A t B) (B ∩ x)).card)
    · refine card_le_card_of_injOn (fun u => t \ u) ?_ hinj
      intro u hu
      obtain ⟨_,hl,hu',_⟩ := record_data H ht hp hu
      exact mem_Icc.mpr ⟨hl,hu'⟩
    rw [card_Icc_finset hsub]
    exact hpow
  rw [not_nonempty_iff_eq_empty.mp he,card_empty]
  exact Nat.zero_le _

omit [DecidableEq n] in
lemma scaled_cap {a m : ℕ} (ha : 1 ≤ a) (le : a ≤ m) :
    a * Minor.cap m a ≤ 2^(m-1) := by
  have scale : a ≤ 2^(a-1) := by
    have h := exp_ge (a-1)
    have pos : 0 < (2:ℕ)^(a-1) := by positivity
    omega
  have upper : Minor.cap m a ≤ 2^(m-a) := by
    rw [Minor.cap]
    split
    · exact Nat.sub_le _ _
    exact le_rfl
  refine le_trans (Nat.mul_le_mul scale upper) ?_
  rw [←pow_add,show a-1+(m-a)=m-1 by omega]

lemma paid_cap (uc : IsUnionClosed A) (ht : t ∈ A) (hp : p ∈ senders A t B)
    (x : Finset n) :
    (senders A t B).card * (Minor.rows A p t x).card +
      (if (senders A t B).card = 1 then 1 else 0) ≤ 2^((B ∩ x).card-1) := by
  have bound := records (x:=x) uc ht hp le_rfl
  by_cases one : (senders A t B).card = 1
  · rw [Minor.cap,if_pos one,one] at bound
    rw [one,if_pos rfl,one_mul]
    have pos : 0 < (2:ℕ)^((B ∩ x).card-1) := by positivity
    omega
  rw [if_neg one,add_zero]
  by_cases ne : (Minor.rows A p t x).Nonempty
  · obtain ⟨s,hs⟩ := ne
    obtain ⟨_,sub,sub',_⟩ := record_data uc ht hp hs
    exact (Nat.mul_le_mul_left _ bound).trans
      (scaled_cap (card_pos.mpr ⟨_,hp⟩) (card_le_card (sub.trans sub')))
  simp [not_nonempty_iff_eq_empty.mp ne]

lemma Fits.paid (f : Fits G μ) (uc : IsUnionClosed A) (gen : Generates A G)
    (ht : t ∈ A) (hp : p ∈ senders A t B) :
    ((senders A t B).card : ℚ) * charge A (amount G μ) t p +
      (if (senders A t B).card = 1 then price G μ p else 0) ≤ ∑ q ∈ B, price G μ q := by
  have pl := Minor.sender_data hp
  have pb := pl.2.2
  have pt := lost_subset (show p ∈ Lost A t p by rwa [pl.2.1])
  obtain ⟨x,gx,px,xt⟩ := gen.2 _ ht _ pt
  have bx : B ⊆ x := by
    rw [←pl.2.1]
    exact fun _ hq => requires uc hq (gen.1 gx) xt px
  refine le_trans ?_ (f.budget _ gx _ bx _ pb)
  have indicator : (if (senders A t B).card = 1 then price G μ p else 0) =
      ∑ z ∈ col G p, if (senders A t B).card = 1 then μ p z else 0 := by
    by_cases h : (senders A t B).card = 1 <;> simp [price,h]
  rw [charge_eq,indicator,mul_sum,←sum_add_distrib]
  refine sum_le_sum ?_
  intro z hz
  have hh := paid_cap uc ht hp z
  have cast : ((senders A t B).card : ℚ) * ((Minor.rows A p t z).card : ℚ) +
      (if (senders A t B).card = 1 then (1:ℚ) else 0) ≤ (2:ℚ)^((B ∩ z).card-1) :=
    by exact_mod_cast hh
  have le := mul_le_mul_of_nonneg_left cast (f.nonneg p _ hz)
  split_ifs at * <;> linarith only [le]

lemma Fits.nonpos (f : Fits G μ) (uc : IsUnionClosed A) (gen : Generates A G)
    (ht : t ∈ A) (hb : B ∈ Blocks A t) :
    net A (price G μ) (amount G μ) t B ≤ 0 := by
  rw [net,sub_nonpos]
  have ne : (senders A t B).Nonempty := (group_nonempty hb).image _
  have lock (p : n) (hp : p ∈ senders A t B) (q : n) (hq : q ∈ B) (neq : q ≠ p) :
      q ∈ B ∩ Locks A t := by
    have ql : q ∈ Lost A t p := by rwa [(Minor.sender_data hp).2.1]
    exact mem_inter.mpr ⟨hq,mem_filter.mpr ⟨lost_subset ql,must_lock uc ql neq⟩⟩
  by_cases one : (senders A t B).card = 1
  · obtain ⟨p,ep⟩ := card_eq_one.mp one
    have hp : p ∈ senders A t B := by simp [ep]
    have h := f.paid uc gen ht hp
    rw [one,if_pos rfl,Nat.cast_one,one_mul,←sum_erase_add _ _ (Minor.sender_data hp).2.2] at h
    rw [ep,sum_singleton]
    refine (le_of_add_le_add_right h).trans ?_
    refine sum_le_sum_of_subset_of_nonneg ?_ (fun q _ _ => f.price_nonneg q)
    exact fun q hq => lock p hp q (mem_erase.mp hq).2 (mem_erase.mp hq).1
  have many : 1 < (senders A t B).card := by have := card_pos.mpr ne; omega
  have eq : B ∩ Locks A t = B := by
    refine Subset.antisymm inter_subset_left ?_
    intro q hq
    obtain ⟨p,hp,neq⟩ := exists_mem_ne many q
    exact lock p hp q hq neq.symm
  rw [eq]
  have hp : (0:ℚ) < (senders A t B).card := by exact_mod_cast card_pos.mpr ne
  apply le_of_mul_le_mul_left _ hp
  rw [mul_sum,←nsmul_eq_mul,←sum_const]
  refine sum_le_sum ?_
  intro p hs
  have h := f.paid uc gen ht hs
  rwa [if_neg one,add_zero] at h

theorem moment_half (uc : IsUnionClosed A) (gen : Generates A G)
    (f : Fits G μ) (nonzero : ∃ p ∈ Active A, 0 < price G μ p) :
    ∃ i : n, (1 / 2 : ℚ) * #A ≤ #{x ∈ A | i ∈ x} := by
  by_contra! bad
  have rare : Rare A := by
    intro i
    have b : 2*((A.filter (i ∈ ·)).card:ℚ) < A.card := by linarith [bad i]
    exact_mod_cast b
  have pos := global_net_pos (w:=amount G μ) uc rare (fun p _ => f.price_nonneg p)
    nonzero (fun _ _ _ hs => f.outgoing uc gen hs)
  exact pos.not_ge (sum_nonpos fun _ ht => sum_nonpos fun _ hb => f.nonpos uc gen ht hb)

end
end FranklMoment
#print axioms FranklMoment.moment_half
