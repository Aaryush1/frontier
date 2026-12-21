import FiveRoots

/-!
# The common visible-support count in a rooted cell

When the cell has a nontrivial input, every lost point has the same
visible supports. Otherwise any top credit divided by one is an upper
bound. Full-width blocks and private points also force the count to one.
-/

namespace FranklFive
open Finset UnionClosed FranklGraph FranklTransversal FranklFour
open FranklQuartic (Shared)
noncomputable section
open scoped Classical
variable {n : Type*} [DecidableEq n] {A G Y : Finset (Finset n)}
  {P x y z t s U D : Finset n} {h : n → n} {p q : n}
  {w : n → Finset n → Finset n → ℚ}

def second (x : Finset n) (Y : Finset (Finset n)) :=
  if (lost x Y).card = 5 then min (Proper Y x).card (Minor.cap 4 (roots x Y).card)
  else (Proper Y x).card

def ask (x : Finset n) (Y : Finset (Finset n)) (U D : Finset n) (p : n) : ℚ :=
  if p ∈ roots x Y then
    if p ∈ U then rate U D p / 2 * ((Proper Y x).card + (second x Y : ℚ))
    else 17 * (Proper Y x).card
  else 0

def rootLine (x : Finset n) (Y : Finset (Finset n)) (U D : Finset n) (p : n) : ℚ :=
  ask x Y U D p - (if p ∈ lost x Y ∧ {p} ∉ Y then rate U D p else 0)
    + 4 * toll U p * vtop Y p

def rootScore (x : Finset n) (Y : Finset (Finset n)) (U D : Finset n)
    (h : n → n) (k : ℕ) : ℚ :=
  ∑ p ∈ x, (rootLine x Y U D p + (k : ℚ) * adj x Y U D h p)

structure Divisor (x : Finset n) (Y : Finset (Finset n)) (D : Finset n) (k : ℕ) : Prop where
  pos : 1 ≤ k
  high : k ≤ 3
  full : (lost x Y).card = 5 → k = 1
  own : D.Nonempty → k = 1

lemma root_price (c : Base A G P h) (fl : Flow A G P w)
    (gx : x ∈ G) (ht : t ∈ outputs A x) (px : p ∈ x)
    (ny : (Rest (rows A x t)).Nonempty) (nr : (roots x (rows A x t)).Nonempty) :
    charge A w t p ≤ ask x (rows A x t) (x \ P) (priv G x) p := by
  obtain ⟨at',xt⟩ := outputs_mem.mp ht
  have v := c.valid gx ⟨p,px⟩ ht
  have hh := (row_degree c gx px ht).symm.trans (root_count v ny nr)
  by_cases ne : (Inputs A p t).Nonempty
  · have hi := card_pos.mpr ne
    have pr : p ∈ roots x (rows A x t) := by
      by_contra e
      rw [if_neg e] at hh
      omega
    rw [if_pos pr] at hh
    have np := card_pos.mp (show 0 < (Proper (rows A x t) x).card from hh ▸ hi)
    obtain ⟨s,hs⟩ := ne
    obtain ⟨hb,hp⟩ := input_sender (act_of_point (c.gen.1 gx) px) hs
    rw [root_lost c gx ht v ny nr np pr] at hb hp
    rw [ask,if_pos pr]
    by_cases pe : p ∈ P
    · rw [if_neg (show p ∉ x \ P from fun e => (mem_sdiff.mp e).2 pe),←hh]
      exact fl.maximal _ at' _ hb _ hp pe
    have out := fl.minor _ at' _ hb _ hp pe
    rw [point_rate G P px,root_senders c gx ht v ny nr np,hh] at out
    rw [if_pos (show p ∈ x \ P from mem_sdiff.mpr ⟨px,pe⟩),second]
    split_ifs at * <;> exact out
  rw [charge,not_nonempty_iff_eq_empty.mp ne,sum_empty]
  unfold ask rate
  split_ifs <;> positivity

lemma root_count_one (c : Base A G P h) (gx : x ∈ G) (ht : t ∈ outputs A x)
    (px : p ∈ x) (seen : Seen A x t p)
    (full : (Lost A t p).card = 5) : (fans A G t p).card = 1 := by
  have sub (z) (gz : z ∈ G) (pz : p ∈ z) (zt : z ⊆ t) : Lost A t p = z := by
    refine eq_of_subset_of_card_le ?_ (by rw [full];exact c.small _ gz)
    intro q hq
    exact requires c.uc hq (c.gen.1 gz) zt pz
  have eq := sub _ gx px (outputs_mem.mp ht).2
  refine card_eq_one.mpr ⟨x,Subset.antisymm ?_ (singleton_subset_iff.mpr
    (fan_mem.mpr ⟨gx,px,(outputs_mem.mp ht).2,seen⟩))⟩
  intro z hz
  obtain ⟨gz,pz,zt,_⟩ := fan_mem.mp hz
  exact mem_singleton.mpr ((sub _ gz pz zt).symm.trans eq)

lemma root_divisor (c : Base A G P h) (gx : x ∈ G) (ht : t ∈ outputs A x)
    (ny : (Rest (rows A x t)).Nonempty) (nr : (roots x (rows A x t)).Nonempty) :
    ∃ k, Divisor x (rows A x t) (priv G x) k ∧
      ((Proper (rows A x t) x).Nonempty → ∀ p ∈ x, Seen A x t p →
        (fans A G t p).card = k) ∧
      (¬(Proper (rows A x t) x).Nonempty → k = 1) := by
  by_cases np : (Proper (rows A x t) x).Nonempty
  · obtain ⟨p,pr⟩ := nr
    have px := (mem_filter.mp pr).1
    have v := c.valid gx ⟨p,px⟩ ht
    have rn : (roots x (rows A x t)).Nonempty := ⟨p,pr⟩
    have eq := root_lost c gx ht v ny rn np pr
    have nd : (Inputs A p t).Nonempty := by
      rw [←card_pos,←row_degree c gx px ht,root_count v ny rn,if_pos pr]
      exact card_pos.mpr np
    obtain ⟨s,hs⟩ := nd
    obtain ⟨at',xt⟩ := outputs_mem.mp ht
    have seen := sees_input c.uc (c.gen.1 gx) xt px hs
    have pos := fan_pos gx px xt seen
    have same (q) (hq : q ∈ lost x (rows A x t)) :
        fans A G t q = fans A G t p := fan_lost c (eq.symm ▸ hq)
    refine ⟨(fans A G t p).card,⟨pos,fan_three c at' hs,?_,?_⟩,?_,fun e => (e np).elim⟩
    · intro full
      exact root_count_one c gx ht px seen (eq.symm ▸ full)
    · rintro ⟨q,dq⟩
      have ql := lost_in v (root_mem v ny rn) (v.rare dq)
      obtain ⟨qx,nq⟩ := mem_filter.mp dq
      have le := card_le_card (fans_subset A G t q)
      rw [c.private_eq gx qx nq,card_singleton,same q ql] at le
      omega
    intro _ q qx qs
    exact congrArg card (same q (mem_filter.mpr ⟨qx,(row_seen (xt qx)).mp qs⟩))
  exact ⟨1,⟨le_rfl,by norm_num,fun _ => rfl,fun _ => rfl⟩,
    fun e => (np e).elim,fun _ => rfl⟩

lemma bare_root_top (v : Valid x Y U D h) (ny : (Rest Y).Nonempty)
    (nr : (roots x Y).Nonempty) (ne : ¬(Proper Y x).Nonempty) (pl : p ∈ lost x Y) :
    {p} ∈ Y := by
  obtain ⟨_,y,hy,py⟩ := mem_filter.mp pl
  have h0 : y ∈ Rest Y := mem_erase.mpr ⟨(show y.Nonempty from ⟨p,py⟩).ne_empty,hy⟩
  have n0 : ¬(y ≠ roots x Y ∨ (roots x Y).card ≠ 1) :=
    fun e => ne ⟨y,mem_filter.mpr ⟨h0,e⟩⟩
  push Not at n0
  apply (root_top_iff v ny nr).mpr
  have hp : p ∈ roots x Y := n0.1 ▸ py
  exact (eq_of_subset_of_card_le (singleton_subset_iff.mpr hp)
    (by rw [n0.2,card_singleton])).symm

end
end FranklFive
#print axioms FranklFive.root_divisor
