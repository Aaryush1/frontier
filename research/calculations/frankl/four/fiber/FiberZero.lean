import fiber.FiberCounts

/-!
# A per-row bound when there is no root

Write d for the number of omitted points. At d=1 an omitted light may
be added to reach the top, so no toggle penalty remains. Otherwise its
penalty is 180 in our units. The only potential positive rows are the
light set itself and, in the one-light ordinary case, pairs containing
that light. Distinct such pairs generate a compensating triple.
-/
namespace FranklFiber
open Finset
open scoped Classical
noncomputable section

namespace ZeroRow

structure Data where
  k : ℕ
  t : ℕ
  z : ℕ
  g : ℕ
  ml : ℕ
  mh : ℕ
  mu : ℕ

namespace Data
variable (r : Data)
def d := r.ml+r.mh+r.mu
def α := lightNum r.k r.z
def β := heavyNum r.k r.z r.g
def pair := if r.k=1 ∧ r.z=0 then 20 else 0
def sole := if r.k=1 ∧ r.z=0 then 80 else r.β*r.t

def lhs :=
  2*r.α*r.ml + 2*r.β*r.mh +
    (if r.ml=0 ∧ r.d=1 then 2*r.pair else 0) +
    (if r.d=0 then r.pair+r.sole else 0)
def rhs :=
  r.α*r.k + r.β*r.t + 180*(if r.d=1 then 0 else r.ml) +
    (if r.ml=0 ∧ r.mh=r.t ∧ r.mu=r.z then r.sole else 0) +
    (if r.ml=0 ∧ r.d=2 then r.pair else 0)

private def check (m : ℕ) (P : ℕ → Bool) : Bool :=
  match m with
  | 0 => P 0
  | n+1 => P (n+1) && check n P

private theorem extract {m i : ℕ} {P : ℕ → Bool} (ht : check m P = true)
    (hi : i ≤ m) : P i = true := by
  induction m with
  | zero => obtain rfl := Nat.eq_zero_of_le_zero hi; exact ht
  | succ n ih =>
    rw [check,Bool.and_eq_true] at ht
    rcases hi.eq_or_lt with h|h
    · simpa [h] using ht.1
    · exact ih ht.2 (Nat.le_of_lt_succ h)

private def run : Bool :=
  check 3 fun i =>
  let k := i+1
  check (min 1 (4-k)) fun z =>
  let t := 4-k-z
  check (min t z) fun g =>
  check k fun a =>
  check t fun b =>
  check z fun c =>
  let s : Data := ⟨k,t,z,g,a,b,c⟩
  if 0 < g ∧ b=t then if c=z then decide (s.lhs ≤ s.rhs) else true
  else decide (s.lhs ≤ s.rhs)

set_option maxRecDepth 4000 in
private theorem runs : run = true := by decide +kernel

theorem check_row (four : r.k+r.t+r.z=4) (hk : 0 < r.k) (hz : r.z ≤ 1)
    (hg : r.g ≤ min r.t r.z) (ha : r.ml ≤ r.k) (hb : r.mh ≤ r.t)
    (hc : r.mu ≤ r.z) (hu : 0 < r.g → r.mh=r.t → r.mu=r.z) :
    r.lhs ≤ r.rhs := by
  rcases r with ⟨k,t,z,g,a,b,c⟩
  dsimp only at *
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
  have ht : t = 4-(i+1)-z := by omega
  subst t
  have h1 := extract runs (i:=i) (by omega)
  have h2 := extract h1 (i:=z) (by omega)
  have h := extract (extract (extract (extract h2 hg) ha) hb) hc
  dsimp only at h
  split at h
  next H =>
    rw [if_pos (hu H.1 H.2)] at h
    exact of_decide_eq_true h
  next => exact of_decide_eq_true h

end Data
end ZeroRow

variable {n : Type*} [DecidableEq n]
variable {x l u h s : Finset n} {F : Finset (Finset n)}

def rowData (x l u h s : Finset n) : ZeroRow.Data :=
  let H := heavy x l u
  ⟨#l,#H,#u,#h,#(l \ s),#(H \ s),#(u \ s)⟩

theorem Valid.d_count (v : Valid x F l u h) (hs : s ∈ F) :
    (rowData x l u h s).d = 4-#s := by
  have h0 : ∀ w : Finset n, (∑ p ∈ w, if p ∉ s then (1:ℕ) else 0) = #(w \ s) := by
    intro w
    rw [sum_boole,Nat.cast_id]
    congr 1
    ext
    simp
  have hh := v.split_x (fun p ↦ if p ∉ s then (1:ℕ) else 0)
  simp only [h0] at hh
  rw [card_sdiff_of_subset (v.sub s hs),v.four] at hh
  exact hh.symm

theorem Valid.row_ok (v : Valid x F l u h) (hs : s ∈ F) :
    (rowData x l u h s).lhs ≤ (rowData x l u h s).rhs := by
  apply ZeroRow.Data.check_row
  · simpa [v.four,rowData] using (v.split_x fun _ ↦ (1:ℕ)).symm
  · exact card_pos.mpr v.has_light
  · exact v.ucard
  · exact le_min (card_le_card v.h_heavy) v.hcard
  · exact card_le_card sdiff_subset
  · exact card_le_card sdiff_subset
  · exact card_le_card sdiff_subset
  intro hg he
  obtain ⟨p,ph⟩ := card_pos.mp (show 0 < #h from hg)
  have eq : heavy x l u \ s = heavy x l u := eq_of_subset_of_card_le sdiff_subset he.symm.le
  have hn : p ∉ s := (mem_sdiff.mp (show p ∈ heavy x l u \ s by rw [eq]; exact v.h_heavy ph)).2
  have hu : u \ s = u := Subset.antisymm sdiff_subset
    (fun q hq ↦ mem_sdiff.mpr ⟨hq, fun h ↦ hn (v.dominated q hq s hs h ph)⟩)
  exact congrArg card hu

theorem Valid.sole_iff (v : Valid x F l u h) (hs : s ∈ F) :
    (#(l \ s)=0 ∧ #(heavy x l u \ s)=#(heavy x l u) ∧ #(u \ s)=#u) ↔ s=l := by
  constructor
  · rintro ⟨a,b,c⟩
    refine Subset.antisymm ?_ (sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp a))
    have eb := eq_of_subset_of_card_le (sdiff_subset (s:=heavy x l u) (t:=s)) b.symm.le
    have ec := eq_of_subset_of_card_le (sdiff_subset (s:=u) (t:=s)) c.symm.le
    intro p hp
    by_contra hn
    have hu : p ∉ u := fun h ↦ (mem_sdiff.mp (show p ∈ u \ s by rw [ec]; exact h)).2 hp
    have hh : p ∈ heavy x l u \ s := by rw [eb]; exact mem_heavy.mpr ⟨v.sub s hs hp,hn,hu⟩
    exact (mem_sdiff.mp hh).2 hp
  · rintro rfl
    have a : Disjoint (heavy x s u) s := disjoint_left.mpr fun _ hp ↦ (mem_heavy.mp hp).2.1
    simp [sdiff_eq_self_of_disjoint a,sdiff_eq_self_of_disjoint v.ul]

def layer (F : Finset (Finset n)) (l : Finset n) (j : ℕ) :=
  F.filter fun s ↦ l ⊆ s ∧ #s=j

theorem Valid.pairs (v : Valid x F l u h) : #(layer F l 2) ≤ 3 := by
  obtain ⟨p,pl⟩ := v.has_light
  have h : #(layer F l 2) ≤ #((x.erase p).powersetCard 1) := by
    apply card_le_card_of_injOn (fun s ↦ s.erase p)
    · intro s hs
      obtain ⟨hs,ls,sz⟩ := mem_filter.mp hs
      exact mem_powersetCard.mpr ⟨erase_subset_erase _ (v.sub s hs), by
        rw [card_erase_of_mem (ls pl),sz]⟩
    intro s hs t ht e
    have a := (mem_filter.mp hs).2.1 pl
    have b := (mem_filter.mp ht).2.1 pl
    change s.erase p = t.erase p at e
    rw [←insert_erase a, ←insert_erase b, e]
  simpa [card_powersetCard, card_erase_of_mem (v.lights pl),v.four] using h

theorem Valid.triples (v : Valid x F l u h) (he : 1 < #(layer F l 2)) :
    1 ≤ #(layer F l 3) := by
  obtain ⟨s,hs,t,ht,ne⟩ := one_lt_card.mp he
  obtain ⟨hs,ls,sz⟩ := mem_filter.mp hs
  obtain ⟨ht,lt,tz⟩ := mem_filter.mp ht
  have lt' : #s < #(s ∪ t) := by
    refine card_lt_card ⟨subset_union_left, fun e ↦ ne ?_⟩
    exact (eq_of_subset_of_card_le (subset_union_right.trans e) (by omega)).symm
  have hu := card_union_add_card_inter s t
  obtain ⟨p,ph⟩ := v.has_light
  have hm : 0 < #(s ∩ t) := card_pos.mpr ⟨p,mem_inter.mpr ⟨ls ph,lt ph⟩⟩
  exact card_pos.mpr ⟨s ∪ t,mem_filter.mpr ⟨v.uc _ hs _ ht, ls.trans subset_union_left,by omega⟩⟩

theorem Valid.layer_bound (v : Valid x F l u h) :
    #(layer F l 2) ≤ 2*#(layer F l 3)+1 := by
  by_cases he : 1 < #(layer F l 2)
  · have := v.triples he
    have := v.pairs
    omega
  · omega

end
end FranklFiber
