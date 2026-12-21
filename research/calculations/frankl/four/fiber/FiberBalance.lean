import fiber.FiberCounts
import fiber.FiberRational

/-! # Reduction of both parts of the score to integer counts -/

namespace FranklFiber
open Finset
open scoped Classical
noncomputable section

variable {n : Type*} [DecidableEq n]
variable {x l u h w : Finset n} {F : Finset (Finset n)} {p : n}

theorem coeff_sum (F : Finset (Finset n)) {c : ℚ}
    (hc : ∀ p ∈ w, coeff l u h p = c) :
    (∑ p ∈ w, coeff l u h p * (deficit F p - locks F p)) =
    c * (2*(misses F w:ℚ) - #w*(#F:ℚ)) := by
  calc
    _ = ∑ p ∈ w, c * (2*(missing F p:ℚ) - #F) := by
      refine sum_congr rfl fun p hp ↦ ?_
      rw [hc p hp,deficit_sub_locks]
    _ = _ := by
      rw [←mul_sum, sum_sub_distrib, ←mul_sum, sum_const, nsmul_eq_mul]
      simp [misses]

theorem Valid.coefficients (v : Valid x F l u h) :
    (∑ p ∈ x, coeff l u h p * (deficit F p - locks F p)) =
    (lightNum #l #u:ℚ)/240*(2*(misses F l:ℚ)-#l*(#F:ℚ)) +
    (heavyNum #l #u #h:ℚ)/240*(2*(misses F (heavy x l u):ℚ)-#(heavy x l u)*(#F:ℚ)) := by
  rw [v.split_x, coeff_sum (l:=l) (u:=u) (h:=h) F (c:=(lightNum #l #u:ℚ)/240)
    (fun p (hp : p ∈ l) ↦ by simp [coeff,hp])]
  rw [coeff_sum (l:=l) (u:=u) (h:=h) F (c:=(heavyNum #l #u #h:ℚ)/240)
    (fun p (hp : p ∈ heavy x l u) ↦ by
      obtain ⟨_,a,b⟩ := mem_heavy.mp hp
      simp [coeff,a,b])]
  rw [coeff_sum (l:=l) (u:=u) (h:=h) F (c:=0) (fun p (hp : p ∈ u) ↦ by
    simp [coeff,hp,disjoint_left.mp v.ul hp]),zero_mul,add_zero]

theorem miss_split (hn : (F.erase x).Nonempty) (hw : w ⊆ x) :
    misses F w = #(w ∩ roots x F)*#(F.erase x) + misses F (w ∩ varying x F) := by
  have he : misses F w = misses F (w ∩ losses x F) := by
    symm
    refine sum_subset inter_subset_left ?_
    intro p hp hq
    have nh : p ∉ losses x F := fun ha ↦ hq (mem_inter.mpr ⟨hp,ha⟩)
    apply card_eq_zero.mpr
    refine eq_empty_of_forall_notMem fun s hs ↦ ?_
    exact nh (proper_lost (hw hp) (mem_filter.mp hs).1 (mem_filter.mp hs).2)
  rw [he]
  unfold misses
  rw [split_RQ hn]
  congr 1
  rw [←smul_eq_mul, ←sum_const]
  exact sum_congr rfl fun p hp ↦ roots_missing (mem_inter.mp hp).2

theorem Valid.top_root (v : Valid x F l u h) (hn : (F.erase x).Nonempty)
    (hr : (roots x F).Nonempty) (hp : p ∈ roots x F) :
    FranklFiber.top x F p = (counts x F l u h).ton := by
  unfold FranklFiber.top Counts.ton
  simp only [v.rootCount, v.top_iff hn hr (roots_sub x F hp)]
  by_cases e : #(roots x F) = 1 <;> simp [hp,e]

theorem Valid.bonus (v : Valid x F l u h) (hn : (F.erase x).Nonempty)
    (hr : (roots x F).Nonempty) :
    (∑ p ∈ l, ((1 + flag (roots x F) p)*FranklFiber.top x F p - toggles F p)) =
      (counts x F l u h).ton * (#(l ∩ roots x F) : ℚ) - misses F (l ∩ varying x F) := by
  let a := (counts x F l u h).ton
  let f := #(F.erase x)
  calc
    _ = ∑ p ∈ l, ((if p ∈ roots x F then (a:ℚ)+f else 0) - missing F p) := by
      refine sum_congr rfl fun p hp ↦ ?_
      by_cases hq : p ∈ roots x F
      · rw [roots_toggles hq v.top, v.top_root hn hr hq, roots_missing hq, if_pos hq]
        simp [a,f,flag,hq]
        ring
      · have he : FranklFiber.top x F p = 0 := if_neg fun he ↦ hq ((v.top_iff hn hr (v.lights hp)).mp he).2
        rw [he, mul_zero, if_neg hq,v.toggles_light hp hq]
    _ = _ := by
      have e : l.filter (fun p ↦ p ∈ roots x F) = l ∩ roots x F := by ext; simp
      rw [sum_sub_distrib, ←sum_filter,e,sum_const,nsmul_eq_mul,←Nat.cast_sum]
      change _ - (misses F l:ℚ) = _
      rw [miss_split hn v.lights]
      push_cast
      unfold a f
      ring

theorem Valid.adjust (v : Valid x F l u h) (hn : (F.erase x).Nonempty)
    (hr : (roots x F).Nonempty) :
    adjustment x F l u h =
      (counts x F l u h).extra (misses F (l ∩ varying x F))
        (misses F (heavy x l u ∩ varying x F)) := by
  have he : (#F:ℚ) = #(F.erase x) + (1:ℚ) := by exact_mod_cast (card_erase_add_one v.top).symm
  rw [adjustment,v.coefficients,v.bonus hn hr,he,miss_split hn v.lights,
    miss_split hn (heavy_subset x l u)]
  push_cast
  rfl

theorem u_indicator (w : Finset n) (hu : #u ≤ 1) :
    (if (w ∩ u).Nonempty then (1:ℚ) else 0) = #(u ∩ w) := by
  rw [inter_comm w u]
  have hb : #(u ∩ w) ≤ 1 := (card_le_card inter_subset_left).trans hu
  split
  next hs =>
    have he : #(u ∩ w) = 1 := le_antisymm hb (card_pos.mpr hs)
    simp [he]
  next hs => simp [not_nonempty_iff_eq_empty.mp hs]

theorem Valid.cap (v : Valid x F l u h) (hn : (F.erase x).Nonempty) :
    heavyCap (losses x F) (roots x F) u = (counts x F l u h).hcap := by
  have he : capN #(losses x F) #(roots x F) = (counts x F l u h).cap := by
    unfold capN Counts.cap
    rw [←v.lossCount hn, ←v.rootCount, Counts.b, Nat.add_sub_cancel_left]
    split <;> simp
  unfold heavyCap Counts.hcap
  dsimp only
  rw [u_indicator _ v.ucard,u_indicator _ v.ucard,he,card_RQ hn,Nat.cast_add,
    v.rootCount, v.lossCount hn]
  rfl

theorem sub_value (a : ℕ) (c : Counts) (ha : c.a = a) :
    subCap a = c.sub := by
  unfold subCap Counts.sub
  rw [ha]
  split_ifs <;> simp

theorem Valid.guard_value (v : Valid x F l u h) (z : ℚ) :
    (if h = ∅ then 0 else 3/5*z) = #h * (3/5 : ℚ) * z := by
  split
  next he => simp [he]
  next hn =>
    have he : #h = 1 := le_antisymm (v.hcard.trans v.ucard)
      (card_pos.mpr (nonempty_iff_ne_empty.mpr hn))
    simp [he]

theorem Valid.earned (v : Valid x F l u h) (hn : (F.erase x).Nonempty)
    (hr : (roots x F).Nonempty) :
    (∑ p ∈ roots x F, charge l u h (losses x F) (roots x F) p (deficit F p)) =
      (counts x F l u h).earned := by
  let c := counts x F l u h
  let g := fun p ↦ charge l u h (losses x F) (roots x F) p (deficit F p)
  have hd : ∀ p ∈ roots x F, deficit F p = c.delta := by
    intro p hp
    have h := miss_toggle F p
    rw [roots_toggles hp v.top, v.top_root hn hr hp, roots_missing hp] at h
    exact eq_sub_of_add_eq h.symm
  have gl : ∀ p ∈ l ∩ roots x F, g p = c.delta/3 := by
    intro p hp
    obtain ⟨pl,pr⟩ := mem_inter.mp hp
    simp only [g,charge,if_pos pl,hd _ pr]
  have gh : ∀ p ∈ heavy x l u ∩ roots x F, g p = min c.delta c.hcap := by
    intro p hp
    obtain ⟨ph,pr⟩ := mem_inter.mp hp
    obtain ⟨_,nl,nu⟩ := mem_heavy.mp ph
    simp only [g,charge,if_neg nl,if_neg nu,hd _ pr,v.cap hn]
    rfl
  have gu : ∀ p ∈ u ∩ roots x F, g p = c.g*(3/5:ℚ)*min c.delta c.sub := by
    intro p hp
    obtain ⟨pu,pr⟩ := mem_inter.mp hp
    simp only [g,charge,if_neg (disjoint_left.mp v.ul pu),if_pos pu,hd _ pr,
      sub_value _ c v.rootCount, v.guard_value]
    rfl
  rw [v.split_inter (roots_sub x F),sum_congr rfl gl,sum_congr rfl gh,sum_congr rfl gu,
    sum_const,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,nsmul_eq_mul]
  rfl

theorem Valid.paid_class (v : Valid x F l u h) (hn : (F.erase x).Nonempty)
    (hr : (roots x F).Nonempty) (w : Finset n) {P : ℚ}
    (he : ∀ p ∈ w, price l u h p = P) :
    (∑ p ∈ w ∩ losses x F, if x.erase p ∈ F then 0 else price l u h p) =
      (#(w ∩ varying x F)+(1-((counts x F l u h).ton:ℚ))*#(w ∩ roots x F))*P := by
  let a := (counts x F l u h).ton
  let g := fun p ↦ if x.erase p ∈ F then (0:ℚ) else price l u h p
  have h1 : ∀ p ∈ w ∩ roots x F, g p = (1-(a:ℚ))*P := by
    intro p hp
    obtain ⟨pw,pr⟩ := mem_inter.mp hp
    have h := v.top_root hn hr pr
    unfold FranklFiber.top at h
    change _ = (a:ℚ) at h
    unfold g
    rw [he _ pw,←h]
    split <;> ring
  have h2 : ∀ p ∈ w ∩ varying x F, g p = P := by
    intro p hp
    obtain ⟨pw,pq⟩ := mem_inter.mp hp
    have nh : x.erase p ∉ F := fun e ↦ (mem_sdiff.mp pq).2
      ((v.top_iff hn hr (varying_sub x F pq)).mp e).2
    simp [g,nh,he _ pw]
  rw [split_RQ hn,sum_congr rfl h1,sum_congr rfl h2,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]
  unfold a
  ring

theorem Valid.paid (v : Valid x F l u h) (hn : (F.erase x).Nonempty)
    (hr : (roots x F).Nonempty) :
    (∑ p ∈ losses x F, if x.erase p ∈ F then 0 else price l u h p) =
      (counts x F l u h).paid := by
  rw [v.split_inter (losses_sub x F)]
  rw [v.paid_class hn hr l (P:=2/3) (fun _ hp ↦ by simp [price,hp])]
  rw [v.paid_class hn hr (heavy x l u) (P:=1) (fun _ hp ↦ by
    obtain ⟨_,hl,hu⟩ := mem_heavy.mp hp
    simp [price,hl,hu]), mul_one]
  rw [v.paid_class hn hr u (P:=(#h:ℚ)*(3/5)) (fun _ hp ↦ by
    simpa [price,hp,disjoint_left.mp v.ul hp] using v.guard_value 1)]
  rfl

theorem Valid.balance_eq (v : Valid x F l u h) (hn : (F.erase x).Nonempty)
    (hr : (roots x F).Nonempty) : balance x F l u h = (counts x F l u h).net := by
  have he : enabled l (losses x F) (roots x F) ↔ (counts x F l u h).active := by
    unfold enabled Counts.active
    rw [and_iff_right hr, v.lossCount hn, ←card_pos, inter_comm, card_RQ hn]
    rfl
  unfold balance Counts.net
  dsimp only
  rw [v.earned hn hr, v.paid hn hr, he]
  split <;> simp_all

theorem Valid.score_with_root (v : Valid x F l u h) (hn : (F.erase x).Nonempty)
    (hr : (roots x F).Nonempty) :
    balance x F l u h + adjustment x F l u h ≤ 0 := by
  rw [v.balance_eq hn hr,v.adjust hn hr]
  exact Counts.net_nonpos _ (v.ok hn hr) v.minimum (v.maximum hn hr)

end
end FranklFiber
