import cells.BlockCells

/-!
# From the pointwise charge majorants to the local score
-/
namespace FranklFour
open Finset UnionClosed FranklGraph FranklLinear FranklTransversal
noncomputable section
open scoped Classical
variable {n : Type*} [DecidableEq n] {A G : Finset (Finset n)}
variable {s t u v x y B C P : Finset n} {i j p q r : n} {h : n → n}
open FranklFiber
variable {w : n → Finset n → Finset n → ℚ}

lemma cell_price (st : Setup A G P h) (gx : x ∈ G) (px : p ∈ x) :
    price (x ∩ Lights G P) (x \ P) (cellGuard G P h x) p = weight G P p := by
  by_cases ip : p ∈ P
  · simp [price,weight,Lights,ip,px]
  have e := cell_guard_eq st gx (mem_sdiff.mpr ⟨px,ip⟩)
  by_cases sh : FranklQuartic.Shared G p <;> simp [price,weight,Lights,ip,px,e,sh]

lemma cell_count_sub (st : Setup A G P h) (gx : x ∈ G) (bx : B ⊆ x) :
    (if (B ∩ (x \ P)).Nonempty then (1 : ℚ) else 0) = ((B \ P).card : ℚ) := by
  have e : B ∩ (x \ P) = B \ P := by
    ext q
    by_cases qb : q ∈ B
    · simp [qb,bx qb]
    simp [qb]
  rw [e]
  split
  · next pos =>
      have a := card_pos.mpr pos
      have b := (card_le_card (sdiff_subset_sdiff bx (Subset.refl P))).trans (cell_small st gx)
      rw [show (B \ P).card = 1 by omega,Nat.cast_one]
  next no =>
    rw [not_nonempty_iff_eq_empty.mp no,card_empty,Nat.cast_zero]

lemma cell_heavy_cap (st : Setup A G P h) (gx : x ∈ G) (bx : B ⊆ x) (cx : C ⊆ x) :
    heavyCap B C (x \ P) =
      highCap B.card C.card (B \ P).card (C \ P).card := by
  simp only [heavyCap,highCap,cell_count_sub st gx bx,cell_count_sub st gx cx]
  by_cases e : C.card = 1
  · rw [if_pos e,if_pos e]
  rw [if_neg e,if_neg e]
  have z : capN B.card C.card = (FranklFour.subCap B.card C.card : ℚ) := by
    simp only [capN,FranklFour.subCap,if_neg e]
    split <;> norm_num
  rw [z]

omit [DecidableEq n] in
lemma cell_sub_cap {b a : ℕ} (low : 2 ≤ b) (high : b ≤ 4) (pa : 1 ≤ a) (qa : a ≤ 4) :
    (FranklFour.subCap b a : ℚ) ≤ FranklFiber.subCap a := by
  interval_cases b <;> interval_cases a <;> norm_num [FranklFour.subCap,FranklFiber.subCap]

lemma cell_sent (st : Setup A G P h) (up : Upper A G P w)
    (gx : x ∈ G) (ht : t ∈ outputs A x) (live : cellLive A G P x t)
    (pr : p ∈ roots x (traces A x t)) :
    FranklFour.charge A w t p ≤ FranklFiber.charge (x ∩ Lights G P) (x \ P) (cellGuard G P h x)
      (losses x (traces A x t)) (roots x (traces A x t)) p (deficit (traces A x t) p) := by
  obtain ⟨at',xt⟩ := outputs_mem.mp ht
  have px := roots_sub pr
  have bl := (mem_filter.mp (live_block st gx xt live)).1
  have ps := root_sender st gx xt live pr
  have eq := cell_senders st gx xt live
  rw [FranklFiber.charge,deficit,trace_unavailable px,← light_inputs st gx xt live pr]
  by_cases li : p ∈ Lights G P
  · rw [if_pos (mem_inter.mpr ⟨px,li⟩)]
    linarith only [up.light t at' _ bl p ps li]
  rw [if_neg (show p ∉ x ∩ Lights G P from fun m ↦ li (mem_inter.mp m).2)]
  by_cases ip : p ∈ P
  · have heavy := up.heavy t at' _ bl p ps ip (fun k ↦ li (mem_filter.mpr ⟨ip,k⟩))
    rw [eq] at heavy
    rw [if_neg (show p ∉ x \ P from fun m ↦ (mem_sdiff.mp m).2 ip),
      cell_heavy_cap st gx loss_sub roots_sub]
    exact heavy
  have sub := up.sub t at' _ bl p ps ip
  rw [eq,weight,if_neg ip] at sub
  have xp := mem_sdiff.mpr ⟨px,ip⟩
  rw [if_pos xp,if_congr (cell_guard_eq st gx xp) rfl rfl]
  by_cases sh : FranklQuartic.Shared G p
  · rw [if_neg (not_not.mpr sh)]
    rw [if_pos sh] at sub
    have k := cell_sub_cap live.2.2 ((card_le_card loss_sub).trans (st.small _ gx))
      (card_pos.mpr live.1) ((card_le_card roots_sub).trans (st.small _ gx))
    exact sub.trans (mul_le_mul_of_nonneg_left (min_le_min le_rfl k) (by norm_num))
  rw [if_pos sh]
  simpa only [if_neg sh,zero_mul] using sub

lemma cell_locks (st : Setup A G P h) (gx : x ∈ G) (ht : t ∈ outputs A x)
    (bx : B ⊆ x) :
    (∑ p ∈ B ∩ Locks A t, weight G P p) =
      ∑ p ∈ B, if x.erase p ∈ traces A x t then (0 : ℚ)
        else price (x ∩ Lights G P) (x \ P) (cellGuard G P h x) p := by
  have e : B ∩ Locks A t = B.filter (Locked A · t) := by
    ext p
    by_cases pb : p ∈ B
    · simp [Locks,pb,(outputs_mem.mp ht).2 (bx pb)]
    simp [pb]
  rw [e,sum_filter]
  refine sum_congr rfl ?_
  intro p pb
  have px := bx pb
  have pt := (outputs_mem.mp ht).2 px
  by_cases k : t.erase p ∈ A <;> simp [Locked,pt,k,top_exact px ht,cell_price st gx px]

lemma cell_balance (st : Setup A G P h) (up : Upper A G P w)
    (gx : x ∈ G) (ht : t ∈ outputs A x) (live : cellLive A G P x t) :
    net A (weight G P) w t (losses x (traces A x t)) ≤
      balance x (traces A x t) (x ∩ Lights G P) (x \ P) (cellGuard G P h x) := by
  rw [net,cell_senders st gx (outputs_mem.mp ht).2 live,cell_locks st gx ht loss_sub]
  simp only [balance,if_pos (show enabled _ _ _ from live)]
  exact sub_le_sub (sum_le_sum fun _ hp ↦ cell_sent st up gx ht live hp) le_rfl
end
end FranklFour
