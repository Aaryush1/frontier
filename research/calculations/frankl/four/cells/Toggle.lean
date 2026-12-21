import cells.Actual

/-!
# Counting toggles across the two generators through a light point

Each upper endpoint at a toggle has at least one active generator.
When exactly one generator is active the point is a root in its cell.
Consequently the two cells pay at least twice the toggle count.
-/
namespace FranklFour
open Finset UnionClosed FranklGraph FranklLinear FranklTransversal
noncomputable section
open scoped Classical
variable {n : Type*} [DecidableEq n] {A G : Finset (Finset n)}
variable {s t u v x y B C P : Finset n} {i j p q r : n} {h : n → n}
open FranklFiber

def cellPay (A : Finset (Finset n)) (x : Finset n) (p : n) (t : Finset n) : ℚ :=
  if x ⊆ t ∧ t.erase p ∈ A then 1 + flag (roots x (traces A x t)) p else 0

def cellCost (A : Finset (Finset n)) (p : n) (t : Finset n) : ℚ :=
  if p ∈ t ∧ t.erase p ∈ A then 1 else 0

def cellAdjust (A : Finset (Finset n)) (x : Finset n) (p : n) (t : Finset n) : ℚ :=
  (1 + flag (roots x (traces A x t)) p) * top x (traces A x t) p -
    toggles (traces A x t) p

lemma cell_toggles (hp : p ∈ x) :
    ((traces A x t).filter fun s ↦ p ∉ s ∧ insert p s ∈ traces A x t).card =
      ((cell A x t).filter fun s ↦ p ∉ s ∧ insert p s ∈ A).card := by
  refine trace_count ?_
  intro s hs
  simp [hp,trace_insert hp (cell_union hs)]

lemma cell_toggle_bij (A : Finset (Finset n)) (p : n) :
    (A.filter fun s ↦ p ∉ s ∧ insert p s ∈ A).card =
      (A.filter fun t ↦ p ∈ t ∧ t.erase p ∈ A).card := by
  refine card_bij (fun s _ ↦ insert p s) ?_ ?_ ?_
  · intro s hs
    obtain ⟨as,np,m⟩ := mem_filter.mp hs
    exact mem_filter.mpr ⟨m,mem_insert_self _ _,by rwa [erase_insert np]⟩
  · intro s hs t ht eq
    have h := congrArg (·.erase p) eq
    rwa [erase_insert (mem_filter.mp hs).2.1,erase_insert (mem_filter.mp ht).2.1] at h
  intro t ht
  obtain ⟨at',pt,k⟩ := mem_filter.mp ht
  exact ⟨_,mem_filter.mpr ⟨k,notMem_erase _ _,by rwa [insert_erase pt]⟩,insert_erase pt⟩

lemma cost_sum (uc : IsUnionClosed A) (ax : x ∈ A) (px : p ∈ x) :
    ∑ t ∈ outputs A x, toggles (traces A x t) p = ∑ t ∈ A, cellCost A p t := by
  unfold toggles cellCost
  simp_rw [cell_toggles px]
  rw [← Nat.cast_sum,trace_partition uc ax,cell_toggle_bij,← sum_filter,sum_const]
  simp

lemma pay_sum (A : Finset (Finset n)) (px : p ∈ x) :
    ∑ t ∈ outputs A x, (1 + flag (roots x (traces A x t)) p) * top x (traces A x t) p =
      ∑ t ∈ A, cellPay A x p t := by
  unfold outputs
  rw [sum_filter]
  refine sum_congr rfl ?_
  intro t ht
  by_cases xt : x ⊆ t
  · have h := top_exact px (outputs_mem.mpr ⟨ht,xt⟩)
    by_cases k : t.erase p ∈ A <;> simp [xt,cellPay,top,h,k]
  simp [xt,cellPay]

lemma adjust_sum (uc : IsUnionClosed A) (ax : x ∈ A) (px : p ∈ x) :
    ∑ t ∈ outputs A x, cellAdjust A x p t =
      ∑ t ∈ A, (cellPay A x p t - cellCost A p t) := by
  unfold cellAdjust
  rw [sum_sub_distrib,sum_sub_distrib,pay_sum _ px,cost_sum uc ax px]

lemma pay_nonneg (A : Finset (Finset n)) (x : Finset n) (p : n) (t : Finset n) :
    0 ≤ cellPay A x p t := by
  unfold cellPay flag
  split_ifs <;> norm_num

lemma pair_pay (gen : Generates A G) (ht : t ∈ A) (li : Light G p) :
    0 ≤ ∑ x ∈ G.filter (p ∈ ·), (cellPay A x p t - cellCost A p t) := by
  obtain ⟨x,_,y,_,cx,_,i,eq⟩ := li
  have ne : x ≠ y := by
    rintro rfl
    rw [inter_self] at i
    rw [i,card_singleton] at cx
    omega
  have both : p ∈ x ∩ y := by rw [i]; exact mem_singleton_self _
  obtain ⟨px,py⟩ := mem_inter.mp both
  have pair (z) (gz : z ∈ G) (pz : p ∈ z) : z = x ∨ z = y := by
    have h : z ∈ G.filter (p ∈ ·) := mem_filter.mpr ⟨gz,pz⟩
    rwa [eq,mem_insert,mem_singleton] at h
  rw [eq,sum_pair ne]
  by_cases k : p ∈ t ∧ t.erase p ∈ A
  · obtain ⟨z,gz,pz,zt⟩ := gen.2 t ht p k.1
    have one : x ⊆ t ∨ y ⊆ t := by
      rcases pair z gz pz with rfl|rfl
      · exact Or.inl zt
      exact Or.inr zt
    by_cases xt : x ⊆ t
    · by_cases yt : y ⊆ t
      · simp only [cellCost,cellPay,if_pos k,if_pos (And.intro xt k.2),if_pos (And.intro yt k.2),
          flag]
        split_ifs <;> norm_num
      have r := cell_root px gen (t:=t) (fun w gw pw wt ↦
        (pair w gw pw).resolve_right (fun e ↦ yt (e ▸ wt)))
      norm_num [cellPay,cellCost,flag,xt,yt,k.1,k.2,r]
    have yt := one.resolve_left xt
    have r := cell_root py gen (t:=t) (fun w gw pw wt ↦
      (pair w gw pw).resolve_left (fun e ↦ xt (e ▸ wt)))
    norm_num [cellPay,cellCost,flag,xt,yt,k.1,k.2,r]
  rw [cellCost,if_neg k,sub_zero,sub_zero]
  exact add_nonneg (pay_nonneg _ _ _ _) (pay_nonneg _ _ _ _)

lemma marked_sum (G : Finset (Finset n)) (P : Finset n) (f : Finset n → n → ℚ) :
    ∑ x ∈ marked G P, ∑ p ∈ x ∩ Lights G P, f x p =
      ∑ p ∈ Lights G P, ∑ x ∈ G.filter (p ∈ ·), f x p := by
  have eq (x : Finset n) : x ∩ Lights G P = (Lights G P).filter (· ∈ x) := by
    ext p
    simp [and_comm]
  calc
    _ = ∑ x ∈ G, ∑ p ∈ x ∩ Lights G P, f x p := by
      refine sum_subset (filter_subset _ _) ?_
      intro x gx no
      have e := not_nonempty_iff_eq_empty.mp (show ¬(x ∩ Lights G P).Nonempty from
        fun h ↦ no (mem_filter.mpr ⟨gx,h⟩))
      rw [e,sum_empty]
    _ = _ := by
      simp_rw [eq,sum_filter]
      rw [sum_comm]

theorem cell_adjust_nonneg (st : Setup A G P h) :
    0 ≤ ∑ x ∈ marked G P, ∑ t ∈ outputs A x,
      ∑ p ∈ x ∩ Lights G P, cellAdjust A x p t := by
  have eq (x) (mx : x ∈ marked G P) :
      (∑ t ∈ outputs A x, ∑ p ∈ x ∩ Lights G P, cellAdjust A x p t) =
        ∑ p ∈ x ∩ Lights G P, ∑ t ∈ A, (cellPay A x p t - cellCost A p t) := by
    rw [sum_comm]
    exact sum_congr rfl fun _ hp ↦
      adjust_sum st.uc (st.gen.1 (mem_filter.mp mx).1) (mem_inter.mp hp).1
  rw [sum_congr rfl eq,marked_sum]
  refine sum_nonneg ?_
  intro p hp
  rw [sum_comm]
  exact sum_nonneg fun _ ht ↦ pair_pay st.gen ht (mem_filter.mp hp).2

end
end FranklFour
