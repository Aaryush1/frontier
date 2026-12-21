import GraphSeven

/-!
# Projection entropy bounds for activation profiles

A counting form of Shearer’s inequality and a rare-point code.
-/
namespace FranklSource
open Finset Real UnionClosed FranklGraph FranklLinear FranklQuartic
noncomputable section
open scoped Classical
variable {ι n : Type*} [DecidableEq n]
variable {G A : Finset (Finset n)} {s t u v x : Finset n} {p q : n}

variable {κ : Type*} [DecidableEq κ]

def count (B : Finset ι) (f : ι → κ) (y : κ) : ℝ :=
  (B.filter fun x ↦ f x = y).card

def massLog (B : Finset ι) : ℝ := B.card * log B.card

def info (B : Finset ι) (f : ι → κ) :=
  massLog B - ∑ x ∈ B, log (count B f (f x))

lemma count_pos {B : Finset ι} {x : ι} (f : ι → κ) (hx : x ∈ B) :
    0 < count B f (f x) := by
  unfold count
  exact Nat.cast_pos.mpr (card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,rfl⟩⟩)

lemma info_nonneg (B : Finset ι) (f : ι → κ) : 0 ≤ info B f := by
  have each (x) (hx : x ∈ B) : log (count B f (f x)) ≤ log B.card :=
    log_le_log (count_pos f hx) (by unfold count; exact_mod_cast card_filter_le B _)
  have h := sum_le_sum each
  rw [sum_const,nsmul_eq_mul] at h
  exact sub_nonneg.mpr h

lemma info_bound (B : Finset ι) (f : ι → κ) (C : Finset κ)
    (maps : ∀ x ∈ B, f x ∈ C) (Q : κ → ℝ) (nn : ∀ y ∈ C, 0 ≤ Q y)
    (pos : ∀ x ∈ B, 0 < Q (f x)) (tot : ∑ y ∈ C, Q y ≤ 1) :
    info B f ≤ -(∑ x ∈ B, log (Q (f x))) := by
  let P := fun x ↦ (B.card:ℝ) * Q (f x) / count B f (f x)
  have one (y) (hy : y ∈ C) :
      (∑ x ∈ B.filter (fun x ↦ f x = y), P x) ≤ B.card * Q y := by
    have e (x) (h : x ∈ B.filter (fun x ↦ f x = y)) :
        P x = (B.card:ℝ) * Q y / count B f y := by
      simp only [P,(mem_filter.mp h).2]
    rw [sum_congr rfl e,sum_const,nsmul_eq_mul]
    change count B f y * (_ / count B f y) ≤ _
    by_cases z : count B f y = 0
    · rw [z,zero_mul]
      exact mul_nonneg (Nat.cast_nonneg _) (nn y hy)
    rw [mul_div_cancel₀ _ z]
  have cost := sum_le_sum one
  rw [sum_fiberwise_of_maps_to maps,← mul_sum] at cost
  have m : (∑ x ∈ B, P x) ≤ (B.card:ℝ) :=
    cost.trans (mul_le_of_le_one_right (Nat.cast_nonneg _) tot)
  have each (x) (hx : x ∈ B) :
      log B.card + log (Q (f x)) - log (count B f (f x)) ≤ P x - 1 := by
    have a : (0:ℝ) < B.card := by exact_mod_cast card_pos.mpr ⟨x,hx⟩
    have b := pos x hx
    have c := count_pos f hx
    have e := log_le_sub_one_of_pos (div_pos (mul_pos a b) c)
    rw [log_div (mul_pos a b).ne' c.ne',log_mul a.ne' b.ne'] at e
    exact e
  have e := sum_le_sum each
  rw [sum_sub_distrib,sum_add_distrib,sum_sub_distrib,sum_const,sum_const,
    nsmul_eq_mul,nsmul_eq_mul,mul_one] at e
  unfold info massLog
  linarith only [e,m]

lemma info_part {B C : Finset ι} (f : ι → κ) (sub : B ⊆ C) :
    info B f ≤ (B.card:ℝ) * log C.card - ∑ x ∈ B, log (count C f (f x)) := by
  by_cases e : C.Nonempty
  · let Q := fun y ↦ count C f y / C.card
    have a : (0:ℝ) < C.card := by exact_mod_cast card_pos.mpr e
    have nn (y) (_ : y ∈ C.image f) : 0 ≤ Q y := by unfold Q count;positivity
    have pos (x) (hx : x ∈ B) : 0 < Q (f x) := div_pos (count_pos f (sub hx)) a
    have total : ∑ y ∈ C.image f, Q y ≤ 1 := by
      unfold Q count
      rw [← sum_div,← Nat.cast_sum,← card_eq_sum_card_fiberwise
        (fun x hx ↦ mem_image_of_mem f hx),div_self a.ne']
    have h := info_bound B f (C.image f) (fun x hx ↦ mem_image_of_mem f (sub hx)) Q nn pos total
    have eq (x) (hx : x ∈ B) :
        log (Q (f x)) = log (count C f (f x)) - log C.card :=
      log_div (count_pos f (sub hx)).ne' a.ne'
    rw [sum_congr rfl eq,sum_sub_distrib,sum_const,nsmul_eq_mul] at h
    linarith only [h]
  have z := not_nonempty_iff_eq_empty.mp e
  have b : B = ∅ := by rw [z] at sub;exact subset_empty.mp sub
  simp [info,massLog,b]

variable [DecidableEq ι]

lemma partition_info {B C : Finset ι} (f : ι → κ) (h : Disjoint B C) :
    info B f + info C f ≤ info (B ∪ C) f := by
  have b := info_part f (show B ⊆ B ∪ C from subset_union_left)
  have c := info_part f (show C ⊆ B ∪ C from subset_union_right)
  have goal := add_le_add b c
  unfold info massLog at *
  rw [sum_union h,card_union_of_disjoint h,Nat.cast_add]
  rw [card_union_of_disjoint h,Nat.cast_add] at goal
  linarith only [goal]

lemma separate_info {B C : Finset ι} (f : ι → κ) (h : Disjoint B C)
    (sep : ∀ x ∈ B, ∀ y ∈ C, f x ≠ f y) :
    info B f + info C f + (massLog (B ∪ C) - massLog B - massLog C) =
      info (B ∪ C) f := by
  have b (x) (hx : x ∈ B) :
      log (count (B ∪ C) f (f x)) = log (count B f (f x)) := by
    have e : (C.filter (fun y ↦ f y = f x)) = ∅ :=
      filter_eq_empty_iff.mpr (fun y hy eq ↦ sep _ hx _ hy eq.symm)
    simp [count,filter_union,e]
  have c (y) (hy : y ∈ C) :
      log (count (B ∪ C) f (f y)) = log (count C f (f y)) := by
    have e : (B.filter (fun x ↦ f x = f y)) = ∅ :=
      filter_eq_empty_iff.mpr (fun x hx ↦ sep _ hx _ hy)
    simp [count,filter_union,e]
  unfold info
  rw [sum_union h,sum_congr rfl b,sum_congr rfl c]
  ring

def patternAt (G : Finset (Finset n)) (p : n) (s : Finset n) :=
  (G.filter (p ∈ ·)).filter (· ⊆ s)

lemma split_patterns {B C : Finset (Finset n)} {U : Finset n}
    (h : Disjoint B C) (hu : u ∈ G) (sub : u ⊆ U)
    (yes : ∀ s ∈ B, u ⊆ s) (no : ∀ t ∈ C, ¬ u ⊆ t) :
    (∑ p ∈ U, info B (patternAt G p)) + (∑ p ∈ U, info C (patternAt G p)) +
      u.card * (massLog (B ∪ C) - massLog B - massLog C) ≤
        ∑ p ∈ U, info (B ∪ C) (patternAt G p) := by
  let z := massLog (B ∪ C) - massLog B - massLog C
  have each (p) (_ : p ∈ U) :
      info B (patternAt G p) + info C (patternAt G p) + (if p ∈ u then z else 0) ≤
        info (B ∪ C) (patternAt G p) := by
    split
    · next hp =>
        refine le_of_eq (separate_info _ h ?_)
        intro s hs t ht e
        have m : u ∈ patternAt G p s :=
          mem_filter.mpr ⟨mem_filter.mpr ⟨hu,hp⟩,yes s hs⟩
        rw [e] at m
        exact no _ ht (mem_filter.mp m).2
    rw [add_zero]
    exact partition_info _ h
  have b := sum_le_sum each
  have eq : U.filter (· ∈ u) = u := by
    ext p
    exact mem_filter.trans (and_iff_right_of_imp (fun h ↦ sub h))
  rwa [sum_add_distrib,sum_add_distrib,← sum_filter,eq,sum_const,nsmul_eq_mul] at b

/-- Each activation bit appears in exactly d projections. -/
lemma pattern_entropy {U : Finset n} {d : ℕ} (size : ∀ u ∈ G, u.card = d)
    (cover : ∀ u ∈ G, u ⊆ U)
    (rows : ∀ s ∈ A, ∀ p ∈ s, ∃ u ∈ G, p ∈ u ∧ u ⊆ s) :
    (d:ℝ) * massLog A ≤ ∑ p ∈ U, info A (patternAt G p) := by
  induction k : A.card using Nat.strong_induction_on generalizing A with
  | h k ih =>
    by_cases big : 1 < A.card
    · obtain ⟨s,hs⟩ := card_pos.mp (show 0 < A.card by omega)
      obtain ⟨t,ht,ne⟩ := exists_mem_ne big s
      have split : ∃ u ∈ G, (∃ s ∈ A, u ⊆ s) ∧ ∃ t ∈ A, ¬ u ⊆ t := by
        have aux {s t : Finset n} (hs : s ∈ A) (ht : t ∈ A) (h : ¬ s ⊆ t) :
            ∃ u ∈ G, (∃ s ∈ A, u ⊆ s) ∧ ∃ t ∈ A, ¬ u ⊆ t := by
          obtain ⟨p,hp,m⟩ := not_subset.mp h
          obtain ⟨u,hu,pu,su⟩ := rows s hs p hp
          exact ⟨u,hu,⟨s,hs,su⟩,t,ht,fun sub ↦ m (sub pu)⟩
        by_cases le : s ⊆ t
        · exact aux ht hs (fun h ↦ ne (Subset.antisymm h le))
        exact aux hs ht le
      obtain ⟨u,hu,⟨s,hs,b⟩,t,ht,c⟩ := split
      let B := A.filter (u ⊆ ·)
      let C := A.filter (fun s ↦ ¬ u ⊆ s)
      have dis : Disjoint B C :=
        disjoint_left.mpr (fun _ h g ↦ (mem_filter.mp g).2 (mem_filter.mp h).2)
      have un : B ∪ C = A := filter_union_filter_not_eq _ _
      have ca := card_union_of_disjoint dis
      rw [un] at ca
      have pb : 0 < B.card := card_pos.mpr ⟨s,mem_filter.mpr ⟨hs,b⟩⟩
      have pc : 0 < C.card := card_pos.mpr ⟨t,mem_filter.mpr ⟨ht,c⟩⟩
      have r := ih B.card (by omega) (A:=B) (fun _ m ↦ rows _ (mem_filter.mp m).1) rfl
      have l := ih C.card (by omega) (A:=C) (fun _ m ↦ rows _ (mem_filter.mp m).1) rfl
      have g := split_patterns dis hu (cover u hu)
        (fun _ m ↦ (mem_filter.mp m).2) (fun _ m ↦ (mem_filter.mp m).2)
      rw [un,size u hu] at g
      linarith only [r,l,g]
    have z : massLog A = 0 := by
      unfold massLog
      interval_cases A.card <;> simp
    rw [z,mul_zero]
    exact sum_nonneg (fun _ _ ↦ info_nonneg _ _)

def columns (G : Finset (Finset n)) := G.biUnion id

def unitCost (r : ℕ) := (log 2 + log ((2:ℝ)^r-1)/2) / (r:ℝ)

lemma active_rank {p : n} (active : p ∈ columns G) : 0 < rank G p := by
  obtain ⟨x,hx,px⟩ := mem_biUnion.mp active
  exact card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,px⟩⟩

lemma pattern_bound (gen : Generates A G) (rare : Rare A) (active : p ∈ columns G) :
    info A (patternAt G p) ≤ A.card * ((rank G p:ℝ) * unitCost (rank G p)) := by
  let r := rank G p
  let C := (G.filter (p ∈ ·)).powerset
  let k := (2:ℝ)^r - 1
  let Q := fun Y : Finset (Finset n) ↦ if Y = ∅ then (1:ℝ)/2 else 1/(2*k)
  have pr : 0 < r := active_rank active
  have kl : 1 ≤ k := by
    have h := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show 1 ≤ r from pr)
    unfold k
    linarith
  have kp : 0 < k := lt_of_lt_of_le zero_lt_one kl
  have qp (Y) : 0 < Q Y := by unfold Q;split <;> positivity
  have maps (s) (_ : s ∈ A) : patternAt G p s ∈ C := mem_powerset.mpr (filter_subset _ _)
  have norm : ∑ Y ∈ C, Q Y ≤ 1 := by
    have e : ∅ ∈ C := mem_powerset.mpr (empty_subset _)
    have eq : ((C.erase ∅).card:ℝ) = k := by
      have h := card_erase_add_one e
      have n : (C.card:ℝ) = (2:ℝ)^r := by simp [C,r,rank]
      have hh : ((C.erase ∅).card:ℝ) + 1 = (C.card:ℝ) := by exact_mod_cast h
      unfold k
      linarith
    rw [← add_sum_erase _ _ e,
      sum_congr rfl (g:=fun _ ↦ (1:ℝ)/(2*k))
        (fun Y h ↦ by exact if_neg (mem_erase.mp h).1),
      sum_const,nsmul_eq_mul,eq]
    simp only [Q,if_true]
    field_simp
    linarith
  have g := info_bound A (patternAt G p) C maps Q
    (fun Y _ ↦ (qp Y).le) (fun _ _ ↦ qp _) norm
  have cost (s) (hs : s ∈ A) :
      log (Q (patternAt G p s)) = -(log 2 + if p ∈ s then log k else 0) := by
    by_cases h : p ∈ s
    · obtain ⟨u,hu,pu,us⟩ := gen.2 s hs p h
      have ne : (patternAt G p s).Nonempty :=
        ⟨u,mem_filter.mpr ⟨mem_filter.mpr ⟨hu,pu⟩,us⟩⟩
      simp only [Q,if_neg ne.ne_empty,if_pos h,log_div one_ne_zero (mul_pos (by norm_num : (0:ℝ) < 2) kp).ne',
        log_one,zero_sub,log_mul (by norm_num : (2:ℝ) ≠ 0) kp.ne']
    have z : patternAt G p s = ∅ :=
      filter_eq_empty_iff.mpr (fun x hx sub ↦ h (sub (mem_filter.mp hx).2))
    simp [Q,z,h]
  rw [sum_congr rfl cost,sum_neg_distrib,neg_neg,sum_add_distrib,← sum_filter,
    sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul] at g
  have count : (2:ℝ) * (A.filter (p ∈ ·)).card < (A.card:ℝ) := by exact_mod_cast rare p
  have e : (rank G p:ℝ) * unitCost (rank G p) = log 2 + log k / 2 :=
    mul_div_cancel₀ _ (show (rank G p:ℝ) ≠ 0 by exact_mod_cast pr.ne')
  rw [e]
  linarith only [g,mul_le_mul_of_nonneg_right count.le (log_nonneg kl)]

lemma incidence_cost (G : Finset (Finset n)) :
    (∑ p ∈ columns G, (rank G p:ℝ) * unitCost (rank G p)) =
      ∑ x ∈ G, ∑ p ∈ x, unitCost (rank G p) := by
  have eq (p : n) (_ : p ∈ columns G) :
      (rank G p:ℝ) * unitCost (rank G p) = ∑ x ∈ G, if p ∈ x then unitCost (rank G p) else 0 := by
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    rfl
  rw [sum_congr rfl eq,sum_comm]
  refine sum_congr rfl ?_
  intro x hx
  have e : (columns G).filter (· ∈ x) = x := by
    ext p
    exact mem_filter.trans (and_iff_right_of_imp (fun h ↦ mem_biUnion.mpr ⟨x,hx,h⟩))
  rw [← sum_filter,e]

theorem upper_source {d : ℕ} (gen : Generates A G) (rare : Rare A)
    (nonempty : A.Nonempty) (size : ∀ x ∈ G, x.card = d) :
    (d:ℝ) * log A.card ≤ ∑ x ∈ G, ∑ p ∈ x, unitCost (rank G p) := by
  have cover (x) (hx : x ∈ G) : x ⊆ columns G :=
    fun _ hp ↦ mem_biUnion.mpr ⟨x,hx,hp⟩
  have h := pattern_entropy size cover gen.2
  have a := sum_le_sum (s:=columns G) (fun _ hp ↦ pattern_bound gen rare hp)
  rw [← mul_sum,incidence_cost] at a
  have m : 0 < (A.card:ℝ) := by exact_mod_cast card_pos.mpr nonempty
  apply (mul_le_mul_iff_right₀ m).mp
  unfold massLog at h
  linarith only [h,a]
end
end FranklSource
#print axioms FranklSource.upper_source
