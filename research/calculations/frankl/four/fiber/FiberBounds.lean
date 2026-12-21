import fiber.FiberRows

/-!
# Counting proper traces by the coordinates on which they vary

If membership is fixed on a subset W of the variable coordinates, there
are at most 2^(d−|W|) possible proper traces in the resulting class. This
bounds the total number of omissions of the light and heavy coordinates.
-/

namespace FranklFiber
open Finset
open scoped Classical
noncomputable section

variable {n : Type*} [DecidableEq n]
variable {x l u h w : Finset n} {F A : Finset (Finset n)} {p q : n}

theorem not_root_iff (hp : p ∈ x) :
    p ∉ roots x F ↔ ∃ s ∈ F.erase x, p ∈ s := by
  constructor
  · intro h
    by_contra! hf
    exact h (mem_filter.mpr ⟨hp, fun s hs ne ↦ hf s (mem_erase.mpr ⟨ne,hs⟩)⟩)
  · rintro ⟨s,hs,ps⟩ hr
    exact proper_root hr hs ps

theorem Valid.fixed (v : Valid x F l u h) (hw : w ⊆ varying x F)
    (hA : A ⊆ F.erase x)
    (hc : ∀ s ∈ A, ∀ t ∈ A, ∀ p ∈ w, p ∈ s ↔ p ∈ t) :
    #A ≤ 2^(#(varying x F)-#w) := by
  rw [←card_sdiff_of_subset hw, ←card_powerset]
  apply card_le_card_of_injOn (fun s ↦ s ∩ (varying x F \ w))
  · intro s _
    exact mem_powerset.mpr inter_subset_right
  intro s hs t ht eq
  have sub : ∀ a ∈ A, ∀ b ∈ A, a ∩ (varying x F \ w) = b ∩ (varying x F \ w) →
      a ⊆ b := by
    intro a ha b hb e p pa
    by_contra np
    have px := v.sub _ (mem_erase.mp (hA ha)).2 pa
    have pt := proper_lost px (mem_erase.mp (hA hb)).2 np
    have nr : p ∉ roots x F := fun hr ↦ proper_root hr (hA ha) pa
    have nw : p ∉ w := fun pw ↦ np ((hc a ha b hb p pw).mp pa)
    have pm : p ∈ a ∩ (varying x F \ w) := mem_inter.mpr
      ⟨pa,mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨pt,nr⟩,nw⟩⟩
    rw [e] at pm
    exact np (mem_inter.mp pm).1
  exact Subset.antisymm (sub s hs t ht eq) (sub t ht s hs eq.symm)

theorem Valid.rows (v : Valid x F l u h) : #(F.erase x) ≤ 2^#(varying x F) := by
  have hh := v.fixed (empty_subset _) (Subset.rfl (s:=F.erase x)) (by simp)
  simpa using hh

theorem missing_sub (hp : p ∈ x) :
    (F.filter fun s ↦ p ∉ s) ⊆ F.erase x := by
  intro s hs
  exact mem_erase.mpr ⟨fun e ↦ (mem_filter.mp hs).2 (e.symm ▸ hp),(mem_filter.mp hs).1⟩

theorem missing_lt (hp : p ∈ varying x F) : missing F p < #(F.erase x) := by
  have px := varying_sub x F hp
  obtain ⟨s,hs,ps⟩ := (not_root_iff px).mp (mem_sdiff.mp hp).2
  exact card_lt_card ⟨missing_sub px, fun back ↦ (mem_filter.mp (back hs)).2 ps⟩

theorem Valid.missing_pow (v : Valid x F l u h) (hp : p ∈ varying x F) :
    missing F p ≤ 2^(#(varying x F)-1) := by
  have a := v.fixed (singleton_subset_iff.mpr hp) (missing_sub (F:=F) (varying_sub x F hp))
  rw [card_singleton] at a
  apply a
  intro s hs t ht r hr
  obtain rfl := mem_singleton.mp hr
  exact iff_of_false (mem_filter.mp hs).2 (mem_filter.mp ht).2

theorem Valid.guarded_pow (v : Valid x F l u h) (hp : p ∈ varying x F)
    (hq : q ∈ varying x F) (ph : p ∈ h) (qu : q ∈ u) :
    missing F p ≤ 2^(#(varying x F)-2) := by
  have pn : p ≠ q := fun e ↦ disjoint_left.mp v.hu ph (e.symm ▸ qu)
  have hh : ({p,q} : Finset n) ⊆ varying x F := insert_subset_iff.mpr ⟨hp,singleton_subset_iff.mpr hq⟩
  have a := v.fixed hh (missing_sub (F:=F) (varying_sub x F hp))
  rw [card_pair pn] at a
  apply a
  intro s hs t ht r hr
  have absent : ∀ z ∈ F.filter (fun s ↦ p ∉ s), r ∉ z := by
    intro z hz rz
    obtain ⟨hz, np⟩ := mem_filter.mp hz
    simp only [mem_insert,mem_singleton] at hr
    rcases hr with rfl|rfl
    · exact np rz
    · exact np (v.dominated _ qu z hz rz ph)
  exact iff_of_false (absent s hs) (absent t ht)

theorem misses_diag (F : Finset (Finset n)) (w : Finset n) :
    misses F w = ∑ s ∈ F, #(w \ s) := by
  calc
    _ = ∑ p ∈ w, ∑ s ∈ F, if p ∉ s then 1 else (0:ℕ) := by
      simp only [misses,missing,sum_boole,Nat.cast_id]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun s _ ↦ ?_
      have e : (w.filter fun p ↦ p ∉ s) = w \ s := by ext; simp
      simp only [sum_boole,Nat.cast_id,e]

theorem misses_proper (hw : w ⊆ x) (ht : x ∈ F) :
    misses F w = ∑ s ∈ F.erase x, #(w \ s) := by
  rw [misses_diag, ←sum_erase_add _ _ ht, sdiff_eq_empty_iff_subset.mpr hw, card_empty, add_zero]

theorem misses_min (hw : w ⊆ varying x F) : #w ≤ misses F w := by
  calc
    _ = ∑ _ ∈ w, 1 := by simp
    _ ≤ _ := by
      apply sum_le_sum
      intro p hp
      obtain ⟨s,hs,ps⟩ := (mem_filter.mp (mem_sdiff.mp (hw hp)).1).2
      exact card_pos.mpr ⟨s,mem_filter.mpr ⟨hs,ps⟩⟩

theorem Valid.misses_min_pow (v : Valid x F l u h) (hw : w ⊆ varying x F) :
    #(F.erase x) - 2^(#(varying x F)-#w) ≤ misses F w := by
  have hb := v.fixed hw (filter_subset (fun s ↦ w ⊆ s) (F.erase x))
    (fun _ hs _ ht _ hp ↦ iff_of_true ((mem_filter.mp hs).2 hp) ((mem_filter.mp ht).2 hp))
  rw [misses_proper (hw.trans (varying_sub x F)) v.top]
  have hc : #(F.erase x) ≤ #((F.erase x).filter fun s ↦ w ⊆ s) +
      ∑ s ∈ F.erase x, #(w \ s) := by
    calc
      _ = ∑ _ ∈ F.erase x, 1 := by simp
      _ ≤ ∑ s ∈ F.erase x, ((if w ⊆ s then 1 else 0)+#(w \ s)) := by
        refine sum_le_sum fun s _ ↦ ?_
        split
        · omega
        · next hn => simpa using card_pos.mpr (sdiff_nonempty.mpr hn)
      _ = _ := by simp [sum_add_distrib]
  omega

theorem misses_first (hw : w ⊆ varying x F) :
    misses F w ≤ #w*(#(F.erase x)-1) := by
  rw [←smul_eq_mul, ←sum_const]
  exact sum_le_sum fun p hp ↦ Nat.le_sub_one_of_lt (missing_lt (hw hp))

theorem Valid.misses_pow (v : Valid x F l u h) (hw : w ⊆ varying x F) :
    misses F w ≤ #w * 2^(#(varying x F)-1) := by
  rw [←smul_eq_mul, ←sum_const]
  exact sum_le_sum fun _ hp ↦ v.missing_pow (hw hp)

theorem Valid.misses_guarded (v : Valid x F l u h) (hw : w ⊆ varying x F)
    (ph : p ∈ h) (pw : p ∈ w) (qu : q ∈ u) (hq : q ∈ varying x F) :
    misses F w ≤ (#w-1) * 2^(#(varying x F)-1) + 2^(#(varying x F)-2) := by
  unfold misses
  rw [←sum_erase_add _ _ pw, ←card_erase_of_mem pw]
  exact Nat.add_le_add (v.misses_pow ((erase_subset _ _).trans hw)) (v.guarded_pow (hw pw) hq ph qu)

theorem Valid.misses_collective (v : Valid x F l u h) (hw : w ⊆ varying x F)
    (hn : (F.erase x).Nonempty) (hr : (roots x F).Nonempty) :
    misses F w ≤ (#w-1)*(#(F.erase x)-1) + 2^(#(varying x F)-#w) := by
  let m := x \ roots x F
  have hm : m ∈ F.erase x := v.greatest_proper hn hr
  have wm : w ⊆ m := fun _ hp ↦
    mem_sdiff.mpr ⟨varying_sub x F (hw hp), (mem_sdiff.mp (hw hp)).2⟩
  let A := (F.erase x).erase m
  let P := fun s : Finset n ↦ Disjoint w s
  have hc : #(A.filter P) ≤ 2^(#(varying x F)-#w) :=
    v.fixed hw ((filter_subset P A).trans (erase_subset _ _))
      (fun _ hs _ ht _ hp ↦ iff_of_false (disjoint_left.mp (mem_filter.mp hs).2 hp)
        (disjoint_left.mp (mem_filter.mp ht).2 hp))
  have ca : #A = #(F.erase x)-1 := card_erase_of_mem hm
  rw [misses_proper (hw.trans (varying_sub x F)) v.top, ←sum_erase_add _ _ hm,
    sdiff_eq_empty_iff_subset.mpr wm, card_empty, add_zero]
  calc
    _ ≤ ∑ s ∈ A, ((#w-1) + if P s then 1 else 0) := by
      refine sum_le_sum fun s _ ↦ ?_
      split
      · have hh : #(w \ s) ≤ #w := card_le_card sdiff_subset
        omega
      · next hn =>
        have hh : #(w \ s) < #w := by
          refine card_lt_card ⟨sdiff_subset, fun h ↦ hn ?_⟩
          exact disjoint_left.mpr fun _ hp ↦ (mem_sdiff.mp (h hp)).2
        omega
    _ = (#w-1)*(#(F.erase x)-1) + #(A.filter P) := by
      rw [sum_add_distrib, sum_const, smul_eq_mul, ca, mul_comm, ←sum_filter]
      simp
    _ ≤ _ := Nat.add_le_add_left hc _

end
end FranklFiber
