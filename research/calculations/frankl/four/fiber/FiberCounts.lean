import fiber.FiberNumbers
import fiber.FiberBounds

/-! # The integer certificate applied to counts of light, heavy and subordinate points -/
namespace FranklFiber
open Finset
open scoped Classical
noncomputable section

variable {n : Type*} [DecidableEq n]
variable {x l u h w y : Finset n} {F : Finset (Finset n)} {p : n}

def counts (x : Finset n) (F : Finset (Finset n)) (l u h : Finset n) : Counts :=
  let H := heavy x l u
  let R := roots x F
  let Q := varying x F
  ⟨#l, #H, #u, #h, #(l ∩ R), #(H ∩ R), #(u ∩ R), #(l ∩ Q), #(H ∩ Q), #(u ∩ Q), #(F.erase x)⟩

theorem mem_heavy : p ∈ heavy x l u ↔ p ∈ x ∧ p ∉ l ∧ p ∉ u := by
  simp [heavy]

theorem heavy_subset (x l u : Finset n) : heavy x l u ⊆ x := sdiff_subset

theorem Valid.h_heavy (v : Valid x F l u h) : h ⊆ heavy x l u := fun _ hp ↦
  mem_heavy.mpr ⟨v.guard hp, disjoint_left.mp v.hl hp, disjoint_left.mp v.hu hp⟩

theorem Valid.split_inter (v : Valid x F l u h) (hw : w ⊆ x)
    {M : Type*} [AddCommMonoid M] (f : n → M) :
    ∑ p ∈ w, f p = (∑ p ∈ l ∩ w, f p) + (∑ p ∈ heavy x l u ∩ w, f p) +
      ∑ p ∈ u ∩ w, f p := by
  have d : Disjoint (l ∩ w) (heavy x l u ∩ w) := by
    refine disjoint_left.mpr fun _ a b ↦ ?_
    exact (mem_heavy.mp (mem_inter.mp b).1).2.1 (mem_inter.mp a).1
  have e : Disjoint (l ∩ w ∪ heavy x l u ∩ w) (u ∩ w) := by
    refine disjoint_left.mpr fun _ a b ↦ ?_
    rcases mem_union.mp a with a|a
    · exact disjoint_left.mp v.ul (mem_inter.mp b).1 (mem_inter.mp a).1
    · exact (mem_heavy.mp (mem_inter.mp a).1).2.2 (mem_inter.mp b).1
  have eq : l ∩ w ∪ heavy x l u ∩ w ∪ u ∩ w = w := by
    ext p
    simp only [mem_union,mem_inter,mem_heavy]
    by_cases pw : p ∈ w
    · have := hw pw
      tauto
    · simp [pw]
  rw [←sum_union d, ←sum_union e, eq]

theorem Valid.split_x (v : Valid x F l u h) {M : Type*} [AddCommMonoid M] (f : n → M) :
    ∑ p ∈ x, f p = (∑ p ∈ l, f p) + (∑ p ∈ heavy x l u, f p) + ∑ p ∈ u, f p := by
  simpa only [inter_eq_left.mpr v.lights, inter_eq_left.mpr v.subordinate,
    inter_eq_left.mpr (heavy_subset x l u)] using v.split_inter (Subset.rfl (s:=x)) f

theorem split_RQ (hn : (F.erase x).Nonempty) (w : Finset n)
    {M : Type*} [AddCommMonoid M] (f : n → M) :
    ∑ p ∈ w ∩ losses x F, f p =
      (∑ p ∈ w ∩ roots x F, f p) + ∑ p ∈ w ∩ varying x F, f p := by
  have d : Disjoint (w ∩ roots x F) (w ∩ varying x F) := by
    refine disjoint_left.mpr fun _ a b ↦ ?_
    exact (mem_sdiff.mp (mem_inter.mp b).2).2 (mem_inter.mp a).2
  have e : w ∩ roots x F ∪ w ∩ varying x F = w ∩ losses x F := by
    ext p
    simp only [mem_union,mem_inter,varying,mem_sdiff]
    have : p ∈ roots x F → p ∈ losses x F := fun hp ↦ roots_losses hn hp
    tauto
  rw [←sum_union d, e]

theorem card_RQ (hn : (F.erase x).Nonempty) (w : Finset n) :
    #(w ∩ losses x F) = #(w ∩ roots x F) + #(w ∩ varying x F) := by
  simpa using split_RQ hn w (fun _ ↦ (1:ℕ))

theorem Valid.rootCount (v : Valid x F l u h) :
    (counts x F l u h).a = #(roots x F) := by
  simpa [counts, Counts.a] using (v.split_inter (roots_sub x F) (fun _ ↦ (1:ℕ))).symm

theorem Valid.varCount (v : Valid x F l u h) :
    (counts x F l u h).d = #(varying x F) := by
  simpa [counts, Counts.d] using (v.split_inter (varying_sub x F) (fun _ ↦ (1:ℕ))).symm

theorem Valid.lossCount (v : Valid x F l u h) (hn : (F.erase x).Nonempty) :
    (counts x F l u h).b = #(losses x F) := by
  rw [Counts.b, v.rootCount, v.varCount, Nat.add_comm]
  exact card_sdiff_add_card_eq_card (roots_losses hn)

theorem Valid.ok (v : Valid x F l u h) (hn : (F.erase x).Nonempty) (hr : (roots x F).Nonempty) :
    (counts x F l u h).Admissible := by
  refine ⟨?_, card_pos.mpr v.has_light, v.ucard, le_min (card_le_card v.h_heavy) v.hcard,
    ?_, ?_, ?_, ?_, card_pos.mpr hn, ?_, ?_⟩
  · simpa [v.four, counts] using (v.split_x (fun _ ↦ (1:ℕ))).symm
  · exact (card_RQ hn l).symm.le.trans (card_le_card inter_subset_left)
  · exact (card_RQ hn (heavy x l u)).symm.le.trans (card_le_card inter_subset_left)
  · exact (card_RQ hn u).symm.le.trans (card_le_card inter_subset_left)
  · rw [v.rootCount]
    exact card_pos.mpr hr
  · by_cases hu : u ⊆ roots x F
    · exact Or.inl (congrArg card (inter_eq_left.mpr hu))
    right
    obtain ⟨p,pu,pn⟩ := not_subset.mp hu
    obtain ⟨s,hs,ps⟩ := (not_root_iff (v.subordinate pu)).mp pn
    have hg : h.Nonempty := by
      by_contra! he
      exact (mem_erase.mp hs).1 (v.priv he p pu s (mem_erase.mp hs).2 ps)
    obtain ⟨r,rh⟩ := hg
    refine ⟨card_pos.mpr ⟨r,rh⟩, card_lt_card ⟨inter_subset_left,?_⟩⟩
    exact fun he ↦ proper_root (mem_inter.mp (he (v.h_heavy rh))).2 hs
      (v.dominated _ pu s (mem_erase.mp hs).2 ps rh)
  · rw [v.varCount]
    exact v.rows

theorem Valid.minimum (v : Valid x F l u h) :
    (counts x F l u h).low ≤ misses F (l ∩ varying x F) := by
  refine max_le (misses_min inter_subset_right) ?_
  have hb := v.misses_min_pow (w:=l ∩ varying x F) inter_subset_right
  rw [←v.varCount, Counts.d, add_assoc] at hb
  simp only [counts,Nat.add_sub_cancel_left] at hb
  exact hb

theorem Valid.maximum (v : Valid x F l u h) (hn : (F.erase x).Nonempty)
    (hr : (roots x F).Nonempty) :
    misses F (heavy x l u ∩ varying x F) ≤ (counts x F l u h).high := by
  let H := heavy x l u
  let Q := varying x F
  let R := roots x F
  have hf := v.misses_pow (w:=H ∩ Q) inter_subset_right
  have hc := v.misses_collective (w:=H ∩ Q) inter_subset_right hn hr
  have e : #(varying x F)-#(H ∩ Q) = #(l ∩ Q) + #(u ∩ Q) := by
    rw [←v.varCount, Counts.d]
    change #(l ∩ Q) + #(H ∩ Q) + #(u ∩ Q) - #(H ∩ Q) = _
    omega
  rw [e] at hc
  rw [Counts.high, v.varCount]
  refine le_min (misses_first inter_subset_right) (le_min hf (le_min hc ?_))
  split
  next hc' =>
    obtain ⟨hg,ht,hu⟩ := hc'
    obtain ⟨p,ph⟩ := card_pos.mp (show 0 < #h from hg)
    obtain ⟨q,hq⟩ := card_pos.mp (show 0 < #(u ∩ Q) from hu)
    have hp : p ∈ H ∩ Q := by
      have he : H ∩ losses x F = H :=
        eq_of_subset_of_card_le inter_subset_left (by rw [card_RQ hn]; exact ht.symm.le)
      have hl : p ∈ H ∩ losses x F := he.symm ▸ v.h_heavy ph
      obtain ⟨qu,qv⟩ := mem_inter.mp hq
      obtain ⟨s,hs,sq⟩ := (not_root_iff (v.subordinate qu)).mp (mem_sdiff.mp qv).2
      exact mem_inter.mpr ⟨v.h_heavy ph, mem_sdiff.mpr ⟨(mem_inter.mp hl).2,
        fun r ↦ proper_root r hs (v.dominated q qu s (mem_erase.mp hs).2 sq ph)⟩⟩
    exact v.misses_guarded inter_subset_right ph hp (mem_inter.mp hq).1 (mem_inter.mp hq).2
  next => exact hf

end
end FranklFiber
