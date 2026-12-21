import MarkedStar

/-!
# Routing a heavy point's charge

For a missing and unavailable pivot every selected support can be used.
A minimal extension inside the union receives the corresponding weight.
Paying the weight to all eligible minimal extensions avoids choosing one.
-/
namespace FranklFour.High
open Finset UnionClosed FranklGraph FranklTransversal
noncomputable section
open scoped Classical
variable {n : Type*} [DecidableEq n]
    {A G S : Finset (Finset n)} {P s t B R : Finset n} {h : n → n} {p : n}
    {W : Finset n → Finset n → ℚ} {U : Finset n} {d : n → Option n}

def payAt (S : Finset (Finset n)) (W : Finset n → Finset n → ℚ) (p : n)
    (s t : Finset n) : ℚ :=
  ∑ e ∈ S.filter (fun e ↦ t \ insert p s ⊆ e), W (s ∩ ground S) e

lemma per_input (cfg : Setup A G P h) (pet : Petals G p S)
    (tab : Prices S (ground S \ P) (flag p h) W)
    (hs : s ∈ A) (un : Unavailable A p s) :
    1 ≤ ∑ t ∈ A.filter (Extends A s p), payAt S W p s t := by
  conv => lhs; rw [← tab.pay _ (star_eligible cfg pet hs un)]
  simp only [payAt,sum_filter (s := S)]
  rw [sum_comm (s := A.filter (Extends A s p))]
  refine sum_le_sum ?_
  intro e he
  obtain ⟨v,hv,ex,vt⟩ := extension_exists un
    (cfg.uc _ hs _ (chosen cfg pet he)) subset_union_left (mem_union_right _ (mem_insert_self _ _))
  have sub : v \ insert p s ⊆ e := by
    intro x hx
    obtain ⟨q,r⟩ := mem_sdiff.mp hx
    have xe := (mem_union.mp (vt q)).resolve_left (fun a ↦ r (mem_insert_of_mem a))
    exact (mem_insert.mp xe).resolve_left (fun a ↦ r (mem_insert.mpr (Or.inl a)))
  apply le_trans (le_of_eq (if_pos sub : (if v \ insert p s ⊆ e then
    W (s ∩ ground S) e else 0) = _).symm)
  refine single_le_sum (f := fun u ↦ if u \ insert p s ⊆ e then
      W (s ∩ ground S) e else 0) ?_ (mem_filter.mpr ⟨hv,ex⟩)
  intro u _
  split
  · exact tab.nonneg _ _ he
  exact le_rfl

lemma price_limit (tab : Prices S U d W) (A : Finset (Finset n)) (p : n) (t : Finset n) :
    (∑ s ∈ Inputs A p t, payAt S W p s t) ≤ ((Inputs A p t).card : ℚ) := by
  calc
    _ ≤ ∑ _s ∈ Inputs A p t, (1 : ℚ) := by
      refine sum_le_sum ?_
      intro s _
      exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        (fun e he _ ↦ tab.nonneg (s ∩ ground S) e he)).trans (tab.total _)
    _ = _ := by simp

def cut (t : Finset n) (p : n) (s : Finset n) := t \ insert p s

lemma cut_erase (ms : s ∈ Inputs A p t) :
    t.erase p \ cut t p s = s := by
  obtain ⟨_,un,st,_⟩ := mem_filter.mp ms
  ext x
  rw [mem_sdiff,mem_erase,cut,mem_sdiff,mem_insert]
  constructor
  · rintro ⟨⟨xp,xt⟩,a⟩
    by_contra no
    exact a ⟨xt,not_or.mpr ⟨xp,no⟩⟩
  intro xs
  exact ⟨⟨fun eq ↦ un.1 (eq ▸ xs),st xs⟩,fun e ↦ e.2 (Or.inr xs)⟩

lemma cut_inj (A : Finset (Finset n)) (p : n) (t : Finset n) :
    Set.InjOn (cut t p) ↑(Inputs A p t) := by
  intro s hs v hv eq
  exact (cut_erase hs).symm.trans ((congrArg (t.erase p \ ·) eq).trans (cut_erase hv))

lemma cut_sets (uc : IsUnionClosed A) (ht : t ∈ A)
    (mp : p ∈ senders A t B) (ms : s ∈ Inputs A p t) :
    (cut t p s).Nonempty ∧ cut t p s ⊆ B.erase p ∧
      (senders A t B).erase p ⊆ cut t p s := by
  have ext := (mem_filter.mp ms).2
  refine ⟨extension_extra ht ext,?_,?_⟩
  · intro q hq
    obtain ⟨qt,no⟩ := mem_sdiff.mp hq
    rw [← (sender_block mp).1]
    exact mem_erase.mpr ⟨fun eq ↦ no (mem_insert.mpr (Or.inl eq)),
      mem_biUnion.mpr ⟨s,ms,mem_sdiff.mpr ⟨qt,fun z ↦ no (mem_insert_of_mem z)⟩⟩⟩
  intro q hq
  obtain ⟨ne,hz⟩ := mem_erase.mp hq
  have qt : q ∈ t :=
    lost_subset (show q ∈ Lost A t p by rw [(sender_block mp).1]; exact (sender_block hz).2.1)
  exact mem_sdiff.mpr ⟨qt,fun qv ↦ others_missed uc mp ms hz ((mem_insert.mp qv).resolve_left ne)⟩

lemma eligible_cover (tab : Prices S U d W) (p : n) (t s : Finset n) :
    0 ≤ payAt S W p s t := by
  exact sum_nonneg fun e he ↦ tab.nonneg _ _ (mem_filter.mp he).1

lemma paid_ground (sp : payAt S W p s t ≠ 0) : cut t p s ⊆ ground S := by
  obtain ⟨e,he,_⟩ := exists_ne_zero_of_sum_ne_zero sp
  obtain ⟨m,sub⟩ := mem_filter.mp he
  exact sub.trans (in_ground m)

lemma trace_cut (pet : Petals G p S) (ms : s ∈ Inputs A p t) :
    s ∩ ground S = (t ∩ ground S) \ cut t p s := by
  have no : p ∉ ground S := by
    intro h
    obtain ⟨e,he,pe⟩ := mem_biUnion.mp h
    exact (pet.support e he).1 pe
  obtain ⟨_,_,sub,_⟩ := mem_filter.mp ms
  ext q
  rw [mem_inter,mem_sdiff,mem_inter,cut,mem_sdiff,mem_insert]
  constructor
  · rintro ⟨qs,qg⟩
    exact ⟨⟨sub qs,qg⟩,fun e ↦ e.2 (Or.inr qs)⟩
  rintro ⟨⟨qt,qg⟩,a⟩
  refine ⟨?_,qg⟩
  by_contra ns
  exact a ⟨qt,not_or.mpr ⟨fun eq ↦ no (eq ▸ qg),ns⟩⟩

end
end FranklFour.High
