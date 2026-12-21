import HeavyOrder
import study.Prices

/-!
# From a selected family of supports to a marked configuration

The marks remember exactly which coordinates are subordinate. The
special value none denotes domination by the heavy pivot.
-/
namespace FranklFour.High
open Finset UnionClosed FranklGraph FranklTransversal
noncomputable section
open scoped Classical
variable {n : Type*} [DecidableEq n] {A G S : Finset (Finset n)}
    {P s t e B : Finset n} {h : n → n} {p q : n}

def flag (p : n) (h : n → n) (q : n) : Option n :=
  if h q = p then none else some (h q)

lemma in_ground (he : e ∈ S) : e ⊆ ground S :=
  fun _ m ↦ mem_biUnion.mpr ⟨e,he,m⟩

lemma chosen (cfg : Setup A G P h) (pet : Petals G p S) (he : e ∈ S) :
    insert p e ∈ A :=
  cfg.gen.1 (pet.support _ he).2

lemma active (cfg : Setup A G P h) (pet : Petals G p S) :
    ground S ⊆ Active A := by
  intro q hq
  obtain ⟨e,he,qe⟩ := mem_biUnion.mp hq
  exact mem_biUnion.mpr ⟨_,chosen cfg pet he,mem_insert_of_mem qe⟩

lemma star_marked (cfg : Setup A G P h) (pet : Petals G p S) :
    Marked S (ground S \ P) (flag p h) := by
  intro u hu e he ue
  obtain ⟨ua,np⟩ := mem_sdiff.mp hu
  have act := active cfg pet ua
  have sp := chosen cfg pet he
  have pe := (pet.support _ he).1
  have tri := cfg.triple _ sp ⟨p,mem_insert_self _ _⟩
  have cnt := card_sdiff_add_card_inter (insert p e) P
  rw [card_insert_of_notMem pe] at cnt
  have ge := card_le_card (show e ∩ (ground S \ P) ⊆ insert p e \ P by
    intro x hx
    obtain ⟨xe,xg⟩ := mem_inter.mp hx
    exact mem_sdiff.mpr ⟨mem_insert_of_mem xe,(mem_sdiff.mp xg).2⟩)
  have lo : 0 < (e ∩ (ground S \ P)).card := card_pos.mpr ⟨u,mem_inter.mpr ⟨ue,hu⟩⟩
  have hi := (pet.size _ he).2
  refine ⟨by omega,by omega,?_⟩
  intro z hz
  have hm := cfg.dom _ act
  have m := hm.2 _ sp (mem_insert_of_mem ue)
  unfold flag at hz
  split at hz
  · contradiction
  next hn =>
    have eq := Option.some.inj hz
    subst z
    exact ⟨(mem_insert.mp m).resolve_left hn,fun hq ↦ np (hq ▸ hm.1)⟩

lemma star_eligible (cfg : Setup A G P h) (pet : Petals G p S) (hs : s ∈ A)
    (un : Unavailable A p s) :
    Eligible S (ground S \ P) (flag p h) (s ∩ ground S) := by
  refine ⟨inter_subset_right,?_,?_⟩
  · intro e he es
    apply un.2
    have both := cfg.uc _ hs _ (chosen cfg pet he)
    have eq : s ∪ insert p e = insert p s := by
      apply Subset.antisymm
      · exact union_subset (subset_insert _ _)
          (insert_subset (mem_insert_self _ _)
            ((es.trans inter_subset_left).trans (subset_insert _ _)))
      · exact insert_subset (mem_union_right _ (mem_insert_self _ _)) subset_union_left
    exact eq ▸ both
  intro u hu us
  obtain ⟨ug,_⟩ := mem_sdiff.mp hu
  have dom := (cfg.dom _ (active cfg pet ug)).2
  have ms := dom _ hs (mem_inter.mp us).1
  have ne : h u ≠ p := fun eq ↦ un.1 (eq ▸ ms)
  obtain ⟨e,he,ue⟩ := mem_biUnion.mp ug
  have mg := dom _ (chosen cfg pet he) (mem_insert_of_mem ue)
  exact ⟨h u,mem_inter.mpr ⟨ms,in_ground he ((mem_insert.mp mg).resolve_left ne)⟩,
    if_neg ne⟩

/-- A subordinate inside the block dominated by the pivot is another
sender. The two coordinates imply one another within this output. -/
lemma subordinate_sender (cfg : Setup A G P h) (hp : p ∈ senders A t B)
    (hu : q ∈ B) (dom : h q = p) (ht : t ∈ A) :
    q ∈ senders A t B := by
  obtain ⟨eq,pb,ne⟩ := sender_block hp
  have qt : q ∈ t := lost_subset (show q ∈ Lost A t p by rw [eq]; exact hu)
  have act : q ∈ Active A := mem_biUnion.mpr ⟨_,ht,qt⟩
  have imp (v : Finset n) (hv : v ∈ A) (qv : q ∈ v) : p ∈ v :=
    dom ▸ (cfg.dom _ act).2 v hv qv
  obtain ⟨s,hs⟩ := ne
  obtain ⟨m,e⟩ := mem_filter.mp hs
  have miss : q ∉ s := fun qs ↦ e.1.1 (imp _ m qs)
  have no : insert q s ∉ A := by
    intro w
    have hi := imp _ w (mem_insert_self _ _)
    have same : p = q := (mem_insert.mp hi).resolve_right e.1.1
    exact e.1.2 (same.symm ▸ w)
  have ext : Extends A s q t := by
    refine ⟨⟨miss,no⟩,e.2.1,qt,?_⟩
    intro v hv sv qv vt
    exact e.2.2.2 _ hv sv (imp _ hv qv) vt
  have qi : s ∈ Inputs A q t := mem_filter.mpr ⟨m,ext⟩
  have pm : p ∈ Lost A t q :=
    mem_biUnion.mpr ⟨_,qi,mem_sdiff.mpr ⟨e.2.2.1,e.1.1⟩⟩
  have qp : q ∈ Lost A t p := by rw [eq]; exact hu
  have both := Subset.antisymm (lost_le cfg.uc qp e.2.2.1) (lost_le cfg.uc pm qt)
  exact mem_image.mpr ⟨⟨q,s⟩,mem_filter.mpr ⟨mem_sigma.mpr ⟨act,qi⟩,both.trans eq⟩,rfl⟩

end
end FranklFour.High
