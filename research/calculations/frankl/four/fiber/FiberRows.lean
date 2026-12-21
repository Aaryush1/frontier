import fiber.ScoreDef

/-! # Toggle identities and the largest proper trace -/
namespace FranklFiber
open Finset UnionClosed FranklTransversal
open scoped Classical
noncomputable section

variable {n : Type*} [DecidableEq n]
variable {x l u h s : Finset n} {F : Finset (Finset n)} {p : n}

def missing (F : Finset (Finset n)) (p : n) : ℕ := #(F.filter fun s ↦ p ∉ s)

def varying (x : Finset n) (F : Finset (Finset n)) := losses x F \ roots x F

def heavy (x l u : Finset n) := x \ (l ∪ u)

def misses (F : Finset (Finset n)) (v : Finset n) : ℕ := ∑ p ∈ v, missing F p

theorem miss_toggle (F : Finset (Finset n)) (p : n) :
    (missing F p : ℚ) = deficit F p + toggles F p := by
  have h := card_filter_add_card_filter_not (s:=F.filter fun s ↦ p ∉ s)
    (fun s ↦ insert p s ∈ F)
  rw [filter_filter, filter_filter, add_comm] at h
  have he : F.filter (Unavailable F p) =
      F.filter (fun s ↦ p ∉ s ∧ insert p s ∉ F) := by ext; simp [Unavailable]
  unfold missing deficit toggles
  rw [he]
  exact_mod_cast h.symm

theorem has_toggle (F : Finset (Finset n)) (p : n) :
    (#(F.filter fun s ↦ p ∈ s) : ℚ) = locks F p + toggles F p := by
  have h := card_filter_add_card_filter_not (s:=F.filter fun s ↦ p ∈ s)
    (fun s ↦ s.erase p ∈ F)
  rw [filter_filter, filter_filter, add_comm] at h
  have he : #(F.filter fun s ↦ p ∈ s ∧ s.erase p ∈ F) =
      #(F.filter fun s ↦ p ∉ s ∧ insert p s ∈ F) := by
    refine card_nbij' (·.erase p) (insert p) ?_ ?_ ?_ ?_
    · intro s hs
      obtain ⟨hs, hp, he⟩ := mem_filter.mp hs
      exact mem_filter.mpr ⟨he, notMem_erase _ _, by rw [insert_erase hp]; exact hs⟩
    · intro s hs
      obtain ⟨hs, hp, he⟩ := mem_filter.mp hs
      exact mem_filter.mpr ⟨he, mem_insert_self _ _, by rw [erase_insert hp]; exact hs⟩
    · intro s hs
      exact insert_erase (mem_filter.mp hs).2.1
    · intro s hs
      exact erase_insert (mem_filter.mp hs).2.1
  rw [he] at h
  have eq : F.filter (Locked F p) =
      F.filter (fun s ↦ p ∈ s ∧ s.erase p ∉ F) := by ext; simp [Locked]
  unfold locks toggles
  rw [eq]
  exact_mod_cast h.symm

theorem deficit_sub_locks (F : Finset (Finset n)) (p : n) :
    deficit F p - locks F p = 2*(missing F p : ℚ) - #F := by
  have h : (#(F.filter fun s ↦ p ∈ s) : ℚ) + missing F p = #F := by
    unfold missing
    exact_mod_cast card_filter_add_card_filter_not (s:=F) (p ∈ ·)
  rw [has_toggle, miss_toggle] at h
  rw [miss_toggle]
  linarith

theorem roots_sub (x : Finset n) (F : Finset (Finset n)) : roots x F ⊆ x :=
  filter_subset _ _

theorem losses_sub (x : Finset n) (F : Finset (Finset n)) : losses x F ⊆ x :=
  filter_subset _ _

theorem varying_sub (x : Finset n) (F : Finset (Finset n)) : varying x F ⊆ x :=
  (sdiff_subset).trans (losses_sub x F)

theorem proper_root (hp : p ∈ roots x F) (hs : s ∈ F.erase x) : p ∉ s :=
  (mem_filter.mp hp).2 s (mem_erase.mp hs).2 (mem_erase.mp hs).1

theorem proper_lost (hp : p ∈ x) (hs : s ∈ F) (hn : p ∉ s) : p ∈ losses x F :=
  mem_filter.mpr ⟨hp, s, hs, hn⟩

theorem roots_losses (hn : (F.erase x).Nonempty) : roots x F ⊆ losses x F := by
  intro p hp
  obtain ⟨s, hs⟩ := hn
  exact proper_lost (roots_sub x F hp) (mem_erase.mp hs).2 (proper_root hp hs)

theorem roots_missing (hp : p ∈ roots x F) : missing F p = #(F.erase x) := by
  unfold missing
  congr 1
  ext s
  rw [mem_filter, mem_erase]
  exact ⟨fun ⟨a,b⟩ ↦ ⟨fun e ↦ b (e.symm ▸ roots_sub x F hp), a⟩,
    fun ⟨b,a⟩ ↦ ⟨a, (mem_filter.mp hp).2 s a b⟩⟩

theorem roots_toggles (hp : p ∈ roots x F) (ht : x ∈ F) :
    toggles F p = top x F p := by
  let M := F.filter fun s ↦ p ∉ s ∧ insert p s ∈ F
  have hh : ∀ s ∈ M, s = x.erase p := by
    intro s hs
    obtain ⟨_, ps, m⟩ := mem_filter.mp hs
    have h : insert p s = x := by
      by_contra hn
      exact (mem_filter.mp hp).2 _ m hn (mem_insert_self _ _)
    rw [←h, erase_insert ps]
  change (#M : ℚ) = _
  unfold top
  split
  next hm =>
    have e : M = {x.erase p} := by
      ext s
      rw [mem_singleton]
      refine ⟨hh s, ?_⟩
      rintro rfl
      exact mem_filter.mpr ⟨hm, notMem_erase _ _, by rw [insert_erase (roots_sub x F hp)]; exact ht⟩
    simp [e]
  next hm =>
    have e : M = ∅ := eq_empty_of_forall_notMem fun s hs ↦
      hm ((hh s hs) ▸ (mem_filter.mp hs).1)
    simp [e]

theorem Valid.toggles_light (v : Valid x F l u h) (hp : p ∈ l) (hr : p ∉ roots x F) :
    toggles F p = missing F p := by
  have he : (F.filter fun s ↦ p ∉ s ∧ insert p s ∈ F) = (F.filter fun s ↦ p ∉ s) := by
    ext s
    simp only [mem_filter]
    exact ⟨fun hs ↦ ⟨hs.1,hs.2.1⟩, fun hs ↦ ⟨hs.1,hs.2,v.free p hp hr s hs.1⟩⟩
  unfold toggles missing
  rw [he]

theorem Valid.greatest_proper (v : Valid x F l u h) (hn : (F.erase x).Nonempty)
    (hr : (roots x F).Nonempty) : x \ roots x F ∈ F.erase x := by
  obtain ⟨r, rh⟩ := hr
  obtain ⟨w, hw, great⟩ := exists_max_image (F.erase x) card hn
  have maxw : ∀ s ∈ F.erase x, s ⊆ w := by
    intro s hs
    have hu : w ∪ s ∈ F.erase x := by
      refine mem_erase.mpr ⟨?_, v.uc _ (mem_erase.mp hw).2 _ (mem_erase.mp hs).2⟩
      intro hws
      have e : r ∈ w ∪ s := hws.symm ▸ roots_sub x F rh
      exact (mem_union.mp e).elim (proper_root rh hw) (proper_root rh hs)
    have e := eq_of_subset_of_card_le (subset_union_left (s₂:=s) (s₁:=w)) (great _ hu)
    exact union_eq_left.mp e.symm
  have e : x \ roots x F = w := by
    ext p
    rw [mem_sdiff]
    refine ⟨fun hp ↦ ?_, fun hp ↦ ⟨v.sub _ (mem_erase.mp hw).2 hp,fun h ↦ proper_root h hw hp⟩⟩
    by_contra h
    exact hp.2 (mem_filter.mpr ⟨hp.1,fun s hs ne ps ↦ h (maxw s (mem_erase.mpr ⟨ne,hs⟩) ps)⟩)
  rw [e]
  exact hw

theorem Valid.top_iff (v : Valid x F l u h) (hn : (F.erase x).Nonempty)
    (hr : (roots x F).Nonempty) (hp : p ∈ x) :
    x.erase p ∈ F ↔ #(roots x F) = 1 ∧ p ∈ roots x F := by
  have eq : x.erase p ∈ F ↔ roots x F = {p} := by
    constructor
    · intro he
      have hs : x.erase p ∈ F.erase x := mem_erase.mpr
        ⟨fun e ↦ notMem_erase p x (e.symm ▸ hp),he⟩
      have sub : roots x F ⊆ {p} := by
        intro q hq
        rw [mem_singleton]
        by_contra e
        exact proper_root hq hs (mem_erase.mpr ⟨e, roots_sub x F hq⟩)
      exact eq_of_subset_of_card_le sub (by simpa using card_pos.mpr hr)
    · intro e
      have he := (mem_erase.mp (v.greatest_proper hn hr)).2
      simpa [e, sdiff_singleton_eq_erase] using he
  rw [eq]
  constructor
  · intro e
    simp [e]
  · rintro ⟨hc,hm⟩
    exact (eq_of_subset_of_card_le (singleton_subset_iff.mpr hm) (by simp [hc])).symm
end
end FranklFiber
