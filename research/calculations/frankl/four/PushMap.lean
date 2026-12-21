import MarkedStar

/-!
# Relabeling a selected star

A map injective on the selected ground set suffices. In particular,
there is no restriction on the number of points outside this star.
-/
namespace FranklFour.High
open Finset
noncomputable section
open scoped Classical
variable {n m : Type*} [DecidableEq n] [DecidableEq m]
    {S : Finset (Finset n)} {J U x y T Q : Finset n} {d : n → Option n}
    {f : n → m}

omit [DecidableEq n] in
lemma img_member (hf : Set.InjOn f ↑J) (xs : x ⊆ J)
    {u : n} (uj : u ∈ J) : f u ∈ x.image f ↔ u ∈ x := by
  constructor
  · intro z
    obtain ⟨v,hv,e⟩ := mem_image.mp z
    exact hf (xs hv) uj e ▸ hv
  exact fun h ↦ mem_image_of_mem f h

lemma img_diff (hf : Set.InjOn f ↑J) (xs : x ⊆ J) (ys : y ⊆ J) :
    (x \ y).image f = x.image f \ y.image f := by
  ext a
  constructor
  · intro h
    obtain ⟨u,hu,rfl⟩ := mem_image.mp h
    obtain ⟨hx,hy⟩ := mem_sdiff.mp hu
    exact mem_sdiff.mpr ⟨mem_image_of_mem f hx,fun z ↦ hy ((img_member hf ys (xs hx)).mp z)⟩
  intro h
  obtain ⟨hx,hy⟩ := mem_sdiff.mp h
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
  exact mem_image_of_mem f (mem_sdiff.mpr ⟨hu,fun z ↦ hy (mem_image_of_mem f z)⟩)

omit [DecidableEq n] in
lemma img_card (hf : Set.InjOn f ↑J) (xs : x ⊆ J) :
    (x.image f).card = x.card :=
  card_image_of_injOn (hf.mono (show (↑x : Set n) ⊆ ↑J from fun _ h ↦ xs h))

lemma img_meet (hf : Set.InjOn f ↑J) (xs : x ⊆ J) (ys : y ⊆ J) :
    (x.image f ∩ y.image f).card = (x ∩ y).card := by
  have sub : (↑x : Set n) ∪ ↑y ⊆ ↑J := Set.union_subset
    (fun _ z ↦ xs z) (fun _ z ↦ ys z)
  rw [← image_inter_of_injOn _ _ (hf.mono sub)]
  exact img_card hf (inter_subset_left.trans xs)

omit [DecidableEq n] in
lemma img_sets (hf : Set.InjOn f ↑J) (hs : ∀ e ∈ S, e ⊆ J) :
    Set.InjOn (fun e : Finset n ↦ e.image f) (↑S : Set (Finset n)) := by
  intro e he r hr eq
  exact Subset.antisymm
    ((image_subset_image_iff_of_injOn hf (hs e he) (hs r hr)).mp (le_of_eq eq))
    ((image_subset_image_iff_of_injOn hf (hs r hr) (hs e he)).mp (le_of_eq eq.symm))

lemma img_ground (f : n → m) (S : Finset (Finset n)) :
    ground (S.image (fun e ↦ e.image f)) = (ground S).image f := by
  ext a
  constructor
  · intro h
    obtain ⟨e,he,m⟩ := mem_biUnion.mp h
    obtain ⟨s,hs,rfl⟩ := mem_image.mp he
    obtain ⟨b,hb,rfl⟩ := mem_image.mp m
    exact mem_image_of_mem f (in_ground hs hb)
  intro h
  obtain ⟨b,hb,rfl⟩ := mem_image.mp h
  obtain ⟨e,he,m⟩ := mem_biUnion.mp hb
  exact mem_biUnion.mpr ⟨e.image f,mem_image_of_mem _ he,mem_image_of_mem _ m⟩

/-- Send a mark to the relabeled point. -/
def pushMark [Nonempty n] (f : n → m) (J : Finset n) (d : n → Option n)
    (x : m) : Option m :=
  (d (Function.invFunOn f J x)).map f

omit [DecidableEq n] [DecidableEq m] in
lemma push_eq [Nonempty n] (hf : Set.InjOn f ↑J) {u : n} (hu : u ∈ J) :
    pushMark f J d (f u) = (d u).map f := by
  unfold pushMark
  rw [hf.leftInvOn_invFunOn hu]

lemma marked_image [Nonempty n] (hf : Set.InjOn f ↑(ground S))
    (hu : U ⊆ ground S) (rule : Marked S U d) :
    Marked (S.image (fun e ↦ e.image f)) (U.image f) (pushMark f (ground S) d) := by
  intro x hx0 e he0 xe
  obtain ⟨u,hx,rfl⟩ := mem_image.mp hx0
  obtain ⟨s,he,rfl⟩ := mem_image.mp he0
  have us := (img_member hf (in_ground he) (hu hx)).mp xe
  obtain ⟨a,b,c⟩ := rule u hx s he us
  refine ⟨(img_card hf (in_ground he)).trans a, (img_meet hf (in_ground he) hu).trans b,?_⟩
  intro z hz
  rw [push_eq hf (hu hx)] at hz
  cases h : d u with
  | none => simp [h] at hz
  | some w =>
    have eq : f w = z := by simpa [h] using hz
    obtain ⟨ws,ne⟩ := c w h
    subst z
    exact ⟨mem_image_of_mem f ws,fun heq ↦ ne (hf (in_ground he ws) (hu hx) heq)⟩

lemma eligible_image [Nonempty n] (hf : Set.InjOn f ↑(ground S))
    (hu : U ⊆ ground S) (el : Eligible S U d x) :
    Eligible (S.image (fun e ↦ e.image f)) (U.image f) (pushMark f (ground S) d)
      (x.image f) := by
  refine ⟨by rw [img_ground]; exact image_mono f el.1,?_,?_⟩
  · intro s hs sub
    obtain ⟨e,he,rfl⟩ := mem_image.mp hs
    exact el.2.1 _ he ((image_subset_image_iff_of_injOn hf (in_ground he) el.1).mp sub)
  intro u uh ux
  obtain ⟨i,hi,rfl⟩ := mem_image.mp uh
  obtain ⟨z,hz,eq⟩ := el.2.2 _ hi ((img_member hf el.1 (hu hi)).mp ux)
  exact ⟨f z,mem_image_of_mem _ hz,by rw [push_eq hf (hu hi),eq]; rfl⟩

end
end FranklFour.High
