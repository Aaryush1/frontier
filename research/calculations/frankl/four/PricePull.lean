import PushMap

/-! # Pulling a certified price table back from the finite model -/
namespace FranklFour.High
open Finset
noncomputable section
open scoped Classical
variable {n m : Type*} [DecidableEq n] [DecidableEq m]
    {S : Finset (Finset n)} {U y T Q : Finset n} {d : n → Option n}
    {f : n → m} {W : Finset m → Finset m → ℚ}

lemma img_load (hf : Set.InjOn f ↑(ground S)) (yg : y ⊆ ground S)
    (ty : T ⊆ y) (qt : Q ⊆ T) :
    load (S.image (fun e ↦ e.image f)) W (y.image f) (T.image f) (Q.image f) =
    load S (fun s e ↦ W (s.image f) (e.image f)) y T Q := by
  have tg := ty.trans yg
  have qg := qt.trans tg
  unfold load
  have eq : (T.image f).powerset.filter
        (fun R ↦ R.Nonempty ∧ Q.image f ⊆ R) =
      (T.powerset.filter (fun R ↦ R.Nonempty ∧ Q ⊆ R)).image (fun R ↦ R.image f) := by
    rw [powerset_image,filter_image]
    apply congrArg (Finset.image (fun R : Finset n ↦ R.image f))
    apply filter_congr
    intro R hr
    have rg := (mem_powerset.mp hr).trans tg
    exact and_congr image_nonempty (image_subset_image_iff_of_injOn hf qg rg)
  rw [eq,sum_image (img_sets hf (fun _ h ↦
    (mem_powerset.mp (mem_filter.mp h).1).trans tg))]
  refine sum_congr rfl ?_
  intro R hr
  have rg := (mem_powerset.mp (mem_filter.mp hr).1).trans tg
  have eq' : (S.image (fun e ↦ e.image f)).filter (fun e ↦ R.image f ⊆ e) =
      (S.filter (fun e ↦ R ⊆ e)).image (fun e ↦ e.image f) := by
    rw [filter_image]
    apply congrArg (Finset.image (fun e : Finset n ↦ e.image f))
    exact filter_congr fun _ he ↦ image_subset_image_iff_of_injOn hf rg (in_ground he)
  rw [eq',sum_image (img_sets hf (fun _ h ↦ in_ground (mem_filter.mp h).1))]
  rw [← img_diff hf yg rg]

lemma Prices.pull [Nonempty n] (hf : Set.InjOn f ↑(ground S))
    (ug : U ⊆ ground S)
    (tab : Prices (S.image (fun e ↦ e.image f)) (U.image f)
      (pushMark f (ground S) d) W) :
    Prices S U d (fun s e ↦ W (s.image f) (e.image f)) := by
  have si := img_sets hf (fun e he ↦ in_ground he)
  refine ⟨fun s e he ↦ tab.nonneg _ _ (mem_image_of_mem _ he),?_,?_,?_⟩
  · intro s
    have h := tab.total (s.image f)
    rw [sum_image si] at h
    exact h
  · intro s el
    have h := tab.pay _ (eligible_image hf ug el)
    rw [sum_image si] at h
    exact h
  intro y T Q yg ty tc uc qt lim imp
  have tg := ty.trans yg
  have qg := qt.trans tg
  have y' : y.image f ⊆ ground (S.image (fun e ↦ e.image f)) := by
    rw [img_ground]
    exact image_mono f yg
  have lim' (e) (he : e ∈ S.image (fun x ↦ x.image f)) (ey : e ⊆ y.image f) :
      T.image f ⊆ e := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp he
    exact image_mono f (lim x hx ((image_subset_image_iff_of_injOn hf (in_ground hx) yg).mp ey))
  have imp' (x) (hx : x ∈ T.image f ∩ U.image f)
      (e : pushMark f (ground S) d x = none) : x ∈ Q.image f := by
    obtain ⟨xt,xu⟩ := mem_inter.mp hx
    obtain ⟨z,hz,rfl⟩ := mem_image.mp xt
    rw [push_eq hf (tg hz)] at e
    have dz : d z = none := by
      cases h : d z with
      | none => rfl
      | some w => simp [h] at e
    have zu := (img_member hf ug (tg hz)).mp xu
    exact mem_image_of_mem f (imp z (mem_inter.mpr ⟨hz,zu⟩) dz)
  have h := tab.bound _ _ _ y' (image_mono f ty) ((img_card hf tg).trans_le tc)
    ((img_meet hf tg ug).trans_le uc) (image_mono f qt) lim' imp'
  rw [img_load hf yg ty qt,img_card hf tg,img_card hf qg,img_meet hf tg ug,
    img_meet hf qg ug] at h
  exact h

/-- The sole finite ingredient needed after the abstract reduction. -/
def AllConcrete : Prop :=
  ∀ (S : Finset Cell) (U : Cell) (d : Point → Option Point),
    concrete S → Marked S U d → ∃ W, Prices S U d W

theorem prices_of_concrete [Nonempty n] (cert : AllConcrete) (ug : U ⊆ ground S)
    (marks : Marked S U d)
    (relab : ∃ f : n → Point, Set.InjOn f ↑(ground S) ∧ concrete (S.image (·.image f))) :
    ∃ W, Prices S U d W := by
  obtain ⟨g,hg,model⟩ := relab
  obtain ⟨V,hV⟩ := cert _ _ _ model (marked_image hg ug marks)
  exact ⟨_,Prices.pull hg ug hV⟩

end
end FranklFour.High
