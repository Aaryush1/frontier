import FormalConjectures.Mathoverflow.«235893»


/-!
# A plane bijection preserving connected sets in only one direction

This proof adapts the recurrent-tube argument described by random1463 in
MathOverflow answer 514941, citing the preprint "Recurrent tubes and
connectedness-preserving bijections of Euclidean spaces" (DataCite lists
L. Peter, DOI 10.5281/zenodo.22346412). That post credits GPT-6 Astra
and Claude Fable 5.1. The interval-density idea goes back to Gro-Tsen.

We use the schedule of pairs of basic opens described by MrSeizy in
Open Math Agents PR 10149 (GPT-6.2 Sol). Another formalization is linked
in Mira Leung's Formal Conjectures PR 9147. This implementation uses
explicit shears, a polygonal slit chart, and a matching by rational cosets.
-/


namespace Slit
open Set

abbrev Plane := ℝ × ℝ

def ray : Set Plane := {z | 0 ≤ z.1 ∧ z.2 = 0}

def radius (z : Plane) : ℝ := max (-z.1) 0 + |z.2|

def gate (t : ℝ) : Set Plane := {z | z.1 ∈ Icc (-1) 1 ∧ z.2 = t}

def strip (t : ℝ) : Set Plane := {z | z.1 ∈ Icc (-1) 1 ∧ z.2 ∈ Icc 0 t}

def inside : Set Plane := {z | z.1 ∈ Ioo (-1) 1 ∧ 0 < z.2}

end Slit


namespace Slit
open Set TopologicalSpace

structure Plan where
  label : ℕ → ℕ
  want : ℕ → Set Plane
  opened : ∀ i, IsOpen (want i)
  visit : ∀ (r k : ℕ) (U V : Set Plane) (x y : Plane), IsOpen U → IsOpen V →
    x ∈ U → y ∈ V → ∃ m ≥ k, label m = r ∧ x ∈ want (2*m) ∧ want (2*m) ⊆ U ∧
      y ∈ want (2*m+1) ∧ want (2*m+1) ⊆ V

/-- Schedule every pair of basic opens for each label arbitrarily late. -/
theorem plan_exists : Nonempty Plan := by
  let B := countableBasis Plane
  have hb : IsTopologicalBasis B := isBasis_countableBasis _
  obtain ⟨u,hu,_⟩ := hb.exists_subset_of_mem_open (mem_univ (0:Plane)) isOpen_univ
  let _ : Nonempty B := ⟨⟨u,hu⟩⟩
  let _ : Countable B := (countable_countableBasis Plane).to_subtype
  obtain ⟨f,hf⟩ := exists_surjective_nat (ℕ × B × B)
  let a (m : ℕ) := f (Nat.unpair m).2
  let w (i : ℕ) := if i % 2 = 0 then (a (i/2)).2.1.val else (a (i/2)).2.2.val
  refine ⟨⟨fun m => (a m).1, w, ?_, ?_⟩⟩
  · intro i
    unfold w
    split
    · exact hb.isOpen (a _).2.1.property
    · exact hb.isOpen (a _).2.2.property
  intro r k U V x y hU hV hx hy
  obtain ⟨u,hu,hx',hus⟩ := hb.exists_subset_of_mem_open hx hU
  obtain ⟨v,hv,hy',hvs⟩ := hb.exists_subset_of_mem_open hy hV
  obtain ⟨j,hj⟩ := hf (r,⟨u,hu⟩,⟨v,hv⟩)
  let m := Nat.pair k j
  have ha : a m = (r,⟨u,hu⟩,⟨v,hv⟩) := by
    unfold a m
    rw [Nat.unpair_pair]
    exact hj
  refine ⟨m,Nat.left_le_pair k j,?_⟩
  have he : w (2*m) = u := by
    unfold w
    rw [if_pos (by omega), show 2*m/2 = m by omega, ha]
  have ho : w (2*m+1) = v := by
    unfold w
    rw [if_neg (by omega), show (2*m+1)/2 = m by omega, ha]
  rw [he,ho,ha]
  exact ⟨rfl,hx',hus,hy',hvs⟩

end Slit


namespace Slit
open Set

structure Motion (P : Plan) where
  stage : ℕ → Plane ≃ₜ Plane
  fixed : ∀ n : ℕ, ∀ x ∈ strip n, stage (n+1) x = stage n x
  moves : ∀ n : ℕ, ((stage n ⁻¹' P.want n) \ strip n).Nonempty →
    stage (n+1) '' (gate ((n:ℝ)+1)) ⊆ P.want n

theorem motion_exists (P : Plan)
    (place : ∀ (n : ℕ) (U : Set Plane), IsOpen U → (U \ strip (n:ℝ)).Nonempty →
       ∃ h : Plane ≃ₜ Plane, (∀ x ∈ strip (n:ℝ), h x = x) ∧ h '' (gate ((n:ℝ)+1)) ⊆ U) :
    Nonempty (Motion P) := by
  have step (n : ℕ) (e : Plane ≃ₜ Plane) : ∃ d : Plane ≃ₜ Plane,
      (∀ x ∈ strip n, d x = e x) ∧
      (((e ⁻¹' P.want n) \ strip n).Nonempty → d '' (gate ((n:ℝ)+1)) ⊆ P.want n) := by
    by_cases h : ((e ⁻¹' P.want n) \ strip n).Nonempty
    · obtain ⟨g,hg,hg'⟩ := place n _ (e.isOpen_preimage.mpr (P.opened n)) h
      refine ⟨g.trans e, fun x hx => congrArg e (hg x hx), ?_⟩
      rintro _ _ ⟨x,hx,rfl⟩
      exact hg' (mem_image_of_mem g hx)
    exact ⟨e, fun _ _ => rfl, fun h' => (h h').elim⟩
  choose d hd using step
  let f : ℕ → Plane ≃ₜ Plane := Nat.rec (Homeomorph.refl _) d
  exact ⟨⟨f, fun n => (hd n (f n)).1, fun n => (hd n (f n)).2⟩⟩

namespace Motion
variable {P : Plan} (M : Motion P)

noncomputable def tube (z : Plane) := M.stage ⌈z.2⌉₊ z

def full : Set Plane := {z | z.1 ∈ Icc (-1) 1 ∧ 0 ≤ z.2}

lemma stable {n : ℕ} {z : Plane} (hz : z ∈ strip n) : M.tube z = M.stage n z := by
  obtain ⟨hx,hy,hu⟩ := hz
  have h := Nat.ceil_le.mpr hu
  unfold tube
  clear hu
  induction n, h using Nat.le_induction with
  | base => rfl
  | succ n hn ih => rw [M.fixed n z ⟨hx,hy,Nat.ceil_le.mp hn⟩,ih]

lemma injective : InjOn M.tube full := by
  intro x hx y hy hxy
  let n := max ⌈x.2⌉₊ ⌈y.2⌉₊
  have h1 : x ∈ strip n := ⟨hx.1,hx.2,Nat.ceil_le.mp (le_max_left _ _)⟩
  have h2 : y ∈ strip n := ⟨hy.1,hy.2,Nat.ceil_le.mp (le_max_right _ _)⟩
  rw [M.stable h1, M.stable h2] at hxy
  exact (M.stage n).injective hxy

lemma cont : ContinuousOn M.tube full := by
  intro x hx
  obtain ⟨n,hn⟩ := exists_nat_gt x.2
  apply ((M.stage n).continuous.continuousWithinAt).congr_of_eventuallyEq
  · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (isOpen_lt continuous_snd (continuous_const (y:=(n:ℝ))) |>.mem_nhds hn)]
      with y hy hy'
    exact M.stable ⟨hy.1,hy.2,le_of_lt hy'⟩
  exact M.stable ⟨hx.1,hx.2,hn.le⟩

lemma inside_full : inside ⊆ full :=
  fun _ h => ⟨⟨h.1.1.le,h.1.2.le⟩,h.2.le⟩

def rest : Set Plane := (M.tube '' inside)ᶜ

lemma wall {x : Plane} (hx : x ∈ full) (ho : x ∉ inside) : M.tube x ∈ M.rest := by
  rintro ⟨y,hy,he⟩
  exact ho ((M.injective (inside_full hy) hx he) ▸ hy)

lemma enters (n : ℕ) {x : Plane} (hx : x ∈ M.rest) (hw : x ∈ P.want n) :
    M.tube '' gate ((n:ℝ)+1) ⊆ P.want n := by
  have meet : (M.stage n ⁻¹' P.want n \ strip n).Nonempty := by
    by_contra h
    let z := (M.stage n).symm x
    have he : M.stage n z = x := (M.stage n).apply_symm_apply x
    have hs : M.stage n ⁻¹' P.want n ⊆ strip n :=
      fun y hy => by_contra (fun hn => h ⟨y,hy,hn⟩)
    have hp : z ∈ M.stage n ⁻¹' P.want n := by rw [mem_preimage,he]; exact hw
    have hi : z ∈ interior (strip n) :=
      interior_maximal hs ((M.stage n).isOpen_preimage.mpr (P.opened n)) hp
    change z ∈ interior (Icc (-1:ℝ) 1 ×ˢ Icc 0 (n:ℝ)) at hi
    rw [interior_prod_eq,interior_Icc,interior_Icc] at hi
    exact hx ⟨z,⟨hi.1,hi.2.1⟩,(M.stable (hs hp)).trans he⟩
  rintro _ ⟨z,hz,rfl⟩
  have hz' : z ∈ strip ((n+1:ℕ):ℝ) := by
    refine ⟨hz.1,?_⟩
    rw [hz.2,Nat.cast_add,Nat.cast_one]
    exact ⟨by positivity,le_rfl⟩
  rw [M.stable hz']
  exact M.moves n meet (mem_image_of_mem _ hz)

end Motion
end Slit


namespace Slit.Motion
open Set
variable {P : Plan} (M : Motion P)

noncomputable def bottom (m : ℕ) : ℝ := ↑(2*m) + (1:ℝ)
def spanT (m : ℕ) : Set ℝ := Icc (bottom m) (bottom m+1)
noncomputable def side (t : ℝ) := M.tube (1,t)
def arc (m : ℕ) := M.side '' spanT m
def track (i : ℕ) : Set Plane := {z | ∃ m, P.label m = i ∧ z ∈ M.arc m}

lemma bottom_pos (m : ℕ) : 0 < bottom m := by unfold bottom; positivity

lemma span_nonneg {t : ℝ} {m : ℕ} (ht : t ∈ spanT m) : 0 ≤ t :=
  (bottom_pos m).le.trans ht.1

lemma span_unique {t : ℝ} {m n : ℕ} (hm : t ∈ spanT m) (hn : t ∈ spanT n) : m = n := by
  obtain ⟨hm1, hm2⟩ := hm
  obtain ⟨hn1, hn2⟩ := hn
  unfold bottom at *
  push_cast at *
  rcases lt_trichotomy m n with h|h|h
  · have : ((m:ℝ)+1) ≤ n := by exact_mod_cast h
    linarith
  · exact h
  have : ((n:ℝ)+1) ≤ m := by exact_mod_cast h
  linarith

lemma side_full {t : ℝ} (ht : 0 ≤ t) : (1,t) ∈ full := ⟨⟨by norm_num,le_rfl⟩,ht⟩

lemma side_rest {t : ℝ} (ht : 0 ≤ t) : M.side t ∈ M.rest :=
  M.wall (side_full ht) (fun h => (lt_irrefl (1:ℝ)) h.1.2)

lemma side_inj {t u : ℝ} (ht : 0 ≤ t) (hu : 0 ≤ u) (h : M.side t = M.side u) : t = u :=
  congrArg Prod.snd (M.injective (side_full ht) (side_full hu) h)

lemma cont_side (m : ℕ) : ContinuousOn M.side (spanT m) :=
  M.cont.comp (continuous_const.prodMk continuous_id).continuousOn
    (fun _ h => side_full (span_nonneg h))

lemma arc_connected (m : ℕ) : IsConnected (M.arc m) :=
  (isConnected_Icc (by linarith : bottom m ≤ bottom m+1)).image _ (M.cont_side m)

lemma arc_closed (m : ℕ) : IsClosed (M.arc m) :=
  (isCompact_Icc.image_of_continuousOn (M.cont_side m)).isClosed

lemma arc_rest (m : ℕ) : M.arc m ⊆ M.rest := by
  rintro _ ⟨t,ht,rfl⟩
  exact M.side_rest (span_nonneg ht)

lemma track_rest (i : ℕ) : M.track i ⊆ M.rest := by
  rintro z ⟨m,_,h⟩
  exact M.arc_rest _ h

lemma track_disjoint : Pairwise (fun i j => Disjoint (M.track i) (M.track j)) := by
  intro i j hij
  apply disjoint_left.mpr
  rintro z ⟨m,hm,t,ht,rfl⟩ ⟨n,hn,u,hu,he⟩
  have hu' : u = t := M.side_inj (span_nonneg hu) (span_nonneg ht) he
  subst u
  have he' := span_unique ht hu
  subst n
  exact hij (hm.symm.trans hn)

lemma arc_big (m : ℕ) : ∃ g : ℝ → Plane, Function.Injective g ∧ range g ⊆ M.arc m := by
  let t (x : ℝ) := bottom m + Real.sigmoid x
  have ht (x : ℝ) : t x ∈ spanT m :=
    ⟨le_add_of_nonneg_right (Real.sigmoid_nonneg x),add_le_add_right (Real.sigmoid_le_one x) _⟩
  refine ⟨M.side ∘ t, ?_, ?_⟩
  · intro x y h
    have he : t x = t y := M.side_inj (span_nonneg (ht x)) (span_nonneg (ht y)) h
    exact Real.sigmoid_injective (add_left_cancel he)
  rintro _ ⟨x,rfl⟩
  exact ⟨_,ht x,rfl⟩

lemma track_big (i : ℕ) : ∃ g : ℝ → Plane, Function.Injective g ∧ range g ⊆ M.track i := by
  obtain ⟨m,_,hm,_⟩ := P.visit i 0 univ univ 0 0 isOpen_univ isOpen_univ (mem_univ _) (mem_univ _)
  obtain ⟨g,hg,hg'⟩ := M.arc_big m
  exact ⟨g,hg,fun z hz => ⟨m,hm,hg' hz⟩⟩

lemma arc_visit (i : ℕ) {U V : Set Plane} {x y : Plane}
    (hx : x ∈ M.rest) (hy : y ∈ M.rest) (hU : IsOpen U) (hV : IsOpen V)
    (hx' : x ∈ U) (hy' : y ∈ V) :
    ∃ m, P.label m = i ∧ (M.arc m ∩ U).Nonempty ∧ (M.arc m ∩ V).Nonempty := by
  obtain ⟨m,_,hm,h1,hs,h2,ht⟩ := P.visit i 0 _ _ x y hU hV hx' hy'
  have hl : M.side (bottom m) ∈ U := by
    apply hs
    apply M.enters _ hx h1
    exact ⟨(1,bottom m),⟨⟨by norm_num,le_rfl⟩,by simp [bottom]⟩,rfl⟩
  have hr : M.side (bottom m+1) ∈ V := by
    apply ht
    apply M.enters _ hy h2
    exact ⟨(1,bottom m+1),⟨⟨by norm_num,le_rfl⟩,by simp [bottom]⟩,rfl⟩
  have hh : bottom m ≤ bottom m+1 := by linarith
  exact ⟨m, hm, ⟨_,mem_image_of_mem M.side (left_mem_Icc.mpr hh),hl⟩,
    ⟨_,mem_image_of_mem M.side (right_mem_Icc.mpr hh),hr⟩⟩

lemma track_dense (i : ℕ) : M.rest ⊆ closure (M.track i) := by
  intro x hx
  apply mem_closure_iff.mpr
  intro U hU h
  obtain ⟨m,hm,⟨z,hz,hz'⟩,_⟩ := M.arc_visit i hx hx hU hU h h
  exact ⟨z,hz',m,hm,hz⟩

lemma track_connected (i : ℕ) : IsConnected (M.track i) := by
  obtain ⟨g,_,hg⟩ := M.track_big i
  refine ⟨⟨_,hg (mem_range_self (0:ℝ))⟩,?_⟩
  rintro U V hU hV hs ⟨x,hx,hx'⟩ ⟨y,hy,hy'⟩
  obtain ⟨m,hm,hl,hr⟩ :=
    M.arc_visit i (M.track_rest _ hx) (M.track_rest _ hy) hU hV hx' hy'
  have ht : M.arc m ⊆ M.track i := fun z hz => ⟨m,hm,hz⟩
  obtain ⟨z,hz,h⟩ := (M.arc_connected m).2 _ _ hU hV (ht.trans hs) hl hr
  exact ⟨z,ht hz,h⟩

lemma return_gate {x : Plane} (hx : x ∈ M.rest) {U : Set Plane} (hU : IsOpen U)
    (hu : x ∈ U) {a : ℝ} (ha : 0 < a) :
    ∃ t > 0, t⁻¹ < a ∧ M.tube '' gate t ⊆ U := by
  obtain ⟨k,hk⟩ := exists_nat_gt a⁻¹
  obtain ⟨m,hm,_,h,hs,_⟩ := P.visit 0 k _ _ x x hU hU hu hu
  refine ⟨bottom m, bottom_pos m, ?_, (M.enters _ hx h).trans hs⟩
  have hl : (k:ℝ) ≤ m := by exact_mod_cast hm
  apply (inv_lt_comm₀ (bottom_pos _) ha).mpr
  unfold bottom
  push_cast
  linarith

end Slit.Motion

namespace Slit
open Set

/- Reserve one dense coset of the rationals per point of the target.  This
ensures injectivity while retaining the freedom to impose interval constraints. -/
private noncomputable def ratSub : AddSubgroup ℝ := (Rat.castHom ℝ).toAddMonoidHom.range

open Cardinal in
private lemma cosets_big (K : Set Plane) : Nonempty (K ↪ (ℝ ⧸ ratSub)) := by
  have hp : #↥ratSub ≤ ℵ₀ :=
    (mk_le_of_surjective (Rat.castHom ℝ).toAddMonoidHom.rangeRestrict_surjective).trans
      mk_le_aleph0
  have h := mk_congr (AddSubgroup.addGroupEquivQuotientProdAddSubgroup (s := ratSub))
  rw [mk_real, mk_prod, lift_id, lift_id] at h
  have h' := h.le.trans (mul_le_max _ _)
  have hc : 𝔠 ≤ #(ℝ ⧸ ratSub) := by
    rcases le_max_iff.mp h' with hm | hm
    · exact (le_max_iff.mp hm).resolve_right (fun hq =>
        (not_le_of_gt aleph0_lt_continuum) (hq.trans hp))
    · exact False.elim ((not_le_of_gt aleph0_lt_continuum) hm)
  refine (le_def _ _).mp ((mk_set_le K).trans ?_)
  change #(ℝ × ℝ) ≤ _
  rwa [mk_prod, lift_id, mk_real, continuum_mul_self]

private lemma coset_dense (c : ℝ ⧸ ratSub) {a b : ℝ} (hab : a < b) :
    ∃ t ∈ Ioo a b, (t : ℝ ⧸ ratSub) = c := by
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective c
  obtain ⟨q, hq₁, hq₂⟩ := exists_rat_btwn (sub_lt_sub_right hab x)
  refine ⟨x + q, ⟨by linarith, by linarith⟩, ?_⟩
  apply QuotientAddGroup.eq_iff_sub_mem.mpr
  rw [add_sub_cancel_left]
  exact ⟨q, rfl⟩

private abbrev TestPair :=
  {p : ℚ × ℚ // 0 < (p.1 : ℝ) ∧ (p.1 : ℝ) < (p.2 : ℝ)}

private def testRange (p : TestPair) : Set ℝ :=
  Ioo (p.val.1 : ℝ) (p.val.2 : ℝ)

private lemma ray_fst_inj {x y : Plane} (hx : x ∈ ray) (hy : y ∈ ray)
    (h : x.1 = y.1) : x = y :=
  Prod.ext h (hx.2.trans hy.2.symm)

private lemma contains_interval {s : Set Plane} (hs : s ⊆ ray)
    (hc : IsConnected s) (hnt : s.Nontrivial) :
    ∃ p : TestPair, ∀ x ∈ ray, x.1 ∈ testRange p → x ∈ s := by
  obtain ⟨a, ha, b, hb, hne⟩ := hnt
  have hne' : a.1 ≠ b.1 := fun h => hne (ray_fst_inj (hs ha) (hs hb) h)
  have aux : ∃ x ∈ s, ∃ y ∈ s, x.1 < y.1 := by
    rcases lt_or_gt_of_ne hne' with h | h
    · exact ⟨a, ha, b, hb, h⟩
    · exact ⟨b, hb, a, ha, h⟩
  obtain ⟨x, hx, y, hy, hxy⟩ := aux
  obtain ⟨a, ha₁, ha₂⟩ := exists_rat_btwn hxy
  obtain ⟨b, hb₁, hb₂⟩ := exists_rat_btwn ha₂
  refine ⟨⟨(a, b), lt_of_le_of_lt (hs hx).1 ha₁, hb₁⟩, ?_⟩
  intro z hz ht
  have hm : z.1 ∈ Icc x.1 y.1 := ⟨(ha₁.trans ht.1).le, (ht.2.trans hb₂).le⟩
  obtain ⟨w, hw, hwz⟩ := hc.isPreconnected.intermediate_value hx hy continuous_fst.continuousOn hm
  rwa [← ray_fst_inj (hs hw) hz hwz]

/-- Track zero provides the reverse injection. Every remaining track is
assigned an open interval on the ray. -/
theorem match_ray (K : Set Plane) (D : ℕ → Set Plane)
    (hd : ∀ n, D n ⊆ K) (hsep : Pairwise (fun i j => Disjoint (D i) (D j)))
    (hbig : ∀ i, ∃ g : ℝ → Plane, Function.Injective g ∧ range g ⊆ D i) :
    ∃ e : ray ≃ K, ∀ s ⊆ ray, IsConnected s → s.Nontrivial →
      ∃ n, D n ⊆ {y | ∃ x : ray, x.val ∈ s ∧ (e x).val = y} := by
  let p₀ : TestPair := ⟨(1, 2), by norm_num⟩
  have : Nonempty TestPair := ⟨p₀⟩
  obtain ⟨p, hp⟩ := exists_surjective_nat TestPair
  obtain ⟨u⟩ := cosets_big K
  let R (y : K) (x : ray) := ∀ i, y.val ∈ D (i+1) → x.val.1 ∈ testRange (p i)
  have pick (y : K) : ∃ x : ray, (x.val.1 : ℝ ⧸ ratSub) = u y ∧ R y x := by
    have aux : ∃ q : TestPair, ∀ i, y.val ∈ D (i+1) → q = p i := by
      by_cases h : ∃ i, y.val ∈ D (i+1)
      · obtain ⟨j, hj⟩ := h
        refine ⟨p j, fun i hi => congrArg p ?_⟩
        by_contra hne
        exact Set.disjoint_left.mp (hsep (Nat.succ_ne_succ_iff.mpr hne)) hj hi
      · exact ⟨p₀, fun i hi => False.elim (h ⟨i, hi⟩)⟩
    obtain ⟨q, hq⟩ := aux
    obtain ⟨t, ht, he⟩ := coset_dense (u y) q.property.2
    refine ⟨⟨(t, 0), (q.property.1.trans ht.1).le, rfl⟩, he, ?_⟩
    intro i hi
    rw [← hq i hi]
    exact ht
  choose f hf hR using pick
  have hf' : Function.Injective f := by
    intro y z hyz
    apply u.injective
    rw [← hf y, ← hf z, hyz]
  obtain ⟨a, ha, ha₀⟩ := hbig 0
  have h₀ (x : ray) : a x.val.1 ∈ D 0 := ha₀ (mem_range_self _)
  let g : ray → K := fun x => ⟨a x.val.1, hd 0 (h₀ x)⟩
  have hg : Function.Injective g := by
    intro x z hxz
    exact Subtype.ext (ray_fst_inj x.property z.property (ha (congrArg Subtype.val hxz)))
  have hgR (x : ray) : R (g x) x := by
    intro i hi
    exact False.elim (Set.disjoint_left.mp (hsep (Nat.succ_ne_zero i).symm) (h₀ x) hi)
  obtain ⟨w, hw, hRw⟩ :=
    Function.Embedding.schroeder_bernstein_of_rel hf' hg R hR hgR
  let e := Equiv.ofBijective w hw
  refine ⟨e.symm, ?_⟩
  intro s hs hc hnt
  obtain ⟨q, hq⟩ := contains_interval hs hc hnt
  obtain ⟨i, rfl⟩ := hp q
  refine ⟨i+1, ?_⟩
  intro y hy
  let z : K := ⟨y, hd (i+1) hy⟩
  exact ⟨e z, hq _ (e z).property (hRw z i hy), congrArg Subtype.val (e.symm_apply_apply z)⟩

end Slit

namespace Slit
open Set Mathoverflow235893

private lemma gate_radius_zero {z : Plane} (h : z ∈ ray) : radius z = 0 := by
  change 0 ≤ z.1 ∧ z.2 = 0 at h
  simp [radius, max_eq_right (neg_nonpos.mpr h.1), h.2]

private lemma gate_radius_pos {z : Plane} (h : z ∉ ray) : 0 < radius z := by
  unfold radius
  by_cases hx : 0 ≤ z.1
  · have hy : z.2 ≠ 0 := fun e => h ⟨hx, e⟩
    rw [max_eq_right (neg_nonpos.mpr hx), zero_add]
    exact abs_pos.mpr hy
  · exact add_pos_of_pos_of_nonneg
      ((neg_pos.mpr (lt_of_not_ge hx)).trans_le (le_max_left _ _)) (abs_nonneg _)

/-- A gate mapped into U allows the V side to be truncated away from the ray.
The two resulting open sets in the domain must overlap on the connected set. -/
private theorem crossing {f : Plane → Plane} (hc : ContinuousOn f rayᶜ)
    {s U V : Set Plane} (hs : IsConnected s) (hu : IsOpen U) (hv : IsOpen V)
    (hcover : f '' s ⊆ U ∪ V) {z w : Plane} (hz : z ∈ s) (hzr : z ∈ ray)
    (hw : w ∈ s) (hwv : f w ∈ V)
    (hgate : ∃ b ∈ Ioo 0 (radius w), ∀ x, radius x = b → f x ∈ U) :
    (f '' s ∩ (U ∩ V)).Nonempty := by
  obtain ⟨b, ⟨hb, hbw⟩, hgate⟩ := hgate
  have hcont : Continuous radius := by unfold radius; fun_prop
  have hop (t : ℝ) (ht : 0 ≤ t) (A : Set Plane) (hA : IsOpen A) :
      IsOpen ({x | t < radius x} ∩ f ⁻¹' A) := by
    have he : {x | t < radius x} ⊆ rayᶜ := by
      intro x hx hr
      exact (ht.trans_lt hx).ne' (gate_radius_zero hr)
    exact (hc.mono he).isOpen_inter_preimage (isOpen_lt continuous_const hcont) hA
  let L := {x | radius x < b} ∪ ({x | 0 < radius x} ∩ f ⁻¹' U)
  let R := {x | b < radius x} ∩ f ⁻¹' V
  have hoL : IsOpen L :=
    (isOpen_lt hcont continuous_const).union (hop 0 le_rfl U hu)
  have hoR : IsOpen R := hop b hb.le V hv
  have hsub : s ⊆ L ∪ R := by
    intro x hx
    rcases lt_trichotomy (radius x) b with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr ⟨by change 0 < radius x; rwa [h], hgate x h⟩)
    · rcases hcover ⟨x, hx, rfl⟩ with hU | hV
      · exact Or.inl (Or.inr ⟨hb.trans h, hU⟩)
      · exact Or.inr ⟨h, hV⟩
  have hzL : z ∈ L := Or.inl (show radius z < b by rwa [gate_radius_zero hzr])
  have hwR : w ∈ R := ⟨hbw, hwv⟩
  obtain ⟨x, hx, hxL, hxR⟩ :=
    hs.isPreconnected L R hoL hoR hsub ⟨z, hz, hzL⟩ ⟨w, hw, hwR⟩
  have hbx : b < radius x := hxR.1
  have hxU : f x ∈ U := (hxL.resolve_left (not_lt.mpr hbx.le)).2
  exact ⟨f x, ⟨x, hx, rfl⟩, hxU, hxR.2⟩

theorem gate_connected (f : Plane → Plane)
    (hc : ContinuousOn f rayᶜ)
    (hr : ∀ s ⊆ ray, IsConnected s → IsConnected (f '' s))
    (hg : ∀ z ∈ ray, ∀ U : Set Plane, IsOpen U → f z ∈ U →
      ∀ a : ℝ, 0 < a → ∃ b ∈ Ioo 0 a, ∀ w, radius w = b → f w ∈ U) :
    IsConnectedMap f := by
  intro s hs
  by_cases hs₀ : s ⊆ ray
  · exact hr s hs₀ hs
  by_cases hs₁ : s ⊆ rayᶜ
  · exact hs.image f (hc.mono hs₁)
  obtain ⟨w, hw, hwr⟩ := Set.not_subset.mp hs₀
  obtain ⟨z, hz, hzr⟩ := Set.not_subset.mp hs₁
  have hz' : z ∈ ray := by simpa using hzr
  refine ⟨hs.nonempty.image f, ?_⟩
  intro U V hu hv hcover hU hV
  obtain ⟨_, ⟨x, hx, rfl⟩, hxu⟩ := hU
  obtain ⟨_, ⟨y, hy, rfl⟩, hyv⟩ := hV
  have forward {a b : Plane} (ha : a ∈ s) (har : a ∈ ray) (hau : f a ∈ U)
      (hb : b ∈ s) (hbr : b ∉ ray) (hbv : f b ∈ V) :
      (f '' s ∩ (U ∩ V)).Nonempty :=
    crossing hc hs hu hv hcover ha har hb hbv (hg a har U hu hau _ (gate_radius_pos hbr))
  have backward {a b : Plane} (ha : a ∈ s) (har : a ∈ ray) (hav : f a ∈ V)
      (hb : b ∈ s) (hbr : b ∉ ray) (hbu : f b ∈ U) :
      (f '' s ∩ (U ∩ V)).Nonempty := by
    rw [inter_comm U V]
    exact crossing hc hs hv hu (by rwa [union_comm]) ha har hb hbu
      (hg a har V hv hav _ (gate_radius_pos hbr))
  by_cases hxr : x ∈ ray
  · by_cases hyr : y ∈ ray
    · rcases hcover ⟨w, hw, rfl⟩ with hwu | hwv
      · exact backward hy hyr hyv hw hwr hwu
      · exact forward hx hxr hxu hw hwr hwv
    · exact forward hx hxr hxu hy hyr hyv
  · by_cases hyr : y ∈ ray
    · exact backward hy hyr hyv hx hxr hxu
    · rcases hcover ⟨z, hz, rfl⟩ with hzu | hzv
      · exact forward hz hz' hzu hy hyr hyv
      · exact backward hz hz' hzv hx hxr hxu

end Slit

namespace Slit
noncomputable section
open Set
open scoped Topology

private def along (z : Plane) : ℝ :=
  if 0 ≤ z.2 then z.2 + max z.1 0 else z.2 - max z.1 0

private lemma along_cont : ContinuousOn along rayᶜ := by
  intro z hz
  apply ContinuousAt.continuousWithinAt
  rcases lt_trichotomy z.2 0 with h | h | h
  · have hc : Continuous (fun w : Plane => w.2 - max w.1 0) := by fun_prop
    have hn : {w : Plane | w.2 < 0} ∈ 𝓝 z :=
      (isOpen_lt continuous_snd continuous_const).mem_nhds h
    apply hc.continuousAt.congr
    filter_upwards [hn] with w hw
    change w.2 < 0 at hw
    simp [along, not_le.mpr hw]
  · have hx : z.1 < 0 := lt_of_not_ge fun h' => hz ⟨h', h⟩
    have hn : {w : Plane | w.1 < 0} ∈ 𝓝 z :=
      (isOpen_lt continuous_fst continuous_const).mem_nhds hx
    apply continuous_snd.continuousAt.congr
    filter_upwards [hn] with w hw
    change w.1 < 0 at hw
    simp [along, max_eq_right hw.le]
  · have hc : Continuous (fun w : Plane => w.2 + max w.1 0) := by fun_prop
    have hn : {w : Plane | 0 < w.2} ∈ 𝓝 z :=
      (isOpen_lt continuous_const continuous_snd).mem_nhds h
    apply hc.continuousAt.congr
    filter_upwards [hn] with w hw
    change 0 < w.2 at hw
    simp [along, hw.le]

/-- Clamp the signed coordinate to the appropriate level curve. -/
private def unroll (u r : ℝ) : Plane :=
  if r ≤ u then (u-r, r)
  else if u ≤ -r then (-u-r, -r)
  else (|u|-r, u)

private lemma unroll_left (z : Plane) : unroll (along z) (radius z) = z := by
  rcases z with ⟨x, y⟩
  rcases le_or_gt 0 x with hx | hx
  · by_cases hy : 0 ≤ y
    · simp only [along, radius, if_pos hy, abs_of_nonneg hy,
        max_eq_right (neg_nonpos.mpr hx), max_eq_left hx, zero_add, unroll]
      rw [if_pos (by linarith : y ≤ y+x)]
      exact Prod.ext (by dsimp; linarith) rfl
    · have hy' := lt_of_not_ge hy
      simp only [along, radius, if_neg hy, abs_of_neg hy',
        max_eq_right (neg_nonpos.mpr hx), max_eq_left hx, zero_add, unroll]
      rw [if_neg (by linarith : ¬ -y ≤ y-x), if_pos (by linarith : y-x ≤ - -y)]
      exact Prod.ext (by dsimp; linarith) (neg_neg y)
  · have hal : along (x,y) = y := by simp [along, max_eq_right hx.le]
    have hr : radius (x,y) = -x + |y| :=
      by simp [radius, max_eq_left (neg_nonneg.mpr hx.le)]
    rw [hal, hr, unroll, if_neg (by linarith [le_abs_self y] : ¬ -x + |y| ≤ y),
      if_neg (by linarith [neg_le_abs y] : ¬ y ≤ -(-x + |y|))]
    exact Prod.ext (by dsimp; linarith) rfl

private lemma unroll_right (u r : ℝ) (hr : 0 < r) :
    along (unroll u r) = u ∧ radius (unroll u r) = r := by
  unfold unroll
  split
  · rename_i h
    have h₁ : 0 ≤ u-r := by linarith
    constructor
    · simp only [along, if_pos hr.le, max_eq_left h₁]
      linarith
    · simp only [radius, max_eq_right (neg_nonpos.mpr h₁), zero_add, abs_of_pos hr]
  · split
    · rename_i h
      have h₁ : 0 ≤ -u-r := by linarith
      constructor
      · simp only [along, if_neg (not_le.mpr (neg_neg_of_pos hr)), max_eq_left h₁]
        linarith
      · simp only [radius, max_eq_right (neg_nonpos.mpr h₁), zero_add, abs_neg, abs_of_pos hr]
    · rename_i h₁ h₂
      have hu : |u| < r := abs_lt.mpr ⟨by linarith, by linarith⟩
      have hx := (sub_neg.mpr hu).le
      constructor
      · simp only [along, max_eq_right hx, sub_zero, add_zero, ite_self]
      · simp only [radius, max_eq_left (neg_nonneg.mpr hx)]
        linarith

theorem chart : ∃ ψ : Plane → Plane, ContinuousOn ψ rayᶜ ∧ InjOn ψ rayᶜ ∧
    ψ '' rayᶜ = inside ∧ ∀ z ∈ rayᶜ, (ψ z).2 = (radius z)⁻¹ := by
  let e : ℝ ≃o Ioo (-1 : ℝ) 1 := orderIsoIooNegOneOne ℝ
  let ψ (z : Plane) : Plane := ((e (along z) : ℝ), (radius z)⁻¹)
  refine ⟨ψ, ?_, ?_, ?_, fun _ _ => rfl⟩
  · have he : Continuous fun t : ℝ => (e t : ℝ) := by fun_prop
    have hc : Continuous radius := by unfold radius; fun_prop
    exact (he.comp_continuousOn along_cont).prodMk
      (hc.continuousOn.inv₀ fun _ h => (gate_radius_pos h).ne')
  · intro x _ y _ h
    have ht : along x = along y := e.injective (Subtype.ext (congrArg Prod.fst h))
    have hr : radius x = radius y := inv_injective (congrArg Prod.snd h)
    exact (unroll_left x).symm.trans ((congrArg₂ unroll ht hr).trans (unroll_left y))
  · ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨(e (along x)).property, inv_pos.mpr (gate_radius_pos hx)⟩
    · intro hz
      let u := e.symm ⟨z.1, hz.1⟩
      let r := z.2⁻¹
      have hpos : 0 < r := inv_pos.mpr hz.2
      obtain ⟨ha, hb⟩ := unroll_right u r hpos
      refine ⟨unroll u r, fun h => hpos.ne' (hb.symm.trans (gate_radius_zero h)), ?_⟩
      apply Prod.ext
      · change (e (along (unroll u r)) : ℝ) = z.1
        rw [ha]
        exact congrArg Subtype.val (e.apply_symm_apply ⟨z.1, hz.1⟩)
      · change (radius (unroll u r))⁻¹ = z.2
        rw [hb]
        exact inv_inv _

end
end Slit

namespace Slit
noncomputable section
open Set

private def horizontal (f : ℝ → ℝ) (hf : Continuous f) : Plane ≃ₜ Plane where
  toFun z := (z.1 + f z.2, z.2)
  invFun z := (z.1 - f z.2, z.2)
  left_inv z := by simp
  right_inv z := by simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

private def vertical (f : ℝ → ℝ) (hf : Continuous f) : Plane ≃ₜ Plane where
  toFun z := (z.1, z.2 + f z.1)
  invFun z := (z.1, z.2 - f z.1)
  left_inv z := by simp
  right_inv z := by simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- A continuous displacement, vanishing on a given closed interval. -/
private theorem displace {a b t : ℝ} (ht : t ∉ Icc a b) (u : ℝ) :
    ∃ f : ℝ → ℝ, Continuous f ∧ (∀ s ∈ Icc a b, f s = 0) ∧ f t = u := by
  obtain ⟨f, hf, ht', _⟩ := exists_continuous_zero_one_of_isClosed
    (isClosed_Icc (a := a) (b := b)) (isClosed_singleton (x := t))
    (Set.disjoint_singleton_right.mpr ht)
  refine ⟨fun s => f s * u, by fun_prop, fun s hs => ?_, ?_⟩
  · change f s * u = 0
    rw [show f s = 0 from hf hs, zero_mul]
  · change f t * u = u
    rw [show f t = 1 from ht' (Set.mem_singleton t), one_mul]

private theorem slide_h {n y : ℝ} (hy : y ∉ Icc 0 n) (x x' : ℝ) :
    ∃ h : Plane ≃ₜ Plane, (∀ z ∈ strip n, h z = z) ∧ h (x, y) = (x', y) := by
  obtain ⟨f, hc, hz, hf⟩ := displace hy (x' - x)
  refine ⟨horizontal f hc, fun z h => ?_, ?_⟩
  · change (z.1 + f z.2, z.2) = z
    rw [hz z.2 h.2, add_zero]
  · change (x + f y, y) = (x', y)
    rw [hf, add_sub_cancel]

private theorem slide_v (n : ℝ) {x : ℝ} (hx : x ∉ Icc (-1) 1) (y y' : ℝ) :
    ∃ h : Plane ≃ₜ Plane, (∀ z ∈ strip n, h z = z) ∧ h (x, y) = (x, y') := by
  obtain ⟨f, hc, hz, hf⟩ := displace hx (y' - y)
  refine ⟨vertical f hc, fun z h => ?_, ?_⟩
  · change (z.1, z.2 + f z.1) = z
    rw [hz z.1 h.1, add_zero]
  · change (x, y + f x) = (x, y')
    rw [hf, add_sub_cancel]

/-- A point outside the strip is reached by at most three shears.
If its first coordinate lies over the strip, detour through the line x=2. -/
private theorem move_center (n : ℝ) {x y : ℝ} (hxy : (x, y) ∉ strip n) :
    ∃ h : Plane ≃ₜ Plane, (∀ z ∈ strip n, h z = z) ∧ h (0, n + 1) = (x, y) := by
  have hn : n + 1 ∉ Icc 0 n := fun h => by linarith [h.2]
  by_cases hx : x ∈ Icc (-1) 1
  · have hy : y ∉ Icc 0 n := fun h => hxy ⟨hx, h⟩
    obtain ⟨a, ha, ha'⟩ := slide_h hn 0 2
    obtain ⟨b, hb, hb'⟩ := slide_v n (x := 2) (by norm_num) (n + 1) y
    obtain ⟨c, hc, hc'⟩ := slide_h hy 2 x
    refine ⟨(a.trans b).trans c, fun z hz => ?_, ?_⟩
    · rw [Homeomorph.trans_apply, Homeomorph.trans_apply, ha z hz, hb z hz, hc z hz]
    · rw [Homeomorph.trans_apply, Homeomorph.trans_apply, ha', hb', hc']
  · obtain ⟨a, ha, ha'⟩ := slide_h hn 0 x
    obtain ⟨b, hb, hb'⟩ := slide_v n hx (n + 1) y
    refine ⟨a.trans b, fun z hz => ?_, ?_⟩
    · rw [Homeomorph.trans_apply, ha z hz, hb z hz]
    · rw [Homeomorph.trans_apply, ha', hb']

private def squeeze (c : ℝ → ℝ) (hc : Continuous c) (hp : ∀ t, 0 < c t) :
    Plane ≃ₜ Plane where
  toFun z := (z.1 * c z.2, z.2)
  invFun z := (z.1 / c z.2, z.2)
  left_inv z := by simp [(hp z.2).ne']
  right_inv z := by simp [(hp z.2).ne']
  continuous_toFun := by fun_prop
  continuous_invFun := by
    exact (continuous_fst.div (hc.comp continuous_snd)
      (fun z => (hp z.2).ne')).prodMk continuous_snd

theorem place_gate (n : ℕ) (U : Set Plane) (hu : IsOpen U)
    (hmeet : (U \ strip (n : ℝ)).Nonempty) :
    ∃ h : Plane ≃ₜ Plane, (∀ x ∈ strip (n : ℝ), h x = x) ∧
      h '' gate ((n : ℝ) + 1) ⊆ U := by
  obtain ⟨⟨x, y⟩, hu', hxy⟩ := hmeet
  obtain ⟨h, hh, hp⟩ := move_center (n : ℝ) hxy
  have ho : IsOpen ((fun t : ℝ => h (t, (n : ℝ) + 1)) ⁻¹' U) :=
    hu.preimage (by fun_prop)
  have h0 : (0 : ℝ) ∈ (fun t : ℝ => h (t, (n : ℝ) + 1)) ⁻¹' U := by
    change h (0, (n : ℝ) + 1) ∈ U
    rwa [hp]
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp ho 0 h0
  let ε := min 1 (r / 2)
  have hε : 0 < ε := by dsimp [ε]; positivity
  have her : ε < r := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  let c : ℝ → ℝ := fun t => max ε (min 1 ((n : ℝ) + 1 - t))
  have hc : Continuous c := by unfold c; fun_prop
  have hcp : ∀ t, 0 < c t := fun t => hε.trans_le (le_max_left _ _)
  have hcn : c ((n : ℝ) + 1) = ε := by simp [c, max_eq_left hε.le]
  refine ⟨(squeeze c hc hcp).trans h, fun z hz => ?_, ?_⟩
  · have hy : z.2 ≤ n := hz.2.2
    have he : c z.2 = 1 := by
      rw [show c z.2 = max ε (min 1 ((n : ℝ) + 1 - z.2)) from rfl,
        min_eq_left (by linarith), max_eq_right (min_le_left _ _)]
    change h (z.1 * c z.2, z.2) = z
    rw [he, mul_one]
    exact hh z hz
  · rintro _ ⟨⟨a, b⟩, hab, rfl⟩
    change a ∈ Icc (-1) 1 ∧ b = (n : ℝ) + 1 at hab
    obtain ⟨ha, rfl⟩ := hab
    change h (a * c ((n : ℝ) + 1), (n : ℝ) + 1) ∈ U
    rw [hcn]
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_mul, abs_of_pos hε]
    exact lt_of_le_of_lt (mul_le_of_le_one_left hε.le (abs_le.mpr ha)) her

end
end Slit


namespace Slit
open Set Mathoverflow235893

lemma splice {K : Set Plane} (e : ray ≃ K) (g : Plane → Plane)
    (hi : InjOn g rayᶜ) (hk : K = (g '' rayᶜ)ᶜ) :
    ∃ f : Plane ≃ Plane, (∀ x : ray, f x = (e x).val) ∧ EqOn f g rayᶜ ∧
      (∀ x, f x ∈ K ↔ x ∈ ray) := by
  classical
  let F (x : Plane) := if h : x ∈ ray then (e ⟨x,h⟩).val else g x
  have hr (x : ray) : F x = (e x).val := dif_pos x.property
  have ho : EqOn F g rayᶜ := fun _ h => dif_neg h
  have hF (x : Plane) : F x ∈ K ↔ x ∈ ray := by
    by_cases hx : x ∈ ray
    · exact iff_of_true ((hr ⟨x,hx⟩).symm ▸ (e ⟨x,hx⟩).property) hx
    rw [ho hx,hk]
    exact iff_of_false (fun h => h (mem_image_of_mem g hx)) hx
  have hbij : Function.Bijective F := by
    constructor
    · intro x y h
      have he : x ∈ ray ↔ y ∈ ray := by rw [← hF, ← hF, h]
      by_cases hx : x ∈ ray
      · have hy := he.mp hx
        exact congrArg Subtype.val (e.injective (a₁:=⟨x,hx⟩) (a₂:=⟨y,hy⟩)
          (Subtype.ext ((hr ⟨x,hx⟩).symm.trans (h.trans (hr ⟨y,hy⟩)))))
      have hy := mt he.mpr hx
      exact hi hx hy ((ho hx).symm.trans (h.trans (ho hy)))
    intro y
    by_cases hy : y ∈ K
    · obtain ⟨x,hx⟩ := e.surjective ⟨y,hy⟩
      exact ⟨x,(hr x).trans (congrArg Subtype.val hx)⟩
    rw [hk, mem_compl_iff, not_not] at hy
    obtain ⟨x,hx,rfl⟩ := hy
    exact ⟨x,ho hx⟩
  exact ⟨Equiv.ofBijective F hbij,hr,ho,hF⟩

namespace Motion
variable {P : Plan} (M : Motion P)

lemma arc_nontrivial (m : ℕ) : (M.arc m).Nontrivial := by
  obtain ⟨g,hg,h⟩ := M.arc_big m
  exact ⟨g 0,h (mem_range_self _),g 1,h (mem_range_self _),
    fun he => zero_ne_one (hg he)⟩

lemma arc_small (m : ℕ) : ¬ M.rest ⊆ closure (M.arc m) := by
  rw [(M.arc_closed m).closure_eq]
  have hf : (0:Plane) ∈ full := by norm_num [full]
  have h0 := M.wall hf (by simp [inside])
  intro h
  obtain ⟨t,ht,he⟩ := h h0
  have h' := M.injective (side_full (span_nonneg ht)) hf he
  exact one_ne_zero (congrArg Prod.fst h')

theorem example_plane (M : Motion P) :
    ∃ f : Plane ≃ Plane, IsConnectedMap f ∧ ¬ IsConnectedMap f.symm := by
  obtain ⟨ψ,hc,hi,hs,ht⟩ := chart
  have hψ : MapsTo ψ rayᶜ inside := by
    intro z hz
    rw [←hs]
    exact mem_image_of_mem _ hz
  have hm : MapsTo ψ rayᶜ full := fun x hx => inside_full (hψ hx)
  obtain ⟨e,he⟩ := match_ray M.rest M.track M.track_rest M.track_disjoint M.track_big
  have hk : M.rest = ((M.tube ∘ ψ) '' rayᶜ)ᶜ := by
    rw [rest,←hs,image_image]
    rfl
  have hinj : InjOn (M.tube ∘ ψ) rayᶜ :=
    fun _ hx _ hy h => hi hx hy (M.injective (hm hx) (hm hy) h)
  obtain ⟨f,hr,ho,hf⟩ := splice e _ hinj hk
  have contains {s : Set Plane} (h : s ⊆ ray) (hs : IsConnected s) (hn : s.Nontrivial) :
      ∃ i, M.track i ⊆ f '' s := by
    obtain ⟨i,h'⟩ := he s h hs hn
    refine ⟨i,?_⟩
    intro z hz
    obtain ⟨x,hx,hxz⟩ := h' hz
    exact ⟨x,hx,(hr x).trans hxz⟩
  refine ⟨f, gate_connected f ((M.cont.comp hc hm).congr ho) ?_ ?_, ?_⟩
  · intro s h hs
    by_cases hn : s.Nontrivial
    · obtain ⟨i,h'⟩ := contains h hs hn
      apply (M.track_connected i).subset_closure h'
      rintro _ ⟨x,hx,rfl⟩
      exact M.track_dense i ((hf x).mpr (h hx))
    have hu : s.Subsingleton := fun x hx y hy => by_contra fun hxy => hn ⟨x,hx,y,hy,hxy⟩
    exact ⟨hs.1.image _,(hu.image _).isPreconnected⟩
  · intro z hz U hU hu a ha
    obtain ⟨t,hp,hl,hg⟩ := M.return_gate ((hf z).mpr hz) hU hu ha
    refine ⟨t⁻¹,⟨inv_pos.mpr hp,hl⟩,?_⟩
    intro w hw
    have hwr : w ∈ rayᶜ := fun h => (inv_pos.mpr hp).ne' (hw.symm.trans (gate_radius_zero h))
    rw [ho hwr]
    apply hg
    exact ⟨ψ w,⟨(hm hwr).1,by rw [ht _ hwr,hw,inv_inv]⟩,rfl⟩
  intro bad
  have hs' : f.symm '' M.arc 0 ⊆ ray := by
    rw [Equiv.image_symm_eq_preimage]
    exact fun x hx => (hf x).mp (M.arc_rest _ hx)
  obtain ⟨i,hi'⟩ := contains hs' (bad (M.arc_connected 0)) ((M.arc_nontrivial 0).image f.symm.injective)
  rw [Equiv.image_symm_image] at hi'
  exact M.arc_small 0 ((M.track_dense i).trans (closure_mono hi'))

end Motion
end Slit


namespace OpenProblemsAttempt
open Slit Mathoverflow235893
open scoped EuclideanGeometry

theorem solution : ¬ (∀ n > 1, ∀ (f : ℝ^n ≃ ℝ^n), IsConnectedMap f → IsConnectedMap f.symm) := by
  obtain ⟨P⟩ := plan_exists
  obtain ⟨M⟩ := motion_exists P place_gate
  obtain ⟨f,hf,hn⟩ := Motion.example_plane M
  let b : ℝ^2 ≃ₜ Plane := (EuclideanSpace.equiv (Fin 2) ℝ).toHomeomorph.trans
    (Homeomorph.piFinTwo (fun _ => ℝ))
  let g := b.toEquiv.trans (f.trans b.symm.toEquiv)
  have h := isConnectedMap_homeomorph b
  have h' := isConnectedMap_homeomorph b.symm
  have hg : IsConnectedMap g := by
    change IsConnectedMap (b.symm ∘ f ∘ b)
    have hnext := isConnectedMap_comp (isConnectedMap_comp h hf) h'
    exact hnext
  intro H
  apply hn
  have he : (f.symm : Plane → Plane) = b ∘ g.symm ∘ b.symm := by
    funext x
    change f.symm x = b (b.symm (f.symm (b (b.symm x))))
    rw [b.apply_symm_apply,b.apply_symm_apply]
  rw [he]
  exact isConnectedMap_comp (isConnectedMap_comp h' (H 2 (by decide) g hg)) h

end OpenProblemsAttempt

