import FormalConjectures.ErdosProblems.«949»
/-! A regular-cardinal result for the Erdős 949 sum-free problem. -/

open Cardinal Filter
open scoped Pointwise
namespace OpenProblemsAttempt

set_option maxHeartbeats 1200000

private def Free949 (S : Set ℝ) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, x+y ∉ S

private def Cand949 (S : Set ℝ) (x : ℝ) : Prop :=
  x ∉ S ∧ 2*x ∉ S

private def Aim949 (S : Set ℝ) (c : Cardinal.{0}) : Prop :=
  ∃ A ⊆ Sᶜ, c ≤ #A ∧ A+A ⊆ Sᶜ

private structure Rule949 (S : Set ℝ) (F : Filter ℝ) : Prop where
  free : Free949 S
  move {P : ℝ → Prop} (f : ℝ → ℝ) (hf : Function.Injective f) :
    (∀ᶠ x in F, P x) → (∀ᶠ x in F, P (f x))
  thin (P : ℝ → Prop) (v : ℝ → ℝ) (hv : Function.Injective v)
    (can : ∀ x, P x → Cand949 S (v x))
    (ed : ∀ x, P x → ∀ᶠ y in F, P y → v x + v y ∉ S) : ∀ᶠ x in F, ¬P x

variable {S : Set ℝ} {F : Filter ℝ}

/- Regularity lets us discard candidates whose neighborhoods are small. -/

private theorem regular949 {c : Cardinal.{0}} (hc : c.IsRegular) (fs : Free949 S)
    (ha : ¬Aim949 S c) : Rule949 S (cocardinal ℝ hc) where
  free := fs
  move := by
    intro P f hf h
    rw [eventually_cocardinal] at h ⊢
    rw [← mk_image_eq (s := {x | ¬ P (f x)}) hf]
    apply lt_of_le_of_lt _ h
    apply mk_le_mk_of_subset
    rintro _ ⟨x, hx, rfl⟩
    exact hx
  thin := by
    intro P v hv can ed
    let good : Set (Set ℝ) := {A | (∀ x ∈ A, P x) ∧
      ∀ x ∈ A, ∀ y ∈ A, v x + v y ∉ S}
    obtain ⟨A, ⟨hP, hAA⟩, hmax⟩ := zorn_subset good (by
      intro B hB hchain
      refine ⟨⋃₀ B, ⟨?_, ?_⟩, fun t ht ↦ Set.subset_sUnion_of_mem ht⟩
      · rintro x ⟨t, ht, hxt⟩
        exact (hB ht).1 x hxt
      · rintro x ⟨t, ht, hxt⟩ y ⟨u, hu, hyu⟩
        obtain ⟨w, hw, ht', hu'⟩ := hchain.directedOn _ ht _ hu
        exact (hB hw).2 x (ht' hxt) y (hu' hyu))
    have small : #A < c := by
      by_contra! h
      apply ha
      refine ⟨v '' A, ?_, by rwa [mk_image_eq hv], Set.add_subset_iff.mpr ?_⟩
      · rintro _ ⟨x, hx, rfl⟩
        exact (can x (hP x hx)).1
      · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
        exact hAA x hx y hy
    let bad := fun x : A ↦ {y | ¬(P y → v x + v y ∉ S)}
    have small' : #(⋃ x : A, bad x) < c :=
      (card_iUnion_lt_iff_forall_of_isRegular hc small).mpr
        fun x ↦ eventually_cocardinal.mp (ed x (hP x x.prop))
    have cov : {x | ¬¬P x} ⊆ A ∪ ⋃ x : A, bad x := by
      intro x h
      have hx : P x := not_not.mp h
      by_cases h' : x ∈ ⋃ z : A, bad z
      · exact Or.inr h'
      have no : ∀ y ∈ A, v y + v x ∉ S := by
        intro y hy he
        exact h' (Set.mem_iUnion.mpr ⟨⟨y,hy⟩, fun H ↦ H hx he⟩)
      refine Or.inl ((hmax (y := insert x A) ?_ (Set.subset_insert ..)) (Set.mem_insert ..))
      constructor
      · simpa [hx] using hP
      · intro a hax b hbx
        rcases Set.mem_insert_iff.mp hax with rfl | ha <;> rcases Set.mem_insert_iff.mp hbx with rfl | hb
        · simpa only [two_mul] using (can _ hx).2
        · rw [add_comm]; exact no _ hb
        · exact no _ ha
        · exact hAA _ ha _ hb
    exact eventually_cocardinal.mpr ((mk_le_mk_of_subset cov).trans_lt
      ((mk_union_le ..).trans_lt (add_lt_of_lt hc.aleph0_le small small')))

/- Midpoints of red translates are generically red. -/

private theorem midS949 (h : Rule949 S F) (d : ℝ) :
    ∀ᶠ y in F, y ∈ S → y+2*d ∈ S → y+d ∈ S := by
  have he := h.thin (fun y ↦ y ∈ S ∧ y+2*d ∈ S ∧ y+d ∉ S) (· + d)
    (by intros x y hxy; linarith)
    (fun y hy ↦ ⟨hy.2.2, by
      rw [show 2 * (y+d) = y + (y+2*d) by ring]
      exact h.free y hy.1 _ hy.2.1⟩)
    (fun x hx ↦ Eventually.of_forall (fun y hy ↦ by
      rw [show x+d+(y+d) = x+(y+2*d) by ring]
      exact h.free x hx.1 _ hy.2.1))
  filter_upwards [he] with y hy h1 h2
  exact by_contra fun h3 ↦ hy ⟨h1,h2,h3⟩

private theorem disjoint949 (h : Rule949 S F) {d : ℝ} (hd : d ∈ S ∨ -d ∈ S) :
    ∀ y ∈ S, y + d ∉ S := by
  intro y hy
  rcases hd with hd | hd
  · exact h.free _ hy _ hd
  · intro h'
    apply h.free _ h' _ hd
    simpa only [add_neg_cancel_right] using hy

private theorem disjoint2949 (h : Rule949 S F) {d : ℝ} (hd : d ∈ S ∨ -d ∈ S) :
    ∀ᶠ y in F, y ∈ S → y + 2*d ∉ S := by
  filter_upwards [midS949 h d] with y hy h1 h2
  exact disjoint949 h hd y h1 (hy h1 h2)

private theorem disjoint4949 (h : Rule949 S F) {d : ℝ} (hd : d ∈ S ∨ -d ∈ S) :
    ∀ᶠ y in F, y ∈ S → y + 4*d ∉ S := by
  filter_upwards [midS949 h (2*d), disjoint2949 h hd] with y hy hy' h1 h2
  exact hy' h1 (hy h1 (by rwa [show 2 * (2*d) = 4*d by ring]))

/- Forcing three diagonal sums rules out a mixed scaling. -/

private theorem stable949 (h : Rule949 S F) (P : ℝ → Prop) (v : ℝ → ℝ)
    (hv : Function.Injective v) (cb : ∀ x, P x → v x ∉ S)
    (ed : ∀ x, P x → ∀ᶠ y in F, P y → v x + v y ∉ S) :
    ∀ᶠ x in F, P x → 2 * v x ∈ S := by
  have he := h.thin (fun x ↦ P x ∧ 2*v x ∉ S) v hv
    (fun x hx ↦ ⟨cb x hx.1,hx.2⟩)
    (fun x hx ↦ (ed x hx.1).mono (fun y hy hy' ↦ hy hy'.1))
  filter_upwards [he] with x hx hp
  exact by_contra fun hn ↦ hx ⟨hp, hn⟩

private theorem step1949 (h : Rule949 S F) {d : ℝ} (hd : d ∈ S ∨ -d ∈ S) :
    ∀ᶠ y in F, y ∈ S → 2*y + 2*d ∈ S → 4*y + 2*d ∈ S := by
  have hnd : -d ∈ S ∨ -(-d) ∈ S := by simpa using hd.symm
  have he := stable949 h (fun y ↦ y ∈ S ∧ 2*y + 2*d ∈ S) (fun y ↦ 2*y+d)
    (by intros x y hxy; dsimp at hxy; linarith)
    (fun y hy ↦ by
      rw [show 2*y+d = 2*y+2*d + -d by ring]
      exact disjoint949 h hnd _ hy.2)
    (fun x hx ↦ by
      filter_upwards [h.move (fun y ↦ 2*y+2*d) (by intros y z hyz; dsimp at hyz; linarith)
        (disjoint2949 h (Or.inl hx.1))] with y hy hy'
      rw [show 2*x+d+(2*y+d) = 2*y+2*d+2*x by ring]
      exact hy hy'.2)
  filter_upwards [he] with y hy h1 h2
  rw [show 4*y+2*d = 2*(2*y+d) by ring]
  exact hy ⟨h1,h2⟩

private theorem ladder949 (h : Rule949 S F) {d : ℝ} (hd : d ∈ S ∨ -d ∈ S) :
    ∀ᶠ y in F, y ∈ S → 2*y + 2*d ∉ S := by
  have hnd : -d ∈ S ∨ -(-d) ∈ S := by simpa using hd.symm
  let P := fun y ↦ y ∈ S ∧ 2*y + 2*d ∈ S ∧ 4*y + 2*d ∈ S
  have inj : Function.Injective (fun y : ℝ ↦ 4*y+2*d) := by
    intros x y hxy; dsimp at hxy; linarith
  have h1 := stable949 h P (fun y ↦ 4*y+d)
    (by intros x y hxy; dsimp at hxy; linarith)
    (fun y hy ↦ by
      rw [show 4*y+d = 4*y+2*d + -d by ring]
      exact disjoint949 h hnd _ hy.2.2)
    (fun x hx ↦ by
      filter_upwards [h.move _ inj (disjoint4949 h (Or.inl hx.1))] with y hy hy'
      rw [show 4*x+d+(4*y+d) = 4*y+2*d+4*x by ring]
      exact hy hy'.2.2)
  have h2 := stable949 h P (fun y ↦ 4*y+3*d)
    (by intros x y hxy; dsimp at hxy; linarith)
    (fun y hy ↦ by
      rw [show 4*y+3*d = 4*y+2*d+d by ring]
      exact disjoint949 h hd _ hy.2.2)
    (fun x hx ↦ by
      filter_upwards [h.move _ inj (disjoint2949 h (Or.inl hx.2.1))] with y hy hy'
      rw [show 4*x+3*d+(4*y+3*d) = 4*y+2*d+2*(2*x+2*d) by ring]
      exact hy hy'.2.2)
  have inj' : Function.Injective (fun y : ℝ ↦ 2*(4*y+d)) := by
    intros x y hxy; dsimp at hxy; linarith
  filter_upwards [step1949 h hd, h1, h2, h.move _ inj' (disjoint4949 h hd)]
    with y h0 hy hy' hy'' e1 e2
  have hp : P y := ⟨e1,e2,h0 e1 e2⟩
  apply hy'' (hy hp)
  rw [show 2*(4*y+d)+4*d = 2*(4*y+3*d) by ring]
  exact hy' hp

/- The doubled color has generic dyadic invariance and separation. -/

private theorem four949 (h : Rule949 S F) :
    ∀ᶠ y in F, y ∈ S → 4*y ∈ S := by
  have he := stable949 h (· ∈ S) (fun y ↦ 2*y)
    (by intros x y hxy; dsimp at hxy; linarith)
    (fun y hy ↦ by rw [two_mul]; exact h.free y hy y hy)
    (fun x hx ↦ by simpa only [add_comm (2*x)] using ladder949 h (Or.inl hx))
  filter_upwards [he] with y hy hs
  rw [show 4*y = 2*(2*y) by ring]
  exact hy hs

private theorem quarter949 (h : Rule949 S F) :
    ∀ᶠ y in F, y ∈ S → y/4 ∈ S := by
  have he := h.thin (fun y ↦ y ∈ S ∧ y/4 ∉ S) (· / 4)
    (by intros x y hxy; dsimp at hxy; linarith)
    (fun y hy ↦ ⟨hy.2, fun hh ↦ by
      apply h.free _ hh _ hh
      rw [show 2*(y/4)+2*(y/4) = y by ring]
      exact hy.1⟩)
    (fun x hx ↦ by
      filter_upwards [h.move (fun y ↦ x/4+y/4) (by intros y z hyz; dsimp at hyz; linarith)
        (four949 h)] with y hy hy' he'
      apply h.free _ hx.1 _ hy'.1
      rw [show x+y = 4*(x/4+y/4) by ring]
      exact hy he')
  filter_upwards [he] with y hy hs
  exact by_contra fun hn ↦ hy ⟨hs,hn⟩

private def C949 (S : Set ℝ) (x : ℝ) := x ∈ S ∨ 2*x ∈ S

private theorem double949 (h : Rule949 S F) :
    ∀ᶠ y in F, C949 S y → C949 S (2*y) := by
  filter_upwards [four949 h] with y hy hs
  rcases hs with hs | hs
  · exact Or.inr (by rw [show 2*(2*y) = 4*y by ring]; exact hy hs)
  · exact Or.inl hs

private theorem half949 (h : Rule949 S F) :
    ∀ᶠ y in F, C949 S y → C949 S (y/2) := by
  filter_upwards [h.move (2*·) (by intros x y hxy; linarith) (quarter949 h)] with y hy hs
  rcases hs with hs | hs
  · exact Or.inr (by rwa [show 2*(y/2) = y by ring])
  · exact Or.inl (by rw [show y/2 = 2*y/4 by ring]; exact hy hs)

private theorem shift949 (h : Rule949 S F) {d : ℝ} (hd : d ∈ S) :
    ∀ᶠ y in F, C949 S y → ¬C949 S (y+d) := by
  filter_upwards [ladder949 h (Or.inl hd),
      h.move (· + d) (by intros x y hxy; linarith)
        (ladder949 h (d := -d) (Or.inr (by simpa using hd))),
      h.move (2*·) (by intros x y hxy; linarith)
        (disjoint2949 h (Or.inl hd))] with y h1 h2 h3 hy hy'
  rcases hy with hy | hy <;> rcases hy' with hy' | hy'
  · exact h.free y hy d hd hy'
  · exact h1 hy (by rwa [← mul_add])
  · exact h2 hy' (by rw [show 2*(y+d)+2*(-d) = 2*y by ring]; exact hy)
  · exact h3 hy (by rwa [← mul_add])

private theorem separate949 (h : Rule949 S F) {d : ℝ} (hd : C949 S d) :
    ∀ᶠ y in F, C949 S y → ¬C949 S (y+d) := by
  rcases hd with hd | hd
  · exact shift949 h hd
  filter_upwards [double949 h,
      h.move (· + d) (by intros x y hxy; linarith) (double949 h),
      h.move (2*·) (by intros x y hxy; linarith) (shift949 h hd)]
    with y h1 h2 h3 hy hy'
  apply h3 (h1 hy)
  rw [← mul_add]
  exact h2 hy'

/- Midpoints, affine extension, and division by positive integers. -/

private theorem cand949 {x : ℝ} (hx : ¬C949 S x) : Cand949 S x :=
  ⟨fun h ↦ hx (.inl h),fun h ↦ hx (.inr h)⟩

private theorem mid949 (h : Rule949 S F) (d : ℝ) :
    ∀ᶠ y in F, C949 S y → C949 S (y+d) → C949 S (y+d/2) := by
  have he := h.thin (fun y ↦ C949 S y ∧ C949 S (y+d) ∧ ¬C949 S (y+d/2)) (· + d/2)
    (by intros x y hxy; linarith) (fun _ hy ↦ cand949 hy.2.2)
    (fun x hx ↦ by
      filter_upwards [separate949 h hx.2.1] with y hy hy' hm
      apply hy hy'.1
      rw [show y+(x+d) = x+d/2+(y+d/2) by ring]
      exact Or.inl hm)
  filter_upwards [he] with y hy h1 h2
  exact by_contra fun h3 ↦ hy ⟨h1,h2,h3⟩

private theorem twice949 (h : Rule949 S F) (d : ℝ) :
    ∀ᶠ y in F, C949 S y → C949 S (y+d) → C949 S (y+2*d) := by
  have he := h.thin (fun y ↦ C949 S y ∧ C949 S (y+d) ∧ C949 S (y/2/2) ∧
      ¬C949 S (y+2*d)) (· + 2*d)
    (by intros x y hxy; linarith) (fun _ hy ↦ cand949 hy.2.2.2)
    (fun x hx ↦ by
      filter_upwards [mid949 h (x+4*d), mid949 h ((x+4*d)/2),
        h.move (· + d) (by intros u v huv; linarith) (separate949 h hx.2.2.1)]
        with y hm hm' hs hy he
      apply hs hy.2.1
      rw [show y+d+x/2/2 = y+(x+4*d)/2/2 by ring]
      apply hm' hy.1
      apply hm hy.1
      rw [show y+(x+4*d) = x+2*d+(y+2*d) by ring]
      exact Or.inl he)
  filter_upwards [he, half949 h, h.move (· / 2) (by intros u v huv; linarith) (half949 h)]
    with y hy h1 h2 h3 h4
  exact by_contra fun h5 ↦ hy ⟨h3,h4,h2 (h1 h3),h5⟩

private theorem affine949 (h : Rule949 S F) (d : ℝ) (m : ℕ) :
    ∀ᶠ y in F, C949 S y → C949 S (y+d) → C949 S (y+m*d) := by
  induction m with
  | zero => exact Eventually.of_forall fun y hy _ ↦ by simpa using hy
  | succ m ih =>
    filter_upwards [twice949 h d,
      h.move (· + d) (by intros u v huv; linarith) ih] with y h1 h2 hy hy'
    rw [show y+↑(m+1)*d = y+d+m*d by push_cast; ring]
    apply h2 hy'
    rw [show y+d+d = y+2*d by ring]
    exact h1 hy hy'

private theorem far949 (h : Rule949 S F) {d : ℝ} {m : ℕ} (hd : C949 S (m*d)) :
    ∀ᶠ y in F, C949 S y → ¬C949 S (y+d) := by
  filter_upwards [affine949 h d m, separate949 h hd] with y h1 h2 hy hy'
  exact h2 hy (h1 hy hy')

private theorem mixed949 (h : Rule949 S F) (d : ℝ) (m : ℕ) :
    ∀ᶠ y in F, C949 S (m*y) → C949 S (y+d) → C949 S y := by
  have he := h.thin (fun y ↦ C949 S (m*y) ∧ C949 S (y+d) ∧ ¬C949 S (y+d/2)) (· + d/2)
    (by intros x y hxy; linarith) (fun _ hy ↦ cand949 hy.2.2)
    (fun x hx ↦ by
      filter_upwards [h.move (· + d) (by intros u v huv; linarith) (far949 h hx.1)]
        with y hy hy' hm
      apply hy hy'.2.1
      rw [show y+d+x = x+d/2+(y+d/2) by ring]
      exact Or.inl hm)
  filter_upwards [he, h.move (· + d) (by intros u v huv; linarith)
    (twice949 h (-(d/2)))] with y hy h0 h1 h2
  have hm : C949 S (y+d/2) := by_contra fun hn ↦ hy ⟨h1,h2,hn⟩
  have h3 := h0 h2 (by rwa [show y+d+-(d/2) = y+d/2 by ring])
  rwa [show y+d+2*(-(d/2)) = y by ring] at h3

private theorem divide949 (h : Rule949 S F) (m : ℕ) :
    ∀ᶠ y in F, C949 S (m*y) → C949 S y := by
  have he := h.thin (fun y ↦ C949 S (m*y) ∧ ¬C949 S y) id Function.injective_id
    (fun _ hy ↦ cand949 hy.2)
    (fun x _ ↦ by
      filter_upwards [mixed949 h x m] with y hy hy' hm
      exact hy'.2 (hy hy'.1 (Or.inl (by rw [add_comm]; exact hm))))
  filter_upwards [he] with y hy h1
  exact by_contra fun h2 ↦ hy ⟨h1,h2⟩

/- Schur on five terms and the final contradiction. -/

private theorem noFive949 (h : Rule949 S F) (y : ℝ) (h1 : C949 S y)
    (h2 : C949 S (2*y)) (h3 : C949 S (3*y)) (h4 : C949 S (4*y))
    (h5 : C949 S (5*y)) : False := by
  have self : ∀ x ∈ S, 2*x ∉ S := fun x hx ↦ by
    rw [two_mul]; exact h.free _ hx _ hx
  by_cases hy : y ∈ S
  · have u2 := self y hy
    have u4 : 4*y ∈ S := by
      rw [show 4*y = 2*(2*y) by ring]
      exact Or.resolve_left h2 u2
    have u3 : 3*y ∉ S := by
      intro h3'
      apply h.free _ hy _ h3'
      rwa [show y+3*y = 4*y by ring]
    have u5 : 5*y ∉ S := by
      rw [show 5*y = y+4*y by ring]
      exact h.free _ hy _ u4
    apply h.free _ u4 _ (Or.resolve_left h3 u3)
    rw [show 4*y+2*(3*y) = 2*(5*y) by ring]
    exact Or.resolve_left h5 u5
  · have u2 := Or.resolve_left h1 hy
    have u4 : 4*y ∉ S := by
      rw [show 4*y = 2*(2*y) by ring]
      exact self _ u2
    have u8 := Or.resolve_left h4 u4
    have u6 : 2*(3*y) ∉ S := by
      intro h3'
      apply h.free _ u2 _ h3'
      rwa [show 2*y+2*(3*y) = 2*(4*y) by ring]
    have u10 : 2*(5*y) ∉ S := by
      rw [show 2*(5*y) = 2*y+2*(4*y) by ring]
      exact h.free _ u2 _ u8
    apply h.free _ u2 _ (Or.resolve_right h3 u6)
    rw [show 2*y+3*y = 5*y by ring]
    exact Or.resolve_right h5 u10

private theorem vanish949 (h : Rule949 S F) :
    ∀ᶠ y in F, ¬C949 S y := by
  have h' : ∀ᶠ y in F, ¬C949 S (60*y) := by
    filter_upwards [divide949 h 60,
      h.move (2*·) (by intros x y hxy; linarith) (divide949 h 30),
      h.move (3*·) (by intros x y hxy; linarith) (divide949 h 20),
      h.move (4*·) (by intros x y hxy; linarith) (divide949 h 15),
      h.move (5*·) (by intros x y hxy; linarith) (divide949 h 12)]
      with y h1 h2 h3 h4 h5 hy
    apply noFive949 h y
    · apply h1; convert hy using 1; norm_num
    · apply h2; convert hy using 1; norm_num; ring
    · apply h3; convert hy using 1; norm_num; ring
    · apply h4; convert hy using 1; norm_num; ring
    · apply h5; convert hy using 1; norm_num; ring
  filter_upwards [h.move (· / 60) (by intros u v huv; linarith) h'] with y hy
  rwa [show 60*(y/60) = y by ring] at hy

private theorem impossible949 (h : Rule949 S F) : ∀ᶠ _ in F, False := by
  have he := h.thin (fun y ↦ ¬C949 S y) id Function.injective_id
    (fun _ ↦ cand949)
    (fun x _ ↦ by
      filter_upwards [h.move (x+·) (by intros u v huv; linarith) (vanish949 h)]
        with y hy _ hh
      exact hy (Or.inl hh))
  filter_upwards [he, vanish949 h] with x h1 h2
  exact h1 h2

theorem erdos949_regular {c : Cardinal.{0}} (hc : c.IsRegular) (hr : c ≤ 𝔠)
    (S : Set ℝ) (fs : ∀ x ∈ S, ∀ y ∈ S, x+y ∉ S) :
    ∃ A ⊆ Sᶜ, c ≤ #A ∧ A+A ⊆ Sᶜ := by
  change Aim949 S c
  by_contra ha
  have he := impossible949 (regular949 hc fs ha)
  have hs := eventually_cocardinal.mp he
  simp [mk_real, not_lt.mpr hr] at hs

theorem erdos949_of_regular_continuum (hc : Cardinal.IsRegular.{0} 𝔠) :
    ∀ S : Set ℝ, (∀ a ∈ S, ∀ b ∈ S, a+b ∉ S) →
      ∃ A ⊆ Sᶜ, #A = 𝔠 ∧ A+A ⊆ Sᶜ := by
  intro S hs
  obtain ⟨A,hA,hc',hAA⟩ := erdos949_regular hc le_rfl S hs
  refine ⟨A,hA,le_antisymm ?_ hc',hAA⟩
  simpa only [mk_real] using mk_set_le A

end OpenProblemsAttempt
#print axioms OpenProblemsAttempt.erdos949_regular
#print axioms OpenProblemsAttempt.erdos949_of_regular_continuum
