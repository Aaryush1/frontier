import FormalConjectures.Wikipedia.UnionClosed

/-!
# Necessary conditions for a minimum counterexample to Frankl's conjecture

The final theorem starts with failure of the exact rational-frequency predicate
in the pinned module. Choose a counterexample of minimum size, then minimum
support, and take a least frequent active point x. For every active y ≠ x
such that at most (N+1)/2 rows meet {x,y}, retain the disjunction x ∨ y
as a new column while dropping x. The lost rows form a union-closed family
D of lower endpoints of x-edges containing all these y.

We show that D has at least five rows and hits every active point except x at
least twice. The main step rules out degree one on D by deleting a controlled
initial segment before taking the quotient. This is a necessary condition,
not a proof or a disproof of the conjecture.
-/

open Finset UnionClosed
namespace FranklQuotient
universe u
variable {n : Type u} [DecidableEq n] {A : Finset (Finset n)} {S T M J : Finset n} {x y z : n}
def deg (A : Finset (Finset n)) (y : n) := (A.filter (y ∈ ·)).card
def together (A : Finset (Finset n)) (x y : n) :=
  (A.filter fun U ↦ x ∈ U ∨ y ∈ U).card

/-- The lower endpoints of the x-edges whose lower endpoint contains J. -/
def edge (A : Finset (Finset n)) (x : n) (J : Finset n) :=
  A.filter fun U ↦ x ∉ U ∧ insert x U ∈ A ∧ J ⊆ U

/-- Delete x, and preserve an indicator for each disjunction x or j, j in J. -/
def recode (x : n) (J U : Finset n) : Finset (n ⊕ n) :=
  (U.erase x).disjSum (J.filter fun j ↦ x ∈ U ∨ j ∈ U)

lemma left_code : Sum.inl y ∈ recode x J S ↔ y ≠ x ∧ y ∈ S := by simp [recode]
lemma right_code : Sum.inr y ∈ recode x J S ↔ y ∈ J ∧ (x ∈ S ∨ y ∈ S) := by simp [recode]

lemma preserves (uc : IsUnionClosed A) (x : n) (J : Finset n) :
    IsUnionClosed (A.image (recode x J)) := by
  intro X hX Y hY
  obtain ⟨S,hs,rfl⟩ := mem_image.mp hX
  obtain ⟨T,ht,rfl⟩ := mem_image.mp hY
  refine mem_image.mpr ⟨S ∪ T,uc _ hs _ ht,?_⟩
  ext z
  cases z <;> simp only [mem_union,left_code,right_code] <;> tauto

lemma edge_sub : edge A x J ⊆ A := filter_subset _ _

lemma edge_up (uc : IsUnionClosed A) (hp : S ∈ edge A x J) (ht : T ∈ A) (hv : x ∉ T) :
    S ∪ T ∈ edge A x J := by
  obtain ⟨hs,hu,hi,hj⟩ := mem_filter.mp hp
  refine mem_filter.mpr ⟨uc _ hs _ ht,by simp [hu,hv],?_,hj.trans subset_union_left⟩
  rw [← insert_union]
  exact uc _ hi _ ht

lemma collapse (hp : S ∈ edge A x J) : recode x J (insert x S) = recode x J S := by
  obtain ⟨hs,hx,hi,hj⟩ := mem_filter.mp hp
  ext z
  cases z with
  | inl a => simp only [left_code,mem_insert]; tauto
  | inr a =>
    simp only [right_code,mem_insert]
    exact ⟨fun h ↦ ⟨h.1,Or.inr (hj h.1)⟩,fun h ↦ ⟨h.1,Or.inl (Or.inl trivial)⟩⟩

lemma recode_restrict (A : Finset (Finset n)) (x : n) (J : Finset n) :
    A.image (recode x J) = (A \ edge A x J).image (recode x J) := by
  refine subset_antisymm ?_ (image_mono _ sdiff_subset)
  intro p h
  obtain ⟨X,hx,rfl⟩ := mem_image.mp h
  by_cases hh : X ∈ edge A x J
  · have htop := (mem_filter.mp hh).2.2.1
    have hne : insert x X ∉ edge A x J := fun h' ↦
      (mem_filter.mp h').2.1 (mem_insert_self _ _)
    exact mem_image.mpr ⟨insert x X,Finset.mem_sdiff.mpr ⟨htop,hne⟩,collapse hh⟩
  exact mem_image.mpr ⟨X,Finset.mem_sdiff.mpr ⟨hx,hh⟩,rfl⟩

lemma recode_inj (A : Finset (Finset n)) (x : n) (J : Finset n) :
    Set.InjOn (recode x J) (↑(A \ edge A x J)) := by
  have avoid (P Q : Finset n) (hp : P ∈ A \ edge A x J) (hq : Q ∈ A \ edge A x J)
      (h : recode x J P = recode x J Q) (hx : x ∈ Q) : x ∈ P := by
    by_contra hh
    apply (Finset.mem_sdiff.mp hp).2
    refine mem_filter.mpr ⟨(Finset.mem_sdiff.mp hp).1,hh,?_,?_⟩
    · suffices h' : insert x P = Q by rw [h']; exact (Finset.mem_sdiff.mp hq).1
      ext a
      by_cases ha : a = x
      · simp [ha,hx]
      · simpa only [left_code,mem_insert,ha,Ne, false_or,not_false_eq_true,true_and]
          using (show Sum.inl a ∈ recode x J P ↔ Sum.inl a ∈ recode x J Q by rw [h])
    intro j hj
    have ha : Sum.inr j ∈ recode x J P := by
      rw [h]; exact right_code.mpr ⟨hj,Or.inl hx⟩
    exact (right_code.mp ha).2.resolve_left hh
  intro P hp Q hq h
  ext a
  by_cases ha : a = x
  · subst a; exact ⟨avoid Q P hq hp h.symm,avoid P Q hp hq h⟩
  simpa only [left_code,ha,Ne,not_false_eq_true,true_and]
    using (show Sum.inl a ∈ recode x J P ↔ Sum.inl a ∈ recode x J Q by rw [h])

lemma card_recode (A : Finset (Finset n)) (x : n) (J : Finset n) :
    (A.image (recode x J)).card + (edge A x J).card = A.card := by
  rw [recode_restrict,card_image_of_injOn (recode_inj A x J)]
  exact card_sdiff_add_card_eq_card edge_sub

lemma recode_count (A : Finset (Finset n)) (x : n) (J : Finset n) (v : n ⊕ n) :
    deg (A.image (recode x J)) v +
      ((edge A x J).filter (fun S ↦ v ∈ recode x J S)).card =
    (A.filter (fun S ↦ v ∈ recode x J S)).card := by
  unfold deg
  rw [recode_restrict,filter_image]
  have inj := recode_inj A x J
  rw [card_image_of_injOn (inj.mono (coe_subset.mpr (filter_subset _ _)))]
  have eq : ((A \ edge A x J).filter fun S ↦ v ∈ recode x J S) =
      (A.filter fun S ↦ v ∈ recode x J S) \
        ((edge A x J).filter fun S ↦ v ∈ recode x J S) := by
    ext s
    simp only [mem_filter,Finset.mem_sdiff]; tauto
  rw [eq]
  exact card_sdiff_add_card_eq_card (filter_subset_filter _ edge_sub)

/-- The smallest-obstruction property, allowing additional ground labels. -/
def minimal (A : Finset (Finset n)) : Prop :=
  ∀ B : Finset (Finset (n ⊕ n)), B.card < A.card → IsUnionClosed B → B ≠ {∅} →
    ∃ v, B.card ≤ 2 * deg B v

/-- The full ground set is M + x. The row M omitting x is present. -/
structure Core (A : Finset (Finset n)) (x : n) (M : Finset n) : Prop where
  uc : IsUnionClosed A
  min : minimal A
  rare : ∀ y, 2 * deg A y < A.card
  xout : x ∉ M
  mne : M.Nonempty
  low : M ∈ A
  high : insert x M ∈ A
  sub : ∀ S ∈ A, S ⊆ insert x M

lemma Core.topEdge (c : Core A x M) (hJ : J ⊆ M) : M ∈ edge A x J :=
  mem_filter.mpr ⟨c.low,c.xout,c.high,hJ⟩

lemma Core.left (c : Core A x M) (hJ : J ⊆ M) {y : n}
    (h : (A.image (recode x J)).card ≤ 2 * deg (A.image (recode x J)) (.inl y)) :
    y ∈ M ∧ A.card + 2*deg (edge A x J) y ≤ 2*deg A y + (edge A x J).card := by
  have ht := c.topEdge hJ
  have ht' : 0 < (A.image (recode x J)).card := card_pos.mpr
    ⟨_,mem_image_of_mem _ c.high⟩
  have hv : 0 < deg (A.image (recode x J)) (.inl y) := by omega
  obtain ⟨V,hV⟩ := card_pos.mp hv
  obtain ⟨hV',hv'⟩ := mem_filter.mp hV
  obtain ⟨S,hs,rfl⟩ := mem_image.mp hV'
  obtain ⟨hne,hy⟩ := left_code.mp hv'
  have hym : y ∈ M := (mem_insert.mp (c.sub _ hs hy)).resolve_left hne
  have v := recode_count A x J (.inl y)
  simp only [left_code,Ne,hne,not_false_eq_true,true_and] at v
  have w := card_recode A x J
  refine ⟨hym,?_⟩
  change deg _ _ + deg (edge A x J) y = deg A y at v
  omega

lemma Core.right (c : Core A x M) {y : n}
    (h : (A.image (recode x J)).card ≤ 2 * deg (A.image (recode x J)) (.inr y)) :
    y ∈ J ∧ A.card + (edge A x J).card ≤ 2*together A x y := by
  have ht' : 0 < (A.image (recode x J)).card := card_pos.mpr
    ⟨_,mem_image_of_mem _ c.high⟩
  have hv : 0 < deg (A.image (recode x J)) (.inr y) := by omega
  obtain ⟨V,hV⟩ := card_pos.mp hv
  obtain ⟨hV',hv'⟩ := mem_filter.mp hV
  obtain ⟨S,hs,rfl⟩ := mem_image.mp hV'
  have hy := (right_code.mp hv').1
  have v := recode_count A x J (.inr y)
  simp only [right_code,hy,true_and] at v
  have eq : ((edge A x J).filter fun T ↦ x ∈ T ∨ y ∈ T) = edge A x J :=
    filter_true_of_mem (fun _ ht ↦ Or.inr ((mem_filter.mp ht).2.2.2 hy))
  rw [eq] at v
  change deg _ _ + _ = together A x y at v
  have w := card_recode A x J
  exact ⟨hy,by omega⟩

lemma Core.obstruction (c : Core A x M) (hJ : J ⊆ M)
    (bound : ∀ y ∈ J, 2*together A x y < A.card + (edge A x J).card) :
    ∃ y ∈ M, y ∉ J ∧
      A.card + 2*deg (edge A x J) y ≤ 2*deg A y + (edge A x J).card := by
  let B := A.image (recode x J)
  have smaller : B.card < A.card := by
    have ht : 0 < (edge A x J).card := card_pos.mpr ⟨M,c.topEdge hJ⟩
    have w := card_recode A x J
    unfold B
    omega
  have bne : B ≠ {∅} := by
    intro he
    obtain ⟨a,ha⟩ := c.mne
    have h : recode x J M ∈ B := mem_image_of_mem _ c.low
    rw [he,mem_singleton] at h
    have h' : Sum.inl a ∈ recode x J M := left_code.mpr ⟨by
      rintro rfl
      exact c.xout ha,ha⟩
    simp [h] at h'
  obtain ⟨y,hy⟩ := c.min B smaller (preserves c.uc x J) bne
  have impossible : ∀ y : n, ¬ B.card ≤ 2 * deg B (.inr y) := by
    intro y h
    obtain ⟨hj,h'⟩ := c.right h
    exact (bound _ hj).not_ge h'
  cases y with
  | inr y => exact False.elim (impossible y hy)
  | inl y =>
    obtain ⟨hym,v⟩ := c.left hJ hy
    refine ⟨y,hym,fun hj ↦ impossible y (hy.trans (Nat.mul_le_mul_left _ ?_)),v⟩
    unfold deg
    apply card_le_card
    intro V hV
    obtain ⟨hV',hv⟩ := mem_filter.mp hV
    obtain ⟨S,hs,rfl⟩ := mem_image.mp hV'
    exact mem_filter.mpr ⟨hV',right_code.mpr ⟨hj,Or.inr (left_code.mp hv).2⟩⟩

lemma Core.three (c : Core A x M) (hJ : J ⊆ M)
    (bound : ∀ y ∈ J, 2*together A x y < A.card + (edge A x J).card) :
    3 ≤ (edge A x J).card := by
  obtain ⟨y,hym,_,h⟩ := c.obstruction hJ bound
  have hy : 0 < deg (edge A x J) y :=
    card_pos.mpr ⟨M,mem_filter.mpr ⟨c.topEdge hJ,hym⟩⟩
  have := c.rare y
  omega

def cheap (A : Finset (Finset n)) (x : n) (M : Finset n) :=
  M.filter (fun y ↦ 2*together A x y ≤ A.card)

lemma Core.cheap_hit (c : Core A x M) :
    3 ≤ (edge A x (cheap A x M)).card := by
  have h : cheap A x M ⊆ M := filter_subset _ _
  refine c.three h fun y hy ↦ ?_
  have := (mem_filter.mp hy).2
  have : 0 < (edge A x (cheap A x M)).card :=
    card_pos.mpr ⟨M,c.topEdge h⟩
  omega

/-- A column inclusion on D propagates to the x-free part of A, provided
that some member of D misses z. -/
lemma propagate (uc : IsUnionClosed A) (hs : S ∈ edge A x J) (hz : z ∉ S)
    (incl : ∀ T ∈ edge A x J, y ∈ T → z ∈ T) :
    ∀ U ∈ A, x ∉ U → y ∈ U → z ∈ U := by
  intro U hu huh hy
  have h := incl (S ∪ U) (edge_up uc hs hu huh) (mem_union_right _ hy)
  exact (mem_union.mp h).resolve_left hz

/-- All y-rows and all upper endpoints of edges avoiding y contribute. -/
lemma count_upper (hne : y ≠ x)
    (incl : ∀ U ∈ A, x ∉ U → y ∈ U → z ∈ U) (J : Finset n) :
    deg A y + (edge A x J).card ≤ together A x z + deg (edge A x J) y := by
  let P := A.filter fun U ↦ y ∈ U
  let C := (edge A x J).filter fun U ↦ y ∉ U
  let Q := C.image (insert x)
  have hd : Disjoint P Q := by
    apply disjoint_left.mpr
    intro U hU hV
    obtain ⟨V,hv,rfl⟩ := mem_image.mp hV
    have h := mem_insert.mp (mem_filter.mp hU).2
    exact (mem_filter.mp hv).2 (h.resolve_left hne)
  have inj : Set.InjOn (fun U : Finset n ↦ insert x U) (↑C : Set (Finset n)) := by
    intro U hU V hV e
    have hu := (mem_filter.mp (mem_filter.mp hU).1).2.1
    have hv := (mem_filter.mp (mem_filter.mp hV).1).2.1
    have := congrArg (fun T ↦ erase T x) e
    simpa only [erase_insert hu,erase_insert hv] using this
  have sub : P ∪ Q ⊆ A.filter (fun T ↦ x ∈ T ∨ z ∈ T) := by
    intro U hU
    rcases mem_union.mp hU with h|h
    · obtain ⟨hA,hy⟩ := mem_filter.mp h
      exact mem_filter.mpr ⟨hA,or_iff_not_imp_left.mpr fun hx ↦ incl U hA hx hy⟩
    obtain ⟨V,hv,rfl⟩ := mem_image.mp h
    exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hv).1).2.2.1,Or.inl (mem_insert_self _ _)⟩
  have w := card_le_card sub
  rw [card_union_of_disjoint hd,show Q.card = C.card from card_image_of_injOn inj] at w
  change deg A y + C.card ≤ together A x z at w
  have v : deg (edge A x J) y + C.card = (edge A x J).card :=
    card_filter_add_card_filter_not (fun T ↦ y ∈ T)
  omega

/-- A y-column obstruction forces a gap in the x/z disjunction count
whenever y implies z on D but z is not constant on D. -/
lemma Core.gap (c : Core A x M) (hym : y ∈ M)
    (w : A.card + 2*deg (edge A x J) y ≤ 2*deg A y + (edge A x J).card)
    (hs : S ∈ edge A x J) (hz : z ∉ S)
    (incl : ∀ T ∈ edge A x J, y ∈ T → z ∈ T) :
    A.card + (edge A x J).card ≤ 2 * together A x z := by
  have hne : y ≠ x := by rintro rfl; exact c.xout hym
  have := count_upper hne (propagate c.uc hs hz incl) J
  omega

/-- In particular, if there are at most four edges, then *every*
nonconstant column on D has a large disjunction count. -/
lemma Core.gap_four (c : Core A x M) (hJ : J ⊆ M)
    (bound : ∀ y ∈ J, 2*together A x y < A.card + (edge A x J).card)
    (size : (edge A x J).card ≤ 4)
    (hzm : z ∈ M) (hs : S ∈ edge A x J) (hz : z ∉ S) :
    A.card + (edge A x J).card ≤ 2 * together A x z := by
  obtain ⟨y,hym,_,h⟩ := c.obstruction hJ bound
  refine c.gap hym h hs hz ?_
  have ht : M ∈ (edge A x J).filter (fun U ↦ y ∈ U) :=
    mem_filter.mpr ⟨c.topEdge hJ,hym⟩
  have vp : 0 < deg (edge A x J) y := card_pos.mpr ⟨M,ht⟩
  have := c.rare y
  have eq : deg (edge A x J) y = 1 := by omega
  obtain ⟨U,hU⟩ := card_eq_one.mp eq
  rw [hU,mem_singleton] at ht
  intro T hT hy
  have h' : T ∈ (edge A x J).filter (fun U ↦ y ∈ U) := mem_filter.mpr ⟨hT,hy⟩
  rw [hU,mem_singleton] at h'
  rwa [h',← ht]

variable {R P : Finset (Finset n)}

lemma initial (P : Finset (Finset n)) (k : ℕ) (hk : k ≤ P.card) :
    ∃ R ⊆ P, R.card = k ∧ ∀ U ∈ R, ∀ V ∈ P, V ⊆ U → V ∈ R := by
  induction k with
  | zero => exact ⟨∅,empty_subset _,rfl,by simp⟩
  | succ k ih =>
    obtain ⟨R,hr,hk',hdown⟩ := ih (by omega)
    have h := card_sdiff_add_card_eq_card hr
    obtain ⟨S,hs,hle⟩ := exists_min_image (P \ R) card (card_pos.mp (by omega))
    obtain ⟨hs',hs''⟩ := Finset.mem_sdiff.mp hs
    refine ⟨insert S R,insert_subset hs' hr,by rw [card_insert_of_notMem hs'',hk'],?_⟩
    intro U hu V hv hvu
    rcases mem_insert.mp hu with rfl|h
    · by_cases e : V = U
      · exact mem_insert.mpr (Or.inl e)
      apply mem_insert_of_mem
      by_contra hh
      exact (card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hvu,e⟩)).not_ge
        (hle V (Finset.mem_sdiff.mpr ⟨hv,hh⟩))
    exact mem_insert_of_mem (hdown U h V hv hvu)

def slice (A : Finset (Finset n)) (x y : n) :=
  A.filter (fun U ↦ x ∉ U ∧ y ∈ U)

lemma slice_count (A : Finset (Finset n)) (x y : n) :
    deg A x + (slice A x y).card = together A x y := by
  have eq : (A.filter fun T ↦ x ∈ T ∨ y ∈ T) = (A.filter (x ∈ ·)) ∪ slice A x y := by
    ext T
    simp only [mem_union,mem_filter,slice]
    tauto
  unfold together deg
  rw [eq,card_union_of_disjoint]
  exact disjoint_left.mpr fun T h k ↦ (mem_filter.mp k).2.1 (mem_filter.mp h).2

lemma small_remove (c : Core A x M)
    (k : ℕ) (hk : k < (slice A x y).card) :
    ∃ R ⊆ slice A x y, R.card = k ∧ M ∉ R ∧ IsUnionClosed (A \ R) := by
  obtain ⟨R,hR,he,hdown⟩ := initial (slice A x y) k hk.le
  refine ⟨R,hR,he,?_,?_⟩
  · intro hm
    have h : slice A x y ⊆ R := by
      intro U hu
      obtain ⟨ha,hx,_⟩ := mem_filter.mp hu
      apply hdown M hm U hu
      intro t ht
      exact (mem_insert.mp (c.sub _ ha ht)).resolve_left (by rintro rfl; exact hx ht)
    have := card_le_card h
    omega
  intro U hu V hv
  obtain ⟨ha,hb⟩ := Finset.mem_sdiff.mp hu
  obtain ⟨ha',hb'⟩ := Finset.mem_sdiff.mp hv
  refine Finset.mem_sdiff.mpr ⟨c.uc _ ha _ ha',fun h ↦ ?_⟩
  obtain ⟨_,hx,hy⟩ := mem_filter.mp (hR h)
  rcases mem_union.mp hy with hy|hy
  · exact hb (hdown _ h U (mem_filter.mpr ⟨ha,fun hx' ↦ hx (mem_union_left _ hx'),hy⟩)
      subset_union_left)
  exact hb' (hdown _ h V (mem_filter.mpr ⟨ha',fun hx' ↦ hx (mem_union_right _ hx'),hy⟩)
      subset_union_right)

lemma keep_edges (hR : R ⊆ slice A x y) (hm : M ∉ R)
    (single : ∀ T ∈ edge A x J, y ∈ T → T = M) :
    edge (A \ R) x J = edge A x J := by
  apply subset_antisymm
  · intro U hu
    obtain ⟨ha,hx,ht,hj⟩ := mem_filter.mp hu
    exact mem_filter.mpr ⟨(Finset.mem_sdiff.mp ha).1,hx,(Finset.mem_sdiff.mp ht).1,hj⟩
  intro U hu
  obtain ⟨ha,hx,ht,hj⟩ := mem_filter.mp hu
  have low : U ∉ R := by
    intro h
    exact hm ((single U hu (mem_filter.mp (hR h)).2.2) ▸ h)
  have high : insert x U ∉ R := fun h ↦ (mem_filter.mp (hR h)).2.1 (mem_insert_self _ _)
  exact mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨ha,low⟩,hx,Finset.mem_sdiff.mpr ⟨ht,high⟩,hj⟩

lemma deg_diff (hR : R ⊆ A) (z : n) : deg (A \ R) z + deg R z = deg A z := by
  have eq : (A \ R).filter (z ∈ ·) = (A.filter (z ∈ ·)) \ (R.filter (z ∈ ·)) := by
    ext U; simp only [mem_filter,Finset.mem_sdiff]; tauto
  unfold deg; rw [eq]
  exact card_sdiff_add_card_eq_card (filter_subset_filter _ hR)

/-- A second deletion can be made *before* taking the quotient.
Every surviving column must then be checked against the total loss. -/
lemma Core.impossible (c : Core A x M)
    (hR : R ⊆ A) (hm : M ∉ R) (uc : IsUnionClosed (A \ R))
    (same : edge (A \ R) x J = edge A x J)
    (size : R.card + 2 ≤ (edge A x J).card)
    (large : ∀ z ∈ M, 2*deg A z + R.card + (edge A x J).card <
      A.card + 2*(deg R z + deg (edge A x J) z))
    (bound : ∀ z ∈ J, 2*together A x z ≤ A.card + 1) : False := by
  let B := (A \ R).image (recode x J)
  have e := card_recode (A \ R) x J
  rw [same] at e
  change B.card + _ = _ at e
  have ar := card_sdiff_add_card_eq_card hR
  have smaller : B.card < A.card := by omega
  have hM : recode x J M ∈ B := mem_image_of_mem _ (Finset.mem_sdiff.mpr ⟨c.low,hm⟩)
  have hb : B ≠ {∅} := by
    intro h
    obtain ⟨a,ha⟩ := c.mne
    have hm' : Sum.inl a ∈ recode x J M := left_code.mpr
      ⟨by rintro rfl; exact c.xout ha,ha⟩
    rw [h,mem_singleton] at hM
    simp [hM] at hm'
  obtain ⟨v,hv⟩ := c.min B smaller (preserves uc x J) hb
  have bp : 0 < B.card := card_pos.mpr ⟨_,hM⟩
  have vp : 0 < deg B v := by omega
  obtain ⟨V,hV⟩ := card_pos.mp vp
  obtain ⟨hV',hv'⟩ := mem_filter.mp hV
  obtain ⟨U,hu,rfl⟩ := mem_image.mp hV'
  have w := recode_count (A \ R) x J v
  rw [same] at w
  cases v with
  | inl z =>
    obtain ⟨hne,hzu⟩ := left_code.mp hv'
    have hzm := (mem_insert.mp (c.sub U (Finset.mem_sdiff.mp hu).1 hzu)).resolve_left hne
    simp only [left_code,Ne,hne,not_false_eq_true,true_and] at w
    change deg B (.inl z) + deg (edge A x J) z = deg (A \ R) z at w
    have := c.rare z
    have := large z hzm
    have := deg_diff hR z
    omega
  | inr z =>
    have hz := (right_code.mp hv').1
    simp only [right_code,hz,true_and] at w
    have eq : ((edge A x J).filter fun T ↦ x ∈ T ∨ z ∈ T) = edge A x J :=
      filter_true_of_mem (fun _ ht ↦ Or.inr ((mem_filter.mp ht).2.2.2 hz))
    rw [eq] at w
    change deg B (.inr z) + _ = together (A \ R) x z at w
    have low : together (A \ R) x z ≤ together A x z :=
      card_le_card (filter_subset_filter _ sdiff_subset)
    have := bound z hz
    omega

/-- A least-frequency x yields a stronger, dimension-free restriction.
Every other active column is hit by a *non-top* surviving edge. -/
lemma Core.twice (c : Core A x M) (hJ : J ⊆ M)
    (bound : ∀ z ∈ J, 2*together A x z ≤ A.card + 1)
    (num : 2 ≤ (edge A x J).card)
    (hym : y ∈ M) (hle : deg A x ≤ deg A y) :
    2 ≤ deg (edge A x J) y := by
  by_contra hs
  have ht : M ∈ (edge A x J).filter (fun U ↦ y ∈ U) :=
    mem_filter.mpr ⟨c.topEdge hJ,hym⟩
  have vp : 0 < deg (edge A x J) y := card_pos.mpr ⟨M,ht⟩
  have eq : deg (edge A x J) y = 1 := by omega
  have single : ∀ T ∈ edge A x J, y ∈ T → T = M := by
    obtain ⟨U,hU⟩ := card_eq_one.mp eq
    rw [hU,mem_singleton] at ht
    intro T hT hy
    have h' : T ∈ (edge A x J).filter (fun U ↦ y ∈ U) := mem_filter.mpr ⟨hT,hy⟩
    rw [hU,mem_singleton] at h'
    exact h'.trans ht.symm
  have hne : y ≠ x := by rintro rfl; exact c.xout hym
  have enough : (edge A x J).card - 2 < (slice A x y).card := by
    have := count_upper (A := A) (z := y) hne (fun _ _ _ h ↦ h) J
    have := slice_count A x y
    omega
  obtain ⟨R,hR,hsize,hm,uc⟩ := small_remove c _ enough
  have sz : R.card + 2 = (edge A x J).card := by omega
  refine c.impossible (hR.trans (filter_subset _ _)) hm uc (keep_edges hR hm single)
    sz.le ?_ bound
  intro z hz
  have := c.rare z
  by_cases hall : ∀ T ∈ edge A x J, z ∈ T
  · have hd : deg (edge A x J) z = (edge A x J).card :=
      congrArg card (filter_true_of_mem hall)
    omega
  push Not at hall
  obtain ⟨S,hs,hzs⟩ := hall
  have inc : ∀ T ∈ edge A x J, y ∈ T → z ∈ T :=
    fun T hT hy ↦ by rw [single T hT hy]; exact hz
  have hr : deg R z = R.card := by
    unfold deg
    rw [filter_true_of_mem]
    intro U hu
    obtain ⟨ha,hx,hy⟩ := mem_filter.mp (hR hu)
    exact propagate c.uc hs hzs inc U ha hx hy
  have ht' : 0 < deg (edge A x J) z :=
    card_pos.mpr ⟨M,mem_filter.mpr ⟨c.topEdge hJ,hz⟩⟩
  omega

/-- One can keep all disjunctions up to and including the +1 threshold.
An induction is needed here since the original quotient could, a priori,
lose just one row and leave a new column at exactly half. -/
lemma Core.at_least_two (c : Core A x M) (hle : ∀ y ∈ M, deg A x ≤ deg A y)
    (hJ : J ⊆ M) (bound : ∀ z ∈ J, 2*together A x z ≤ A.card + 1) :
    2 ≤ (edge A x J).card := by
  induction J using Finset.induction_on with
  | empty =>
    exact (show 2 ≤ 3 by decide).trans (c.three hJ (by simp))
  | @insert y J _ ih =>
    obtain ⟨hym,hJ'⟩ := insert_subset_iff.mp hJ
    have b : ∀ z ∈ J, 2*together A x z ≤ A.card + 1 :=
      fun z hz ↦ bound z (mem_insert_of_mem hz)
    have eq : edge A x (insert y J) = (edge A x J).filter (y ∈ ·) := by
      ext U
      simp only [edge,mem_filter,insert_subset_iff]
      tauto
    rw [eq]
    exact c.twice hJ' b (ih hJ' b) hym (hle y hym)

def threshold (A : Finset (Finset n)) (x : n) (M : Finset n) :=
  M.filter (fun y ↦ 2*together A x y ≤ A.card + 1)

/-- The edge family is itself a union-closed family with a strict minority.
A lower bound of half on all its degrees would suffice for a contradiction. -/
structure Residual (A : Finset (Finset n)) (x : n) (M J : Finset n) : Prop where
  core : Core A x M
  least : ∀ y ∈ M, deg A x ≤ deg A y
  threshold_eq : J = threshold A x M
  union_closed : IsUnionClosed (edge A x J)
  five : 5 ≤ (edge A x J).card
  twice : ∀ y ∈ M, 2 ≤ deg (edge A x J) y
  minority : ∃ y ∈ M, y ∉ J ∧
    A.card + 2*deg (edge A x J) y ≤ 2*deg A y + (edge A x J).card

theorem Core.residual (c : Core A x M) (hle : ∀ y ∈ M, deg A x ≤ deg A y) :
    Residual A x M (threshold A x M) := by
  let J := threshold A x M
  have hj : J ⊆ M := filter_subset _ _
  have bound : ∀ z ∈ J, 2*together A x z ≤ A.card + 1 :=
    fun z hz ↦ (mem_filter.mp hz).2
  have num := c.at_least_two hle hj bound
  have hit : ∀ y ∈ M, 2 ≤ deg (edge A x J) y :=
    fun y hy ↦ c.twice hj bound num hy (hle y hy)
  have minor := c.obstruction hj (fun z hz ↦ by have := bound z hz; omega)
  refine ⟨c,hle,rfl,?_,?_,hit,minor⟩
  · intro S hs T ht
    exact edge_up c.uc hs (edge_sub ht) (mem_filter.mp ht).2.1
  obtain ⟨y,hy,_,h⟩ := minor
  have := c.rare y
  have := hit y hy
  change 5 ≤ (edge A x J).card
  omega

/-- Strict failure in integral form. -/
structure Failure (A : Finset (Finset n)) : Prop where
  uc : IsUnionClosed A
  ne : A ≠ {∅}
  rare : ∀ y, 2 * deg A y < A.card

def ground (A : Finset (Finset n)) := A.biUnion id

lemma top_of_union (uc : IsUnionClosed A) (h : P ⊆ A) (hne : P.Nonempty) :
    ground P ∈ A := by
  unfold ground
  induction P using Finset.induction_on with
  | empty => simp at hne
  | @insert U P hu ih =>
    have ha := h (mem_insert_self _ _)
    rcases eq_empty_or_nonempty P with rfl|hne
    · simpa using ha
    rw [biUnion_insert]
    exact uc _ ha _ (ih ((subset_insert _ _).trans h) hne)

lemma Failure.gne [Nonempty n] (f : Failure A) : (ground A).Nonempty := by
  obtain ⟨x⟩ := ‹Nonempty n›
  have h := f.rare x
  obtain ⟨S,hs⟩ := card_pos.mp (show 0 < A.card by omega)
  by_contra hn
  have e : ∀ T ∈ A, T = ∅ := by
    intro T ht
    apply not_nonempty_iff_eq_empty.mp
    rintro ⟨y,hy⟩
    exact hn ⟨y,mem_biUnion.mpr ⟨T,ht,hy⟩⟩
  apply f.ne
  exact subset_antisymm (fun T ht ↦ mem_singleton.mpr (e T ht))
    (singleton_subset_iff.mpr (e S hs ▸ hs))

/-- Drop a column identical to another. -/
lemma Failure.drop (f : Failure A) (hx : x ∈ ground A) (hy : y ∈ ground A)
    (ne : x ≠ y) (eq : A.filter (x ∈ ·) = A.filter (y ∈ ·)) :
    ∃ B : Finset (Finset n), Failure B ∧ B.card = A.card ∧
      (ground B).card < (ground A).card := by
  let eraseY := fun T : Finset n ↦ T.erase y
  let B := A.image eraseY
  have inj : Set.InjOn eraseY ↑A := by
    intro S hs T ht e
    have other (z : n) (hz : z ≠ y) : z ∈ S ↔ z ∈ T := by
      have : z ∈ eraseY S ↔ z ∈ eraseY T := by rw [e]
      simpa only [eraseY,mem_erase,Ne,hz,not_false_eq_true,true_and] using this
    have dup (U : Finset n) (hu : U ∈ A) : x ∈ U ↔ y ∈ U := by
      have h : U ∈ A.filter (x ∈ ·) ↔ U ∈ A.filter (y ∈ ·) := by rw [eq]
      simpa only [mem_filter,hu,true_and] using h
    ext z
    by_cases hz : z = y
    · rw [hz,← dup S hs,← dup T ht]
      exact other x ne
    exact other z hz
  have count : B.card = A.card := card_image_of_injOn inj
  refine ⟨B,⟨?_,?_,?_⟩,count,?_⟩
  · intro S hs T ht
    obtain ⟨S,hsA,rfl⟩ := mem_image.mp hs
    obtain ⟨T,htA,rfl⟩ := mem_image.mp ht
    exact mem_image.mpr ⟨S ∪ T,f.uc _ hsA _ htA,erase_union_distrib _ _ _⟩
  · intro he
    obtain ⟨T,ht,hx⟩ := mem_biUnion.mp hx
    have h : eraseY T ∈ B := mem_image_of_mem _ ht
    rw [he,mem_singleton] at h
    have h' : x ∈ eraseY T := mem_erase.mpr ⟨ne,hx⟩
    simp [h] at h'
  · intro z
    have h : deg B z ≤ deg A z := by
      unfold deg B
      rw [filter_image]
      refine card_image_le.trans (card_le_card ?_)
      intro T ht
      exact mem_filter.mpr ⟨(mem_filter.mp ht).1,(mem_erase.mp (mem_filter.mp ht).2).2⟩
    have := f.rare z
    omega
  have sub : ground B ⊆ (ground A).erase y := by
    intro z hz
    obtain ⟨T,ht,hz⟩ := mem_biUnion.mp hz
    obtain ⟨T,htA,rfl⟩ := mem_image.mp ht
    obtain ⟨ne,h⟩ := mem_erase.mp hz
    exact mem_erase.mpr ⟨ne,mem_biUnion.mpr ⟨T,htA,h⟩⟩
  exact (card_le_card sub).trans_lt (card_erase_lt_of_mem hy)

lemma Failure.find_core [Nonempty n] (f : Failure A) (min : minimal A)
    (minG : ∀ B : Finset (Finset n), Failure B → B.card = A.card →
      (ground A).card ≤ (ground B).card) :
    ∃ x M, Core A x M ∧ ∀ y ∈ M, deg A x ≤ deg A y := by
  obtain ⟨x,hx,hmin⟩ := exists_min_image (ground A) (deg A) f.gne
  let P := A.filter (fun U ↦ x ∉ U)
  have ps : P ⊆ A := filter_subset _ _
  have one : 1 < P.card := by
    obtain ⟨U,hu,hxu⟩ := mem_biUnion.mp hx
    have pos : 0 < deg A x := card_pos.mpr ⟨U,mem_filter.mpr ⟨hu,hxu⟩⟩
    have h : deg A x + P.card = A.card := card_filter_add_card_filter_not (x ∈ ·)
    have := f.rare x
    omega
  have xout : x ∉ ground P := by
    intro h
    obtain ⟨U,hu,hxu⟩ := mem_biUnion.mp h
    exact (mem_filter.mp hu).2 hxu
  have full : ground A = insert x (ground P) := by
    apply subset_antisymm
    · intro y hy
      by_cases e : x = y
      · exact mem_insert.mpr (Or.inl e.symm)
      apply mem_insert_of_mem
      by_contra hn
      have sub : A.filter (y ∈ ·) ⊆ A.filter (x ∈ ·) := by
        intro U hu
        obtain ⟨ha,hyu⟩ := mem_filter.mp hu
        refine mem_filter.mpr ⟨ha,?_⟩
        by_contra hxu
        exact hn (mem_biUnion.mpr ⟨U,mem_filter.mpr ⟨ha,hxu⟩,hyu⟩)
      have eq := eq_of_subset_of_card_le sub (hmin y hy)
      obtain ⟨B,hB,he,hb⟩ := f.drop hx hy e eq.symm
      exact hb.not_ge (minG B hB he)
    refine insert_subset hx ?_
    intro y hy
    obtain ⟨U,hu,hyu⟩ := mem_biUnion.mp hy
    exact mem_biUnion.mpr ⟨U,ps hu,hyu⟩
  have mne : (ground P).Nonempty := by
    by_contra hn
    have sub : P ⊆ {∅} := by
      intro U hu
      refine mem_singleton.mpr (not_nonempty_iff_eq_empty.mp ?_)
      rintro ⟨y,hy⟩
      exact hn ⟨y,mem_biUnion.mpr ⟨U,hu,hy⟩⟩
    have := card_le_card sub
    simp only [card_singleton] at this
    omega
  have pne : P.Nonempty := card_pos.mp (by omega)
  refine ⟨x,ground P,⟨f.uc,min,f.rare,xout,mne,top_of_union f.uc ps pne,?_,?_⟩,?_⟩
  · rw [← full]
    exact top_of_union f.uc (Subset.refl _) (pne.mono ps)
  · intro U hu y hy
    rw [← full]
    exact mem_biUnion.mpr ⟨U,hu,hy⟩
  intro y hy
  exact hmin y (by rw [full]; exact mem_insert_of_mem hy)

def bad_size (k : ℕ) : Prop :=
  ∃ (n : Type u) (i : DecidableEq n) (A : Finset (Finset n)),
    Nonempty n ∧ @Failure n i A ∧ A.card = k

/-- Take the fewest rows in the given universe, then the fewest nonempty columns. -/
theorem has_core [Nonempty n] (f : Failure A) :
    ∃ (m : Type u) (i : DecidableEq m) (B : Finset (Finset m)) (x : m) (M : Finset m),
      @Core m i B x M ∧ ∀ y ∈ M, @deg m i B x ≤ @deg m i B y := by
  classical
  have H : ∃ k, bad_size.{u} k := ⟨A.card,n,inferInstance,A,inferInstance,f,rfl⟩
  obtain ⟨m,i,C,hn,hC,hcard⟩ := Nat.find_spec H
  let : DecidableEq m := i
  let : Nonempty m := hn
  let prop := fun k ↦ ∃ B : Finset (Finset m), Failure B ∧ B.card = C.card ∧ (ground B).card = k
  have K : ∃ k, prop k := ⟨_,C,hC,rfl,rfl⟩
  obtain ⟨B,hB,hb,he⟩ := Nat.find_spec K
  have hmin : minimal B := by
    intro D hd huc hne
    by_contra! hr
    have hbad : bad_size.{u} D.card := ⟨m ⊕ m,inferInstance,D,inferInstance,⟨huc,hne,hr⟩,rfl⟩
    have := Nat.find_min' H hbad
    omega
  have hminG : ∀ D : Finset (Finset m), Failure D → D.card = B.card →
      (ground B).card ≤ (ground D).card := by
    intro D hD hd
    rw [he]
    exact Nat.find_min' K ⟨D,hD,hd.trans hb,rfl⟩
  obtain ⟨x,M,core,hx⟩ := hB.find_core hmin hminG
  exact ⟨m,i,B,x,M,core,hx⟩

/-- Any failure of the rational-frequency statement in the pinned module
would give a family meeting *all* of the constraints above. -/
theorem from_frankl_failure [Nonempty n] (hne : A ≠ {∅}) (uc : IsUnionClosed A)
    (h : ¬ ∃ i : n, (1 / 2 : ℚ) * #A ≤ #{X ∈ A | i ∈ X}) :
    ∃ (m : Type u) (i : DecidableEq m) (B : Finset (Finset m)) (x : m) (M J : Finset m),
      @Residual m i B x M J := by
  have f : Failure A := by
    refine ⟨uc,hne,?_⟩
    intro y
    by_contra! hh
    apply h
    refine ⟨y,?_⟩
    have hq : (A.card : ℚ) ≤ 2 * (deg A y : ℚ) := by exact_mod_cast hh
    change (1 / 2 : ℚ) * A.card ≤ (deg A y : ℚ)
    linarith
  obtain ⟨m,i,B,x,M,c,hx⟩ := has_core f
  let : DecidableEq m := i
  exact ⟨m,i,B,x,M,threshold B x M,c.residual hx⟩

end FranklQuotient
#print axioms FranklQuotient.from_frankl_failure
#print axioms FranklQuotient.Core.gap
