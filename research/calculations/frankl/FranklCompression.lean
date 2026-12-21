import FormalConjectures.Wikipedia.UnionClosed
/-!
# Directional lower shadows under rising maps

We use Reimer's coordinate shifts on a finite union-closed family. A
direction in a set of shifted bits can be removed from a raised point
if it was gained during the shifts. All these removals, across *every*
direction at once, hit distinct points of the external lower shadow.
This produces simultaneous constraints on all subsets of the directions.
-/
open Finset UnionClosed
namespace FranklRise
variable {n : Type*} [DecidableEq n] {A B : Finset (Finset n)} {J K : Finset n}
variable {s t x y : Finset n} {i : n}

/-- One upward shift. A point with a blocked rise stays in place. -/
def step (B : Finset (Finset n)) (i : n) (x : Finset n) : Finset n :=
  if insert i x ∈ B then x else insert i x

lemma step_le : x ⊆ step B i x := by
  unfold step
  split
  · exact Subset.rfl
  · exact subset_insert _ _

lemma step_inj (B : Finset (Finset n)) (i : n) :
    Set.InjOn (step B i) (↑B : Set (Finset n)) := by
  intro a ha b hb he
  change a ∈ B at ha
  change b ∈ B at hb
  unfold step at he
  split at he <;> split at he
  · exact he
  · exact False.elim (by grind)
  · exact False.elim (by grind)
  · rename_i na nb
    have hia : i ∉ a := fun h ↦ na (by rwa [insert_eq_of_mem h])
    have hib : i ∉ b := fun h ↦ nb (by rwa [insert_eq_of_mem h])
    have hh := congrArg (fun z : Finset n ↦ z.erase i) he
    simpa only [erase_insert hia,erase_insert hib] using hh

lemma raised (hx : x ∈ B) : insert i x ∈ B.image (step B i) := by
  by_cases hi : insert i x ∈ B
  · exact mem_image.mpr ⟨_,hi,by simp [step]⟩
  · exact mem_image.mpr ⟨x,hx,by simp [step,hi]⟩

lemma raised_self (hx : x ∈ B) (hxi : insert i x ∈ B) :
    x ∈ B.image (step B i) := mem_image.mpr ⟨x,hx,by simp [step,hxi]⟩

lemma step_union (hc : ∀ x ∈ B, x ∪ s ∈ B) :
    ∀ y ∈ B.image (step B i), y ∪ s ∈ B.image (step B i) := by
  intro y hy
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
  unfold step at *
  by_cases hi : insert i x ∈ B
  · rw [if_pos hi]
    exact raised_self (hc _ hx) (by simpa using hc _ hi)
  · rw [if_neg hi,insert_union]
    exact raised (hc _ hx)

lemma step_closed (B : Finset (Finset n)) (i : n) :
    ∀ y ∈ B.image (step B i), insert i y ∈ B.image (step B i) := by
  intro y hy
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
  have e : insert i (step B i x) = insert i x := by
    unfold step
    split <;> simp
  rw [e]
  exact raised hx

/-- An injective rising map on A. Its values contain their originals
as their greatest subset from A. The image absorbs unions with A. -/
structure Rise (A : Finset (Finset n)) (r : Finset n → Finset n) (K : Finset n) : Prop where
  inj : Set.InjOn r (↑A : Set (Finset n))
  le : ∀ x ∈ A, x ⊆ r x
  base : ∀ x ∈ A, ∀ y ∈ A, y ⊆ r x → y ⊆ x
  absorb : ∀ s ∈ A, ∀ y ∈ A.image r, y ∪ s ∈ A.image r
  upper : ∀ i ∈ K, ∀ y ∈ A.image r, insert i y ∈ A.image r

variable {r : Finset n → Finset n}

lemma Rise.extend (h : Rise A r K) (i : n) :
    Rise A (step (A.image r) i ∘ r) (insert i K) := by
  have hi : Set.InjOn (step (A.image r) i ∘ r) (↑A : Set (Finset n)) := by
    intro a ha b hb e
    refine h.inj ha hb ?_
    exact step_inj _ _ (mem_image_of_mem _ ha) (mem_image_of_mem _ hb) e
  refine ⟨hi,fun x hx ↦ (h.le _ hx).trans step_le,?_,?_,?_⟩
  · intro x hx y hy hs
    apply h.base x hx y hy
    change y ⊆ step (A.image r) i (r x) at hs
    unfold step at hs
    split at hs
    · exact hs
    rename_i nb
    by_cases e : i ∈ y
    · have q : r x ∪ y = insert i (r x) :=
        Subset.antisymm (union_subset (subset_insert _ _) hs)
          (insert_subset (mem_union_right _ e) subset_union_left)
      exact False.elim (nb (q ▸ h.absorb y hy _ (mem_image_of_mem r hx)))
    · intro a ha
      rcases mem_insert.mp (hs ha) with hia | hia
      · exact False.elim (e (hia ▸ ha))
      · exact hia
  · rw [← image_image]
    exact fun s hs ↦ step_union (h.absorb _ hs)
  · rw [← image_image]
    intro j hj
    rcases mem_insert.mp hj with rfl|hj
    · exact step_closed _ _
    simpa only [union_singleton] using
      step_union (i:=i) (s:={j}) (B:=A.image r)
        (fun y hy ↦ by simpa using h.upper _ hj y hy)

lemma exists_rise (uc : IsUnionClosed A) (K : Finset n) :
    ∃ r, Rise A r K := by
  induction K using Finset.induction_on with
  | empty =>
    refine ⟨id,Set.injOn_id _,fun _ _ ↦ Subset.rfl,fun _ _ _ _ h ↦ h,?_,by simp⟩
    simpa only [image_id] using (fun x (hx : x ∈ A) y (hy : y ∈ A) ↦ uc y hy x hx)
  | @insert i K _ ih =>
    obtain ⟨f,hf⟩ := ih
    exact ⟨_,hf.extend i⟩

def up (B : Finset (Finset n)) (i : n) := B.filter (i ∈ ·)
def point (B : Finset (Finset n)) (i : n) := (up B i).image (·.erase i)
def border (B : Finset (Finset n)) (i : n) := point B i \ B
def gain (A : Finset (Finset n)) (r : Finset n → Finset n) (i : n) :=
  A.filter (fun x ↦ i ∈ r x ∧ i ∉ x)
lemma Rise.up_card (h : Rise A r K) (i : n) :
    (up (A.image r) i).card = (up A i).card + (gain A r i).card := by
  have eq : up (A.image r) i = (A.filter (fun x ↦ i ∈ r x)).image r := by
    ext y
    simp [up]
    grind
  rw [eq,card_image_iff.mpr (h.inj.mono (filter_subset _ _))]
  have ee : (A.filter (fun x ↦ i ∈ r x)).filter (i ∈ ·) = up A i := by
    ext x
    simp only [mem_filter,up]
    exact ⟨fun h ↦ ⟨h.1.1,h.2⟩, fun he ↦ ⟨⟨he.1,h.le _ he.1 he.2⟩,he.2⟩⟩
  rw [← ee,← card_filter_add_card_filter_not (s:=A.filter (fun x ↦ i ∈ r x)) (i ∈ ·)]
  simp [gain,filter_filter]

lemma Rise.border_card (h : Rise A r K) (hi : i ∈ K) :
    (border (A.image r) i).card + A.card = 2 * (up (A.image r) i).card := by
  let U := A.image r
  have hinj : Set.InjOn (fun x : Finset n ↦ x.erase i) (↑(up U i)) := by
    intro x hx y hy he
    have xi := (mem_filter.mp hx).2
    have yi := (mem_filter.mp hy).2
    exact (insert_erase xi).symm.trans ((congrArg (insert i) he).trans (insert_erase yi))
  have eq : point U i ∩ U = U.filter (i ∉ ·) := by
    ext x
    simp only [point,up,mem_inter,mem_image,mem_filter]
    constructor
    · rintro ⟨⟨y,_,rfl⟩,hx⟩
      exact ⟨hx,notMem_erase _ _⟩
    · rintro ⟨hx,he⟩
      exact ⟨⟨_,⟨h.upper _ hi _ hx,mem_insert_self _ _⟩,erase_insert he⟩,hx⟩
  have hs : (point U i).card = (up U i).card := card_image_iff.mpr hinj
  have hsd := card_sdiff_add_card_inter (point U i) U
  rw [eq,hs] at hsd
  have hl := card_filter_add_card_filter_not (s:=U) (i ∈ ·)
  have hc : U.card = A.card := card_image_iff.mpr h.inj
  change (up U i).card + _ = _ at hl
  change (point U i \ U).card + A.card = 2 * (up U i).card
  omega

lemma Rise.identity (h : Rise A r K) (hi : i ∈ K) :
    (border (A.image r) i).card + A.card =
      2*(gain A r i).card + 2*(up A i).card := by
  rw [h.border_card hi,h.up_card,mul_add,add_comm]

def moves (J : Finset n) (r : Finset n → Finset n) (x : Finset n) :=
  J ∩ (r x \ x)

/-- Directed lower ball with the center included. -/
def beneath (y T : Finset n) (d : ℕ) :=
  (T.powerset.filter (fun B ↦ B.card ≤ d)).image (fun B ↦ y \ B)

def shadow (U : Finset (Finset n)) (J : Finset n) (d : ℕ) :=
  U.biUnion (fun y ↦ beneath y (J ∩ y) d)

lemma Rise.ipt (h : Rise A r K) (hx : x ∈ A) {d : ℕ}
    (ht : t ∈ beneath (r x) (moves J r x) d) :
    x ⊆ t ∧ t ⊆ r x := by
  obtain ⟨B,hB,rfl⟩ := mem_image.mp ht
  have hb := mem_powerset.mp (mem_filter.mp hB).1
  refine ⟨?_,sdiff_subset⟩
  intro a ha
  refine Finset.mem_sdiff.mpr ⟨h.le _ hx ha,fun hq ↦ ?_⟩
  exact (Finset.mem_sdiff.mp (mem_inter.mp (hb hq)).2).2 ha

lemma Rise.uniq (h : Rise A r K) (hx : x ∈ A) (hy : y ∈ A) {d : ℕ}
    (ht : t ∈ beneath (r x) (moves J r x) d)
    (hu : t ∈ beneath (r y) (moves J r y) d) :
    x = y := by
  obtain ⟨a,b⟩ := h.ipt hx ht
  obtain ⟨c,e⟩ := h.ipt hy hu
  exact Subset.antisymm (h.base _ hy _ hx (a.trans e)) (h.base _ hx _ hy (c.trans b))

lemma beneath_card {T y : Finset n} (hy : T ⊆ y) (d : ℕ) :
    (beneath y T d).card = (T.powerset.filter (fun B ↦ B.card ≤ d)).card := by
  apply card_image_iff.mpr
  intro a ha b hb he
  have la := (mem_powerset.mp (mem_filter.mp ha).1).trans hy
  have lb := (mem_powerset.mp (mem_filter.mp hb).1).trans hy
  change y \ a = y \ b at he
  ext i
  have hiff : i ∈ y \ a ↔ i ∈ y \ b := by rw [he]
  simp only [Finset.mem_sdiff] at hiff
  exact ⟨fun hi ↦ Classical.byContradiction fun no ↦ (hiff.mpr ⟨la hi,no⟩).2 hi,
    fun hi ↦ Classical.byContradiction fun no ↦ (hiff.mp ⟨lb hi,no⟩).2 hi⟩

/-- Intervals based at distinct original members are disjoint. Retaining only
subsets of at most d gained bits keeps their images in the lower shadow. -/
lemma Rise.packing (h : Rise A r K) (J : Finset n) (d : ℕ) :
    ∑ x ∈ A, ((moves J r x).powerset.filter (fun B ↦ B.card ≤ d)).card ≤
      (shadow (A.image r) J d).card := by
  let V := fun x ↦ beneath (r x) (moves J r x) d
  have eq : ∀ x, (V x).card = ((moves J r x).powerset.filter (fun B ↦ B.card ≤ d)).card :=
    fun x ↦ beneath_card (inter_subset_right.trans sdiff_subset) d
  have dis : (↑A : Set (Finset n)).PairwiseDisjoint V := by
    intro x hx y hy hne
    exact disjoint_left.mpr (fun {i} hi hi' ↦ hne (h.uniq hx hy hi hi'))
  have sub : A.biUnion V ⊆ shadow (A.image r) J d := by
    intro x hx
    obtain ⟨y,hy,ht⟩ := mem_biUnion.mp hx
    obtain ⟨D,hD,rfl⟩ := mem_image.mp ht
    obtain ⟨hE,hL⟩ := mem_filter.mp hD
    have hs : D ⊆ J ∩ r y := by
      intro a ha
      have hh := mem_inter.mp (mem_powerset.mp hE ha)
      exact mem_inter.mpr ⟨hh.1,(Finset.mem_sdiff.mp hh.2).1⟩
    exact mem_biUnion.mpr ⟨_,mem_image_of_mem _ hy,
      mem_image.mpr ⟨D,mem_filter.mpr ⟨mem_powerset.mpr hs,hL⟩,rfl⟩⟩
  apply le_trans _ (card_le_card sub)
  rw [card_biUnion dis]
  exact le_of_eq (sum_congr rfl fun x _ ↦ (eq x).symm)

lemma move_count (A : Finset (Finset n)) (J : Finset n) (r : Finset n → Finset n) :
    ∑ x ∈ A, (moves J r x).card = ∑ i ∈ J, (gain A r i).card := by
  let f (x : Finset n) (i : n) : ℕ := if i ∈ r x ∧ i ∉ x then 1 else 0
  calc
    _ = ∑ x ∈ A, ∑ i ∈ J, f x i := by
      refine sum_congr rfl fun x _ ↦ ?_
      have e : moves J r x = J.filter fun i ↦ i ∈ r x ∧ i ∉ x := by
        ext; simp only [moves,mem_inter,Finset.mem_sdiff,mem_filter]
      simp [f,e]
    _ = ∑ i ∈ J, ∑ x ∈ A, f x i := sum_comm
    _ = _ := by simp [f,gain]

/-- Size of a lower ball of radius d in r freely chosen coordinates. -/
def box (d m : ℕ) := ∑ j ∈ range (d+1), m.choose j

lemma box_card (T : Finset n) (d : ℕ) :
    (T.powerset.filter (fun B ↦ B.card ≤ d)).card = box d T.card := by
  have e : T.powerset.filter (fun B ↦ B.card ≤ d) =
      (range (d+1)).biUnion (fun k ↦ T.powersetCard k) := by
    ext B
    simp [mem_powersetCard, and_comm]
  rw [e,card_biUnion]
  · exact sum_congr rfl fun i _ ↦ card_powersetCard i T
  intro i _ j _ hij
  apply disjoint_left.mpr
  intro B hi hj
  exact hij ((mem_powersetCard.mp hi).2.symm.trans (mem_powersetCard.mp hj).2)

lemma box_mono {m t : ℕ} (d : ℕ) (h : m ≤ t) : box d m ≤ box d t :=
  sum_le_sum fun i _ ↦ Nat.choose_le_choose i h

lemma box_succ (m d : ℕ) :
    box (d+1) (m+1) = box (d+1) m + box d m := by
  unfold box
  rw [sum_range_succ',sum_range_succ' (fun j ↦ m.choose j)]
  simp only [Nat.choose_succ_succ, Nat.succ_eq_add_one, Nat.choose_zero_right, sum_add_distrib]
  omega

lemma box_tangent (d m t : ℕ) :
    box (d+1) t + m * box d t ≤ box (d+1) m + t * box d t := by
  rcases le_total t m with h|h
  · induction m, h using Nat.le_induction with
    | base => exact le_rfl
    | succ m h ih =>
      have := box_mono d h
      rw [box_succ,Nat.succ_mul]
      omega
  · have aux : ∀ j ≥ m, j ≤ t →
        box (d+1) j + m * box d t ≤ box (d+1) m + j * box d t := by
      intro j hj
      induction j, hj using Nat.le_induction with
      | base => exact fun _ ↦ le_rfl
      | succ j _ ih =>
        intro hj
        have hm := box_mono d (by omega : j ≤ t)
        specialize ih (by omega)
        rw [box_succ,Nat.succ_mul]
        omega
    exact aux t h le_rfl

lemma Rise.ball (h : Rise A r K) (J : Finset n) (d t : ℕ) :
    A.card * box (d+1) t + (∑ i ∈ J, (gain A r i).card) * box d t ≤
      (shadow (A.image r) J (d+1)).card + A.card * t * box d t := by
  have cnt := h.packing J (d+1)
  simp only [box_card] at cnt
  have q := sum_le_sum (s:=A)
    (fun x _ ↦ box_tangent d (moves J r x).card t)
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul,Nat.cast_id,← sum_mul] at q
  rw [move_count] at q
  rw [mul_assoc A.card t]
  exact q.trans (Nat.add_le_add_right cnt _)

def boundary (U : Finset (Finset n)) (J : Finset n) :=
  ∑ i ∈ J, (border U i).card

/-- Necessary shadow capacity when all frequencies on J fall at least q
short of half, measured in doubled counts. -/
theorem Rise.local_bound (h : Rise A r K) (hJ : J ⊆ K) (d t q : ℕ)
    (hh : ∀ i ∈ J, 2 * (up A i).card + q ≤ A.card) :
    2 * (A.card * box (d+1) t) +
       (boundary (A.image r) J + J.card * q) * box d t ≤
      2 * ((shadow (A.image r) J (d+1)).card + A.card * t * box d t) := by
  have hi : boundary (A.image r) J + J.card * q ≤ 2 * ∑ i ∈ J, (gain A r i).card := by
    have eq : J.card * q = ∑ _ ∈ J, q := by simp
    rw [boundary, eq, ← sum_add_distrib,mul_sum]
    apply sum_le_sum
    intro i hi
    have he := h.identity (hJ hi)
    have hc := hh i hi
    omega
  apply le_trans _ (Nat.mul_le_mul_left 2 (h.ball J d t))
  rw [mul_add 2 (A.card * _),← mul_assoc 2 (∑ i ∈ J, (gain A r i).card) _]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hi) _

#print axioms Rise.local_bound
#print axioms exists_rise
end FranklRise

/-
# A local size criterion for Frankl using VC dimension and truncated intervals.
-/

open Finset UnionClosed
namespace FranklRise
variable {n : Type*} [DecidableEq n] {A : Finset (Finset n)} {J K : Finset n}
variable {x y : Finset n} {i : n} {r : Finset n → Finset n}

lemma Rise.union (h : Rise A r K) (hx : x ∈ A) (hy : y ⊆ K) :
    r x ∪ y ∈ A.image r := by
  induction y using Finset.induction_on with
  | empty => simpa using mem_image_of_mem r hx
  | @insert i y _ ih =>
    rw [insert_subset_iff] at hy
    simpa only [union_insert] using h.upper _ hy.1 _ (ih hy.2)

/-- Each missing set in the direction of a completed rise is shattered. -/
lemma Rise.shatters (h : Rise A r K) (hx : x ∈ A) : A.Shatters (K \ r x) := by
  intro T hT
  have hK := hT.trans sdiff_subset
  obtain ⟨a,ha,ea⟩ := mem_image.mp (h.union hx hK)
  refine ⟨a,ha,Subset.antisymm ?_ ?_⟩
  · intro j hj
    obtain ⟨hj,ja⟩ := mem_inter.mp hj
    have : j ∈ r x ∪ T := ea ▸ h.le _ ha ja
    exact (mem_union.mp this).resolve_left (Finset.mem_sdiff.mp hj).2
  intro j hj
  refine mem_inter.mpr ⟨hT hj,?_⟩
  by_contra ja
  obtain ⟨b,hb,eb⟩ := mem_image.mp (h.union hx ((erase_subset j T).trans hK))
  have ab : a ⊆ b := by
    apply h.base b hb a ha
    rw [eb]
    intro u hu
    have hu' : u ∈ r x ∪ T := ea ▸ h.le _ ha hu
    exact mem_union.mpr ((mem_union.mp hu').imp_right
      (fun uT ↦ mem_erase.mpr ⟨fun e ↦ ja (e ▸ hu),uT⟩))
  have ba : b ⊆ a :=
    h.base a ha b hb ((h.le _ hb).trans (by
      rw [ea,eb]
      exact union_subset_union_right (erase_subset j T)))
  have v : j ∈ r b := (Subset.antisymm ab ba) ▸ (show j ∈ r a from
    ea.symm ▸ mem_union_right (r x) hj)
  rw [eb] at v
  exact notMem_erase j T ((mem_union.mp v).resolve_left (Finset.mem_sdiff.mp (hT hj)).2)

/-- Directions outside J are unchanged throughout a rise along J. -/
lemma exists_restricted (uc : IsUnionClosed A) (J : Finset n) :
    ∃ r, Rise A r J ∧ ∀ x, r x \ J = x \ J := by
  induction J using Finset.induction_on with
  | empty =>
    refine ⟨id,⟨Set.injOn_id _,fun _ _ ↦ Subset.rfl,fun _ _ _ _ h ↦ h,?_,by simp⟩,fun _ ↦ rfl⟩
    simpa only [image_id] using (fun x (hx : x ∈ A) y (hy : y ∈ A) ↦ uc y hy x hx)
  | @insert i J _ ih =>
    obtain ⟨r,h,hr⟩ := ih
    refine ⟨_,h.extend i,?_⟩
    intro x
    ext a
    have q : a ∈ r x \ J ↔ a ∈ x \ J := by rw [hr]
    simp only [Finset.mem_sdiff] at q
    simp only [Function.comp_apply,step]
    split <;> simp only [Finset.mem_sdiff,mem_insert] <;> tauto

def outside (A : Finset (Finset n)) (J : Finset n) : Finset (Finset n) :=
  A.image (· \ J)

lemma Rise.shadow_le (h : Rise A r J) (hr : ∀ x, r x \ J = x \ J) {k : ℕ}
    (hv : ∀ T ⊆ J, A.Shatters T → T.card ≤ k) (d : ℕ) :
    (shadow (A.image r) J d).card ≤ (outside A J).card * box (k+d) J.card := by
  rw [← box_card J,← card_product]
  apply card_le_card_of_injOn (fun y ↦ (y \ J, J \ y))
  · intro y hy
    obtain ⟨z,hz,B,hB,rfl⟩ := (show ∃ z ∈ A.image r,
        ∃ B ∈ ((J ∩ z).powerset.filter (fun B ↦ B.card ≤ d)), z \ B = y from by
      obtain ⟨z,hz,h⟩ := mem_biUnion.mp hy
      exact ⟨z,hz,mem_image.mp h⟩)
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    obtain ⟨hB,hD⟩ := mem_filter.mp hB
    have hJ : B ⊆ J := (mem_powerset.mp hB).trans inter_subset_left
    refine mem_product.mpr ⟨mem_image.mpr ⟨x,hx,?_⟩,mem_filter.mpr ⟨mem_powerset.mpr sdiff_subset,?_⟩⟩
    · change x \ J = (r x \ B) \ J
      rw [← hr]
      ext i
      simp only [Finset.mem_sdiff]
      have : i ∈ B → i ∈ J := fun h ↦ hJ h
      tauto
    · have hs : J \ (r x \ B) ⊆ (J \ r x) ∪ B := by
        intro i
        simp only [Finset.mem_sdiff,mem_union]
        tauto
      exact (card_le_card hs).trans ((card_union_le _ _).trans
        (Nat.add_le_add (hv _ sdiff_subset (h.shatters hx)) hD))
  intro u _ v _ he
  have h₁ : u \ J = v \ J := congrArg Prod.fst he
  have h₂ : J \ u = J \ v := congrArg Prod.snd he
  ext i
  have h₃ : i ∈ u \ J ↔ i ∈ v \ J := by rw [h₁]
  have h₄ : i ∈ J \ u ↔ i ∈ J \ v := by rw [h₂]
  simp only [Finset.mem_sdiff] at h₃ h₄
  tauto

lemma Rise.gain_large (h : Rise A r J) (hJ : J.Nonempty) {k t : ℕ}
    (hv : ∀ T ⊆ J, A.Shatters T → T.card ≤ k) (ht : 2*t + 2*k ≤ J.card)
    (hf : ∀ i ∈ J, 2 * (up A i).card < A.card) :
    A.card * t < ∑ i ∈ J, (gain A r i).card := by
  have hs : ∀ y ∈ A.image r, 2*t + J.card ≤ 2*(J ∩ y).card := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    have := hv _ sdiff_subset (h.shatters hx)
    have := card_sdiff_add_card_inter J (r x)
    omega
  have hsum := sum_le_sum hs
  have he : ∑ y ∈ A.image r, (J ∩ y).card = ∑ i ∈ J, (up (A.image r) i).card := by
    calc
      _ = ∑ y ∈ A.image r, ∑ i ∈ J, (if i ∈ y then 1 else (0 : ℕ)) := by
        refine sum_congr rfl fun y _ ↦ ?_
        have e : J ∩ y = J.filter (· ∈ y) := by ext; simp
        simp [e]
      _ = _ := by rw [sum_comm]; simp [up]
  have hsum' := sum_lt_sum_of_nonempty hJ hf
  simp only [sum_const,nsmul_eq_mul,Nat.cast_id,← mul_sum] at hsum hsum'
  rw [he,card_image_iff.mpr h.inj,mul_add A.card,mul_left_comm A.card 2,
    mul_comm A.card J.card] at hsum
  simp only [h.up_card,sum_add_distrib] at hsum
  omega

lemma box_pos (d t : ℕ) : 0 < box d t := by
  rw [box,sum_range_succ',Nat.choose_zero_right]
  omega

/-- A failed Frankl conclusion on J forces small average fiber size
under projection away from J. -/
theorem sparse (uc : IsUnionClosed A) (hJ : J.Nonempty) {k t : ℕ}
    (hv : ∀ T ⊆ J, A.Shatters T → T.card ≤ k) (ht : 2*t + 2*k ≤ J.card)
    (hf : ∀ i ∈ J, 2 * (up A i).card < A.card) (d : ℕ) :
    A.card * box (d+1) t < (outside A J).card * box (k+(d+1)) J.card := by
  obtain ⟨r,h,hr⟩ := exists_restricted uc J
  have g := Nat.mul_lt_mul_of_pos_right (h.gain_large hJ hv ht hf) (box_pos d t)
  have b := h.ball J d t
  have s := h.shadow_le hr hv (d+1)
  omega

theorem frankl_local (uc : IsUnionClosed A) (hJ : J.Nonempty) {k d t : ℕ}
    (hv : ∀ T ⊆ J, A.Shatters T → T.card ≤ k) (ht : 2*t + 2*k ≤ J.card)
    (hbig : (outside A J).card * box (k+(d+1)) J.card ≤ A.card * box (d+1) t) :
    ∃ i ∈ J, (1 / 2 : ℚ) * #A ≤ #{x ∈ A | i ∈ x} := by
  by_contra! he
  apply (sparse uc hJ hv ht _ d).not_ge hbig
  intro i hi
  have h : (2:ℚ) * #{x ∈ A | i ∈ x} < #A := by linarith [he i hi]
  unfold up
  exact_mod_cast h

theorem frankl_vc [Fintype n] [Nonempty n] (uc : IsUnionClosed A) {d t : ℕ}
    (ht : 2*t + 2*A.vcDim ≤ Fintype.card n)
    (hbig : box (A.vcDim+(d+1)) (Fintype.card n) ≤ A.card * box (d+1) t) :
    ∃ i : n, (1 / 2 : ℚ) * #A ≤ #{x ∈ A | i ∈ x} := by
  have hv : ∀ T ⊆ (univ : Finset n), A.Shatters T → T.card ≤ A.vcDim :=
    fun _ _ h ↦ h.card_le_vcDim
  have hc : (outside A univ).card ≤ 1 := by
    rw [card_le_one]
    intro a ha b hb
    obtain ⟨x,_,rfl⟩ := mem_image.mp ha
    obtain ⟨y,_,rfl⟩ := mem_image.mp hb
    ext i; simp [Finset.mem_sdiff]
  rw [← card_univ] at ht hbig
  have e := (Nat.mul_le_mul_right (box (A.vcDim+(d+1)) (univ : Finset n).card) hc)
  rw [one_mul] at e
  obtain ⟨i,_,hi⟩ := frankl_local uc univ_nonempty hv ht (e.trans hbig)
  exact ⟨i,hi⟩
#print axioms frankl_local
#print axioms frankl_vc
end FranklRise

/-
# A skew set-pair bound for the small members of a union-closed family.
-/

open Finset UnionClosed
namespace FranklRise

variable {n : Type*} [DecidableEq n] {A : Finset (Finset n)} {J : Finset n}

open MvPolynomial

/-- Encode degree ≤ k exponent vectors by filling to size k with a dummy
variable. The dimension bound is the stars-and-bars count. -/
lemma rank_bound (t k : ℕ) :
    Module.finrank ℚ (restrictTotalDegree (Fin t) ℚ k) ≤ (t+k).choose k := by
  let M := {a : Fin t →₀ ℕ | a.sum (fun _ e ↦ e) ≤ k}
  let enc : M → Sym (Option (Fin t)) k := fun m ↦
    ⟨(Finsupp.toMultiset m.val).map some + Multiset.replicate (k-(Finsupp.toMultiset m.val).card) none,
     by
       have h : (Finsupp.toMultiset m.val).card ≤ k := by
         rw [Finsupp.card_toMultiset]
         exact m.property
       rw [Multiset.card_add,Multiset.card_map,Multiset.card_replicate,Nat.add_sub_of_le h]⟩
  have recov : ∀ (m : M) (i : Fin t), (enc m).val.count (some i) = m.val i := by
    intro m i
    change Multiset.count _ (_ + _) = _
    rw [Multiset.count_add,Multiset.count_map_eq_count' _ _ (by intro a b; simp),
      Finsupp.count_toMultiset,Multiset.count_replicate]
    simp
  have hinj : Function.Injective enc := by
    intro a b e
    apply Subtype.ext
    ext i
    rw [← recov, ← recov, e]
  let : Fintype M := Fintype.ofInjective enc hinj
  change Module.finrank ℚ (restrictSupport ℚ M) ≤ _
  rw [Module.finrank_eq_card_basis (basisRestrictSupport ℚ M)]
  apply le_trans (Fintype.card_le_of_injective enc hinj)
  rw [Sym.card_sym_eq_choose,Fintype.card_option,Fintype.card_fin]
  rw [show t+1+k-1=t+k by omega]

noncomputable def lin (t : ℕ) (z : ℚ) : MvPolynomial (Fin t) ℚ :=
  (∑ i : Fin t, X i * C (z ^ (i : ℕ))) + C (z ^ t)

lemma lin_degree (t : ℕ) (z : ℚ) : (lin t z).totalDegree ≤ 1 := by
  refine (totalDegree_add _ _).trans (max_le ?_ (by simp only [totalDegree_C, Nat.zero_le]))
  apply totalDegree_finsetSum_le
  intro i _
  exact (totalDegree_mul _ _).trans (by simp only [totalDegree_X,totalDegree_C,Nat.add_zero,le_refl])

noncomputable def comb (t : ℕ) (f : n → ℚ) (q : Finset n) : MvPolynomial (Fin t) ℚ :=
  ∏ i ∈ q, lin t (f i)

omit [DecidableEq n] in
lemma comb_degree (t : ℕ) (f : n → ℚ) (q : Finset n) :
    (comb t f q).totalDegree ≤ q.card := by
  apply le_trans (totalDegree_finsetProd _ _)
  simpa using sum_le_sum (s:=q) (fun i _ ↦ lin_degree t (f i))

/- Padded monic univariate polynomials provide points on which exactly
the forms indexed by the chosen small set vanish. -/
omit [DecidableEq n] in
lemma lin_eval (t : ℕ) (f : n → ℚ) (hi : Function.Injective f) (hn : ∀ i, f i ≠ 0)
    (s : Finset n) (hs : s.card ≤ t) :
    ∃ v : Fin t → ℚ, ∀ i, eval v (lin t (f i)) ≠ 0 ↔ i ∉ s := by
  let P := ∏ i ∈ s, (Polynomial.X - Polynomial.C (f i))
  have hp : P.Monic := Polynomial.monic_prod_X_sub_C f s
  have hdeg : P.natDegree ≤ t := by
    apply le_trans _ hs
    apply le_trans (Polynomial.natDegree_prod_le s (fun i ↦ Polynomial.X - Polynomial.C (f i)))
    calc
      _ = ∑ _ ∈ s, (1:ℕ) := sum_congr rfl fun i _ ↦ Polynomial.natDegree_X_sub_C (f i)
      _ ≤ s.card := by simp
  let Q := Polynomial.X ^ (t - P.natDegree) * P
  have he : Q.natDegree = t := by
    rw [show Q = _ from rfl, Polynomial.natDegree_X_pow_mul _ hp.ne_zero]
    omega
  have hc : Q.coeff t = 1 := he ▸ ((Polynomial.monic_X_pow _).mul hp).coeff_natDegree
  refine ⟨fun i ↦ Q.coeff i,fun i ↦ ?_⟩
  have eq : eval (fun i : Fin t ↦ Q.coeff i) (lin t (f i)) = Polynomial.eval (f i) Q := by
    rw [lin,map_add,map_sum,Polynomial.eval_eq_sum_range,he,sum_range_succ,hc,one_mul]
    simp only [map_mul,eval_X,eval_C]
    rw [Fin.sum_univ_eq_sum_range (fun j ↦ Q.coeff j * f i ^ j) t]
  rw [eq]
  simp only [Q,P,Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_X,
    Polynomial.eval_prod, Polynomial.eval_sub,Polynomial.eval_C,ne_eq]
  rw [← ne_eq,mul_ne_zero_iff,prod_ne_zero_iff]
  simp [pow_ne_zero _ (hn i), sub_ne_zero, hi.eq_iff]

/-- Polynomial proof of the skew set-pairs bound in the form needed here. -/
lemma small_pairs [Fintype n] (t k : ℕ) (J : Finset n) (q : Finset n → Finset n)
    (ht : ∀ x ∈ A, (J ∩ x).card ≤ t)
    (hk : ∀ x ∈ A, (q x).card ≤ k)
    (hd : ∀ x ∈ A, ∀ i ∈ q x, i ∉ J ∩ x)
    (hx : ∀ x ∈ A, ∀ y ∈ A, (∀ i ∈ q x, i ∉ J ∩ y) → y ⊆ x) :
    A.card ≤ (t+k).choose k := by
  classical
  let f : n → ℚ := fun i ↦ (((Fintype.equivFin n i).val : ℚ) + 1)
  have hf : Function.Injective f := by
    intro i j h
    apply (Fintype.equivFin n).injective
    apply Fin.ext
    exact_mod_cast add_right_cancel (show _ + (1:ℚ) = _ + (1:ℚ) from h)
  have hn : ∀ i, f i ≠ 0 := by intro i; unfold f; positivity
  let w : A → restrictTotalDegree (Fin t) ℚ k := fun x ↦
    ⟨comb t f (q x), (mem_restrictTotalDegree _ _ _).mpr ((comb_degree ..).trans (hk _ x.property))⟩
  have hli : LinearIndependent ℚ w := by
    by_contra h
    obtain ⟨g,hg,j,hj⟩ := Fintype.not_linearIndependent_iff.mp h
    let S := univ.filter fun i ↦ g i ≠ 0
    obtain ⟨y, hy, hmax⟩ := exists_max_image S (fun x ↦ x.val.card)
      ⟨j, mem_filter.mpr ⟨mem_univ _,hj⟩⟩
    obtain ⟨v,hv⟩ := lin_eval t f hf hn (J ∩ y.val) (ht _ y.property)
    have eval_ne : ∀ x : A, eval v (w x).val ≠ 0 ↔ ∀ i ∈ q x, i ∉ J ∩ y.val := by
      intro x
      change eval v (comb _ _ _) ≠ 0 ↔ _
      rw [comb,map_prod,prod_ne_zero_iff]
      simp only [hv]
    have hzero := congrArg (fun p ↦ eval v ((restrictTotalDegree (Fin t) ℚ k).subtype p)) hg
    simp only [map_sum,map_smul,Submodule.subtype_apply,smul_eq_C_mul,map_mul,eval_C,map_zero] at hzero
    rw [sum_eq_single y] at hzero
    · exact (mul_ne_zero (mem_filter.mp hy).2 ((eval_ne y).mpr (hd _ y.property))) hzero
    · intro x _ hxy
      by_contra hprod
      obtain ⟨hg',he⟩ := mul_ne_zero_iff.mp hprod
      have ht' := hmax x (mem_filter.mpr ⟨mem_univ _,hg'⟩)
      have hsub := hx _ x.property _ y.property ((eval_ne x).mp he)
      exact hxy (Subtype.ext (eq_of_subset_of_card_le hsub ht').symm)
    exact fun hz ↦ False.elim (hz (mem_univ _))
  simpa only [Fintype.card_coe] using hli.fintype_card_le_finrank.trans (rank_bound t k)

/-- Count small intersections separately for each fixed trace outside J.
In each fiber the missing coordinates of a raised set form a blocker. -/
lemma small_intersections [Fintype n] (uc : IsUnionClosed A) {k : ℕ}
    (hv : ∀ T ⊆ J, A.Shatters T → T.card ≤ k) (t : ℕ) :
    #{x ∈ A | (J ∩ x).card ≤ t} ≤ (outside A J).card * (t+k).choose k := by
  obtain ⟨r,h,hr⟩ := exists_restricted uc J
  let S := A.filter (fun x ↦ (J ∩ x).card ≤ t)
  have hs : Set.MapsTo (fun x ↦ x \ J) (↑S) (↑(outside A J)) :=
    fun x hx ↦ mem_image_of_mem _ (mem_filter.mp hx).1
  change S.card ≤ _
  rw [card_eq_sum_card_fiberwise hs]
  apply le_trans _ (le_of_eq (show ∑ _ ∈ outside A J, (t+k).choose k =
      (outside A J).card * (t+k).choose k from by simp))
  refine sum_le_sum fun z _ ↦ ?_
  apply small_pairs t k J (fun x ↦ J \ r x)
  · exact fun _ hx ↦ (mem_filter.mp (mem_filter.mp hx).1).2
  · intro x hx
    exact hv _ sdiff_subset (h.shatters (mem_filter.mp (mem_filter.mp hx).1).1)
  · intro x hx i hi hix
    exact (Finset.mem_sdiff.mp hi).2 (h.le x (mem_filter.mp (mem_filter.mp hx).1).1
      (mem_inter.mp hix).2)
  intro x hx y hy he
  obtain ⟨hx,hxz⟩ := mem_filter.mp hx
  obtain ⟨hy,hyz⟩ := mem_filter.mp hy
  apply h.base x (mem_filter.mp hx).1 y (mem_filter.mp hy).1
  intro i hi
  by_cases hj : i ∈ J
  · by_contra hn
    exact he i (Finset.mem_sdiff.mpr ⟨hj,hn⟩) (mem_inter.mpr ⟨hj,hi⟩)
  have heq : y \ J = r x \ J := hyz.trans (hxz.symm.trans (hr x).symm)
  have : i ∈ r x \ J := heq ▸ Finset.mem_sdiff.mpr ⟨hi,hj⟩
  exact (Finset.mem_sdiff.mp this).1

lemma intersection_total (A : Finset (Finset n)) (J : Finset n) :
    ∑ x ∈ A, (J ∩ x).card = ∑ i ∈ J, (up A i).card := by
  calc
    _ = ∑ x ∈ A, ∑ i ∈ J, (if i ∈ x then 1 else (0 : ℕ)) := by
      refine sum_congr rfl fun x _ ↦ ?_
      have e : J ∩ x = J.filter (· ∈ x) := by ext; simp
      simp [e]
    _ = _ := by rw [sum_comm]; simp [up]

/-- Integrate over the lower tail of the size distribution. -/
lemma lower_tail [Fintype n] (uc : IsUnionClosed A) {k : ℕ}
    (hv : ∀ T ⊆ J, A.Shatters T → T.card ≤ k) (t : ℕ) :
    A.card * (t+1) ≤ (∑ i ∈ J, (up A i).card) +
       (outside A J).card * (t+k+1).choose (k+1) := by
  have hc : ∀ x ∈ A, t+1 ≤ (J ∩ x).card +
      ∑ i ∈ range (t+1), if (J ∩ x).card ≤ i then 1 else 0 := by
    intro x _
    have eq : (range (t+1)).filter ((J ∩ x).card ≤ ·) = Ico (J ∩ x).card (t+1) := by
      ext i
      simp [and_comm]
    simp [eq,Nat.card_Ico]
    omega
  have h := sum_le_sum hc
  rw [sum_const,nsmul_eq_mul,sum_add_distrib,intersection_total,sum_comm (s:=A)] at h
  have hl := sum_le_sum (s:=range (t+1)) (fun i _ ↦ small_intersections uc hv i)
  rw [← mul_sum,Nat.sum_range_add_choose] at hl
  simp only [Nat.cast_id,sum_boole] at h
  exact h.trans (Nat.add_le_add_left hl _)

theorem frankl_polynomial_local [Fintype n] (uc : IsUnionClosed A) (hJ : J.Nonempty) {k t : ℕ}
    (hv : ∀ T ⊆ J, A.Shatters T → T.card ≤ k)
    (hbig : J.card * A.card + 2 * ((outside A J).card * (t+k+1).choose (k+1))
      ≤ 2 * (A.card * (t+1))) :
    ∃ i ∈ J, (1 / 2 : ℚ) * #A ≤ #{x ∈ A | i ∈ x} := by
  by_contra! he
  have hf : ∀ i ∈ J, 2 * (up A i).card < A.card := by
    intro i hi
    have h : (2:ℚ) * #{x ∈ A | i ∈ x} < #A := by linarith [he i hi]
    unfold up
    exact_mod_cast h
  have hs := sum_lt_sum_of_nonempty hJ hf
  simp only [sum_const,nsmul_eq_mul,Nat.cast_id,← mul_sum] at hs
  have hl := lower_tail uc hv t
  omega

theorem frankl_polynomial [Fintype n] [Nonempty n] (uc : IsUnionClosed A) {t : ℕ}
    (hbig : Fintype.card n * A.card + 2 * (t+A.vcDim+1).choose (A.vcDim+1)
      ≤ 2 * (A.card * (t+1))) :
    ∃ i : n, (1 / 2 : ℚ) * #A ≤ #{x ∈ A | i ∈ x} := by
  have hv : ∀ T ⊆ (univ : Finset n), A.Shatters T → T.card ≤ A.vcDim :=
    fun _ _ h ↦ h.card_le_vcDim
  have hc : (outside A univ).card ≤ 1 := by
    rw [card_le_one]
    intro a ha b hb
    obtain ⟨x,_,rfl⟩ := mem_image.mp ha
    obtain ⟨y,_,rfl⟩ := mem_image.mp hb
    ext i; simp [Finset.mem_sdiff]
  have e := Nat.mul_le_mul_right ((t+A.vcDim+1).choose (A.vcDim+1)) hc
  rw [one_mul] at e
  rw [← card_univ] at hbig
  obtain ⟨i,_,hi⟩ := frankl_polynomial_local (t:=t) uc univ_nonempty hv
    ((Nat.add_le_add_left (Nat.mul_le_mul_left 2 e) _).trans hbig)
  exact ⟨i,hi⟩
#print axioms small_pairs
#print axioms frankl_polynomial_local
#print axioms frankl_polynomial
end FranklRise

/-
# A numerical instance of the VC-dimension criterion
-/

open Finset UnionClosed
namespace FranklRise
variable {n : Type*} [DecidableEq n] [Fintype n] [Nonempty n] {A : Finset (Finset n)}

theorem frankl_of_vc_le (uc : IsUnionClosed A) {k t : ℕ} (hk : A.vcDim ≤ k)
    (hbig : Fintype.card n * A.card + 2 * (t+k+1).choose (k+1)
      ≤ 2 * (A.card * (t+1))) :
    ∃ i : n, (1 / 2 : ℚ) * #A ≤ #{x ∈ A | i ∈ x} := by
  have hv : ∀ T ⊆ (univ : Finset n), A.Shatters T → T.card ≤ k :=
    fun _ _ h ↦ h.card_le_vcDim.trans hk
  have hc : (outside A univ).card ≤ 1 := by
    rw [card_le_one]
    intro a ha b hb
    obtain ⟨x,_,rfl⟩ := mem_image.mp ha
    obtain ⟨y,_,rfl⟩ := mem_image.mp hb
    ext i; simp [Finset.mem_sdiff]
  have e := Nat.mul_le_mul_right ((t+k+1).choose (k+1)) hc
  rw [one_mul] at e
  rw [← card_univ] at hbig
  obtain ⟨i,_,hi⟩ := frankl_polynomial_local (t:=t) uc univ_nonempty hv
    ((Nat.add_le_add_left (Nat.mul_le_mul_left 2 e) _).trans hbig)
  exact ⟨i,hi⟩

theorem example_30 (uc : IsUnionClosed A) (hn : Fintype.card n = 30)
    (hk : A.vcDim ≤ 5) (hm : 33649 ≤ A.card) :
    ∃ i : n, (1 / 2 : ℚ) * #A ≤ #{x ∈ A | i ∈ x} := by
  apply frankl_of_vc_le (t:=17) uc hk
  rw [hn,show Nat.choose (17+5+1) (5+1) = 100947 by decide]
  omega

#print axioms example_30
end FranklRise

