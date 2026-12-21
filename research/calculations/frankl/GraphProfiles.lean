import FranklGraph

/-!
# Disjoint blocks and generator multiplicities

The projection bound controls total loss when each of several disjoint
blocks of coordinates is removed separately. Applying this to a family
above one point constrains the generator profiles of avoiding families.
-/
namespace FranklGraph
open Finset UnionClosed Real
variable {n : Type*} [DecidableEq n]
variable {A B C G H : Finset (Finset n)} {x y : Finset n} {i j : n}

/-- A binary entropy estimate used for the projection bound. -/
lemma dyadic_split_aux {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (le : a ≤ b) :
    a*log a + b*log b + 2*a*log 2 ≤ (a+b)*log (a+b) := by
  have ab : 0 < a+b := by positivity
  let p := a/(a+b)
  have pl : 0 < p := div_pos ha ab
  have ph : p ≤ 1/2 := (div_le_iff₀ ab).mpr (by linarith)
  have c := strictConcave_binEntropy.concaveOn.2
    (show (2:ℝ)⁻¹ ∈ Set.Icc (0:ℝ) 1 by constructor <;> norm_num)
    (show (0:ℝ) ∈ Set.Icc (0:ℝ) 1 by constructor <;> norm_num)
    (show 0 ≤ 2*p by positivity) (show 0 ≤ 1-2*p by linarith) (by ring)
  simp only [smul_eq_mul,binEntropy_two_inv,binEntropy_zero,mul_zero,add_zero,
    show 2*p*2⁻¹=p by ring] at c
  have eq : 1-p=b/(a+b) := by unfold p;field_simp;ring
  rw [binEntropy,eq,Real.log_inv,Real.log_inv,Real.log_div hb.ne' ab.ne'] at c
  unfold p at c
  rw [Real.log_div ha.ne' ab.ne'] at c
  field_simp at c
  linarith

lemma dyadic_split {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    a*log a + b*log b + 2*min a b*log 2 ≤ (a+b)*log (a+b) := by
  rcases le_total a b with h|h
  · rw [min_eq_left h]
    exact dyadic_split_aux ha hb h
  have g := dyadic_split_aux hb ha h
  rw [add_comm b a] at g
  rw [min_eq_right h]
  linarith

def dropBlock (B : Finset (Finset n)) (x : Finset n) :=
  B.image (· \ x)

/-- Total cardinality lost by dropping one block at a time. -/
def losses (B H : Finset (Finset n)) :=
  ∑ x ∈ H, (B.card - (dropBlock B x).card)

lemma losses_split (h : Disjoint B C) (i : n)
    (hb : ∀ r ∈ B, i ∈ r) (hc : ∀ r ∈ C, i ∉ r)
    (sep : Set.PairwiseDisjoint (↑H : Set (Finset n)) id) :
    losses (B ∪ C) H ≤ losses B H + losses C H + min B.card C.card := by
  have each : ∀ x ∈ H,
      (B ∪ C).card - (dropBlock (B ∪ C) x).card ≤
        (B.card - (dropBlock B x).card) + (C.card - (dropBlock C x).card)
        + if i ∈ x then min B.card C.card else 0 := by
    intro x _
    have eq : dropBlock (B ∪ C) x = dropBlock B x ∪ dropBlock C x := image_union _ _
    have bl : (dropBlock B x).card ≤ B.card := card_image_le
    have cl : (dropBlock C x).card ≤ C.card := card_image_le
    rw [eq,card_union_of_disjoint h]
    by_cases ix : i ∈ x
    · rw [if_pos ix]
      have g := card_le_card (show dropBlock B x ⊆ dropBlock B x ∪ dropBlock C x from subset_union_left)
      have j := card_le_card (show dropBlock C x ⊆ dropBlock B x ∪ dropBlock C x from subset_union_right)
      omega
    have dis : Disjoint (dropBlock B x) (dropBlock C x) := by
      apply disjoint_left.mpr
      intro r a b
      obtain ⟨s,hs,rfl⟩ := mem_image.mp a
      obtain ⟨t,ht,e⟩ := mem_image.mp b
      have m : i ∈ t \ x := e.symm ▸ mem_sdiff.mpr ⟨hb s hs,ix⟩
      exact hc t ht (mem_sdiff.mp m).1
    rw [if_neg ix,card_union_of_disjoint dis]
    omega
  have le : (H.filter (i ∈ ·)).card ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    obtain ⟨hx,ix⟩ := mem_filter.mp hx
    obtain ⟨hy,iy⟩ := mem_filter.mp hy
    by_contra ne
    exact disjoint_left.mp (sep hx hy ne) ix iy
  have t := sum_le_sum each
  simp only [sum_add_distrib,← sum_filter,sum_const,smul_eq_mul] at t
  unfold losses
  exact t.trans (Nat.add_le_add_left (by simpa using Nat.mul_le_mul_right (min B.card C.card) le) _)

/-- Projection losses for pairwise disjoint blocks satisfy the same
entropy bound as the edge count of a Boolean family. -/
lemma bound_losses (H : Finset (Finset n))
    (sep : Set.PairwiseDisjoint (↑H : Set (Finset n)) id) (A : Finset (Finset n)) :
    2*(losses A H:ℝ)*log 2 ≤ A.card*log A.card := by
  induction k : A.card using Nat.strong_induction_on generalizing A with
  | h k ih =>
    by_cases big : 1 < A.card
    · obtain ⟨s,hs⟩ := card_pos.mp (show 0 < A.card by omega)
      obtain ⟨t,ht,ne⟩ := exists_mem_ne big s
      have split : ∃ i, (∃ s ∈ A, i ∈ s) ∧ ∃ t ∈ A, i ∉ t := by
        by_cases le : s ⊆ t
        · obtain ⟨i,a,b⟩ := not_subset.mp (fun h ↦ ne (Subset.antisymm h le))
          exact ⟨i,⟨_,ht,a⟩,_,hs,b⟩
        obtain ⟨i,a,b⟩ := not_subset.mp le
        exact ⟨i,⟨_,hs,a⟩,_,ht,b⟩
      obtain ⟨i,⟨s,hs,si⟩,t,ht,ti⟩ := split
      let B := A.filter (i ∈ ·)
      let C := A.filter (i ∉ ·)
      have eq : B ∪ C = A := filter_union_filter_not_eq _ _
      have dis : Disjoint B C := disjoint_left.mpr (fun _ b c ↦
        (mem_filter.mp c).2 (mem_filter.mp b).2)
      have cnt : B.card + C.card = A.card := (card_union_of_disjoint dis).symm.trans (congrArg card eq)
      have bp : 0 < B.card := card_pos.mpr ⟨s,mem_filter.mpr ⟨hs,si⟩⟩
      have cp : 0 < C.card := card_pos.mpr ⟨t,mem_filter.mpr ⟨ht,ti⟩⟩
      have lb := ih B.card (by omega) B rfl
      have lc := ih C.card (by omega) C rfl
      have s := losses_split dis i (fun _ h ↦ (mem_filter.mp h).2)
        (fun _ h ↦ (mem_filter.mp h).2) sep
      rw [eq] at s
      have loss : (losses A H:ℝ) ≤ losses B H + (losses C H:ℝ) + min (B.card:ℝ) C.card :=
        by exact_mod_cast s
      have bd := dyadic_split (show (0:ℝ)<B.card by exact_mod_cast bp)
        (show (0:ℝ)<C.card by exact_mod_cast cp)
      have h := mul_le_mul_of_nonneg_right loss (log_pos (by norm_num : (1:ℝ)<2)).le
      have total : (B.card:ℝ)+C.card = A.card := by exact_mod_cast cnt
      rw [total] at bd
      rw [← k]
      linarith
    have nz : losses A H = 0 := by
      apply sum_eq_zero
      intro x _
      have l : (dropBlock A x).card ≤ A.card := card_image_le
      have u : A.Nonempty → (dropBlock A x).Nonempty := fun p ↦ p.image _
      have z : 0 < A.card → 0 < (dropBlock A x).card := fun h ↦ card_pos.mpr (u (card_pos.mp h))
      omega
    rw [nz]
    have a : A.card = 0 ∨ A.card = 1 := by omega
    rcases a with z|z <;> rw [← k,z] <;> norm_num

lemma small_loss (H : Finset (Finset n)) (hn : H.Nonempty)
    (sep : Set.PairwiseDisjoint (↑H : Set (Finset n)) id)
    (A : Finset (Finset n)) (an : A.Nonempty)
    (small : A.card ≤ 2^H.card) :
    ∃ x ∈ H, A.card ≤ 2*(dropBlock A x).card := by
  by_contra! no
  have each : ∀ x ∈ H, A.card < 2*(A.card - (dropBlock A x).card) := by
    intro x h
    have := no x h
    omega
  have lt := sum_lt_sum_of_nonempty hn each
  rw [sum_const,smul_eq_mul,← mul_sum] at lt
  have low : (H.card:ℝ)*A.card < 2*(losses A H:ℝ) := by unfold losses;exact_mod_cast lt
  have le : (A.card:ℝ) ≤ 2^H.card := by exact_mod_cast small
  have pos : (0:ℝ)<A.card := by exact_mod_cast card_pos.mpr an
  have upper := log_le_log pos le
  rw [log_pow] at upper
  have strict := mul_lt_mul_of_pos_right low (log_pos (show (1:ℝ)<2 by norm_num))
  linarith [bound_losses H sep A,mul_le_mul_of_nonneg_left upper pos.le]

lemma add_block_cost (uc : IsUnionClosed A) {i j : n}
    (hx : x ∈ A) (jx : j ∈ x) :
    (dropBlock (A.filter (i ∈ ·)) x).card ≤
      ((A.filter (i ∈ ·)).filter (j ∈ ·)).card := by
  apply card_le_card_of_injOn (· ∪ x)
  · intro s h
    obtain ⟨t,ht,rfl⟩ := mem_image.mp h
    obtain ⟨ha,it⟩ := mem_filter.mp ht
    change (t \ x) ∪ x ∈ (A.filter (i ∈ ·)).filter (j ∈ ·)
    rw [sdiff_union_self_eq_union]
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨uc _ ha _ hx,mem_union_left _ it⟩,mem_union_right _ jx⟩
  intro s hs t ht eq
  obtain ⟨b,_,rfl⟩ := mem_image.mp hs
  obtain ⟨c,_,rfl⟩ := mem_image.mp ht
  have z := congrArg (· \ x) eq
  simpa [union_sdiff_distrib] using z

lemma flat_half (uc : IsUnionClosed A) {i j : n}
    (hx : x ∈ A) (jx : j ∈ x) (ix : i ∉ x)
    (all : ∀ s ∈ A, i ∉ s → ∀ a ∈ x, a ∈ s → j ∈ s) :
    (A.filter (i ∉ ·)).card ≤ 2*((A.filter (i ∉ ·)).filter (j ∈ ·)).card := by
  let F := A.filter (i ∉ ·)
  have le : (F.filter (j ∉ ·)).card ≤ (F.filter (j ∈ ·)).card := by
    have sub {s t : Finset n} (h : s ∈ F.filter (j ∉ ·)) (e : s ∪ x = t ∪ x) : s ⊆ t := by
      obtain ⟨hf,no⟩ := mem_filter.mp h
      obtain ⟨ha,miss⟩ := mem_filter.mp hf
      intro a as'
      have m : a ∈ t ∪ x := e ▸ mem_union_left x as'
      exact (mem_union.mp m).resolve_right (fun ax ↦ no (all _ ha miss _ ax as'))
    apply card_le_card_of_injOn (· ∪ x)
    · intro s hs
      obtain ⟨ha,miss⟩ := mem_filter.mp (mem_filter.mp hs).1
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨uc _ ha _ hx,by simp [miss,ix]⟩,mem_union_right _ jx⟩
    exact fun _ h _ k e ↦ Subset.antisymm (sub h e) (sub k e.symm)
  have eq := card_filter_add_card_filter_not (s:=F) (j ∈ ·)
  change F.card ≤ 2*(F.filter (j ∈ ·)).card
  omega

/-- If the members avoiding an active point are generated by disjoint
blocks, either that point or a block point is abundant. -/
theorem avoiding_boolean (uc : IsUnionClosed A) {i : n}
    (hi : (A.filter (i ∈ ·)).Nonempty)
    (gen : Generates (A.filter (i ∉ ·)) H)
    (sep : Set.PairwiseDisjoint (↑H : Set (Finset n)) id)
    (ne : ∀ x ∈ H, x.Nonempty) :
    ∃ j : n, (1 / 2 : ℚ) * #A ≤ #{s ∈ A | j ∈ s} := by
  let B := A.filter (i ∈ ·)
  let F := A.filter (i ∉ ·)
  have cnt : B.card + F.card = A.card := card_filter_add_card_filter_not (s:=A) (i ∈ ·)
  have final {j : n} (h : A.card ≤ 2*(A.filter (j ∈ ·)).card) :
      (1 / 2 : ℚ) * #A ≤ #{s ∈ A | j ∈ s} := by
    have z : (A.card:ℚ) ≤ 2*((A.filter (j ∈ ·)).card:ℚ) := by exact_mod_cast h
    linarith
  by_cases h : F.card ≤ B.card
  · exact ⟨i,final (by change A.card ≤ 2*B.card;omega)⟩
  have cap : F.card ≤ 2^H.card := by
    have s := absent_codes gen i
    have eq : F.filter (i ∉ ·) = F := filter_true_of_mem (fun _ h ↦ (mem_filter.mp h).2)
    change (F.filter (i ∉ ·)).card ≤ _ at s
    rw [eq] at s
    exact s.trans (Nat.pow_le_pow_right (by decide) (card_filter_le _ _))
  have hn : H.Nonempty := by
    have bn : 0 < B.card := card_pos.mpr hi
    by_contra bad
    rw [not_nonempty_iff_eq_empty.mp bad,card_empty,pow_zero] at cap
    omega
  obtain ⟨x,hx,large⟩ := small_loss H hn sep B hi (by omega)
  obtain ⟨j,jx⟩ := ne x hx
  obtain ⟨ha,ix⟩ := mem_filter.mp (gen.1 hx)
  have upper : B.card ≤ 2*(B.filter (j ∈ ·)).card :=
    large.trans (Nat.mul_le_mul_left _ (add_block_cost uc ha jx))
  have lower : F.card ≤ 2*(F.filter (j ∈ ·)).card := by
    refine flat_half uc ha jx ix ?_
    intro s hs miss a ax as'
    obtain ⟨y,hy,ay,ys⟩ := gen.2 s (mem_filter.mpr ⟨hs,miss⟩) _ as'
    have ex : x = y := by
      by_contra bad
      exact disjoint_left.mp (sep hx hy bad) ax ay
    exact ys (ex ▸ jx)
  have eq : (B.filter (j ∈ ·)).card + (F.filter (j ∈ ·)).card = (A.filter (j ∈ ·)).card := by
    unfold B F
    rw [filter_comm (s:=A) (p:=(i ∈ ·)) (q:=(j ∈ ·)),filter_comm (s:=A) (p:=(i ∉ ·)) (q:=(j ∈ ·))]
    exact card_filter_add_card_filter_not (s:=A.filter (j ∈ ·)) (i ∈ ·)
  exact ⟨j,final (by omega)⟩

def col (A : Finset (Finset n)) (i : n) := A.filter (i ∈ ·)

def active (A : Finset (Finset n)) := (A.biUnion id).image (col A)

def Scarce (A : Finset (Finset n)) := ∀ i, 2*(col A i).card < A.card

lemma both_rare (r : Scarce A) (i j : n) :
    (col A i ∩ col A j).card < (A \ (col A i ∪ col A j)).card := by
  have eq := card_sdiff_add_card_eq_card (show col A i ∪ col A j ⊆ A from
    union_subset (filter_subset _ _) (filter_subset _ _))
  have ie := card_union_add_card_inter (col A i) (col A j)
  have x := r i
  have y := r j
  omega


def MaxColumn (G : Finset (Finset n)) (i : n) :=
  (col G i).Nonempty ∧ ∀ j, col G i ⊆ col G j → col G i = col G j

lemma Generates.col_le (gen : Generates A G) (le : col G i ⊆ col G j) :
    col A i ⊆ col A j := by
  intro s hs
  obtain ⟨ha,hi⟩ := mem_filter.mp hs
  obtain ⟨x,hx,ix,sub⟩ := gen.2 s ha i hi
  exact mem_filter.mpr ⟨ha,sub (mem_filter.mp (le (mem_filter.mpr ⟨hx,ix⟩))).2⟩

lemma MaxColumn.outside (gen : Generates A G) (h : MaxColumn G i)
    (ne : col A i ≠ col A j) : ∃ s ∈ A, i ∈ s ∧ j ∉ s := by
  have no : ¬ col G i ⊆ col G j := by
    intro e
    have eq := h.2 j e
    exact ne (Subset.antisymm (gen.col_le e) (gen.col_le eq.ge))
  obtain ⟨s,a,b⟩ := not_subset.mp no
  obtain ⟨sg,si⟩ := mem_filter.mp a
  exact ⟨s,gen.1 sg,si,fun js ↦ b (mem_filter.mpr ⟨sg,js⟩)⟩

lemma union_present (uc : IsUnionClosed A) {B : Finset (Finset n)} (sub : B ⊆ A)
    (bn : B.Nonempty) : B.biUnion id ∈ A := by
  obtain ⟨s,hs⟩ := bn
  have aux (C : Finset (Finset n)) (c : C ⊆ A) : s ∪ C.biUnion id ∈ A := by
    induction C using Finset.induction_on with
    | empty => simpa using sub hs
    | @insert t C _ ih =>
      rw [biUnion_insert,union_left_comm]
      exact uc _ (c (mem_insert_self _ _)) _ (ih ((subset_insert _ _).trans c))
  have b : s ⊆ B.biUnion id := fun _ h ↦ mem_biUnion.mpr ⟨_,hs,h⟩
  simpa only [union_eq_right.mpr b] using aux B sub

/-- Two maximal generator profiles have at least d−1 common rows,
where d counts the distinct active columns. -/
lemma columns_inside (uc : IsUnionClosed A) (gen : Generates A G)
    (hi : MaxColumn G i) (hj : MaxColumn G j) :
    (active A).card ≤ (col A i ∩ col A j).card+1 := by
  let C := insert ∅ (active A)
  have ne : ∅ ∉ active A := by
    intro bad
    obtain ⟨k,hk,e⟩ := mem_image.mp bad
    obtain ⟨s,hs,a⟩ := mem_biUnion.mp hk
    have z : s ∈ col A k := mem_filter.mpr ⟨hs,a⟩
    rw [e] at z
    exact notMem_empty _ z
  let X := (C.erase (col A i)).erase (col A j)
  have bound : X.card ≤ (col A i ∩ col A j).card := by
    apply card_le_card_of_surjOn (fun r ↦ A.filter (¬ · ⊆ r))
    intro F hf
    obtain ⟨nj,hf⟩ := mem_erase.mp hf
    obtain ⟨ni,hf⟩ := mem_erase.mp hf
    rcases mem_insert.mp hf with e|h
    · subst F
      obtain ⟨s,h⟩ := hi.1
      obtain ⟨t,k⟩ := hj.1
      have ha := gen.1 (mem_filter.mp h).1
      have ka := gen.1 (mem_filter.mp k).1
      have top := union_present uc Subset.rfl ⟨s,ha⟩
      have sub : ∀ s ∈ A, s ⊆ A.biUnion id := fun s hs _ a ↦ mem_biUnion.mpr ⟨s,hs,a⟩
      refine ⟨_,mem_inter.mpr ⟨mem_filter.mpr ⟨top,sub _ ha (mem_filter.mp h).2⟩,
        mem_filter.mpr ⟨top,sub _ ka (mem_filter.mp k).2⟩⟩,?_⟩
      exact eq_empty_of_forall_notMem (fun _ g ↦ (mem_filter.mp g).2 (sub _ (mem_filter.mp g).1))
    obtain ⟨k,_,rfl⟩ := mem_image.mp h
    obtain ⟨s,hs,si,sk⟩ := hi.outside gen ni.symm
    obtain ⟨t,ht,tj,tk⟩ := hj.outside gen nj.symm
    let H := A.filter (k ∉ ·)
    let R := H.biUnion id
    have incl : ∀ r ∈ A, k ∉ r → r ⊆ R := fun r ha p _ a ↦
      mem_biUnion.mpr ⟨r,mem_filter.mpr ⟨ha,p⟩,a⟩
    have kr : k ∉ R := by
      intro p
      obtain ⟨r,hr,rk⟩ := mem_biUnion.mp p
      exact (mem_filter.mp hr).2 rk
    have ra : R ∈ A := union_present uc (filter_subset _ _) ⟨s,mem_filter.mpr ⟨hs,sk⟩⟩
    refine ⟨R,mem_inter.mpr ⟨mem_filter.mpr ⟨ra,incl _ hs sk si⟩,
      mem_filter.mpr ⟨ra,incl _ ht tk tj⟩⟩,?_⟩
    ext r
    simp only [col,mem_filter]
    exact ⟨fun h ↦ ⟨h.1,by by_contra d;exact h.2 (incl _ h.1 d)⟩,
      fun h ↦ ⟨h.1,fun sub ↦ kr (sub h.2)⟩⟩
  have c : C.card = (active A).card+1 := card_insert_of_notMem ne
  have a := pred_card_le_card_erase (s:=C) (a:=col A i)
  have b : (C.erase (col A i)).card-1 ≤ X.card := pred_card_le_card_erase
  omega

lemma both_absent_codes (gen : Generates A G) (i j : n) :
    (A \ (col A i ∪ col A j)).card ≤ 2 ^ (G \ (col G i ∪ col G j)).card := by
  let code := fun s : Finset n ↦ G.filter (· ⊆ s)
  have recover {s t : Finset n} (h : s ∈ A \ (col A i ∪ col A j)) (e : code s = code t) :
      s ⊆ t := by
    refine gen.recover (mem_sdiff.mp h).1 ?_
    intro x hx le
    have q : x ∈ code t := e ▸ (show x ∈ code s from mem_filter.mpr ⟨hx,le⟩)
    exact (mem_filter.mp q).2
  rw [← card_powerset]
  apply card_le_card_of_injOn code
  · intro s hs
    obtain ⟨ha,no⟩ := mem_sdiff.mp hs
    refine mem_powerset.mpr ?_
    intro x hx
    obtain ⟨g,l⟩ := mem_filter.mp hx
    refine mem_sdiff.mpr ⟨g,?_⟩
    intro bad
    apply no
    rcases mem_union.mp bad with b|b
    · exact mem_union_left _ (mem_filter.mpr ⟨ha,l (mem_filter.mp b).2⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨ha,l (mem_filter.mp b).2⟩)
  exact fun _ h _ k e ↦ Subset.antisymm (recover h e) (recover k e.symm)

lemma extension_max {F : Finset (Finset n)} (hn : F.Nonempty)
    (h : F ⊆ col G i) : ∃ j, F ⊆ col G j ∧ MaxColumn G j := by
  let V := (G.biUnion id).filter fun j ↦ F ⊆ col G j
  have mem {j : n} (e : F ⊆ col G j) : j ∈ V := by
    obtain ⟨x,hx⟩ := hn
    obtain ⟨xg,jx⟩ := mem_filter.mp (e hx)
    exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨x,xg,jx⟩,e⟩
  obtain ⟨j,hj,big⟩ := V.exists_max_image (fun j ↦ (col G j).card) ⟨_,mem h⟩
  have le := (mem_filter.mp hj).2
  exact ⟨j,le,hn.mono le,fun k g ↦ eq_of_subset_of_card_le g (big k (mem (le.trans g)))⟩

lemma maximal_union (uc : IsUnionClosed A) (gen : Generates A G) (r : Scarce A)
    (hi : MaxColumn G i) (hj : MaxColumn G j) :
    (active A).card ≤ 2 ^ (G.card - (col G i ∪ col G j).card) := by
  have h := both_absent_codes gen i j
  rw [card_sdiff_of_subset (show col G i ∪ col G j ⊆ G from
    union_subset (filter_subset _ _) (filter_subset _ _))] at h
  have g := columns_inside uc gen hi hj
  have lt := both_rare r i j
  omega


/-- In a strict counterexample every active point has two intersecting
generators among the generators which avoid it. -/
lemma intersect_outside (uc : IsUnionClosed A) (gen : Generates A G) (r : Scarce A)
    (hi : (col G i).Nonempty) :
    ∃ x ∈ G, i ∉ x ∧ ∃ y ∈ G, i ∉ y ∧ x ≠ y ∧ ∃ a, a ∈ x ∧ a ∈ y := by
  by_contra bad
  let H := (G.filter (i ∉ ·)).erase ∅
  have pos : (A.filter (i ∈ ·)).Nonempty := by
    obtain ⟨s,h⟩ := hi
    obtain ⟨hg,si⟩ := mem_filter.mp h
    exact ⟨s,mem_filter.mpr ⟨gen.1 hg,si⟩⟩
  have hs : Generates (A.filter (i ∉ ·)) H := by
    constructor
    · intro x hx
      obtain ⟨hx,no⟩ := mem_filter.mp (mem_erase.mp hx).2
      exact mem_filter.mpr ⟨gen.1 hx,no⟩
    intro s h j hj
    obtain ⟨ha,ni⟩ := mem_filter.mp h
    obtain ⟨x,hx,jx,xs⟩ := gen.2 s ha j hj
    refine ⟨x,mem_erase.mpr ⟨?_,mem_filter.mpr ⟨hx,fun ix ↦ ni (xs ix)⟩⟩,jx,xs⟩
    exact nonempty_iff_ne_empty.mp ⟨j,jx⟩
  have d : Set.PairwiseDisjoint (↑H : Set (Finset n)) id := by
    intro x h y k ne
    obtain ⟨gx,nx⟩ := mem_filter.mp (mem_erase.mp h).2
    obtain ⟨gy,ny⟩ := mem_filter.mp (mem_erase.mp k).2
    exact disjoint_left.mpr (fun a ax ay ↦ bad ⟨x,gx,nx,y,gy,ny,ne,a,ax,ay⟩)
  have hn : ∀ x ∈ H, x.Nonempty :=
    fun _ h ↦ nonempty_iff_ne_empty.mpr (mem_erase.mp h).1
  obtain ⟨j,high⟩ := avoiding_boolean uc pos hs d hn
  have z : A.card ≤ 2*(col A j).card := by
    have t : (A.card:ℚ) ≤ 2*((A.filter (j ∈ ·)).card:ℚ) := by linarith
    exact_mod_cast t
  exact (not_le.mpr (r j)) z

/-- In a counterexample with g generators, d nonzero columns and a
point in p generators, the number of columns satisfies d ≤ 2^(g−p−2). -/
theorem profile_tradeoff (uc : IsUnionClosed A) (gen : Generates A G) (r : Scarce A)
    (hi : (col G i).Nonempty) :
    (active A).card ≤ 2^(G.card-((col G i).card+2)) := by
  obtain ⟨k,le,hk⟩ := extension_max hi (show col G i ⊆ col G i from Subset.rfl)
  obtain ⟨x,hx,xi,y,hy,yi,ne,a,xa,ya⟩ := intersect_outside uc gen r hk.1
  have inc : ({x,y}:Finset (Finset n)) ⊆ col G a :=
    insert_subset (mem_filter.mpr ⟨hx,xa⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨hy,ya⟩))
  obtain ⟨j,h,hj⟩ := extension_max (by simp) inc
  have sub : ({x,y}:Finset (Finset n)) ⊆ col G j \ col G k := by
    intro s hs
    refine mem_sdiff.mpr ⟨h hs,?_⟩
    intro b
    have z := (mem_filter.mp b).2
    simp only [mem_insert,mem_singleton] at hs
    rcases hs with rfl|rfl <;> contradiction
  have len : 2 ≤ (col G j \ col G k).card := by simpa [ne] using card_le_card sub
  have eq := card_sdiff_add_card (col G j) (col G k)
  rw [union_comm] at eq
  have cap := maximal_union uc gen r hk hj
  have l := card_le_card le
  exact cap.trans (Nat.pow_le_pow_right (by decide) (by omega))

/-- A criterion with no independent restriction on the number of rows. -/
theorem wide_generators_half [Nonempty n] (ha : A ≠ {∅}) (uc : IsUnionClosed A)
    (gen : Generates A G) (wide : 2^(G.card-5) < (active A).card) :
    ∃ i : n, (1 / 2 : ℚ) * #A ≤ #{x ∈ A | i ∈ x} := by
  by_cases low : RankTwo G
  · exact rank_two_half ha uc gen low
  unfold RankTwo at low
  push Not at low
  obtain ⟨i,hi⟩ := low
  by_contra! bad
  have r : Scarce A := by
    intro j
    have g : 2*((A.filter (j ∈ ·)).card:ℚ) < A.card := by linarith [bad j]
    exact_mod_cast g
  change 2 < (col G i).card at hi
  have b := profile_tradeoff uc gen r (card_pos.mp (Nat.zero_lt_of_lt hi))
  exact (not_le.mpr wide) (b.trans (Nat.pow_le_pow_right (by decide) (by omega)))
end FranklGraph
#print axioms FranklGraph.bound_losses
#print axioms FranklGraph.avoiding_boolean
#print axioms FranklGraph.profile_tradeoff
#print axioms FranklGraph.wide_generators_half
