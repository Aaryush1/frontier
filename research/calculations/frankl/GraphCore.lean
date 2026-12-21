import GraphProfiles
/-! Layerwise projection bounds for a core and disjoint exterior blocks. -/
namespace FranklGraph
open Finset UnionClosed Real
variable {n : Type*} [DecidableEq n]
variable {A B C G H : Finset (Finset n)} {x y Z : Finset n} {i j : n}

lemma separate_losses (h : Disjoint B C) (i : n)
    (hb : ∀ r ∈ B, i ∈ r) (hc : ∀ r ∈ C, i ∉ r)
    (hi : ∀ x ∈ H, i ∉ x) :
    losses (B ∪ C) H ≤ losses B H + losses C H := by
  unfold losses
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro x hx
  have ix := hi _ hx
  have eq : dropBlock (B ∪ C) x = dropBlock B x ∪ dropBlock C x := image_union _ _
  have dl : Disjoint (dropBlock B x) (dropBlock C x) := by
    apply disjoint_left.mpr
    intro r a b
    obtain ⟨s,hs,rfl⟩ := mem_image.mp a
    obtain ⟨t,ht,e⟩ := mem_image.mp b
    have m : i ∈ t \ x := e.symm ▸ mem_sdiff.mpr ⟨hb s hs,ix⟩
    exact hc t ht (mem_sdiff.mp m).1
  rw [eq,card_union_of_disjoint h,card_union_of_disjoint dl]
  omega

lemma local_loss_bound (sep : Set.PairwiseDisjoint (↑H : Set (Finset n)) id)
    (F : Finset (Finset n)) (h : F.card ≤ 2^H.card) :
    2*losses F H ≤ H.card*F.card := by
  by_cases e : F = ∅
  · simp [e,losses]
  have p := card_pos.mpr (nonempty_iff_ne_empty.mpr e)
  have le : (F.card:ℝ) ≤ 2^H.card := by exact_mod_cast h
  have pos : (0:ℝ)<F.card := by exact_mod_cast p
  have upper := log_le_log pos le
  rw [log_pow] at upper
  have g : 2*(losses F H:ℝ) ≤ H.card*(F.card:ℝ) := by
    apply le_of_mul_le_mul_right _ (log_pos (show (1:ℝ)<2 by norm_num))
    linarith [bound_losses H sep F,mul_le_mul_of_nonneg_left upper pos.le]
  exact_mod_cast g

/-- It suffices to bound the number of different patterns outside Z.
Splitting on the coordinates of Z incurs no projection loss. -/
lemma layer_loss_bound (sep : Set.PairwiseDisjoint (↑H : Set (Finset n)) id)
    (hz : ∀ x ∈ H, Disjoint x Z) (A : Finset (Finset n))
    (cap : (dropBlock A Z).card ≤ 2^H.card) :
    2*losses A H ≤ H.card*A.card := by
  induction k : A.card using Nat.strong_induction_on generalizing A with
  | h m ih =>
    by_cases uniform : ∀ s ∈ A, ∀ t ∈ A, ∀ i ∈ Z, i ∈ s → i ∈ t
    · have inj : Set.InjOn (· \ Z) (↑A) := by
        intro s hs t ht e
        change s \ Z = t \ Z at e
        ext i
        by_cases hi : i ∈ Z
        · exact ⟨uniform _ hs _ ht _ hi,uniform _ ht _ hs _ hi⟩
        have eq : i ∈ s \ Z ↔ i ∈ t \ Z := by rw [e]
        simpa [hi] using eq
      unfold dropBlock at cap
      rw [card_image_of_injOn inj] at cap
      rw [← k]
      exact local_loss_bound sep A cap
    push Not at uniform
    obtain ⟨s,hs,t,ht,i,iz,si,ti⟩ := uniform
    let B := A.filter (i ∈ ·)
    let C := A.filter (i ∉ ·)
    have eq : B ∪ C = A := filter_union_filter_not_eq _ _
    have dis : Disjoint B C := disjoint_left.mpr (fun _ b c ↦
      (mem_filter.mp c).2 (mem_filter.mp b).2)
    have cnt : B.card + C.card = m := (card_union_of_disjoint dis).symm.trans
      ((congrArg card eq).trans k)
    have bp : 0 < B.card := card_pos.mpr ⟨s,mem_filter.mpr ⟨hs,si⟩⟩
    have cp : 0 < C.card := card_pos.mpr ⟨t,mem_filter.mpr ⟨ht,ti⟩⟩
    have caps {Y : Finset (Finset n)} (sub : Y ⊆ A) : (dropBlock Y Z).card ≤ 2^H.card :=
      (card_le_card (image_mono _ sub)).trans cap
    have lb := ih B.card (by omega) B (caps (filter_subset _ _)) rfl
    have lc := ih C.card (by omega) C (caps (filter_subset _ _)) rfl
    have g := separate_losses dis i (fun _ h ↦ (mem_filter.mp h).2)
      (fun _ h ↦ (mem_filter.mp h).2) (H:=H)
      (fun _ h z ↦ disjoint_left.mp (hz _ h) z iz)
    rw [eq] at g
    rw [← cnt,Nat.mul_add]
    omega

lemma large_projection (h : H.Nonempty)
    (sep : Set.PairwiseDisjoint (↑H : Set (Finset n)) id)
    (hz : ∀ x ∈ H, Disjoint x Z) (A : Finset (Finset n))
    (cap : (dropBlock A Z).card ≤ 2^H.card) :
    ∃ x ∈ H, A.card ≤ 2*(dropBlock A x).card := by
  by_contra! bad
  have each : ∀ x ∈ H, A.card < 2*(A.card - (dropBlock A x).card) := by
    intro x hx
    have := bad x hx
    omega
  have lt := sum_lt_sum_of_nonempty h each
  rw [sum_const,smul_eq_mul,← mul_sum] at lt
  exact (not_lt.mpr (layer_loss_bound sep hz A cap)) lt

/-- Each x is a disjoint block of points, appearing all together on
members avoiding i. Adjoining Z preserves all block coordinates.
The family containing i must still have more than 2^h distinct
patterns after dropping Z. -/
lemma block_pressure (uc : IsUnionClosed A) (r : Scarce A)
    (h : H.Nonempty) (ne : ∀ x ∈ H, x.Nonempty)
    (sep : Set.PairwiseDisjoint (↑H : Set (Finset n)) id)
    (sub : H ⊆ A.filter (i ∉ ·))
    (hz : ∀ x ∈ H, Disjoint x Z)
    (flat : ∀ x ∈ H, ∀ s ∈ A, i ∉ s → ∀ a ∈ x, a ∈ s → x ⊆ s) :
    2^H.card < (dropBlock (col A i) Z).card := by
  by_contra! cap
  obtain ⟨x,hx,large⟩ := large_projection h sep hz _ cap
  obtain ⟨j,jx⟩ := ne x hx
  obtain ⟨ha,ix⟩ := mem_filter.mp (sub hx)
  have upper : (col A i).card ≤ 2*((col A i).filter (j ∈ ·)).card :=
    large.trans (Nat.mul_le_mul_left _ (add_block_cost uc ha jx))
  have lower := flat_half uc ha jx ix (fun s hs ni a ax as' ↦ flat _ hx _ hs ni a ax as' jx)
  have cnt := card_filter_add_card_filter_not (s:=A) (i ∈ ·)
  have eq := card_filter_add_card_filter_not (s:=A.filter (j ∈ ·)) (i ∈ ·)
  rw [filter_comm (s:=A) (p:=(j ∈ ·)) (q:=(i ∈ ·)),
    filter_comm (s:=A) (p:=(j ∈ ·)) (q:=(i ∉ ·))] at eq
  have z := r j
  unfold col at upper z
  omega

/-- The subfamily generated by nonempty sets avoiding both points. -/
def beyond (G : Finset (Finset n)) (i j : n) :=
  (G \ (col G i ∪ col G j)).erase ∅

lemma beyond_iff : x ∈ beyond G i j ↔ x ∈ G ∧ i ∉ x ∧ j ∉ x ∧ x ≠ ∅ := by
  simp only [beyond,mem_erase,mem_sdiff,mem_union,col,mem_filter]
  tauto

lemma beyond_cap (gen : Generates A G) (i j : n) :
    (A \ (col A i ∪ col A j)).card ≤ 2^(beyond G i j).card := by
  have g : Generates A (G.erase ∅) := by
    refine ⟨(erase_subset _ _).trans gen.1,?_⟩
    intro s hs a as'
    obtain ⟨x,hx,ax,xs⟩ := gen.2 s hs a as'
    exact ⟨x,mem_erase.mpr ⟨nonempty_iff_ne_empty.mp ⟨_,ax⟩,hx⟩,ax,xs⟩
  have eq : (G.erase ∅ \ (col (G.erase ∅) i ∪ col (G.erase ∅) j)) = beyond G i j := by
    ext x
    simp only [beyond_iff,mem_sdiff,mem_erase,mem_union,col,mem_filter]
    tauto
  rw [← eq]
  exact both_absent_codes g i j

/-- In a strict counterexample, among generators avoiding an active
point i, the generators which intersect another one cannot all contain
a single common point j. -/
theorem nonstar_core (uc : IsUnionClosed A) (gen : Generates A G) (r : Scarce A)
    (hi : (col G i).Nonempty) (j : n) :
    ∃ x ∈ G, i ∉ x ∧ j ∉ x ∧ ∃ y ∈ G, i ∉ y ∧ x ≠ y ∧ ∃ a, a ∈ x ∧ a ∈ y := by
  by_contra bad
  let H := beyond G i j
  have no : ∀ x ∈ H, ∀ y ∈ G, i ∉ y → ∀ a ∈ x, a ∈ y → x = y := by
    intro x h y hy iy a ax ay
    obtain ⟨gx,ix,jx,_⟩ := beyond_iff.mp h
    exact Classical.byContradiction (fun e ↦ bad ⟨x,gx,ix,jx,y,hy,iy,e,a,ax,ay⟩)
  have core : ∃ y ∈ G, i ∉ y ∧ j ∈ y := by
    obtain ⟨x,hx,ix,y,hy,iy,ne,a,ax,ay⟩ := intersect_outside uc gen r hi
    exact ⟨x,hx,ix,by by_contra nj;exact bad ⟨x,hx,ix,nj,y,hy,iy,ne,a,ax,ay⟩⟩
  let K := (G.filter (i ∉ ·)).filter (j ∈ ·)
  let Z := K.biUnion id
  obtain ⟨w,hw,iw,jw⟩ := core
  have wk : w ∈ K := mem_filter.mpr ⟨mem_filter.mpr ⟨hw,iw⟩,jw⟩
  have z : Z ∈ A := union_present uc (fun _ k ↦ gen.1
    (mem_filter.mp (mem_filter.mp k).1).1) ⟨_,wk⟩
  have jz : j ∈ Z := mem_biUnion.mpr ⟨_,wk,jw⟩
  have d : ∀ x ∈ H, Disjoint x Z := by
    intro x h
    apply disjoint_left.mpr
    intro a ax az
    obtain ⟨y,k,ay⟩ := mem_biUnion.mp az
    obtain ⟨hy,jy⟩ := mem_filter.mp k
    obtain ⟨gy,iy⟩ := mem_filter.mp hy
    have e := no _ h _ gy iy a ax ay
    exact (beyond_iff.mp h).2.2.1 (e.symm ▸ jy)
  have cap : (dropBlock (col A i) Z).card < 2^H.card := by
    have le := add_block_cost (i:=i) uc z jz
    have eq : ((A.filter (i ∈ ·)).filter (j ∈ ·)) = col A i ∩ col A j := by
      ext s
      simp only [mem_inter,col,mem_filter]
      tauto
    rw [eq] at le
    exact lt_of_le_of_lt le ((both_rare r i j).trans_le (beyond_cap gen i j))
  have h : H.Nonempty := by
    obtain ⟨u,k⟩ := hi
    have m : u \ Z ∈ dropBlock (col A i) Z :=
      mem_image_of_mem _ (mem_filter.mpr ⟨gen.1 (mem_filter.mp k).1,(mem_filter.mp k).2⟩)
    by_contra nh
    rw [not_nonempty_iff_eq_empty.mp nh,card_empty,pow_zero] at cap
    have p := card_pos.mpr ⟨_,m⟩
    omega
  have sep : Set.PairwiseDisjoint (↑H : Set (Finset n)) id := by
    intro x hx y hy ne
    obtain ⟨gy,iy,_⟩ := beyond_iff.mp hy
    exact disjoint_left.mpr (fun a ax ay ↦ ne (no _ hx _ gy iy a ax ay))
  have sub : H ⊆ A.filter (i ∉ ·) := by
    intro x hx
    obtain ⟨gx,ix,_⟩ := beyond_iff.mp hx
    exact mem_filter.mpr ⟨gen.1 gx,ix⟩
  have ne : ∀ x ∈ H, x.Nonempty :=
    fun _ h ↦ nonempty_iff_ne_empty.mpr (beyond_iff.mp h).2.2.2
  apply (not_lt.mpr cap.le)
  refine block_pressure uc r h ne sep sub d ?_
  intro x hx s hs ns a ax as'
  obtain ⟨y,hy,ay,ys⟩ := gen.2 s hs _ as'
  have e := no _ hx _ hy (fun iy ↦ ns (ys iy)) a ax ay
  exact e.symm ▸ ys
end FranklGraph
#print axioms FranklGraph.layer_loss_bound
#print axioms FranklGraph.nonstar_core
