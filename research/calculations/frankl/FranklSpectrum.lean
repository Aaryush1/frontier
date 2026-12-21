import FranklDivisibility

/-!
# Prescribing the size of separating regular families

OpenAI GPT-6 with subagents, December 2026. See Spectrum.md. Compare
Long Mathematics on exact sizes for regular families. We select
cyclically invariant patterns of nonblank coordinates in a product,
trim minimal rows to a target, then correct the omission counts.
This result is conditional on a failure of Frankl's conjecture.
-/

/-
# Rows indexed by their nonempty coordinates

Each coordinate is blank or takes a nonempty row from A. Restrict
the set of nonblank coordinates to an upward-closed family H.
-/
noncomputable section
namespace FranklSizes
open Finset FranklTight FranklMix FranklFill UnionClosed

variable {α G : Type*} [DecidableEq α] [DecidableEq G] [Fintype G]
  {A : Finset (Finset α)} {S T : Finset G} {H : Finset (Finset G)}

def choices (A : Finset (Finset α)) (S : Finset G) (i : G) :=
  if i ∈ S then A else {∅}

def rows (A : Finset (Finset α)) (H : Finset (Finset G)) :=
  H.biUnion fun S => box (choices A S)

def Up (H : Finset (Finset G)) : Prop := ∀ S ∈ H, ∀ T, S ⊆ T → T ∈ H

def ground (A : Finset (Finset α)) (G : Type*) [Fintype G] [DecidableEq G] :
    Finset ((G × α) ⊕ Empty) :=
  ((univ : Finset G) ×ˢ points A).image Sum.inl

lemma ground_size (A : Finset (Finset α)) (G : Type*) [Fintype G] [DecidableEq G] :
    #(ground A G) = Fintype.card G * #(points A) := by
  rw [ground,card_image_of_injective _ Sum.inl_injective,card_product,card_univ]

lemma rows_sub : points (rows A H) ⊆ ground A G := by
  intro z hz
  rcases z with ⟨i,x⟩|e
  case inr => cases e
  obtain ⟨v,hv,h⟩ := mem_biUnion.mp hz
  obtain ⟨S,_,hv⟩ := mem_biUnion.mp hv
  obtain ⟨f,hf,e⟩ := mem_image.mp hv
  change Sum.inl (i,x) ∈ v at h
  rw [← e,pack_left] at h
  have hh := Fintype.mem_piFinset.mp hf i
  unfold choices at hh
  split at hh
  · exact mem_image.mpr ⟨(i,x),mem_product.mpr ⟨mem_univ _,row_points hh h⟩,rfl⟩
  · rw [mem_singleton.mp hh] at h
    exact (notMem_empty _ h).elim

omit [Fintype G] in
lemma choices_stable (uc : IsUnionClosed A) : Stable (choices (G:=G) A) := by
  intro S T i s hs t ht
  by_cases he : i ∈ S <;> by_cases hd : i ∈ T <;> simp [choices,he,hd] at hs ht ⊢
  · exact uc _ hs _ ht
  · simpa [ht] using hs
  · simpa [hs] using ht
  · simp [hs,ht]

lemma rows_uc (uc : IsUnionClosed A) (hh : Up H) : IsUnionClosed (rows A H) := by
  intro x hx y hy
  obtain ⟨S,hS,hd⟩ := mem_biUnion.mp hx
  obtain ⟨T,_,he⟩ := mem_biUnion.mp hy
  obtain ⟨s,hs,rfl⟩ := mem_image.mp hd
  obtain ⟨t,ht,rfl⟩ := mem_image.mp he
  refine mem_biUnion.mpr ⟨S∪T,hh _ hS _ subset_union_left,mem_image.mpr
    ⟨fun k => s k ∪ t k,?_,?_⟩⟩
  · exact Fintype.mem_piFinset.mpr fun k => choices_stable uc S T k _
      (Fintype.mem_piFinset.mp hs k) _ (Fintype.mem_piFinset.mp ht k)
  · rw [pack_join,empty_union]

lemma rows_disjoint (he : ∅ ∉ A) (h : S ≠ T) :
    Disjoint (box (choices A S)) (box (choices A T)) := by
  have hn : ∃ i, ¬(i ∈ S ↔ i ∈ T) := by
    by_contra! hn
    exact h (Finset.ext hn)
  obtain ⟨i,hi⟩ := hn
  apply box_disjoint (k:=i)
  by_cases hs : i ∈ S <;> by_cases ht : i ∈ T <;> simp_all [choices]

lemma box_count (A : Finset (Finset α)) (S : Finset G) :
    #(box (choices A S)) = #A ^ #S := by
  rw [FranklMix.box,panel,card_image_of_injective _ (pack_inj _),Fintype.card_piFinset]
  have hc (i : G) : #(choices A S i) = if i ∈ S then #A else 1 := by
    unfold choices
    split <;> simp
  simp_rw [hc]
  rw [← prod_filter]
  simp

lemma row_count (he : ∅ ∉ A) (H : Finset (Finset G)) :
    #(rows A H) = ∑ S ∈ H, #A ^ #S := by
  rw [rows,card_biUnion (fun _ _ _ _ e => rows_disjoint he e)]
  simp only [box_count]

end FranklSizes

end

/-
# Position symmetry and the regular input

For each ground point the global degree equals its input frequency
times the number of rows with that position nonblank. Translation
invariance makes the latter number independent of the position.
-/
noncomputable section
namespace FranklSizes
open Finset FranklTight FranklMix FranklFill UnionClosed

variable {α G : Type*} [DecidableEq α] [DecidableEq G] [Fintype G]
  {A : Finset (Finset α)} {S : Finset G} {H : Finset (Finset G)} {d : ℕ}

structure Regular (A : Finset (Finset α)) (d : ℕ) : Prop where
  closed : IsUnionClosed A
  used : (points A).Nonempty
  blank : ∅ ∉ A
  degree : ∀ i ∈ points A, count A i = d
  rare : 2*d < #A

lemma all_count (he : ∅ ∉ A) (G : Type*) [Fintype G] [DecidableEq G] :
    #(rows A (univ : Finset (Finset G))) = (#A+1)^Fintype.card G := by
  rw [row_count he]
  simpa only [powerset_univ,prod_const,card_univ] using
    (prod_add_one (univ : Finset G) (f:=fun _ => #A)).symm

def activity (m : ℕ) (H : Finset (Finset G)) (i : G) :=
  ∑ S ∈ H, if i ∈ S then m ^ #S else 0

lemma activity_le (he : ∅ ∉ A) (H : Finset (Finset G)) (i : G) :
    activity #A H i ≤ #(rows A H) := by
  rw [row_count he]
  apply sum_le_sum
  intro S _
  split <;> omega

lemma cell_activity (a : Regular A d) (S : Finset G) (i : G) {x : α} (hx : x ∈ points A) :
    count (FranklMix.box (choices A S)) (.inl (i,x)) * #A =
      (if i ∈ S then #A ^ #S else 0) * d := by
  have hm : 0 < #A := (Nat.zero_le _).trans_lt a.rare
  have hn : (choices A S i).Nonempty := by
    unfold choices
    split
    · exact card_pos.mp hm
    · exact singleton_nonempty _
  have hh := panel_hit _ (∅:Finset Empty) i x hn
  rw [← panel_card _ (∅:Finset Empty)] at hh
  change (count (FranklMix.box (choices A S)) (.inl (i,x)) : ℝ) =
    (#(FranklMix.box (choices A S)) : ℝ) * freq (choices A S i) x at hh
  rw [box_count] at hh
  by_cases hi : i ∈ S
  · rw [if_pos hi]
    rw [show choices A S i = A from if_pos hi,freq,a.degree x hx,← mul_div_assoc] at hh
    exact_mod_cast (eq_div_iff (by positivity : (#A:ℝ) ≠ 0)).mp hh
  · rw [if_neg hi,zero_mul]
    rw [show choices A S i = {∅} from if_neg hi] at hh
    have e : freq {∅} x = 0 := by simp [freq,count]
    rw [e,mul_zero] at hh
    exact mul_eq_zero_of_left (by exact_mod_cast hh) _

lemma rows_activity (a : Regular A d) (H : Finset (Finset G)) (i : G) {x : α}
    (hx : x ∈ points A) :
    count (rows A H) (.inl (i,x)) * #A = activity #A H i * d := by
  rw [count,rows,filter_biUnion,card_biUnion,activity,sum_mul,sum_mul]
  · exact sum_congr rfl fun S _ => cell_activity a S i hx
  · intro _ _ _ _ h
    exact (rows_disjoint a.blank h).mono (filter_subset _ _) (filter_subset _ _)

variable [AddCommGroup G]

omit [Fintype G] in
lemma activity_same (h : Invariant H) (m : ℕ) (i j : G) : activity m H i = activity m H j := by
  apply sum_bij (fun S _ => shift (j-i) S)
  · exact fun S hs => h S hs _
  · exact fun _ _ _ _ e => shift_inj _ e
  · intro T ht
    exact ⟨_,h T ht (-(j-i)),by simp⟩
  · intro S _
    have e : j ∈ shift (j-i) S ↔ i ∈ S := by rw [mem_shift]; simp
    simp only [e,card_shift]

lemma uniform (a : Regular A d) (h : Invariant H) (y : (G × α) ⊕ Empty)
    (hy : y ∈ ground A G) :
    count (rows A H) y * #A = activity #A H 0 * d := by
  obtain ⟨⟨i,x⟩,hi,rfl⟩ := mem_image.mp hy
  rw [rows_activity a H i (mem_product.mp hi).2,activity_same h #A i 0]

end FranklSizes

end

/-
# Removing the orbit of a minimal support

At most N m^N rows are lost per orbit, compared to (m+1)^N
initial rows. Translation symmetry survives each cut.
-/
noncomputable section
namespace FranklSizes
open Finset FranklTight FranklMix FranklFill UnionClosed
open scoped Classical

variable {α G : Type*} [DecidableEq α] [DecidableEq G] [Fintype G] [AddCommGroup G]
  {A : Finset (Finset α)} {H : Finset (Finset G)} {d k : ℕ}

lemma row_bound (a : Regular A d) (h : Invariant H) {z : (G × α) ⊕ Empty}
    (hz : z ∈ ground A G) :
    (#A+1) * #(rows A H) ≤ 2 * #A * #(avoid (rows A H) z) := by
  have hm : 2 * count (rows A H) z * #A ≤ #(rows A H) * (#A-1) := by
    rw [mul_assoc,uniform a h _ hz,mul_left_comm]
    exact Nat.mul_le_mul (activity_le a.blank H 0) (by have := a.rare; omega)
  have he := split_row (rows A H) z
  have hr : #A-1+1 = #A := by have := a.rare; omega
  nlinarith only [hm,congrArg (fun m => #(rows A H) * m) hr,congrArg (fun n => #A*n) he]

lemma same_omissions (a : Regular A d) (h : Invariant H) {x y : (G × α) ⊕ Empty}
    (hx : x ∈ ground A G) (hy : y ∈ ground A G) :
    #(avoid (rows A H) x) = #(avoid (rows A H) y) := by
  have he : count (rows A H) x = count (rows A H) y :=
    Nat.eq_of_mul_eq_mul_right ((Nat.zero_le _).trans_lt a.rare)
      ((uniform a h x hx).trans (uniform a h y hy).symm)
  have := split_row (rows A H) x
  have := split_row (rows A H) y
  omega

lemma cut_support (a : Regular A d) (hh : Up H) (hi : Invariant H) (hn : H.Nonempty) :
    ∃ T : Finset (Finset G), Up T ∧ Invariant T ∧ #T < #H ∧
      ∀ z, #(avoid (rows A H) z) ≤ #(avoid (rows A T) z) +
        Fintype.card G * #A ^ Fintype.card G := by
  obtain ⟨S,hs,hmin⟩ := exists_min_image H card hn
  let T := H \ orbit S
  have hu : Up T := by
    intro X hx Y he
    obtain ⟨hX,ho⟩ := mem_sdiff.mp hx
    refine mem_sdiff.mpr ⟨hh X hX Y he,fun hY => ho ?_⟩
    obtain ⟨g,_,rfl⟩ := mem_image.mp hY
    have e := eq_of_subset_of_card_le he ((card_shift _ _).le.trans (hmin X hX))
    rw [e]
    exact mem_image.mpr ⟨g,mem_univ _,rfl⟩
  have ht : Invariant T := by
    intro X hx g
    obtain ⟨hX,ho⟩ := mem_sdiff.mp hx
    refine mem_sdiff.mpr ⟨hi _ hX g,fun he => ho ?_⟩
    obtain ⟨b,_,hb⟩ := mem_image.mp he
    have e := congrArg (shift (-g)) hb
    exact mem_image.mpr ⟨-g+b,mem_univ _,by simpa using e⟩
  have hl : #T < #H := by
    apply card_lt_card
    refine (ssubset_iff_of_subset sdiff_subset).mpr ⟨S,hs,?_⟩
    exact fun hx => (mem_sdiff.mp hx).2 (mem_image.mpr ⟨0,mem_univ _,shift_zero _⟩)
  have he : rows A H ⊆ rows A T ∪ rows A (orbit S) := by
    intro y hy
    obtain ⟨X,hX,HX⟩ := mem_biUnion.mp hy
    by_cases hx : X ∈ orbit S
    · exact mem_union.mpr (.inr (mem_biUnion.mpr ⟨X,hx,HX⟩))
    exact mem_union.mpr (.inl (mem_biUnion.mpr ⟨X,mem_sdiff.mpr ⟨hX,hx⟩,HX⟩))
  have ho : #(rows A (orbit S)) ≤ Fintype.card G * #A ^ Fintype.card G := by
    have hc : #(orbit S) ≤ Fintype.card G := card_image_le.trans_eq card_univ
    rw [row_count a.blank]
    calc
      _ ≤ ∑ _X ∈ orbit S, #A ^ Fintype.card G := sum_le_sum fun X _ =>
        Nat.pow_le_pow_right ((Nat.zero_le _).trans_lt a.rare) (card_le_univ X)
      _ = #(orbit S) * #A ^ Fintype.card G := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ hc
  refine ⟨T,hu,ht,hl,fun z => ?_⟩
  have hw := card_le_card (filter_subset_filter (fun s => z ∉ s) he)
  rw [filter_union] at hw
  exact hw.trans ((card_union_le _ _).trans
    (Nat.add_le_add_left ((card_le_card (filter_subset _ _)).trans ho) _))

end FranklSizes

end

/-
# Get just above the desired omission count

Among invariant upward-closed support families still meeting the
omission target, take one of least size. One more orbit would be too
much, which bounds the overshoot.
-/
noncomputable section
namespace FranklSizes
open Finset FranklTight FranklMix FranklFill UnionClosed
open scoped Classical
universe u

variable {α : Type u} [DecidableEq α] {A : Finset (Finset α)} {d k : ℕ}

theorem coarse (a : Regular A d) (G : Type*) [DecidableEq G] [Fintype G] [AddCommGroup G]
    (hk : 0 < k) (ht : 2*k ≤ (#A+1)^Fintype.card G) :
    ∃ F : Finset (Finset ((G × α) ⊕ Empty)),
      IsUnionClosed F ∧ points F ⊆ ground A G ∧
      (∀ z ∈ ground A G, k ≤ #(avoid F z) ∧
        #(avoid F z) ≤ k + Fintype.card G * #A ^ Fintype.card G) ∧
      (#A+1)*#F ≤ 2*#A*(k + Fintype.card G * #A ^ Fintype.card G) := by
  obtain ⟨x,hx⟩ := a.used
  let y : (G × α) ⊕ Empty := .inl (0,x)
  have hy : y ∈ ground A G := mem_image.mpr ⟨(0,x),mem_product.mpr ⟨mem_univ _,hx⟩,rfl⟩
  let W := univ.filter fun H : Finset (Finset G) =>
    Up H ∧ Invariant H ∧ k ≤ #(avoid (rows A H) y)
  have hW : W.Nonempty := by
    refine ⟨univ,mem_filter.mpr ⟨mem_univ _,fun _ _ _ _ => mem_univ _,
      fun _ _ _ => mem_univ _,?_⟩⟩
    have h := row_bound (H:=univ) a (fun _ _ _ => mem_univ _) hy
    rw [all_count a.blank] at h
    by_contra! he
    have hr := a.rare
    nlinarith [Nat.mul_le_mul_left (#A+1) ht,Nat.mul_lt_mul_of_pos_left he
      (show 0 < 2*#A by omega)]
  obtain ⟨H,hH,hm⟩ := exists_min_image W card hW
  obtain ⟨hu,hi,he⟩ := (mem_filter.mp hH).2
  have hn : H.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.mp h] at he
    simp [rows,avoid] at he
    omega
  obtain ⟨T,ht',hi',hl,hcut⟩ := cut_support a hu hi hn
  have hb : #(avoid (rows A T) y) < k := by
    by_contra! h
    exact hl.not_ge (hm T (mem_filter.mpr ⟨mem_univ _,ht',hi',h⟩))
  have hx' := (hcut y).trans (Nat.add_le_add_right hb.le _)
  refine ⟨rows A H,rows_uc a.closed hu,rows_sub,?_,
    (row_bound a hi hy).trans (Nat.mul_le_mul_left _ hx')⟩
  intro z hz
  rw [same_omissions a hi hz hy]
  exact ⟨he,hx'⟩

end FranklSizes

end

/-
# Hitting an omission target exactly

Whenever a point is omitted too many times, delete a minimal row
omitting it. Closure survives and the sum of positive excesses drops.
-/
namespace FranklSizes
open Finset FranklTight FranklFill UnionClosed

variable {α : Type*} [DecidableEq α] {A : Finset (Finset α)} {V : Finset α}
  {k : ℕ} {i : α} {s : Finset α}

def excess (A : Finset (Finset α)) (V : Finset α) (k : ℕ) :=
  ∑ i ∈ V, (#(avoid A i) - k)

lemma erase_avoid (hs : s ∈ avoid A i) :
    #(avoid (A.erase s) i) = #(avoid A i)-1 := by
  rw [avoid,filter_erase]
  exact card_erase_of_mem hs

lemma minimal_erase (hc : IsUnionClosed A) (hs : s ∈ avoid A i)
    (hm : ∀ t ∈ avoid A i, #s ≤ #t) : IsUnionClosed (A.erase s) := by
  intro u hu v hv
  obtain ⟨he,ht⟩ := mem_erase.mp hu
  refine mem_erase.mpr ⟨?_,hc u ht v (mem_erase.mp hv).2⟩
  intro e
  have h : u ⊆ s := e ▸ subset_union_left
  exact he (eq_of_subset_of_card_le h (hm u (mem_filter.mpr
    ⟨ht,fun hx => (mem_filter.mp hs).2 (h hx)⟩)))

lemma progress (hi : i ∈ V) (hk : k < #(avoid A i)) (hs : s ∈ avoid A i) :
    excess (A.erase s) V k < excess A V k := by
  apply sum_lt_sum
  · intro j _
    exact Nat.sub_le_sub_right (card_le_card (filter_subset_filter _ (erase_subset _ _))) _
  · exact ⟨i,hi,by rw [erase_avoid hs]; omega⟩

theorem prune (hc : IsUnionClosed A) (ha : ∃ i ∈ V, k ≤ #(avoid A i)) :
    ∃ B ⊆ A, IsUnionClosed B ∧ #A ≤ #B + excess A V k ∧
      (∀ i ∈ V, #(avoid B i) ≤ k) ∧ ∃ i ∈ V, #(avoid B i) = k := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    by_cases he : ∀ i ∈ V, #(avoid A i) ≤ k
    · obtain ⟨i,hi,h⟩ := ha
      exact ⟨A,Subset.rfl,hc,Nat.le_add_right _ _,he,i,hi,le_antisymm (he _ hi) h⟩
    push Not at he
    obtain ⟨i,hi,hk⟩ := he
    obtain ⟨s,hs,hm⟩ := exists_min_image (avoid A i) card
      (card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) hk))
    have hs' := (mem_filter.mp hs).1
    obtain ⟨B,hb,hu,hl,ht,hx⟩ := ih _ (erase_ssubset hs') (minimal_erase hc hs hm)
      ⟨i,hi,by rw [erase_avoid hs]; omega⟩
    have hp := progress hi hk hs
    rw [card_erase_of_mem hs'] at hl
    exact ⟨B,hb.trans (erase_subset _ _),hu,by omega,ht,hx⟩

lemma rows_and_degree (hs : points A ⊆ V) {w : ℕ} (h : ∀ i ∈ V, count A i ≤ w) :
    #A ≤ 1 + #V * w := by
  have he : A ⊆ {∅} ∪ V.biUnion (fun i => col A i) := by
    intro s ha
    by_cases hn : s = ∅
    · exact mem_union.mpr (.inl (mem_singleton.mpr hn))
    obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr hn
    exact mem_union.mpr (.inr (mem_biUnion.mpr ⟨i,hs (row_points ha hi),mem_filter.mpr ⟨ha,hi⟩⟩))
  have hm : #(V.biUnion (fun i => col A i)) ≤ ∑ _i ∈ V, w :=
    card_biUnion_le.trans (sum_le_sum h)
  simpa using (card_le_card he).trans ((card_union_le _ _).trans (Nat.add_le_add_left hm _))

end FranklSizes

/-
# From a bounded excess to an exact size and a common degree

The adjustment first trims minimal rows until the greatest omission
count is k. A correction in blocks then raises all omission counts to
k+1. The final number of rows can be any M leaving room for that step.
-/
namespace FranklSizes
open Finset FranklTight FranklFill UnionClosed

variable {α : Type*} [DecidableEq α] {F : Finset (Finset α)} {V : Finset α}
  {δ k h M : ℕ}

lemma after_trim (uc : IsUnionClosed F) (hs : points F ⊆ V) (hv : V.Nonempty)
    (he : ∀ z ∈ V, k ≤ #(avoid F z) ∧ #(avoid F z) ≤ k + δ)
    (hk : 1 + #V * (#V*δ) < k) :
    ∃ (B : Finset (Finset α)) (a : α), IsUnionClosed B ∧
      a ∈ points B ∧ #B ≤ #F ∧ #(points B) ≤ #V ∧ #B = count B a + k ∧
      ∀ i ∈ points B, count B a ≤ count B i ∧ count B i ≤ count B a + #V*δ := by
  obtain ⟨x,hx⟩ := hv
  obtain ⟨B,hb,hc,ht,hl,a,ha,hk'⟩ := prune uc ⟨x,hx,(he x hx).1⟩
  have hp : points B ⊆ V := by
    intro z hz
    obtain ⟨s,hh,hz⟩ := mem_biUnion.mp hz
    exact hs (row_points (hb hh) hz)
  have hm : excess F V k ≤ #V*δ := by
    calc
      _ ≤ ∑ _i ∈ V, δ := sum_le_sum fun i hi => Nat.sub_le_iff_le_add'.mpr (he i hi).2
      _ = _ := by simp
  have hba := split_row B a
  have hd (i : α) (hi : i ∈ V) :
      count B a ≤ count B i ∧ count B i ≤ count B a + #V*δ := by
    have hf := (he i hi).1
    have h := hl i hi
    have := split_row B i
    have := split_row F i
    have hi' : count B i ≤ count F i := card_le_card (filter_subset_filter _ hb)
    omega
  refine ⟨B,a,hc,active_iff.mpr ?_,card_le_card hb,card_le_card hp,by omega,
    fun i hi => hd i (hp hi)⟩
  by_contra! hn
  have hbound := rows_and_degree hp (w:=#V*δ) (by
    intro i hi
    have := (hd i hi).2
    omega)
  omega

theorem adjust (uc : IsUnionClosed F) (hs : points F ⊆ V) (hv : V.Nonempty)
    (he : ∀ z ∈ V, k ≤ #(avoid F z) ∧ #(avoid F z) ≤ k + δ)
    (hk : 1 + #V * (#V*δ) < k) (hh : 2 ≤ h) (hw : 2*(#V*δ+1) < 2^h)
    (hm : #F + (2*#V*h*(#V*δ+1)+2) ≤ M) :
    ∃ B : Finset (Finset (α × ℕ)), Realizes B M (k+1) := by
  obtain ⟨A,i,hc,hi,ha,hp,hk',hd⟩ := after_trim uc hs hv he hk
  have hl : 2*#(points A)*h*(#V*δ+1)+2 ≤ M-#A := by
    have := Nat.mul_le_mul_right (#V*δ+1)
      (Nat.mul_le_mul_right h (Nat.mul_le_mul_left 2 hp))
    omega
  obtain ⟨B,hB⟩ := realize hc hi hd hh hw hl
    (show #A+1 = count A i + (k+1) by omega)
  rw [Nat.add_sub_of_le (by omega : #A ≤ M)] at hB
  exact ⟨B,hB⟩

end FranklSizes

/-
# Choosing the number of coordinates

The initial count first crosses 2k at N, so (m+1)^N is less
than 2k(m+1). A fixed multiple of N^4 m^N is then below k for
all sufficiently large k.
-/
noncomputable section
namespace FranklSizes
open Filter Topology

variable {m N : ℕ}

lemma fourth_power (m C : ℕ) :
    ∀ᶠ N : ℕ in atTop, C * N^4 * m^N < (m+1)^N := by
  have hp : 0 < (m:ℝ)+1 := by positivity
  have hs : (m:ℝ) / (m+1) < 1 := by rw [div_lt_one hp]; linarith
  have lim := (tendsto_pow_const_mul_const_pow_of_lt_one 4 (by positivity) hs).const_mul (C:ℝ)
  rw [mul_zero] at lim
  filter_upwards [lim.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1))] with N hn
  change (C:ℝ) * (N^4 * ((m:ℝ)/(m+1))^N) < 1 at hn
  rw [div_pow,← mul_div_assoc,← mul_div_assoc,div_lt_iff₀ (pow_pos hp _),one_mul,← mul_assoc] at hn
  exact_mod_cast hn

lemma choose_length (hm : 0 < m) (C : ℕ) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀, ∃ N : ℕ,
      0 < N ∧ 2*k ≤ (m+1)^N ∧ C*N^4*m^N < k := by
  obtain ⟨b,hb⟩ := eventually_atTop.1 (fourth_power m (2*(m+1)*C))
  refine ⟨(m+1)^b + 1,fun k hk => ?_⟩
  have hex : ∃ N : ℕ, 2*k ≤ (m+1)^N :=
    ⟨2*k,(Nat.lt_pow_self (show 1 < m+1 by omega)).le⟩
  let N := Nat.find hex
  have hN : 2*k ≤ (m+1)^N := Nat.find_spec hex
  have he : b < N := by
    by_contra! h
    have := Nat.pow_le_pow_right (show 0 < m+1 by omega) h
    omega
  refine ⟨N,by omega,hN,?_⟩
  have hL : (m+1)^(N-1) < 2*k := lt_of_not_ge (Nat.find_min hex (show N-1 < N by omega))
  have hU : (m+1)^N < 2*(m+1)*k := by
    have h := Nat.mul_lt_mul_of_pos_right hL (show 0 < m+1 by omega)
    rw [← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ N)] at h
    exact h.trans_eq (by ring)
  apply Nat.lt_of_mul_lt_mul_left (a:=2*(m+1))
  simpa only [mul_assoc] using (hb N he.le).trans hU

lemma capacity (hm : 0 < m) (hn : 0 < N) (n : ℕ) :
    2*(N*n*(N*m^N)+1) < 2^(N*(4+n+m)) := by
  have hw : 1+N+N+n+m*N < N*(4+n+m) := by
    nlinarith only [hn,Nat.mul_le_mul_left n hn]
  have he : 1 ≤ N^2*m^N := by change 0 < _; positivity
  calc
    _ ≤ 2*(N*N*(n+1)*m^N) := by nlinarith only [he]
    _ ≤ 2*(2^N*2^N*2^n*(2^m)^N) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul N.lt_two_pow_self.le N.lt_two_pow_self.le)
          n.lt_two_pow_self) (Nat.pow_le_pow_left m.lt_two_pow_self.le _))
    _ = 2^(1+N+N+n+m*N) := by simp only [pow_add,pow_mul,pow_one,mul_assoc]
    _ < _ := Nat.pow_lt_pow_right (by decide) hw

end FranklSizes

end

/-
# Bounding the trimming and correction costs by one polynomial
-/
namespace FranklSizes

variable {m N k : ℕ}

def cost (m n H : ℕ) := 1 + n^2 + 2*m + (m+1)*(2*n^2*H + 2*n*H + 2)

lemma cost_bound (hm : 0 < m) (hn : 0 < N) (n H : ℕ) :
    1 + (N*n) * (N*n * (N*m^N)) + 2*m*(N*m^N) +
      (m+1)*(2*(N*n)*(N*H)*(N*n*(N*m^N)+1)+2) ≤ cost m n H * N^4 * m^N := by
  let P := N^4 * m^N
  have e : 1 ≤ P := by unfold P; change 0 < _; positivity
  have h1 : N*m^N ≤ P :=
    Nat.mul_le_mul_right _ (by simpa using (Nat.pow_le_pow_right hn (by decide : 1 ≤ 4)))
  have h2 : N^2 ≤ P := (Nat.pow_le_pow_right hn (by decide : 2 ≤ 4)).trans
    (Nat.le_mul_of_pos_right _ (by positivity))
  have h3 : N^3*m^N ≤ P :=
    Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hn (by decide : 3 ≤ 4))
  calc
    _ = 1 + n^2 * (N^3*m^N) + 2*m*(N*m^N) +
        (m+1)*(2*n^2*H*P + 2*n*H*N^2 + 2*1) := by unfold P; ring
    _ ≤ P + n^2 * P + 2*m*P + (m+1)*(2*n^2*H*P + 2*n*H*P + 2*P) := by gcongr
    _ = _ := by unfold cost P; ring

lemma budgets (hm : 0 < m) (n : ℕ) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀, ∃ N h : ℕ, 0 < N ∧ 2 ≤ h ∧ 2*k ≤ (m+1)^N ∧
      2*(N*n*(N*m^N)+1) < 2^h ∧
      1 + (N*n)*(N*n*(N*m^N)) < k ∧
      2*m*(N*m^N) + (m+1)*(2*(N*n)*h*(N*n*(N*m^N)+1)+2) ≤ k := by
  let H := 4+n+m
  obtain ⟨k₀,hk⟩ := choose_length hm (cost m n H)
  refine ⟨k₀,fun k h => ?_⟩
  obtain ⟨N,hn,ht,he⟩ := hk k h
  have hc := (cost_bound hm hn n H).trans_lt he
  have hh : 2 ≤ N*H :=
    (show 2 ≤ H by unfold H; omega).trans (Nat.le_mul_of_pos_left _ hn)
  exact ⟨N,N*H,hn,hh,ht,capacity hm hn n,by omega,by omega⟩

end FranklSizes

/-
# Regular realizations at every sufficiently large size

Starting from a single regular rare family with no empty row, one
can prescribe the number k+1 of omissions at every active point
and any size M with (m+1)M ≥ (2m+1)k. Here m is fixed and k
must be large enough, independently of M.
-/
noncomputable section
namespace FranklSizes
open Finset FranklTight FranklFill UnionClosed
open scoped Classical
universe u

variable {α : Type u} [DecidableEq α] {A : Finset (Finset α)} {d : ℕ}

theorem prescribed (a : Regular A d) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ M : ℕ, (2*#A+1)*k ≤ (#A+1)*M →
      ∃ (β : Type u) (_ : DecidableEq β) (B : Finset (Finset β)), Realizes B M (k+1) := by
  have hm : 0 < #A := (Nat.zero_le _).trans_lt a.rare
  obtain ⟨k₀,hk₀⟩ := budgets hm #(points A)
  refine ⟨k₀,fun k hk M hM => ?_⟩
  obtain ⟨N,h,hn,hh,ht,hc,hw,hb⟩ := hk₀ k hk
  let : NeZero N := ⟨hn.ne'⟩
  have hu : Fintype.card (ZMod N) = N := ZMod.card N
  obtain ⟨F,hF,hs,he,hf⟩ :=
    coarse a (ZMod N) (by omega : 0 < k) (by rw [hu]; exact ht)
  rw [hu] at hf
  have hv : (ground A (ZMod N)).Nonempty := by
    obtain ⟨i,hi⟩ := a.used
    exact ⟨_,mem_image.mpr ⟨(0,i),mem_product.mpr ⟨mem_univ _,hi⟩,rfl⟩⟩
  have hz : #(ground A (ZMod N)) = N * #(points A) := by rw [ground_size,hu]
  let δ := N * #A^N
  have he' : ∀ z ∈ ground A (ZMod N), k ≤ #(avoid F z) ∧ #(avoid F z) ≤ k+δ :=
    fun z hz => by simpa only [hu] using he z hz
  let H := 2*#(ground A (ZMod N))*h*(#(ground A (ZMod N))*δ+1)+2
  have hcost : 2*#A*δ+(#A+1)*H ≤ k := by unfold H; rw [hz]; exact hb
  have hroom : #F + H ≤ M := by
    apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < #A+1)
    unfold δ at hcost
    linarith only [hcost,hf,hM]
  obtain ⟨B,hB⟩ := adjust hF hs hv he' (by rw [hz]; exact hw) hh
    (by rw [hz]; exact hc) hroom
  exact ⟨((ZMod N × α) ⊕ Empty) × ℕ,inferInstance,B,hB⟩

theorem rare_input {K : ℕ} (h : Realizes A (2*K-2) K) (hk : 3 < K) :
    Regular (A.erase ∅) (K-2) := by
  have hm := h.card
  have hs : 2*K-3 ≤ #(A.erase ∅) := by
    by_cases he : ∅ ∈ A
    · rw [card_erase_of_mem he]
      omega
    · rw [erase_eq_of_notMem he]
      omega
  refine ⟨?_,has_point (by omega),notMem_erase _ _,?_,by omega⟩
  · intro s h₁ t h₂
    refine mem_erase.mpr ⟨?_,h.closed _ (mem_erase.mp h₁).2 _ (mem_erase.mp h₂).2⟩
    intro e
    apply (mem_erase.mp h₁).1
    exact subset_empty.mp (show s ⊆ ∅ by rw [← e]; exact subset_union_left)
  · intro i hi
    have hc : count (A.erase ∅) i = count A i := by
      rw [count,filter_erase,erase_eq_of_notMem (by simp)]
    rw [active_iff,hc] at hi
    have := h.degree i (active_iff.mpr hi)
    omega

end FranklSizes

#print axioms FranklSizes.prescribed

end

/-
# The spectrum of regular separating families near one half

A failure of Frankl would realize every sufficiently large even
size at exact half. It would also give a uniform positive gap
below half at every sufficiently large size, odd or even.
-/
namespace FranklSizes
open Finset FranklTight FranklFill FranklPosterior Filter UnionClosed
universe u

def Occurs (M K : ℕ) : Prop :=
  ∃ (β : Type u) (_ : DecidableEq β) (B : Finset (Finset β)), Realizes B M K

def Conjecture := ∀ (β : Type u) [DecidableEq β] [Nonempty β], UniformStatement β

theorem spectrum (hf : ¬ Conjecture.{u}) :
    ∃ m k₀ : ℕ, ∀ k ≥ k₀, ∀ M : ℕ, (2*m+1)*k ≤ (m+1)*M → Occurs.{u} M (k+1) := by
  unfold Conjecture at hf
  push Not at hf
  obtain ⟨_,_,_,hf⟩ := hf
  obtain ⟨_,_,K,_,C,hk,_,_,h⟩ := regular_from_failure hf
  exact ⟨#(C.erase ∅),prescribed (rare_input h hk)⟩

theorem all_large_even (hf : ¬ Conjecture.{u}) :
    ∀ᶠ K : ℕ in atTop, Occurs.{u} (2*K) K := by
  obtain ⟨m,k₀,g⟩ := spectrum hf
  filter_upwards [eventually_ge_atTop (k₀+1)] with K hK
  have he : K-1+1 = K := by omega
  have h := g (K-1) (by omega) (2*K) (by
    nlinarith [Nat.sub_le K 1,Nat.mul_le_mul_left m (Nat.sub_le K 1)])
  rwa [he] at h

theorem frankl_iff_unbounded_exclusions :
    Conjecture.{u} ↔ ∀ n : ℕ, ∃ K ≥ n, ¬ Occurs.{u} (2*K) K := by
  constructor
  · intro h n
    refine ⟨2*n+3,by omega,?_⟩
    rintro ⟨_,_,B,hB⟩
    have := divides_of_frankl h hB.closed hB.half (by rw [hB.card]; omega)
    rw [hB.card] at this
    omega
  · intro e
    by_contra h
    obtain ⟨n,hn⟩ := eventually_atTop.mp (all_large_even h)
    obtain ⟨K,hK,h⟩ := e n
    exact h (hn K hK)

theorem all_large_gap (hf : ¬ Conjecture.{u}) :
    ∃ c : ℕ, 0 < c ∧ ∀ᶠ M : ℕ in atTop, ∃ K, Occurs.{u} M K ∧ M < 2*K ∧
      M ≤ c*(2*K-M) := by
  obtain ⟨m,k₀,g⟩ := spectrum hf
  let c := 2*(2*m+1)
  have hc : 0 < c := by unfold c; omega
  refine ⟨c,hc,?_⟩
  filter_upwards [eventually_ge_atTop (2*k₀)] with M hM
  let k := M/2 + M/c
  have he : (2*m+1)*k ≤ (m+1)*M := by
    have h := Nat.mul_div_le M c
    have h' := Nat.mul_le_mul_left (2*m+1) (Nat.mul_div_le M 2)
    unfold k
    unfold c at h ⊢
    nlinarith only [h,h']
  have hz := Nat.zero_le (M/c)
  refine ⟨k+1,g k (by unfold k; omega) M he,?_,?_⟩
  · unfold k
    omega
  · have e : M/c + 1 ≤ 2*(k+1)-M := by unfold k; omega
    have hs : M < c*(M/c+1) := Nat.lt_mul_div_succ M hc
    exact hs.le.trans (Nat.mul_le_mul_left c e)

end FranklSizes

#print axioms FranklSizes.spectrum
#print axioms FranklSizes.all_large_even
#print axioms FranklSizes.all_large_gap
#print axioms FranklSizes.frankl_iff_unbounded_exclusions
