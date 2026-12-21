import FranklQuadratic

/-!
# Frankl's conjecture and local frequency costs

Author: OpenAI GPT-6, December 2026. See README.md for the statements.
The construction extends the companion FranklQuadratic argument using
arbitrary powers with one common tag.
-/

/-
# Preserving frequency gaps in tagged powers

A column of size d among m rows has cost index at most h when its
gap m−2d is at least m/h. Products with a common tag keep the same
gap in each individual cell, up to a universal factor.
-/
noncomputable section
namespace FranklCost
open Finset FranklQuadratic

def Safe (m d h : ℕ) : Prop := m + 2*h*d ≤ h*m

instance (m d h : ℕ) : Decidable (Safe m d h) :=
  inferInstanceAs (Decidable (m + 2*h*d ≤ h*m))

lemma Safe.rare {m d h : ℕ} (hp : 0 < m) (hs : Safe m d h) : 2*d < m := by
  by_contra! he
  unfold Safe at hs
  linarith [Nat.mul_le_mul_left h he]

lemma Safe.mono {m d h k : ℕ} (hp : 0 < m) (hs : Safe m d h) (hk : h ≤ k) :
    Safe m d k := by
  have hh := hs.rare hp
  unfold Safe at *
  nlinarith

variable {α J K : Type*} [DecidableEq α] [DecidableEq J] [Fintype J]
  [DecidableEq K] [Fintype K]

def repeated (B : Finset J → K → Finset (Finset α)) (w : ℕ)
    (D : Finset J) (p : Fin w × K) := B D p.2

omit [Fintype J] [DecidableEq α] [DecidableEq J] [DecidableEq K] in
lemma volume_repeated (B : Finset J → K → Finset (Finset α)) (w : ℕ)
    (D : Finset J) : volume (repeated B w D) = (volume (B D)) ^ w := by
  unfold volume repeated
  rw [Fintype.prod_prod_type]
  simp only [prod_const,card_univ,Fintype.card_fin]

omit [Fintype J] [Fintype K] [DecidableEq K] in
lemma stable_repeated {B : Finset J → K → Finset (Finset α)} (h : Stable B) (w : ℕ) :
    Stable (repeated B w) := fun D E p => h D E p.2

omit [DecidableEq α] [DecidableEq K] in
lemma negligible_repeated {B : Finset J → K → Finset (Finset α)} {R : ℝ}
    (hp : 0 < R) (hm : 2 * ∑ D ∈ others J, volume (B D) < R)
    {w : ℕ} (hw : 0 < w) : 2 * ∑ D ∈ others J, volume (repeated B w D) < R^w := by
  obtain ⟨w,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hw.ne'
  have hn (D : Finset J) : 0 ≤ volume (B D) :=
    prod_nonneg fun _ _ => Nat.cast_nonneg _
  have he (D : Finset J) (hD : D ∈ others J) : volume (B D) ≤ R := by
    have h := single_le_sum (f:=fun D => volume (B D)) (fun D _ => hn D) hD
    linarith [hn D]
  calc
    _ ≤ 2 * ∑ D ∈ others J, volume (B D) * R^w := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply sum_le_sum
      intro D hD
      rw [volume_repeated,pow_succ']
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hn D) (he D hD) w) (hn D)
    _ < _ := by
      rw [← sum_mul,← mul_assoc,pow_succ]
      exact (mul_lt_mul_of_pos_right hm (pow_pos hp w)).trans_eq (mul_comm _ _)

lemma grid_safe {B : Finset J → K → Finset (Finset α)} {R : ℝ}
    (hj : 1 ≤ Fintype.card J) (hR : 0 < R) (hc : ∀ j, volume (B {j}) = R)
    (hm : 2 * ∑ D ∈ others J, volume (B D) < R)
    {l : ℕ} (hl : l ≤ Fintype.card J) (z : (K × α) ⊕ J)
    (hz : (Fintype.card J:ℝ)*R ≤ l*((Fintype.card J:ℝ)*R -
      2 * ∑ j : J, (count (panel (B {j}) {j}) z:ℝ))) :
    Safe #(grid B) (count (grid B) z) (3*l) := by
  have hb : ∑ D ∈ others J, (count (panel (B D) D) z:ℝ) ≤
      ∑ D ∈ others J, volume (B D) := by
    refine sum_le_sum fun D _ => ?_
    rw [← panel_card (B D) D]
    exact_mod_cast card_le_card (filter_subset _ _)
  have hE := mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (α:=ℝ) l)
  have hv := mul_le_mul_of_nonneg_left hm.le (Nat.cast_nonneg (α:=ℝ) l)
  have hd := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hl) hR.le
  have hn : 1 ≤ (Fintype.card J : ℝ) := by exact_mod_cast hj
  unfold Safe
  suffices (#(grid B):ℝ) + 2*(3*(l:ℝ)) * count (grid B) z ≤
      3*(l:ℝ) * #(grid B) by exact_mod_cast this
  rw [grid_card,grid_hits,separate_tags,separate_tags]
  simp only [hc,sum_const,card_univ,nsmul_eq_mul]
  linarith only [hE,hv,hd,hz,hm,mul_le_mul_of_nonneg_right hn hR.le]

lemma grid_point_safe {B : Finset J → K → Finset (Finset α)} {R : ℝ}
    (hj : 1 ≤ Fintype.card J) (hR : 0 < R) (hc : ∀ j, volume (B {j}) = R)
    (hs : ∀ j k, (B {j} k).Nonempty)
    (hm : 2 * ∑ D ∈ others J, volume (B D) < R)
    {l : ℕ} (hl : l ≤ Fintype.card J) (i : K) (a : α)
    (hz : (Fintype.card J:ℝ) ≤ l*((Fintype.card J:ℝ) -
      2 * ∑ j : J, freq (B {j} i) a)) :
    Safe #(grid B) (count (grid B) (.inl (i,a))) (3*l) := by
  apply grid_safe hj hR hc hm hl
  simp only [fun j => panel_hit (B {j}) {j} i a (hs j i),hc,← mul_sum]
  linarith only [mul_le_mul_of_nonneg_left hz hR.le]

lemma grid_tag_safe {B : Finset J → K → Finset (Finset α)} {R : ℝ}
    (hj : 3 ≤ Fintype.card J) (hR : 0 < R) (hc : ∀ j, volume (B {j}) = R)
    (hm : 2 * ∑ D ∈ others J, volume (B D) < R) (j : J) :
    Safe #(grid B) (count (grid B) (.inr j)) (3*Fintype.card J) := by
  apply grid_safe (by omega) hR hc hm le_rfl
  simp only [panel_tag,mem_singleton,hc,sum_ite_eq,mem_univ,if_true]
  have hn : 3 ≤ (Fintype.card J:ℝ) := by exact_mod_cast hj
  have he := mul_le_mul_of_nonneg_right hn hR.le
  linarith only [mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α:=ℝ) (Fintype.card J))]

end FranklCost
#print axioms FranklCost.grid_safe
end

/-
# Repeating all cells with a common tag

The general safe index is 3t. Subsidy cells have the stronger index
6m₀ depending only on the old family, uniformly over designs and powers.
-/
noncomputable section
namespace FranklCost
open Finset UnionClosed FranklQuadratic
set_option synthInstance.maxSize 1024

lemma broad_rate {m b t s : ℕ} (h : Budget m b t s) {u v : ℝ} (hu : u ≤ 1) (hv : 0 ≤ v)
    (hc : 2 * (((m : ℝ) - b)*u + b*v) + 1 ≤ m) :
    (t:ℝ) ≤ (2*m:ℕ) * ((t:ℝ) - 2 * (((t : ℝ) - s)*u + s*v)) := by
  have ht : 10 * (m : ℝ) ≤ t := by exact_mod_cast h.large
  have h1 : (m:ℝ)*s ≤ (b:ℝ)*t := by exact_mod_cast h.lo
  have h2 : (b:ℝ)*t < m*((s:ℝ)+1) := by exact_mod_cast h.hi
  have h3 := mul_le_mul_of_nonneg_left (show u-v ≤ 1 by linarith) (sub_nonneg.mpr h1)
  have h4 := mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg (α:=ℝ) t)
  push_cast
  linarith

variable {α : Type*} [DecidableEq α] {J : Type} [Fintype J] [DecidableEq J]
  {A : Finset (Finset α)} {x : α} {R S : J → Finset J} {f : J → J}
  {k s L w : ℕ}

abbrev RepeatedGround (α : Type*) (J : Type) [Fintype J] (m L w : ℕ) :=
  ((Fin w × Slot J m L) × Point α J) ⊕ J

def family (A : Finset (Finset α)) (x : α) (R S : J → Finset J) (f : J → J) (L w : ℕ) :=
  grid (repeated (blocks A x R S f L) w)

lemma family_uc (uc : IsUnionClosed A) (x : α) (R S : J → Finset J) (f : J → J)
    (L w : ℕ) : IsUnionClosed (family A x R S f L w) :=
  grid_uc (stable_repeated (blocks_stable uc x R S f L) w)

lemma family_big (e : Scheme A x R S f k s L) (w : ℕ) :
    2^(Fintype.card J*(Fintype.card J-1)*w) ≤ #(family A x R S f L w) := by
  have ht := e.rates.tiny
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card J by omega)
  let B := repeated (blocks A x R S f L) w
  have he : panel (B {i}) {i} ⊆ family A x R S f L w :=
    fun _ h => mem_biUnion.mpr ⟨{i},mem_univ _,h⟩
  refine le_trans ?_ (card_le_card he)
  have hh : ((2:ℝ)^(Fintype.card J*(Fintype.card J-1)*w)) ≤ #(panel (B {i}) {i}) := by
    rw [panel_card,pow_mul,volume_repeated,e.singleton]
    exact pow_le_pow_left₀ (by positivity) e.mass_lower w
  exact_mod_cast hh

lemma family_gap (e : Scheme A x R S f k s L) (hw : 0 < w)
    (z : RepeatedGround α J #A L w) :
    Safe #(family A x R S f L w) (count (family A x R S f L w) z) (3*Fintype.card J) := by
  have hp := pow_pos e.mass_pos w
  have hc (i : J) : volume (repeated (blocks A x R S f L) w {i}) =
      mainMass J A x s L ^ w := by rw [volume_repeated,e.singleton]
  have hm := negligible_repeated e.mass_pos e.negligible hw
  have ht := e.rates.tiny
  rcases z with ⟨⟨⟨n,l⟩,a⟩⟩|⟨i⟩
  · apply grid_point_safe (by omega) hp hc (fun i p => e.blocks_ne R S f L i p.2) hm le_rfl
    have he : (1:ℝ) ≤ (Fintype.card J:ℝ) - 2 * ∑ i, freq (blocks A x R S f L {i} l) a :=
      by linarith [e.gap l a]
    exact le_mul_of_one_le_right (Nat.cast_nonneg _) he
  exact grid_tag_safe ht hp hc hm i

lemma family_low (e : Scheme A x R S f k s L) (hw : 0 < w)
    (n : Fin w) (p : Fin (copies #A L) × J) (a : Point α J) :
    Safe #(family A x R S f L w)
      (count (family A x R S f L w) (.inl ((n,.inr p),a))) (6*#A) := by
  have hp := pow_pos e.mass_pos w
  have hc (i : J) : volume (repeated (blocks A x R S f L) w {i}) =
      mainMass J A x s L ^ w := by rw [volume_repeated,e.singleton]
  have hm := negligible_repeated e.mass_pos e.negligible hw
  have ht := e.rates.tiny
  have hl := e.rates.large
  rw [show 6*#A = 3*(2*#A) by omega]
  apply grid_point_safe (by omega) hp hc (fun i p => e.blocks_ne R S f L i p.2) hm (by omega)
  have he (i : J) : freq (funded (Private J) A x S {i} p.2) a =
      if p.2 ∈ S i then freq (subsidy J (Private J) A x true) a else
        freq (subsidy J (Private J) A x false) a := by
    by_cases h : p.2 ∈ S i <;> simp [funded,h]
  simp only [repeated,blocks,singleton_ne_empty,↓reduceIte,he]
  rw [sum_binary,e.regular.col]
  exact broad_rate e.rates (freq_le_one (e.subsidy_ne false) a) (by unfold freq; positivity)
    (e.subsidy_rate a)

end FranklCost
#print axioms FranklCost.family_low
#print axioms FranklCost.family_gap
end

/-
# Shared markers in repeated blocks

The markers of a signed direction have identical incidence columns
across every copy, even though their private points are independent.
-/
noncomputable section
namespace FranklCost
open Finset UnionClosed FranklQuadratic
open FranklDimension (Dominates incidence maximalColumns)
set_option synthInstance.maxSize 1024

variable {α : Type*} [DecidableEq α] {J : Type} [Fintype J] [DecidableEq J]
  {A : Finset (Finset α)} {x : α} {R S : J → Finset J} {f : J → J}
  {k s L w : ℕ}

def extra (A : Finset (Finset α)) (b : ℕ) :=
  (maximalColumns A).filter fun M => ¬ Safe #A #M b

lemma represented {H : Finset α} (h : Dominates A H) :
    maximalColumns A ⊆ H.image (incidence A) := by
  intro C hC
  obtain ⟨hc,hmax⟩ := mem_filter.mp hC
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hc
  obtain ⟨v,hv,hd⟩ := h u hu
  have he : v ∈ A.biUnion id := by
    obtain ⟨X,hx,hu'⟩ := mem_biUnion.mp hu
    exact mem_biUnion.mpr ⟨X,hx,hd X hx hu'⟩
  refine mem_image.mpr ⟨v,hv,hmax (incidence A v) (mem_image_of_mem _ he) ?_⟩
  intro X hX
  obtain ⟨hx,hu'⟩ := mem_filter.mp hX
  exact mem_filter.mpr ⟨hx,hd X hx hu'⟩

lemma extra_size {H U : Finset α} {b : ℕ} (h : Dominates A (H ∪ U))
    (hu : ∀ u ∈ U, Safe #A (count A u) b) : #(extra A b) ≤ #H := by
  suffices extra A b ⊆ H.image (incidence A) from (card_le_card this).trans card_image_le
  intro C hC
  obtain ⟨hc,hf⟩ := mem_filter.mp hC
  obtain ⟨u,hu',rfl⟩ := mem_image.mp (represented h hc)
  rcases mem_union.mp hu' with he|he
  · exact mem_image_of_mem _ he
  exact (hf (hu u he)).elim

def topPoints (α : Type*) (J : Type) [Fintype J] [DecidableEq J] [DecidableEq α]
    (m L : ℕ) (i : Fin w) : Finset (RepeatedGround α J m L w) :=
  univ.image Sum.inr ∪ univ.image (fun q => Sum.inl ((i,Sum.inl q),Sum.inr none))

def otherPoints (A : Finset (Finset α)) (J : Type) [Fintype J] [DecidableEq J] (L w : ℕ) :
    Finset (RepeatedGround α J #A L w) :=
  ((univ : Finset (Fin w × (Fin (copies #A L) × J))) ×ˢ A.biUnion id).image
    (fun p => Sum.inl ((p.1.1,Sum.inr p.1.2),Sum.inl p.2))

lemma topPoints_card (α : Type*) (J : Type) [Fintype J] [DecidableEq J] [DecidableEq α]
    (m L : ℕ) (i : Fin w) : #(topPoints α J m L i) ≤ 3 * Fintype.card J := by
  unfold topPoints
  refine (card_union_le _ _).trans ((Nat.add_le_add card_image_le card_image_le).trans ?_)
  simp only [card_univ,Fintype.card_prod,Fintype.card_bool]
  omega

lemma otherPoints_low (e : Scheme A x R S f k s L) (hw : 0 < w) :
    ∀ u ∈ otherPoints A J L w,
      Safe #(family A x R S f L w) (count (family A x R S f L w) u) (6 * #A) := by
  intro u hu
  obtain ⟨p,_,rfl⟩ := mem_image.mp hu
  exact family_low e hw _ _ _

lemma marker_shared {D : Finset J} {X Y : Finset (Point α J)}
    (hx : X ∈ high α (Private J) D) (hy : Y ∈ high α (Private J) D)
    {a : Point α J} (ha : a ∈ X) : Sum.inr none ∈ Y := by
  by_cases hd : D = ∅
  · simp [high,hd] at hx
    simp [hx] at ha
  rcases (high_mem hd).mp hy with rfl|⟨j,z,_,rfl⟩ <;> simp [hole]

lemma shared (A : Finset (Finset α)) (x : α) (R S : J → Finset J) (f : J → J)
    (L : ℕ) (i : Fin w) :
    Dominates (family A x R S f L w) (topPoints α J #A L i ∪ otherPoints A J L w) := by
  intro z hz
  rcases z with ⟨⟨⟨n,q|p⟩,a⟩⟩|⟨j⟩
  · refine ⟨.inl ((i,.inl q),.inr none),mem_union_left _
      (mem_union_right _ (mem_image_of_mem _ (mem_univ q))),?_⟩
    intro X hx hy
    obtain ⟨D,_,hd⟩ := mem_biUnion.mp hx
    obtain ⟨T,ht,rfl⟩ := mem_image.mp hd
    rw [pack_left] at hy ⊢
    have hm := Fintype.mem_piFinset.mp ht (n,.inl q)
    have hn := Fintype.mem_piFinset.mp ht (i,.inl q)
    by_cases h : D = ∅
    · simp [repeated,blocks,h] at hm
    simp only [repeated,blocks,h,↓reduceIte] at hm hn
    exact marker_shared hm hn hy
  · obtain ⟨X,hx,hy⟩ := mem_biUnion.mp hz
    obtain ⟨D,_,hd⟩ := mem_biUnion.mp hx
    obtain ⟨T,ht,rfl⟩ := mem_image.mp hd
    have hm := Fintype.mem_piFinset.mp ht (n,.inr p)
    simp only [repeated,blocks] at hm
    split at hm
    · simp at hm
    obtain ⟨b,hb,rfl⟩ := subsidy_support hm ((pack_left _ _ _ _).mp hy)
    exact ⟨_,mem_union_right _ (mem_image_of_mem _
      (show ((n,p),b) ∈ (univ ×ˢ A.biUnion id) from mem_product.mpr ⟨mem_univ _,hb⟩)),
      fun _ _ h => h⟩
  exact ⟨_,mem_union_left _ (mem_union_left _ (mem_image_of_mem _ (mem_univ j))),fun _ _ h => h⟩

lemma family_columns (A : Finset (Finset α)) (x : α) (R S : J → Finset J) (f : J → J)
    (L : ℕ) (hw : 0 < w) :
    #(maximalColumns (family A x R S f L w)) ≤ scale A L * Fintype.card J * w := by
  let i : Fin w := ⟨0,hw⟩
  refine (maximal_le (shared A x R S f L i)).trans ((card_union_le _ _).trans ?_)
  refine (Nat.add_le_add (topPoints_card α J #A L i) card_image_le).trans ?_
  simp only [card_product,card_univ,Fintype.card_prod,Fintype.card_fin,scale]
  linarith [Nat.le_mul_of_pos_right (3*Fintype.card J) hw]

lemma family_extra (e : Scheme A x R S f k s L) (hw : 0 < w) :
    #(extra (family A x R S f L w) (6 * #A)) ≤ 3 * Fintype.card J :=
  (extra_size (shared A x R S f L ⟨0,hw⟩) (otherPoints_low e hw)).trans
    (topPoints_card _ _ _ _ _)

end FranklCost
#print axioms FranklCost.family_extra
#print axioms FranklCost.family_columns
end

/-
# The two-threshold and pointwise equivalences

Even after allowing an arbitrary fixed number h of exceptional columns,
with a uniform gap allowed to depend on h, a linear exponent whose slope
is independent of h is equivalent to the full conjecture.
-/
namespace FranklCost
open Finset FranklQuadratic UnionClosed
open FranklDimension (maximalColumns)
set_option synthInstance.maxSize 1024
universe u

/-- A linear exponent in the number of maximal columns. The multiplicative
constant on the family size may depend arbitrarily on both thresholds. -/
def LinearRate : Prop :=
  ∀ b : ℕ, ∃ C : ℕ, ∀ h : ℕ, ∃ N : ℕ,
    ∀ (α : Type u) [Nonempty α] [DecidableEq α] (F : Finset (Finset α)),
      F ≠ {∅} → IsUnionClosed F → Rare F →
      (∀ z, Safe #F (count F z) h) → #(extra F b) ≤ h →
      #F ≤ 2^(C * #(maximalColumns F) + N)

/-- Each maximal column is charged at a rate depending only on an upper
bound for the reciprocal of its doubled gap from one half. No growth
condition is imposed on the cost function. -/
def Pointwise : Prop :=
  ∃ f : ℕ → ℕ, ∀ (α : Type u) [Nonempty α] [DecidableEq α] (F : Finset (Finset α)),
    F ≠ {∅} → IsUnionClosed F → Rare F → ∀ g : Finset (Finset α) → ℕ,
    (∀ M ∈ maximalColumns F, Safe #F #M (g M)) →
    #F ≤ 2^(∑ M ∈ maximalColumns F, f (g M))

lemma pointwise_linear (hp : Pointwise.{u}) : LinearRate.{u} := by
  obtain ⟨f,hf⟩ := hp
  intro b
  refine ⟨f b,?_⟩
  intro h
  refine ⟨h * f h,?_⟩
  intro α hn hd F ne uc rare hs he
  let g := fun M : Finset (Finset α) => if Safe #F #M b then b else h
  have hg (M : Finset (Finset α)) (hm : M ∈ maximalColumns F) : Safe #F #M (g M) := by
    unfold g
    split
    · assumption
    obtain ⟨i,_,rfl⟩ := mem_image.mp (mem_filter.mp hm).1
    exact hs i
  refine (hf α F ne uc rare g hg).trans (Nat.pow_le_pow_right (by decide) ?_)
  calc
    _ ≤ ∑ M ∈ maximalColumns F, (f b + if ¬ Safe #F #M b then f h else 0) := by
      apply sum_le_sum
      intro M _
      by_cases hm : Safe #F #M b <;> simp [g,hm]
    _ = #(maximalColumns F) * f b + #(extra F b) * f h := by
      rw [sum_add_distrib,← sum_filter,sum_const,sum_const,smul_eq_mul,smul_eq_mul]
      rfl
    _ ≤ _ := by
      rw [mul_comm (#(maximalColumns F))]
      exact Nat.add_le_add_left (Nat.mul_le_mul_right _ he) _

lemma slope_gain {t C a w N r : ℕ} (ht : C*a+3 ≤ t) (hw : N+1 ≤ w)
    (hr : r ≤ a*t*w) : C*r+N < t*(t-1)*w := by
  have ht' : C*a+1 ≤ t-1 := by omega
  have htw := Nat.mul_le_mul_right (t*w) ht'
  have hg : N < t*w := by
    exact lt_of_lt_of_le (show N < w from hw) (Nat.le_mul_of_pos_left _ (by omega))
  linarith [Nat.mul_le_mul_left C hr]

/-- Under failure, a fixed old threshold b suffices. The number h and
common gap parameter h are fixed before the arbitrary intercept N. -/
theorem amplification (hf : ¬ Frankl.{u}) :
    ∃ b : ℕ, ∀ C : ℕ, ∃ h : ℕ, ∀ N : ℕ,
    ∃ (β : Type u) (_ : Nonempty β) (_ : DecidableEq β) (F : Finset (Finset β)),
      F ≠ {∅} ∧ IsUnionClosed F ∧ Rare F ∧
      (∀ z, Safe #F (count F z) h) ∧ #(extra F b) ≤ h ∧
      2^(C * #(maximalColumns F) + N) < #F := by
  obtain ⟨α,hd,A,x,uc,ha,hq⟩ := base_of_failure hf
  have base : Base A x := ⟨uc,ha,hq⟩
  obtain ⟨L,hL⟩ := base.choose_L
  refine ⟨6*#A,?_⟩
  intro C
  let d := C*scale A L+3+10*#A
  let J := Label d
  have ht : d ≤ Fintype.card J := many_labels d
  have ht' : C*scale A L+3 ≤ Fintype.card J := (Nat.le_add_right _ _).trans ht
  have hj : 10*#A ≤ Fintype.card J := (Nat.le_add_left _ _).trans ht
  have dr := binaryDesign d (by unfold d; omega)
  have hb := budget hq (ha x) hj
  have hk : 0 < 2^d/2 := by have := dr.twice; omega
  obtain ⟨f,hf',hr⟩ := dr.toRegular.matching hk
  obtain ⟨S,hs,sub⟩ := dr.toRegular.down (hb.under dr.twice)
  have e : Scheme A x marks S f (2^d/2) (count A x * Fintype.card J / #A) L :=
    ⟨base,dr,⟨hf',hr⟩,hs,sub,hb,hL⟩
  refine ⟨3 * Fintype.card J,?_⟩
  intro N
  let w := N+1
  let F := family A x marks S f L w
  have hw : 0 < w := Nat.succ_pos _
  have hm : 2^(Fintype.card J*(Fintype.card J-1)*w) ≤ #F := family_big e w
  have hgain := slope_gain ht' (show N+1 ≤ w from le_rfl)
    (family_columns A x marks S f L hw)
  have hi : 2^(C * #(maximalColumns F) + N) < #F :=
    (Nat.pow_lt_pow_right (by decide : 1 < (2:ℕ)) hgain).trans_le hm
  have hpos : 0 < #F := (Nat.zero_le _).trans_lt hi
  have hn : F ≠ {∅} := by
    intro he
    have he' : #F = 1 := he ▸ card_singleton _
    exact hi.not_ge (he'.trans_le (Nat.one_le_pow _ _ (by decide)))
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card J by omega)
  exact ⟨RepeatedGround α J #A L w,⟨.inr i⟩,inferInstance,F,hn,
    family_uc uc x marks S f L w,fun z => (family_gap e hw z).rare hpos,
    family_gap e hw,family_extra e hw,hi⟩

theorem frankl_iff_linear : Frankl.{u} ↔ LinearRate.{u} := by
  constructor
  · intro h b
    refine ⟨0,fun _ => ⟨0,?_⟩⟩
    intro α hn hd F ne uc ha _ _
    obtain ⟨i,hi⟩ := h α F ne uc
    have hh : 2 * (count F i:ℚ) < #F := by exact_mod_cast ha i
    unfold count at hh
    linarith
  intro h
  by_contra hf
  obtain ⟨b,hb⟩ := amplification hf
  obtain ⟨C,hC⟩ := h b
  obtain ⟨k,hk⟩ := hb C
  obtain ⟨N,hN⟩ := hC k
  obtain ⟨β,hn,hd,F,ne,uc,ha,hs,he,hg⟩ := hk N
  exact hg.not_ge (hN β F ne uc ha hs he)

theorem frankl_iff_pointwise : Frankl.{u} ↔ Pointwise.{u} := by
  refine ⟨?_,fun hp => frankl_iff_linear.mpr (pointwise_linear hp)⟩
  intro h
  refine ⟨fun _ => 0,?_⟩
  intro α hn hd F ne uc ha _ _
  obtain ⟨i,hi⟩ := h α F ne uc
  have hh : 2 * (count F i:ℚ) < #F := by exact_mod_cast ha i
  unfold count at hh
  linarith

end FranklCost
#print axioms FranklCost.amplification
#print axioms FranklCost.frankl_iff_linear
#print axioms FranklCost.frankl_iff_pointwise
