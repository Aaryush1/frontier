import FormalConjectures.Wikipedia.UnionClosed

/-!
# A dimension bound for maximal incidence columns

Partial results on Frankl's union-closed sets conjecture.
Author: OpenAI GPT-6, December 2026. See README.md for the scope.
-/

/-
# Finite support reduction with one linear objective

Preserve each of r real moments of a probability law and do not
decrease its objective. A linear dependence among more than r+1
points can be followed in a favorable direction to the boundary.
-/

noncomputable section
namespace FranklDimension
open Finset

variable {ι δ : Type*} [Fintype δ]

lemma relation (S : Finset ι) (x : ι → δ → ℝ) (h : Fintype.card δ + 1 < #S) :
    ∃ g : ι → ℝ, (∑ i ∈ S, g i) = 0 ∧
      (∀ j : δ, (∑ i ∈ S, g i * x i j) = 0) ∧ ∃ i ∈ S, g i ≠ 0 := by
  classical
  let v (i : S) : Option δ → ℝ := fun j => Option.elim j 1 (x i)
  have hn : ¬LinearIndependent ℝ v := by
    intro he
    have hh := he.fintype_card_le_finrank
    rw [Module.finrank_pi,Fintype.card_option,Fintype.card_coe] at hh
    exact h.not_ge hh
  obtain ⟨w,hw,u,hu⟩ := Fintype.not_linearIndependent_iff.mp hn
  let g := Subtype.val.extend w (0 : ι → ℝ)
  have hg (a : S) : g a = w a := Subtype.val_injective.extend_apply _ _ _
  have hvec (j : Option δ) : (∑ i ∈ S, g i * Option.elim j 1 (x i)) = 0 := by
    have hs := congrFun hw j
    rw [Finset.sum_apply] at hs
    rw [← sum_finset_coe]
    simp only [hg]
    exact hs
  refine ⟨g,?_,fun j => hvec (some j),u,u.2,by rw [hg]; exact hu⟩
  simpa using hvec none

lemma signed_relation (S : Finset ι) (x : ι → δ → ℝ)
    (h : Fintype.card δ + 1 < #S) (f : ι → ℝ) :
    ∃ g : ι → ℝ, (∑ i ∈ S, g i) = 0 ∧
      (∀ j : δ, (∑ i ∈ S, g i * x i j) = 0) ∧
      (∑ i ∈ S, g i * f i) ≤ 0 ∧ ∃ i ∈ S, 0 < g i := by
  obtain ⟨g,hg,hx,hn⟩ := relation S x h
  by_cases hf : (∑ i ∈ S, g i * f i) ≤ 0
  · exact ⟨g,hg,hx,hf,exists_pos_of_sum_zero_of_exists_nonzero g hg hn⟩
  have h0 : (∑ i ∈ S, -g i) = 0 := by simp [hg]
  refine ⟨fun i => -g i,h0,fun j => ?_,?_,?_⟩
  · simp [neg_mul,hx j]
  · simp only [neg_mul,sum_neg_distrib]
    linarith
  apply exists_pos_of_sum_zero_of_exists_nonzero (fun i => -g i) h0
  simpa using hn

theorem thin (S : Finset ι) (x : ι → δ → ℝ) (f w : ι → ℝ)
    (hw : ∀ i ∈ S, 0 ≤ w i) (hs : (∑ i ∈ S, w i) = 1) :
    ∃ T ⊆ S, #T ≤ Fintype.card δ + 1 ∧ ∃ q : ι → ℝ,
      (∀ i ∈ T, 0 ≤ q i) ∧ (∑ i ∈ T, q i) = 1 ∧
      (∀ j : δ, (∑ i ∈ T, q i * x i j) = ∑ i ∈ S, w i * x i j) ∧
      (∑ i ∈ S, w i * f i) ≤ ∑ i ∈ T, q i * f i := by
  classical
  induction S using Finset.strongInductionOn generalizing w with
  | _ S ih =>
    by_cases h : #S ≤ Fintype.card δ + 1
    · exact ⟨S,Subset.rfl,h,w,hw,hs,fun _ => rfl,le_rfl⟩
    obtain ⟨g,h0,hx,hf,hg⟩ := signed_relation S x (lt_of_not_ge h) f
    let P := S.filter (fun i => 0 < g i)
    have hp : P.Nonempty := by
      obtain ⟨i,hi,hgi⟩ := hg
      exact ⟨i,mem_filter.mpr ⟨hi,hgi⟩⟩
    obtain ⟨a,ha,hmin⟩ := exists_min_image P (fun i => w i / g i) hp
    obtain ⟨ha,hga⟩ := mem_filter.mp ha
    let c := w a / g a
    have hc : 0 ≤ c := div_nonneg (hw _ ha) hga.le
    let p := fun i => w i - c * g i
    have hpa : p a = 0 := by simp [p,c,hga.ne']
    have hpn : ∀ i ∈ S.erase a, 0 ≤ p i := by
      intro i hi
      have hs' := (mem_erase.mp hi).2
      apply sub_nonneg.mpr
      by_cases hgi : 0 < g i
      · exact (le_div_iff₀ hgi).mp (hmin i (mem_filter.mpr ⟨hs',hgi⟩))
      exact (mul_nonpos_of_nonneg_of_nonpos hc (le_of_not_gt hgi)).trans (hw i hs')
    have hps : (∑ i ∈ S.erase a, p i) = 1 := by
      rw [sum_erase _ hpa]
      simp only [p,sum_sub_distrib,← mul_sum,h0,hs,mul_zero,sub_zero]
    have eq (u : ι → ℝ) : (∑ i ∈ S.erase a, p i * u i) =
        (∑ i ∈ S, w i * u i) - c * ∑ i ∈ S, g i * u i := by
      rw [sum_erase (f := fun i => p i * u i) S (show p a * u a = 0 by simp [hpa])]
      simp only [p,sub_mul,mul_assoc,sum_sub_distrib,← mul_sum]
    obtain ⟨T,ht,hsize,q,hq,hqs,hqx,hqf⟩ := ih (S.erase a) (erase_ssubset ha) p hpn hps
    refine ⟨T,ht.trans (erase_subset _ _),hsize,q,hq,hqs,?_,?_⟩
    · intro j
      rw [hqx j,eq (fun i => x i j),hx j,mul_zero,sub_zero]
    rw [eq f] at hqf
    linarith [mul_nonpos_of_nonneg_of_nonpos hc hf]

end FranklDimension
#print axioms FranklDimension.thin
end

/-
# Half-cover projection bound

A finite form of Shearer's inequality, proved by binary splitting.
Delete a weighted random mask that contains each point with probability
at most one half. The mean logarithm of the projection size is at least
one half the logarithm of the original size.
-/

noncomputable section
namespace FranklDimension
open Finset Real

variable {ι α : Type*}

lemma log_charge {b n x a : ℝ} (hb : 0 < b) (hn : 0 < n) (hx : 0 < x) (ha : 0 < a) :
    b * log x - b * log b + b * log n - b * log a ≤ x * n / a - b := by
  have hh := log_le_sub_one_of_pos (div_pos (mul_pos hx hn) (mul_pos hb ha))
  rw [log_div (by positivity) (by positivity),log_mul hx.ne' hn.ne',log_mul hb.ne' ha.ne'] at hh
  calc
    _ = b * (log x + log n - (log b + log a)) := by ring
    _ ≤ b * (x*n/(b*a)-1) := mul_le_mul_of_nonneg_left hh hb.le
    _ = _ := by field_simp

lemma log_split {b c x y a : ℝ} (hb : 0 < b) (hc : 0 < c) (hx : 0 < x) (hy : 0 < y)
    (h : x + y ≤ a) :
    b * log x + c * log y + ((b+c) * log (b+c) - b * log b - c * log c) ≤
      (b+c) * log a := by
  have hn := add_pos hb hc
  have ha := (add_pos hx hy).trans_le h
  have hm : x * (b+c) / a + y * (b+c) / a ≤ b+c := by
    rw [← add_div,← add_mul,div_le_iff₀ ha,mul_comm (b+c)]
    exact mul_le_mul_of_nonneg_right h hn.le
  linarith [log_charge hb hn hx ha,log_charge hc hn hy ha]

lemma log_gap {b c : ℝ} (hb : 0 < b) (hc : 0 < c) :
    0 ≤ (b+c) * log (b+c) - b * log b - c * log c := by
  have h1 := mul_le_mul_of_nonneg_left (log_le_log hb (show b ≤ b+c by linarith)) hb.le
  have h2 := mul_le_mul_of_nonneg_left (log_le_log hc (show c ≤ b+c by linarith)) hc.le
  linarith

lemma covered_step (S : Finset ι) (w A B C : ι → ℝ) (mask : ι → Prop) [DecidablePred mask]
    (hw : ∀ t ∈ S, 0 ≤ w t) (hs : (∑ t ∈ S, w t) = 1)
    (hmask : (∑ t ∈ S, if mask t then w t else 0) ≤ 1/2)
    {b c : ℝ} (hb : 0 < b) (hc : 0 < c)
    (hB : log b ≤ 2 * ∑ t ∈ S, w t * B t) (hC : log c ≤ 2 * ∑ t ∈ S, w t * C t)
    (h : ∀ t ∈ S, b * B t + c * C t +
      (if mask t then 0 else ((b+c) * log (b+c) - b * log b - c * log c)) ≤ (b+c) * A t) :
    log (b+c) ≤ 2 * ∑ t ∈ S, w t * A t := by
  let d := (b+c) * log (b+c) - b * log b - c * log c
  have hd : 0 ≤ d := log_gap hb hc
  have hsum : b * (∑ t ∈ S, w t * B t) + c * (∑ t ∈ S, w t * C t) +
      d * ((∑ t ∈ S, w t) - ∑ t ∈ S, if mask t then w t else 0) ≤
      (b+c) * ∑ t ∈ S, w t * A t := by
    rw [← sum_sub_distrib]
    simp only [mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro t ht
    have hh := mul_le_mul_of_nonneg_left (h t ht) (hw _ ht)
    by_cases hm : mask t
    · rw [if_pos hm] at hh ⊢
      linarith
    rw [if_neg hm] at hh ⊢
    unfold d
    linarith
  rw [hs] at hsum
  have hgap := mul_le_mul_of_nonneg_left hmask hd
  apply le_of_mul_le_mul_left _ (add_pos hb hc)
  unfold d at hsum hgap
  linarith [mul_le_mul_of_nonneg_left hB hb.le,mul_le_mul_of_nonneg_left hC hc.le]

variable [DecidableEq α]

def project (A : Finset (Finset α)) (U : Finset α) :=
  A.image (fun X => X \ U)

def volume (A : Finset (Finset α)) : ℝ := log #A

lemma project_pos {A : Finset (Finset α)} (ha : A.Nonempty) (U : Finset α) :
    (0 : ℝ) < #(project A U) := by
  exact_mod_cast card_pos.mpr (ha.image (fun X => X \ U))

lemma project_le {A B : Finset (Finset α)} (h : B ⊆ A) (U : Finset α) :
    project B U ⊆ project A U := image_mono _ h

lemma project_step (A B C : Finset (Finset α)) (i : α)
    (hB : B ⊆ A) (hC : C ⊆ A)
    (hb : B.Nonempty) (hc : C.Nonempty)
    (hi : ∀ X ∈ B, i ∈ X) (hj : ∀ X ∈ C, i ∉ X) (U : Finset α) :
    (#B : ℝ) * volume (project B U) + (#C : ℝ) * volume (project C U) +
      (if i ∈ U then 0 else ((#B + (#C : ℝ)) * log (#B + (#C : ℝ)) -
      (#B : ℝ) * log #B - (#C : ℝ) * log #C)) ≤
      (#B + (#C : ℝ)) * volume (project A U) := by
  have hb' : (0 : ℝ) < #B := by exact_mod_cast card_pos.mpr hb
  have hc' : (0 : ℝ) < #C := by exact_mod_cast card_pos.mpr hc
  have hx := project_pos hb U
  have hy := project_pos hc U
  unfold volume
  by_cases hm : i ∈ U
  · rw [if_pos hm,add_zero,add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (log_le_log hx
      (by exact_mod_cast card_le_card (project_le hB U))) hb'.le)
      (mul_le_mul_of_nonneg_left (log_le_log hy
        (by exact_mod_cast card_le_card (project_le hC U))) hc'.le)
  rw [if_neg hm]
  have dis : Disjoint (project B U) (project C U) := by
    apply disjoint_left.mpr
    intro Z hz hz'
    obtain ⟨X,hx,rfl⟩ := mem_image.mp hz
    obtain ⟨Y,hy,he⟩ := mem_image.mp hz'
    have hi' : i ∈ X \ U := mem_sdiff.mpr ⟨hi X hx,hm⟩
    rw [← he] at hi'
    exact hj Y hy (mem_sdiff.mp hi').1
  have hle := card_le_card (union_subset (project_le hB U) (project_le hC U))
  rw [card_union_of_disjoint dis] at hle
  exact log_split hb' hc' hx hy (by exact_mod_cast hle)

theorem half_projection (A : Finset (Finset α)) (ha : A.Nonempty) (S : Finset ι)
    (w : ι → ℝ) (U : ι → Finset α)
    (hw : ∀ t ∈ S, 0 ≤ w t) (hs : (∑ t ∈ S, w t) = 1)
    (mask : ∀ i, (∑ t ∈ S, if i ∈ U t then w t else 0) ≤ 1/2) :
    volume A ≤ 2 * ∑ t ∈ S, w t * volume (project A (U t)) := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    by_cases hsmall : #A ≤ 1
    · have he : #A = 1 := by have := card_pos.mpr ha; omega
      unfold volume
      rw [he,Nat.cast_one,Real.log_one]
      exact mul_nonneg (by norm_num)
        (sum_nonneg (fun t ht => mul_nonneg (hw t ht) (Real.log_natCast_nonneg _)))
    have diff : ∃ i, (A.filter (i ∈ ·)).Nonempty ∧ (A.filter (i ∉ ·)).Nonempty := by
      by_contra! hn
      apply hsmall
      apply card_le_one.mpr
      intro X hx Y hy
      ext i
      constructor
      · exact fun h => by
          by_contra h'
          exact not_nonempty_iff_eq_empty.mpr (hn i ⟨X,mem_filter.mpr ⟨hx,h⟩⟩) ⟨Y,mem_filter.mpr ⟨hy,h'⟩⟩
      exact fun h => by
        by_contra h'
        exact not_nonempty_iff_eq_empty.mpr (hn i ⟨Y,mem_filter.mpr ⟨hy,h⟩⟩) ⟨X,mem_filter.mpr ⟨hx,h'⟩⟩
    obtain ⟨i,hb,hc⟩ := diff
    let B := A.filter (i ∈ ·)
    let C := A.filter (i ∉ ·)
    have hB : B ⊆ A := filter_subset _ _
    have hC : C ⊆ A := filter_subset _ _
    have eq : #B + #C = #A := A.card_filter_add_card_filter_not _
    have hb' : (0 : ℝ) < #B := by exact_mod_cast card_pos.mpr hb
    have hc' : (0 : ℝ) < #C := by exact_mod_cast card_pos.mpr hc
    have bss : B ⊂ A := Finset.ssubset_iff_subset_ne.mpr ⟨hB,fun h => by
      have hn := card_pos.mpr hc
      change 0 < #C at hn
      rw [h] at eq
      omega⟩
    have css : C ⊂ A := Finset.ssubset_iff_subset_ne.mpr ⟨hC,fun h => by
      have hn := card_pos.mpr hb
      change 0 < #B at hn
      rw [h] at eq
      omega⟩
    have hq : (#A : ℝ) = #B + (#C : ℝ) := by exact_mod_cast eq.symm
    change log (#A : ℝ) ≤ _
    rw [hq]
    apply covered_step S w (fun t => volume (project A (U t)))
      (fun t => volume (project B (U t))) (fun t => volume (project C (U t)))
      (fun t => i ∈ U t) hw hs (mask i) hb' hc' (ih B bss hb) (ih C css hc)
    intro t _
    exact project_step A B C i hB hC hb hc (fun _ h => (mem_filter.mp h).2)
      (fun _ h => (mem_filter.mp h).2) (U t)

end FranklDimension
#print axioms FranklDimension.half_projection
end

/-
# Pairing projections from different fibers

Union recovers the projection of each input outside the support of
the other input's fiber. Same-fiber pairs recover constant projections,
so these pairs cost zero in the count.
-/

noncomputable section
namespace FranklDimension
open Finset Real

variable {ι α : Type*}

lemma pair_average (S : Finset ι) (w f : ι → ℝ) (g : ι → ι → ℝ)
    (hw : ∀ t ∈ S, 0 ≤ w t) (hs : (∑ t ∈ S, w t) = 1)
    (lower : ∀ i ∈ S, f i ≤ 2 * ∑ j ∈ S, w j * g i j)
    {M : ℝ} (upper : ∀ i ∈ S, ∀ j ∈ S, g i j + g j i ≤ M)
    (zero : ∀ i ∈ S, g i i = 0) :
    (∑ i ∈ S, w i * f i) ≤ (1 - ∑ i ∈ S, w i ^ 2) * M := by
  classical
  have hh : (∑ i ∈ S, w i * f i) ≤
      ∑ i ∈ S, ∑ j ∈ S, w i * w j * (g i j + g j i) := by
    have hsym : (∑ i ∈ S, ∑ j ∈ S, w i * w j * g j i) =
        ∑ i ∈ S, ∑ j ∈ S, w i * w j * g i j := by
      rw [sum_comm]
      exact sum_congr rfl (fun _ _ => sum_congr rfl (fun _ _ => by ring))
    simp only [mul_add,sum_add_distrib]
    rw [hsym,← sum_add_distrib]
    apply sum_le_sum
    intro i hi
    apply (mul_le_mul_of_nonneg_left (lower i hi) (hw i hi)).trans
    simp only [mul_assoc,← mul_sum]
    exact le_of_eq (by ring)
  have hrow (i) (hi : i ∈ S) : (∑ j ∈ S, w i * w j * (g i j + g j i)) ≤
      w i * M - w i ^ 2 * M := by
    calc
      _ ≤ ∑ j ∈ S, (w i * w j * M - if i = j then w i ^ 2 * M else 0) := by
        apply sum_le_sum
        intro j hj
        by_cases he : i = j
        · subst j
          rw [if_pos rfl,zero i hi]
          exact le_of_eq (by ring)
        rw [if_neg he,sub_zero]
        exact mul_le_mul_of_nonneg_left (upper _ hi _ hj) (mul_nonneg (hw i hi) (hw j hj))
      _ = _ := by
        rw [sum_sub_distrib,← sum_mul,← mul_sum,hs,mul_one]
        simp [hi]
  apply hh.trans
  apply (sum_le_sum hrow).trans
  rw [sum_sub_distrib,← sum_mul,← sum_mul,hs,sub_mul]

lemma collision (S : Finset ι) (w : ι → ℝ) (hs : (∑ t ∈ S, w t) = 1)
    {r : ℕ} (hr : #S ≤ r) :
    1 ≤ (r : ℝ) * ∑ t ∈ S, w t ^ 2 := by
  have h := sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℝ)) w
  have h' : 1 ≤ (#S : ℝ) * ∑ t ∈ S, w t ^ 2 := by simpa [hs] using h
  exact h'.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hr)
    (sum_nonneg (fun _ _ => sq_nonneg _)))

variable [DecidableEq α] {A B F : Finset (Finset α)}

def retained (A B : Finset (Finset α)) := volume (project A (B.biUnion id))

lemma recover {X Y : Finset α} (hy : Y ∈ B) :
    (X ∪ Y) \ B.biUnion id = X \ B.biUnion id := by
  ext u
  have hu : u ∈ Y → u ∈ B.biUnion id := fun h => mem_biUnion.mpr ⟨Y,hy,h⟩
  simp only [mem_sdiff,mem_union]
  tauto

theorem recover_pair (un : ∀ X ∈ A, ∀ Y ∈ B, X ∪ Y ∈ F) :
    #(project A (B.biUnion id)) * #(project B (A.biUnion id)) ≤ #F := by
  have sub : (project A (B.biUnion id)) ×ˢ (project B (A.biUnion id)) ⊆
      F.image (fun Z => (Z \ B.biUnion id, Z \ A.biUnion id)) := by
    rintro ⟨X,Y⟩ h
    obtain ⟨hx,hy⟩ := mem_product.mp h
    obtain ⟨V,hv,rfl⟩ := mem_image.mp hx
    obtain ⟨W,hw,rfl⟩ := mem_image.mp hy
    refine mem_image.mpr ⟨_,un _ hv _ hw,?_⟩
    exact Prod.ext (recover hw) (by change (V ∪ W) \ A.biUnion id = W \ A.biUnion id; rw [union_comm,recover hv])
  rw [← card_product]
  exact (card_le_card sub).trans card_image_le

lemma retained_pair (ha : A.Nonempty) (hb : B.Nonempty)
    (un : ∀ X ∈ A, ∀ Y ∈ B, X ∪ Y ∈ F) :
    retained A B + retained B A ≤ volume F := by
  have ha' := project_pos ha (B.biUnion id)
  have hb' := project_pos hb (A.biUnion id)
  unfold retained volume
  rw [← log_mul ha'.ne' hb'.ne']
  exact log_le_log (mul_pos ha' hb') (by exact_mod_cast recover_pair un)

lemma retained_self (ha : A.Nonempty) : retained A A = 0 := by
  have he : project A (A.biUnion id) = {∅} := by
    apply Subset.antisymm
    · intro Y hy
      obtain ⟨X,hx,rfl⟩ := mem_image.mp hy
      exact mem_singleton.mpr (sdiff_eq_empty_iff_subset.mpr
        (fun _ hu => mem_biUnion.mpr ⟨X,hx,hu⟩))
    obtain ⟨X,hx⟩ := ha
    exact singleton_subset_iff.mpr (mem_image.mpr ⟨X,hx,
      sdiff_eq_empty_iff_subset.mpr (fun _ hu => mem_biUnion.mpr ⟨X,hx,hu⟩)⟩)
  simp [retained,he,volume]

theorem fiber_budget (S : Finset ι) (w : ι → ℝ) (B : ι → Finset (Finset α))
    (hw : ∀ t ∈ S, 0 ≤ w t) (hs : (∑ t ∈ S, w t) = 1)
    (ne : ∀ t ∈ S, (B t).Nonempty)
    (mask : ∀ i, (∑ t ∈ S, if i ∈ (B t).biUnion id then w t else 0) ≤ 1/2)
    (un : ∀ i ∈ S, ∀ j ∈ S, ∀ X ∈ B i, ∀ Y ∈ B j, X ∪ Y ∈ F) :
    (∑ t ∈ S, w t * volume (B t)) ≤ (1 - ∑ t ∈ S, w t ^ 2) * volume F := by
  apply pair_average S w (fun i => volume (B i)) (fun i j => retained (B i) (B j)) hw hs
  · exact fun i hi => half_projection (B i) (ne _ hi) S w
      (fun t => (B t).biUnion id) hw hs mask
  · exact fun _ hi _ hj => retained_pair (ne _ hi) (ne _ hj) (un _ hi _ hj)
  exact fun _ hi => retained_self (ne _ hi)

end FranklDimension
#print axioms FranklDimension.recover_pair
#print axioms FranklDimension.fiber_budget
end

/-
# A bound for any finite family of fibers

The masks of whole fibers have probability at most one half under
the size-weighted distribution. It suffices to control these mask
events by r real features. The sum of the sizes of k nonempty fibers
is at most k times the largest cross-union size raised to r/(r+1).
-/

noncomputable section
namespace FranklDimension
open Finset Real

variable {ι α δ : Type*} [Fintype δ]

lemma mean_lower (S : Finset ι) (n : ι → ℝ) (h : ∀ i ∈ S, 0 < n i)
    {m : ℝ} (hm : 0 < m) (hs : (∑ i ∈ S, n i) = m) :
    log m - log #S ≤ ∑ i ∈ S, (n i / m) * log (n i) := by
  have hk : (0 : ℝ) < #S := by
    by_contra! hn
    have hh : #S = 0 := by exact_mod_cast le_antisymm hn (Nat.cast_nonneg _)
    rw [card_eq_zero.mp hh,sum_empty] at hs
    linarith
  have local_bound (i) (hi : i ∈ S) :
      n i * (log m - log #S) - n i * log (n i) ≤ m / #S - n i := by
    have hp := log_charge (h _ hi) hm (by norm_num : (0 : ℝ) < 1) hk
    rw [Real.log_one,one_mul] at hp
    linarith
  have hsum := sum_le_sum local_bound
  rw [sum_sub_distrib,← sum_mul,hs,sum_sub_distrib,sum_const,nsmul_eq_mul,hs,
    mul_div_cancel₀ _ hk.ne'] at hsum
  simp only [div_mul_eq_mul_div,← sum_div]
  apply (le_div_iff₀ hm).mpr
  linarith

variable [DecidableEq α]

omit [Fintype δ] in
lemma mask_bound (S : Finset ι) (B : ι → Finset (Finset α)) (x : ι → δ → ℝ)
    (cover : ∀ u, (∀ i ∈ S, u ∉ (B i).biUnion id) ∨
      ∃ j : δ, ∀ i ∈ S, (if u ∈ (B i).biUnion id then 1 else 0 : ℝ) ≤ x i j)
    {T : Finset ι} (ht : T ⊆ S) {q : ι → ℝ}
    (hq : ∀ i ∈ T, 0 ≤ q i) (cap : ∀ j : δ, (∑ i ∈ T, q i * x i j) ≤ 1/2)
    (u : α) : (∑ i ∈ T, if u ∈ (B i).biUnion id then q i else 0) ≤ 1/2 := by
  rcases cover u with hu|⟨j,hj⟩
  · rw [sum_eq_zero (fun i hi => if_neg (hu _ (ht hi)))]
    norm_num
  apply le_trans _ (cap j)
  apply sum_le_sum
  intro i hi
  simpa only [mul_ite,mul_one,mul_zero] using
    mul_le_mul_of_nonneg_left (hj _ (ht hi)) (hq i hi)

def PairBound (S : Finset ι) (B : ι → Finset (Finset α)) (M : ℝ) : Prop :=
  ∀ i ∈ S, ∀ j ∈ S, i ≠ j →
    ∃ H : Finset (Finset α), volume H ≤ M ∧
      ∀ X ∈ B i, ∀ Y ∈ B j, X ∪ Y ∈ H

lemma restricted_budget (S : Finset ι) (w : ι → ℝ) (B : ι → Finset (Finset α))
    (hw : ∀ t ∈ S, 0 ≤ w t) (hs : (∑ t ∈ S, w t) = 1)
    (ne : ∀ t ∈ S, (B t).Nonempty)
    (mask : ∀ i, (∑ t ∈ S, if i ∈ (B t).biUnion id then w t else 0) ≤ 1/2)
    {M : ℝ} (hm : 0 ≤ M) (pair : PairBound S B M) :
    (∑ t ∈ S, w t * volume (B t)) ≤ (1 - ∑ t ∈ S, w t ^ 2) * M := by
  apply pair_average S w (fun i => volume (B i)) (fun i j => retained (B i) (B j)) hw hs
  · exact fun i hi => half_projection (B i) (ne _ hi) S w
      (fun t => (B t).biUnion id) hw hs mask
  · intro i hi j hj
    by_cases he : i = j
    · subst j
      rw [retained_self (ne _ hi),zero_add]
      exact hm
    obtain ⟨H,hH,un⟩ := pair i hi j hj he
    exact (retained_pair (ne _ hi) (ne _ hj) un).trans hH
  exact fun _ hi => retained_self (ne _ hi)

lemma collision_bound {S : Finset ι} {q : ι → ℝ}
    (hq : (∑ i ∈ S, q i) = 1) {r : ℕ} (hr : #S ≤ r + 1)
    {M L : ℝ} (hm : 0 ≤ M)
    (hl : L ≤ (1 - ∑ i ∈ S, q i ^ 2) * M) :
    ((r : ℝ)+1) * L ≤ r * M := by
  have hc := collision S q hq hr
  rw [Nat.cast_add,Nat.cast_one] at hc
  have hc' := mul_le_mul_of_nonneg_right hc hm
  have hl' := mul_le_mul_of_nonneg_left hl (show 0 ≤ (r : ℝ) + 1 by positivity)
  linarith

theorem projection_bound (S : Finset ι) (B : ι → Finset (Finset α)) (x : ι → δ → ℝ)
    {m M : ℝ} (hm : 0 < m) (hM : 0 ≤ M) (hn : ∀ i ∈ S, (B i).Nonempty)
    (total : (∑ i ∈ S, (#(B i) : ℝ)) = m)
    (cap : ∀ j : δ, (∑ i ∈ S, (#(B i) : ℝ) / m * x i j) ≤ 1/2)
    (cover : ∀ u, (∀ i ∈ S, u ∉ (B i).biUnion id) ∨
      ∃ j : δ, ∀ i ∈ S, (if u ∈ (B i).biUnion id then 1 else 0 : ℝ) ≤ x i j)
    (pair : PairBound S B M) :
    ((Fintype.card δ : ℝ) + 1) * (log m - log #S) ≤ Fintype.card δ * M := by
  let w := fun i => (#(B i) : ℝ) / m
  have hw (i) (_ : i ∈ S) : 0 ≤ w i := div_nonneg (Nat.cast_nonneg _) hm.le
  have hsum : (∑ i ∈ S, w i) = 1 := by
    unfold w
    rw [← sum_div,total,div_self hm.ne']
  have hp (i) (hi : i ∈ S) : (0 : ℝ) < #(B i) := by exact_mod_cast card_pos.mpr (hn i hi)
  obtain ⟨T,ht,hr,q,hq,hqs,hqx,hqf⟩ := thin S x (fun i => volume (B i)) w hw hsum
  have bound : ∀ j : δ, (∑ i ∈ T, q i * x i j) ≤ 1/2 := by
    intro j
    rw [hqx]
    exact cap j
  have cost := restricted_budget T q B hq hqs (fun i hi => hn i (ht hi))
    (mask_bound S B x cover ht hq bound) hM
    (fun i hi j hj => pair i (ht hi) j (ht hj))
  exact collision_bound hqs hr hM
    ((mean_lower S (fun i => #(B i)) hp hm total).trans (hqf.trans cost))

end FranklDimension
#print axioms FranklDimension.projection_bound
end

/-
# Traces on a dominating set of points

If each active incidence column lies inside a column chosen from J,
then the whole support of a trace fiber is controlled by its trace on J.
-/

noncomputable section
namespace FranklDimension
open Finset Real UnionClosed

variable {α : Type*} [DecidableEq α] {F G : Finset (Finset α)} {J : Finset α}

def Dominates (F : Finset (Finset α)) (J : Finset α) : Prop :=
  ∀ u ∈ F.biUnion id, ∃ j ∈ J, ∀ X ∈ F, u ∈ X → j ∈ X

def Half (F : Finset (Finset α)) (J : Finset α) : Prop :=
  ∀ j ∈ J, 2 * #(F.filter (j ∈ ·)) ≤ #F

def traceSet (F : Finset (Finset α)) (J : Finset α) := F.image (· ∩ J)

def fiber (F : Finset (Finset α)) (J t : Finset α) := F.filter (fun X => X ∩ J = t)

def bit (J t : Finset α) (j : J) : ℝ := if (j : α) ∈ t then 1 else 0

lemma trace_nonempty (h : F.Nonempty) (J : Finset α) : (traceSet F J).Nonempty :=
  h.image _

lemma fiber_nonempty {t : Finset α} (ht : t ∈ traceSet F J) : (fiber F J t).Nonempty := by
  obtain ⟨X,hx,rfl⟩ := mem_image.mp ht
  exact ⟨X,mem_filter.mpr ⟨hx,rfl⟩⟩

lemma trace_le (F : Finset (Finset α)) (J : Finset α) :
    #(traceSet F J) ≤ 2 ^ #J := by
  have sub : traceSet F J ⊆ J.powerset := by
    intro t ht
    obtain ⟨X,_,rfl⟩ := mem_image.mp ht
    exact mem_powerset.mpr inter_subset_right
  exact (card_le_card sub).trans_eq (card_powerset _)

lemma all_traces (F : Finset (Finset α)) (J : Finset α) :
    (∑ t ∈ traceSet F J, (#(fiber F J t) : ℝ)) = #F := by
  have hs : (∑ t ∈ traceSet F J, #(fiber F J t)) = #F := by
    unfold fiber
    rw [sum_card_fiberwise_eq_card_filter,filter_eq_self.mpr]
    exact fun _ hx => mem_image_of_mem _ hx
  exact_mod_cast hs

lemma trace_degree (F : Finset (Finset α)) (J : Finset α) (j : J) :
    (∑ t ∈ traceSet F J, (#(fiber F J t) : ℝ) * bit J t j) =
      #(F.filter ((j : α) ∈ ·)) := by
  have eq : F.filter (fun X => X ∩ J ∈ (traceSet F J).filter ((j : α) ∈ ·)) =
      F.filter ((j : α) ∈ ·) := by
    ext X
    simp only [mem_filter,mem_inter]
    exact ⟨fun h => ⟨h.1,h.2.2.1⟩,fun h =>
      ⟨h.1,mem_image_of_mem _ h.1,h.2,j.2⟩⟩
  have hs : (∑ t ∈ (traceSet F J).filter ((j : α) ∈ ·), #(fiber F J t)) =
      #(F.filter ((j : α) ∈ ·)) := by
    unfold fiber
    rw [sum_card_fiberwise_eq_card_filter,eq]
  simp only [bit,mul_ite,mul_one,mul_zero,← sum_filter]
  exact_mod_cast hs

lemma trace_cover (dom : Dominates F J) (u : α) :
    (∀ t ∈ traceSet F J, u ∉ (fiber F J t).biUnion id) ∨
      ∃ j : J, ∀ t ∈ traceSet F J,
        (if u ∈ (fiber F J t).biUnion id then 1 else 0 : ℝ) ≤ bit J t j := by
  by_cases hu : u ∈ F.biUnion id
  · obtain ⟨j,hj,h⟩ := dom u hu
    refine .inr ⟨⟨j,hj⟩,?_⟩
    intro t _
    by_cases ht : u ∈ (fiber F J t).biUnion id
    · obtain ⟨X,hx,hux⟩ := mem_biUnion.mp ht
      obtain ⟨hx,he⟩ := mem_filter.mp hx
      have hmem : j ∈ t := he ▸ mem_inter.mpr ⟨h _ hx hux,hj⟩
      simp [bit,ht,hmem]
    simp only [if_neg ht,bit]
    split <;> norm_num
  left
  intro t _ ht
  obtain ⟨X,hx,hux⟩ := mem_biUnion.mp ht
  exact hu (mem_biUnion.mpr ⟨X,(mem_filter.mp hx).1,hux⟩)

lemma trace_log_bound (hne : F.Nonempty) (dom : Dominates F J) (half : Half F J)
    {M : ℝ} (hM : 0 ≤ M) (pair : PairBound (traceSet F J) (fiber F J) M) :
    ((#J : ℝ)+1) * (log #F - log #(traceSet F J)) ≤ #J * M := by
  have hm : (0 : ℝ) < #F := by exact_mod_cast card_pos.mpr hne
  have cap (j : J) : (∑ t ∈ traceSet F J, (#(fiber F J t) : ℝ) / #F * bit J t j) ≤ 1/2 := by
    simp only [div_mul_eq_mul_div,← sum_div,trace_degree]
    rw [div_le_iff₀ hm]
    have hh : 2 * (#(F.filter ((j : α) ∈ ·)) : ℝ) ≤ #F := by exact_mod_cast half j j.2
    linarith
  simpa only [Fintype.card_coe] using projection_bound (traceSet F J) (fiber F J) (bit J)
    hm hM (fun _ ht => fiber_nonempty ht) (all_traces F J) cap (trace_cover dom) pair

lemma union_pair_bound (uc : IsUnionClosed F) (half : Half F J) :
    PairBound (traceSet F J) (fiber F J) (log ((#F : ℝ)/2)) := by
  intro s hs t ht hn
  have hu : (s ∪ t).Nonempty := by
    by_contra hh
    have he := not_nonempty_iff_eq_empty.mp hh
    have hz := union_eq_empty.mp he
    exact hn (hz.1.trans hz.2.symm)
  obtain ⟨u,h⟩ := hu
  have mem (s : Finset α) (hs : s ∈ traceSet F J) : s ⊆ J := by
    obtain ⟨X,_,rfl⟩ := mem_image.mp hs
    exact inter_subset_right
  have huj := union_subset (mem _ hs) (mem _ ht) h
  have mix (X) (hx : X ∈ fiber F J s) (Y) (hy : Y ∈ fiber F J t) :
      X ∪ Y ∈ F.filter (u ∈ ·) := by
    obtain ⟨hx,hxs⟩ := mem_filter.mp hx
    obtain ⟨hy,hyt⟩ := mem_filter.mp hy
    refine mem_filter.mpr ⟨uc _ hx _ hy,?_⟩
    rcases mem_union.mp h with hh|hh
    · rw [← hxs] at hh
      exact mem_union_left _ (mem_inter.mp hh).1
    rw [← hyt] at hh
    exact mem_union_right _ (mem_inter.mp hh).1
  refine ⟨F.filter (u ∈ ·),?_,mix⟩
  obtain ⟨X,hx⟩ := fiber_nonempty hs
  obtain ⟨Y,hy⟩ := fiber_nonempty ht
  have hp : 0 < #(F.filter (u ∈ ·)) := card_pos.mpr ⟨_,mix _ hx _ hy⟩
  have hh : 2 * (#(F.filter (u ∈ ·)) : ℝ) ≤ #F := by exact_mod_cast half u huj
  exact log_le_log (by exact_mod_cast hp) (by linarith)

end FranklDimension
#print axioms FranklDimension.trace_log_bound
#print axioms FranklDimension.union_pair_bound
end

/-
# A quadratic exponent in the number of dominating columns

For k traces on a dominating set of r columns of degree at most half,
a union-closed family of m ≥ 2 rows satisfies 2^r m ≤ k^(r+1).
Since k ≤ 2^r, we also get m ≤ k^r ≤ 2^(r²). The first inequality
of the theorem below also allows an arbitrary target for pair unions.
-/

noncomputable section
namespace FranklDimension
open Finset Real UnionClosed

variable {α : Type*} [DecidableEq α] {F G : Finset (Finset α)} {J : Finset α}

theorem growth (hne : F.Nonempty) (dom : Dominates F J) (half : Half F J)
    (un : ∀ X ∈ F, ∀ Y ∈ F, X ∪ Y ∈ G) :
    #F ^ (#J+1) ≤ #(traceSet F J) ^ (#J+1) * #G ^ #J := by
  have pair : PairBound (traceSet F J) (fiber F J) (volume G) := by
    intro s _ t _ _
    exact ⟨G,le_rfl,fun X hx Y hy => un _ (mem_filter.mp hx).1 _ (mem_filter.mp hy).1⟩
  have h := trace_log_bound hne dom half (log_natCast_nonneg _) pair
  have hy : G.Nonempty := by
    obtain ⟨X,hx⟩ := hne
    exact ⟨_,un _ hx _ hx⟩
  have hm : (0 : ℝ) < #F := by exact_mod_cast card_pos.mpr hne
  have hg : (0 : ℝ) < #G := by exact_mod_cast card_pos.mpr hy
  have hk : (0 : ℝ) < #(traceSet F J) := by exact_mod_cast card_pos.mpr (trace_nonempty hne J)
  have hh : (#F : ℝ) ^ (#J+1) ≤
      (#(traceSet F J) : ℝ) ^ (#J+1) * (#G : ℝ) ^ #J := by
    apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
    rw [log_mul (by positivity) (by positivity),log_pow,log_pow,log_pow,
      Nat.cast_add,Nat.cast_one]
    linarith
  exact_mod_cast hh

theorem trace_size (uc : IsUnionClosed F) (dom : Dominates F J) (half : Half F J)
    (hsize : 2 ≤ #F) : 2 ^ #J * #F ≤ #(traceSet F J) ^ (#J + 1) := by
  have ne : F.Nonempty := card_pos.mp (by omega)
  have hm : (2 : ℝ) ≤ #F := by exact_mod_cast hsize
  have hk : (0 : ℝ) < #(traceSet F J) := by exact_mod_cast card_pos.mpr (trace_nonempty ne J)
  have hpos : (0 : ℝ) < #F := by linarith
  have h := trace_log_bound ne dom half (log_nonneg (by linarith : 1 ≤ (#F : ℝ)/2))
    (union_pair_bound uc half)
  rw [log_div hpos.ne' (by norm_num)] at h
  have hh : (2 : ℝ) ^ #J * #F ≤ (#(traceSet F J) : ℝ) ^ (#J + 1) := by
    apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
    rw [log_mul (by positivity) hpos.ne',log_pow,log_pow,Nat.cast_add,Nat.cast_one]
    linarith
  exact_mod_cast hh

theorem trace_power (uc : IsUnionClosed F) (dom : Dominates F J) (half : Half F J) :
    #F ≤ #(traceSet F J) ^ #J := by
  by_cases hs : 2 ≤ #F
  · have h := trace_size uc dom half hs
    rw [pow_succ,mul_comm (#(traceSet F J) ^ #J)] at h
    exact Nat.le_of_mul_le_mul_left (h.trans (Nat.mul_le_mul_right _ (trace_le F J)))
      (by positivity)
  by_cases hne : F.Nonempty
  · have hp := card_pos.mpr (trace_nonempty hne J)
    exact (by omega : #F ≤ 1).trans (Nat.one_le_pow _ _ hp)
  rw [not_nonempty_iff_eq_empty.mp hne,card_empty]
  omega

theorem quadratic_bound (uc : IsUnionClosed F) (dom : Dominates F J) (half : Half F J) :
    #F ≤ 2 ^ (#J ^ 2) := by
  rw [sq,pow_mul]
  exact (trace_power uc dom half).trans (Nat.pow_le_pow_left (trace_le F J) _)

theorem half_from_dimension (uc : IsUnionClosed F) (dom : Dominates F J)
    (large : 2 ^ (#J ^ 2) < #F) :
    ∃ i ∈ J, (1 / 2 : ℚ) * #F ≤ #{X ∈ F | i ∈ X} := by
  by_contra! h
  have hh : Half F J := by
    intro j hj
    have hq : 2 * (#(F.filter (j ∈ ·)) : ℚ) ≤ #F := by linarith [h j hj]
    exact_mod_cast hq
  exact large.not_ge (quadratic_bound uc dom hh)

end FranklDimension
#print axioms FranklDimension.growth
#print axioms FranklDimension.trace_size
#print axioms FranklDimension.quadratic_bound
#print axioms FranklDimension.half_from_dimension
end

/-
# A strict failure has no nonempty trace on one or two chosen points

Suppose every active point is dominated by a point in J. Then a row
whose trace on J has one or two points would yield an injection from
the rows avoiding the trace into the rows containing it.
-/

noncomputable section
namespace FranklDimension
open Finset UnionClosed

variable {α : Type*} [DecidableEq α] {F : Finset (Finset α)} {J : Finset α}

def StrictAt (F : Finset (Finset α)) (J : Finset α) : Prop :=
  ∀ j ∈ J, 2 * #(F.filter (j ∈ ·)) < #F

lemma cover_two {t : Finset α} (hn : t.Nonempty) (hs : #t ≤ 2) :
    ∃ i ∈ t, ∃ j ∈ t, ∀ a ∈ t, a = i ∨ a = j := by
  obtain ⟨i,hi⟩ := hn
  by_cases h : (t.erase i).Nonempty
  · obtain ⟨j,hj⟩ := h
    have hc := card_erase_add_one hi
    exact ⟨i,hi,j,(mem_erase.mp hj).2,fun a ha => or_iff_not_imp_left.mpr
      (fun h => card_le_one.mp (by omega : #(t.erase i) ≤ 1)
        a (mem_erase.mpr ⟨h,ha⟩) j hj)⟩
  exact ⟨i,hi,i,hi,fun a ha => .inl (by
    by_contra he
    exact h ⟨a,mem_erase.mpr ⟨he,ha⟩⟩)⟩

theorem long_trace (uc : IsUnionClosed F) (dom : Dominates F J) (st : StrictAt F J)
    {t : Finset α} (ht : t ∈ traceSet F J) (hne : t.Nonempty) : 3 ≤ #t := by
  by_contra! h
  obtain ⟨i,hi,j,hj,hcover⟩ := cover_two hne (by omega)
  obtain ⟨X,hx,rfl⟩ := mem_image.mp ht
  let A := (F.filter (j ∉ ·)).filter (i ∉ ·)
  let C := (F.filter (i ∈ ·)).filter (j ∈ ·)
  have miss (Y : Finset α) (hy : Y ∈ A) (a : α) (ha : a ∈ Y) : a ∉ X := by
    intro hax
    obtain ⟨b,hb,hb'⟩ := dom a (mem_biUnion.mpr ⟨X,hx,hax⟩)
    obtain ⟨hy,hiy⟩ := mem_filter.mp hy
    obtain ⟨hy,hjy⟩ := mem_filter.mp hy
    have hby := hb' _ hy ha
    rcases hcover b (mem_inter.mpr ⟨hb' _ hx hax,hb⟩) with he|he
    · exact hiy (he ▸ hby)
    exact hjy (he ▸ hby)
  have le : #A ≤ #C := by
    apply card_le_card_of_injOn (fun Y => Y ∪ X)
    · intro Y hy
      exact mem_filter.mpr ⟨mem_filter.mpr
        ⟨uc _ (mem_filter.mp (mem_filter.mp hy).1).1 _ hx,
          mem_union_right _ (mem_inter.mp hi).1⟩,mem_union_right _ (mem_inter.mp hj).1⟩
    intro Y hy Z hz he
    change Y ∪ X = Z ∪ X at he
    ext a
    constructor
    · intro h
      have hm := mem_union_left X h
      rw [he] at hm
      exact (mem_union.mp hm).resolve_right (miss Y hy a h)
    intro h
    have hm := mem_union_left X h
    rw [← he] at hm
    exact (mem_union.mp hm).resolve_right (miss Z hz a h)
  have same : (F.filter (i ∈ ·)).filter (j ∉ ·) = (F.filter (j ∉ ·)).filter (i ∈ ·) := by
    ext Y
    simp only [mem_filter]
    tauto
  have h1 := F.card_filter_add_card_filter_not (j ∈ ·)
  have h2 := (F.filter (i ∈ ·)).card_filter_add_card_filter_not (j ∈ ·)
  have h3 := (F.filter (j ∉ ·)).card_filter_add_card_filter_not (i ∈ ·)
  rw [same] at h2
  have h4 := st i (mem_inter.mp hi).2
  have h5 := st j (mem_inter.mp hj).2
  unfold A C at le
  omega

def wideCount (r : ℕ) := 1 + ∑ k ∈ Icc 3 r, r.choose k

theorem strict_trace_count (uc : IsUnionClosed F) (dom : Dominates F J)
    (st : StrictAt F J) : #(traceSet F J) ≤ wideCount #J := by
  let P := (Icc 3 #J).biUnion (fun k => J.powersetCard k)
  have sub : traceSet F J ⊆ insert ∅ P := by
    intro t ht
    by_cases he : t = ∅
    · exact mem_insert.mpr (.inl he)
    have h3 := long_trace uc dom st ht (nonempty_iff_ne_empty.mpr he)
    obtain ⟨X,_,rfl⟩ := mem_image.mp ht
    exact mem_insert_of_mem (mem_biUnion.mpr ⟨#(X ∩ J),mem_Icc.mpr
      ⟨h3,card_le_card inter_subset_right⟩,mem_powersetCard.mpr ⟨inter_subset_right,rfl⟩⟩)
  have hh : #P ≤ ∑ k ∈ Icc 3 #J, #(J.powersetCard k) := card_biUnion_le
  simp only [card_powersetCard] at hh
  have h1 := card_le_card sub
  have h2 := card_insert_le (∅ : Finset α) P
  unfold wideCount
  omega

end FranklDimension
#print axioms FranklDimension.long_trace
#print axioms FranklDimension.strict_trace_count
end

/-
# Counting maximal active incidence columns

No finiteness hypothesis is needed on the ambient ground type.
Distinct columns are counted once. A representative of each inclusion
maximal nonempty column dominates every other active point.
-/

noncomputable section
namespace FranklDimension
open Finset Real UnionClosed

variable {α : Type*} [DecidableEq α] {F : Finset (Finset α)}

def incidence (F : Finset (Finset α)) (i : α) := F.filter (i ∈ ·)

def columns (F : Finset (Finset α)) := (F.biUnion id).image (incidence F)

def maximalColumns (F : Finset (Finset α)) :=
  (columns F).filter (fun A => ∀ B ∈ columns F, A ⊆ B → B = A)

lemma dominates_above {A : Finset (Finset α)} (ha : A ∈ columns F) :
    ∃ B ∈ maximalColumns F, A ⊆ B := by
  let P := (columns F).filter (A ⊆ ·)
  obtain ⟨B,hb,hmax⟩ := exists_max_image P Finset.card
    ⟨A,mem_filter.mpr ⟨ha,Subset.rfl⟩⟩
  obtain ⟨hb,hab⟩ := mem_filter.mp hb
  refine ⟨B,mem_filter.mpr ⟨hb,?_⟩,hab⟩
  intro C hc hbc
  exact (eq_of_subset_of_card_le hbc
    (hmax C (mem_filter.mpr ⟨hc,hab.trans hbc⟩))).symm

theorem representatives (F : Finset (Finset α)) :
    ∃ J : Finset α, #J = #(maximalColumns F) ∧ Dominates F J ∧
      ∀ j ∈ J, incidence F j ∈ maximalColumns F := by
  classical
  have h (t : maximalColumns F) : ∃ j, incidence F j = t := by
    obtain ⟨j,_,he⟩ := mem_image.mp (mem_filter.mp t.2).1
    exact ⟨j,he⟩
  choose g hg using h
  let J := (maximalColumns F).attach.image g
  refine ⟨J,?_,?_,?_⟩
  · have inj : Function.Injective g := by
      intro A B he
      exact Subtype.ext ((hg A).symm.trans ((congrArg (incidence F) he).trans (hg B)))
    exact (card_image_of_injective _ inj).trans card_attach
  · intro u hu
    obtain ⟨B,hb,hs⟩ := dominates_above (show incidence F u ∈ columns F from
      mem_image_of_mem _ hu)
    let b : maximalColumns F := ⟨B,hb⟩
    refine ⟨g b,mem_image_of_mem _ (mem_attach _ b),?_⟩
    intro X hx hux
    have hh : X ∈ incidence F (g b) := by
      rw [hg b]
      exact hs (mem_filter.mpr ⟨hx,hux⟩)
    exact (mem_filter.mp hh).2
  intro j hj
  obtain ⟨B,_,rfl⟩ := mem_image.mp hj
  rw [hg]
  exact B.2

theorem maximal_bound (uc : IsUnionClosed F) (cap : ∀ j, 2 * #(incidence F j) ≤ #F) :
    #F ≤ 2 ^ (#(maximalColumns F) ^ 2) := by
  obtain ⟨J,hj,dom,_⟩ := representatives F
  rw [← hj]
  exact quadratic_bound uc dom (fun j _ => cap j)

theorem strict_dimension (uc : IsUnionClosed F) {J : Finset α} (dom : Dominates F J)
    (st : StrictAt F J) : #F ≤ wideCount #J ^ #J := by
  exact (trace_power uc dom (fun j hj => (st _ hj).le)).trans
    (Nat.pow_le_pow_left (strict_trace_count uc dom st) _)

theorem maximal_half (uc : IsUnionClosed F)
    (large : wideCount #(maximalColumns F) ^ #(maximalColumns F) < #F) :
    ∃ i, incidence F i ∈ maximalColumns F ∧
      (1 / 2 : ℚ) * #F ≤ #{X ∈ F | i ∈ X} := by
  obtain ⟨J,hj,dom,hmax⟩ := representatives F
  by_contra! h
  have st : StrictAt F J := by
    intro j hj
    have hq : 2 * (#(F.filter (j ∈ ·)) : ℚ) < #F := by linarith [h j (hmax j hj)]
    exact_mod_cast hq
  rw [← hj] at large
  exact large.not_ge (strict_dimension uc dom st)

end FranklDimension
#print axioms FranklDimension.representatives
#print axioms FranklDimension.maximal_bound
#print axioms FranklDimension.strict_dimension
#print axioms FranklDimension.maximal_half
end
