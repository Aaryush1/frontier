import FormalConjectures.Wikipedia.UnionClosed
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv

/-!
# A density criterion and a clique-cover criterion for Frankl's conjecture

Author: OpenAI GPT-6, December 2026.

The polynomial count in FranklLink.Dense.small is an instance of the
skew set-pairs inequality. The theorems Dense.Pairs.dense_half and
Dense.Pairs.split_half apply to families of join breadth at most three.
The preliminary link and realization lemmas are shared with our earlier
disjoint-star development.
-/

/-
# The graph of pairs completing a transversal

Work with the nonempty rows omitting x. Every transversal for these rows
that is disjoint from a row U containing x has a subtransversal of size
at most two. Consequently, a vertex cover of the two-point transversals
missed by U suffices to extend U inside the original family.
-/

namespace FranklLink
open Finset UnionClosed
variable {α : Type*} [DecidableEq α]
variable {F : Finset (Finset α)} {x : α} {P Q U V : Finset α}

def BreadthThree (F : Finset (Finset α)) : Prop :=
  ∀ T : Finset α, #T = 4 → ¬ ∀ i ∈ T, ∃ X ∈ F, X ∩ T = {i}

def Covers (F : Finset (Finset α)) (x : α) (P : Finset α) : Prop :=
  ∀ X ∈ F, X.Nonempty → x ∉ X → (X ∩ P).Nonempty

lemma BreadthThree.bound (h : BreadthThree F) (hu : U ∈ F) (hx : x ∈ U)
    (hd : Disjoint P U)
    (hp : ∀ i ∈ P, ∃ X ∈ F, x ∉ X ∧ X ∩ P = {i}) : #P ≤ 2 := by
  by_contra! he
  obtain ⟨S,hs,hc⟩ := exists_subset_card_eq (show 3 ≤ #P by omega)
  have xn : x ∉ S := fun ht => disjoint_left.mp hd (hs ht) hx
  apply h (insert x S) (by rw [card_insert_of_notMem xn,hc])
  intro i hi
  rcases mem_insert.mp hi with rfl | hi
  · refine ⟨U,hu,?_⟩
    rw [inter_insert_of_mem hx,disjoint_iff_inter_eq_empty.mp (hd.mono_left hs).symm]
    rfl
  obtain ⟨X,hX,hxn,hp'⟩ := hp i (hs hi)
  refine ⟨X,hX,?_⟩
  rw [inter_insert_of_notMem hxn]
  apply Subset.antisymm ((inter_subset_inter Subset.rfl hs).trans hp'.subset)
  apply singleton_subset_iff.mpr
  exact mem_inter.mpr ⟨(mem_inter.mp (hp'.symm ▸ mem_singleton_self i)).1,hi⟩

lemma Covers.reduce (h : BreadthThree F) (hu : U ∈ F) (hx : x ∈ U)
    (hd : Disjoint P U) (hp : Covers F x P) :
    ∃ Q ⊆ P, #Q ≤ 2 ∧ Covers F x Q := by
  classical
  let C := P.powerset.filter (Covers F x)
  have hn : C.Nonempty := ⟨P,mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,hp⟩⟩
  obtain ⟨Q,hQ,hm⟩ := exists_min_image C card hn
  obtain ⟨hs,hc⟩ := mem_filter.mp hQ
  have hs' := mem_powerset.mp hs
  refine ⟨Q,hs',h.bound hu hx (hd.mono_left hs') ?_,hc⟩
  intro i hi
  have he : ¬ Covers F x (Q.erase i) := by
    intro ht
    have hh := hm (Q.erase i) (mem_filter.mpr
      ⟨mem_powerset.mpr ((erase_subset i Q).trans hs'),ht⟩)
    exact (card_erase_lt_of_mem hi).not_ge hh
  unfold Covers at he
  push Not at he
  obtain ⟨X,hX,hne,hxn,hmiss⟩ := he
  obtain ⟨j,hj⟩ := hc _ hX hne hxn
  have ht (t : α) (h : t ∈ X ∩ Q) : t = i := by
    by_contra hh
    obtain ⟨ha,hb⟩ := mem_inter.mp h
    have hw : t ∈ X ∩ Q.erase i := mem_inter.mpr ⟨ha,mem_erase.mpr ⟨hh,hb⟩⟩
    simp [hmiss] at hw
  refine ⟨X,hX,hxn,Subset.antisymm ?_ (singleton_subset_iff.mpr ?_)⟩
  · exact fun t hm' => mem_singleton.mpr (ht t hm')
  · exact ht _ hj ▸ hj

/-- Every transversal of size at most two belongs to E.
This hypothesis allows the pairs to overlap. -/
def Complete (F : Finset (Finset α)) (x : α) (E : Finset (Finset α)) : Prop :=
  ∀ P, #P ≤ 2 → Covers F x P → P ∈ E

lemma Complete.realize {E : Finset (Finset α)} (c : Complete F x E)
    (h : BreadthThree F) (hu : U ∈ F) (hx : x ∈ U)
    (hit : ∀ e ∈ E, Disjoint e U → (e ∩ V).Nonempty) :
    ∃ X ∈ F, X.Nonempty ∧ x ∉ X ∧ X ⊆ U ∪ V := by
  by_contra! he
  let P := F.biUnion id \ (U ∪ V)
  have hd : Disjoint P U := disjoint_left.mpr fun _ hi hu' =>
    (mem_sdiff.mp hi).2 (mem_union_left V hu')
  have ht : Covers F x P := by
    intro X hX hne hxn
    obtain ⟨j,hj,hjn⟩ := not_subset.mp (he X hX hne hxn)
    exact ⟨j,mem_inter.mpr ⟨hj,
      mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨X,hX,hj⟩,hjn⟩⟩⟩
  obtain ⟨Q,hQ,hk,hc⟩ := ht.reduce h hu hx hd
  obtain ⟨j,hj⟩ := hit Q (c Q hk hc) (hd.mono_left hQ)
  obtain ⟨hjq,hjv⟩ := mem_inter.mp hj
  exact (mem_sdiff.mp (hQ hjq)).2 (mem_union_right U hjv)

end FranklLink
#print axioms FranklLink.Complete.realize

namespace FranklLink
open Finset UnionClosed
variable {α : Type*} [DecidableEq α]
variable {F E A : Finset (Finset α)} {x a b : α} {U V e : Finset α}

lemma Complete.witness (c : Complete F x E) (pair : ∀ e ∈ E, #e = 2) (a : α) :
    ∃ U ∈ F, U.Nonempty ∧ x ∉ U ∧ a ∉ U := by
  have hn : ¬ Covers F x {a} := by
    intro hc
    have he := pair _ (c _ (by simp) hc)
    simp at he
  unfold Covers at hn
  push Not at hn
  obtain ⟨U,hu,hne,hx,he⟩ := hn
  refine ⟨U,hu,hne,hx,?_⟩
  intro ha
  have : a ∈ U ∩ {a} := mem_inter.mpr ⟨ha,mem_singleton_self _⟩
  simp [he] at this

lemma Complete.double (c : Complete F x E) (pair : ∀ e ∈ E, #e = 2)
    (uc : IsUnionClosed F) (he : e ∈ E) (hit : Covers F x e) :
    ∃ U ∈ F, x ∉ U ∧ e ⊆ U := by
  obtain ⟨a,b,_,rfl⟩ := card_eq_two.mp (pair e he)
  obtain ⟨U,hu,hne,hx,ha⟩ := c.witness pair a
  obtain ⟨V,hv,hne',hx',hb⟩ := c.witness pair b
  obtain ⟨i,hi⟩ := hit U hu hne hx
  obtain ⟨j,hj⟩ := hit V hv hne' hx'
  refine ⟨U ∪ V,uc _ hu _ hv,by simp [hx,hx'],?_⟩
  intro t ht
  grind

end FranklLink
#print axioms FranklLink.Complete.double

/-
# A three-point certificate for every row

For every U in a breadth-three family, one can choose at most three
points outside U that hit every row not contained in U. Minimality
gives the private witnesses directly.
-/

namespace FranklLink.Dense
open Finset UnionClosed
variable {α : Type*} [DecidableEq α]
variable {F A : Finset (Finset α)} {x i j : α} {D T U V : Finset α}

lemma trace (h : BreadthThree F) (hp : ∀ U ∈ A, ∃ W ∈ F, U = W ∩ T) :
    BreadthThree A := by
  intro S hs h₁
  have st : S ⊆ T := by
    intro i hi
    obtain ⟨U,hu,he⟩ := h₁ i hi
    obtain ⟨W,_,rfl⟩ := hp _ hu
    have hw : i ∈ W ∩ T ∩ S := he.symm ▸ mem_singleton_self i
    exact (mem_inter.mp (mem_inter.mp hw).1).2
  apply h S hs
  intro i hi
  obtain ⟨U,hu,he⟩ := h₁ _ hi
  obtain ⟨W,hw,rfl⟩ := hp _ hu
  rw [inter_assoc,inter_eq_right.mpr st] at he
  exact ⟨_,hw,he⟩

lemma blocker (h : BreadthThree A) (U : Finset α) :
    ∃ D ⊆ A.biUnion id, Disjoint D U ∧ #D ≤ 3 ∧
      ∀ V ∈ A, ¬ V ⊆ U → (V ∩ D).Nonempty := by
  classical
  let S := A.biUnion id \ U
  let test (D : Finset α) := ∀ V ∈ A, ¬ V ⊆ U → (V ∩ D).Nonempty
  let options := S.powerset.filter test
  have hn : options.Nonempty := by
    refine ⟨S,mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,?_⟩⟩
    intro V hv hs
    obtain ⟨i,hi,hn⟩ := not_subset.mp hs
    exact ⟨i,mem_inter.mpr ⟨hi,mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨V,hv,hi⟩,hn⟩⟩⟩
  obtain ⟨D,hd,hm⟩ := exists_min_image options card hn
  obtain ⟨hs,ht⟩ := mem_filter.mp hd
  have hd' := mem_powerset.mp hs
  refine ⟨D,hd'.trans sdiff_subset,disjoint_left.mpr fun _ hi =>
    (mem_sdiff.mp (hd' hi)).2,?_,ht⟩
  by_contra! hg
  obtain ⟨P,hp,hc⟩ := exists_subset_card_eq (show 4 ≤ #D by omega)
  apply h P hc
  intro i hi
  have hf : ¬ test (D.erase i) := by
    intro he
    have hh := hm (D.erase i) (mem_filter.mpr
      ⟨mem_powerset.mpr ((erase_subset _ _).trans hd'),he⟩)
    exact (card_erase_lt_of_mem (hp hi)).not_ge hh
  unfold test at hf
  push Not at hf
  obtain ⟨V,hv,hn',hh⟩ := hf
  obtain ⟨j,hj⟩ := ht V hv hn'
  have eq (d : α) (hd : d ∈ V ∩ D) : d = i := by
    obtain ⟨h₁,h₂⟩ := mem_inter.mp hd
    by_contra hn
    have he : d ∈ V ∩ D.erase i := mem_inter.mpr ⟨h₁,mem_erase.mpr ⟨hn,h₂⟩⟩
    simp [hh] at he
  refine ⟨V,hv,Subset.antisymm ?_ (singleton_subset_iff.mpr ?_)⟩
  · exact fun _ h => mem_singleton.mpr (eq _ (inter_subset_inter Subset.rfl hp h))
  exact mem_inter.mpr ⟨eq j hj ▸ (mem_inter.mp hj).1,hi⟩

lemma labels (S : Finset α) :
    ∃ f : α → ℚ, Set.InjOn f ↑S ∧ ∀ i ∈ S, f i ≠ 0 := by
  let f (i : α) := if hi : i ∈ S then ((S.equivFin ⟨i,hi⟩).val : ℚ) + 1 else 0
  refine ⟨f,?_,?_⟩
  · intro i hi j hj he
    have hi' : i ∈ S := hi
    have hj' : j ∈ S := hj
    simp [f,hi',hj'] at he
    exact congrArg Subtype.val (S.equivFin.injective (Fin.ext he))
  intro i hi
  simp only [f,dif_pos hi]
  positivity

lemma triple (D : Finset ℚ) (h : #D ≤ 3) :
    ∃ a b c : ℚ, ∀ r ≠ 0, r ∈ D ↔ r = a ∨ r = b ∨ r = c := by
  interval_cases e : #D
  · rw [card_eq_zero.mp e]
    exact ⟨0,0,0,by simp⟩
  · obtain ⟨a,rfl⟩ := card_eq_one.mp e
    exact ⟨a,a,a,by simp⟩
  · obtain ⟨a,b,_,rfl⟩ := card_eq_two.mp e
    exact ⟨a,b,b,by simp⟩
  · obtain ⟨a,b,c,_,_,_,rfl⟩ := card_eq_three.mp e
    exact ⟨a,b,c,by simp⟩

end FranklLink.Dense
#print axioms FranklLink.Dense.blocker

/-
# A degree bound for rows of small size

This is a polynomial proof of the skew set-pairs bound for three-point
certificates. Each row W is represented by a homogeneous polynomial of
degree t in four variables. A certificate for U supplies the coefficients
of a monic cubic whose roots are the labels of the certificate points,
padded with zero. Evaluation annihilates every W not contained in U,
while the polynomial for U has nonzero value.
-/

namespace FranklLink.Dense
open Finset UnionClosed
variable {α : Type*} [DecidableEq α]
variable {F A : Finset (Finset α)} {x i j : α} {D T U V : Finset α}

open MvPolynomial

abbrev Cubic := MvPolynomial (Fin 4) ℚ

noncomputable def factor (a : ℚ) : Cubic :=
  X 0 + C a * X 1 + C (a^2) * X 2 + C (a^3) * X 3

def point (a b c : ℚ) : Fin 4 → ℚ := ![-a*b*c,a*b+a*c+b*c,-(a+b+c),1]

lemma factor_at (a b c d : ℚ) :
    eval (point a b c) (factor d) = (d-a)*(d-b)*(d-c) := by
  simp [factor,point]
  ring

lemma factor_deg (a : ℚ) : (factor a).IsHomogeneous 1 := by
  exact (((isHomogeneous_X ℚ (0 : Fin 4)).add ((isHomogeneous_X ℚ 1).C_mul a)).add
    ((isHomogeneous_X ℚ 2).C_mul (a^2))).add ((isHomogeneous_X ℚ 3).C_mul (a^3))

noncomputable def poly (t : ℕ) (f : α → ℚ) (U : Finset α) : Cubic :=
  (∏ i ∈ U, factor (f i)) * X 3 ^ (t - #U)

omit [DecidableEq α] in
lemma hom {t : ℕ} (f : α → ℚ) (h : #U ≤ t) : (poly t f U).IsHomogeneous t := by
  have he := (IsHomogeneous.prod U (fun i => factor (f i)) (fun _ => 1)
    (fun _ _ => factor_deg _)).mul ((isHomogeneous_X ℚ 3).pow (t - #U))
  simpa [poly,Nat.add_sub_of_le h] using he

omit [DecidableEq α] in
lemma dimension (t : ℕ) (P : A → Cubic) (hd : ∀ U, (P U).IsHomogeneous t)
    (cert : ∀ U, ∃ v, eval v (P U) ≠ 0 ∧ ∀ V : A, ¬ V.val ⊆ U.val → eval v (P V) = 0) :
    #A ≤ (t+3).choose 3 := by
  classical
  let M := (univ : Finset (Fin 4)).finsuppAntidiag t
  let b (U : A) (m : M) := coeff m.val (P U)
  have lin : LinearIndependent ℚ b := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have hp : (∑ U : A, g U • P U) = 0 := by
      apply MvPolynomial.ext
      intro m
      rw [coeff_sum,coeff_zero]
      by_cases hm : m.degree = t
      · have hi : m ∈ M := by
          apply mem_finsuppAntidiag.mpr
          refine ⟨?_,subset_univ _⟩
          exact (Finsupp.sum_fintype m (fun _ e => e) (fun _ => rfl)).symm.trans hm
        have he := congrFun hg (⟨m,hi⟩ : M)
        simpa only [Finset.sum_apply,Pi.smul_apply,b,Pi.zero_apply,coeff_smul] using he
      apply sum_eq_zero
      intro U _
      rw [coeff_smul,(hd _).coeff_eq_zero hm,smul_zero]
    by_contra hic
    let B := univ.filter fun U => g U ≠ 0
    have hn : B.Nonempty := ⟨i,mem_filter.mpr ⟨mem_univ _,hic⟩⟩
    obtain ⟨U,hu,hmin⟩ := exists_min_image B (fun U : A => #U.val) hn
    obtain ⟨v,hv,hz⟩ := cert U
    have he := congrArg (eval v) hp
    rw [eval_sum,sum_eq_single U] at he
    · rw [smul_eval,map_zero] at he
      exact (mul_ne_zero (mem_filter.mp hu).2 hv) he
    · intro V _ hne
      rw [smul_eval]
      by_cases hgv : g V = 0
      · simp [hgv]
      have hc := hmin V (mem_filter.mpr ⟨mem_univ _,hgv⟩)
      have hs : ¬ V.val ⊆ U.val := fun h =>
        hne (Subtype.ext (eq_of_subset_of_card_le h hc))
      rw [hz V hs,mul_zero]
    simp
  have he := lin.fintype_card_le_finrank
  rw [Module.finrank_pi,Fintype.card_coe,Fintype.card_coe] at he
  have hc : #M = (t+3).choose 3 := by
    rw [show M = _ from rfl,card_finsuppAntidiag_nat_eq_choose,card_univ,Fintype.card_fin,
      show 4 + t - 1 = t+3 by omega,← Nat.choose_symm (show t ≤ t+3 by omega)]
    simp
  exact he.trans_eq hc

end FranklLink.Dense
#print axioms FranklLink.Dense.dimension

/-
# Counting small rows by interpolation

The multiplicity of low intersections with T is bounded inside each
fixed exterior trace. This gives a binomial bound on their total deficit.
-/

namespace FranklLink.Dense
open Finset UnionClosed
variable {α : Type*} [DecidableEq α]
variable {F A : Finset (Finset α)} {x i j : α} {D T U V : Finset α}

open MvPolynomial

lemma small (h : BreadthThree A) (t : ℕ) (hs : ∀ U ∈ A, #U ≤ t) :
    #A ≤ (t+3).choose 3 := by
  let S := A.biUnion id
  obtain ⟨f,hinj,hn⟩ := labels S
  have hsub (U : A) : U.val ⊆ S := fun i hi => mem_biUnion.mpr ⟨U.val,U.property,hi⟩
  apply dimension t (fun U : A => poly t f U.val) (fun U => hom f (hs _ U.property))
  intro U
  obtain ⟨D,hd,hdu,hc,hh⟩ := blocker h U.val
  obtain ⟨a,b,c,ht⟩ := triple (D.image f) (card_image_le.trans hc)
  have hp (W : A) : eval (point a b c) (poly t f W.val) =
      ∏ i ∈ W.val, (f i - a) * (f i - b) * (f i - c) := by
    unfold poly
    rw [map_mul,map_prod,map_pow,eval_X]
    simp only [factor_at]
    change _ * (1 : ℚ) ^ _ = _
    rw [one_pow,mul_one]
  refine ⟨point a b c,?_,?_⟩
  · rw [hp]
    apply prod_ne_zero_iff.mpr
    intro i hi
    have hf : f i ∉ D.image f := by
      intro him
      obtain ⟨j,hj,he⟩ := mem_image.mp him
      exact disjoint_left.mp hdu hj ((hinj (hd hj) (hsub _ hi) he).symm ▸ hi)
    have hm := ht (f i) (hn _ (hsub _ hi))
    simp only [ne_eq,mul_eq_zero,sub_eq_zero]
    tauto
  intro V hv
  obtain ⟨i,hi⟩ := hh V.val V.property hv
  obtain ⟨hiv,hid⟩ := mem_inter.mp hi
  rw [hp]
  apply prod_eq_zero hiv
  have hm := (ht (f i) (hn _ (hd hid))).mp (mem_image_of_mem _ hid)
  simp only [mul_eq_zero,sub_eq_zero]
  tauto

def Common (A : Finset (Finset α)) (T : Finset α) : Prop :=
  ∀ U ∈ A, ∀ V ∈ A, U \ T = V \ T

lemma layer (h : BreadthThree F) (ha : A ⊆ F) (hc : Common A T) (t : ℕ) :
    #{U ∈ A | #(U ∩ T) ≤ t} ≤ (t+3).choose 3 := by
  let B := A.filter fun U => #(U ∩ T) ≤ t
  let g := fun U : Finset α => U ∩ T
  have hinj : Set.InjOn g ↑B := by
    intro U hu V hv he
    have hx := hc _ (mem_filter.mp hu).1 _ (mem_filter.mp hv).1
    change U ∩ T = V ∩ T at he
    ext z
    have hx' := congrArg (fun W : Finset α => z ∈ W) hx
    have he' := congrArg (fun W : Finset α => z ∈ W) he
    grind
  rw [← card_image_of_injOn hinj]
  apply small _ t
  · intro X hx
    obtain ⟨U,hu,rfl⟩ := mem_image.mp hx
    exact (mem_filter.mp hu).2
  apply trace (T := T) h
  intro X hx
  obtain ⟨U,hu,rfl⟩ := mem_image.mp hx
  exact ⟨U,ha (mem_filter.mp hu).1,rfl⟩

lemma deficit (h : BreadthThree F) (ha : A ⊆ F) (hc : Common A T) (a : ℕ) :
    ∑ U ∈ A, (a - #(U ∩ T)) ≤ (a+3).choose 4 := by
  induction a with
  | zero => simp
  | succ a ih =>
    have he (U) : a + 1 - #(U ∩ T) =
        (a - #(U ∩ T)) + (if #(U ∩ T) ≤ a then 1 else 0) := by
      split <;> omega
    simp only [he,sum_add_distrib,← sum_filter,sum_const,smul_eq_mul,mul_one]
    have hh := layer h ha hc a
    rw [show a + 1 + 3 = a + 3 + 1 by omega,Nat.choose_succ_succ,show Nat.succ 3 = 4 from rfl]
    omega

end FranklLink.Dense
#print axioms FranklLink.Dense.small
#print axioms FranklLink.Dense.deficit

/-
# Rows with high intersections in the same exterior class

Here T meets every pair in the link and J is a core of T. Removing
one member of J still leaves a cover of the link. All nonempty x-free
rows miss at most a members of T.
-/

namespace FranklLink.Dense
open Finset UnionClosed
variable {α : Type*} [DecidableEq α]
variable {F A : Finset (Finset α)} {x i j : α} {D T U V : Finset α}
variable {E : Finset (Finset α)} {J Y : Finset α} {a d : ℕ}

def exterior (F : Finset (Finset α)) (x : α) (T Y : Finset α) :=
  (F.filter (x ∈ ·)).filter fun U => U \ T = Y

def high (F : Finset (Finset α)) (x : α) (T Y : Finset α) (a : ℕ) :=
  (exterior F x T Y).filter fun U => #(T \ U) ≤ a

structure Conditions (F : Finset (Finset α)) (x : α) (E : Finset (Finset α))
    (T J : Finset α) (a d : ℕ) : Prop where
  complete : Complete F x E
  meet : ∀ e ∈ E, (e ∩ T).Nonempty
  sub : J ⊆ T
  core : ∀ i ∈ J, ∀ e ∈ E, (e ∩ T.erase i).Nonempty
  large : ∀ U ∈ F, U.Nonempty → x ∉ U → #(T \ U) ≤ a
  full : ∃ U ∈ F, U.Nonempty ∧ x ∉ U ∧ T ⊆ U
  pos : 0 < a
  copies : d ≤ 1 ∨ a*d ≤ #J
  size : 2*a ≤ #T
  budget : (a+3).choose 4 ≤ d*(#T-2*a)

namespace Conditions
variable (s : Conditions F x E T J a d) (h : BreadthThree F) (uc : IsUnionClosed F)
include s h uc

lemma extend (hu : U ∈ exterior F x T Y) (hs : V ⊆ T)
    (hit : ∀ e ∈ E, (e ∩ V).Nonempty) :
    ∃ W ∈ high F x T Y a, W ⊆ U ∪ V := by
  obtain ⟨hu',he⟩ := mem_filter.mp hu
  obtain ⟨hU,hx⟩ := mem_filter.mp hu'
  obtain ⟨X,hX,hne,hxn,hsub⟩ := s.complete.realize (V := V) h hU hx
    (fun e he _ => hit e he)
  have hW : U ∪ X ∈ exterior F x T Y := by
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨uc _ hU _ hX,mem_union_left _ hx⟩,?_⟩
    rw [← he]
    ext
    grind
  have hc : #(T \ (U ∪ X)) ≤ a :=
    (card_le_card (sdiff_subset_sdiff Subset.rfl subset_union_right)).trans
      (s.large X hX hne hxn)
  exact ⟨_,mem_filter.mpr ⟨hW,hc⟩,union_subset subset_union_left hsub⟩

lemma copies_le (hu : U ∈ exterior F x T Y) (hl : #(U ∩ T) < a) :
    d ≤ #(high F x T Y a) := by
  rcases s.copies with hd | hd
  · obtain ⟨W,hw,_⟩ := s.extend h uc hu Subset.rfl s.meet
    exact hd.trans (card_pos.mpr ⟨W,hw⟩)
  let B := high F x T Y a
  have hs : J \ U ⊆ B.biUnion (fun W => T \ W) := by
    intro j hj
    obtain ⟨hjj,hjn⟩ := mem_sdiff.mp hj
    obtain ⟨W,hw,hsub⟩ := s.extend h uc hu (erase_subset j T) (s.core j hjj)
    have hn : j ∉ W := fun ht => notMem_erase j T ((mem_union.mp (hsub ht)).resolve_left hjn)
    exact mem_biUnion.mpr ⟨W,hw,mem_sdiff.mpr ⟨s.sub hjj,hn⟩⟩
  have hc : #(J \ U) ≤ #B * a :=
    (card_le_card hs).trans (card_biUnion_le_card_mul B (fun W => T \ W) a
      (fun _ hw => (mem_filter.mp hw).2))
  have hm : #(J ∩ U) ≤ #(U ∩ T) := by
    rw [inter_comm J]
    exact card_le_card (inter_subset_inter Subset.rfl s.sub)
  have he := card_sdiff_add_card_inter J U
  change d ≤ #B
  by_contra! ht
  have hh := Nat.mul_le_mul_right a (show #B + 1 ≤ d by omega)
  rw [Nat.add_mul,one_mul,mul_comm d] at hh
  omega

lemma compare (Y : Finset α) :
    (∑ U ∈ exterior F x T Y, (a - #(U ∩ T))) ≤
    (∑ U ∈ exterior F x T Y, (#(U ∩ T) - a)) := by
  by_cases hl : ∃ U ∈ exterior F x T Y, #(U ∩ T) < a
  · obtain ⟨U,hu,hl⟩ := hl
    have hA : exterior F x T Y ⊆ F := (filter_subset _ _).trans (filter_subset _ _)
    have hc : Common (exterior F x T Y) T :=
      fun _ hu _ hv => (mem_filter.mp hu).2.trans (mem_filter.mp hv).2.symm
    calc
      _ ≤ (a+3).choose 4 := deficit h hA hc a
      _ ≤ d * (#T - 2*a) := s.budget
      _ ≤ #(high F x T Y a) * (#T - 2*a) := Nat.mul_le_mul_right _ (s.copies_le h uc hu hl)
      _ ≤ ∑ U ∈ high F x T Y a, (#(U ∩ T) - a) := by
        apply card_nsmul_le_sum
        intro W hw
        have hw' := (mem_filter.mp hw).2
        have he := card_sdiff_add_card_inter T W
        rw [inter_comm T] at he
        omega
      _ ≤ _ := sum_le_sum_of_subset (filter_subset _ _)
  push Not at hl
  rw [sum_eq_zero (fun _ hu => Nat.sub_eq_zero_of_le (hl _ hu))]
  exact Nat.zero_le _

lemma conditional :
    #(F.filter (x ∈ ·)) * a ≤ ∑ U ∈ F.filter (x ∈ ·), #(U ∩ T) := by
  let C := F.filter (x ∈ ·)
  let f := fun U : Finset α => U \ T
  have hm : ∀ U ∈ C, f U ∈ C.image f := fun _ hu => mem_image_of_mem _ hu
  have hc : (∑ U ∈ C, (a - #(U ∩ T))) ≤ (∑ U ∈ C, (#(U ∩ T) - a)) := by
    rw [← sum_fiberwise_of_maps_to hm,← sum_fiberwise_of_maps_to hm]
    exact sum_le_sum fun Y _ => s.compare h uc Y
  have he : (∑ _ ∈ C, a) + (∑ U ∈ C, (#(U ∩ T) - a)) =
      (∑ U ∈ C, #(U ∩ T)) + (∑ U ∈ C, (a - #(U ∩ T))) := by
    rw [← sum_add_distrib,← sum_add_distrib]
    apply sum_congr rfl
    intro U _
    omega
  rw [sum_const,smul_eq_mul] at he
  change #C * a ≤ ∑ U ∈ C, #(U ∩ T)
  omega

end Conditions
end FranklLink.Dense
#print axioms FranklLink.Dense.Conditions.conditional

/-
# Comparing the two sides of the pivot

Write b for the number of nonempty rows missing x and c for the number
containing x. If x is rare then c ≤ b. On T the first rows contribute
strictly more than b(|T|−a) incidences, the second at least ca.
-/

namespace FranklLink.Dense
open Finset UnionClosed
variable {α : Type*} [DecidableEq α]
variable {F A : Finset (Finset α)} {x i j : α} {D T U V : Finset α}
variable {E : Finset (Finset α)} {J Y : Finset α} {a d : ℕ}

def free (F : Finset (Finset α)) (x : α) := (F.filter (x ∉ ·)).erase ∅

lemma count (F : Finset (Finset α)) (x : α) :
    #F ≤ #(free F x) + #(F.filter (x ∈ ·)) + 1 := by
  have he := card_filter_add_card_filter_not (s := F) (fun U => x ∈ U)
  unfold free
  by_cases hh : ∅ ∈ F.filter (x ∉ ·)
  · rw [card_erase_of_mem hh]
    omega
  rw [erase_eq_of_notMem hh]
  omega

lemma double_count (F : Finset (Finset α)) (T : Finset α) :
    (∑ U ∈ F, #(U ∩ T)) = ∑ i ∈ T, #{U ∈ F | i ∈ U} := by
  have he (U : Finset α) : #(U ∩ T) = ∑ i ∈ T, if i ∈ U then 1 else 0 := by
    rw [← sum_filter,sum_const,smul_eq_mul,mul_one]
    congr 1
    ext
    grind
  simp only [he]
  rw [sum_comm]
  simp only [← sum_filter,sum_const,smul_eq_mul,mul_one]

namespace Conditions
variable (s : Conditions F x E T J a d)
include s

lemma x_free : #(free F x) * (#T - a) < ∑ U ∈ free F x, #(U ∩ T) := by
  have h₁ := s.pos
  have h₂ := s.size
  rw [← smul_eq_mul,← sum_const]
  apply sum_lt_sum
  · intro U hu
    obtain ⟨hne,hh⟩ := mem_erase.mp hu
    obtain ⟨hU,hx⟩ := mem_filter.mp hh
    have hc := s.large _ hU (nonempty_iff_ne_empty.mpr hne) hx
    have he := card_sdiff_add_card_inter T U
    rw [inter_comm T] at he
    omega
  obtain ⟨U,hU,hne,hx,hs⟩ := s.full
  refine ⟨U,mem_erase.mpr ⟨hne.ne_empty,mem_filter.mpr ⟨hU,hx⟩⟩,?_⟩
  rw [inter_eq_right.mpr hs]
  omega

lemma lower (h : BreadthThree F) (uc : IsUnionClosed F) :
    #(free F x) * (#T - a) + #(F.filter (x ∈ ·)) * a < ∑ U ∈ F, #(U ∩ T) := by
  have hs : free F x ⊆ F.filter (x ∉ ·) := erase_subset _ _
  have he := sum_le_sum_of_subset (f := fun U => #(U ∩ T)) hs
  have hl := add_lt_add_of_le_of_lt (s.conditional h uc) (s.x_free.trans_le he)
  rw [sum_filter_add_sum_filter_not] at hl
  rw [add_comm]
  exact hl

theorem half (h : BreadthThree F) (uc : IsUnionClosed F) :
    ∃ i : α, (1 / 2 : ℚ) * #F ≤ #{X ∈ F | i ∈ X} := by
  by_contra! hr
  have rare (i : α) : 2 * #{U ∈ F | i ∈ U} < #F := by
    have hi : (2 : ℚ) * #{U ∈ F | i ∈ U} < #F := by linarith only [hr i]
    exact_mod_cast hi
  let b := #(free F x)
  let c := #(F.filter (x ∈ ·))
  have hc : #F ≤ b+c+1 := count F x
  have hx : 2*c < #F := rare x
  have he : 2 * (∑ U ∈ F, #(U ∩ T)) ≤ #T * (b+c) := by
    rw [double_count,mul_sum,← smul_eq_mul #T (b+c),← sum_const]
    apply sum_le_sum
    intro i _
    have hi := rare i
    omega
  have hl : b * (#T - a) + c*a < ∑ U ∈ F, #(U ∩ T) := s.lower h uc
  have hs := s.size
  have h₁ : 2 * (b * (#T - a) + c*a) ≥ #T * (b+c) := by
    obtain ⟨z,hz⟩ := Nat.exists_eq_add_of_le hs
    obtain ⟨w,hw⟩ := Nat.exists_eq_add_of_le (show c ≤ b by omega)
    rw [hw,hz,show 2*a+z-a = a+z by omega]
    nlinarith [Nat.zero_le (z*w)]
  omega

end Conditions
end FranklLink.Dense
#print axioms FranklLink.Dense.Conditions.half

/-
# Dense links and clique covers

For the full support T of the link, the independence number controls
the number of missing points. A different consequence allows the link
to have an unbounded independent set, provided a clique of size at
least three meets all edges.
-/

namespace FranklLink.Dense
open Finset UnionClosed
variable {α : Type*} [DecidableEq α]
variable {F A : Finset (Finset α)} {x i j : α} {D T U V : Finset α}
variable {E : Finset (Finset α)} {J Y : Finset α} {a d : ℕ}

structure Pairs (F : Finset (Finset α)) (x : α) (E : Finset (Finset α)) : Prop where
  complete : Complete F x E
  pair : ∀ e ∈ E, #e = 2
  hit : ∀ e ∈ E, Covers F x e

namespace Pairs

variable (g : Pairs F x E)
include g

lemma contains (uc : IsUnionClosed F) (hn : T.Nonempty)
    (hs : ∀ i ∈ T, ∃ e ∈ E, i ∈ e) :
    ∃ U ∈ F, U.Nonempty ∧ x ∉ U ∧ T ⊆ U := by
  let B := free F x
  have step (i) (hi : i ∈ T) : ∃ U ∈ B, i ∈ U := by
    obtain ⟨e,he,hie⟩ := hs _ hi
    obtain ⟨U,hu,hx,ht⟩ := g.complete.double g.pair uc he (g.hit _ he)
    exact ⟨U,mem_erase.mpr ⟨(show U.Nonempty from ⟨i,ht hie⟩).ne_empty,
      mem_filter.mpr ⟨hu,hx⟩⟩,ht hie⟩
  obtain ⟨i,hi⟩ := hn
  obtain ⟨V,hv,_⟩ := step i hi
  obtain ⟨U,hu,hm⟩ := exists_max_image B card ⟨V,hv⟩
  obtain ⟨hne,h'⟩ := mem_erase.mp hu
  obtain ⟨hU,hx⟩ := mem_filter.mp h'
  refine ⟨U,hU,nonempty_iff_ne_empty.mpr hne,hx,?_⟩
  intro j hj
  obtain ⟨W,hw,hjw⟩ := step j hj
  obtain ⟨hW,hx'⟩ := mem_filter.mp (mem_erase.mp hw).2
  have hn' : (U ∪ W).Nonempty := ⟨j,mem_union_right _ hjw⟩
  have hmem : U ∪ W ∈ B := mem_erase.mpr ⟨hn'.ne_empty,
    mem_filter.mpr ⟨uc _ hU _ hW,by simp [hx,hx']⟩⟩
  have he : U = U ∪ W := eq_of_subset_of_card_le subset_union_left (hm _ hmem)
  exact he.symm ▸ mem_union_right _ hjw

lemma independent (hu : U ∈ F) (hne : U.Nonempty) (hx : x ∉ U)
    (T : Finset α) : ∀ e ∈ E, ¬ e ⊆ T \ U := by
  intro e he hs
  obtain ⟨i,hi⟩ := g.hit _ he U hu hne hx
  exact (mem_sdiff.mp (hs (mem_inter.mp hi).2)).2 (mem_inter.mp hi).1

/-- A sufficient density criterion on the entire link. -/
theorem dense_half (uc : IsUnionClosed F) (h : BreadthThree F)
    (hs : ∀ i ∈ T, ∃ e ∈ E, i ∈ e) (he : ∀ e ∈ E, e ⊆ T)
    (ha : ∀ I ⊆ T, (∀ e ∈ E, ¬ e ⊆ I) → #I ≤ a)
    (h₁ : 0 < a) (h₂ : a*d ≤ #T) (h₃ : 2*a ≤ #T)
    (h₄ : (a+3).choose 4 ≤ d*(#T-2*a)) :
    ∃ i : α, (1 / 2 : ℚ) * #F ≤ #{X ∈ F | i ∈ X} := by
  have ht : T.Nonempty := card_pos.mp (by omega)
  apply Conditions.half (T := T) (E := E) (x := x) (J := T) (a := a) (d := d) _ h uc
  refine ⟨g.complete,?_,Subset.rfl,?_,?_,g.contains uc ht hs,h₁,Or.inr h₂,h₃,h₄⟩
  · intro e he'
    rw [inter_eq_left.mpr (he _ he')]
    exact card_pos.mp (by rw [g.pair _ he']; decide)
  · intro i _ e he'
    obtain ⟨j,k,hjk,hpair⟩ := card_eq_two.mp (g.pair _ he')
    have sub := he _ he'
    rw [hpair] at sub ⊢
    by_cases hj : j = i
    · exact ⟨k,mem_inter.mpr ⟨by simp,mem_erase.mpr
        ⟨fun hk => hjk (hj.trans hk.symm),sub (by simp)⟩⟩⟩
    exact ⟨j,mem_inter.mpr ⟨by simp,mem_erase.mpr ⟨hj,sub (by simp)⟩⟩⟩
  intro U hu hne hx
  exact ha _ sdiff_subset (g.independent hu hne hx T)

/-- A clique vertex cover of size at least three suffices, with arbitrary
additional vertices outside the clique. -/
theorem split_half (uc : IsUnionClosed F) (h : BreadthThree F)
    (ht : 3 ≤ #T) (meet : ∀ e ∈ E, (e ∩ T).Nonempty)
    (clique : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → {i,j} ∈ E) :
    ∃ i : α, (1 / 2 : ℚ) * #F ≤ #{X ∈ F | i ∈ X} := by
  have hs (i) (hi : i ∈ T) : ∃ e ∈ E, i ∈ e := by
    obtain ⟨j,hj⟩ := card_pos.mp (show 0 < #(T.erase i) by rw [card_erase_of_mem hi]; omega)
    exact ⟨{i,j},clique _ hi _ (mem_erase.mp hj).2 (Ne.symm (mem_erase.mp hj).1),by simp⟩
  have hc : Conditions F x E T ∅ 1 1 := by
    refine ⟨g.complete,meet,empty_subset _,by simp,?_,
      g.contains uc (card_pos.mp (by omega)) hs,by decide,Or.inl le_rfl,by omega,?_⟩
    · intro U hu hne hx
      apply card_le_one.mpr
      intro i hi j hj
      by_contra hn
      exact g.independent hu hne hx T _
        (clique _ (mem_sdiff.mp hi).1 _ (mem_sdiff.mp hj).1 hn) (insert_subset hi (singleton_subset_iff.mpr hj))
    norm_num
    omega
  exact hc.half h uc

end Pairs
end FranklLink.Dense
#print axioms FranklLink.Dense.Pairs.dense_half
#print axioms FranklLink.Dense.Pairs.split_half
