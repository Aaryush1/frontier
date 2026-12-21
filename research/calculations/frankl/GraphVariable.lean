import GraphUniform

/-!
# Independent selection with different generator probabilities

The source bound allows unequal selection rates and only needs
upper bounds for false activations. A set of points with disjoint
remaining supports controls each such error.
-/
namespace FranklSource
open Finset Real UnionClosed FranklGraph FranklLinear FranklQuartic
noncomputable section
open scoped Classical
variable {ι n : Type*} [DecidableEq ι] [DecidableEq n]
variable {G A : Finset (Finset n)} {s t u v x : Finset n} {p q : n}

lemma avoidVar {B H : Finset ι} (a : ι → ℝ) (sub : H ⊆ B) :
    (∑ Y ∈ B.powerset, if Disjoint Y H then code B a Y else 0) = (∏ x ∈ H, (1-a x)) := by
  have eq : (B.powerset.filter (fun Y ↦ Disjoint Y H)) = (B \ H).powerset := by
    ext Y
    simp only [mem_filter,mem_powerset,Finset.disjoint_iff_ne]
    constructor
    · rintro ⟨u,v⟩ i hi
      exact mem_sdiff.mpr ⟨u hi,fun m ↦ v i hi i m rfl⟩
    intro h
    exact ⟨fun _ hi ↦ (mem_sdiff.mp (h hi)).1,fun _ hi _ hj e ↦
      (mem_sdiff.mp (h hi)).2 (e.symm ▸ hj)⟩
  have fac (Y) (h : Y ∈ (B \ H).powerset) :
      code B a Y = code (B \ H) a Y * (∏ x ∈ H, (1-a x)) := by
    have e (i) (hi : i ∈ H) : i ∉ Y :=
      fun m ↦ (mem_sdiff.mp (mem_powerset.mp h m)).2 hi
    unfold code
    rw [← prod_sdiff sub,prod_congr (s₁:=H) rfl (fun i hi ↦ if_neg (e i hi))]
  rw [← sum_filter,eq,sum_congr rfl fac,← sum_mul,code_sum,one_mul]

lemma selectedVar {B : Finset ι} {x : ι} (a : ι → ℝ) (hx : x ∈ B) :
    (∑ Y ∈ B.powerset, if x ∈ Y then code B a Y else 0) = a x := by
  have n := avoidVar a (singleton_subset_iff.mpr hx)
  simp only [disjoint_singleton_right,prod_singleton] at n
  have eq : (∑ Y ∈ B.powerset, if x ∉ Y then code B a Y else 0) +
      (∑ Y ∈ B.powerset, if x ∈ Y then code B a Y else 0) = ∑ Y ∈ B.powerset, code B a Y := by
    rw [← sum_add_distrib]; exact sum_congr rfl (fun Y _ ↦ by by_cases h : x ∈ Y <;> simp [h])
  rw [code_sum] at eq
  linarith

lemma hitVar {I : Finset n} {B H : Finset ι} (a : ι → ℝ)
    (P : n → Finset ι) (sub : ∀ p ∈ I, P p ⊆ B)
    (sep : ∀ p ∈ I, ∀ q ∈ I, p ≠ q → Disjoint (P p) (P q))
    (s : H ⊆ B) (out : ∀ p ∈ I, Disjoint H (P p)) :
    (∑ Y ∈ B.powerset,
      if Disjoint Y H ∧ ∀ p ∈ I, ¬ Disjoint Y (P p) then code B a Y else 0) =
        (∏ x ∈ H, (1-a x)) * ∏ p ∈ I, (1-(∏ x ∈ P p, (1-a x))) := by
  induction I using Finset.induction_on generalizing H with
  | empty => simpa using avoidVar a s
  | @insert p I hp ih =>
    have sub' (q) (hq : q ∈ I) := sub q (mem_insert_of_mem hq)
    have sep' (q) (hq : q ∈ I) (z) (hz : z ∈ I) :=
      sep q (mem_insert_of_mem hq) z (mem_insert_of_mem hz)
    have b := mem_insert_self p I
    have h1 := ih sub' sep' s (fun q hq ↦ out q (mem_insert_of_mem hq))
    have h2 := ih sub' sep' (union_subset s (sub p b)) (fun q hq ↦
      disjoint_union_left.mpr ⟨out q (mem_insert_of_mem hq),
        sep p b q (mem_insert_of_mem hq) (by rintro rfl;exact hp hq)⟩)
    have eq (Y : Finset ι) (_ : Y ∈ B.powerset) :
        (if Disjoint Y H ∧ ∀ q ∈ insert p I, ¬ Disjoint Y (P q) then code B a Y else 0) =
        (if Disjoint Y H ∧ ∀ q ∈ I, ¬ Disjoint Y (P q) then code B a Y else 0) -
        (if Disjoint Y (H ∪ P p) ∧ ∀ q ∈ I, ¬ Disjoint Y (P q) then code B a Y else 0) := by
      by_cases t : Disjoint Y (P p)
      · simp [disjoint_union_right,t]
      simp [disjoint_union_right,t]
    rw [sum_congr rfl eq,sum_sub_distrib,h1,h2,prod_union (out p b),
      prod_insert hp]
    ring

def risk (G : Finset (Finset n)) (a : Finset n → ℝ) (x : Finset n) :=
  ∑ Y ∈ G.powerset, if x ∉ Y ∧ x ⊆ Y.biUnion id then code G a Y else 0

lemma source_var (G : Finset ι) (a : ι → ℝ) (ha : ∀ x ∈ G, 0 < a x ∧ a x < 1) :
    (∑ Y ∈ G.powerset, code G a Y * log (code G a Y)) =
      ∑ x ∈ G, (a x * log (a x) + (1-a x) * log (1-a x)) := by
  let p := code G a
  have eq (Y) (_ : Y ∈ G.powerset) : p Y * log (p Y) =
      ∑ x ∈ G, ((if x ∈ Y then p Y else 0) * log (a x) +
        (p Y - if x ∈ Y then p Y else 0) * log (1-a x)) := by
    have he : log (p Y) = ∑ x ∈ G, if x ∈ Y then log (a x) else log (1-a x) :=
      log_code G Y a ha
    rw [he,mul_sum]
    exact sum_congr rfl (fun x _ ↦ by by_cases h : x ∈ Y <;> simp [h])
  rw [sum_congr rfl eq,sum_comm]
  refine sum_congr rfl ?_
  intro x hx
  rw [sum_add_distrib,← sum_mul,← sum_mul,sum_sub_distrib,selectedVar a hx,code_sum]

lemma posterior_var (G : Finset (Finset n)) (a : Finset n → ℝ) (b : Finset n → ℝ)
    (hb : ∀ x ∈ G, 0 < b x ∧ b x < 1) :
    (∑ Y ∈ G.powerset, code G a Y * log (code (full G (Y.biUnion id)) b Y)) =
      ∑ x ∈ G, (a x * log (b x) + risk G a x * log (1-b x)) := by
  let f := fun Y : Finset (Finset n) ↦ Y.biUnion id
  let P := code G a
  have eq (Y) (_ : Y ∈ G.powerset) : P Y * log (code (full G (f Y)) b Y) =
      ∑ x ∈ G, ((if x ∈ Y then P Y else 0) * log (b x) +
        (if x ∉ Y ∧ x ⊆ f Y then P Y else 0) * log (1-b x)) := by
    rw [log_code (full G (f Y)) Y b (fun x h ↦ hb x (mem_filter.mp h).1),full,sum_filter,mul_sum]
    refine sum_congr rfl ?_
    intro x _hx
    by_cases sel : x ∈ Y
    · have sub : x ⊆ f Y := fun _ hp ↦ mem_biUnion.mpr ⟨x,sel,hp⟩
      simp [sel,sub]
    by_cases sub : x ⊆ f Y <;> simp [sel,sub]
  rw [sum_congr rfl eq,sum_comm]
  refine sum_congr rfl ?_
  intro x hx
  rw [sum_add_distrib,← sum_mul,← sum_mul,selectedVar a hx]
  rfl


theorem lower_variable (uc : IsUnionClosed A) (h0 : ∅ ∈ A) (gen : Generates A G)
    (a b : Finset n → ℝ) (ha : ∀ x ∈ G, 0 < a x ∧ a x < 1)
    (hb : ∀ x ∈ G, 0 < b x ∧ b x < 1) :
    (∑ x ∈ G, sourceRate (a x) (b x) (risk G a x)) ≤ log A.card := by
  have mp : (0:ℝ) < A.card := by exact_mod_cast card_pos.mpr (show A.Nonempty from ⟨∅,h0⟩)
  have h := kraft G.powerset (code G a) (fun Y ↦ code (full G (Y.biUnion id)) b Y) A.card
    (fun _ _ ↦ code_pos ha)
    (fun _ _ ↦ code_pos (fun x h ↦ hb x (mem_filter.mp h).1))
    (code_sum G a) (posterior_sum uc h0 gen b hb) mp
  simp only [mul_sub,sum_sub_distrib] at h
  rw [source_var G a ha,posterior_var G a b hb] at h
  simpa only [sourceRate,sum_sub_distrib] using h

def others (G : Finset (Finset n)) (x : Finset n) (p : n) :=
  (G.filter (p ∈ ·)).erase x

lemma risk_control (hx : x ∈ G) {a : Finset n → ℝ} (ha : ∀ x ∈ G, 0 < a x ∧ a x < 1)
    {I : Finset n} (inc : I ⊆ x)
    (sep : ∀ p ∈ I, ∀ q ∈ I, p ≠ q → Disjoint (others G x p) (others G x q)) :
    risk G a x ≤ (1-a x) * ∏ p ∈ I, (1-(∏ y ∈ others G x p, (1-a y))) := by
  have sub (p) (_ : p ∈ I) : others G x p ⊆ G :=
    (erase_subset _ _).trans (filter_subset _ _)
  have out (p) (_ : p ∈ I) : Disjoint {x} (others G x p) :=
    disjoint_singleton_left.mpr (notMem_erase _ _)
  have z := hitVar a (others G x) sub sep (singleton_subset_iff.mpr hx) out
  rw [prod_singleton] at z
  rw [← z]
  unfold risk
  apply sum_le_sum
  intro Y hY
  by_cases h : x ∉ Y ∧ x ⊆ Y.biUnion id
  · have h' (p) (hp : p ∈ I) : ¬ Disjoint Y (others G x p) := by
      obtain ⟨y,hy,k⟩ := mem_biUnion.mp (h.2 (inc hp))
      have ne : y ≠ x := by rintro rfl;exact h.1 hy
      exact not_disjoint_iff.mpr ⟨y,hy,mem_erase.mpr
        ⟨ne,mem_filter.mpr ⟨mem_powerset.mp hY hy,k⟩⟩⟩
    rw [if_pos h,if_pos ⟨disjoint_singleton_right.mpr h.1,h'⟩]
  rw [if_neg h]
  split
  · exact (code_pos ha).le
  exact le_rfl

/-- A private point or at least forty-eight points, each shared with
at most three other generators, with disjoint sets of other generators. -/
def Protected (G : Finset (Finset n)) (x : Finset n) : Prop :=
  (∃ p ∈ x, others G x p = ∅) ∨
    ∃ I ⊆ x, I.card = 48 ∧ (∀ p ∈ I, (others G x p).card ≤ 3) ∧
      ∀ p ∈ I, ∀ q ∈ I, p ≠ q → Disjoint (others G x p) (others G x q)

lemma protected_nonempty (ok : Protected G x) : x.Nonempty := by
  rcases ok with ⟨p,h,_⟩ | ⟨I,h,k,_⟩
  · exact ⟨p,h⟩
  exact (card_pos.mp (show 0 < I.card by omega)).mono h

lemma risk_bound (ok : Protected G x) (hx : x ∈ G)
    {a : Finset n → ℝ} (ha : ∀ x ∈ G, 0 < a x ∧ a x < 1)
    {t : ℝ} (lo : 0 ≤ t) (hi : t ≤ 1/2)
    (near : ∀ p ∈ x, ∀ y ∈ others G x p, a y ≤ t) :
    risk G a x ≤ (1-a x) * (1-(1-t)^3)^48 := by
  have pos := sub_nonneg.mpr (ha x hx).2.le
  rcases ok with ⟨p,hp,e⟩ | ⟨I,h,k,c,sep⟩
  · have sep : ∀ q ∈ ({p} : Finset n), ∀ r ∈ ({p} : Finset n),
        q ≠ r → Disjoint (others G x q) (others G x r) := by simp
    refine (risk_control hx ha (singleton_subset_iff.mpr hp) sep).trans ?_
    simp only [prod_singleton,e,prod_empty,sub_self,mul_zero]
    exact mul_nonneg pos (Even.pow_nonneg (by decide) _)
  refine (risk_control hx ha h sep).trans (mul_le_mul_of_nonneg_left ?_ pos)
  have e (p) (hp : p ∈ I) :
      0 ≤ 1 - (∏ y ∈ others G x p, (1 - a y)) ∧
      1 - (∏ y ∈ others G x p, (1 - a y)) ≤ 1 - (1-t)^3 := by
    have gy {y} (m : y ∈ others G x p) : y ∈ G := (mem_filter.mp (mem_erase.mp m).2).1
    have b := prod_le_prod (s:=others G x p) (f:=fun _ ↦ 1-t) (g:=fun y ↦ 1-a y)
      (fun _ _ ↦ by linarith) (fun y hy ↦ sub_le_sub_left (near p (h hp) y hy) _)
    rw [prod_const] at b
    have w := pow_le_pow_of_le_one (show 0 ≤ 1-t by linarith) (by linarith) (c p hp)
    refine ⟨sub_nonneg.mpr ?_,sub_le_sub_left (w.trans b) _⟩
    exact prod_le_one (fun _ h ↦ sub_nonneg.mpr (ha _ (gy h)).2.le)
      (fun _ h ↦ sub_le_self _ (ha _ (gy h)).1.le)
  have b := prod_le_prod (fun p hp ↦ (e p hp).1) (fun p hp ↦ (e p hp).2)
  rwa [prod_const,k] at b
end
end FranklSource
#print axioms FranklSource.lower_variable
#print axioms FranklSource.risk_bound
