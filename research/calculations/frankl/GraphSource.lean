import GraphSeven

/-!
# Independent generator selection for a linear union-closed family

Represent a row by the generators contained in it. For a random subfamily
of generators with independent selection probability a, a generator x
can be present in the resulting row without being selected. The error
probability factors because the supports of the different points of x
are disjoint after x is removed.
-/
namespace FranklSource
open Finset Real UnionClosed FranklGraph FranklLinear FranklQuartic
noncomputable section
open scoped Classical
variable {ι n : Type*} [DecidableEq ι] [DecidableEq n]
variable {G A : Finset (Finset n)} {s t u v x : Finset n} {p q : n}

def code (G : Finset ι) (b : ι → ℝ) (Y : Finset ι) :=
  ∏ x ∈ G, if x ∈ Y then b x else 1-b x

def prob (G : Finset ι) (a : ℝ) (Y : Finset ι) :=
  code G (fun _ ↦ a) Y

lemma code_pos {B Y : Finset ι} {b : ι → ℝ}
    (hb : ∀ x ∈ B, 0 < b x ∧ b x < 1) : 0 < code B b Y := by
  apply prod_pos
  intro i hi
  obtain ⟨h,k⟩ := hb i hi
  split
  · exact h
  exact sub_pos.mpr k

lemma prob_pos {B Y : Finset ι} {a : ℝ} (lo : 0 < a) (hi : a < 1) :
    0 < prob B a Y :=
  code_pos (fun _ _ ↦ ⟨lo,hi⟩)

lemma code_split {B Y : Finset ι} (b : ι → ℝ) (sub : Y ⊆ B) :
    code B b Y = (∏ x ∈ Y, b x) * ∏ x ∈ B \ Y, (1-b x) := by
  unfold code
  rw [← prod_sdiff sub,mul_comm]
  congr 1
  · exact prod_congr rfl (fun x hx ↦ if_pos hx)
  exact prod_congr rfl (fun x hx ↦ if_neg (mem_sdiff.mp hx).2)

lemma code_sum (B : Finset ι) (b : ι → ℝ) :
    ∑ Y ∈ B.powerset, code B b Y = 1 := by
  rw [sum_congr rfl (fun Y h ↦ code_split b (mem_powerset.mp h)),
    ← prod_add b (fun x ↦ 1-b x)]
  simp

lemma prob_sum (B : Finset ι) (a : ℝ) :
    ∑ Y ∈ B.powerset, prob B a Y = 1 :=
  code_sum B (fun _ ↦ a)

lemma avoid {B H : Finset ι} (a : ℝ) (sub : H ⊆ B) :
    (∑ Y ∈ B.powerset, if Disjoint Y H then prob B a Y else 0) = (1-a)^H.card := by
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
      prob B a Y = prob (B \ H) a Y * (1-a)^H.card := by
    have e (i) (hi : i ∈ H) : i ∉ Y :=
      fun m ↦ (mem_sdiff.mp (mem_powerset.mp h m)).2 hi
    unfold prob code
    rw [← prod_sdiff sub,prod_congr (s₁:=H) rfl (fun i hi ↦ if_neg (e i hi)),prod_const]
  rw [← sum_filter,eq,sum_congr rfl fac,← sum_mul,prob_sum,one_mul]

lemma selected {B : Finset ι} {x : ι} (a : ℝ) (hx : x ∈ B) :
    (∑ Y ∈ B.powerset, if x ∈ Y then prob B a Y else 0) = a := by
  have n := avoid a (singleton_subset_iff.mpr hx)
  simp only [disjoint_singleton_right,card_singleton,pow_one] at n
  have eq : (∑ Y ∈ B.powerset, if x ∉ Y then prob B a Y else 0) +
      (∑ Y ∈ B.powerset, if x ∈ Y then prob B a Y else 0) = ∑ Y ∈ B.powerset, prob B a Y := by
    rw [← sum_add_distrib]; exact sum_congr rfl (fun Y _ ↦ by by_cases h : x ∈ Y <;> simp [h])
  rw [prob_sum] at eq
  linarith

lemma avoid_hits {I : Finset n} {B H : Finset ι} (a : ℝ)
    (P : n → Finset ι) (sub : ∀ p ∈ I, P p ⊆ B)
    (sep : ∀ p ∈ I, ∀ q ∈ I, p ≠ q → Disjoint (P p) (P q))
    (s : H ⊆ B) (out : ∀ p ∈ I, Disjoint H (P p)) :
    (∑ Y ∈ B.powerset,
      if Disjoint Y H ∧ ∀ p ∈ I, ¬ Disjoint Y (P p) then prob B a Y else 0) =
        (1-a)^H.card * ∏ p ∈ I, (1-(1-a)^(P p).card) := by
  induction I using Finset.induction_on generalizing H with
  | empty => simpa using avoid a s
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
        (if Disjoint Y H ∧ ∀ q ∈ insert p I, ¬ Disjoint Y (P q) then prob B a Y else 0) =
        (if Disjoint Y H ∧ ∀ q ∈ I, ¬ Disjoint Y (P q) then prob B a Y else 0) -
        (if Disjoint Y (H ∪ P p) ∧ ∀ q ∈ I, ¬ Disjoint Y (P q) then prob B a Y else 0) := by
      by_cases t : Disjoint Y (P p)
      · simp [disjoint_union_right,t]
      simp [disjoint_union_right,t]
    rw [sum_congr rfl eq,sum_sub_distrib,h1,h2,card_union_of_disjoint (out p b),
      pow_add,prod_insert hp]
    ring

def error (G : Finset (Finset n)) (a : ℝ) (x : Finset n) :=
  (1-a) * ∏ p ∈ x, (1-(1-a)^(rank G p - 1))

lemma false_activation (lin : Linear G) (hx : x ∈ G) (a : ℝ) :
    (∑ Y ∈ G.powerset, if x ∉ Y ∧ x ⊆ Y.biUnion id then prob G a Y else 0) =
      error G a x := by
  let P := fun p ↦ (G.filter (p ∈ ·)).erase x
  have sub (p) (_ : p ∈ x) : P p ⊆ G := (erase_subset _ _).trans (filter_subset _ _)
  have sep (p) (hp : p ∈ x) (q) (hq : q ∈ x) (ne : p ≠ q) :
      Disjoint (P p) (P q) := by
    apply disjoint_left.mpr
    intro y py qy
    obtain ⟨n,e⟩ := mem_erase.mp py
    obtain ⟨gy,m⟩ := mem_filter.mp e
    exact ne (lin.eq gy hx n m hp (mem_filter.mp (mem_erase.mp qy).2).2 hq)
  have out (p) (_ : p ∈ x) : Disjoint {x} (P p) :=
    disjoint_singleton_left.mpr (notMem_erase _ _)
  have card (p) (hp : p ∈ x) : (P p).card = rank G p - 1 :=
    card_erase_of_mem (mem_filter.mpr ⟨hx,hp⟩)
  have eq (Y) (hY : Y ∈ G.powerset) :
      (x ∉ Y ∧ x ⊆ Y.biUnion id) ↔
        Disjoint Y {x} ∧ ∀ p ∈ x, ¬ Disjoint Y (P p) := by
    rw [disjoint_singleton_right]
    constructor
    · rintro ⟨n,e⟩
      refine ⟨n,fun p hp ↦ ?_⟩
      obtain ⟨y,hy,k⟩ := mem_biUnion.mp (e hp)
      have ne : y ≠ x := by rintro rfl;exact n hy
      exact not_disjoint_iff.mpr ⟨y,hy,mem_erase.mpr
        ⟨ne,mem_filter.mpr ⟨mem_powerset.mp hY hy,k⟩⟩⟩
    rintro ⟨n,e⟩
    refine ⟨n,fun p hp ↦ ?_⟩
    obtain ⟨y,hy,k⟩ := not_disjoint_iff.mp (e p hp)
    exact mem_biUnion.mpr ⟨y,hy,(mem_filter.mp (mem_erase.mp k).2).2⟩
  rw [sum_congr rfl (fun Y hY ↦ if_congr (eq Y hY) rfl rfl),
    avoid_hits a P sub sep (singleton_subset_iff.mpr hx) out,card_singleton,pow_one]
  unfold error
  exact congrArg ((1-a) * ·) (prod_congr rfl (fun p hp ↦ by rw [card p hp]))

lemma union_row (uc : IsUnionClosed A) (h0 : ∅ ∈ A) (gen : Generates A G)
    {Y : Finset (Finset n)} (sub : Y ⊆ G) : Y.biUnion id ∈ A := by
  induction Y using Finset.induction_on with
  | empty => simpa using h0
  | @insert x Y _ ih =>
    rw [biUnion_insert]
    exact uc _ (gen.1 (sub (mem_insert_self _ _))) _ (ih ((subset_insert _ _).trans sub))

def full (G : Finset (Finset n)) (s : Finset n) := G.filter (· ⊆ s)

lemma posterior_sum (uc : IsUnionClosed A) (h0 : ∅ ∈ A) (gen : Generates A G)
    (b : Finset n → ℝ) (hb : ∀ x ∈ G, 0 < b x ∧ b x < 1) :
    (∑ Y ∈ G.powerset, code (full G (Y.biUnion id)) b Y) ≤ A.card := by
  let f := fun Y : Finset (Finset n) ↦ Y.biUnion id
  have sub (s) (_hs : s ∈ A) :
      (G.powerset.filter (fun Y ↦ f Y = s)) ⊆ (full G s).powerset := by
    intro Y hY
    obtain ⟨e,k⟩ := mem_filter.mp hY
    apply mem_powerset.mpr
    intro x hx
    refine mem_filter.mpr ⟨mem_powerset.mp e hx,?_⟩
    rw [← k]
    exact fun _ hp ↦ mem_biUnion.mpr ⟨x,hx,hp⟩
  have each (s) (hs : s ∈ A) :
      (∑ Y ∈ G.powerset.filter (fun Y ↦ f Y = s), code (full G (f Y)) b Y) ≤ 1 := by
    rw [sum_congr rfl (g:=fun Y ↦ code (full G s) b Y)
      (fun Y hY ↦ by rw [(mem_filter.mp hY).2]),← code_sum (full G s) b]
    exact sum_le_sum_of_subset_of_nonneg (sub s hs)
      (fun Y _ _ ↦ (code_pos (fun x h ↦ hb x (mem_filter.mp h).1)).le)
  have maps (Y) (hY : Y ∈ G.powerset) : f Y ∈ A :=
    union_row uc h0 gen (mem_powerset.mp hY)
  have bound := sum_le_sum each
  rw [sum_fiberwise_of_maps_to maps] at bound
  simpa using bound

omit [DecidableEq ι] in
/-- A logarithmic coding inequality for positive probability masses. -/
lemma kraft (B : Finset ι) (P Q : ι → ℝ) (m : ℝ)
    (pp : ∀ x ∈ B, 0 < P x) (pq : ∀ x ∈ B, 0 < Q x)
    (sp : ∑ x ∈ B, P x = 1) (sq : ∑ x ∈ B, Q x ≤ m) (mp : 0 < m) :
    ∑ x ∈ B, P x * (log (Q x) - log (P x)) ≤ log m := by
  have each (x) (h : x ∈ B) :
      P x * (log (Q x) - log (P x)) ≤
        P x * log m + (Q x / m - P x) := by
    have a := pp x h
    have b := pq x h
    have e := log_le_sub_one_of_pos (div_pos (div_pos b mp) a)
    rw [log_div (div_pos b mp).ne' a.ne',log_div b.ne' mp.ne'] at e
    have g := mul_le_mul_of_nonneg_left e a.le
    rw [mul_sub (P x) ((Q x / m) / P x),mul_div_cancel₀ _ a.ne'] at g
    linarith
  have high := sum_le_sum each
  rw [sum_add_distrib,sum_sub_distrib,← sum_mul,← sum_div,sp,one_mul] at high
  exact high.trans (by linarith [(div_le_one mp).mpr sq])

lemma log_code (B Y : Finset ι) (b : ι → ℝ) (hb : ∀ x ∈ B, 0 < b x ∧ b x < 1) :
    log (code B b Y) = ∑ x ∈ B, if x ∈ Y then log (b x) else log (1-b x) := by
  unfold code
  rw [log_prod]
  · exact sum_congr rfl (fun x _ ↦ by split <;> rfl)
  intro x h
  split
  · exact (hb x h).1.ne'
  exact (sub_pos.mpr (hb x h).2).ne'

lemma source_entropy (G : Finset ι) {a : ℝ} (lo : 0 < a) (hi : a < 1) :
    (∑ Y ∈ G.powerset, prob G a Y * log (prob G a Y)) =
      ∑ _ ∈ G, (a * log a + (1-a) * log (1-a)) := by
  let p := prob G a
  have eq (Y) (_ : Y ∈ G.powerset) : p Y * log (p Y) =
      ∑ x ∈ G, ((if x ∈ Y then p Y else 0) * log a +
        (p Y - if x ∈ Y then p Y else 0) * log (1-a)) := by
    have he : log (p Y) = ∑ x ∈ G, if x ∈ Y then log a else log (1-a) :=
      log_code G Y (fun _ ↦ a) (fun _ _ ↦ ⟨lo,hi⟩)
    rw [he,mul_sum]
    exact sum_congr rfl (fun x _ ↦ by by_cases h : x ∈ Y <;> simp [h])
  rw [sum_congr rfl eq,sum_comm]
  refine sum_congr rfl ?_
  intro x hx
  rw [sum_add_distrib,← sum_mul,← sum_mul,sum_sub_distrib,selected a hx,prob_sum]

lemma posterior_entropy (lin : Linear G) (a : ℝ) (b : Finset n → ℝ)
    (hb : ∀ x ∈ G, 0 < b x ∧ b x < 1) :
    (∑ Y ∈ G.powerset, prob G a Y * log (code (full G (Y.biUnion id)) b Y)) =
      ∑ x ∈ G, (a * log (b x) + error G a x * log (1-b x)) := by
  let f := fun Y : Finset (Finset n) ↦ Y.biUnion id
  let P := prob G a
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
  rw [sum_add_distrib,← sum_mul,← sum_mul,selected a hx,false_activation lin hx a]

def sourceRate (a b e : ℝ) :=
  a * log b + e * log (1-b) - (a * log a + (1-a)*log (1-a))

theorem lower_source (uc : IsUnionClosed A) (h0 : ∅ ∈ A) (gen : Generates A G)
    (lin : Linear G) {a : ℝ} (lo : 0 < a) (hi : a < 1)
    (b : Finset n → ℝ) (hb : ∀ x ∈ G, 0 < b x ∧ b x < 1) :
    (∑ x ∈ G, sourceRate a (b x) (error G a x)) ≤ log A.card := by
  have mp : (0:ℝ) < A.card := by exact_mod_cast card_pos.mpr (show A.Nonempty from ⟨∅,h0⟩)
  have h := kraft G.powerset (prob G a) (fun Y ↦ code (full G (Y.biUnion id)) b Y) A.card
    (fun _ _ ↦ prob_pos lo hi)
    (fun _ _ ↦ code_pos (fun x h ↦ hb x (mem_filter.mp h).1))
    (prob_sum G a) (posterior_sum uc h0 gen b hb) mp
  simp only [mul_sub,sum_sub_distrib] at h
  rw [source_entropy G lo hi,posterior_entropy lin a b hb] at h
  simpa only [sourceRate,sum_sub_distrib] using h
end
end FranklSource
#print axioms FranklSource.lower_source
