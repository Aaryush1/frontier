import GraphOrder
import GraphEstimates

/-!
# Estimating conditional code lengths in opposite orders
-/
namespace FranklSource
open Finset Real UnionClosed FranklGraph FranklLinear FranklQuartic
noncomputable section
open scoped Classical
variable {n : Type*} [DecidableEq n]
variable {G A : Finset (Finset n)} {x y : Finset n}
variable {F : Finset n → Finset n} {lab : Finset n → ℤ}

def prediction (A : Finset (Finset n)) (F : Finset n → Finset n)
    (lab : Finset n → ℤ) (x : Finset n) (Y : Finset (Finset n)) :=
  if chance A x < 1/4 then chance A x
  else if lab (F x) < lab x ∧ F x ∉ Y then (1 - trunc (chance A (F x))/2)/2
  else 1/2

def allowance (p v : ℝ) :=
  if p < 1/4 then bits p else log 2 - v^2/8

lemma pred_earlier : Earlier G lab (prediction A F lab) := by
  intro x _ y _ le Y
  by_cases e : F x = y
  · simp [prediction,e,not_lt.mpr le]
  simp [prediction,e]

lemma pred_pos (gen : Generates A G) (pick : ∀ x ∈ G, best A G x (F x))
    (x) (hx : x ∈ G) (Y) :
    0 < prediction A F lab x Y ∧ prediction A F lab x Y < 1 := by
  have g := chance_pos gen (mem_filter.mp (pick x hx).1).1
  have h := chance_pos gen hx
  have l := trunc_pos g
  have b := trunc_bound (chance A (F x))
  unfold prediction
  split_ifs <;> constructor <;> linarith

lemma lower_mode (gen : Generates A G) (hx : x ∈ G) (small : chance A x < 1/4) :
    bitSum (prediction A F lab) G A x = A.card * bits (chance A x) := by
  have eq (s) (_ : s ∈ A) :
      log (bit (prediction A F lab) G x s) =
        log (1-chance A x) +
          if x ⊆ s then log (chance A x) - log (1-chance A x) else 0 := by
    simp only [bit,prediction,if_pos small]
    by_cases yes : x ⊆ s <;> simp [full,hx,yes]
  have ne : A.Nonempty := ⟨x,gen.1 hx⟩
  rw [bitSum,sum_congr rfl eq,sum_add_distrib,← sum_filter,sum_const,sum_const,
    nsmul_eq_mul,nsmul_eq_mul,← chance_formula ne,bits]
  ring

lemma full_cost (large : ¬ chance A x < 1/4) (late : ¬ lab (F x) < lab x) :
    bitSum (prediction A F lab) G A x = A.card * log 2 := by
  have eq (s) (_ : s ∈ A) : log (bit (prediction A F lab) G x s) = -log 2 := by
    simp only [bit,prediction,if_neg large]
    by_cases h : x ∈ full G s <;> simp [late,h]
    norm_num [log_div]
  rw [bitSum,sum_congr rfl eq,sum_const,nsmul_eq_mul,mul_neg,neg_neg]

lemma reward_at (gen : Generates A G) (pick : best A G x (F x))
    (large : ¬ chance A x < 1/4) (first : lab (F x) < lab x)
    {p : n} (px : p ∈ x) (py : p ∈ F x) (s : Finset n) :
    let v := trunc (chance A (F x))
    (if p ∉ s then discount v else 0) + (if F x ⊆ s then surcharge v else 0) -
      (if p ∈ s then surcharge v else 0) - log 2 ≤
        log (bit (prediction A F lab) G x s) := by
  have gy := (mem_filter.mp pick.1).1
  have lo := trunc_pos (chance_pos gen gy)
  have hi := trunc_bound (chance A (F x))
  let v := trunc (chance A (F x))
  obtain ⟨d,c,ad,ac,_⟩ := adjustment_rules lo hi
  have n : log ((1:ℝ)/2) = -log 2 := by simp
  have u : log ((1-v/2)/2) = log (1-v/2) - log 2 :=
    log_div (show 1-v/2 ≠ 0 by unfold v;linarith) (by norm_num)
  have w : log (1-(1-v/2)/2) = log (1+v/2) - log 2 := by
    rw [show 1-(1-v/2)/2=(1+v/2)/2 by ring,
      log_div (by unfold v;linarith) (by norm_num)]
  have e : (F x ∈ full G s) ↔ F x ⊆ s := by simp [full,gy]
  dsimp only
  by_cases ys : F x ⊆ s
  · have ps := ys py
    have a : (1:ℝ)-1/2=1/2 := by norm_num
    simp only [bit,prediction,if_neg large,e,ys,not_true_eq_false,and_false,
      if_false,ps,if_true,zero_add,sub_self,zero_sub,a,ite_self,n,le_refl]
  by_cases ps : p ∈ s
  · simp only [bit,prediction,if_neg large,e,ys,not_false_eq_true,first,and_self,
      if_true,ps,not_true_eq_false,if_false,zero_add,zero_sub]
    split
    · rw [u]
      exact sub_le_sub_right ac _
    rw [w]
    linarith
  have m : x ∉ full G s := fun h ↦ ps ((mem_filter.mp h).2 px)
  simp only [bit,prediction,if_neg large,e,ys,not_false_eq_true,first,and_self,
    if_true,ps,if_false,m,add_zero,sub_zero]
  rw [w]
  exact sub_le_sub_right ad _

lemma conditioned_cost (gen : Generates A G) (rare : Rare A) (pick : best A G x (F x))
    (large : ¬ chance A x < 1/4) (first : lab (F x) < lab x) :
    bitSum (prediction A F lab) G A x ≤
      A.card * (log 2 - (trunc (chance A (F x)))^2/4) := by
  obtain ⟨gy,_,e⟩ := mem_filter.mp pick.1
  obtain ⟨p,px,py⟩ := not_disjoint_iff.mp e
  let v := trunc (chance A (F x))
  have h := sum_le_sum (s:=A) (fun s _ ↦ reward_at gen pick large first px py s)
  rw [sum_sub_distrib,sum_sub_distrib,sum_add_distrib,← sum_filter,← sum_filter,
    ← sum_filter,sum_const,sum_const,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,
    nsmul_eq_mul,nsmul_eq_mul] at h
  have ne : A.Nonempty := ⟨F x,gen.1 gy⟩
  have mp : (0:ℝ) ≤ A.card := Nat.cast_nonneg _
  have high : (2:ℝ) * (A.filter (p ∈ ·)).card ≤ A.card := by exact_mod_cast (rare p).le
  have count : ((A.filter (p ∈ ·)).card:ℝ) + (A.filter (p ∉ ·)).card = A.card := by
    exact_mod_cast card_filter_add_card_filter_not (s:=A) (p ∈ ·)
  have low : (A.card:ℝ)/2 ≤ (A.filter (p ∉ ·)).card := by linarith only [count,high]
  have y : (A.card:ℝ) * v ≤ ((A.filter (F x ⊆ ·)).card:ℝ) := by
    rw [← chance_formula ne,mul_comm]
    exact mul_le_mul_of_nonneg_right (min_le_right _ _) mp
  obtain ⟨d,c,_,_,adj⟩ := adjustment_rules (trunc_pos (chance_pos gen gy))
    (trunc_bound (chance A (F x)))
  have l := mul_le_mul_of_nonneg_right low d
  have r := mul_le_mul_of_nonneg_right high c
  have k := mul_le_mul_of_nonneg_right y c
  have g := mul_le_mul_of_nonneg_left adj mp
  unfold v at k
  unfold bitSum
  linarith only [h,l,r,k,g]

lemma paired_cost (gen : Generates A G) (rare : Rare A) (hx : x ∈ G)
    (pick : best A G x (F x)) (ne : lab x ≠ lab (F x)) :
    bitSum (prediction A F lab) G A x + bitSum (prediction A F (-lab)) G A x ≤
      2 * A.card * allowance (chance A x) (trunc (chance A (F x))) := by
  rw [allowance]
  split
  · next sm =>
      rw [lower_mode gen hx sm,lower_mode gen hx sm]
      linarith
  next big =>
    by_cases lt : lab (F x) < lab x
    · have later : ¬ (-lab) (F x) < (-lab) x := by simp;omega
      have a := conditioned_cost gen rare pick big lt
      rw [full_cost big later]
      linarith only [a]
    have early : (-lab) (F x) < (-lab) x := by simp;omega
    have a := conditioned_cost gen rare pick big early
    rw [full_cost big lt]
    linarith only [a]

theorem upper_variable (gen : Generates A G) (rare : Rare A) (ne : A.Nonempty)
    (pick : ∀ x ∈ G, best A G x (F x)) :
    log A.card ≤ ∑ x ∈ G, allowance (chance A x) (trunc (chance A (F x))) := by
  obtain ⟨lab,inj⟩ := labels G
  have each (x) (hx : x ∈ G) : lab x ≠ lab (F x) := by
    obtain ⟨gy,k,_⟩ := mem_filter.mp (pick x hx).1
    exact fun e ↦ k (inj _ gy _ hx e.symm)
  have a := prior_bound gen lab (prediction A F lab) pred_earlier (pred_pos gen pick)
  have b := prior_bound gen (-lab) (prediction A F (-lab)) pred_earlier (pred_pos gen pick)
  have c := sum_le_sum (s:=G) (fun x hx ↦ paired_cost gen rare hx (pick x hx) (each x hx))
  rw [sum_add_distrib,← mul_sum] at c
  have pos : 0 < (2:ℝ) * A.card := mul_pos (by norm_num) (Nat.cast_pos.mpr (card_pos.mpr ne))
  apply (mul_le_mul_iff_right₀ pos).mp
  unfold massLog at a b
  linarith only [a,b,c]

def auxiliary (A : Finset (Finset n)) (F : Finset n → Finset n) (x : Finset n) :=
  if chance A x < 1/4 then 7/4 * amount A x else 1-(trunc (chance A (F x)))^2/16

lemma amount_ok (gen : Generates A G) (x) (hx : x ∈ G) :
    0 < amount A x ∧ amount A x < 1 :=
  ⟨(amount_range gen hx).1,lt_of_le_of_lt (amount_range gen hx).2 (by norm_num)⟩

lemma auxiliary_ok (gen : Generates A G) (pick : ∀ x ∈ G, best A G x (F x))
    (x) (hx : x ∈ G) : 0 < auxiliary A F x ∧ auxiliary A F x < 1 := by
  obtain ⟨lo,hi⟩ := amount_range gen hx
  have gy := (mem_filter.mp (pick x hx).1).1
  have t := trunc_pos (chance_pos gen gy)
  have b := trunc_bound (chance A (F x))
  unfold auxiliary
  split
  · constructor <;> linarith
  constructor <;> nlinarith

lemma source_gain (gen : Generates A G) (hx : x ∈ G)
    (pick : best A G x (F x)) (ok : Protected G x) :
    allowance (chance A x) (trunc (chance A (F x))) <
      sourceRate (amount A x) (auxiliary A F x) (risk G (amount A) x) := by
  have gy := (mem_filter.mp pick.1).1
  obtain ⟨lo,hi⟩ := amount_range gen hx
  obtain ⟨tp,tb⟩ := amount_range gen gy
  have h := risk_bound ok hx (amount_ok gen) tp.le tb (fun _ hp _ hy ↦ amount_le pick hp hy)
  rw [allowance,auxiliary]
  split
  · next small =>
      have e : (amount A x)^2 = chance A x := by
        rw [amount_sq gen hx,trunc,min_eq_right small.le]
      simpa only [e] using rare_source lo hi (small_risk lo tp.le tb h)
  next large =>
    have a : amount A x = 1/2 := by
      have e := amount_sq gen hx
      rw [trunc,min_eq_left (le_of_not_gt large)] at e
      nlinarith
    rw [a] at h ⊢
    have e := fine_risk tp.le tb h
    rw [amount_sq gen gy] at e
    exact likely_source (trunc_pos (chance_pos gen gy)) (trunc_bound _) e

/-- A local condition on generators giving the exact half-frequency
bound. Sizes and intersections need not be uniform. -/
theorem protected_half [Nonempty n] (ha : A ≠ {∅}) (uc : IsUnionClosed A)
    (gen : Generates A G) (ok : ∀ x ∈ G, Protected G x) :
    ∃ i : n, (1 / 2 : ℚ) * #A ≤ #{x ∈ A | i ∈ x} := by
  by_cases gn : G.Nonempty
  · by_contra! bad
    let B := insert (∅ : Finset n) A
    have zero : ∅ ∈ B := mem_insert_self _ _
    have closed : IsUnionClosed B := by
      intro s hs t ht
      rcases mem_insert.mp hs with eq|h
      · subst s
        simpa using ht
      rcases mem_insert.mp ht with eq|k
      · subst t
        simpa using hs
      exact mem_insert_of_mem (uc _ h _ k)
    have gen' : Generates B G := by
      refine ⟨gen.1.trans (subset_insert _ _),?_⟩
      intro s hs p hp
      rcases mem_insert.mp hs with eq|h
      · subst s
        simp at hp
      exact gen.2 s h p hp
    have rare : Rare B := by
      intro i
      have h : 2*((A.filter (i ∈ ·)).card:ℚ) < A.card := by linarith [bad i]
      have z : 2*(A.filter (i ∈ ·)).card < A.card := by exact_mod_cast h
      have e : B.filter (i ∈ ·) = A.filter (i ∈ ·) := by simp [B,filter_insert]
      rw [e]
      exact lt_of_lt_of_le z (card_le_card (subset_insert _ _))
    obtain ⟨F,pick⟩ := choose_best gen' closed rare ok
    have lo := lower_variable closed zero gen' (amount B) (auxiliary B F)
      (amount_ok gen') (auxiliary_ok gen' pick)
    have hi := upper_variable gen' rare ⟨∅,zero⟩ pick
    have gap := sum_lt_sum_of_nonempty gn (fun x hx ↦ source_gain gen' hx (pick x hx) (ok x hx))
    exact not_lt_of_ge (lo.trans hi) gap
  exact rank_two_half ha uc gen (fun p ↦ by
    rw [not_nonempty_iff_eq_empty.mp gn]
    simp)

lemma protected_large (lin : Linear G) (hx : x ∈ G) (size : 48 ≤ x.card)
    (cap : ∀ p, rank G p ≤ 4) : Protected G x := by
  obtain ⟨I,h,k⟩ := exists_subset_card_eq size
  refine Or.inr ⟨I,h,k,?_,?_⟩
  · intro p hp
    rw [others,card_erase_of_mem (mem_filter.mpr ⟨hx,h hp⟩)]
    have := cap p
    unfold rank at this
    omega
  intro p hp q hq ne
  apply disjoint_left.mpr
  intro y py qy
  obtain ⟨n,e⟩ := mem_erase.mp py
  obtain ⟨gy,m⟩ := mem_filter.mp e
  exact ne (lin.eq gy hx n m (h hp) (mem_filter.mp (mem_erase.mp qy).2).2 (h hq))

/-- Arbitrary linear generator sizes at least 48, and point multiplicity
at most four, imply the exact Frankl conclusion. -/
theorem large_linear_four_half [Nonempty n] (ha : A ≠ {∅}) (uc : IsUnionClosed A)
    (gen : Generates A G) (lin : Linear G) (size : ∀ x ∈ G, 48 ≤ x.card)
    (cap : ∀ p, rank G p ≤ 4) :
    ∃ i : n, (1 / 2 : ℚ) * #A ≤ #{x ∈ A | i ∈ x} :=
  protected_half ha uc gen (fun x hx ↦ protected_large lin hx (size x hx) cap)
end
end FranklSource
#print axioms FranklSource.protected_half
#print axioms FranklSource.large_linear_four_half
