import FranklSeven

/-!
# Frankl's conjecture for at most eight maximal columns

The main result is `FranklEight.maximal_eight`. The proof builds on
the companion independent-union entropy and projection estimates.
It introduces positive kernels from products of incidence differences
on disjoint coordinate pairs. Three integer tables combine these
kernels with rank-dependent prices, incidence constraints, diagonal
charges, and one-dimensional supporting lines. Each table is checked
in the kernel using `decide +kernel`; numerical optimization is not a
dependency of the proof.

See README.md for the proof, attribution, and replay instructions.
-/

/-
# Positive kernels for ordered pairs of subsets

Take a fixed number of disjoint pairs of coordinates. Multiply the
incidence differences in those pairs, then form a Gram matrix. Summing
over all choices is computable from the four overlap counts.
-/

namespace FranklEight
open Finset

def pulse : ℕ → ℕ → ℕ → ℕ → ℕ → ℤ
  | 0, _, _, _, _ => 1
  | d+1, a, b, c, e =>
      a * (e : ℤ) * pulse d (a-1) b c (e-1) - b * (c : ℤ) * pulse d a (b-1) (c-1) e

noncomputable section
variable {α : Type*} [DecidableEq α] {J s t : Finset α}

def quad (d : ℕ) (J s t : Finset α) : ℝ :=
  pulse d #(J.filter fun i => i ∈ s ∧ i ∈ t) #(J.filter fun i => i ∈ s ∧ i ∉ t)
    #(J.filter fun i => i ∉ s ∧ i ∈ t) #(J.filter fun i => i ∉ s ∧ i ∉ t)

def diff (x y : α) (s : Finset α) : ℝ :=
  (if x ∈ s then 1 else 0) - (if y ∈ s then 1 else 0)

lemma count_erase (J : Finset α) {x y : α} (hx : x ∈ J) (hy : y ∈ J)
    (hne : x ≠ y) (p : α → Prop) [DecidablePred p] :
    #(((J.erase x).erase y).filter p) =
      (#(J.filter p) - (if p x then 1 else 0)) - (if p y then 1 else 0) := by
  have he (A : Finset α) (z : α) : (A.erase z).filter p = (A.filter p).erase z := by
    ext i
    simp only [mem_filter,mem_erase,and_assoc]
  rw [he,he]
  have ha : #((J.filter p).erase x) = #(J.filter p) - if p x then 1 else 0 := by
    by_cases h : p x
    · rw [if_pos h,card_erase_of_mem (mem_filter.mpr ⟨hx,h⟩)]
    rw [if_neg h,erase_eq_of_notMem (by simp [h]),Nat.sub_zero]
  rw [← ha]
  by_cases h : p y
  · rw [if_pos h,card_erase_of_mem (mem_erase.mpr ⟨hne.symm,mem_filter.mpr ⟨hy,h⟩⟩)]
  rw [if_neg h,erase_eq_of_notMem (by simp [h]),Nat.sub_zero]

def both (J s t : Finset α) := J.filter fun i => i ∈ s ∧ i ∈ t
def left (J s t : Finset α) := J.filter fun i => i ∈ s ∧ i ∉ t
def right (J s t : Finset α) := J.filter fun i => i ∉ s ∧ i ∈ t
def neither (J s t : Finset α) := J.filter fun i => i ∉ s ∧ i ∉ t

def upTerm (d : ℕ) (J s t : Finset α) : ℝ :=
  pulse d (#(both J s t)-1) #(left J s t) #(right J s t) (#(neither J s t)-1)

def downTerm (d : ℕ) (J s t : Finset α) : ℝ :=
  pulse d #(both J s t) (#(left J s t)-1) (#(right J s t)-1) #(neither J s t)

def rect (A B : Finset α) (z : ℝ) (x y : α) :=
  if x ∈ A then (if y ∈ B then z else 0) else 0

lemma point_step (d : ℕ) (J s t : Finset α) {x y : α} (hx : x ∈ J) (hy : y ∈ J) :
    diff x y s * diff x y t * quad d ((J.erase x).erase y) s t =
      rect (both J s t) (neither J s t) (upTerm d J s t) x y +
      rect (neither J s t) (both J s t) (upTerm d J s t) x y -
      rect (left J s t) (right J s t) (downTerm d J s t) x y -
      rect (right J s t) (left J s t) (downTerm d J s t) x y := by
  by_cases hxs : x ∈ s <;> by_cases hys : y ∈ s <;>
    by_cases hxt : x ∈ t <;> by_cases hyt : y ∈ t <;>
    simp [diff,rect,both,left,right,neither,hx,hy,hxs,hys,hxt,hyt]
  all_goals
    have hn : x ≠ y := by grind
    simp [quad,upTerm,downTerm,both,left,right,neither,
      count_erase J hx hy hn,hxs,hys,hxt,hyt]

lemma rect_sum {A B : Finset α} (ha : A ⊆ J) (hb : B ⊆ J) (z : ℝ) :
    (∑ x ∈ J, ∑ y ∈ J, rect A B z x y) = #A * (#B * z) := by
  have he (A : Finset α) (ha : A ⊆ J) : J.filter (· ∈ A) = A := by
    ext i
    exact mem_filter.trans ⟨fun h => h.2,fun h => ⟨ha h,h⟩⟩
  have hi (x : α) : (∑ y ∈ J, rect A B z x y) = if x ∈ A then #B * z else 0 := by
    by_cases hx : x ∈ A
    · simp only [rect,if_pos hx,← sum_filter,he B hb,sum_const,nsmul_eq_mul]
    simp [rect,hx]
  simp only [hi,← sum_filter,he A ha,sum_const,nsmul_eq_mul]

lemma quad_step (d : ℕ) (J s t : Finset α) :
    (∑ x ∈ J, ∑ y ∈ J, diff x y s * diff x y t * quad d ((J.erase x).erase y) s t) =
      2 * quad (d+1) J s t := by
  have a : both J s t ⊆ J := filter_subset _ _
  have b : left J s t ⊆ J := filter_subset _ _
  have c : right J s t ⊆ J := filter_subset _ _
  have e : neither J s t ⊆ J := filter_subset _ _
  trans ∑ x ∈ J, ∑ y ∈ J, (rect (both J s t) (neither J s t) (upTerm d J s t) x y +
      rect (neither J s t) (both J s t) (upTerm d J s t) x y -
      rect (left J s t) (right J s t) (downTerm d J s t) x y -
      rect (right J s t) (left J s t) (downTerm d J s t) x y)
  · exact sum_congr rfl (fun _ hx => sum_congr rfl (fun _ hy => point_step d J s t hx hy))
  simp only [sum_sub_distrib,sum_add_distrib]
  rw [rect_sum a e,rect_sum e a,rect_sum b c,rect_sum c b]
  unfold quad upTerm downTerm both left right neither
  rw [pulse]
  push_cast
  ring

/-- The quadratic form is positive for arbitrary signed real coefficients. -/
theorem quad_pos (d : ℕ) (J : Finset α) (S : Finset (Finset α)) (w : Finset α → ℝ) :
    0 ≤ ∑ s ∈ S, ∑ t ∈ S, w s * w t * quad d J s t := by
  induction d generalizing J w with
  | zero =>
    simp only [quad,pulse,Int.cast_one,mul_one,← mul_sum,← sum_mul]
    exact mul_self_nonneg _
  | succ d ih =>
    apply nonneg_of_mul_nonneg_right _ (by norm_num : (0 : ℝ) < 2)
    trans ∑ x ∈ J, ∑ y ∈ J, ∑ s ∈ S, ∑ t ∈ S,
      (w s * diff x y s) * (w t * diff x y t) * quad d ((J.erase x).erase y) s t
    · exact sum_nonneg (fun x _ => sum_nonneg (fun y _ => ih _ (fun s => w s * diff x y s)))
    apply le_of_eq
    rw [mul_sum]
    simp_rw [sum_comm (s := J) (t := S)]
    apply sum_congr rfl
    intro s _
    rw [mul_sum]
    apply sum_congr rfl
    intro t _
    rw [mul_left_comm,← quad_step,mul_sum]
    simp only [mul_sum]
    exact sum_congr rfl (fun _ _ => sum_congr rfl (fun _ _ => by ring))

end
end FranklEight
#print axioms FranklEight.quad_pos

/-
# Evaluating and combining the subset kernels
-/

namespace FranklEight
open Finset

def overlap (d n j k u : ℕ) := pulse d u (j-u) (k-u) (n - (j+k-u))

structure Block where
  degree : ℕ
  vector : ℕ → ℤ

def kernel : List Block → ℕ → ℕ → ℕ → ℕ → ℤ
  | [], _, _, _, _ => 0
  | w::l, n, j, k, u => w.vector j * w.vector k * overlap w.degree n j k u + kernel l n j k u

noncomputable section
open FranklSeven
variable {α : Type*} [DecidableEq α] {J s t : Finset α}

lemma quad_count (d : ℕ) (hs : s ⊆ J) (ht : t ⊆ J) :
    quad d J s t = overlap d #J #s #t #(s ∩ t) := by
  have ha : J.filter (fun i => i ∈ s ∧ i ∈ t) = s ∩ t := by
    ext i
    exact mem_filter.trans ⟨fun h => mem_inter.mpr h.2,fun h => ⟨hs (mem_inter.mp h).1,mem_inter.mp h⟩⟩
  have hb : J.filter (fun i => i ∈ s ∧ i ∉ t) = s \ (s ∩ t) := by
    ext i
    simp only [mem_filter,mem_sdiff,mem_inter]
    grind
  have hc : J.filter (fun i => i ∉ s ∧ i ∈ t) = t \ (s ∩ t) := by
    ext i
    simp only [mem_filter,mem_sdiff,mem_inter]
    grind
  have he : J.filter (fun i => i ∉ s ∧ i ∉ t) = J \ (s ∪ t) := by
    ext i
    simp [not_or]
  have hu : #(s ∪ t) = #s + #t - #(s ∩ t) := by
    have := card_union_add_card_inter s t
    omega
  rw [quad,ha,hb,hc,he,card_sdiff_of_subset inter_subset_left,card_sdiff_of_subset inter_subset_right,
    card_sdiff_of_subset (union_subset hs ht),hu]
  rfl

theorem kernel_pos (l : List Block) (J : Finset α) (S : Finset (Finset α))
    (sub : ∀ s ∈ S, s ⊆ J) (p : Finset α → ℝ) :
    0 ≤ pairs S p (fun s t => (kernel l #J #s #t #(s ∩ t) : ℝ)) := by
  induction l with
  | nil => simp [kernel,pairs,avg]
  | cons w l ih =>
    simp only [kernel,Int.cast_add,pairs_add]
    refine add_nonneg ((quad_pos w.degree J S (fun s => p s * w.vector #s)).trans_eq ?_) ih
    unfold pairs avg
    simp only [mul_sum]
    apply sum_congr rfl
    intro s hs
    apply sum_congr rfl
    intro t ht
    rw [quad_count _ (sub _ hs) (sub _ ht)]
    push_cast
    ring

lemma overlap_bounds {s t : Finset α} (hs : s ⊆ J) (ht : t ⊆ J) :
    #(s ∩ t) ≤ #s ∧ #(s ∩ t) ≤ #t ∧ #s + #t - #(s ∩ t) ≤ #J := by
  have h := card_le_card (union_subset hs ht)
  have := card_union_add_card_inter s t
  exact ⟨card_le_card inter_subset_left,card_le_card inter_subset_right,by omega⟩

lemma diagonal_iff (s t : Finset α) : (#s = #t ∧ #(s ∩ t) = #s) ↔ s = t := by
  constructor
  · intro h
    have h1 := eq_of_subset_of_card_le (inter_subset_left : s ∩ t ⊆ s) h.2.ge
    have h2 := eq_of_subset_of_card_le (inter_subset_right : s ∩ t ⊆ t) (by omega)
    exact h1.symm.trans h2
  rintro rfl
  simp

end
end FranklEight
#print axioms FranklEight.kernel_pos

/-
# An integer certificate for the pair inequality

All inequalities here are strict integer comparisons on at most
three indices. They are verified by reduction in the Lean kernel.
-/

namespace FranklEight
open Finset

def precision : ℤ := 10000000000000000

structure Table where
  base : ℤ
  diagonal : ℤ
  slope : ℕ → ℤ
  logPrice : ℕ → ℤ
  inside : ℕ → ℤ
  outside : ℕ → ℤ
  blocks : List Block

def Table.multiplier (T : Table) (j k u : ℕ) : ℤ :=
  T.inside j * (2*(u : ℤ)-j) + T.outside j * (2*(k : ℤ)-2*u-8+j)

def Table.margin (T : Table) (j k u : ℕ) : ℤ :=
  4 * (T.base + T.logPrice (j+k-u) +
    (if j = k ∧ u = j then T.diagonal else 0) - kernel T.blocks 8 j k u)
  + 2 * (T.slope j + T.slope k) + T.multiplier j k u + T.multiplier k j u

def Table.line (T : Table) (j k : ℕ) : Bool :=
  (List.range 9).all fun u =>
    decide ((u ≤ j ∧ u ≤ k ∧ j+k-u ≤ 8) → 0 < T.margin j k u)

def Table.row (T : Table) (j : ℕ) : Bool :=
  (List.range 6).all fun k => T.line j (k+3)

def Table.good (T : Table) : Bool :=
  (List.range 6).all fun j =>
    decide (0 ≤ T.inside (j+3) ∧ 0 ≤ T.outside (j+3)) && T.row (j+3)

noncomputable section
open FranklSeven

def scale (x : ℤ) : ℝ := (x : ℝ) / precision

lemma scale_pos {x : ℤ} (h : 0 < x) : 0 < scale x :=
  div_pos (Int.cast_pos.mpr h) (by norm_num [precision])

lemma scale_nn {x : ℤ} (h : 0 ≤ x) : 0 ≤ scale x :=
  div_nonneg (by exact_mod_cast h) (by norm_num [precision])

lemma Table.good_row {T : Table} (h : T.good = true) {j : ℕ} (lo : 3 ≤ j) (hi : j ≤ 8) :
    (0 ≤ scale (T.inside j) ∧ 0 ≤ scale (T.outside j)) ∧ T.row j = true := by
  have h' := List.all_eq_true.mp h (j-3) (List.mem_range.mpr (by omega))
  rw [Nat.sub_add_cancel lo,Bool.and_eq_true,decide_eq_true_eq] at h'
  exact ⟨⟨scale_nn h'.1.1,scale_nn h'.1.2⟩,h'.2⟩

lemma Table.good_cell {T : Table} (h : T.good = true) {j k u : ℕ}
    (jlo : 3 ≤ j) (jhi : j ≤ 8) (klo : 3 ≤ k) (khi : k ≤ 8)
    (hu : u ≤ j ∧ u ≤ k ∧ j+k-u ≤ 8) : 0 < T.margin j k u := by
  have hk := List.all_eq_true.mp (Table.good_row h jlo jhi).2 (k-3) (List.mem_range.mpr (by omega))
  rw [Nat.sub_add_cancel klo] at hk
  have hx := List.all_eq_true.mp hk u (List.mem_range.mpr (by omega))
  exact of_decide_eq_true hx hu

variable {α : Type*} [DecidableEq α] {J s t : Finset α}

def tax (T : Table) (s t : Finset α) :=
  scale (T.inside #s) * ((#(s ∩ t) : ℝ) - #s/2) +
  scale (T.outside #s) * ((#t : ℝ) - #(s ∩ t) - (8-#s)/2)

lemma Table.scaled_tax (T : Table) (s t : Finset α) :
    scale (T.multiplier #s #t #(s ∩ t)) = 2 * tax T s t := by
  unfold multiplier tax scale
  push_cast
  ring

theorem Table.step {T : Table} (h : T.good = true) (hj : #J = 8)
    (hs : s ⊆ J) (ht : t ⊆ J) (ps : 3 ≤ #s) (pt : 3 ≤ #t) :
    scale (kernel T.blocks #J #s #t #(s ∩ t)) <
      scale T.base + scale (T.logPrice #(s ∪ t)) + (if s = t then scale T.diagonal else 0) +
      ((scale (T.slope #s) + scale (T.slope #t)) + (tax T s t + tax T t s)) / 2 := by
  have hu : #(s ∪ t) = #s + #t - #(s ∩ t) := by
    have := card_union_add_card_inter s t
    omega
  have hcond := overlap_bounds hs ht
  rw [hj] at hcond
  have hcell := scale_pos (Table.good_cell h ps ((card_le_card hs).trans_eq hj)
    pt ((card_le_card ht).trans_eq hj) hcond)
  have h1 := T.scaled_tax s t
  have h2 := T.scaled_tax t s
  rw [inter_comm t s] at h2
  simp only [margin,diagonal_iff s t] at hcell
  rw [hu,hj]
  unfold scale at h1 h2 hcell ⊢
  push_cast at hcell
  norm_num [precision] at hcell h1 h2 ⊢
  split_ifs at hcell ⊢ <;> linarith only [hcell,h1,h2]

end
end FranklEight
#print axioms FranklEight.Table.step

/-
# The uniform half bound pays for the signed incidence terms
-/

noncomputable section
namespace FranklEight
open Finset Real FranklSeven FranklDimension

variable {ι : Type*} {S : Finset ι} {p : ι → ℝ}

lemma pair_strict (hne : S.Nonempty) (hp : ∀ i ∈ S, 0 < p i) {f g : ι → ι → ℝ}
    (hlt : ∀ s ∈ S, ∀ t ∈ S, f s t < g s t) : pairs S p f < pairs S p g :=
  sum_lt_sum_of_nonempty hne (fun s hs => mul_lt_mul_of_pos_left
    (sum_lt_sum_of_nonempty hne (fun t ht => mul_lt_mul_of_pos_left (hlt s hs t ht) (hp t ht)))
    (hp s hs))

lemma pairs_half (S : Finset ι) (p : ι → ℝ) (f : ι → ι → ℝ) :
    pairs S p (fun s t => f s t / 2) = pairs S p f / 2 := by
  simp only [pairs,avg,← mul_div_assoc,← sum_div]

lemma pair_left (hs : ∑ t ∈ S, p t = 1) (f : ι → ℝ) :
    pairs S p (fun s _ => f s) = avg S p f := by
  simp only [pairs,avg_const hs]

lemma pair_right (hs : ∑ t ∈ S, p t = 1) (f : ι → ℝ) :
    pairs S p (fun _ t => f t) = avg S p f := avg_const hs _

lemma pair_diag [DecidableEq ι] (S : Finset ι) (p f : ι → ℝ) :
    pairs S p (fun s t => if s = t then f s else 0) = ∑ s ∈ S, (p s)^2 * f s := by
  apply sum_congr rfl
  intro s hs
  simp only [avg,mul_ite,mul_zero,sum_ite_eq,if_pos hs]
  ring

variable {α : Type*} [DecidableEq α] {J R s : Finset α} {F : Finset (Finset α)}

lemma inter_mean (hne : F.Nonempty) (half : Half F J) (hr : R ⊆ J) :
    avg (traceSet F J) (prob F J) (fun t => (#(R ∩ t) : ℝ)) ≤ #R / 2 := by
  have he (t : Finset α) (_ : t ∈ traceSet F J) :
      (#(R ∩ t) : ℝ) = ∑ j : R, bit J t ⟨j,hr j.2⟩ := by
    trans ∑ j : R, bit R (R ∩ t) j
    · exact bit_sum inter_subset_left
    exact sum_congr rfl (fun j _ => by simp [bit,j.2])
  rw [avg_congr he,avg_sum]
  apply (sum_le_sum (fun (j : R) _ => prob_feature hne half ⟨j,hr j.2⟩)).trans
  rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_coe]
  exact le_of_eq (by ring)

lemma tax_mean {T : Table} (hg : T.good = true) (hne : F.Nonempty) (half : Half F J)
    (hj : #J = 8) (hs : s ⊆ J) (lo : 3 ≤ #s) :
    avg (traceSet F J) (prob F J) (tax T s) ≤ 0 := by
  have hh := (Table.good_row hg lo ((card_le_card hs).trans_eq hj)).1
  have he (t : Finset α) (ht : t ∈ traceSet F J) :
      (#((J \ s) ∩ t) : ℝ) = #t - (#(s ∩ t) : ℝ) := by
    have he : (J \ s) ∩ t = t \ (s ∩ t) := by
      have ht' := trace_subset ht
      ext i
      simp only [mem_sdiff,mem_inter]
      grind
    rw [he,card_sdiff_of_subset inter_subset_right,Nat.cast_sub (card_le_card inter_subset_right)]
  have ho := inter_mean hne half (sdiff_subset : J \ s ⊆ J)
  rw [avg_congr he,avg_sub,card_sdiff_of_subset hs,Nat.cast_sub (card_le_card hs),hj] at ho
  norm_num only [Nat.cast_ofNat] at ho
  have hi := inter_mean hne half hs
  unfold tax
  simp only [avg_add,avg_mul,avg_sub,avg_const (prob_sum hne J)]
  exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos hh.1 (sub_nonpos.mpr hi))
    (mul_nonpos_of_nonneg_of_nonpos hh.2 (sub_nonpos.mpr ho))

lemma kernel_scaled (l : List Block) (J : Finset α) (S : Finset (Finset α))
    (sub : ∀ s ∈ S, s ⊆ J) (p : Finset α → ℝ) :
    0 ≤ pairs S p (fun s t => scale (kernel l #J #s #t #(s ∩ t))) := by
  let f := fun s t : Finset α => (kernel l #J #s #t #(s ∩ t) : ℝ)
  have h : 0 ≤ pairs S p f / precision :=
    div_nonneg (kernel_pos l J S sub p) (by norm_num [precision])
  simpa only [pairs,avg,f,scale,← mul_div_assoc,← sum_div] using h

/-- The strict numerical certificate holds on average for every trace law
satisfying the rank and frequency restrictions. -/
theorem averaged {T : Table} (hg : T.good = true) (hne : F.Nonempty) (half : Half F J)
    (hj : #J = 8) (lo : ∀ s ∈ traceSet F J, 3 ≤ #s) :
    0 < scale T.base +
      pairs (traceSet F J) (prob F J) (fun s t => scale (T.logPrice #(s ∪ t))) +
      (∑ s ∈ traceSet F J, (prob F J s)^2 * scale T.diagonal) +
      avg (traceSet F J) (prob F J) (fun s => scale (T.slope #s)) := by
  let S := traceSet F J
  let p := prob F J
  have hs : ∑ s ∈ S, p s = 1 := prob_sum hne J
  have ht : pairs S p (tax T) ≤ 0 := by
    exact sum_nonpos (fun s h => mul_nonpos_of_nonneg_of_nonpos (prob_nn _ _ _)
      (tax_mean hg hne half hj (trace_subset h) (lo s h)))
  have hp : ∀ s ∈ S, 0 < p s := fun _ h => prob_pos hne h
  have hb := (kernel_scaled T.blocks J S (fun _ h => trace_subset h) p).trans_lt
    (pair_strict (trace_nonempty hne J) hp (fun s h t h' =>
      Table.step hg hj (trace_subset h) (trace_subset h') (lo s h) (lo t h')))
  rw [pairs_add,pairs_add,pairs_add,pairs_const hs,pair_diag,pairs_half,pairs_add,
    pairs_add,pair_left hs,pair_right hs,pairs_add,pairs_flip _ _ (tax T)] at hb
  dsimp only [S,p] at ht hb
  linarith only [ht,hb]

end FranklEight
#print axioms FranklEight.averaged
end

/-
# Pricing the union with complete diagonal recovery

These estimates generalize FranklSeven.upper to arbitrary positive
rank prices. Keep the full log fiber size as a bonus on the diagonal.
-/

noncomputable section
namespace FranklEight
open Finset Real goldenRatio FranklSeven FranklPrice.Labelled FranklDimension UnionClosed

variable {α : Type*} [DecidableEq α] {F : Finset (Finset α)} {J s t : Finset α}

def mark (a : ℕ → ℝ) (F : Finset (Finset α)) (J t : Finset α) :=
  max 1 (#(fiber F J t) : ℝ) * a #t

lemma mark_pos {a : ℕ → ℝ} (ha : ∀ j, 0 < a j) (F : Finset (Finset α)) (J t : Finset α) : 0 < mark a F J t :=
  mul_pos (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) (ha _)

lemma mark_value (a : ℕ → ℝ) (ht : t ∈ traceSet F J) :
    mark a F J t = (#(fiber F J t) : ℝ) * a #t := by
  have h : (1 : ℝ) ≤ #(fiber F J t) := by
    exact_mod_cast card_pos.mpr (fiber_nonempty ht)
  rw [mark,max_eq_right h]

lemma log_mark {a : ℕ → ℝ} (ha : ∀ j, 0 < a j) (ht : t ∈ traceSet F J) :
    log (mark a F J t) = logSize F J t + log (a #t) := by
  have h : (0 : ℝ) < #(fiber F J t) := by exact_mod_cast card_pos.mpr (fiber_nonempty ht)
  rw [mark_value a ht,log_mul h.ne' (ha _).ne']
  rfl

lemma total_log_mark {a : ℕ → ℝ} (ha : ∀ j, 0 < a j) (hne : F.Nonempty) (J : Finset α) :
    log (weight (mark a F J) (traceSet F J)) ≤
      log #F + avg (traceSet F J) (prob F J) (fun t => a #t) - 1 := by
  let S := traceSet F J
  let p := prob F J
  have hn : (0 : ℝ) < #F := by exact_mod_cast card_pos.mpr hne
  have hs : S.Nonempty := trace_nonempty hne J
  have hp : 0 < avg S p (fun t => a #t) :=
    sum_pos (fun t ht => mul_pos (prob_pos hne ht) (ha _)) hs
  have eq : weight (mark a F J) S = (#F : ℝ) * avg S p (fun t => a #t) := by
    unfold weight avg
    rw [mul_sum]
    apply sum_congr rfl
    intro t ht
    rw [mark_value a ht,← mul_assoc,count_prob hne]
  rw [eq,log_mul hn.ne' hp.ne']
  linarith [log_le_sub_one_of_pos hp]

theorem mark_upper {a : ℕ → ℝ} (ha : ∀ j, 0 < a j) (hne : F.Nonempty) (uc : IsUnionClosed F) (half : Half F J) :
    pairs (traceSet F J) (prob F J) (fun s t => log (mark a F J (s ∪ t))) ≤
      avg (traceSet F J) (prob F J) (logSize F J) + 0.191 * entropy F J +
      avg (traceSet F J) (prob F J) (fun t => a #t) - 1 := by
  have h := (priced_trace hne uc half (mark a F J) (mark_pos ha F J)).trans (total_log_mark ha hne J)
  have hphi : 0.809 ≤ φ / 2 := by nlinarith [goldenRatio_sq,goldenRatio_pos]
  have hbound := mul_le_mul_of_nonneg_right hphi (entropy_nn hne J)
  linarith [entropy_eq hne J]

lemma gain (uc : IsUnionClosed F) (hs : s ∈ traceSet F J) (ht : t ∈ traceSet F J) :
    cost F J s t + cost F J t s + (if s = t then logSize F J s else 0) ≤
      logSize F J (s ∪ t) := by
  by_cases he : s = t
  · subst t
    have hd : cost F J s s = 0 := retained_self (fiber_nonempty hs)
    rw [hd,zero_add,zero_add,union_idempotent,if_pos rfl]
  rw [if_neg he,add_zero]
  exact cost_pair uc hs ht

theorem price_bound (hne : F.Nonempty) (uc : IsUnionClosed F) (half : Half F J)
    (dom : Dominates F J) {a : ℕ → ℝ} (ha : ∀ j, 0 < a j) :
    1 + pairs (traceSet F J) (prob F J) (fun s t => log (a #(s ∪ t))) +
      (∑ s ∈ traceSet F J, (prob F J s)^2 * logSize F J s) +
      avg (traceSet F J) (prob F J) (fun s => 0.191 * log (prob F J s) - a #s) ≤ 0 := by
  have hg := pairs_le (fun s _ => prob_nn F J s) (S := traceSet F J)
    (fun _ hs _ ht => gain uc hs ht)
  rw [pairs_add,pairs_add,pairs_flip _ _ (cost F J),pair_diag] at hg
  have hm := mark_upper ha hne uc half
  have h' := pairs_congr (p := prob F J) (S := traceSet F J)
    (fun _ hs _ ht => log_mark ha (trace_union uc hs ht))
  rw [h',pairs_add] at hm
  have he : entropy F J =
      -avg (traceSet F J) (prob F J) (fun s => log (prob F J s)) := by
    simp only [entropy,avg,mul_neg,sum_neg_distrib]
  rw [avg_sub,avg_mul]
  linarith only [he,hg,hm,cost_bound hne dom half]

lemma prob_le_half (hne : F.Nonempty) (half : Half F J) (ht : t ∈ traceSet F J)
    (lo : 3 ≤ #t) : prob F J t ≤ 1/2 := by
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < #t by omega)
  let j : J := ⟨i,trace_subset ht hi⟩
  have hx : bit J t j = 1 := if_pos hi
  have hh := single_le_sum (f := fun s => prob F J s * bit J s j)
    (s := traceSet F J) (fun s _ => mul_nonneg (prob_nn _ _ _) (by unfold bit; split <;> norm_num)) ht
  rw [hx,mul_one] at hh
  exact hh.trans (prob_feature hne half j)

end FranklEight
#print axioms FranklEight.price_bound
end

/-
# Scalar lower bounds for entropy plus diagonal charge

For a trace of probability p, its fiber size is mp. At large m we
subtract a constant diagonal and retain a convex function of p.
At small m, p is bounded away from zero and a secant suffices.
-/

noncomputable section
namespace FranklEight
open Real Set FranklSeven

def curve (x : ℝ) := (0.191*x + x^2) * log x - 0.14*x^2
def slopeAt (x : ℝ) := (0.191 + 2*x) * log x + 0.191 + 0.72*x
def curvature (x : ℝ) := 0.191 / x + 2 * log x + 2.72

lemma deriv_curve {x : ℝ} (hx : 0 < x) : HasDerivAt curve (slopeAt x) x := by
  have h := hasDerivAt_id' x
  convert ((((h.const_mul 0.191).add (hasDerivAt_pow 2 x)).mul (hasDerivAt_log hx.ne')).sub
    ((hasDerivAt_pow 2 x).const_mul 0.14)) using 1 <;> try rfl
  simp only [Pi.add_apply,slopeAt,Nat.cast_ofNat,show 2 - 1 = (1 : ℕ) by rfl,pow_one]
  field_simp
  ring

lemma deriv_slope {x : ℝ} (hx : 0 < x) : HasDerivAt slopeAt (curvature x) x := by
  have h := hasDerivAt_id' x
  convert (((((h.const_mul 2).const_add 0.191).mul (hasDerivAt_log hx.ne')).add_const 0.191).add
    (h.const_mul 0.72)) using 1 <;> try rfl
  unfold curvature
  field_simp
  ring

lemma curvature_pos {x : ℝ} (hx : 0 < x) : 0 < curvature x := by
  have h := tangent_lower (by norm_num : (0 : ℝ) < 0.0955)
    (by norm_num : (0 : ℝ) < 3/2^5)
  rw [log_div (by positivity) (by positivity),log_pow] at h
  norm_num at h
  have he : 0.191 / x = 2 * (0.0955 / x) := by ring
  rw [curvature,he]
  linarith [log_three_gt_d9,log_two_lt_d9,tangent_lower hx (by norm_num : (0 : ℝ) < 0.0955)]

private lemma slope_mvt {f g : ℝ → ℝ} (h : ∀ {x}, 0 < x → HasDerivAt f (g x) x)
    {x y : ℝ} (hx : 0 < x) (hxy : x < y) :
    ∃ z ∈ Ioo x y, g z * (y-x) = f y - f x := by
  obtain ⟨z,hz,he⟩ := exists_hasDerivAt_eq_slope f g hxy
    (fun _ hz => (h (hx.trans_le hz.1)).continuousAt.continuousWithinAt)
    (fun _ hz => h (hx.trans hz.1))
  exact ⟨z,hz,(eq_div_iff (sub_pos.mpr hxy).ne').mp he⟩

lemma slope_mono {x y : ℝ} (hx : 0 < x) (hxy : x < y) :
    slopeAt x < slopeAt y := by
  obtain ⟨z,hz,he⟩ := slope_mvt deriv_slope hx hxy
  exact sub_pos.mp (he ▸ mul_pos (curvature_pos (hx.trans hz.1)) (sub_pos.mpr hxy))

lemma supporting_line {x q : ℝ} (hx : 0 < x) (hq : 0 < q) :
    slopeAt q * x - (0.191*q + q^2 * (log q + 0.86)) ≤ curve x := by
  have he : slopeAt q * x - (0.191*q + q^2 * (log q + 0.86)) =
      curve q + slopeAt q * (x-q) := by unfold slopeAt curve; ring
  rw [he]
  rcases lt_trichotomy x q with h|rfl|h
  · obtain ⟨z,hz,he⟩ := slope_mvt deriv_curve hx h
    linarith [mul_lt_mul_of_pos_right (slope_mono (hx.trans hz.1) hz.2) (sub_pos.mpr h)]
  · simp
  obtain ⟨z,hz,he⟩ := slope_mvt deriv_curve hq h
  linarith [mul_lt_mul_of_pos_right (slope_mono hq hz.1) (sub_pos.mpr h)]

theorem large_charge {p m D q lo hi a b y t : ℝ} (hp : 0 < p) (hm : 0 < m)
    (hd : D ≤ log m + 0.14) (ht : t ≤ p)
    (hq : 0 < q) (hl : lo ≤ log q) (hu : log q ≤ hi)
    (le : b + a ≤ (0.191+2*q)*lo + 0.191 + 0.72*q)
    (bill : 0.191*q + q^2*(hi+0.86) ≤ y + (((0.191+2*q)*lo + 0.191 + 0.72*q) - (b+a))*t) :
    p * b - y + D * p^2 ≤ p * (0.191*log p - a) + p^2 * log (m*p) := by
  have h0 := supporting_line hp hq
  have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hl
    (by positivity : 0 ≤ 0.191 + 2*q)) hp.le
  have h2 := mul_le_mul_of_nonneg_left hu (sq_nonneg q)
  have h3 := mul_le_mul_of_nonneg_left ht (sub_nonneg.mpr le)
  have h4 := mul_le_mul_of_nonneg_right hd (sq_nonneg p)
  unfold slopeAt curve at h0
  rw [log_mul hm.ne' hp.ne']
  linarith only [bill,h0,h1,h2,h3,h4]

lemma short_log {p : ℝ} (h1 : 1/64 ≤ p) (h2 : p ≤ 1/2) :
    -0.8155 ≤ 0.191 * log p - 1.35 * p := by
  let u : ℝ := (1/2 - p) * 64/31
  let v : ℝ := 1-u
  have hu : 0 ≤ u := by unfold u; linarith
  have hv : 0 ≤ v := by unfold v u; linarith
  have h := strictConcaveOn_log_Ioi.concaveOn.2
    (by norm_num : (1/2^6 : ℝ) ∈ Ioi 0) (by norm_num : (1/2 : ℝ) ∈ Ioi 0)
    hu hv (by unfold v; ring)
  simp only [smul_eq_mul] at h
  rw [show u * (1/2^6) + v * (1/2) = p by unfold v u; ring,
    log_div (by positivity) (by positivity),log_one,log_pow,
    log_div (by positivity) (by positivity),log_one] at h
  norm_num at h
  have a := mul_le_mul_of_nonneg_left log_two_lt_d9.le hu
  have b := mul_le_mul_of_nonneg_left log_two_lt_d9.le hv
  unfold v u at a b h
  linarith

theorem short_charge {p m a b : ℝ} (hp : 1/64 ≤ p) (hu : p ≤ 1/2)
    (hm : 1 ≤ m*p) (h : b+a ≤ -0.8155) :
    p * b - 0 + 1.35 * p^2 ≤ p * (0.191*log p - a) + p^2 * log (m*p) := by
  have h' := mul_le_mul_of_nonneg_left (h.trans (short_log hp hu)) (show 0 ≤ p by linarith)
  linarith [mul_nonneg (sq_nonneg p) (log_nonneg hm)]

end FranklEight
#print axioms FranklEight.supporting_line
#print axioms FranklEight.large_charge
#print axioms FranklEight.short_charge
end

/-
# Logarithm enclosures for the rank tables

Use a rational pivot 2^a 3^b 5^c and the tangent inequalities from
both sides. The six natural exponents are positive and negative parts.
-/

noncomputable section
namespace FranklEight
open Real FranklSeven

def pivot (a b c d e f : ℕ) : ℝ := (2^a * 3^b * 5^c) / (2^d * 3^e * 5^f)
def bottom (a b c d e f : ℕ) : ℝ :=
  a * 0.6931471803 + b * 1.0986122885 + c * 1.6094379123 -
  (d * 0.6931471808 + e * 1.0986122888 + f * 1.6094379126)
def top (a b c d e f : ℕ) : ℝ :=
  a * 0.6931471808 + b * 1.0986122888 + c * 1.6094379126 -
  (d * 0.6931471803 + e * 1.0986122885 + f * 1.6094379123)

lemma pivot_box (a b c d e f : ℕ) :
    bottom a b c d e f ≤ log (pivot a b c d e f) ∧
      log (pivot a b c d e f) ≤ top a b c d e f := by
  have h1 := log_two_gt_d9.le
  have h2 := log_two_lt_d9.le
  have h3 := log_three_gt_d9.le
  have h4 := log_three_lt_d9.le
  have h5 := log_five_gt_d9.le
  have h6 := log_five_lt_d9.le
  unfold bottom top pivot
  rw [log_div (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity)]
  simp only [log_pow]
  constructor <;> gcongr

lemma log_lower (a b c d e f : ℕ) {x z : ℝ} (hx : 0 < x)
    (h : z ≤ bottom a b c d e f + 1 - pivot a b c d e f / x) : z ≤ log x := by
  have hp : 0 < pivot a b c d e f := by unfold pivot; positivity
  linarith only [h,(pivot_box a b c d e f).1,tangent_lower hx hp]

lemma log_upper (a b c d e f : ℕ) {x z : ℝ} (hx : 0 < x)
    (h : top a b c d e f + x / pivot a b c d e f - 1 ≤ z) : log x ≤ z := by
  have hp : 0 < pivot a b c d e f := by unfold pivot; positivity
  linarith only [h,(pivot_box a b c d e f).2,tangent_lower hp hx]

/-- Per-rank scalar certificate for a fixed m. -/
def Scalar (T : Table) (a y : ℕ → ℝ) (m : ℝ) (j : ℕ) : Prop :=
  0 < a j ∧ 0 ≤ y j ∧ scale (T.logPrice j) ≤ log (a j) ∧
    ∀ p : ℝ, 0 < p → p ≤ 1/2 → 1 ≤ m*p →
      p * scale (T.slope j) - y j + scale T.diagonal * p^2 ≤
        p * (0.191*log p - a j) + p^2 * log (m*p)

lemma m64 {m p : ℝ} (hm : m ≤ 64) (hp : 0 < p) (hne : 1 ≤ m*p) : 1/64 ≤ p := by
  linarith [mul_le_mul_of_nonneg_right hm hp.le]

lemma m256 {m p : ℝ} (hm : m ≤ 256) (hp : 0 < p) (hne : 1 ≤ m*p) : 1/256 ≤ p := by
  linarith [mul_le_mul_of_nonneg_right hm hp.le]

lemma mid_log {m : ℝ} (hm : 64 ≤ m) : 4.28 ≤ log m + 0.14 := by
  have h := log_le_log (by positivity : (0 : ℝ) < 2^6) (by linarith : (2 : ℝ)^6 ≤ m)
  rw [log_pow] at h
  norm_num at h
  linarith [log_two_gt_d9]

lemma long_log {m : ℝ} (hm : 256 ≤ m) : 5.68 ≤ log m + 0.14 := by
  have h := log_le_log (by positivity : (0 : ℝ) < 2^8) (by linarith : (2 : ℝ)^8 ≤ m)
  rw [log_pow] at h
  norm_num at h
  linarith [log_two_gt_d9]

end FranklEight
#print axioms FranklEight.pivot_box
end

/-
# Combining the pair and one-trace bounds
-/

noncomputable section
namespace FranklEight
open Finset Real FranklSeven FranklDimension UnionClosed

variable {α : Type*} [DecidableEq α] {F : Finset (Finset α)} {J : Finset α}

omit [DecidableEq α] in
lemma allowance_total {T : Finset (Finset α)} (hj : #J = 8) (sub : ∀ t ∈ T, t ⊆ J)
    {y : ℕ → ℝ} (hn : ∀ j, 0 ≤ y j) :
    (∑ t ∈ T, y #t) ≤ ∑ j ∈ range 9, ((8 : ℕ).choose j : ℝ) * y j := by
  have map (t) (ht : t ∈ T) : #t ∈ range 9 :=
    mem_range.mpr ((card_le_card (sub t ht)).trans_lt (by omega))
  rw [← sum_fiberwise_of_maps_to map]
  apply sum_le_sum
  intro j _
  let A := T.filter (fun t => #t = j)
  have eq : (∑ t ∈ A, y #t) = ∑ _t ∈ A, y j :=
    sum_congr rfl (fun t ht => congrArg y (mem_filter.mp ht).2)
  have sub' : A ⊆ J.powersetCard j := fun t ht =>
    mem_powersetCard.mpr ⟨sub _ (mem_filter.mp ht).1,(mem_filter.mp ht).2⟩
  have hc := card_le_card sub'
  rw [card_powersetCard,hj] at hc
  rw [sum_const,nsmul_eq_mul] at eq
  exact eq.trans_le (mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (hn _))

lemma summed (hne : F.Nonempty) (half : Half F J) (hj : #J = 8)
    (lo : ∀ t ∈ traceSet F J, 3 ≤ #t)
    {T : Table} {a y : ℕ → ℝ}
    (test : ∀ j, 3 ≤ j → j ≤ 8 → Scalar T a y #F j) :
    avg (traceSet F J) (prob F J) (fun t => scale (T.slope #t)) -
      (∑ t ∈ traceSet F J, y #t) +
      (∑ t ∈ traceSet F J, (prob F J t)^2 * scale T.diagonal) ≤
    avg (traceSet F J) (prob F J) (fun t => 0.191 * log (prob F J t) - a #t) +
      (∑ t ∈ traceSet F J, (prob F J t)^2 * logSize F J t) := by
  have hs (t) (ht : t ∈ traceSet F J) :
      prob F J t * scale (T.slope #t) - y #t + (prob F J t)^2 * scale T.diagonal ≤
      prob F J t * (0.191 * log (prob F J t) - a #t) + (prob F J t)^2 * logSize F J t := by
    have h1 : (1 : ℝ) ≤ (#F : ℝ) * prob F J t := by
      rw [count_prob hne]
      exact_mod_cast card_pos.mpr (fiber_nonempty ht)
    have hp := (test #t (lo _ ht) ((card_le_card (trace_subset ht)).trans_eq hj)).2.2.2
      _ (prob_pos hne ht) (prob_le_half hne half ht (lo _ ht)) h1
    rw [count_prob hne,mul_comm (scale T.diagonal)] at hp
    exact hp
  simpa only [avg,sum_add_distrib,sum_sub_distrib] using sum_le_sum hs

theorem impossible (hne : F.Nonempty) (uc : IsUnionClosed F) (half : Half F J)
    (dom : Dominates F J) (hj : #J = 8) (lo : ∀ t ∈ traceSet F J, 3 ≤ #t)
    {T : Table} {a y : ℕ → ℝ}
    (hg : T.good = true) (ha : ∀ j, 0 < a j) (hy : ∀ j, 0 ≤ y j)
    (test : ∀ j, 3 ≤ j → j ≤ 8 → Scalar T a y #F j)
    (total : scale T.base + (∑ j ∈ range 9, ((8 : ℕ).choose j : ℝ) * y j) ≤ 1) :
    False := by
  have h1 := averaged hg hne half hj lo
  have h2 := price_bound hne uc half dom ha
  have h3 := summed hne half hj lo test
  have h4 := allowance_total (T := traceSet F J) hj (fun _ ht => trace_subset ht) hy
  have h5 : pairs (traceSet F J) (prob F J) (fun s t => scale (T.logPrice #(s ∪ t))) ≤
      pairs (traceSet F J) (prob F J) (fun s t => log (a #(s ∪ t))) := by
    apply pairs_le (fun _ _ => prob_nn _ _ _)
    intro s hs t ht
    have h := trace_union uc hs ht
    exact (test _ (lo _ h) ((card_le_card (trace_subset h)).trans_eq hj)).2.2.1
  linarith only [h1,h2,h3,h4,h5,total]

end FranklEight
#print axioms FranklEight.impossible
end

/-
# An exact rational block certificate
-/

namespace FranklEight
namespace Short

def T : Table where
  base := 10000000000000000
  diagonal := 13500000000000000
  slope := fun | 3 => -9611280000000000 | 4 => -17734720000000000 | 5 => -24857470000000000 | 6 => -36026730000000000 | 7 => -44425940000000000 | 8 => -52422890000000000 | _ => 0
  logPrice := fun | 3 => -19270000000000000 | 4 => -430040000000000 | 5 => 5129220000000000 | 6 => 10249880000000000 | 7 => 12883950000000000 | 8 => 14876400000000000 | _ => 0
  inside := fun | 3 => 7965930000000000 | 4 => 6870560000000000 | 5 => 6240110000000000 | 6 => 7165460000000000 | 7 => 6935650000000000 | 8 => 6227090000000000 | _ => 0
  outside := fun | 3 => 2625970000000000 | 4 => 3334530000000000 | 5 => 3803710000000000 | 6 => 7639530000000000 | 7 => 8290710000000000 | _ => 0
  blocks := [
    ]


set_option maxHeartbeats 8000000 in
theorem good : T.good = true := by decide +kernel

end Short
end FranklEight
#print axioms FranklEight.Short.good

/-
# An exact rational block certificate
-/

namespace FranklEight
namespace Medium

def T : Table where
  base := 9010060650000000
  diagonal := 42800000000000000
  slope := fun | 3 => -7968820000000000 | 4 => -19415210000000000 | 5 => -30056450000000000 | 6 => -40153140000000000 | 7 => -50023350000000000 | 8 => -60897810000000000 | _ => 0
  logPrice := fun | 3 => -36721660000000000 | 4 => -1506810000000000 | 5 => 6545200000000000 | 6 => 10763200000000000 | 7 => 14287510000000000 | 8 => 16892660000000000 | _ => 0
  inside := fun | 3 => 9847850000000000 | 4 => 9738850000000000 | 5 => 9911730000000000 | 6 => 9797530000000000 | 7 => 7908170000000000 | 8 => 847240000000000 | _ => 0
  outside := fun | 3 => 2953370000000000 | 4 => 4449780000000000 | 5 => 5737090000000000 | 6 => 7887540000000000 | 7 => 20877620000000000 | _ => 0
  blocks := [
    ⟨0, fun | 3 => 20572 | 4 => 5135 | 5 => 4235 | 6 => 3344 | 7 => 1915 | 8 => 976 | _ => 0⟩,
    ⟨0, fun | 3 => 5310961 | 4 => -20477349 | 5 => -3624888 | 6 => 2668972 | 7 => 1226871 | 8 => -20677 | _ => 0⟩,
    ⟨0, fun | 3 => -1955366 | 4 => -6542632 | 5 => 26203988 | 6 => -9526880 | 7 => -2595377 | 8 => -329866 | _ => 0⟩,
    ⟨0, fun | 3 => 6101154 | 4 => 54938 | 5 => -11432658 | 6 => -40958876 | 7 => 29871769 | 8 => 2459064 | _ => 0⟩,
    ⟨0, fun | 3 => -17771027 | 4 => 3035903 | 5 => 25539157 | 6 => 50551564 | 7 => 91323013 | 8 => -104595588 | _ => 0⟩,
    ⟨1, fun | 3 => 4487669 | 4 => -1119347 | 5 => -2183833 | 6 => -990413 | 7 => -194076 | _ => 0⟩,
    ⟨1, fun | 3 => 1862633 | 4 => -13609354 | 5 => 10158692 | 6 => 1380559 | 7 => 207470 | _ => 0⟩,
    ⟨1, fun | 3 => -3012944 | 4 => -7375520 | 5 => -12278026 | 6 => 21534612 | 7 => 1131879 | _ => 0⟩,
    ⟨1, fun | 3 => -12026289 | 4 => -13625577 | 5 => -14812731 | 6 => -17860469 | 7 => 58325065 | _ => 0⟩,
    ⟨2, fun | 3 => 21623 | 4 => 8774 | 5 => 2435 | 6 => 721 | _ => 0⟩,
    ⟨2, fun | 3 => 3449725 | 4 => -8126392 | 5 => -1306735 | 6 => -156293 | _ => 0⟩,
    ⟨2, fun | 3 => 438710 | 4 => 1915457 | 5 => -10724908 | 6 => -241272 | _ => 0⟩,
    ⟨2, fun | 3 => 461207 | 4 => 526283 | 5 => 615139 | 6 => -22327086 | _ => 0⟩,
    ⟨3, fun | 3 => 3514854 | 4 => 3260951 | 5 => -57713 | _ => 0⟩,
    ⟨3, fun | 3 => -3832039 | 4 => 4130349 | 5 => -3335 | _ => 0⟩,
    ⟨3, fun | 3 => 65100 | 4 => 66640 | 5 => 7730088 | _ => 0⟩,
    ⟨4, fun | 4 => 3700329 | _ => 0⟩]


set_option maxHeartbeats 8000000 in
theorem good : T.good = true := by decide +kernel

end Medium
end FranklEight
#print axioms FranklEight.Medium.good

/-
# An exact rational block certificate
-/

namespace FranklEight
namespace Long

def T : Table where
  base := 8385916380000000
  diagonal := 56800000000000000
  slope := fun | 3 => -7797920000000000 | 4 => -19078420000000000 | 5 => -29603540000000000 | 6 => -39411160000000000 | 7 => -49162190000000000 | 8 => -60463510000000000 | _ => 0
  logPrice := fun | 3 => -45726320000000000 | 4 => -1557690000000000 | 5 => 6805870000000000 | 6 => 10994280000000000 | 7 => 14078330000000000 | 8 => 16802500000000000 | _ => 0
  inside := fun | 3 => 8847100000000000 | 4 => 10360110000000000 | 5 => 9832160000000000 | 6 => 10359050000000000 | 7 => 9591990000000000 | _ => 0
  outside := fun | 3 => 2867280000000000 | 4 => 3406950000000000 | 5 => 7274910000000000 | 6 => 10492780000000000 | 7 => 16428180000000000 | _ => 0
  blocks := [
    ⟨0, fun | 3 => 13501 | 4 => 2713 | 5 => 3199 | 6 => 2121 | 7 => 1236 | 8 => 589 | _ => 0⟩,
    ⟨0, fun | 3 => 5543853 | 4 => -23649599 | 5 => -4907314 | 6 => 2641510 | 7 => 135471 | 8 => -1276204 | _ => 0⟩,
    ⟨0, fun | 3 => -3343671 | 4 => -8165135 | 5 => 29711722 | 6 => -11006496 | 7 => -3293015 | 8 => -594969 | _ => 0⟩,
    ⟨0, fun | 3 => 6438403 | 4 => -1129821 | 5 => -11948595 | 6 => -44752361 | 7 => 36925677 | 8 => 6141184 | _ => 0⟩,
    ⟨0, fun | 3 => -18828424 | 4 => -6837679 | 5 => 20697505 | 6 => 46566015 | 7 => 54972616 | 8 => 67551111 | _ => 0⟩,
    ⟨0, fun | 3 => -18780076 | 4 => 3536624 | 5 => 26884774 | 6 => 53279745 | 7 => 98240609 | 8 => -129789626 | _ => 0⟩,
    ⟨1, fun | 3 => 2279505 | 4 => -618740 | 5 => 116304 | 6 => 246038 | 7 => 161667 | _ => 0⟩,
    ⟨1, fun | 3 => -1947830 | 4 => -2520459 | 5 => 10870151 | 6 => 5508257 | 7 => 1615049 | _ => 0⟩,
    ⟨1, fun | 3 => 4155098 | 4 => 21899616 | 5 => -2482085 | 6 => 15290786 | 7 => 3743271 | _ => 0⟩,
    ⟨1, fun | 3 => -5598486 | 4 => -15186877 | 5 => -15075955 | 6 => 20837639 | 7 => -51996 | _ => 0⟩,
    ⟨1, fun | 3 => 5305394 | 4 => 5366564 | 5 => 8040901 | 6 => 10962753 | 7 => -76735306 | _ => 0⟩,
    ⟨2, fun | 3 => 3202174 | 4 => 1245523 | 5 => 305296 | 6 => 30854 | _ => 0⟩,
    ⟨2, fun | 3 => 3797093 | 4 => -9575873 | 5 => -754842 | 6 => -49525 | _ => 0⟩,
    ⟨2, fun | 3 => -713474 | 4 => -1286193 | 5 => 12721628 | 6 => 90446 | _ => 0⟩,
    ⟨2, fun | 3 => -159354 | 4 => -180578 | 5 => -211482 | 6 => 25920928 | _ => 0⟩,
    ⟨3, fun | 3 => 4360104 | 4 => 3525174 | 5 => 175768 | _ => 0⟩,
    ⟨3, fun | 3 => -3988822 | 4 => 4932274 | 5 => 25933 | _ => 0⟩,
    ⟨3, fun | 3 => -192355 | 4 => -201945 | 5 => 8821754 | _ => 0⟩,
    ⟨4, fun | 4 => 4349077 | _ => 0⟩]


set_option maxHeartbeats 8000000 in
theorem good : T.good = true := by decide +kernel

end Long
end FranklEight
#print axioms FranklEight.Long.good

/-
# Certified scalar prices and charges
-/

noncomputable section
namespace FranklEight.Short
open Real Finset

def amount : ℕ → ℝ
  | 3 => 145588/1000000
  | 4 => 957932/1000000
  | 5 => 1670207/1000000
  | 6 => 2787133/1000000
  | 7 => 3627054/1000000
  | 8 => 4426749/1000000
  | _ => 1

def allowance : ℕ → ℝ
  | _ => 0

private lemma scalar3 {m : ℝ} (hm : m ≤ 64) : Scalar T amount allowance m 3 := by
  refine ⟨by norm_num [amount],by norm_num [allowance],?_,?_⟩
  · apply log_lower 0 6 0 3 0 4
    · norm_num [amount]
    norm_num [T,scale,precision,amount,bottom,pivot]
  intro p hp hu h1
  have hd : scale T.diagonal = 1.35 := by norm_num [T,scale,precision]
  rw [hd,show allowance 3 = 0 by norm_num [allowance]]
  exact short_charge (m64 hm hp h1) hu h1 (by norm_num [T,scale,precision,amount])

private lemma scalar4 {m : ℝ} (hm : m ≤ 64) : Scalar T amount allowance m 4 := by
  refine ⟨by norm_num [amount],by norm_num [allowance],?_,?_⟩
  · apply log_lower 3 1 0 0 0 2
    · norm_num [amount]
    norm_num [T,scale,precision,amount,bottom,pivot]
  intro p hp hu h1
  have hd : scale T.diagonal = 1.35 := by norm_num [T,scale,precision]
  rw [hd,show allowance 4 = 0 by norm_num [allowance]]
  exact short_charge (m64 hm hp h1) hu h1 (by norm_num [T,scale,precision,amount])

private lemma scalar5 {m : ℝ} (hm : m ≤ 64) : Scalar T amount allowance m 5 := by
  refine ⟨by norm_num [amount],by norm_num [allowance],?_,?_⟩
  · apply log_lower 0 0 1 0 1 0
    · norm_num [amount]
    norm_num [T,scale,precision,amount,bottom,pivot]
  intro p hp hu h1
  have hd : scale T.diagonal = 1.35 := by norm_num [T,scale,precision]
  rw [hd,show allowance 5 = 0 by norm_num [allowance]]
  exact short_charge (m64 hm hp h1) hu h1 (by norm_num [T,scale,precision,amount])

private lemma scalar6 {m : ℝ} (hm : m ≤ 64) : Scalar T amount allowance m 6 := by
  refine ⟨by norm_num [amount],by norm_num [allowance],?_,?_⟩
  · apply log_lower 0 0 2 0 2 0
    · norm_num [amount]
    norm_num [T,scale,precision,amount,bottom,pivot]
  intro p hp hu h1
  have hd : scale T.diagonal = 1.35 := by norm_num [T,scale,precision]
  rw [hd,show allowance 6 = 0 by norm_num [allowance]]
  exact short_charge (m64 hm hp h1) hu h1 (by norm_num [T,scale,precision,amount])

private lemma scalar7 {m : ℝ} (hm : m ≤ 64) : Scalar T amount allowance m 7 := by
  refine ⟨by norm_num [amount],by norm_num [allowance],?_,?_⟩
  · apply log_lower 0 0 5 5 3 0
    · norm_num [amount]
    norm_num [T,scale,precision,amount,bottom,pivot]
  intro p hp hu h1
  have hd : scale T.diagonal = 1.35 := by norm_num [T,scale,precision]
  rw [hd,show allowance 7 = 0 by norm_num [allowance]]
  exact short_charge (m64 hm hp h1) hu h1 (by norm_num [T,scale,precision,amount])

private lemma scalar8 {m : ℝ} (hm : m ≤ 64) : Scalar T amount allowance m 8 := by
  refine ⟨by norm_num [amount],by norm_num [allowance],?_,?_⟩
  · apply log_lower 3 0 1 0 2 0
    · norm_num [amount]
    norm_num [T,scale,precision,amount,bottom,pivot]
  intro p hp hu h1
  have hd : scale T.diagonal = 1.35 := by norm_num [T,scale,precision]
  rw [hd,show allowance 8 = 0 by norm_num [allowance]]
  exact short_charge (m64 hm hp h1) hu h1 (by norm_num [T,scale,precision,amount])

theorem scalar {m : ℝ} (hm : m ≤ 64) (j : ℕ) (lo : 3 ≤ j) (hi : j ≤ 8) :
    Scalar T amount allowance m j := by
  interval_cases j
  · exact scalar3 hm
  · exact scalar4 hm
  · exact scalar5 hm
  · exact scalar6 hm
  · exact scalar7 hm
  · exact scalar8 hm

theorem total : scale T.base + (∑ j ∈ range 9, ((8 : ℕ).choose j : ℝ) * allowance j) ≤ 1 := by
  norm_num [sum_range_succ,Nat.choose,allowance,T,scale,precision]

theorem pos (j : ℕ) : 0 < amount j := by
  unfold amount
  split <;> norm_num

theorem nn (j : ℕ) : 0 ≤ allowance j := by
  unfold allowance
  norm_num

end FranklEight.Short
#print axioms FranklEight.Short.scalar
#print axioms FranklEight.Short.total
end

/-
# Certified scalar prices and charges
-/

noncomputable section
namespace FranklEight.Medium
open Real Finset

def amount : ℕ → ℝ
  | 3 => 25422/1000000
  | 4 => 860144/1000000
  | 5 => 1924268/1000000
  | 6 => 2933937/1000000
  | 7 => 4173589/1000000
  | 8 => 5415641/1000000
  | _ => 1

def allowance : ℕ → ℝ
  | 3 => 1556379/1000000000
  | 7 => 1084437/1000000000
  | 8 => 3161215/1000000000
  | _ => 0

private lemma scalar3 {m : ℝ} (hm : 64 ≤ m) (hm' : m ≤ 256) : Scalar T amount allowance m 3 := by
  refine ⟨by norm_num [amount],by norm_num [allowance],?_,?_⟩
  · apply log_lower 2 0 3 0 9 0
    · norm_num [amount]
    norm_num [T,scale,precision,amount,bottom,pivot]
  intro p hp hu h1
  have hd : scale T.diagonal = 4.28 := by norm_num [T,scale,precision]
  rw [hd]
  apply large_charge (q := 1016612/100000000) (lo := -4588713/1000000) (hi := -4588676/1000000)
    hp (by linarith : (0 : ℝ) < m) (mid_log hm) (m256 hm' hp h1) (by norm_num)
  · exact log_lower 3 0 2 0 9 0 (by norm_num) (by norm_num [bottom,pivot])
  · exact log_upper 3 0 2 0 9 0 (by norm_num) (by norm_num [top,pivot])
  · norm_num [T,scale,precision,amount]
  norm_num [T,scale,precision,amount,allowance]

private lemma scalar4 {m : ℝ} (hm : 64 ≤ m) (hm' : m ≤ 256) : Scalar T amount allowance m 4 := by
  refine ⟨by norm_num [amount],by norm_num [allowance],?_,?_⟩
  · apply log_lower 0 0 4 0 6 0
    · norm_num [amount]
    norm_num [T,scale,precision,amount,bottom,pivot]
  intro p hp hu h1
  have hd : scale T.diagonal = 4.28 := by norm_num [T,scale,precision]
  rw [hd]
  apply large_charge (q := 390625/100000000) (lo := -5545196/1000000) (hi := -5545159/1000000)
    hp (by linarith : (0 : ℝ) < m) (mid_log hm) (m256 hm' hp h1) (by norm_num)
  · exact log_lower 0 0 0 8 0 0 (by norm_num) (by norm_num [bottom,pivot])
  · exact log_upper 0 0 0 8 0 0 (by norm_num) (by norm_num [top,pivot])
  · norm_num [T,scale,precision,amount]
  norm_num [T,scale,precision,amount,allowance]

private lemma scalar5 {m : ℝ} (hm : 64 ≤ m) (hm' : m ≤ 256) : Scalar T amount allowance m 5 := by
  refine ⟨by norm_num [amount],by norm_num [allowance],?_,?_⟩
  · apply log_lower 4 1 0 0 0 2
    · norm_num [amount]
    norm_num [T,scale,precision,amount,bottom,pivot]
  intro p hp hu h1
  have hd : scale T.diagonal = 4.28 := by norm_num [T,scale,precision]
  rw [hd]
  apply large_charge (q := 390625/100000000) (lo := -5545196/1000000) (hi := -5545159/1000000)
    hp (by linarith : (0 : ℝ) < m) (mid_log hm) (m256 hm' hp h1) (by norm_num)
  · exact log_lower 0 0 0 8 0 0 (by norm_num) (by norm_num [bottom,pivot])
  · exact log_upper 0 0 0 8 0 0 (by norm_num) (by norm_num [top,pivot])
  · norm_num [T,scale,precision,amount]
  norm_num [T,scale,precision,amount,allowance]

private lemma scalar6 {m : ℝ} (hm : 64 ≤ m) (hm' : m ≤ 256) : Scalar T amount allowance m 6 := by
  refine ⟨by norm_num [amount],by norm_num [allowance],?_,?_⟩
  · apply log_lower 0 1 3 7 0 0
    · norm_num [amount]
    norm_num [T,scale,precision,amount,bottom,pivot]
  intro p hp hu h1
  have hd : scale T.diagonal = 4.28 := by norm_num [T,scale,precision]
  rw [hd]
  apply large_charge (q := 390625/100000000) (lo := -5545196/1000000) (hi := -5545159/1000000)
    hp (by linarith : (0 : ℝ) < m) (mid_log hm) (m256 hm' hp h1) (by norm_num)
  · exact log_lower 0 0 0 8 0 0 (by norm_num) (by norm_num [bottom,pivot])
  · exact log_upper 0 0 0 8 0 0 (by norm_num) (by norm_num [top,pivot])
  · norm_num [T,scale,precision,amount]
  norm_num [T,scale,precision,amount,allowance]

private lemma scalar7 {m : ℝ} (hm : 64 ≤ m) (hm' : m ≤ 256) : Scalar T amount allowance m 7 := by
  refine ⟨by norm_num [amount],by norm_num [allowance],?_,?_⟩
  · apply log_lower 0 0 2 1 1 0
    · norm_num [amount]
    norm_num [T,scale,precision,amount,bottom,pivot]
  intro p hp hu h1
  have hd : scale T.diagonal = 4.28 := by norm_num [T,scale,precision]
  rw [hd]
  apply large_charge (q := 663557/100000000) (lo := -5015329/1000000) (hi := -5015292/1000000)
    hp (by linarith : (0 : ℝ) < m) (mid_log hm) (m256 hm' hp h1) (by norm_num)
  · exact log_lower 5 4 0 0 0 8 (by norm_num) (by norm_num [bottom,pivot])
  · exact log_upper 5 4 0 0 0 8 (by norm_num) (by norm_num [top,pivot])
  · norm_num [T,scale,precision,amount]
  norm_num [T,scale,precision,amount,allowance]

private lemma scalar8 {m : ℝ} (hm : 64 ≤ m) (hm' : m ≤ 256) : Scalar T amount allowance m 8 := by
  refine ⟨by norm_num [amount],by norm_num [allowance],?_,?_⟩
  · apply log_lower 0 3 0 0 0 1
    · norm_num [amount]
    norm_num [T,scale,precision,amount,bottom,pivot]
  intro p hp hu h1
  have hd : scale T.diagonal = 4.28 := by norm_num [T,scale,precision]
  rw [hd]
  apply large_charge (q := 2714867/100000000) (lo := -3606446/1000000) (hi := -3606409/1000000)
    hp (by linarith : (0 : ℝ) < m) (mid_log hm) (m256 hm' hp h1) (by norm_num)
  · exact log_lower 0 0 3 9 2 0 (by norm_num) (by norm_num [bottom,pivot])
  · exact log_upper 0 0 3 9 2 0 (by norm_num) (by norm_num [top,pivot])
  · norm_num [T,scale,precision,amount]
  norm_num [T,scale,precision,amount,allowance]

theorem scalar {m : ℝ} (hm : 64 ≤ m) (hm' : m ≤ 256) (j : ℕ) (lo : 3 ≤ j) (hi : j ≤ 8) :
    Scalar T amount allowance m j := by
  interval_cases j
  · exact scalar3 hm hm'
  · exact scalar4 hm hm'
  · exact scalar5 hm hm'
  · exact scalar6 hm hm'
  · exact scalar7 hm hm'
  · exact scalar8 hm hm'

theorem total : scale T.base + (∑ j ∈ range 9, ((8 : ℕ).choose j : ℝ) * allowance j) ≤ 1 := by
  norm_num [sum_range_succ,Nat.choose,allowance,T,scale,precision]

theorem pos (j : ℕ) : 0 < amount j := by
  unfold amount
  split <;> norm_num

theorem nn (j : ℕ) : 0 ≤ allowance j := by
  unfold allowance
  split <;> norm_num

end FranklEight.Medium
#print axioms FranklEight.Medium.scalar
#print axioms FranklEight.Medium.total
end

/-
# Certified scalar prices and charges
-/

noncomputable section
namespace FranklEight.Long
open Real Finset

def amount : ℕ → ℝ
  | 3 => 10331/1000000
  | 4 => 855779/1000000
  | 5 => 1975088/1000000
  | 6 => 3002526/1000000
  | 7 => 4087195/1000000
  | 8 => 5367033/1000000
  | _ => 1

def allowance : ℕ → ℝ
  | 3 => 1576860/1000000000
  | 4 => 301149/1000000000
  | 5 => 436285/1000000000
  | 6 => 568050/1000000000
  | 7 => 1082593/1000000000
  | 8 => 3025668/1000000000
  | _ => 0

private lemma scalar3 {m : ℝ} (hm : 256 ≤ m) : Scalar T amount allowance m 3 := by
  refine ⟨by norm_num [amount],by norm_num [allowance],?_,?_⟩
  · apply log_lower 1 4 0 0 0 6
    · norm_num [amount]
    norm_num [T,scale,precision,amount,bottom,pivot]
  intro p hp hu h1
  have hd : scale T.diagonal = 5.68 := by norm_num [T,scale,precision]
  rw [hd]
  apply large_charge (q := 1032998/100000000) (lo := -4572723/1000000) (hi := -4572686/1000000)
    hp (by linarith : (0 : ℝ) < m) (long_log hm) hp.le (by norm_num)
  · exact log_lower 1 4 0 0 0 6 (by norm_num) (by norm_num [bottom,pivot])
  · exact log_upper 1 4 0 0 0 6 (by norm_num) (by norm_num [top,pivot])
  · norm_num [T,scale,precision,amount]
  norm_num [T,scale,precision,amount,allowance]

private lemma scalar4 {m : ℝ} (hm : 256 ≤ m) : Scalar T amount allowance m 4 := by
  refine ⟨by norm_num [amount],by norm_num [allowance],?_,?_⟩
  · apply log_lower 6 0 0 0 1 2
    · norm_num [amount]
    norm_num [T,scale,precision,amount,bottom,pivot]
  intro p hp hu h1
  have hd : scale T.diagonal = 5.68 := by norm_num [T,scale,precision]
  rw [hd]
  apply large_charge (q := 165631/100000000) (lo := -6403182/1000000) (hi := -6403145/1000000)
    hp (by linarith : (0 : ℝ) < m) (long_log hm) hp.le (by norm_num)
  · exact log_lower 3 4 0 0 0 8 (by norm_num) (by norm_num [bottom,pivot])
  · exact log_upper 3 4 0 0 0 8 (by norm_num) (by norm_num [top,pivot])
  · norm_num [T,scale,precision,amount]
  norm_num [T,scale,precision,amount,allowance]

private lemma scalar5 {m : ℝ} (hm : 256 ≤ m) : Scalar T amount allowance m 5 := by
  refine ⟨by norm_num [amount],by norm_num [allowance],?_,?_⟩
  · apply log_lower 5 0 1 0 4 0
    · norm_num [amount]
    norm_num [T,scale,precision,amount,bottom,pivot]
  intro p hp hu h1
  have hd : scale T.diagonal = 5.68 := by norm_num [T,scale,precision]
  rw [hd]
  apply large_charge (q := 244558/100000000) (lo := -6013491/1000000) (hi := -6013454/1000000)
    hp (by linarith : (0 : ℝ) < m) (long_log hm) hp.le (by norm_num)
  · exact log_lower 0 0 1 11 0 0 (by norm_num) (by norm_num [bottom,pivot])
  · exact log_upper 0 0 1 11 0 0 (by norm_num) (by norm_num [top,pivot])
  · norm_num [T,scale,precision,amount]
  norm_num [T,scale,precision,amount,allowance]

private lemma scalar6 {m : ℝ} (hm : 256 ≤ m) : Scalar T amount allowance m 6 := by
  refine ⟨by norm_num [amount],by norm_num [allowance],?_,?_⟩
  · apply log_lower 0 1 0 0 0 0
    · norm_num [amount]
    norm_num [T,scale,precision,amount,bottom,pivot]
  intro p hp hu h1
  have hd : scale T.diagonal = 5.68 := by norm_num [T,scale,precision]
  rw [hd]
  apply large_charge (q := 324218/100000000) (lo := -5731528/1000000) (hi := -5731491/1000000)
    hp (by linarith : (0 : ℝ) < m) (long_log hm) hp.le (by norm_num)
  · exact log_lower 0 4 0 3 0 5 (by norm_num) (by norm_num [bottom,pivot])
  · exact log_upper 0 4 0 3 0 5 (by norm_num) (by norm_num [top,pivot])
  · norm_num [T,scale,precision,amount]
  norm_num [T,scale,precision,amount,allowance]

private lemma scalar7 {m : ℝ} (hm : 256 ≤ m) : Scalar T amount allowance m 7 := by
  refine ⟨by norm_num [amount],by norm_num [allowance],?_,?_⟩
  · apply log_lower 9 0 0 0 0 3
    · norm_num [amount]
    norm_num [T,scale,precision,amount,bottom,pivot]
  intro p hp hu h1
  have hd : scale T.diagonal = 5.68 := by norm_num [T,scale,precision]
  rw [hd]
  apply large_charge (q := 662263/100000000) (lo := -5017281/1000000) (hi := -5017244/1000000)
    hp (by linarith : (0 : ℝ) < m) (long_log hm) hp.le (by norm_num)
  · exact log_lower 5 4 0 0 0 8 (by norm_num) (by norm_num [bottom,pivot])
  · exact log_upper 5 4 0 0 0 8 (by norm_num) (by norm_num [top,pivot])
  · norm_num [T,scale,precision,amount]
  norm_num [T,scale,precision,amount,allowance]

private lemma scalar8 {m : ℝ} (hm : 256 ≤ m) : Scalar T amount allowance m 8 := by
  refine ⟨by norm_num [amount],by norm_num [allowance],?_,?_⟩
  · apply log_lower 0 0 6 2 6 0
    · norm_num [amount]
    norm_num [T,scale,precision,amount,bottom,pivot]
  intro p hp hu h1
  have hd : scale T.diagonal = 5.68 := by norm_num [T,scale,precision]
  rw [hd]
  apply large_charge (q := 2525131/100000000) (lo := -3678896/1000000) (hi := -3678859/1000000)
    hp (by linarith : (0 : ℝ) < m) (long_log hm) hp.le (by norm_num)
  · exact log_lower 0 4 0 7 0 2 (by norm_num) (by norm_num [bottom,pivot])
  · exact log_upper 0 4 0 7 0 2 (by norm_num) (by norm_num [top,pivot])
  · norm_num [T,scale,precision,amount]
  norm_num [T,scale,precision,amount,allowance]

theorem scalar {m : ℝ} (hm : 256 ≤ m) (j : ℕ) (lo : 3 ≤ j) (hi : j ≤ 8) :
    Scalar T amount allowance m j := by
  interval_cases j
  · exact scalar3 hm
  · exact scalar4 hm
  · exact scalar5 hm
  · exact scalar6 hm
  · exact scalar7 hm
  · exact scalar8 hm

theorem total : scale T.base + (∑ j ∈ range 9, ((8 : ℕ).choose j : ℝ) * allowance j) ≤ 1 := by
  norm_num [sum_range_succ,Nat.choose,allowance,T,scale,precision]

theorem pos (j : ℕ) : 0 < amount j := by
  unfold amount
  split <;> norm_num

theorem nn (j : ℕ) : 0 ≤ allowance j := by
  unfold allowance
  split <;> norm_num

end FranklEight.Long
#print axioms FranklEight.Long.scalar
#print axioms FranklEight.Long.total
end

/-
# Frankl's conjecture for at most eight maximal incidence columns

No size or support bound is imposed on the family. The three
certificates cover all possible numbers of nonempty rows.
-/

noncomputable section
namespace FranklEight
open Finset Real FranklSeven FranklDimension UnionClosed

variable {α : Type*} [DecidableEq α] {F : Finset (Finset α)} {J : Finset α}

theorem shape_impossible (hne : F.Nonempty) (uc : IsUnionClosed F) (half : Half F J)
    (dom : Dominates F J) (hj : #J = 8) (lo : ∀ t ∈ traceSet F J, 3 ≤ #t) :
    False := by
  by_cases hm : (#F : ℝ) ≤ 64
  · exact impossible hne uc half dom hj lo Short.good Short.pos Short.nn (Short.scalar hm) Short.total
  by_cases hl : (#F : ℝ) ≤ 256
  · exact impossible hne uc half dom hj lo Medium.good Medium.pos Medium.nn
      (Medium.scalar (le_of_not_ge hm) hl) Medium.total
  exact impossible hne uc half dom hj lo Long.good Long.pos Long.nn
    (Long.scalar (le_of_not_ge hl)) Long.total

lemma rank_three (uc : IsUnionClosed F) (dom : Dominates F J) (st : StrictAt F J) :
    ∀ t ∈ traceSet (F.erase ∅) J, 3 ≤ #t := by
  intro t ht
  obtain ⟨X,hx,rfl⟩ := mem_image.mp ht
  obtain ⟨hne,hx⟩ := mem_erase.mp hx
  obtain ⟨u,hu⟩ := nonempty_iff_ne_empty.mpr hne
  obtain ⟨j,hj,hh⟩ := dom u (mem_biUnion.mpr ⟨X,hx,hu⟩)
  exact long_trace uc dom st (mem_image_of_mem _ hx) ⟨j,mem_inter.mpr ⟨hh X hx hu,hj⟩⟩

theorem dominating_half [Nonempty α] (hne : F ≠ {∅}) (uc : IsUnionClosed F)
    (dom : Dominates F J) (hj : #J ≤ 8) :
    ∃ i, (1 / 2 : ℚ) * #F ≤ #{X ∈ F | i ∈ X} := by
  by_cases hs : #J ≤ 7
  · exact FranklSeven.dominating_half hne uc dom hs
  by_contra! h
  have strict (i : α) : 2 * #(F.filter (i ∈ ·)) < #F := by
    have hq : 2 * (#(F.filter (i ∈ ·)) : ℚ) < #F := by linarith [h i]
    exact_mod_cast hq
  have st : StrictAt F J := fun j _ => strict j
  have ne : (F.erase ∅).Nonempty := by
    by_contra hn
    obtain ⟨i⟩ := ‹Nonempty α›
    have hp := strict i
    have sub : F ⊆ {∅} := fun X hx => mem_singleton.mpr (by
      by_contra hh
      exact hn ⟨X,mem_erase.mpr ⟨hh,hx⟩⟩)
    exact hne (eq_of_subset_of_card_le sub (by rw [card_singleton]; omega))
  obtain ⟨uc',dom',half⟩ := erase_properties uc dom st
  exact shape_impossible ne uc' half dom' (by omega) (rank_three uc dom st)

theorem maximal_eight [Nonempty α] (hne : F ≠ {∅}) (uc : IsUnionClosed F)
    (hr : #(maximalColumns F) ≤ 8) :
    ∃ i, (1 / 2 : ℚ) * #F ≤ #{X ∈ F | i ∈ X} := by
  obtain ⟨J,hj,dom,_⟩ := representatives F
  exact dominating_half hne uc dom (hj.trans_le hr)

end FranklEight
#print axioms FranklEight.shape_impossible
#print axioms FranklEight.dominating_half
#print axioms FranklEight.maximal_eight
end
