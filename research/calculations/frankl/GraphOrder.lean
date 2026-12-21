import GraphVariable

/-!
# Conditional coding of generator activations

A bit may use a coding probability depending on earlier bits in
a chosen order. Comparing two opposite orders permits each bit to
condition on any one selected neighbor in one of the two codes.
-/
namespace FranklSource
open Finset Real UnionClosed FranklGraph FranklLinear FranklQuartic
noncomputable section
open scoped Classical
variable {ι n : Type*} [DecidableEq ι] [DecidableEq n]
variable {G A : Finset (Finset n)} {s t u v x y : Finset n} {p q : n}

def Earlier (G : Finset ι) (lab : ι → ℤ) (Q : ι → Finset ι → ℝ) :=
  ∀ x ∈ G, ∀ y ∈ G, lab x ≤ lab y → ∀ Y, Q x (insert y Y) = Q x Y

lemma earlier_sum (G : Finset ι) (lab : ι → ℤ) (Q : ι → Finset ι → ℝ)
    (early : Earlier G lab Q) :
    ∑ Y ∈ G.powerset, code G (fun x ↦ Q x Y) Y = 1 := by
  induction hk : G.card using Nat.strong_induction_on generalizing G with
  | h k ih =>
    by_cases non : G.Nonempty
    · obtain ⟨x,hx,maxi⟩ := exists_max_image G lab non
      let H := G.erase x
      have sub : H ⊆ G := erase_subset _ _
      have prev : Earlier H lab Q :=
        fun y hy z hz ↦ early y (sub hy) z (sub hz)
      have lt : H.card < k := by
        unfold H
        rw [card_erase_of_mem hx]
        have := card_pos.mpr non
        omega
      have last := ih H.card lt H prev rfl
      have miss : x ∉ H := notMem_erase _ _
      have split (Y) (hy : Y ∈ H.powerset) :
          code (insert x H) (fun y ↦ Q y Y) Y +
            code (insert x H) (fun y ↦ Q y (insert x Y)) (insert x Y) =
              code H (fun y ↦ Q y Y) Y := by
        have no : x ∉ Y := fun h ↦ miss (mem_powerset.mp hy h)
        have prodEq (y) (h : y ∈ H) :
            (if y ∈ insert x Y then Q y (insert x Y) else 1-Q y (insert x Y)) =
              if y ∈ Y then Q y Y else 1-Q y Y := by
          have ne := (mem_erase.mp h).1
          rw [early y (sub h) x hx (maxi y (sub h)) Y]
          simp [ne]
        dsimp only [code]
        rw [prod_insert miss,prod_insert miss,if_neg no,
          if_pos (mem_insert_self _ _),early x hx x hx le_rfl Y,prod_congr rfl prodEq]
        ring
      have eq : G = insert x H := (insert_erase hx).symm
      rw [eq,sum_powerset_insert miss,← sum_add_distrib,sum_congr rfl split,last]
    rw [not_nonempty_iff_eq_empty.mp non]
    simp [code]

lemma labels (G : Finset ι) : ∃ lab : ι → ℤ, ∀ x ∈ G, ∀ y ∈ G, lab x = lab y → x = y := by
  let e := Fintype.equivFin ↥G
  let lab := fun x ↦ if h : x ∈ G then ((e ⟨x,h⟩).val:ℤ) else 0
  refine ⟨lab,fun x hx y hy h ↦ ?_⟩
  unfold lab at h
  rw [dif_pos hx,dif_pos hy] at h
  have b : (e ⟨x,hx⟩).val = (e ⟨y,hy⟩).val := by exact_mod_cast h
  exact congrArg Subtype.val (e.injective (Fin.ext b))

lemma profile_inj (gen : Generates A G) (hs : s ∈ A) (ht : t ∈ A)
    (e : full G s = full G t) : s = t := by
  have aux {y z : Finset n} (h : y ∈ A) (eq : full G y = full G z) : y ⊆ z := by
    intro p hp
    obtain ⟨v,hv,pv,sub⟩ := gen.2 _ h _ hp
    have m : v ∈ full G y := mem_filter.mpr ⟨hv,sub⟩
    rw [eq] at m
    exact (mem_filter.mp m).2 pv
  exact Subset.antisymm (aux hs e) (aux ht e.symm)

lemma profile_info (gen : Generates A G) : info A (full G) = massLog A := by
  have each (s) (hs : s ∈ A) : log (count A (full G) (full G s)) = 0 := by
    have eq : A.filter (fun t ↦ full G t = full G s) = {s} := by
      ext t
      rw [mem_filter,mem_singleton]
      exact ⟨fun h ↦ profile_inj gen h.1 hs h.2,by rintro rfl; exact ⟨hs,rfl⟩⟩
    simp [count,eq]
  rw [info,sum_congr rfl each,sum_const_zero,sub_zero]

def bit (Q : Finset n → Finset (Finset n) → ℝ)
    (G : Finset (Finset n)) (x s : Finset n) :=
  if x ∈ full G s then Q x (full G s) else 1-Q x (full G s)

def bitSum (Q : Finset n → Finset (Finset n) → ℝ)
    (G A : Finset (Finset n)) (x : Finset n) :=
  -(∑ s ∈ A, log (bit Q G x s))

lemma prior_bound (gen : Generates A G) (lab : Finset n → ℤ)
    (Q : Finset n → Finset (Finset n) → ℝ) (early : Earlier G lab Q)
    (pos : ∀ x ∈ G, ∀ Y, 0 < Q x Y ∧ Q x Y < 1) :
    massLog A ≤ ∑ x ∈ G, bitSum Q G A x := by
  let R := fun Y ↦ code G (fun x ↦ Q x Y) Y
  have pp (Y) : 0 < R Y := code_pos (fun x hx ↦ pos x hx Y)
  have est := info_bound A (full G) G.powerset
    (fun _ _ ↦ mem_powerset.mpr (filter_subset _ _)) R (fun Y _ ↦ (pp Y).le)
    (fun _ _ ↦ pp _) (earlier_sum G lab Q early).le
  have eq (s) (_ : s ∈ A) : log (R (full G s)) = ∑ x ∈ G, log (bit Q G x s) := by
    apply log_prod
    intro x hx
    obtain ⟨h,k⟩ := pos x hx (full G s)
    dsimp only
    split
    · exact h.ne'
    exact (sub_pos.mpr k).ne'
  rw [profile_info gen,sum_congr rfl eq,sum_comm] at est
  simpa only [bitSum,sum_neg_distrib] using est

def chance (A : Finset (Finset n)) (x : Finset n) : ℝ :=
  ((A.filter (x ⊆ ·)).card:ℝ) / A.card

def neighbors (G : Finset (Finset n)) (x : Finset n) :=
  G.filter fun y ↦ y ≠ x ∧ ¬ Disjoint x y

def best (A G : Finset (Finset n)) (x y : Finset n) :=
  y ∈ neighbors G x ∧ ∀ z ∈ neighbors G x, chance A z ≤ chance A y

lemma chance_formula (ne : A.Nonempty) (x : Finset n) :
    chance A x * A.card = ((A.filter (x ⊆ ·)).card:ℝ) := by
  have h : (0:ℝ) < A.card := by exact_mod_cast card_pos.mpr ne
  exact div_mul_cancel₀ _ h.ne'

lemma chance_pos (gen : Generates A G) (hx : x ∈ G) : 0 < chance A x := by
  have e : (A.filter (x ⊆ ·)).Nonempty := ⟨x,mem_filter.mpr ⟨gen.1 hx,Subset.rfl⟩⟩
  exact div_pos (Nat.cast_pos.mpr (card_pos.mpr e))
    (Nat.cast_pos.mpr (card_pos.mpr ⟨x,gen.1 hx⟩))

lemma exists_best (gen : Generates A G) (uc : IsUnionClosed A) (rare : Rare A)
    (hx : x ∈ G) (ok : Protected G x) : ∃ y, best A G x y := by
  have pos : (neighbors G x).Nonempty := by
    by_contra no
    obtain ⟨p,hp⟩ := protected_nonempty ok
    have dis {s} (h : s ∈ A.filter (p ∉ ·)) : Disjoint x s := by
      obtain ⟨hs,ps⟩ := mem_filter.mp h
      by_contra ne
      obtain ⟨q,hq,qs⟩ := not_disjoint_iff.mp ne
      obtain ⟨y,hy,qy,ys⟩ := gen.2 s hs q qs
      have d : y ≠ x := by rintro rfl;exact ps (ys hp)
      exact no ⟨y,mem_filter.mpr ⟨hy,d,not_disjoint_iff.mpr ⟨q,hq,qy⟩⟩⟩
    have h : (A.filter (p ∉ ·)).card ≤ (A.filter (p ∈ ·)).card := by
      apply card_le_card_of_injOn (fun s ↦ s ∪ x)
      · exact fun s m ↦ mem_filter.mpr
          ⟨uc s (mem_filter.mp m).1 x (gen.1 hx),mem_union_right _ hp⟩
      intro s hs t ht eq
      have restore {z} (m : z ∈ A.filter (p ∉ ·)) : (z ∪ x) \ x = z := by
        ext q
        by_cases qz : q ∈ z
        · have qx : q ∉ x := fun h ↦ disjoint_left.mp (dis m) h qz
          simp [qz,qx]
        simp [qz]
      exact (restore hs).symm.trans ((congrArg (· \ x) eq).trans (restore ht))
    have a := card_filter_add_card_filter_not (s:=A) (fun s ↦ p ∈ s)
    have bad := rare p
    omega
  exact exists_max_image (neighbors G x) (chance A) pos

lemma choose_best (gen : Generates A G) (uc : IsUnionClosed A) (rare : Rare A)
    (ok : ∀ x ∈ G, Protected G x) : ∃ F : Finset n → Finset n, ∀ x ∈ G, best A G x (F x) := by
  have h : ∀ x ∈ G, ∃ y, best A G x y := fun x hx ↦ exists_best gen uc rare hx (ok x hx)
  choose! F f using h
  exact ⟨F,f⟩

def trunc (a : ℝ) := min (1/4:ℝ) a

def amount (A : Finset (Finset n)) (x : Finset n) :=
  Real.sqrt (trunc (chance A x))

lemma trunc_pos {z : ℝ} (h : 0 < z) : 0 < trunc z :=
  lt_min (by norm_num) h

lemma trunc_bound (z : ℝ) : trunc z ≤ 1/4 := min_le_left _ _

lemma amount_range (gen : Generates A G) (hx : x ∈ G) :
    0 < amount A x ∧ amount A x ≤ 1/2 := by
  have h := trunc_pos (chance_pos gen hx)
  exact ⟨sqrt_pos.mpr h,(Real.sqrt_le_iff).mpr
    ⟨by norm_num,by linarith [trunc_bound (chance A x)]⟩⟩

lemma amount_sq (gen : Generates A G) (hx : x ∈ G) :
    (amount A x)^2 = trunc (chance A x) :=
  Real.sq_sqrt (trunc_pos (chance_pos gen hx)).le

lemma amount_le (h : best A G x y) (hp : p ∈ x) {z} (hz : z ∈ others G x p) :
    amount A z ≤ amount A y := by
  obtain ⟨ne,m⟩ := mem_erase.mp hz
  obtain ⟨g,k⟩ := mem_filter.mp m
  exact Real.sqrt_le_sqrt (min_le_min le_rfl (h.2 z
    (mem_filter.mpr ⟨g,ne,not_disjoint_iff.mpr ⟨p,hp,k⟩⟩)))
end
end FranklSource
#print axioms FranklSource.prior_bound
