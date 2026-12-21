import GraphResidual

/-!
# A weighted residual criterion for union-closed families

The bound uses the incidence of the generators, with no requirement
on the number of generators through any point. Each generator may
assign its own weights to its points.
-/
namespace FranklWeights
open Finset UnionClosed FranklGraph FranklLinear FranklResidual
variable {n : Type*} [DecidableEq n] {A G : Finset (Finset n)}
variable {s t u v w x Q : Finset n} {i j p : n}
noncomputable section
open scoped Classical

abbrev Weights (n : Type*) := Finset n → n → ℕ

def mass (W : Weights n) (u s : Finset n) := ∑ i ∈ s, W u i

def pressure (W : Weights n) (x Q y : Finset n) :=
  mass W y y - 2 * mass W y ((x ∩ y) \ Q)

/-- For every nonempty residual Q in x the sum of positive parts
of the deficits at all possible parents must fit into twice the
weight of the complement of Q in x. -/
def Fits (W : Weights n) (G : Finset (Finset n)) :=
  ∀ x ∈ G, ∀ Q ⊆ x, Q.Nonempty →
    (∑ y ∈ G.filter (fun y ↦ y ≠ x ∧ Q ⊆ y), pressure W x Q y) ≤
      2 * mass W x (x \ Q)

def multiplier (G : Finset (Finset n)) (u s : Finset n) :=
  if Fresh G u s then 2 else 1

def revenue (W : Weights n) (G : Finset (Finset n)) (u s : Finset n) :=
  if Clean G u s ∧ (u \ s).Nonempty then multiplier G u s * mass W u (u ∩ s) else 0

def deficit (W : Weights n) (G : Finset (Finset n)) (u s : Finset n) :=
  if Clean G u s then 0 else mass W u (u \ s) - mass W u (u ∩ s)

def score (W : Weights n) (G : Finset (Finset n)) (u s : Finset n) :=
  mass W u (u.filter fun i ↦ Regular G u i s) +
  mass W u (u.filter fun i ↦ Double G u i s) +
  mass W u (u.filter fun i ↦ PartialRow u i s)

variable {W : Weights n}

lemma split_mass (W : Weights n) (u s : Finset n) :
    mass W u (u \ s) + mass W u (u ∩ s) = mass W u u := by
  unfold mass
  rw [← sum_union,sdiff_union_inter]
  exact disjoint_left.mpr (fun _ h k ↦ (mem_sdiff.mp h).2 (mem_inter.mp k).2)

lemma score_bound (W : Weights n) (G : Finset (Finset n)) (u s : Finset n) :
    mass W u (u \ s) + revenue W G u s ≤ score W G u s + deficit W G u s := by
  by_cases pos : (u \ s).Nonempty
  · have miss := sdiff_nonempty.mp pos
    have part : (u.filter fun i ↦ PartialRow u i s) = u ∩ s := by
      ext
      simp [PartialRow,miss]
    unfold score
    rw [part]
    by_cases c : Clean G u s
    · have reg : (u.filter fun i ↦ Regular G u i s) = u \ s := by
        ext
        simp [Regular,c]
      rw [reg,revenue,if_pos ⟨c,pos⟩]
      by_cases f : Fresh G u s
      · have dbl : (u.filter fun i ↦ Double G u i s) = u ∩ s := by
          ext
          simp [Double,miss,f]
        rw [dbl,multiplier,if_pos f]
        omega
      rw [multiplier,if_neg f,one_mul]
      omega
    rw [revenue,if_neg (by tauto),deficit,if_neg c]
    omega
  have e := not_nonempty_iff_eq_empty.mp pos
  simp [revenue,e,mass]

omit [DecidableEq n] in
lemma mass_swap (W : Weights n) (A : Finset (Finset n)) (u : Finset n)
    (P : n → Finset n → Prop) [∀ i, DecidablePred (P i)]
    [∀ s, DecidablePred (fun i ↦ P i s)] :
    (∑ s ∈ A, mass W u (u.filter fun i ↦ P i s)) = ∑ i ∈ u, W u i * (A.filter (P i)).card := by
  simp only [mass,sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [← sum_filter,sum_const,smul_eq_mul,mul_comm]

lemma score_sum (W : Weights n) (G A : Finset (Finset n)) (u : Finset n) :
    (∑ s ∈ A, score W G u s) =
      ∑ i ∈ u, W u i * ((A.filter (Regular G u i)).card +
        (A.filter (Double G u i)).card + (A.filter (PartialRow u i)).card) := by
  simp only [score,sum_add_distrib,Nat.mul_add]
  rw [mass_swap W A u (Regular G u),mass_swap W A u (Double G u),mass_swap W A u (PartialRow u)]

lemma absent_sum (W : Weights n) (A : Finset (Finset n)) (u : Finset n) :
    (∑ s ∈ A, mass W u (u \ s)) = ∑ i ∈ u, W u i * (A.filter (i ∉ ·)).card := by
  have e (s : Finset n) : (u.filter fun i ↦ i ∉ s) = u \ s := by ext; simp
  simpa only [e] using mass_swap W A u (fun i s ↦ i ∉ s)

def transfer (W : Weights n) (G : Finset (Finset n)) (s x u : Finset n) :=
  if Clean G x s ∧ Parent s x u then multiplier G x s * deficit W G u s else 0

lemma deficit_le_pressure (W : Weights n) (G : Finset (Finset n)) (s x u : Finset n) :
    deficit W G u s ≤ pressure W x (x \ s) u := by
  have sub : (x ∩ u) \ (x \ s) ⊆ u ∩ s := by
    intro i hi
    obtain ⟨h,k⟩ := mem_sdiff.mp hi
    obtain ⟨ix,iu⟩ := mem_inter.mp h
    exact mem_inter.mpr ⟨iu,by by_contra e; exact k (mem_sdiff.mpr ⟨ix,e⟩)⟩
  have h : mass W u ((x ∩ u) \ (x \ s)) ≤ mass W u (u ∩ s) :=
    sum_le_sum_of_subset_of_nonneg sub (by intros; omega)
  unfold deficit pressure
  have t := split_mass W u s
  split <;> omega

lemma transfer_le (fit : Fits W G) (s : Finset n) (hx : x ∈ G) :
    (∑ u ∈ G, transfer W G s x u) ≤ 2 * revenue W G x s := by
  by_cases good : Clean G x s ∧ (x \ s).Nonempty
  · let R := fun u ↦ u ≠ x ∧ x \ s ⊆ u
    have one (u) (_ : u ∈ G) :
        transfer W G s x u ≤ multiplier G x s *
          (if R u then pressure W x (x \ s) u else 0) := by
      unfold transfer
      split
      · next h =>
          rw [if_pos (show R u from ⟨Ne.symm h.2.ne,h.2.sub⟩)]
          exact Nat.mul_le_mul_left _ (deficit_le_pressure _ _ _ _ _)
      exact Nat.zero_le _
    have bound := sum_le_sum one
    rw [← mul_sum,← sum_filter] at bound
    have e : x \ (x \ s) = x ∩ s := by ext; simp
    have cap := fit _ hx _ sdiff_subset good.2
    rw [e] at cap
    rw [revenue,if_pos good,mul_left_comm]
    exact bound.trans (Nat.mul_le_mul_left _ cap)
  have zero (u : Finset n) : transfer W G s x u = 0 :=
    if_neg (fun h ↦ good ⟨h.1,h.2.1⟩)
  simp [zero]

lemma covered (W : Weights n) (G : Finset (Finset n)) (u s : Finset n) :
    2 * deficit W G u s ≤ ∑ x ∈ G, transfer W G s x u := by
  by_cases c : Clean G u s
  · simp [deficit,c]
  obtain ⟨x,hx,clean,parent⟩ := clean_below c
  have bound (y) (h : Clean G y s ∧ Parent s y u) :
      deficit W G u s ≤ transfer W G s y u := by
    rw [transfer,if_pos h,multiplier]
    split <;> omega
  by_cases f : Fresh G x s
  · have h := single_le_sum (f:=fun y ↦ transfer W G s y u) (fun _ _ ↦ Nat.zero_le _) hx
    rwa [transfer,if_pos ⟨clean,parent⟩,multiplier,if_pos f] at h
  have no : ¬ ∀ y ∈ G, y \ s = x \ s → y = x := fun a ↦ f ⟨clean,a⟩
  push Not at no
  obtain ⟨y,hy,e,ne⟩ := no
  have same : Clean G y s ∧ Parent s y u := by
    unfold Clean Parent
    rw [e]
    exact ⟨clean,parent⟩
  have h := single_le_sum (f:=fun v ↦ transfer W G s v u)
    (fun _ _ ↦ Nat.zero_le _) (mem_erase.mpr ⟨ne,hy⟩)
  have j := add_sum_erase G (fun v ↦ transfer W G s v u) hx
  have l := bound x ⟨clean,parent⟩
  have r := bound y same
  omega

lemma revenue_ge (fit : Fits W G) (s : Finset n) :
    (∑ u ∈ G, deficit W G u s) ≤ ∑ x ∈ G, revenue W G x s := by
  have a := sum_le_sum (s:=G) (fun u _ ↦ covered W G u s)
  have b := sum_le_sum (s:=G) (fun x hx ↦ transfer_le fit s hx)
  rw [← mul_sum,sum_comm] at a
  rw [← mul_sum] at b
  omega

lemma score_lt (gen : Generates A G) (uc : IsUnionClosed A) (rare : Rare A)
    (nonzero : ∃ u ∈ G, ∃ i ∈ u, 0 < W u i) :
    (∑ u ∈ G, ∑ s ∈ A, score W G u s) < ∑ u ∈ G, ∑ s ∈ A, mass W u (u \ s) := by
  let L := fun u i ↦
    (A.filter (Regular G u i)).card + (A.filter (Double G u i)).card +
      (A.filter (PartialRow u i)).card
  let R := fun i ↦ (A.filter (i ∉ ·)).card
  have each (u) (hu : u ∈ G) (i) (iu : i ∈ u) : L u i < R i := by
    have h := row_bound gen uc hu iu
    have b := rare i
    have e := card_filter_add_card_filter_not (s:=A) (i ∈ ·)
    unfold L R
    omega
  have weak (u) (hu : u ∈ G) (i) (iu : i ∈ u) :
      W u i * L u i ≤ W u i * R i :=
    Nat.mul_le_mul_left _ (each u hu i iu).le
  simp only [score_sum,absent_sum]
  refine sum_lt_sum (fun u hu ↦ sum_le_sum (weak u hu)) ?_
  obtain ⟨u,hu,i,iu,pos⟩ := nonzero
  exact ⟨u,hu,sum_lt_sum (weak u hu) ⟨i,iu,Nat.mul_lt_mul_of_pos_left (each u hu i iu) pos⟩⟩

/-- Rank-independent sufficient condition involving only the generating
subfamily and a nonnegative integer weight on each incident pair. -/
theorem weighted_half (uc : IsUnionClosed A) (gen : Generates A G) (fit : Fits W G)
    (nonzero : ∃ u ∈ G, ∃ i ∈ u, 0 < W u i) :
    ∃ i : n, (1 / 2 : ℚ) * #A ≤ #{x ∈ A | i ∈ x} := by
  by_contra! bad
  have rare : Rare A := by
    intro i
    have h : 2*((A.filter (i ∈ ·)).card:ℚ) < A.card := by linarith [bad i]
    exact_mod_cast h
  have low := score_lt gen uc rare nonzero
  have cap := sum_le_sum (s:=A) (fun s _ ↦ revenue_ge fit s)
  have high := sum_le_sum (s:=A)
    (fun s _ ↦ sum_le_sum (s:=G) (fun u _ ↦ score_bound W G u s))
  simp only [sum_add_distrib] at high
  rw [sum_comm,sum_comm (s:=G) (f:=fun u s ↦ mass W u (u \ s))] at low
  omega

def unitWeight : Weights n := fun _ _ ↦ 1

omit [DecidableEq n] in
lemma one_mass (u s : Finset n) : mass unitWeight u s = s.card := by
  simp [mass,unitWeight]

/-- Unit weights suffice when all pairwise overlaps are large enough
and common residuals are shared by sufficiently few generators. -/
lemma fit_of_codegrees (gap : Finset n → ℕ)
    (overlap : ∀ x ∈ G, ∀ y ∈ G, x ≠ y → y.card ≤ 2*(x ∩ y).card + gap x)
    (common : ∀ x ∈ G, ∀ Q ⊆ x, Q.Nonempty →
      (2*Q.card + gap x) * (G.filter (Q ⊆ ·)).card ≤ 2*x.card + gap x) :
    Fits unitWeight G := by
  intro x hx Q sub ne
  let H := G.filter fun y ↦ y ≠ x ∧ Q ⊆ y
  have one (y) (hy : y ∈ H) : pressure unitWeight x Q y ≤ 2*Q.card + gap x := by
    obtain ⟨gy,ny,sy⟩ := mem_filter.mp hy
    have h := overlap _ hx _ gy (Ne.symm ny)
    have e := card_sdiff_add_card_eq_card (subset_inter sub sy)
    rw [pressure,one_mass,one_mass]
    omega
  have cap := sum_le_sum one
  rw [sum_const,smul_eq_mul,mul_comm] at cap
  have eq : G.filter (Q ⊆ ·) = insert x H := by
    ext y
    by_cases h : y = x
    · subst y
      simp [hx,sub]
    simp [H,h]
  have xn : x ∉ H := by simp [H]
  have h := common _ hx _ sub ne
  rw [eq,card_insert_of_notMem xn,Nat.mul_add,mul_one] at h
  have t := card_sdiff_add_card_eq_card sub
  rw [one_mass]
  exact cap.trans (by omega)

theorem codegree_half (uc : IsUnionClosed A) (gen : Generates A G)
    (ne : ∃ x ∈ G, x.Nonempty) (gap : Finset n → ℕ)
    (overlap : ∀ x ∈ G, ∀ y ∈ G, x ≠ y → y.card ≤ 2*(x ∩ y).card + gap x)
    (common : ∀ x ∈ G, ∀ Q ⊆ x, Q.Nonempty →
      (2*Q.card + gap x) * (G.filter (Q ⊆ ·)).card ≤ 2*x.card + gap x) :
    ∃ i : n, (1 / 2 : ℚ) * #A ≤ #{x ∈ A | i ∈ x} := by
  obtain ⟨x,hx,i,hi⟩ := ne
  exact weighted_half uc gen (fit_of_codegrees gap overlap common) ⟨x,hx,i,hi,Nat.zero_lt_one⟩
end
end FranklWeights
#print axioms FranklWeights.weighted_half
#print axioms FranklWeights.codegree_half
