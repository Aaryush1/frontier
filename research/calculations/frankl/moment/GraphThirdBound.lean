import GraphMoment

/-!
# Triple codegree and incidence multiplicity

Distinct pairs may occur together in arbitrarily many generators.
Only the incidence ratio between a triple and a point is constrained.
-/

namespace FranklMoment
open Finset UnionClosed FranklGraph FranklLinear FranklTransversal
noncomputable section
open scoped Classical

variable {n : Type*} [DecidableEq n] {A G : Finset (Finset n)}
    {B Y x : Finset n} {p : n} {k D : ℕ}

def Uniform (G : Finset (Finset n)) : Prop :=
  ∀ x ∈ G, ∀ p ∈ x, ∀ Y ⊆ x.erase p,
    (∑ z ∈ col G p, (2:ℕ)^((Y ∩ z).card)) ≤ (Y.card+1)*(col G p).card

def equal (G : Finset (Finset n)) (p : n) (_ : Finset n) : ℚ :=
  1 / (col G p).card

lemma equal_price (gx : x ∈ G) (px : p ∈ x) : price G (equal G) p = 1 := by
  have h : 0 < (col G p).card := card_pos.mpr ⟨x,mem_filter.mpr ⟨gx,px⟩⟩
  have pos : (0:ℚ) < (col G p).card := by exact_mod_cast h
  change (∑ _ ∈ col G p, 1 / ((col G p).card : ℚ)) = 1
  rw [sum_const,nsmul_eq_mul,mul_div_cancel₀ _ pos.ne']

lemma Uniform.fits (u : Uniform G) : Fits G (equal G) := by
  refine ⟨fun _ _ _ => by unfold equal; positivity,?_⟩
  intro x gx B bx p pb
  have px := bx pb
  have pos : 0 < (col G p).card := card_pos.mpr ⟨x,mem_filter.mpr ⟨gx,px⟩⟩
  have pos' : (0:ℚ) < (col G p).card := by exact_mod_cast pos
  have eq : (∑ q ∈ B, price G (equal G) q) = (B.card : ℚ) := by
    rw [sum_congr rfl (g:=fun _ => (1:ℚ)) (fun q hq => equal_price gx (bx hq))]
    simp
  have proj (z : Finset n) (hz : z ∈ col G p) :
      ((B.erase p) ∩ z).card = (B ∩ z).card-1 := by
    have e : B.erase p ∩ z = (B ∩ z).erase p := by ext; simp
    rw [e,card_erase_of_mem (mem_inter.mpr ⟨pb,(mem_filter.mp hz).2⟩)]
  have h := u _ gx _ px _ (erase_subset_erase p bx)
  rw [sum_congr rfl (g:=fun z => (2:ℕ)^((B ∩ z).card-1)) (fun z hz => by rw [proj z hz]),
    card_erase_add_one pb] at h
  simp only [equal,eq,←mul_sum]
  rw [div_mul_eq_mul_div,one_mul,div_le_iff₀ pos']
  exact_mod_cast h

lemma active_some [Nonempty n] (ha : A ≠ {∅}) (rare : Rare A) :
    (Active A).Nonempty := by
  by_contra no
  obtain ⟨i⟩ := ‹Nonempty n›
  obtain ⟨t,ht⟩ := card_pos.mp (Nat.zero_lt_of_lt (rare i))
  have emp (s) (hs : s ∈ A) : s = ∅ := by
    by_contra e
    obtain ⟨p,hp⟩ := nonempty_iff_ne_empty.mpr e
    exact no ⟨p,mem_biUnion.mpr ⟨s,hs,hp⟩⟩
  exact ha (Subset.antisymm (fun _ m ↦ mem_singleton.mpr (emp _ m))
    (singleton_subset_iff.mpr ((emp _ ht) ▸ ht)))

theorem uniform_half [Nonempty n] (ha : A ≠ {∅}) (uc : IsUnionClosed A)
    (gen : Generates A G) (u : Uniform G) :
    ∃ i : n, (1 / 2 : ℚ) * #A ≤ #{x ∈ A | i ∈ x} := by
  by_contra! bad
  have rare : Rare A := by
    intro i
    have b : 2*((A.filter (i ∈ ·)).card:ℚ) < A.card := by linarith [bad i]
    exact_mod_cast b
  obtain ⟨p,hp⟩ := active_some ha rare
  obtain ⟨t,ht,pt⟩ := mem_biUnion.mp hp
  obtain ⟨x,gx,px,_⟩ := gen.2 _ ht _ pt
  have h : 0 < price G (equal G) p := by rw [equal_price gx px]; norm_num
  obtain ⟨i,hi⟩ := moment_half uc gen u.fits ⟨p,hp,h⟩
  exact (bad i).not_ge hi

omit [DecidableEq n] in
lemma pair_step (j : ℕ) (h : 2 ≤ j) :
    (2^j-2)*(j+1) ≤ (2^(j+1)-2)*(j-1) := by
  by_cases e : j = 2
  · subst j;decide
  obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le (show 3 ≤ j by omega)
  rw [add_comm] at hm
  rw [hm]
  have h2 : (2:ℕ) ≤ 2^(m+3) := by
    exact Nat.le_trans (by decide : 2 ≤ 2^3) (Nat.pow_le_pow_right (by decide) (by omega))
  have he : (2:ℕ)^(m+3+1)-2 = 2*(2^(m+3)-2)+2 := by rw [pow_succ];omega
  rw [he,show m+3-1=m+2 by omega]
  nlinarith [Nat.zero_le ((2^(m+3)-2)*m)]

omit [DecidableEq n] in
lemma pair_next (j : ℕ) (h : 2 ≤ j) :
    (2^j-2)*(j+1).choose 2 ≤ (2^(j+1)-2)*j.choose 2 := by
  apply le_of_mul_le_mul_right _ (by decide : 0 < (2:ℕ))
  simp only [Nat.choose_two_right,mul_assoc,Nat.div_two_mul_two_of_even (Nat.even_mul_pred_self _)]
  rw [Nat.add_sub_cancel]
  nlinarith only [Nat.mul_le_mul_left j (pair_step j h)]

omit [DecidableEq n] in
lemma pair_curve {i j : ℕ} (hi : 2 ≤ i) (ij : i ≤ j) :
    (2^i-2)*j.choose 2 ≤ (2^j-2)*i.choose 2 := by
  induction j, ij using Nat.le_induction with
  | base => exact le_rfl
  | succ j ij ih =>
    apply le_of_mul_le_mul_right _ (Nat.choose_pos (hi.trans ij))
    nlinarith only [Nat.mul_le_mul_right ((j+1).choose 2) ih,
      Nat.mul_le_mul_right (i.choose 2) (pair_next j (hi.trans ij))]

omit [DecidableEq n] in
lemma one_curve {i j : ℕ} (hi : 2 ≤ i) (ij : i ≤ j) :
    (2^i-2)*(j-1) ≤ (2^j-2)*(i-1) := by
  induction j, ij using Nat.le_induction with
  | base => exact le_rfl
  | succ j ij ih =>
    apply le_of_mul_le_mul_right _ (show 0 < j-1 by omega)
    rw [Nat.add_sub_cancel]
    have hh := (Nat.mul_le_mul_left (2^j-2) (Nat.le_succ j)).trans (pair_step j (hi.trans ij))
    nlinarith only [Nat.mul_le_mul_right j ih,Nat.mul_le_mul_right (i-1) hh]

omit [DecidableEq n] in
lemma scaled_triple {i j c r : ℕ} (hi : 2 ≤ i) (ij : i ≤ j)
    (h : (2^j-2)*c ≤ (j-1)*r) :
    (2^i-2)*c ≤ (i-1)*r := by
  apply le_of_mul_le_mul_left _ (show 0 < j-1 by omega)
  nlinarith only [Nat.mul_le_mul_right c (one_curve hi ij),Nat.mul_le_mul_left (i-1) h]

omit [DecidableEq n] in
lemma pair_upper {i j : ℕ} (ij : i ≤ j) :
    2^i*j.choose 2 ≤ 2*j.choose 2 + (2^j-2)*i.choose 2 := by
  by_cases hi : 2 ≤ i
  · have ge : 2 ≤ 2^i := le_trans (by decide : 2 ≤ (2:ℕ)^2)
      (Nat.pow_le_pow_right (by decide) hi)
    calc
      _ = 2*j.choose 2 + (2^i-2)*j.choose 2 := by rw [←add_mul,Nat.add_sub_of_le ge]
      _ ≤ _ := Nat.add_le_add_left (pair_curve hi ij) _
  have e : 2^i ≤ 2 := by rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl <;> decide
  exact (Nat.mul_le_mul_right _ e).trans (Nat.le_add_right _ _)

def below (G : Finset (Finset n)) (p : n) (Q : Finset n) :=
  (col G p).filter (Q ⊆ ·)

lemma pair_count (G : Finset (Finset n)) (p : n) (Y : Finset n) :
    (∑ z ∈ col G p, (Y ∩ z).card.choose 2) = ∑ Q ∈ powersetCard 2 Y, (below G p Q).card := by
  have eq (z : Finset n) :
      powersetCard 2 (Y ∩ z) = (powersetCard 2 Y).filter (· ⊆ z) := by
    ext Q
    simp only [mem_filter,mem_powersetCard]
    exact ⟨fun h => ⟨⟨h.1.trans inter_subset_left,h.2⟩,h.1.trans inter_subset_right⟩,
      fun h => ⟨subset_inter h.1.1 h.2,h.1.2⟩⟩
  simp only [←card_powersetCard,eq,below,card_filter]
  exact sum_comm

def Sparse (G : Finset (Finset n)) : Prop :=
  ∀ x ∈ G, ∀ p ∈ x, ∀ Q ∈ powersetCard 2 (x.erase p),
    (2^(x.card-1)-2)*(below G p Q).card ≤ (x.card-2)*(col G p).card

lemma Sparse.uniform (h : Sparse G) : Uniform G := by
  intro x gx p px Y sub
  by_cases hi : 2 ≤ Y.card
  · have ij : Y.card ≤ x.card-1 := by
      rw [←card_erase_of_mem px]
      exact card_le_card sub
    have ne : 0 < Y.card.choose 2 := Nat.choose_pos hi
    have le (Q) (hq : Q ∈ powersetCard 2 Y) :
        (2^Y.card-2)*(below G p Q).card ≤ (Y.card-1)*(col G p).card := by
      have mem : Q ∈ powersetCard 2 (x.erase p) :=
        mem_powersetCard.mpr ⟨(mem_powersetCard.mp hq).1.trans sub,(mem_powersetCard.mp hq).2⟩
      apply scaled_triple hi ij
      rw [Nat.sub_sub]
      exact h x gx p px Q mem
    have count := sum_le_sum le
    rw [←mul_sum,←pair_count,sum_const,nsmul_eq_mul,card_powersetCard] at count
    apply le_of_mul_le_mul_right _ ne
    rw [sum_mul]
    refine le_trans (sum_le_sum fun z _ => pair_upper (show (Y ∩ z).card ≤ Y.card from
      card_le_card inter_subset_left)) ?_
    rw [sum_add_distrib,sum_const,nsmul_eq_mul,←mul_sum]
    have add : 2+(Y.card-1)=Y.card+1 := by omega
    rw [←add]
    nlinarith only [count]
  have e : 2^Y.card ≤ Y.card+1 := by
    rcases (show Y.card=0 ∨ Y.card=1 by omega) with e|e <;> rw [e] <;> decide
  have le (z : Finset n) (_ : z ∈ col G p) : (2:ℕ)^(Y ∩ z).card ≤ Y.card+1 :=
    (Nat.pow_le_pow_right (by decide) (card_le_card inter_subset_left)).trans e
  simpa [mul_comm] using sum_le_sum le

theorem sparse_half [Nonempty n] (ha : A ≠ {∅}) (uc : IsUnionClosed A)
    (gen : Generates A G) (h : Sparse G) :
    ∃ i : n, (1 / 2 : ℚ) * #A ≤ #{x ∈ A | i ∈ x} :=
  uniform_half ha uc gen h.uniform

/-- It is enough to check a single point-to-triple ratio for a size bound D. -/
theorem triple_half [Nonempty n] (ha : A ≠ {∅}) (uc : IsUnionClosed A)
    (gen : Generates A G) (small : ∀ x ∈ G, x.card ≤ D)
    (high : ∀ p ∈ Active A, ∀ Q : Finset n, Q.card = 2 → p ∉ Q →
      (2^(D-1)-2)*(below G p Q).card ≤ (D-2)*(col G p).card) :
    ∃ i : n, (1 / 2 : ℚ) * #A ≤ #{x ∈ A | i ∈ x} := by
  apply sparse_half ha uc gen
  intro x gx p px Q hq
  obtain ⟨sub,e⟩ := mem_powersetCard.mp hq
  have h₂ := card_le_card sub
  rw [e,card_erase_of_mem px] at h₂
  have ij := Nat.sub_le_sub_right (small x gx) 1
  have ap : p ∈ Active A := mem_biUnion.mpr ⟨x,gen.1 gx,px⟩
  have hn : p ∉ Q := fun h => notMem_erase _ _ (sub h)
  have cost := high p ap Q e hn
  rw [show x.card-2=x.card-1-1 by omega]
  exact scaled_triple h₂ ij (by rw [Nat.sub_sub];exact cost)

end
end FranklMoment
#print axioms FranklMoment.uniform_half
#print axioms FranklMoment.sparse_half
#print axioms FranklMoment.triple_half
