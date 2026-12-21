import FiveRootShare
import FiveReserve
import FiveReduce
import FiveCharge

/-!
# Reduction to two inequalities on marked intersection-closed families

The two finite statements have no reference to A or G. In the rooted
case only the two extreme admissible divisors are needed.
-/

namespace FranklFive
open Finset UnionClosed FranklGraph FranklTransversal FranklFour
noncomputable section
open scoped Classical
variable {n : Type*} [DecidableEq n] {A G Y : Finset (Finset n)}
  {P x t U D : Finset n} {h : n → n} {p : n} {k : ℕ}
  {w : n → Finset n → Finset n → ℚ}

lemma root_term (c : Base A G P h) (fl : Flow A G P w)
    (gx : x ∈ G) (ht : t ∈ outputs A x)
    (ny : (Rest (rows A x t)).Nonempty) (nr : (roots x (rows A x t)).Nonempty)
    (same : (Proper (rows A x t) x).Nonempty → ∀ p ∈ x, Seen A x t p →
      (fans A G t p).card = k)
    (triv : ¬(Proper (rows A x t) x).Nonempty → k = 1)
    (pk : 1 ≤ k) (px : p ∈ x) :
    (k : ℚ) * share A G P w x t p ≤ rootLine x (rows A x t) (x \ P) (priv G x) p := by
  have pt := (outputs_mem.mp ht).2 px
  have htop := row_top px ht
  have hl : p ∈ lost x (rows A x t) ↔ Seen A x t p :=
    mem_filter.trans ((and_iff_right px).trans (row_seen pt).symm)
  have hm := root_price c fl gx ht px ny nr
  have hlk : p ∈ lost x (rows A x t) ∧ {p} ∉ rows A x t ↔ Seen A x t p ∧ Locked A p t :=
    by simp [hl,htop,Locked,pt]
  by_cases seen : Seen A x t p
  · have rawle : raw A G P w t p ≤ rootLine x (rows A x t) (x \ P) (priv G x) p := by
      simp only [raw,rootLine,hlk,seen,true_and,point_rate G P px,point_toll P px,point_top px ht]
      exact add_le_add (sub_le_sub hm le_rfl) le_rfl
    rw [share,if_pos seen]
    by_cases np : (Proper (rows A x t) x).Nonempty
    · have nz : (k : ℚ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
      rw [same np p px seen,mul_div_cancel₀ _ nz]
      exact rawle
    have top := bare_root_top (c.valid gx ⟨p,px⟩ ht) ny nr np (hl.mpr seen)
    have hn : 1 ≤ ((fans A G t p).card : ℚ) := by
      exact_mod_cast (show 1 ≤ (fans A G t p).card from fan_pos gx px (outputs_mem.mp ht).2 seen)
    have hpos : 0 ≤ rootLine x (rows A x t) (x \ P) (priv G x) p := by
      simp only [rootLine,top,not_true_eq_false,and_false,if_false,sub_zero,vtop,if_true]
      unfold ask rate toll
      split_ifs <;> positivity
    rw [triv np,Nat.cast_one,one_mul,div_le_iff₀ (by linarith only [hn] :
      (0:ℚ) < (fans A G t p).card)]
    exact rawle.trans (le_mul_of_one_le_right hpos hn)
  have notop : {p} ∉ rows A x t := fun e =>
    seen (sees_top (outputs_mem.mp ht).2 px (htop.mp e))
  simp only [share,mul_zero,rootLine,hl,seen,false_and,if_false,sub_zero,vtop,
    if_neg notop,mul_zero,add_zero]
  unfold ask rate
  split_ifs <;> positivity

lemma root_bound (c : Base A G P h) (fl : Flow A G P w)
    (gx : x ∈ G) (ht : t ∈ outputs A x)
    (ny : (Rest (rows A x t)).Nonempty) (nr : (roots x (rows A x t)).Nonempty) :
    ∃ k, Divisor x (rows A x t) (priv G x) k ∧
      (k : ℚ) * (∑ p ∈ x, piece A G P w (multiplier G P h) x t p) ≤
        rootScore x (rows A x t) (x \ P) (priv G x) h k := by
  obtain ⟨k,hk,same,triv⟩ := root_divisor c gx ht ny nr
  refine ⟨k,hk,?_⟩
  rw [mul_sum,rootScore]
  refine sum_le_sum fun p px => ?_
  rw [point_piece P h px ht,mul_add]
  exact add_le_add_left (root_term c fl gx ht ny nr same triv hk.pos px) _

lemma empty_rest (_c : Base A G P h) (_gx : x ∈ G) (ht : t ∈ outputs A x)
    (e : ¬(Rest (rows A x t)).Nonempty) (w : n → Finset n → Finset n → ℚ) :
    (∑ p ∈ x, piece A G P w (multiplier G P h) x t p) ≤ 0 := by
  have he : rows A x t = {∅} := by
    apply Subset.antisymm _ (singleton_subset_iff.mpr (row_zero ht))
    intro y hy
    exact mem_singleton.mpr (by_contra fun g => e ⟨_,mem_erase.mpr ⟨g,hy⟩⟩)
  refine sum_nonpos fun p px => ?_
  have seen : ¬ Seen A x t p := by
    rw [row_seen ((outputs_mem.mp ht).2 px),he,SeenIn]
    simp
  have hn := multiplier_nonneg G P h x p
  rw [piece,share,if_neg seen,←row_spread ((outputs_mem.mp ht).2 px),←row_pairs px ht,he]
  simpa [spread,pairs,Finset.filter_singleton] using hn

lemma divisor_extremes (hk : Divisor x Y D k) (v1 : rootScore x Y U D h 1 ≤ 0)
    (v3 : (lost x Y).card ≠ 5 → D = ∅ → rootScore x Y U D h 3 ≤ 0) :
    rootScore x Y U D h k ≤ 0 := by
  by_cases h1 : k = 1
  · exact h1 ▸ v1
  have h3 := v3 (fun he => h1 (hk.full he)) (not_nonempty_iff_eq_empty.mp fun ne => h1 (hk.own ne))
  have kp := hk.pos
  have kh := hk.high
  have e : k = 2 ∨ k = 3 := by omega
  rcases e with rfl|rfl
  · unfold rootScore at *
    simp only [sum_add_distrib,←mul_sum] at *
    norm_num at *
    linarith only [v1,h3]
  exact h3

def RootInequality (n : Type*) [DecidableEq n] : Prop :=
  ∀ (x : Finset n) (Y : Finset (Finset n)) (U D : Finset n) (h : n → n),
    Valid x Y U D h → (Rest Y).Nonempty → (roots x Y).Nonempty →
    rootScore x Y U D h 1 ≤ 0 ∧ ((lost x Y).card ≠ 5 → D = ∅ → rootScore x Y U D h 3 ≤ 0)

def FreeInequality (n : Type*) [DecidableEq n] : Prop :=
  ∀ (x : Finset n) (Y : Finset (Finset n)) (U : Finset n) (h : n → n),
    Valid x Y U ∅ h → roots x Y = ∅ → freeScore x Y U h ≤ 0

theorem from_cells [Nonempty n] (ri : RootInequality n) (fi : FreeInequality n)
    (hne : A ≠ {∅}) (uc : IsUnionClosed A) (gen : Generates A G)
    (small : SizeBound G 5) (mult : Multiplicity G 4) :
    ∃ i, (1 / 2 : ℚ) * A.card ≤ (A.filter (i ∈ ·)).card := by
  refine five_half ?_ hne uc gen small mult
  intro B H P h c
  obtain ⟨w,flow⟩ := c.flow
  have pos := pieces_positive c flow (multiplier H P h)
    (fun _ _ _ _ => multiplier_nonneg _ _ _ _ _)
  refine pos.not_ge (sum_nonpos fun x gx => sum_nonpos fun t ht => ?_)
  by_cases ne : x.Nonempty
  · have v := c.valid gx ne ht
    by_cases ny : (Rest (rows B x t)).Nonempty
    · by_cases nr : (roots x (rows B x t)).Nonempty
      · obtain ⟨k,hk,le⟩ := root_bound c flow gx ht ny nr
        obtain ⟨h1,h3⟩ := ri _ _ _ _ _ v ny nr
        have hn : (0:ℚ) < k := by exact_mod_cast (show 0 < k from hk.pos)
        exact nonpos_of_mul_nonpos_right (le.trans (divisor_extremes hk h1 h3)) hn
      have hr := not_nonempty_iff_eq_empty.mp nr
      rw [free_uniform c gx ht hr] at v
      exact (free_bound c flow gx ht hr).trans (fi _ _ _ _ v hr)
    exact empty_rest c gx ht ny w
  rw [not_nonempty_iff_eq_empty.mp ne,sum_empty]

end
end FranklFive
#print axioms FranklFive.from_cells
