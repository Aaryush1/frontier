import MinimalCost

/-!
# Uniform height inequality with repetitions

The height loss depends on the number of distinct inputs. There is no
factor counting the monomials or the number of variables.
-/
noncomputable section
namespace Vocabulary
open Finset MvPolynomial
open scoped Classical

variable {σ ι K : Type} [Fintype ι] [Field K] [Algebra ℚ K]
  {g : Scale K} {φ : Poly σ →ₐ[ℚ] K} {w : Place → Weight σ}
  {u : ι → K} {F P : ι → Poly σ} {H S : ℝ} {X : K}

def cancel (P F : ι → Poly σ) (i j : ι) := F j * P i - F i * P j

lemma cancel_eval (i : ι) (hp : evaluate φ u P = 0) (hx : X = evaluate φ u F) :
    X * φ (P i) =
      evaluate φ (fun j : {j // j ≠ i} => u j.val) (fun j => cancel P F i j.val) := by
  rw [evaluate,skip_sum i (fun j => φ (cancel P F i j) * u j) (by simp [cancel])]
  have eq : (∑ j, φ (cancel P F i j) * u j) =
      evaluate φ u F * φ (P i) - φ (F i) * evaluate φ u P := by
    rw [evaluate,evaluate,sum_mul,mul_sum,← sum_sub_distrib]
    apply sum_congr rfl
    intro j _
    rw [cancel,map_sub,map_mul,map_mul]
    ring
  rw [eq,hp,mul_zero,sub_zero,hx]

omit [Fintype ι] in
lemma shape_from_balance (a : UnitMap g φ w) (W : Place → ℝ)
    (hw : ∀ v i d, d ∈ (P i).support → w v d ≤ W v) (i : ι) :
    Shape w (2*W 0 + W 2) (P i) := by
  intro d hd
  have hb := a.balance d
  rw [Fin.sum_univ_three] at hb
  linarith only [hb,hw 0 i d hd,hw 2 i d hd]

omit [Fintype ι] in
lemma log_loss (a : UnitMap g φ w) (W : Place → ℝ)
    (hw : ∀ v i d, d ∈ (P i).support → w v d ≤ W v)
    (i : ι) (hi : φ (P i) ≠ 0) :
    g.rate 1 (φ (P i)) - g.rate 0 (φ (P i)) ≤ 2*W 1 + W 2 := by
  have hb := g.total _ (a.eval_mem _) hi
  rw [Fin.sum_univ_three] at hb
  have hle (v : Place) := (a.rate_le v (hw v i)).2.resolve_left hi
  linarith only [hb,hle 1,hle 2]

variable [Fintype σ] [LinearOrder σ]

theorem polynomial_bound {ι : Type} [Fintype ι] {u : ι → K} {F : ι → Poly σ} {S : ℝ} {X : K}
    (a : UnitMap g φ w) (hH : 0 ≤ H)
    (hu : ∀ i, u i ∈ g.ring) (hn : ∀ i, u i ≠ 0)
    (hb : ∀ v i, g.rate v (u i) ≤ allowance H v)
    (hf : ∀ i, Shape w S (F i)) (hx : X = evaluate φ u F) (hz : X ≠ 0) :
    g.rate 0 X - g.rate 1 X ≤ S + (Fintype.card ι + 1 : ℝ)^2*H := by
  by_cases hi : ∀ Q : ι → Poly σ, evaluate φ u Q = 0 → ∀ i, Q i = 0
  · refine (independent_height a hi hu hn hb hf hx hz).trans ?_
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (by
      nlinarith [show (0:ℝ) ≤ Fintype.card ι by positivity]) hH)
  push Not at hi
  obtain ⟨Q,hQ,hq⟩ := hi
  obtain ⟨P,W,⟨i,hp⟩,he,hw,ht⟩ := minimal_cost a hH hu hn hb ⟨Q,hq,hQ⟩
  have hpi : φ (P i) ≠ 0 := by simpa using a.inj.ne hp
  have hl : Fintype.card {j // j ≠ i} < Fintype.card ι :=
    Fintype.card_subtype_lt (x:=i) fun h => h rfl
  have hs (j : ι) := shape_from_balance a W hw j
  have ih := polynomial_bound a hH (fun j : {j // j ≠ i} => hu j.val)
    (fun j => hn j.val) (fun v j => hb v j.val)
    (fun j => ((hf j.val).mul (hs i)).sub ((hf i).mul (hs j.val)))
    (cancel_eval i he hx) (mul_ne_zero hz hpi)
  have hX : X ∈ g.ring := hx.symm ▸ eval_mem a hu F
  rw [g.mul _ _ hX _ (a.eval_mem _) hz hpi,g.mul _ _ hX _ (a.eval_mem _) hz hpi] at ih
  have hlt : (Fintype.card {j // j ≠ i} : ℝ) + 1 ≤ Fintype.card ι :=
    by exact_mod_cast (Nat.succ_le_of_lt hl)
  have hsq := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hlt 2) hH
  rw [Fin.sum_univ_three] at ht
  linarith only [ih,log_loss a W hw i hpi,ht,hsq,hH]
termination_by Fintype.card ι

end Vocabulary
