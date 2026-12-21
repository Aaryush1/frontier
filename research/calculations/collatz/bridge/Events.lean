import MeanCost

/-!
# Tests whose value is unchanged along the orbit above a given threshold

An example is asking where a trajectory first reaches the threshold.
-/
open Finset Real CollatzConjecture
namespace CollatzVisits.Transfer
open CollatzVisits.Twins
noncomputable section


structure Test (M : ℕ) (f : ℕ → ℝ) : Prop where
  lo : ∀ x, 0 ≤ f x
  hi : ∀ x, f x ≤ 1
  step : ∀ x, M < x → f x = f (T x)

def block (f : ℕ → ℝ) (B L : ℕ) := ∑ i ∈ range L, f (B+i)

def average (f : ℕ → ℝ) (B L : ℕ) := block f B L / L

variable {M : ℕ} {f : ℕ → ℝ}

lemma Test.within (p : Test M f) (x y : ℕ) : |f x - f y| ≤ 1 :=
  abs_le.mpr ⟨by linarith [p.lo x,p.hi y],by linarith [p.hi x,p.lo y]⟩

lemma Test.along (p : Test M f) (t x : ℕ) (h : 2^t * M < x) :
    f x = f (T^[t] x) := by
  induction t generalizing x with
  | zero => rfl
  | succ t ih =>
    have hm : M ≤ 2^(t+1)*M := Nat.le_mul_of_pos_left _ (by positivity)
    have hk : x ≤ 2 * T x := by
      by_cases e : Even x
      · exact (peel_even e).symm.le
      have := peel_odd e
      omega
    rw [p.step _ (hm.trans_lt h),Function.iterate_succ_apply]
    apply ih
    rw [pow_succ',mul_assoc] at h
    omega

lemma Test.row_estimate (p : Test M f) (a b n B u v i : ℕ) (hB : 2^n * M < B) :
    |f (2^a * (B+i) + u) - f (3^b * (B+i) + v)| ≤ row a b n B u v i := by
  rw [row,cost_formula]
  split
  next h =>
    have hx : 2^(a+n)*M < 2^a*(B+i)+u := by
      rw [pow_add,mul_assoc]
      have := Nat.mul_lt_mul_of_pos_left (hB.trans_le (Nat.le_add_right B i))
        (by positivity : 0 < 2^a)
      omega
    have hy : 2^n*M < 3^b*(B+i)+v := by
      have h := Nat.le_mul_of_pos_left (B+i) (by positivity : 0 < 3^b)
      omega
    rw [p.along _ _ hx,p.along _ _ hy,h.1,sub_self,abs_zero]
  exact p.within _ _

lemma block_add (f : ℕ → ℝ) (a b c : ℕ) :
    block f a (b+c) = block f a b + block f (a+b) c := by
  simp only [block,sum_range_add,add_assoc]

lemma block_scale (f : ℕ → ℝ) (B D L : ℕ) :
    block f (D*B) (D*L) = ∑ u ∈ range D, ∑ i ∈ range L, f (D*(B+i)+u) := by
  induction L with
  | zero => simp [block]
  | succ L ih =>
    rw [Nat.mul_succ,block_add,ih,←Nat.mul_add]
    simp_rw [sum_range_succ (n:=L)]
    rw [sum_add_distrib]
    rfl

lemma Test.size (p : Test M f) (B L : ℕ) :
    0 ≤ block f B L ∧ block f B L ≤ L := by
  unfold block
  refine ⟨sum_nonneg (fun _ _ ↦ p.lo _),?_⟩
  simpa using sum_le_sum (s:=range L) (fun i _ ↦ p.hi (B+i))

lemma Test.avg (p : Test M f) (B L : ℕ) :
    0 ≤ average f B L ∧ average f B L ≤ 1 := by
  obtain ⟨hl,hu⟩ := p.size B L
  unfold average
  refine ⟨div_nonneg hl (by positivity),?_⟩
  by_cases h : L = 0
  · simp [h]
  exact (div_le_one (by positivity)).mpr hu

end
end CollatzVisits.Transfer
