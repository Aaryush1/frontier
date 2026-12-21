import ResidueSource

/-!
# Stability under a shift of the high ternary digits
-/
open Finset Real CollatzConjecture
namespace CollatzVisits.Transfer
open CollatzVisits.Twins
noncomputable section


variable {p : Law} {C : ℝ} {n s : ℕ}

def Mixing (p : Law) (C : ℝ) : Prop :=
  ∀ n s : ℕ, s ≤ n → 0 < s →
    ∃ g : R3 n → ℝ, (∀ z k, g (z + ((3^s * k : ℕ) : R3 n)) = g z) ∧
      ∑ z : R3 n, |p n z - g z| ≤ C / s

lemma translate_bound {α : Type} [AddCommGroup α] [Fintype α] (g h f : α → ℝ) (x : α)
    (hx : ∀ z, h (z+x) = h z) {w : ℝ} (hf : ∀ z, |f z| ≤ w) :
    |(∑ z, g z * f (z+x)) - ∑ z, g z * f z| ≤ 2 * (∑ z, |g z - h z|) * w := by
  have he : ∑ z, g (z+x) * f (z+x) = ∑ z, g z * f z :=
    Equiv.sum_comp (Equiv.addRight x) (fun z ↦ g z * f z)
  have ht : ∑ z, |g (z+x) - h (z+x)| = ∑ z, |g z - h z| :=
    Equiv.sum_comp (Equiv.addRight x) (fun z ↦ |g z - h z|)
  rw [←he,←sum_sub_distrib,two_mul]
  conv => rhs; lhs; rhs; rw [←ht]
  rw [←sum_add_distrib,sum_mul]
  apply le_trans (abs_sum_le_sum_abs _ _)
  apply sum_le_sum
  intro z _
  rw [←sub_mul,abs_mul,hx,abs_sub_comm (g (z+x))]
  exact mul_le_mul (abs_sub_le (g z) (h z) (g (z+x))) (hf _) (abs_nonneg _)
    (add_nonneg (abs_nonneg _) (abs_nonneg _))

lemma triple_cast (z : R3 n) (k : ℕ) :
    (3:R3 (n+1)) * ((z + k).val : R3 (n+1)) = 3*((z.val : R3 (n+1)) + k) := by
  have h := triple_lift (j:=n) (z.val + k)
  rw [Nat.cast_add,ZMod.natCast_zmod_val,Nat.cast_add] at h
  exact h

lemma grow_shift (z : R3 n) (k s : ℕ) :
    grow (z + ((3^s*(2*k):ℕ) : R3 n)) =
      grow z + ((3^(s+1)*k:ℕ) : R3 (n+1)) := by
  apply Function.LeftInverse.injective (@halve_double (n+1))
  rw [double_grow,mul_add,double_grow,triple_cast]
  push_cast
  ring

lemma Mixing.landing_shift (h : Mixing p C) (hs : 0 < s) (hn : s ≤ n)
    (f : R3 (n+1) → ℝ) {w : ℝ} (hw : 0 ≤ w) (hf : ∀ x, |f x| ≤ w) (k : ℕ) :
    |landing p (n+1) (fun x ↦ f (x + ((3^(s+1)*k:ℕ) : R3 (n+1)))) -
      landing p (n+1) f| ≤ 2 * (C/s) * w := by
  obtain ⟨g,hg,hm⟩ := h n s hn hs
  have ht := translate_bound (p n) g (fun z ↦ f (grow z)) ((3^s*(2*k):ℕ) : R3 n)
    (fun z ↦ hg z _) (fun z ↦ hf (grow z))
  simp_rw [grow_shift] at ht
  exact ht.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm (by norm_num)) hw)

end
end CollatzVisits.Transfer
