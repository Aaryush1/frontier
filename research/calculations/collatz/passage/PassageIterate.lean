import PassageShell
/-!
# Time shifts modulo a growing period under ordinary counting measure
-/
open Finset Real
namespace CollatzVisits.Passage
noncomputable section

variable {α : Type*} {F : ℕ → ℕ} {p M X n m r K : ℕ}
    {l : ℕ → α} {S : α → α} {g : α → ℝ}

theorem iter_dilation (α : Type*) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ {F : ℕ → ℕ} {p M n d X : ℕ} {S R : α → α} {l : ℕ → α} {g : α → ℝ},
    Label F M S l → clock F p → Scale p S d R → Test g → 2^n*(M+1) ≤ X →
    ∀ i : ℕ, √((n:ℝ)+1) * |avg (g ∘ l) (d^i*X) - avg (g ∘ R^[i] ∘ l) X| ≤ C*i := by
  obtain ⟨C,hC,hb⟩ := dilation α
  refine ⟨C,hC,fun {F} {p M n d X} {S R} {l} {g} hl hf hd hg hx i => ?_⟩
  induction i generalizing g with
  | zero => simp
  | succ i ih =>
    have hp : X ≤ d^i*X := le_mul_of_one_le_left (Nat.zero_le _) (one_le_pow₀ (hd.bound hf).1)
    have h := hb hl hf hd hg (hx.trans hp) (by omega : d^i*X ≤ 2*(d^i*X)) (by omega) false
    rw [mul_left_comm d 2] at h
    rw [pow_succ',mul_assoc,Function.iterate_succ']
    apply le_trans (mul_le_mul_of_nonneg_left
      (abs_sub_le _ (avg (g ∘ R ∘ l) (d^i*X)) _) (sqrt_nonneg _))
    rw [mul_add,Nat.cast_succ,mul_add,mul_one,add_comm (C*i)]
    exact add_le_add h (ih (hg.pre R))

def Period (S : α → α) (g : α → ℝ) (m : ℕ) := ∀ z, g (S^[m] z) = g z

lemma Period.iter (hg : Period S g m) (r i : ℕ) (z : α) :
    g (S^[m*i+r] z) = g (S^[r] z) := by
  induction i with
  | zero => simp
  | succ i ih => rw [Nat.mul_succ,add_comm (m*i) m,add_assoc,Function.iterate_add_apply,hg,ih]

theorem residue_dyad (α : Type*) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ {F : ℕ → ℕ} {p M n X m r K : ℕ} {S : α → α} {l : ℕ → α} {g : α → ℝ},
    Label F M S l → clock F p → Test g → Period S g m → 2^n*(M+1) ≤ X → r < m → 0 < K →
    √((n:ℝ)+1) * |avg (g ∘ l) X - avg (g ∘ S^[r] ∘ l) X| ≤
      C * 2^(25*(m*K)) + √((n:ℝ)+1) * (4/K) := by
  obtain ⟨C,hC,hb⟩ := iter_dilation α
  refine ⟨C,hC,fun {F} {p M n X m r K} {S} {l} {g} hl hf hg hm hx hr hk => ?_⟩
  obtain ⟨i,j,hn,hu⟩ := exponents hf hk hr
  have h₂ := hb hl hf (Or.inl ⟨rfl,rfl⟩) hg hx (m*i+r)
  have hp := hb hl hf (Or.inr ⟨rfl,rfl⟩) hg hx j
  have h₀ : 0 < p := (by have := hf.bound;omega)
  have h₁ := avg_near (hg.pre l) ((Nat.zero_le M).trans_lt (barrier hx).1)
    (pow_pos h₀ j) hn
  have hq : g ∘ S^[m*i+r] ∘ l = g ∘ S^[r] ∘ l := funext fun z => hm.iter r i (l z)
  rw [hq] at h₂
  rw [Function.iterate_id,show id ∘ l = l by rfl,abs_sub_comm] at hp
  have hc : ((m*i+r:ℕ):ℝ)+j ≤ 2^(25*(m*K)) := by exact_mod_cast hu
  rw [abs_sub_comm,mul_comm,←le_div_iff₀ (by positivity : 0 < (K:ℝ))] at h₁
  let a := avg (g ∘ l) (p^j*X)
  let b := avg (g ∘ l) (2^(m*i+r)*X)
  apply le_trans (mul_le_mul_of_nonneg_left
    (abs_sub_le _ a _) (sqrt_nonneg _))
  rw [mul_add]
  have ht := mul_le_mul_of_nonneg_left (abs_sub_le a b (avg (g ∘ S^[r] ∘ l) X))
    (sqrt_nonneg ((n:ℝ)+1))
  unfold a b at *
  linarith [mul_le_mul_of_nonneg_left hc (by linarith : 0 ≤ C),
    mul_le_mul_of_nonneg_left h₁ (sqrt_nonneg ((n:ℝ)+1))]

end
end CollatzVisits.Passage
