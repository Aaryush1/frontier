import ClusterCount
import DigitBounds

/-!
# Clustering and sublogarithmic visit counts on exponential paths

Assume a positive lower exponential growth rate. On every fixed
multiplicative time window the digit separation theorem bounds sparse
visits to one cluster. Applying the bit-length bound a second time
makes the cluster width independent of the multiplicative ratio.
-/

namespace CollatzAlphabet.Digits
open Filter Finset CollatzVisits CollatzConjecture
open CollatzPieces (tick read_tick)
open scoped Classical

def Fast (f : ℕ → ℕ) (x : ℕ) : Prop :=
  ∃ J : ℕ, 0 < J ∧ ∀ᶠ n in atTop, 2^(n/J) ≤ f^[n] x

def IsClock (f : ℕ → ℕ) : Prop := f = T ∨ f = collatzStep

variable {f : ℕ → ℕ} {x b r i j u : ℕ}

lemma IsClock.embedded (hf : IsClock f) (x i u : ℕ) :
    ∃ n ≥ i, f^[n] x = T^[u] (f^[i] x) := by
  rcases hf with rfl|rfl
  · exact ⟨u+i,Nat.le_add_left _ _,Function.iterate_add_apply _ _ _ _⟩
  refine ⟨tick (collatzStep^[i] x) u+i,Nat.le_add_left _ _,?_⟩
  rw [Function.iterate_add_apply,read_tick]

lemma IsClock.cap (hf : IsClock f) (hx : x ≤ i) : f^[i] x ≤ 2^(3*i) := by
  have hcap (n : ℕ) : f^[n] x ≤ 2^(2*n)*x := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hstep (y : ℕ) : f y ≤ 4*y := by
        rcases hf with rfl|rfl
        · by_cases he : Even y
          · have := peel_even he;omega
          have := peel_odd he
          rw [Nat.even_iff] at he
          omega
        rw [collatzStep]
        split
        · omega
        next he => rw [Nat.even_iff] at he;omega
      rw [Function.iterate_succ_apply',Nat.mul_succ,pow_add,mul_comm _ ((2:ℕ)^2),mul_assoc]
      exact (hstep _).trans (Nat.mul_le_mul_left _ ih)
  apply (hcap i).trans
  apply (Nat.mul_le_mul_left _ (hx.trans Nat.lt_two_pow_self.le)).trans
  rw [← pow_add,show 2*i+i=3*i by omega]

lemma IsClock.pair (hf : IsClock f) (hb : b = 2 ∨ b = 3) {t : ℕ}
    (h : Light b r x) (h' : Light b r (f^[t] x)) :
    ∃ u ≤ t, t ≤ 2*u+1 ∧ SparsePair (r+1) x (T^[u] x) := by
  rcases hf with rfl|rfl
  · exact ⟨t,le_rfl,by omega,h.pair h' hb⟩
  exact ordinary_pair h h' hb

lemma IsClock.gap (hf : IsClock f) (r : ℕ) : ∃ B, Gap f r B := by
  obtain ⟨B,h₁,h₂⟩ := gaps r
  rcases hf with rfl|rfl
  · exact ⟨B,h₁⟩
  exact ⟨B,h₂⟩

lemma Fast.window (h : Fast f x) (hf : IsClock f) (hb : b = 2 ∨ b = 3) (r K : ℕ) :
    ∃ B n₀ : ℕ, ∀ i ≥ n₀, ∀ j, i ≤ j → j ≤ K*i →
      Light b r (f^[i] x) → Light b r (f^[j] x) → j-i ≤ B := by
  obtain ⟨J,hJ,he⟩ := h
  obtain ⟨M,hM⟩ := eventually_atTop.mp he
  let R := (K+3)*(2*J)
  obtain ⟨D,hD⟩ := separation (r+1) R R
  refine ⟨2*D+1,M+x+(D+1)*J,?_⟩
  intro i hi j hij hj hp hq
  have hn : D+1 ≤ i/J := (Nat.le_div_iff_mul_le hJ).mpr (by omega)
  have hiJ : i ≤ 2*J*(i/J) := by
    have h₁ := Nat.mod_add_div i J
    have h₂ := Nat.mod_lt i hJ
    have h₃ : J ≤ J*(i/J) := Nat.le_mul_of_pos_right _ (by omega)
    rw [mul_assoc]
    omega
  have hr : (K+3)*i ≤ R*(i/J) := by
    unfold R
    rw [mul_assoc]
    exact Nat.mul_le_mul_left _ hiJ
  rw [add_mul] at hr
  have hq' : Light b r (f^[j-i] (f^[i] x)) := by
    rw [← Function.iterate_add_apply,Nat.sub_add_cancel hij]
    exact hq
  obtain ⟨u,hu,hg,hs⟩ := hf.pair hb hp hq'
  have ht : f^[i] x ≤ 2^(3*i) := hf.cap (by omega)
  have hv : T^[u] (f^[i] x) ≤ 2^(R*(i/J)) := by
    apply (envelope _ _).2.trans
    apply (Nat.mul_le_mul_left _ ht).trans
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hh (v : ℕ) (_ : v ≤ u) : 2^(i/J) ≤ T^[v] (f^[i] x) := by
    obtain ⟨n,hin,hen⟩ := hf.embedded x i v
    rw [← hen]
    exact (Nat.pow_le_pow_right (by decide) (Nat.div_le_div_right hin)).trans (hM n (by omega))
  have := hD (N:=i/J) (x:=f^[i] x) (t:=u) (by omega) (by omega) (ht.trans (Nat.pow_le_pow_right (by decide) (by omega)))
    hv hh hs
  omega

theorem Fast.clusters (h : Fast f x) (hf : IsClock f) (hb : b = 2 ∨ b = 3) (r : ℕ) :
    Clustered (fun n => Light b r (f^[n] x)) := by
  obtain ⟨B,hB⟩ := hf.gap r
  refine ⟨B,?_⟩
  intro K
  obtain ⟨A,M,hM⟩ := h.window hf hb r K
  obtain ⟨J,hJ,he⟩ := h
  obtain ⟨L,hL⟩ := eventually_atTop.mp he
  refine ⟨M+L+2*A*J,?_⟩
  intro i hi j hij hj hp hq
  have hg := hM i (by omega) j hij hj hp hq
  have hlarge : 2*A ≤ Nat.log 2 (f^[i] x) := by
    apply ((Nat.le_div_iff_mul_le hJ).mpr (show 2*A*J ≤ i by omega)).trans
    exact Nat.le_log_of_pow_le (by decide) (hL i (by omega))
  refine hB b hb _ _ hp ?_ (by omega : 2*(j-i) ≤ Nat.log 2 (f^[i] x))
  rwa [← Function.iterate_add_apply,Nat.sub_add_cancel hij]

theorem Fast.scarce (h : Fast f x) (hf : IsClock f) (hb : b = 2 ∨ b = 3) (r A : ℕ) :
    ∀ᶠ N in atTop, A * #(visits f b r x N) ≤ Nat.log 2 N :=
  (h.clusters hf hb r).scarce A

end CollatzAlphabet.Digits
