import FiniteArcs
import FiniteRadius
import ParseGraph
import JointMarks

/-!
# Simultaneous high endpoints under a finite agreement hypothesis

The ambient binary word may have a different tail. Prefix agreement
through 2Rn+4n and injectivity up to that cut suffice. The factor count
and the distinct-tail property refer only to the ambient word.
-/

namespace CollatzAlphabet.TracePrefix
open CollatzVisits Finset Rauzy
open scoped Classical
variable {x N C n w : ℕ} {z : ℕ → Bool}

private lemma no_low_windows (h : TracePrefix x N z)
    (ha : ∀ i j : ℕ, i < j → ∃ k, z (i+k) ≠ z (j+k))
    (hw : 0 < w) (hs : #(special z w) ≤ 2*C) (M : ℕ)
    (hN : 2*((4*C+1)*M)+w ≤ N)
    (hbad : ∀ k < 4*C+1, ∃ u, k*M+factors z w ≤ u ∧
      u < (k+1)*M ∧ T^[u] x < 2^w) : False := by
  have occurrence (k : ℕ) (hk : k ∈ range (4*C+1)) :
      ∃ i, k*M ≤ i ∧ i < (k+1)*M ∧
        ∃ u, FromMark z w i u ∧ T^[u] x < 2^w ∧ u < (4*C+1)*M := by
    obtain ⟨u,hu,hb,hl⟩ := hbad k (mem_range.mp hk)
    obtain ⟨i,hi,h⟩ := last_mark hw ha hu
    exact ⟨i,hi,h.le.trans_lt hb,u,h,hl,hb.trans_le
      (Nat.mul_le_mul_right M (mem_range.mp hk))⟩
  choose! i hi hb hu using occurrence
  have hc : #(special z w ×ˢ (univ : Finset Bool)) < #(range (4*C+1)) := by
    rw [card_product,card_univ,Fintype.card_bool,card_range]
    omega
  obtain ⟨a,ha,b,hb',hab,he⟩ := exists_ne_map_eq_of_card_lt_of_maps_to hc
    (f:=fun k => arcKey z w (i k)) (fun k hk ↦ by
      obtain ⟨u,h,_⟩ := hu k hk
      exact mem_product.mpr ⟨h.start,mem_univ _⟩)
  obtain ⟨u,hu',hlu,hub⟩ := hu a ha
  obtain ⟨v,hv',hlv,hvb⟩ := hu b hb'
  have hi' := h.low_unique hw (by omega) hu' hv' hlu hlv he
  rcases hab.lt_or_gt with hlt|hlt
  · exact ((hb a ha).trans_le ((Nat.mul_le_mul_right M hlt).trans (hi b hb'))).ne hi'
  exact ((hb b hb').trans_le ((Nat.mul_le_mul_right M hlt).trans (hi a ha))).ne hi'.symm

theorem high_block (h : TracePrefix x N z)
    (ha : ∀ i j : ℕ, i < j → ∃ k, z (i+k) ≠ z (j+k))
    (hn : 0 < n) (hw : n ≤ w) (hs : #(special z w) ≤ 2*C)
    (hf : factors z w ≤ 4*C*n) (B : ℕ)
    (hN : 2*(((4*C+1)*(4*C+B+1))*n)+w ≤ N) :
    ∃ a : ℕ, 4*C*n ≤ a ∧ a+B*n ≤ ((4*C+1)*(4*C+B+1))*n ∧
      ∀ u : ℕ, a ≤ u → u ≤ a+B*n → 2^n ≤ T^[u] x := by
  let M := (4*C+B+1)*n
  have hm : M = 4*C*n+B*n+n := by unfold M; ring
  by_contra! hbad
  rw [Nat.mul_assoc (4*C+1)] at hN
  apply no_low_windows h ha (hn.trans_le hw) hs M hN
  intro k hk
  have hk' : (k+1)*M ≤ ((4*C+1)*(4*C+B+1))*n := by
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_right M hk
  rw [Nat.succ_mul] at hk'
  obtain ⟨u,hu,hb,hl⟩ := hbad (k*M+4*C*n) (by omega) (by omega)
  exact ⟨u,by omega,by rw [Nat.succ_mul]; omega,
    hl.trans_le (Nat.pow_le_pow_right (by decide) hw)⟩

theorem high_marks {m D : ℕ} (h : TracePrefix x N z)
    (ha : ∀ i j : ℕ, i < j → ∃ k, z (i+k) ≠ z (j+k))
    (hf : factors z (4*n) ≤ C*(4*n)) (hn : 0<n)
    (hN : 2*(marksRadius C m D*n)+4*n ≤ N) :
    ∃ (V : Finset Letter) (t : Fin m → ℕ) (a b : ℕ),
      #V ≤ 6*C+1 ∧ (∀ v ∈ V, v.1 ≤ (4*C+1)*n) ∧
      b ≤ marksRadius C m D*n ∧ (∀ i, a ≤ t i ∧ t i ≤ b) ∧
      (∀ i j, i < j → t i + D*n ≤ t j) ∧
      (∀ i, ∃ s ≤ 4*C*marksRadius C m D + 1, Parses (bits x) V 0 (t i) s) ∧
      (∀ u, a ≤ u → u ≤ b → 2^n ≤ T^[u] x) := by
  obtain ⟨w,hl,hu,hs⟩ := choose_width hf hn
  have hfw : factors z w ≤ 4*C*n :=
    ((factors_mono z hu).trans hf).trans_eq (by ring)
  have hm : 2*(marksRadius C m D*n)+w ≤ N := by omega
  obtain ⟨a,hlow,hb,hhigh⟩ :=
    h.high_block ha hn (by omega : n ≤ w) hs hfw (m*(4*C+D)) hm
  obtain ⟨G⟩ := parseGraph_at_scale hf ha hn
  obtain ⟨V,t,hv,hsize,hloc,hsep,hp⟩ :=
    G.joint_marks hn m D (R:=marksRadius C m D) hlow hb
  refine ⟨V,t,a,_,hv,hsize,hb,hloc,hsep,?_,hhigh⟩
  intro i
  obtain ⟨s,hs,ps⟩ := hp i
  have ht : t i ≤ marksRadius C m D*n := (hloc i).2.trans hb
  exact ⟨s,hs,h.parses ps (by omega)⟩

end CollatzAlphabet.TracePrefix
