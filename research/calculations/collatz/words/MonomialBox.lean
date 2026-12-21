import TopTerm

/-!
# Rectangular truncation of polynomial relations

The inner box consists of all monomial shifts for which every term
of every shifted polynomial fits. The quotient of the two cardinalities
tends to one.
-/
noncomputable section
namespace Vocabulary
open MvPolynomial Finset
open scoped Classical

variable {σ ι : Type} [Fintype σ]

def outer (σ : Type) [Fintype σ] (n : ℕ) : Finset (Expn σ) :=
  (Fintype.piFinset fun _ : σ => range n).map Finsupp.equivFunOnFinite.symm.toEmbedding

lemma mem_outer {n : ℕ} {d : Expn σ} :
    d ∈ outer σ n ↔ ∀ j, d j < n := by
  simp [outer]

lemma card_outer (σ : Type) [Fintype σ] (n : ℕ) :
    #(outer σ n) = n ^ Fintype.card σ := by
  simp [outer,Fintype.card_piFinset]

variable [Fintype ι]

def inner (P : ι → Poly σ) (n : ℕ) : Finset (Expn σ) :=
  (outer σ n).filter fun d => ∀ i, P i ≠ 0 → ∀ j, degreeOf j (P i) + d j < n

variable {n : ℕ} {P : ι → Poly σ} {e d : Expn σ} {i : ι}

lemma shifted (hd : d ∈ (P i).support) (he : e ∈ inner P n) :
    d + e ∈ outer σ n := by
  have hp : P i ≠ 0 := by intro h; simp [h] at hd
  apply mem_outer.mpr
  intro j
  rw [Finsupp.add_apply]
  exact lt_of_le_of_lt (Nat.add_le_add_right (degreeOf_le_iff.mp le_rfl _ hd) _)
    ((mem_filter.mp he).2 i hp j)

lemma factor_fits {F : Poly σ} (hp : ∃ i, P i ≠ 0)
    (h : ∀ i, (P i * F).support ⊆ outer σ n) (he : e ∈ F.support) :
    e ∈ inner P n := by
  have hf : F ≠ 0 := by intro hx; simp [hx] at he
  have hi (i : ι) (hn : P i ≠ 0) (j : σ) : degreeOf j (P i) + e j < n := by
    have hs : ∀ d ∈ (P i * F).support, d j < n :=
      fun d hd => mem_outer.mp (h i hd) j
    have ht : 0 < n := by
      obtain ⟨d,hd⟩ := (show (P i * F).support.Nonempty by simpa using mul_ne_zero hn hf)
      exact (Nat.zero_le _).trans_lt (hs _ hd)
    have hl : degreeOf j (P i * F) ≤ n-1 := degreeOf_le_iff.mpr fun d hd =>
      Nat.le_sub_one_of_lt (hs d hd)
    rw [degreeOf_mul_eq hn hf] at hl
    have := degreeOf_le_iff.mp (le_refl (degreeOf j F)) _ he
    omega
  obtain ⟨i,hi'⟩ := hp
  exact mem_filter.mpr ⟨mem_outer.mpr fun j => (Nat.le_add_left _ _).trans_lt
    (hi i hi' j),hi⟩

def world (ι σ : Type) [Fintype ι] [Fintype σ] (n : ℕ) := (univ : Finset ι) ×ˢ outer σ n

def packShift (i : ι) (d : Expn σ) : Expn σ ↪ ι × Expn σ :=
  ⟨fun e => (i,d+e),fun _ _ h => add_left_cancel (Prod.mk.inj h).2⟩

def deleted (P : ι → Poly σ) (n : ℕ) (i : ι) (d : Expn σ) :=
  (inner P n).map (packShift i d)

def keep (P : ι → Poly σ) (n : ℕ) (i : ι) (d : Expn σ) :=
  world ι σ n \ deleted P n i d

lemma deleted_subset (hd : d ∈ (P i).support) :
    deleted P n i d ⊆ world ι σ n := by
  intro z hz
  obtain ⟨e,he,rfl⟩ := mem_map.mp hz
  exact mem_product.mpr ⟨mem_univ _,shifted hd he⟩

lemma inner_large (P : ι → Poly σ) :
    ∃ k : ℕ, ∀ n : ℕ, outer σ n ⊆ inner P (n+k) := by
  let m := univ.sup fun i => univ.sup fun j => degreeOf j (P i)
  refine ⟨m,fun n d hd => mem_filter.mpr ⟨mem_outer.mpr ?_,?_⟩⟩
  · exact fun j => (mem_outer.mp hd j).trans_le (Nat.le_add_right _ _)
  · intro i _ j
    have h : degreeOf j (P i) ≤ m := (le_sup (f:=fun j => degreeOf j (P i))
      (mem_univ j)).trans (le_sup (f:=fun i => univ.sup fun j => degreeOf j (P i)) (mem_univ i))
    have := mem_outer.mp hd j
    omega

lemma mem_keep {z : ι × Expn σ} :
    z ∈ keep P n i d ↔ z ∈ world ι σ n ∧ z ∉ deleted P n i d :=
  mem_sdiff

lemma sum_keep (hd : d ∈ (P i).support) (f : ι × Expn σ → ℝ) :
    (∑ z ∈ keep P n i d, f z) + ∑ z ∈ deleted P n i d, f z =
      ∑ z ∈ world ι σ n, f z := sum_sdiff (deleted_subset hd)

end Vocabulary
