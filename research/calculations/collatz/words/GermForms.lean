import LocalMag

/-!
# Three bases of rational germs as three families of independent forms

Evaluation on a linearly independent tuple of germs is injective on the
dual. Consequently the sequence of points lies outside every fixed finite
union of proper rational subspaces on a set in the ultrafilter.
-/

noncomputable section
namespace Vocabulary.Triangle
open Filter Module

abbrev U := (hyperfilter ℕ : Filter ℕ)
abbrev K := Filter.Germ U ℚ
abbrev Forms (ι : Type) := Dual ℚ (ι → ℚ)

variable {ι : Type}

def row (x : ι → ℕ → ℤ) (n : ℕ) (i : ι) : ℚ := x i n

def col (x : ι → ℕ → ℤ) (i : ι) : K := (fun n ↦ (x i n : ℚ))

def evaluate (x : ι → ℕ → ℤ) : Forms ι →ₗ[ℚ] K where
  toFun f := (fun n ↦ f (row x n))
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

lemma independent_eval [Fintype ι] {x : ι → ℕ → ℤ} (h : LinearIndependent ℚ (col x)) :
    Function.Injective (evaluate x) := by
  classical
  apply LinearMap.injective_of_linearIndependent (Pi.basisFun ℚ ι).dualBasis.span_eq
  have he : evaluate x ∘ (Pi.basisFun ℚ ι).dualBasis = col x := by
    funext i
    apply Filter.Germ.coe_eq.mpr
    exact Eventually.of_forall fun n ↦ by
      change (Pi.basisFun ℚ ι).dualBasis i (row x n) = (x i n : ℚ)
      rw [Basis.dualBasis_apply,Pi.basisFun_repr]
      rfl
  rwa [he]

lemma outside [Fintype ι] {x : ι → ℕ → ℤ} (h : LinearIndependent ℚ (col x))
    (W : Submodule ℚ (ι → ℚ)) (hw : W ≠ ⊤) :
    ∀ᶠ n in U, row x n ∉ W := by
  obtain ⟨f,hf,hwf⟩ := W.exists_le_ker_of_lt_top (lt_top_iff_ne_top.mpr hw)
  apply Ultrafilter.eventually_not.mpr
  intro hW
  apply hf
  apply independent_eval h
  rw [map_zero]
  change ((fun n ↦ f (row x n)) : K) = ((fun _ : ℕ ↦ (0 : ℚ)) : K)
  exact Filter.Germ.coe_eq.mpr (hW.mono fun _ hn ↦ LinearMap.mem_ker.mp (hwf hn))

lemma outside_finite [Fintype ι] {x : ι → ℕ → ℤ} (h : LinearIndependent ℚ (col x))
    (S : Finset (Submodule ℚ (ι → ℚ))) (hS : ∀ W ∈ S, W ≠ ⊤) :
    ∀ᶠ n in U, ∀ W ∈ S, row x n ∉ W :=
  (eventually_all_finset _).mpr fun W hW ↦ outside h W (hS W hW)

lemma row_ne_zero [Nonempty ι] [Fintype ι] {x : ι → ℕ → ℤ}
    (h : LinearIndependent ℚ (col x)) : ∀ᶠ n in U, row x n ≠ 0 := by
  simpa only [Submodule.mem_bot] using outside h ⊥ bot_ne_top

lemma change_basis {x z : ι → ℕ → ℤ}
    (hli : LinearIndependent ℚ (col z))
    (hsp : Submodule.span ℚ (Set.range (col z)) = Submodule.span ℚ (Set.range (col x))) :
    ∃ L : ι → Forms ι, LinearIndependent ℚ L ∧
      ∀ i : ι, ∀ᶠ n in U, L i (row x n) = row z n i := by
  have hs : Submodule.span ℚ (Set.range (col x)) ≤ LinearMap.range (evaluate x) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact ⟨LinearMap.proj i,rfl⟩
  have h (i : ι) : ∃ f : Forms ι, evaluate x f = col z i := by
    apply hs
    rw [← hsp]
    exact Submodule.subset_span (Set.mem_range_self i)
  choose L hL using h
  have he : evaluate x ∘ L = col z := funext hL
  refine ⟨L,LinearIndependent.of_comp (evaluate x) (by rwa [he]),fun i ↦ ?_⟩
  exact Filter.Germ.coe_eq.mp (hL i)

theorem simultaneous [Fintype ι] (x : Fin 3 → ι → ℕ → ℤ)
    (hli : ∀ v, LinearIndependent ℚ (col (x v)))
    (hsp : ∀ v, Submodule.span ℚ (Set.range (col (x v))) =
      Submodule.span ℚ (Set.range (col (x 0)))) :
    ∃ L : Fin 3 → ι → Forms ι, (∀ v, LinearIndependent ℚ (L v)) ∧
      ∀ᶠ n in U, ∀ v i, L v i (row (x 0) n) = row (x v) n i := by
  choose L hl he using fun v ↦ change_basis (hli v) (hsp v)
  exact ⟨L,hl,eventually_all.mpr fun v ↦ eventually_all.mpr (he v)⟩

end Vocabulary.Triangle
