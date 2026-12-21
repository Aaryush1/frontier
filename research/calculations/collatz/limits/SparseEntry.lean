import AverageTranslations

/-!
# Uniform absolute continuity of the landing probabilities
-/
open Finset Real CollatzConjecture
namespace CollatzVisits.Transfer
open CollatzVisits.Twins
noncomputable section


open Filter Topology
open scoped Classical
variable {M X x y z j k d n R : ℕ}

variable {μ : BarrierLaw} {ε : ℝ}

def onLanding (P : ℕ → Prop) : Set (Option ℕ) := {o | ∃ y, o = some y ∧ P y}

@[simp] lemma landed_iff {P : ℕ → Prop} : some y ∈ onLanding P ↔ P y := by
  simp [onLanding]

@[simp] lemma not_landed (P : ℕ → Prop) : none ∉ onLanding P := by
  simp [onLanding]

lemma none_multiplicity (n D : ℕ) (P : ℕ → Prop) :
    multiplicity n D (onLanding P) none = 0 := by
  simp [multiplicity,move]

lemma landing_multiplicity (n D y : ℕ) (P : ℕ → Prop) :
    multiplicity n D (onLanding P) (some y) =
      #((range D).filter fun i ↦ P (3^n*i + y)) := by
  simp [multiplicity,move]

lemma sparse_multiplicity (n D : ℕ) (S : Finset ℕ) (o : Option ℕ) :
    multiplicity n D (onLanding (· ∈ S)) o ≤ #S := by
  cases o with
  | none => rw [none_multiplicity];exact Nat.zero_le _
  | some y =>
    rw [landing_multiplicity]
    apply card_le_card_of_injOn (fun i ↦ 3^n*i+y)
    · intro i hi
      simp only [mem_coe,mem_filter] at hi
      exact hi.2
    exact fun _ _ _ _ e ↦ Nat.eq_of_mul_eq_mul_left (by positivity) (Nat.add_right_cancel e)

lemma Smoothing.sparse (s : FirstLaw M μ) (hp : 0 < M) (h : Smoothing μ n d ε)
    (hd : 0 < d) (S : Finset ℕ) :
    μ (onLanding (· ∈ S)) ≤ ε + (#S:ℝ)/d := by
  let E := onLanding (· ∈ S)
  have ht : translatedMean M μ n d E ≤ (#S:ℝ)/d := by
    unfold translatedMean
    apply div_le_div_of_nonneg_right _ (by positivity)
    calc
      _ ≤ ∑ o ∈ possible M, μ {o} * (#S:ℝ) :=
          sum_le_sum fun o _ ↦ mul_le_mul_of_nonneg_left
            (by exact_mod_cast sparse_multiplicity n d S o) (s.positive _)
      _ = _ := by rw [←sum_mul,s.total hp,one_mul]
  have e := (abs_le.mp (h.compare s hd le_rfl E)).1
  change μ E ≤ _
  linarith

lemma FirstLaw.le_one (s : FirstLaw M μ) (E : Set (Option ℕ)) : μ E ≤ 1 := by
  rcases s with rfl|⟨X,_,rfl⟩
  · exact ((entry_stable M).converges.mem E).2
  exact (frequency_mem _ _ _).2

lemma FirstLaw.empty_landing (s : FirstLaw M μ) :
    μ (onLanding (· ∈ (∅:Finset ℕ))) = 0 := by
  rw [s.expand]
  simp [onLanding]

theorem entry_sparse_bound (ε : ℝ) (he : 0 < ε) :
    ∃ K : ℕ, 1 ≤ K ∧ ∀ M ≥ 1, ∀ μ, FirstLaw M μ → ∀ S : Finset ℕ,
    μ (onLanding (· ∈ S)) ≤ ε + K * (#S:ℝ)/M := by
  obtain ⟨n,L,lp,h⟩ := entry_smoothing ε he
  refine ⟨2*L,by omega,fun M mp μ s S ↦ ?_⟩
  have hm : (0:ℝ) < M := Nat.cast_pos.mpr mp
  by_cases hl : L ≤ M
  · let D := M / L
    have dp : 0 < D := Nat.div_pos hl lp
    have hd : L*D ≤ M := Nat.mul_div_le M L
    have hh : M ≤ 2*L*D := by
      have a := Nat.mod_add_div M L
      have b := Nat.mod_lt M lp
      have c := Nat.le_mul_of_pos_right L dp
      unfold D at *
      rw [mul_assoc 2]
      omega
    refine (Smoothing.sparse s mp (h M D hl hd μ s) dp S).trans (add_le_add le_rfl ?_)
    rw [div_le_div_iff₀ (by positivity) hm]
    rw [mul_comm _ (#S:ℝ),mul_assoc]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hh) (by positivity)
  rcases S.eq_empty_or_nonempty with rfl|hne
  · rw [s.empty_landing]
    positivity
  refine (s.le_one _).trans (le_add_of_nonneg_of_le he.le ?_)
  rw [le_div_iff₀ hm,one_mul]
  have e : M ≤ 2*L * #S := (show M ≤ 2*L by omega).trans
    (Nat.le_mul_of_pos_right _ (card_pos.mpr hne))
  exact_mod_cast e

theorem entry_sparse (ε : ℝ) (he : 0 < ε) :
    ∃ L : ℕ, 1 ≤ L ∧ ∀ M ≥ 1, ∀ μ, FirstLaw M μ → ∀ S : Finset ℕ,
    L * #S ≤ M → μ (onLanding (· ∈ S)) ≤ ε := by
  obtain ⟨K,hK,h⟩ := entry_sparse_bound (ε/2) (by positivity)
  obtain ⟨L,hL⟩ := exists_nat_gt ((K:ℝ)/(ε/2))
  have hl : 0 < (L:ℝ) := lt_trans (by positivity) hL
  rw [div_lt_iff₀ (by positivity)] at hL
  refine ⟨L,Nat.cast_pos.mp hl,fun M mp μ s S hs ↦ (h M mp μ s S).trans ?_⟩
  have e : (K:ℝ) * #S / M ≤ ε/2 := by
    rw [div_le_iff₀ (by positivity)]
    refine (mul_le_mul_of_nonneg_right hL.le (by positivity : 0 ≤ (#S:ℝ))).trans ?_
    rw [mul_comm _ (ε/2),mul_assoc]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hs) (by positivity)
  linarith


end
end CollatzVisits.Transfer

#print axioms CollatzVisits.Transfer.entry_sparse_bound
#print axioms CollatzVisits.Transfer.entry_sparse
