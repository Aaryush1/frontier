import EntrySmoothing

/-!
# Finite support and averaging over a translation family
-/
open Finset Real CollatzConjecture
namespace CollatzVisits.Transfer
open CollatzVisits.Twins
noncomputable section


open Filter Topology
open scoped Classical
variable {M X x y z j k d n R : ℕ}

variable {μ : BarrierLaw} {ε : ℝ}

def possible (M : ℕ) : Finset (Option ℕ) := insert none ((range (M+1)).image some)

lemma mem_possible (M x : ℕ) : entry collatzStep M x ∈ possible M := by
  cases h : entry collatzStep M x with
  | none => exact mem_insert_self _ _
  | some y =>
    exact mem_insert_of_mem (mem_image_of_mem _ (mem_range.mpr
      (Nat.lt_succ_of_le (entry_some h).1)))

lemma FirstLaw.congr (s : FirstLaw M μ) {E F : Set (Option ℕ)}
    (h : ∀ o ∈ possible M, o ∈ E ↔ o ∈ F) : μ E = μ F := by
  have c (X : ℕ) : frequency (entry collatzStep M) E X = frequency (entry collatzStep M) F X :=
    frequency_congr (fun x _ ↦ h _ (mem_possible M x))
  rcases s with rfl|⟨X,_,rfl⟩
  · have l := (entry_stable M).converges
    exact tendsto_nhds_unique ((l.limit E).congr c) (l.limit F)
  exact c X

lemma FirstLaw.positive (s : FirstLaw M μ) (E : Set (Option ℕ)) : 0 ≤ μ E := by
  rcases s with rfl|⟨X,_,rfl⟩
  · exact ((entry_stable M).converges.mem E).1
  exact (frequency_mem _ _ _).1

lemma FirstLaw.atoms (s : FirstLaw M μ) (S : Finset (Option ℕ)) :
    ∑ o ∈ S, μ {o} = μ (S : Set _) := by
  rcases s with rfl|⟨X,_,rfl⟩
  · exact (entry_stable M).converges.atoms S
  exact frequency_atoms _ _ _

lemma FirstLaw.total (s : FirstLaw M μ) (hp : 0 < M) :
    ∑ o ∈ possible M, μ {o} = 1 := by
  rw [s.atoms,s.congr (F:=Set.univ) (fun o ho ↦ iff_of_true ho (Set.mem_univ o))]
  rcases s with rfl|⟨X,hX,rfl⟩
  · exact (entry_stable M).converges.univ
  exact frequency_univ _ (hp.trans_le hX)

lemma FirstLaw.expand (s : FirstLaw M μ) (E : Set (Option ℕ)) :
    μ E = ∑ o ∈ possible M, μ {o} * if o ∈ E then 1 else 0 := by
  simp only [mul_ite,mul_zero,mul_one,←sum_filter,s.atoms]
  exact s.congr (fun o ho ↦ by simp [ho])

def multiplicity (n D : ℕ) (E : Set (Option ℕ)) (o : Option ℕ) :=
  #((range D).filter fun d ↦ move (3^n*d) o ∈ E)

lemma FirstLaw.translate_sum (s : FirstLaw M μ) (n D : ℕ) (E : Set (Option ℕ)) :
    ∑ d ∈ range D, μ (shiftedEvent (3^n*d) E) =
    ∑ o ∈ possible M, μ {o} * multiplicity n D E o := by
  conv_lhs => enter [2,d];rw [s.expand]
  rw [sum_comm]
  apply sum_congr rfl
  intro o ho
  rw [←mul_sum]
  simp only [shiftedEvent,Set.mem_preimage,sum_boole,multiplicity]

def translatedMean (M : ℕ) (μ : BarrierLaw) (n D : ℕ) (E : Set (Option ℕ)) :=
  (∑ o ∈ possible M, μ {o} * multiplicity n D E o) / D

lemma Smoothing.compare (s : FirstLaw M μ) (h : Smoothing μ n k ε) (hd : 0 < d)
    (hk : d ≤ k) (E : Set (Option ℕ)) :
    |translatedMean M μ n d E - μ E| ≤ ε := by
  unfold translatedMean
  rw [←s.translate_sum,div_sub' (by positivity : (d:ℝ) ≠ 0),
    abs_div,abs_of_pos (by positivity : (0:ℝ) < d),div_le_iff₀ (by positivity)]
  have h' := (abs_sum_le_sum_abs (fun i ↦ μ (shiftedEvent (3^n*i) E) - μ E) (range d)).trans
    (sum_le_sum (fun i hi ↦ h.2 i ((mem_range.mp hi).le.trans hk) E))
  simp only [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul] at h'
  simpa only [mul_comm] using h'


end
end CollatzVisits.Transfer
