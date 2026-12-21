import JointSupport

/-!
# An obstruction for large output alphabets
-/
open Finset Real CollatzConjecture
namespace CollatzVisits.Clocks
open CollatzVisits.Twins CollatzVisits.Transfer
noncomputable section

open scoped Classical

variable {G : Type*} [AddCommGroup G] {s : ℕ}

def picked (u v : G) (s : ℕ) (_ : ℕ) (z : G) : ℝ :=
  if z ∈ commonTags u v s then 1 else 0

lemma recorded_count (u v : G) (hs : 2 ≤ s) (hm : cutoff s ≤ spanX s) :
    1/4 ≤ sample (cutoff s) (spanX s) (recorded u v (picked u v s)) := by
  let f := recorded u v (picked u v s)
  let A := (range (spanX s)).filter fun i ↦ 1+i ∈ normal s
  have inj : #(normal s) ≤ #A := by
    apply card_le_card_of_injOn (fun x ↦ x-1)
    · intro x hx
      obtain ⟨ha,hb,_⟩ := mem_filter.mp hx
      have hz : x < spanX s := mem_range.mp ha
      change x-1 ∈ A
      exact mem_filter.mpr ⟨mem_range.mpr (by omega), by rwa [show 1+(x-1)=x by omega]⟩
    · intro x hx y hy he
      have h1 := (mem_filter.mp hx).2.1
      have h2 := (mem_filter.mp hy).2.1
      change x-1 = y-1 at he
      omega
  have h1 : (#A:ℝ) ≤ block (f ∘ stamp (cutoff s)) 1 (spanX s) := by
    have ht : A ⊆ range (spanX s) := filter_subset _ _
    calc
      _ = ∑ i ∈ A, (1:ℝ) := by simp
      _ ≤ ∑ i ∈ A, f (stamp (cutoff s) (1+i)) := by
        apply sum_le_sum
        intro i hi
        obtain ⟨hl,hx,h⟩ := mem_filter.mp (mem_filter.mp hi).2
        obtain ⟨y,t,q,hy,ht,hq⟩ := central h (mem_range.mp hl).le hx hm
        have ok : tag u v t q ∈ commonTags u v s :=
          mem_biUnion.mpr ⟨t,ht,mem_image_of_mem _ hq⟩
        simp [f,hy,recorded,picked,ok]
      _ ≤ _ := by
        apply sum_le_sum_of_subset_of_nonneg ht
        intro i _ _
        exact (recorded_bound u v (F:=picked u v s)
          (by intro y z;unfold picked;split <;> norm_num) _).1
  have he : (spanX s:ℝ) ≤ 4*(#(normal s):ℝ) := normal_count hs
  have ht : 0 < spanX s := by unfold spanX;positivity
  change 1/4 ≤ block (f ∘ stamp (cutoff s)) 1 (spanX s) / spanX s
  rw [le_div_iff₀ (by positivity)]
  have hin : (#(normal s):ℝ) ≤ #A := Nat.cast_le.mpr inj
  linarith

variable [Fintype G]

lemma fresh_count (u v : G) (hs : 2 ≤ s) (hg : 720*s ≤ Fintype.card G) :
    sample (cutoff s) (spanX s) (fresh (picked u v s)) ≤ 1/8 := by
  have small (w : Stamp) : fresh (picked u v s) w ≤ 1/8 := by
    rcases w with _ | ⟨y,t,q⟩
    · simp [fresh]
    have hc := (common_count u v (show 1 ≤ s by omega)).trans (le_refl _)
    have hp := Fintype.card_pos (α:=G)
    have he : univ.filter (· ∈ commonTags u v s) = commonTags u v s := by ext;simp
    rw [fresh]
    simp only [picked,← sum_filter,he,sum_const,nsmul_eq_mul, mul_one]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    exact_mod_cast (show #(commonTags u v s) * 8 ≤ 1*Fintype.card G by omega)
  have ht : 0 < spanX s := by unfold spanX;positivity
  rw [sample,average,div_le_iff₀ (by positivity),mul_comm]
  have hf := sum_le_sum (s:=range (spanX s)) fun i _ ↦ small (stamp (cutoff s) (1+i))
  simpa only [sum_const,card_range,nsmul_eq_mul,block,Function.comp_apply] using hf

theorem many_tags (u v : G) (hs : 2 ≤ s) (hm : cutoff s ≤ spanX s)
    (hg : 720*s ≤ Fintype.card G) {ε : ℝ}
    (h : Balanced (cutoff s) (spanX s) u v ε) : 1/8 ≤ ε := by
  have hh := h (picked u v s) (by intro y z; unfold picked;split <;> norm_num)
  linarith [le_trans (le_abs_self _) hh,recorded_count u v hs hm,fresh_count u v hs hg]

end
end CollatzVisits.Clocks

#print axioms CollatzVisits.Clocks.many_tags
