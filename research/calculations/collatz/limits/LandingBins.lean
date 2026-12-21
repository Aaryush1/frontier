import ResidueUniform

/-!
# Coprime equidistribution under a bounded number of height cuts
-/
open Finset Real CollatzConjecture
namespace CollatzVisits.Transfer
open CollatzVisits.Twins
noncomputable section


open Filter Topology
open scoped Classical
variable {M X x y z j k d n R : ℕ}

variable {α : Type*} {μ : BarrierLaw} {ε : ℝ} {B : ℕ}

/-- A label constant between at most B cuts in the nonnegative integers. -/
def Cuts (B : ℕ) (g : ℕ → α) : Prop :=
  ∃ S : Finset ℕ, #S ≤ B ∧ ∀ y, g (y+1) ≠ g y → y ∈ S

lemma before_cut {g : ℕ → α} (h : g (d+y) ≠ g y) :
    ∃ i < d, g (i+y+1) ≠ g (i+y) := by
  induction d with
  | zero => simp at h
  | succ d ih =>
    rw [Nat.succ_add] at h
    by_cases c : g (d+y) = g y
    · exact ⟨d,by omega,fun e ↦ h (e.trans c)⟩
    obtain ⟨i,hi,e⟩ := ih c
    exact ⟨i,by omega,e⟩

lemma Cuts.cover {g : ℕ → α} (h : Cuts B g) (j n d : ℕ) :
    ∃ S : Finset ℕ, #S ≤ B*(3^(n+j)*d) ∧
    ∀ y, tagChanges (marked j g) (n+j) d y → y ∈ S := by
  obtain ⟨T,hT,h⟩ := h
  refine ⟨(T ×ˢ range (3^(n+j)*d)).image (fun p ↦ p.1 - p.2),card_image_le.trans ?_,?_⟩
  · rw [card_product,card_range]
    exact Nat.mul_le_mul_right _ hT
  rintro y ⟨i,hi,he⟩
  have c : g (3^(n+j)*i+y) ≠ g y := fun e ↦ he (Prod.ext (tag_mod j n i y) e)
  obtain ⟨a,ha,e⟩ := before_cut c
  have hl := ha.trans_le (Nat.mul_le_mul_left _ hi.le)
  exact mem_image.mpr ⟨(a+y,a),mem_product.mpr ⟨h _ e,mem_range.mpr hl⟩,Nat.add_sub_cancel_left a y⟩

lemma FirstLaw.monotone (s : FirstLaw M μ) {P Q : ℕ → Prop}
    (h : ∀ y ≤ M, P y → Q y) : μ (onLanding P) ≤ μ (onLanding Q) := by
  rw [s.mean_event,s.mean_event]
  apply s.mean_mono
  intro y hy
  by_cases hp : P y
  · simp [hp,h y hy hp]
  simp only [hp,ite_false]
  split <;> norm_num

def bias (M j d : ℕ) (μ : BarrierLaw) (g : ℕ → ℕ) (E : ℕ × ℕ → ℕ → Prop) :=
  μ (eventFor d (marked j g) E) - independent M d μ (marked j g) E

def Balanced (M j d B : ℕ) (μ : BarrierLaw) (ε : ℝ) : Prop :=
  ∀ g : ℕ → ℕ, Cuts B g → ∀ E : ℕ × ℕ → ℕ → Prop, |bias M j d μ g E| ≤ ε

theorem bin_independence (ε : ℝ) (he : 0 < ε) :
    ∃ K : ℕ, 1 ≤ K ∧ ∀ M j d B : ℕ, 0 < d → d.Coprime 3 → 0 < B →
      K*(B*(3^j*d)) ≤ M → ∀ μ, FirstLaw M μ → Balanced M j d B μ ε := by
  obtain ⟨n,L,lp,h⟩ := entry_smoothing (ε/2) (by positivity)
  obtain ⟨R,rp,e⟩ := entry_sparse (ε/2) (by positivity)
  let K := L + R * 3^n
  have lK : L ≤ K := Nat.le_add_right ..
  refine ⟨K,lp.trans lK,fun M j d B hd hc hb hm μ s g hg E ↦ ?_⟩
  have h1 : L*(3^j*d) ≤ M :=
    (Nat.mul_le_mul lK (Nat.le_mul_of_pos_left _ hb)).trans hm
  have hl := (Nat.le_mul_of_pos_right L (by positivity : 0 < 3^j*d)).trans h1
  have st := (h M _ hl h1 μ s).scale.joint s hd (Nat.Coprime.pow_right _ hc) (marked j g) E
  obtain ⟨S,hs,hg'⟩ := hg.cover j n d
  have h2 : R*#S ≤ M := by
    refine (Nat.mul_le_mul_left _ hs).trans (le_trans ?_ hm)
    rw [pow_add]
    have h3 : R*3^n ≤ K := Nat.le_add_left ..
    calc
      _ = (R*3^n)*(B*(3^j*d)) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ h3
  refine st.trans ?_
  have c := (s.monotone (fun y _ ↦ hg' y)).trans (e M (lp.trans hl) μ s S h2)
  linarith


end
end CollatzVisits.Transfer

#print axioms CollatzVisits.Transfer.bin_independence
