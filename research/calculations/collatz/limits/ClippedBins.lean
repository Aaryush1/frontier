import LandingBins

/-!
# Telescoping the information gained by additional height cuts
-/
open Finset Real CollatzConjecture
namespace CollatzVisits.Transfer
open CollatzVisits.Twins
noncomputable section


open Filter Topology
open scoped Classical
variable {M X x y z j k d n R : ℕ}

variable {μ : BarrierLaw} {ε : ℝ} {b B W : ℕ}

def blockTag (W b : ℕ) (y : ℕ) := min b (y/W)

def clipTag (W b B : ℕ) (y : ℕ) := max b (blockTag W (b+B) y)

lemma const_cuts (B b : ℕ) : Cuts B (fun _ ↦ b) :=
  ⟨∅,by simp,fun _ h ↦ False.elim (h rfl)⟩

lemma block_step (hw : 0 < W) (hy : y/W ≠ (y+1)/W) :
    y+1 = (y/W+1)*W ∧ (y+1)/W = y/W+1 := by
  have h₁ : y/W ≤ (y+1)/W := Nat.div_le_div_right (show y ≤ y+1 by omega)
  have h₂ := (Nat.le_div_iff_mul_le hw).mp (show y/W+1 ≤ (y+1)/W by omega)
  have h₃ := (Nat.div_lt_iff_lt_mul hw).mp (show y/W < y/W+1 by omega)
  have h : y+1 = (y/W+1)*W := by omega
  exact ⟨h,by rw [h,Nat.mul_div_cancel _ hw]⟩

lemma clip_cuts (hw : 0 < W) (b B : ℕ) : Cuts B (clipTag W b B) := by
  refine ⟨(range B).image (fun i ↦ (b+i+1)*W-1),card_image_le.trans (card_range _).le,?_⟩
  intro y hy
  unfold clipTag blockTag at hy
  have h : y/W ≠ (y+1)/W := fun e ↦ hy (by rw [e])
  obtain ⟨h₁,h₂⟩ := block_step hw h
  refine mem_image.mpr ⟨y/W-b,mem_range.mpr (by omega),?_⟩
  rw [Nat.add_sub_of_le (show b ≤ y/W by omega),←h₁,Nat.add_sub_cancel]

def reward (j d : ℕ) (E : ℕ × ℕ → ℕ → Prop) (y v : ℕ) : ℝ :=
  (if E (y%3^j,v) (y%d) then 1 else 0) - (ruleCount d (E (y%3^j,v)):ℝ)/d

lemma FirstLaw.bias_eq (s : FirstLaw M μ) (j d : ℕ) (g : ℕ → ℕ)
    (E : ℕ × ℕ → ℕ → Prop) :
    bias M j d μ g E = meanAt M μ (fun y ↦ reward j d E y (g y)) := by
  rw [bias,eventFor,s.mean_event]
  simp only [independent,meanAt,reward,marked,mul_sub,sum_sub_distrib]
  congr 1

lemma FirstLaw.telescope (s : FirstLaw M μ) (j d W b B : ℕ)
    (E : ℕ × ℕ → ℕ → Prop) :
    bias M j d μ (blockTag W (b+B)) E =
    bias M j d μ (blockTag W b) E + bias M j d μ (clipTag W b B) E -
      bias M j d μ (fun _ ↦ b) E := by
  simp only [s.bias_eq,meanAt,←sum_add_distrib,←sum_sub_distrib]
  apply sum_congr rfl
  intro y hy
  rcases le_total (y/W) b with h|h
  · have a : blockTag W (b+B) y = blockTag W b y := by unfold blockTag;omega
    have c : clipTag W b B y = b := by unfold clipTag blockTag;omega
    rw [a,c,add_sub_cancel_right]
  have a : blockTag W b y = b := by unfold blockTag;omega
  have c : clipTag W b B y = blockTag W (b+B) y := by unfold clipTag blockTag;omega
  rw [a,c,add_sub_cancel_left]

lemma Balanced.accumulate (s : FirstLaw M μ) (h : Balanced M j d B μ ε) (hw : 0 < W)
    (E : ℕ × ℕ → ℕ → Prop) (N : ℕ) :
    bias M j d μ (blockTag W (N*B)) E ≤ (2*(N:ℝ)+1)*ε := by
  induction N with
  | zero =>
    have a := (abs_le.mp (h _ (const_cuts B 0) E)).2
    simpa [blockTag,show (fun _ : ℕ ↦ 0) = blockTag W 0 by funext y;simp [blockTag]] using a
  | succ N ih =>
    rw [Nat.succ_mul,s.telescope]
    have a := (abs_le.mp (h _ (clip_cuts hw (N*B) B) E)).2
    have c := (abs_le.mp (h _ (const_cuts B (N*B)) E)).1
    push_cast
    linarith


end
end CollatzVisits.Transfer
