import JointMarks
import JointRate

/-!
# Equidistribution in finite additive quotients with an explicit error
-/
open Finset Real CollatzConjecture
namespace CollatzVisits.Clocks
open CollatzVisits.Twins CollatzVisits.Transfer
noncomputable section

open scoped Classical

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- Both elapsed counts taken in a common finite additive group. -/
def tag (u v : G) (t q : ℕ) : G := t • u + q • v

omit [Fintype G] in
lemma tag_add (u v : G) (a b t q : ℕ) :
    tag u v (a+t) (b+q) = tag u v a b + tag u v t q := by
  simp only [tag,add_nsmul]
  abel

def recorded (u v : G) (F : ℕ → G → ℝ) : Stamp → ℝ
  | none => 0
  | some (y,t,q) => F y (tag u v t q)

def fresh (F : ℕ → G → ℝ) : Stamp → ℝ
  | none => 0
  | some (y,_,_) => (∑ z : G, F y z) / Fintype.card G

def sample (M X : ℕ) (f : Stamp → ℝ) : ℝ := average (f ∘ stamp M) 1 X

/-- Test the joint clock and landing law against a fresh draw from the group.
    A missing landing has the same mass in both laws. -/
def Balanced (M X : ℕ) (u v : G) (ε : ℝ) : Prop :=
  ∀ F : ℕ → G → ℝ, (∀ y z, 0 ≤ F y z ∧ F y z ≤ 1) →
    |sample M X (recorded u v F) - sample M X (fresh F)| ≤ ε

/-- Every tag is attainable at an approximate equality of the two scales. -/
def Cover (u v : G) (K : ℕ) (δ : ℝ) : Prop :=
  ∀ z, ∃ a b : ℕ, a ≤ K ∧ b ≤ K ∧ tag u v a b = z ∧
    ratio a b ≤ 1 ∧ 1 < (1+δ)*ratio a b

omit [Fintype G] in
lemma recorded_bound (u v : G) {F : ℕ → G → ℝ} (hF : ∀ y z, 0 ≤ F y z ∧ F y z ≤ 1) :
    ∀ w, 0 ≤ recorded u v F w ∧ recorded u v F w ≤ 1 := by
  rintro (_ | ⟨y,t,q⟩)
  · simp [recorded]
  exact hF _ _

lemma fresh_sum (u v : G) (F : ℕ → G → ℝ)
    (a b : G → ℕ) (ht : ∀ z, tag u v (a z) (b z) = z) (w : Stamp) :
    ∑ z : G, recorded u v F (shift (a z) (b z) w) =
      Fintype.card G * fresh F w := by
  rcases w with _ | ⟨y,t,q⟩
  · simp [recorded,shift,fresh]
  have cp := Fintype.card_pos (α:=G)
  change (∑ z : G, F y (tag u v (a z+t) (b z+q))) =
    (Fintype.card G:ℝ) * ((∑ z : G, F y z) / Fintype.card G)
  simp_rw [tag_add,ht]
  rw [mul_div_cancel₀ _ (by positivity)]
  exact Equiv.sum_comp (Equiv.addRight (tag u v t q)) (F y)

lemma fresh_prefix (u v : G) (F : ℕ → G → ℝ)
    (a b : G → ℕ) (ht : ∀ z, tag u v (a z) (b z) = z) (M X : ℕ) :
    ∑ z : G, sample M X (recorded u v F ∘ shift (a z) (b z)) =
      Fintype.card G * sample M X (fresh F) := by
  simp only [sample,average,block,Function.comp_apply]
  rw [← sum_div,sum_comm]
  simp_rw [fresh_sum u v F a b ht]
  rw [← mul_sum,mul_div_assoc]

theorem joint_rate {u v : G} {M X K D : ℕ} {C δ : ℝ}
    (hc : 1 ≤ C) (bound : WalkBound C) (hk : 1 ≤ K) (hd : 1 ≤ D)
    (hp : 0 < δ) (hs : δ ≤ 1) (cover : Cover u v K δ)
    (hx : 2^(4*(D*K)^2)*(M+1) ≤ X) :
    Balanced M X u v (δ + (5*C+7)/D) := by
  intro F hF
  choose a b h using cover
  have ht : ∀ z, tag u v (a z) (b z) = z := fun z ↦ (h z).2.2.1
  let f := recorded u v F
  have hr (z : G) : |sample M X f - sample M X (f ∘ shift (a z) (b z))| ≤
      δ + (5*C+7)/D := by
    obtain ⟨ha,hb,_,hl,hh⟩ := h z
    exact Compare.rate hc bound (stamp_pair M (a z) (b z) f (recorded_bound u v hF))
      hk hd ha hb hp hs hl hh hx
  have cp := Fintype.card_pos (α:=G)
  have hs := (abs_sum_le_sum_abs (s:=univ)
    (fun z ↦ sample M X f - sample M X (f ∘ shift (a z) (b z)))).trans
    (sum_le_sum fun z _ ↦ hr z)
  rw [sum_sub_distrib,fresh_prefix u v F a b ht,sum_const,sum_const,card_univ,nsmul_eq_mul,
    nsmul_eq_mul,← mul_sub,abs_mul,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) (Fintype.card G))] at hs
  exact le_of_mul_le_mul_left hs (by positivity)

end
end CollatzVisits.Clocks

#print axioms CollatzVisits.Clocks.joint_rate
