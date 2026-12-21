import JointArithmetic

/-!
# Uniform quantitative bounds for growing periods
-/
open Finset Real CollatzConjecture
namespace CollatzVisits.Clocks
open CollatzVisits.Twins CollatzVisits.Transfer
noncomputable section

variable {p q m M X : ℕ} {C ε : ℝ}
variable {G : Type*} [AddCommGroup G] [Fintype G] {u v : G}

lemma Balanced.mono {ε' : ℝ} (h : Balanced M X u v ε) (he : ε ≤ ε') :
    Balanced M X u v ε' := fun F hF ↦ (h F hF).trans he

lemma always (M X : ℕ) (u v : G) : Balanced M X u v 1 := by
  intro F hF
  have hp := recorded_bound u v hF
  have hr : UnitBound (recorded u v F ∘ stamp M) :=
    ⟨fun _ ↦ (hp _).1,fun _ ↦ (hp _).2⟩
  have hf (w : Stamp) : 0 ≤ fresh F w ∧ fresh F w ≤ 1 := by
    have hc := Fintype.card_pos (α:=G)
    rcases w with _ | ⟨y,t,r⟩
    · simp [fresh]
    refine ⟨div_nonneg (sum_nonneg fun z _ ↦ (hF y z).1) (by positivity),?_⟩
    simpa [fresh,div_le_one (by positivity : (0:ℝ) < Fintype.card G)] using
      (sum_le_sum (s:=univ) fun z _ ↦ (hF y z).2)
  have hs : UnitBound (fresh F ∘ stamp M) :=
    ⟨fun _ ↦ (hf _).1,fun _ ↦ (hf _).2⟩
  unfold sample
  obtain ⟨a,b⟩ := hr.avg 1 X
  obtain ⟨c,d⟩ := hs.avg 1 X
  exact abs_le.mpr ⟨by linarith,by linarith⟩

def growthCost (C : ℝ) := 12 + 16*(5*C+7)

lemma approx_rate (hc : 1 ≤ C) (bound : WalkBound C) (h : Approx p q) (hs : Spans u v)
    (hu : m • u = 0) (hv : m • v = 0) (hm : 0 < m)
    (hx : 2^(q^4)*(M+1) ≤ X) :
    Balanced M X u v (growthCost C * m / q) := by
  have hq : 0 < q := lt_of_lt_of_le (by decide) h.large
  have hr : (0:ℝ) < q := by exact_mod_cast hq
  have hn : (0:ℝ) < m := by exact_mod_cast hm
  by_cases small : 12*m ≤ q
  · let D := q/(8*m)
    have hd : 1 ≤ D := (Nat.le_div_iff_mul_le (by positivity)).mpr (by omega)
    have hD : D*(8*m) ≤ q := by rw [mul_comm]; exact Nat.mul_div_le q _
    have hi : q < 8*m*(D+1) := Nat.lt_mul_div_succ q (by positivity)
    have top : q ≤ 16*m*D := by
      have hh : m ≤ m*D := Nat.le_mul_of_pos_right _ hd
      linarith
    have hs' : 4*(D*(4*m*q))^2 ≤ q^4 := by
      calc
        _ = ((D*(8*m))*q)^2 := by ring
        _ ≤ (q*q)^2 := Nat.pow_le_pow_left (Nat.mul_le_mul_right _ hD) _
        _ = _ := by ring
    have hδ : 12*(m:ℝ)/q ≤ 1 := (div_le_one hr).mpr (by exact_mod_cast small)
    have hf := rational_cover h hs hu hv hm (by positivity) hδ
      (div_mul_cancel₀ _ hr.ne').symm.le
    have step := joint_rate hc bound (show 1 ≤ 4*m*q by exact Nat.one_le_iff_ne_zero.mpr (by positivity))
      hd (by positivity) hδ hf ((Nat.mul_le_mul_right (M+1)
        (Nat.pow_le_pow_right (by decide : 0 < 2) hs')).trans hx)
    apply step.mono
    have ht : (q:ℝ) ≤ 16*m*D := by exact_mod_cast top
    have h1 : (5*C+7)/D ≤ 16*(5*C+7)*m/q := by
      rw [div_le_div_iff₀ (by positivity) hr]
      linarith [mul_le_mul_of_nonneg_left ht (by linarith : 0 ≤ 5*C+7)]
    conv_rhs => rw [growthCost,add_mul,add_div]
    exact add_le_add le_rfl h1
  have hh : (q:ℝ) < 12*m := by exact_mod_cast (lt_of_not_ge small)
  refine (always M X u v).mono ((one_le_div hr).mpr ?_)
  unfold growthCost
  nlinarith

/-- All common periods up to size q share a bound at a good denominator q. -/
def AtScale (E : ℝ) (q : ℕ) : Prop :=
  ∀ (G : Type) [AddCommGroup G] [Fintype G] (u v : G) (m M X : ℕ),
    Spans u v → m • u = 0 → m • v = 0 → 0 < m →
    2^(q^4)*(M+1) ≤ X → Balanced M X u v (E*m/q)

theorem favorable_scales : ∃ E : ℝ, 0 < E ∧ ∀ H : ℕ, 4 ≤ H →
    ∃ q, H ≤ q ∧ q ≤ 4^H ∧ AtScale E q := by
  obtain ⟨C,hc,bound⟩ := walk_upper
  refine ⟨growthCost C,by unfold growthCost;linarith,fun H hh ↦ ?_⟩
  obtain ⟨p,q,h,hq,hq'⟩ := approximation hh
  exact ⟨q,hq,hq',fun _ _ _ _ _ _ _ _ ↦ approx_rate hc bound h⟩

theorem all_scales : ∃ E : ℝ, 0 < E ∧ ∀ H : ℕ, 4 ≤ H →
    ∀ (G : Type) [AddCommGroup G] [Fintype G] (u v : G) (m M X : ℕ),
    Spans u v → m • u = 0 → m • v = 0 → 0 < m →
    2^((4^H)^4)*(M+1) ≤ X → Balanced M X u v (E*m/H) := by
  obtain ⟨E,hE,h⟩ := favorable_scales
  refine ⟨E,hE,fun H hh G _ _ u v m M X hs hu hv hm hx ↦ ?_⟩
  obtain ⟨q,ha,hb,hq⟩ := h H hh
  have hle : 2^(q^4)*(M+1) ≤ X :=
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 2)
      (Nat.pow_le_pow_left hb _))).trans hx
  have hp : 0 < H := by omega
  exact (hq G u v m M X hs hu hv hm hle).mono
    (div_le_div_of_nonneg_left (by positivity) (by positivity) (by exact_mod_cast ha))

end
end CollatzVisits.Clocks

#print axioms CollatzVisits.Clocks.favorable_scales
#print axioms CollatzVisits.Clocks.all_scales
