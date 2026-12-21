import JointClocks

/-!
# The exact threshold for independence of the joint tag and landing
-/
open Finset Real CollatzConjecture
namespace CollatzVisits.Clocks
open CollatzVisits.Twins CollatzVisits.Transfer
noncomputable section

open scoped Classical
open Filter Topology
variable {G : Type*} [AddCommGroup G] [Fintype G] {u v : G} {M x X : ℕ} {ε : ℝ}

lemma no_late_low {t y q : ℕ} (h : stamp M x = some (y,t,q)) (hy : 2*y ≤ M) :
    t = 0 ∧ q = 0 ∧ x = y := by
  obtain ⟨ht,_,hp,rfl⟩ := stamp_some.mp h
  cases t with
  | zero => exact ⟨rfl,odds_zero x,ht⟩
  | succ t =>
    have hs := hp t (by omega)
    rw [Function.iterate_succ_apply'] at ht
    have hz : T^[t] x ≤ 2*T (T^[t] x) := by
      by_cases e : Even (T^[t] x)
      · exact (peel_even e).symm.le
      have := peel_odd e
      omega
    omega

def floorTest (G : Type*) [AddCommGroup G] (M y : ℕ) (z : G) : ℝ :=
  if 2*y ≤ M ∧ z = 0 then 1 else 0

lemma floor_eq (u v : G) (M x : ℕ) :
    recorded u v (floorTest G M) (stamp M x) -
    fresh (floorTest G M) (stamp M x) =
    if 2*x ≤ M then (1:ℝ)-1/Fintype.card G else 0 := by
  by_cases hx : 2*x ≤ M
  · rw [if_pos hx, stamp_now (by omega : x ≤ M)]
    simp [recorded,tag,floorTest,fresh,hx]
  rw [if_neg hx]
  rcases e : stamp M x with _ | ⟨y,t,q⟩
  · simp [recorded,fresh]
  have hy : ¬ 2*y ≤ M := fun h ↦ hx (by have := no_late_low e h; omega)
  simp [recorded,fresh,floorTest,hy]

theorem clock_obstruction [Nontrivial G] (h : Balanced M X u v ε) :
    (↑(min X (M/2)) : ℝ)/X ≤ 2*ε := by
  have ha := le_trans (le_abs_self _) (h (floorTest G M) (by intro y z;unfold floorTest;split <;> norm_num))
  have he : (range X).filter (fun i ↦ 2*(1+i) ≤ M) = range (min X (M/2)) := by
    ext i
    simp only [mem_filter,mem_range]
    omega
  simp only [sample,average,block,Function.comp_apply,← sub_div,← sum_sub_distrib,floor_eq] at ha
  rw [← sum_filter,he,sum_const,card_range,nsmul_eq_mul,mul_div_right_comm] at ha
  have hc : (2:ℝ) ≤ Fintype.card G := by exact_mod_cast (show 2 ≤ Fintype.card G from Fintype.one_lt_card)
  have hp : 1/(Fintype.card G:ℝ) ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) hc
  have hm : (0:ℝ) ≤ ↑(min X (M/2)) / X := by positivity
  nlinarith

def JointLimit (b : ℕ → ℕ) (u v : G) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ X ≥ N, Balanced (b X) X u v ε

lemma sufficient (p : Spans u v) {b : ℕ → ℕ} (h : Tendsto (fun X ↦ (b X : ℝ)/X) atTop (𝓝 0)) :
    JointLimit b u v := by
  intro ε he
  obtain ⟨R,hr,e⟩ := joint_uniform p ε he
  have rp : (0:ℝ) < R := by exact_mod_cast (show 0 < R from hr)
  obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp h (1/(2*R)) (by positivity)
  refine ⟨N+2*R,fun X hx ↦ e _ X ?_⟩
  have xp : 0 < X := by omega
  have d := hN X (by omega)
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (by positivity),div_lt_div_iff₀
    (by positivity) (by positivity)] at d
  have h1 : 2*(R:ℝ) ≤ X := by exact_mod_cast (show 2*R ≤ X by omega)
  rw [mul_comm R]
  exact_mod_cast (show ((b X:ℝ)+1)*R ≤ X by linarith)

lemma necessary [Nontrivial G] {b : ℕ → ℕ} (h : JointLimit b u v) :
    Tendsto (fun X ↦ (b X : ℝ)/X) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε he
  let δ := min (ε/4) (1/2)
  have hd : 0 < δ := lt_min (by positivity) (by norm_num)
  obtain ⟨N,hN⟩ := h (δ/2) (by positivity)
  obtain ⟨k,hk⟩ := exists_nat_gt (2/ε)
  refine ⟨N+k+1,fun X hx ↦ ?_⟩
  have xp : 0 < X := by omega
  have hh1 := clock_obstruction (hN X (by omega))
  have h1 : (↑(min X (b X/2)) : ℝ)/X ≤ min (ε/4) (1/2) := hh1.trans (by unfold δ;linarith)
  obtain ⟨e₁,e₂⟩ := le_min_iff.mp h1
  rw [div_le_iff₀ (by positivity)] at e₁ e₂
  have hl : min X (b X / 2) < X := by
    have hp : (0:ℝ) < X := by positivity
    exact_mod_cast (show (↑(min X (b X/2)) : ℝ) < X by linarith)
  rw [min_eq_right (by omega)] at e₁
  have h2 : (b X:ℝ) ≤ 2*↑(b X/2:ℕ) + 1 := by
    exact_mod_cast (show b X ≤ 2*(b X/2)+1 by omega)
  have hh := hk.trans (show (k:ℝ) < X by exact_mod_cast (show k < X by omega))
  rw [div_lt_iff₀ he] at hh
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (by positivity),div_lt_iff₀ (by positivity)]
  linarith


theorem joint_iff [Nontrivial G] (p : Spans u v) (b : ℕ → ℕ) :
    JointLimit b u v ↔ Tendsto (fun X ↦ (b X : ℝ)/X) atTop (𝓝 0) :=
  ⟨necessary,sufficient p⟩

end
end CollatzVisits.Clocks

#print axioms CollatzVisits.Clocks.clock_obstruction
#print axioms CollatzVisits.Clocks.joint_iff
