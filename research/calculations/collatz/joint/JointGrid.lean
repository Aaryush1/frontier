import JointFinite

/-!
# Every finite tag at nearly equal binary and ternary scales
-/
open Finset Real CollatzConjecture
namespace CollatzVisits.Clocks
open CollatzVisits.Twins CollatzVisits.Transfer
noncomputable section

variable {G : Type*} [AddCommGroup G] {u v : G} {δ : ℝ}

def Spans (u v : G) : Prop := ∀ z, ∃ a b, tag u v a b = z

lemma tag_mul (u v : G) (a b k : ℕ) :
    tag u v (a*k) (b*k) = k • tag u v a b := by
  rw [tag,tag,nsmul_add,mul_comm a,mul_comm b,mul_smul,mul_smul]

variable [Fintype G]

lemma neutral_step (u v : G) (hδ : 0 < δ) :
    ∃ a b, tag u v a b = 0 ∧ 1 < ratio a b ∧ ratio a b < 1+δ := by
  let m := Fintype.card G
  have hp : 0 < m := Fintype.card_pos
  let x := (1+δ) ^ ((m:ℝ)⁻¹)
  have hx : 1 < x := one_lt_rpow (by linarith) (by positivity)
  obtain ⟨a,b,hr,hh⟩ := small_ratio (x-1) (by linarith)
  refine ⟨a*m,b*m,?_,?_,?_⟩
  · rw [tag_mul,card_nsmul_eq_zero]
  · rw [ratio_pows]
    exact one_lt_pow₀ hr hp.ne'
  · have he : x^m = 1+δ := rpow_inv_natCast_pow (by linarith) hp.ne'
    rw [ratio_pows,← he]
    exact pow_lt_pow_left₀ (by linarith : ratio a b < x) (ratio_pos _ _).le hp.ne'

lemma adjust_ratio (p : Spans u v) (hδ : 0 < δ) (z : G) :
    ∃ a b, tag u v a b = z ∧ ratio a b ≤ 1 ∧ 1 < (1+δ)*ratio a b := by
  obtain ⟨c,d,e⟩ := p z
  let m := Fintype.card G
  have hp : 1 ≤ m := Fintype.card_pos
  let r := d+c*m
  have tr : tag u v c r = z := by
    dsimp [r,tag]
    rw [add_nsmul,mul_smul,card_nsmul_eq_zero,smul_zero,add_zero]
    exact e
  have hr : ratio c r ≤ 1 := by
    have h : c ≤ r := (Nat.le_mul_of_pos_right c hp).trans (Nat.le_add_left _ _)
    rw [ratio,div_le_one (by positivity : (0:ℝ) < 3^r)]
    exact (pow_le_pow_left₀ (by norm_num) (by norm_num : (2:ℝ) ≤ 3) c).trans
      (pow_le_pow_right₀ (by norm_num) h)
  obtain ⟨a,b,hn,hq,hm⟩ := neutral_step u v hδ
  obtain ⟨j,h1,h2⟩ := exists_nat_pow_near ((one_le_inv₀ (ratio_pos c r)).mpr hr) hq
  refine ⟨c+a*j,r+b*j,?_,?_⟩
  · rw [tag_add,tag_mul,hn,smul_zero,add_zero,tr]
  rw [ratio_add,ratio_pows]
  have hr0 := ratio_pos c r
  rw [← one_div,le_div_iff₀ hr0,mul_comm] at h1
  rw [inv_lt_iff_one_lt_mul₀ hr0,pow_succ] at h2
  refine ⟨h1,?_⟩
  have h3 := mul_lt_mul_of_pos_right hm (mul_pos hr0 (pow_pos (ratio_pos a b) j))
  linarith

lemma Spans.cover (p : Spans u v) (hδ : 0 < δ) : ∃ K, 1 ≤ K ∧ Cover u v K δ := by
  choose a b h using adjust_ratio p hδ
  let K := ∑ z : G, (a z + b z)
  refine ⟨K+1,by omega,fun z ↦ ?_⟩
  have hi : a z + b z ≤ K := single_le_sum (f:=fun z ↦ a z + b z)
    (fun _ _ ↦ Nat.zero_le _) (mem_univ z)
  exact ⟨a z,b z,by omega,by omega,h z⟩

lemma uniform_of_cover {K : ℕ} (hk : 1 ≤ K) (hδ : 0 < δ) (hs : δ ≤ 1)
    (h : Cover u v K δ) :
    ∃ R : ℕ, 1 ≤ R ∧ ∀ M X : ℕ, R*(M+1) ≤ X → Balanced M X u v (2*δ) := by
  obtain ⟨C,hc,bound⟩ := walk_upper
  obtain ⟨D,hD⟩ := exists_nat_gt ((5*C+7)/δ)
  have hp : 0 < D := by
    have : (0:ℝ) < D := lt_trans (div_pos (by linarith) hδ) hD
    exact_mod_cast this
  have hq := (div_lt_iff₀ hδ).mp hD
  have small : δ + (5*C+7)/D ≤ 2*δ := by
    have ht : (5*C+7)/D ≤ δ := (div_le_iff₀ (by positivity)).mpr (by linarith)
    linarith
  refine ⟨2^(4*(D*K)^2),one_le_pow₀ (by decide),?_⟩
  intro M X hx F hF
  exact (joint_rate hc bound hk hp hδ hs h hx F hF).trans small

/-- The error is uniform in the threshold and in all joint tests with the landing. -/
theorem joint_uniform (p : Spans u v) (ε : ℝ) (he : 0 < ε) :
    ∃ R : ℕ, 1 ≤ R ∧ ∀ M X : ℕ, R*(M+1) ≤ X → Balanced M X u v ε := by
  let η := min (ε/2) 1
  have hp : 0 < η := lt_min (by positivity) (by norm_num)
  obtain ⟨K,hk,h⟩ := p.cover hp
  obtain ⟨R,hr,H⟩ := uniform_of_cover hk hp (min_le_right _ _) h
  refine ⟨R,hr,fun M X hx F hF ↦ (H M X hx F hF).trans ?_⟩
  have : η ≤ ε/2 := min_le_left _ _
  change 2*η ≤ ε
  linarith

end
end CollatzVisits.Clocks

#print axioms CollatzVisits.Clocks.joint_uniform
