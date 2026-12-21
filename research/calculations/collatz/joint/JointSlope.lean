import JointBox

/-!
# Rational approximation and uniformity in growing finite groups
-/
open Finset Real CollatzConjecture
namespace CollatzVisits.Clocks
open CollatzVisits.Twins CollatzVisits.Transfer
noncomputable section

def slope := log 3 / log 2

lemma slope_mul : slope * log 2 = log 3 :=
  div_mul_cancel₀ _ (log_pos (by norm_num : (1:ℝ) < 2)).ne'

lemma slope_strict : 1 < slope ∧ slope < 2 := by
  have hl : 0 < log 2 := log_pos (by norm_num)
  refine ⟨(one_lt_div hl).mpr (log_lt_log (by norm_num) (by norm_num)),(div_lt_iff₀ hl).mpr ?_⟩
  have h := log_lt_log (by norm_num : (0:ℝ)<3) (by norm_num : (3:ℝ)<2^2)
  rw [log_pow] at h
  simpa using h

lemma log_ratio (a b : ℕ) : log (ratio a b) = (a-slope*b)*log 2 := by
  rw [ratio,log_div (by positivity) (by positivity),log_pow,log_pow,←slope_mul]
  ring

lemma slope_irrational : Irrational slope := by
  intro h
  obtain ⟨r,hr⟩ := h
  have hp : 0 < r := by
    have : (0:ℝ) < r := hr.symm ▸ (zero_lt_one.trans slope_strict.1)
    exact_mod_cast this
  have hn : 0 ≤ r.num := (Rat.num_nonneg.mpr hp.le)
  have hd : (0:ℝ) < r.den := by exact_mod_cast r.den_pos
  have he : (r.num.toNat : ℝ) = slope*r.den := by
    have h : (r.num : ℝ) / r.den = slope := by rw [←Rat.cast_def,hr]
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hn]
    exact (div_eq_iff hd.ne').mp h
  have hz : log (ratio r.num.toNat r.den) = log 1 := by rw [log_ratio,he,sub_self,zero_mul,log_one]
  exact ratio_ne_one _ _ r.den_pos (log_injOn_pos (Set.mem_Ioi.mpr (ratio_pos _ _)) (Set.mem_Ioi.mpr zero_lt_one) hz)

structure Approx (p q : ℕ) : Prop where
  large : 4 ≤ q
  lo : q ≤ p
  hi : p ≤ 2*q
  prime : p.Coprime q
  near : |(p:ℝ)-slope*q| ≤ 1/q

variable {p q m a b : ℕ} {δ : ℝ}

lemma Approx.near_line (h : Approx p q) (hm : 0 < m) (hb : b ≤ 2*m*q)
    (hl : 3*(m:ℝ) ≤ p*(b:ℝ)-q*(a:ℝ)) (hh : p*(b:ℝ)-q*(a:ℝ) < 4*(m:ℝ)) :
    0 < slope*b-a ∧ ((q:ℝ)*(slope*b-a) < 6*m) := by
  have hq : 0 < q := lt_of_lt_of_le (by decide) h.large
  have bound : |((p:ℝ)-slope*q)*b| ≤ 2*m := by
    rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) b)]
    apply (mul_le_mul h.near (by exact_mod_cast hb : (b:ℝ) ≤ 2*m*q) (by positivity) (by positivity)).trans
    exact le_of_eq (by field_simp)
  obtain ⟨h1,h2⟩ := abs_le.mp bound
  have hp : (0:ℝ) < m := by exact_mod_cast hm
  have h3 : 0 < (q:ℝ)*(slope*b-a) := by linarith
  exact ⟨pos_of_mul_pos_right h3 (by positivity),by linarith⟩

lemma slack_log (hp : 0 < δ) (hu : δ ≤ 1) : δ/2 ≤ log (1+δ) := by
  apply le_trans _ (one_sub_inv_le_log_of_pos (by positivity : 0 < 1+δ))
  rw [le_sub_comm,inv_le_iff_one_le_mul₀ (by positivity : 0 < 1+δ)]
  nlinarith

lemma Approx.good_ratio (h : Approx p q) (hm : 0 < m) (hb : b ≤ 2*m*q)
    (hl : 3*(m:ℝ) ≤ p*(b:ℝ)-q*(a:ℝ)) (hh : p*(b:ℝ)-q*(a:ℝ) < 4*(m:ℝ))
    (hp : 0 < δ) (hu : δ ≤ 1) (hr : 12*(m:ℝ) ≤ δ*q) :
    ratio a b ≤ 1 ∧ 1 < (1+δ)*ratio a b := by
  have hq : 0 < q := lt_of_lt_of_le (by decide) h.large
  obtain ⟨hb,hs⟩ := h.near_line hm hb hl hh
  have hle : slope*b-a < δ/2 := by
    apply lt_of_mul_lt_mul_left _ (by positivity : (0:ℝ) ≤ q)
    linarith
  rw [←log_le_log_iff (ratio_pos a b) one_pos,←log_lt_log_iff one_pos
    (mul_pos (by positivity) (ratio_pos a b)),log_one,log_mul (by positivity)
    (ratio_pos a b).ne',log_ratio]
  have hp2 : 0 < log 2 := log_pos (by norm_num)
  have hc : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  constructor
  · exact mul_nonpos_of_nonpos_of_nonneg (by linarith) hp2.le
  · linarith [mul_le_of_le_one_right hb.le hc,slack_log hp hu]

theorem rational_cover {G : Type*} [AddCommGroup G] {u v : G}
    (h : Approx p q) (hs : Spans u v) (hu : m • u = 0) (hv : m • v = 0)
    (hm : 0 < m) (hp : 0 < δ) (hδ : δ ≤ 1) (hr : 12*(m:ℝ) ≤ δ*q) :
    Cover u v (4*m*q) δ := by
  intro z
  obtain ⟨a,b,ha,hb,hz,hl,hh⟩ := tag_box hs hu hv hm h.large h.lo h.hi h.prime z
  have hb' : b ≤ 4*m*q := by linarith [Nat.zero_le (m*q)]
  exact ⟨a,b,ha,hb',hz,h.good_ratio hm hb hl hh hp hδ hr⟩

end
end CollatzVisits.Clocks

#print axioms CollatzVisits.Clocks.rational_cover
#print axioms CollatzVisits.Clocks.slope_irrational
