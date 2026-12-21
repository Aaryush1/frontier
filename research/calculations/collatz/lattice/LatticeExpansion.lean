import LatticeProfile
/-!
# Exact decomposition up to an additive error tending to zero

The sum of all nontrivial cycle contributions may be infinite in number.
After subtracting it the expectation tends to the surviving mass, even
when nontrivial cycles and escape trajectories coexist.
-/
open CollatzVisits Finset Real Filter
open scoped Topology Classical
namespace CollatzLattice
noncomputable section

lemma Mean.bound {a : ℝ} (h : Mean a) : a ≤ 1/9 := by
  obtain ⟨y,p,hy,hp,he,hc⟩ := h
  have hu : cost p y ≤ (p:ℝ)*(1/9) := by
    calc
      _ ≤ ∑ _ ∈ range p, (1/9:ℝ) := by
        apply sum_le_sum
        intro i _
        refine (fee_le _).trans ?_
        have hx : (3:ℝ) ≤ T^[i] y := by
          exact_mod_cast (show 3 ≤ T^[i] y from loop_large hy hp he i)
        split
        · norm_num
        have h1 := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<3) hx
        rw [one_div] at h1
        linarith
      _ = _ := by simp
  rw [hc] at hu
  exact le_of_mul_le_mul_left hu (by positivity)

lemma cutoff_exp {a : ℝ} (ha : Mean a) {k x : ℕ} (hk : 2^k ≤ x) :
    exp (2*k*a) ≤ (x:ℝ)^(1/2:ℝ) := by
  have ha' : exp (4*a) ≤ (2:ℝ) := by
    apply le_of_sq_le_sq _ (by norm_num)
    rw [sq,←exp_add]
    exact (exp_le_exp.mpr (by linarith [ha.bound] : 4*a+4*a ≤ 1)).trans
      (exp_one_lt_three.le.trans (by norm_num))
  rw [←sqrt_eq_rpow]
  apply le_sqrt_of_sq_le
  rw [sq,←exp_add,show 2*k*a+2*k*a = (k:ℝ)*(4*a) by ring,exp_nat_mul]
  exact (pow_le_pow_left₀ (exp_pos _).le ha' _).trans (by exact_mod_cast hk)

lemma cutoff_series {k x : ℕ} (hk : 2^k ≤ x) :
    seriesTerm k x ≤ exp 532 * (1 / (x:ℝ)^(3/2:ℝ)) := by
  rw [seriesTerm]
  split
  · rename_i h
    have hx := h.positive
    calc
      _ ≤ (x:ℝ)^(1/2:ℝ) * (exp 532 * (1 / (x:ℝ)^2)) :=
        mul_le_mul (cutoff_exp h.mean hk) (h.coeff_le k) (h.coeff_pos _).le (by positivity)
      _ = _ := by
        have he : (x:ℝ)^(1/2:ℝ) * (x:ℝ)^(3/2:ℝ) = (x:ℝ)^2 := by
          rw [←rpow_add (by positivity),show (1/2:ℝ) + 3/2 = (2:ℕ) by norm_num,rpow_natCast]
        rw [←he]
        field_simp
  positivity

def actual (k x : ℕ) : ℝ :=
  if x ∈ Icc 1 (2^k) ∧ 2 < T^[k] x then exp (2 * cost k x) / (x:ℝ)^2 else 0

lemma actual_finite (k : ℕ) : Summable (actual k) := by
  apply summable_of_ne_finset_zero (s := Icc 1 (2^k))
  exact fun x hx ↦ if_neg (fun h ↦ hx h.1)

lemma actual_sum (k : ℕ) : ∑' x, actual k x = V k := by
  rw [V_exact,tsum_eq_sum (f:=actual k) (s:=Icc 1 (2^k)) (fun i hi ↦ if_neg (fun h ↦ hi h.1))]
  exact sum_congr rfl (fun x hx ↦ by simp [actual,hx])

lemma actual_eq {k x : ℕ} (hx : x ∈ Icc 1 (2^k)) (h : Basin x) (hk : h.entry ≤ k) :
    actual k x = seriesTerm k x := by
  rw [actual,if_pos ⟨hx,h.large _⟩,seriesTerm,dif_pos h,h.profile_weight,h.agrees hk]

lemma actual_early {k x : ℕ} (hx : x ∈ Icc 1 (2^k))
    (h : ∀ hh : Basin x, k < hh.entry) :
    actual k x ≤ exp 266 * (1 / (x:ℝ)^2) := by
  rw [actual]
  split
  · rename_i hk
    have hinj : Set.InjOn (fun i ↦ T^[i] x) ↑(range k) := by
      by_contra he
      obtain ⟨i,j,hij,hjk,hij'⟩ := repeats he
      have hl := (loop_of_repeat hij' hij).extend (show i ≤ k by omega)
      have hb : Basin x := ⟨k,hk.2,hl⟩
      exact Nat.find_min hb (h hb) ⟨hk.2,hl⟩
    rw [mul_one_div]
    exact div_le_div_of_nonneg_right (exp_le_exp.mpr
      (by linarith [cost_simple (mem_Icc.mp hx).1 hinj])) (sq_nonneg _)
  positivity

lemma series_early {k x : ℕ} (h : ∀ hh : Basin x, k < hh.entry) :
    seriesTerm k x ≤ exp 266 * (1 / (x:ℝ)^2) := by
  rw [seriesTerm]
  split
  · rename_i hh
    rw [hh.profile_weight,mul_one_div]
    exact div_le_div_of_nonneg_right (exp_le_exp.mpr
      (by linarith [hh.before (h hh).le])) (sq_nonneg _)
  positivity

lemma error_bound (k x : ℕ) :
    |actual k x - seriesTerm k x| ≤
      exp 266 * (1 / (x:ℝ)^2) + exp 532 * (1 / (x:ℝ)^(3/2:ℝ)) := by
  have ht := series_nonneg k x
  have h0 : 0 ≤ actual k x := by rw [actual];split <;> positivity
  by_cases hx : x ∈ Icc 1 (2^k)
  · by_cases h : ∀ hh : Basin x, k < hh.entry
    · refine le_trans (b:=exp 266 * (1 / (x:ℝ)^2)) ?_ (le_add_of_nonneg_right (by positivity))
      exact abs_sub_le_iff.mpr ⟨(sub_le_self _ ht).trans (actual_early hx h),
        (sub_le_self _ h0).trans (series_early h)⟩
    push Not at h
    obtain ⟨hh,hk⟩ := h
    rw [actual_eq hx hh hk,sub_self,abs_zero]
    positivity
  rw [actual,if_neg (fun h ↦ hx h.1),zero_sub,abs_neg,abs_of_nonneg ht]
  by_cases h : x = 0
  · have he : ¬Basin x := fun he ↦ he.positive.ne' h
    rw [seriesTerm,dif_neg he]
    positivity
  rw [mem_Icc] at hx
  exact (cutoff_series (by omega : 2^k ≤ x)).trans (le_add_of_nonneg_left (by positivity))

lemma Escapes.not_basin {x : ℕ} (h : Escapes x) : ¬Basin x := by
  rintro ⟨i,_,p,hp,he⟩
  rw [←Function.iterate_add_apply] at he
  exact (by omega : p+i ≠ i) (h he)

lemma error_limit (x : ℕ) :
    Tendsto (fun k ↦ actual k x - seriesTerm k x) atTop (𝓝 (survivor 2 x)) := by
  by_cases hx : Escapes x
  · have hp : 0 < x := lt_trans (by decide : 0<2) (hx.large 0)
    refine (survivor_limit hp hx 2).congr' ((eventually_ge_atTop x).mono (fun k hk ↦ ?_))
    dsimp only
    rw [actual,if_pos ⟨mem_Icc.mpr ⟨hp,hk.trans Nat.lt_two_pow_self.le⟩,hx.large _⟩,
      seriesTerm,dif_neg hx.not_basin,sub_zero]
  rw [survivor,if_neg hx]
  by_cases h : Basin x
  · refine tendsto_const_nhds.congr' ((eventually_ge_atTop (h.entry+x)).mono (fun k hk ↦ ?_))
    have hi := (show x ≤ k by omega).trans Nat.lt_two_pow_self.le
    dsimp only
    rw [actual_eq (mem_Icc.mpr ⟨h.positive,hi⟩) h (by omega),sub_self]
  obtain ⟨i,hi⟩ := not_escapes hx
  refine tendsto_const_nhds.congr' ((eventually_ge_atTop i).mono (fun k hk ↦ ?_))
  dsimp only
  rw [seriesTerm,dif_neg h,actual,if_neg (fun he ↦ h ⟨k,he.2,hi.extend hk⟩),sub_self]

theorem expansion :
    Tendsto (fun k ↦ V k - spectrum k) atTop (𝓝 (residual 2)) := by
  have hs := (Real.summable_one_div_nat_pow.mpr (by decide : 1<2)).mul_left (exp 266)
  have ht := (Real.summable_one_div_nat_rpow.mpr (by norm_num : (1:ℝ)<3/2)).mul_left (exp 532)
  have he := tendsto_tsum_of_dominated_convergence
    (f:=fun k x ↦ actual k x - seriesTerm k x) (g:=survivor 2)
    (hs.add ht) error_limit (Eventually.of_forall fun k x ↦ by
      rw [Real.norm_eq_abs]
      exact error_bound k x)
  exact he.congr' (Eventually.of_forall fun k ↦ by
    rw [(actual_finite k).tsum_sub (series_bound k),actual_sum];rfl)

end
end CollatzLattice
