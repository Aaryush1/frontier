import LatticeInteger
/-!
# A sufficient condition using a tilted first reciprocal moment

For every s>0 the score uses only the least residue and the number of
odd letters. An unbounded orbit forces summability of an inverse power
of these scores, hence growth beyond a critical polynomial envelope.
-/
open CollatzVisits Finset Real Filter
open scoped Topology
namespace CollatzLattice
noncomputable section

def moment (s : ℝ) (k : ℕ) : ℝ :=
  ∑ w ∈ words k, ((3:ℝ)^w.card / 2^k)^(1+s) / residue k w

lemma moment_term (s : ℝ) {k x : ℕ} (hx : x ∈ Icc 1 (2^k)) :
    ((3:ℝ)^(code k x).card / 2^k)^(1+s) / residue k (code k x) =
      (T^[k] x:ℝ)^s / ((x:ℝ)*exp (cost k x))^(1+s) := by
  have hh := (mem_Icc.mp hx).1
  have hh' := orbit_pos hh k
  have he : (3:ℝ)^(code k x).card / 2^k = T^[k] x / ((x:ℝ)*exp (cost k x)) := by
    rw [div_eq_div_iff (by positivity) (by positivity),mul_comm (T^[k] x:ℝ),scale_eq hh]
    ring
  rw [he,div_rpow (by positivity) (by positivity),residue_code hx,
    rpow_add (by positivity : (0:ℝ)<T^[k] x),rpow_one]
  field_simp

theorem moment_exact (s : ℝ) (k : ℕ) :
    moment s k = ∑ x ∈ Icc 1 (2^k), (T^[k] x:ℝ)^s / ((x:ℝ)*exp (cost k x))^(1+s) := by
  rw [moment,←word_image,sum_image (code_inj _)]
  exact sum_congr rfl (fun _ hx ↦ moment_term s hx)

lemma moment_lower {s : ℝ} (hs : 0 < s) {x : ℕ} (hx : 0 < x) (h : Escapes x)
    {k : ℕ} (hk : x ≤ k) :
    (T^[k] x:ℝ)^s / ((x:ℝ)*exp 133)^(1+s) ≤ moment s k := by
  rw [moment_exact]
  refine le_trans ?_ (single_le_sum (f:=fun n ↦
    (T^[k] n:ℝ)^s / ((n:ℝ)*exp (cost k n))^(1+s)) (fun _ _ ↦ by positivity)
    (mem_Icc.mpr ⟨hx,hk.trans Nat.lt_two_pow_self.le⟩))
  gcongr
  exact cost_simple hx (Function.Injective.injOn h)

theorem moment_escape {s : ℝ} (hs : 0 < s) (h : Escape) :
    Summable (fun k : ℕ ↦ moment s k ^ (-(19/20:ℝ)/s)) := by
  obtain ⟨x,hx,he⟩ := h
  let C := ((x:ℝ)*exp 133)^(1+s)
  let e := -(19/20:ℝ)/s
  have hc : 0 < C := by unfold C; positivity
  have hn : e ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by norm_num) hs.le
  have ht := (summability_subunit hx he).div_const (C^e)
  apply (summable_nat_add_iff x).mp
  refine Summable.of_nonneg_of_le ?_ ?_ ((summable_nat_add_iff x).mpr ht)
  · intro k
    have hl := moment_lower hs hx he (Nat.le_add_left x k)
    exact rpow_nonneg (le_trans (by positivity) hl) _
  intro k
  have hy := orbit_pos hx (k+x)
  have hl := moment_lower hs hx he (Nat.le_add_left x k)
  refine (rpow_le_rpow_of_nonpos (by positivity) hl hn).trans_eq ?_
  change ((T^[k+x] x:ℝ)^s / C)^e = (T^[k+x] x:ℝ)^(-(19/20:ℝ)) / C^e
  rw [div_rpow (by positivity) hc.le,←rpow_mul (by positivity)]
  have heq : s*e = -(19/20:ℝ) := by unfold e;field_simp
  rw [heq]

lemma power_diverges {s : ℝ} (hs : 0 < s) {C : ℝ} (hC : 0 < C) :
    ¬Summable (fun k : ℕ ↦ (C * (k:ℝ)^(20*s/19))^(-(19/20:ℝ)/s)) := by
  intro hh
  have hs' : Summable (fun k : ℕ ↦ (1:ℝ)/(k:ℝ)) := by
    have ht := hh.div_const (C^(-(19/20:ℝ)/s))
    apply (summable_nat_add_iff 1).mp
    refine ((summable_nat_add_iff 1).mpr ht).congr (fun k ↦ ?_)
    rw [mul_rpow hC.le (by positivity),←rpow_mul (by positivity),
      show (20*s/19)*(-(19/20)/s) = -(1:ℝ) by field_simp,rpow_neg_one,one_div]
    field_simp
  exact Real.not_summable_one_div_natCast hs'

theorem moment_polynomial {s : ℝ} (hs : 0 < s) {C : ℝ} (hC : 0 < C)
    (h : ∀ᶠ k : ℕ in atTop, moment s k ≤ C * (k:ℝ)^(20*s/19)) :
    ¬Escape := by
  intro he
  obtain ⟨N,hN⟩ := eventually_atTop.1 h
  apply power_diverges hs hC
  apply (summable_nat_add_iff N).mp
  refine Summable.of_nonneg_of_le (fun _ ↦ rpow_nonneg (by positivity) _)
    ?_ ((summable_nat_add_iff N).mpr (moment_escape hs he))
  intro k
  have hp : 0 < moment s (k+N) := by
    rw [moment_exact]
    apply lt_of_lt_of_le _ (single_le_sum (f:=fun n ↦
      (T^[k+N] n:ℝ)^s / ((n:ℝ)*exp (cost (k+N) n))^(1+s)) (fun _ _ ↦ by positivity)
      (mem_Icc.mpr ⟨le_refl 1,one_le_pow₀ (by decide)⟩))
    have hh := orbit_pos (by decide : 0 < 1) (k+N)
    positivity
  exact rpow_le_rpow_of_nonpos hp (hN _ (Nat.le_add_left N k))
    (div_nonpos_of_nonpos_of_nonneg (by norm_num) hs.le)

theorem moment_sufficient {s : ℝ} (hs : 0 < s) {C : ℝ} (hC : 0 < C) (hf : safe)
    (h : ∀ᶠ k : ℕ in atTop, moment s k ≤ C * (k:ℝ)^(20*s/19)) :
    Converges :=
  convergence_iff.mpr ⟨safe_iff.mp hf,moment_polynomial hs hC h⟩

end
end CollatzLattice
