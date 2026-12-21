import LatticeLimit
/-!
# A pure integer form of the criteria

A fixed positive cycle can be detected by a single word. The absence of
unbounded orbits is equivalent to an infinite family of finite level tests
on the least strictly positive residues.
-/
open CollatzVisits Finset Real Filter
open scoped Topology
namespace CollatzLattice
noncomputable section

def safe : Prop := ∀ k, ∀ w ∈ words k, test k w → residue k w ≤ 2

def floorTest (R k : ℕ) : Prop := ∀ w ∈ words k, R * 3^w.card ≤ 2^k * residue k w

lemma safe_iff : safe ↔ ¬Nontrivial := by
  constructor
  · rintro h ⟨y,hy,hp⟩
    obtain ⟨k,w,hw,rfl,ht⟩ := (onLoop_iff_test (by omega : 0 < y)).mp hp
    exact hy.not_ge (h k w hw ht)
  intro h k w hw ht
  exact le_of_not_gt fun he ↦ h ⟨_,he,
    (onLoop_iff_test (lift_bounds hw).1).mpr ⟨k,w,hw,rfl,ht⟩⟩

lemma floorTest_iff (R k : ℕ) :
    floorTest R k ↔ ∀ x ∈ Icc 1 (2^k), (R:ℝ) ≤ x * exp (cost k x) := by
  have hc (x : ℕ) (hx : x ∈ Icc 1 (2^k)) :
      R * 3^(code k x).card ≤ 2^k * residue k (code k x) ↔ (R:ℝ) ≤ x * exp (cost k x) := by
    rw [residue_code hx]
    have he : (2:ℝ)^k * T^[k] x = x * exp (cost k x) * 3^(code k x).card := by
      rw [scale_eq (mem_Icc.mp hx).1]
      ring
    rw [← mul_le_mul_iff_left₀ (by positivity : (0:ℝ) < 3^(code k x).card),← he]
    exact_mod_cast Iff.rfl
  constructor
  · exact fun h x hx ↦ (hc x hx).mp (h _ (code_mem _ _))
  intro h w hw
  obtain ⟨x,hx,rfl⟩ := origin hw
  exact (hc x hx).mpr (h x hx)

lemma no_escape_floors (h : ¬Escape) (R : ℕ) :
    ∀ᶠ k in atTop, floorTest R k := by
  have hlim := U_zero_iff.mpr h
  have hp : 0 < 1/((R:ℝ)+1)^2 := by positivity
  refine (hlim.eventually (gt_mem_nhds hp)).mono (fun k hk ↦ ?_)
  rw [floorTest_iff]
  intro x hx
  have hu : exp (-2 * cost k x) / (x:ℝ)^2 ≤ U k := by
    rw [U_exact]
    exact single_le_sum (f:=fun n ↦ exp (-2 * cost k n) / (n:ℝ)^2)
      (fun _ _ ↦ by positivity) hx
  have hh := (mem_Icc.mp hx).1
  have he : exp (-2*cost k x)/(x:ℝ)^2 = 1 / ((x:ℝ) * exp (cost k x))^2 := by
    rw [neg_mul,exp_neg,two_mul,exp_add]
    field_simp
  rw [he] at hu
  by_contra! hn
  have hm : ((x:ℝ)*exp (cost k x))^2 ≤ ((R:ℝ)+1)^2 :=
    pow_le_pow_left₀ (by positivity) (by linarith) _
  exact (lt_of_le_of_lt hu hk).not_ge (one_div_le_one_div_of_le (by positivity) hm)

theorem floorTest_complete : (∀ R : ℕ, ∃ k, floorTest R k) ↔ ¬ Escape := by
  refine ⟨?_,fun h R ↦ (no_escape_floors h R).exists⟩
  rintro h ⟨x,hx,he⟩
  obtain ⟨R,hR⟩ := exists_nat_gt ((x:ℝ)*exp 133)
  obtain ⟨k,hk⟩ := h R
  by_cases hi : x ≤ 2^k
  · have hf := (floorTest_iff R k).mp hk x (mem_Icc.mpr ⟨hx,hi⟩)
    have hu := cost_simple (k:=k) hx (Function.Injective.injOn he)
    exact hR.not_ge (hf.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr hu) (by positivity)))
  have hf := hk ∅ (mem_powerset.mpr (empty_subset _))
  have hu := (lift_bounds (w:=∅) (k:=k) (mem_powerset.mpr (empty_subset _))).2.1
  simp only [card_empty,pow_zero,mul_one] at hf hu
  have hl : R ≤ x := (hf.trans (by simpa using Nat.mul_le_mul_left (2^k) hu)).trans
    (le_of_not_ge hi)
  exact hR.not_ge ((Nat.cast_le.mpr hl).trans
    (le_mul_of_one_le_right (by positivity) (one_le_exp_iff.mpr (by norm_num))))

theorem integer_criterion :
    Converges ↔ safe ∧ ∀ R : ℕ, ∃ k, floorTest R k := by
  rw [convergence_iff,safe_iff,floorTest_complete]

end
end CollatzLattice
