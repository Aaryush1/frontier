import LatticeCost
/-!
# A finite witness for membership of any positive cycle

The bound involves no trial division or unknown trajectory constant.
The bit threshold 256 is used for convenience.
-/
open CollatzVisits CollatzConjecture Finset Filter Real
open scoped Topology
namespace CollatzLattice
noncomputable section

def OnLoop (y : ℕ) : Prop := ∃ p : ℕ, 0 < p ∧ T^[p] y = y

def Nontrivial : Prop := ∃ y : ℕ, 2 < y ∧ OnLoop y

def Escapes (x : ℕ) : Prop := Function.Injective (fun i ↦ T^[i] x)

def Escape : Prop := ∃ x : ℕ, 0 < x ∧ Escapes x

def Converges : Prop := ∀ x : ℕ, 0 < x → ∃ j : ℕ, collatzStep^[j] x = 1

/-- The decision test on an individual word uses only natural numbers. -/
def test (k : ℕ) (w : Finset ℕ) : Prop :=
  2^256 * (2^k * residue k w - payload k w) < 2^k * residue k w

lemma loop_of_repeat {x i j : ℕ} (h : T^[i] x = T^[j] x) (hij : i < j) :
    OnLoop (T^[i] x) := by
  refine ⟨j-i,by omega,?_⟩
  rw [← Function.iterate_add_apply,Nat.sub_add_cancel hij.le,h]

lemma repeats {x k : ℕ} (h : ¬ Set.InjOn (fun i ↦ T^[i] x) ↑(range k)) :
    ∃ i j : ℕ, i < j ∧ j < k ∧ T^[i] x = T^[j] x := by
  rw [Set.InjOn] at h
  push Not at h
  obtain ⟨i,hi,j,hj,he,hne⟩ := h
  rcases lt_or_gt_of_ne hne with hlt|hlt
  · exact ⟨i,j,hlt,mem_range.mp hj,he⟩
  exact ⟨j,i,hlt,mem_range.mp hi,he.symm⟩

lemma not_escapes {x : ℕ} (h : ¬Escapes x) : ∃ i : ℕ, OnLoop (T^[i] x) := by
  rw [Escapes,Function.Injective] at h
  push Not at h
  obtain ⟨i,j,he,hne⟩ := h
  rcases lt_or_gt_of_ne hne with hlt|hlt
  · exact ⟨i,loop_of_repeat he hlt⟩
  exact ⟨j,loop_of_repeat he.symm hlt⟩

lemma OnLoop.after {y : ℕ} (hy : OnLoop y) (t : ℕ) : OnLoop (T^[t] y) := by
  obtain ⟨p,hp,he⟩ := hy
  refine ⟨p,hp,?_⟩
  rw [←Function.iterate_add_apply,add_comm,Function.iterate_add_apply,he]

lemma OnLoop.extend {x i k : ℕ} (h : OnLoop (T^[i] x)) (hik : i ≤ k) :
    OnLoop (T^[k] x) := by
  simpa [← Function.iterate_add_apply,Nat.sub_add_cancel hik] using h.after (k-i)

lemma iter_loop {y p : ℕ} (he : T^[p] y = y) (j : ℕ) : T^[p*j] y = y := by
  induction j with
  | zero => simp
  | succ j ih => rw [Nat.mul_succ,Function.iterate_add_apply,he,ih]

lemma tiny {x : ℕ} (hx : x ≤ 2) (k : ℕ) : T^[k] x ≤ 2 := by
  induction k with
  | zero => exact hx
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    generalize T^[k] x = y at ih ⊢
    interval_cases y <;> decide

lemma loop_large {y p : ℕ} (hy : 2 < y) (hp : 0 < p) (he : T^[p] y = y) (k : ℕ) :
    2 < T^[k] y := by
  by_contra! h
  have ht := tiny h (p*k-k)
  have hk : k ≤ p*k := by simpa using Nat.mul_le_mul_right k (show 1 ≤ p from hp)
  rw [←Function.iterate_add_apply,Nat.sub_add_cancel hk,iter_loop he] at ht
  exact hy.not_ge ht

lemma cost_loop_pos {y p : ℕ} (hy : 0 < y) (hp : 0 < p) (he : T^[p] y = y) :
    0 < cost p y := by
  refine lt_of_le_of_ne (cost_nonneg _ _) ?_
  intro eq
  have h := scale_eq hy p
  rw [he,←eq,exp_zero,mul_one] at h
  have hpow : (2:ℕ)^p = 3^(code p y).card := by
    exact_mod_cast mul_right_cancel₀ (by positivity : (y:ℝ) ≠ 0) h
  have hv : Even ((2:ℕ)^p) := Even.pow_of_ne_zero (by decide) hp.ne'
  rw [hpow] at hv
  have hv' : Odd ((3:ℕ)^(code p y).card) := Odd.pow (by decide)
  rw [Nat.odd_iff] at hv'
  rw [Nat.even_iff] at hv
  omega

lemma cost_blocks {y p : ℕ} (he : T^[p] y = y) (j : ℕ) :
    cost (p*j) y = j * cost p y := by
  induction j with
  | zero => simp [cost]
  | succ j ih => rw [Nat.mul_succ,cost_add,ih,iter_loop he]; push_cast; ring

lemma cost_atTop {x i : ℕ} (hx : 0 < x) (h : OnLoop (T^[i] x)) :
    Tendsto (fun k : ℕ ↦ cost k x) atTop atTop := by
  obtain ⟨p,hp,he⟩ := h
  have hpos := cost_loop_pos (orbit_pos hx _) hp he
  refine tendsto_atTop.2 (fun a ↦ ?_)
  obtain ⟨j,hj⟩ := exists_nat_gt (a / cost p (T^[i] x))
  refine (eventually_ge_atTop (i+p*j)).mono (fun k hk ↦ le_trans ?_ (cost_mono x hk))
  change a ≤ cost (i+p*j) x
  rw [cost_add,cost_blocks he]
  exact ((div_lt_iff₀ hpos).mp hj).le.trans (le_add_of_nonneg_left (cost_nonneg _ _))

lemma test_iff {k : ℕ} {w : Finset ℕ} (hw : w ∈ words k) :
    test k w ↔ (2:ℝ)^256 < ratio k w := by
  have ht := (lift_bounds hw).2.2.1
  have hp : (payload k w:ℝ) < 2^k * (residue k w:ℝ) := by exact_mod_cast ht
  rw [ratio,lt_div_iff₀ (sub_pos.mpr hp)]
  unfold test
  rw [← Nat.cast_lt (α:=ℝ),Nat.cast_mul,Nat.cast_sub ht.le]
  push_cast
  norm_num

theorem onLoop_iff_test {y : ℕ} (hy : 0 < y) :
    OnLoop y ↔ ∃ k : ℕ, ∃ w ∈ words k, residue k w = y ∧ test k w := by
  constructor
  · rintro ⟨p,hp,he⟩
    have hpos := cost_loop_pos hy hp he
    obtain ⟨j,hj⟩ := exists_nat_gt (log (2^256) / cost p y)
    let k := p*(j+y)
    have hky : y ≤ k := le_trans (by omega : y ≤ j+y) (by
      simpa [k] using Nat.mul_le_mul_right (j+y) (show 1 ≤ p from hp))
    have hx : y ∈ Icc 1 (2^k) := mem_Icc.mpr ⟨hy,hky.trans Nat.lt_two_pow_self.le⟩
    refine ⟨k,code k y,code_mem _ _,?_,(test_iff (code_mem k y)).mpr ?_⟩
    · rw [residue_code hx,iter_loop he]
    rw [ratio_eq hx,← log_lt_log_iff (by positivity) (by positivity),log_exp,cost_blocks he]
    exact lt_of_lt_of_le ((div_lt_iff₀ hpos).mp hj) (mul_le_mul_of_nonneg_right
      (by exact_mod_cast Nat.le_add_right j y) hpos.le)
  rintro ⟨k,w,hw,rfl,ht⟩
  obtain ⟨x,hx,rfl⟩ := origin hw
  rw [residue_code hx]
  rw [test_iff (code_mem _ _),ratio_eq hx] at ht
  by_cases hinj : Set.InjOn (fun i ↦ T^[i] x) ↑(range k)
  · exfalso
    refine ht.not_ge ((exp_le_exp.mpr (cost_simple (mem_Icc.mp hx).1 hinj)).trans ?_)
    rw [show (133:ℝ) = (133:ℕ)*1 by norm_num,exp_nat_mul]
    exact (pow_le_pow_left₀ (exp_pos _).le exp_one_lt_three.le _).trans (by norm_num)
  obtain ⟨i,j,hij,hjk,he⟩ := repeats hinj
  exact (loop_of_repeat he hij).extend (by omega)

end
end CollatzLattice
