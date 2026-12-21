import EarlyLanding

/-!
# Injectively translating short first-entry paths
-/
open Finset Real CollatzConjecture
namespace CollatzVisits.Transfer
open CollatzVisits.Twins
noncomputable section


open Filter Topology
open scoped Classical
variable {M X x y z j k d n R : ℕ}

def crossing (M x : ℕ) :=
  if h : ∃ i : ℕ, T^[i] x ≤ M then Nat.find h else 0

def endpoint (M x : ℕ) := T^[crossing M x] x

lemma crossing_min (h : T^[n] x ≤ M) :
    crossing M x ≤ n ∧ endpoint M x ≤ M ∧ ∀ i < crossing M x, M < T^[i] x := by
  have h' : ∃ i : ℕ, T^[i] x ≤ M := ⟨n,h⟩
  unfold endpoint crossing
  rw [dif_pos h']
  exact ⟨Nat.find_min' h' h,Nat.find_spec h',fun i hi ↦ lt_of_not_ge (Nat.find_min h' hi)⟩

lemma crossing_eq (h : T^[j] x ≤ M) (h' : ∀ i < j, M < T^[i] x) :
    crossing M x = j := by
  obtain ⟨le,ht,_⟩ := crossing_min h
  exact le.antisymm (le_of_not_gt fun e ↦ (h' _ e).not_ge ht)

lemma landed (h : T^[n] x ≤ M) :
    entry collatzStep M x = some (endpoint M x) := by
  have h' : ∃ i : ℕ, T^[i] x ≤ M := ⟨n,h⟩
  rw [same_entry,entry,dif_pos h',endpoint,crossing,dif_pos h']

/-- On a parity cylinder of length j, translate the landing by 3^n d. -/
def raiseStart (j n d x : ℕ) := 2^j * (3^(n-odds j x)*d) + x

lemma raise_earlier (hi : k ≤ j) (x n d : ℕ) :
    T^[k] x ≤ T^[k] (raiseStart j n d x) := by
  unfold raiseStart
  rw [show 2^j = 2^k*2^(j-k) by rw [←pow_add,Nat.add_sub_of_le hi],mul_assoc,(separate _ _ _).2]
  exact Nat.le_add_left _ _

lemma raise_at (hj : j ≤ n) (x d : ℕ) :
    T^[j] (raiseStart j n d x) = 3^n*d + T^[j] x := by
  unfold raiseStart
  rw [(separate _ _ _).2,←mul_assoc,←pow_add,Nat.add_sub_of_le ((odds_le j x).trans hj)]

lemma raise_size (hj : j ≤ n) (x d : ℕ) :
    x ≤ raiseStart j n d x ∧ raiseStart j n d x ≤ 6^n*d+x := by
  refine ⟨Nat.le_add_left _ _,?_⟩
  unfold raiseStart
  rw [←mul_assoc,show 6^n = 2^n*3^n by rw [←mul_pow];rfl]
  exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.mul_le_mul
    (Nat.pow_le_pow_right (by decide) hj)
    (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)))) _

lemma raise_injective (j n d : ℕ) : Function.Injective (raiseStart j n d) := by
  intro x y e
  have ho : odds j x = odds j y := by
    unfold raiseStart at e
    exact (separate j x (3^(n-odds j x)*d)).1.symm.trans
      ((congrArg (odds j) e).trans (separate _ _ _).1)
  unfold raiseStart at e
  rw [ho] at e
  exact Nat.add_left_cancel e

def liftStart (M n d x : ℕ) := raiseStart (crossing M x) n d x

lemma lift_result (h : T^[n] x ≤ M) (hy : 3^n*d + endpoint M x ≤ M) :
    crossing M (liftStart M n d x) = crossing M x ∧
    entry collatzStep M (liftStart M n d x) = some (3^n*d + endpoint M x) := by
  obtain ⟨le,_,earlier⟩ := crossing_min h
  have e : T^[crossing M x] (liftStart M n d x) = 3^n*d + endpoint M x := raise_at le x d
  have ht := e.le.trans hy
  have he := crossing_eq ht (fun i hi ↦ (earlier i hi).trans_le (raise_earlier hi.le x n d))
  refine ⟨he,?_⟩
  rw [landed ht,endpoint,he,e]

lemma lift_inj (hx : T^[n] x ≤ M) (hy : T^[n] y ≤ M)
    (h : 3^n*d + endpoint M x ≤ M) (h' : 3^n*d + endpoint M y ≤ M)
    (e : liftStart M n d x = liftStart M n d y) : x = y := by
  have eq : crossing M x = crossing M y :=
    (lift_result hx h).1.symm.trans ((congrArg (crossing M) e).trans (lift_result hy h').1)
  unfold liftStart at e
  rw [eq] at e
  exact raise_injective _ _ _ e

lemma state_inj (hj : j ≤ n) (hmod : x % 2^n = y % 2^n) (h : T^[j] x = T^[j] y) :
    x = y := by
  have dv : 2^j ∣ (2:ℕ)^n := pow_dvd_pow _ hj
  have hm := (Nat.mod_mod_of_dvd x dv).symm.trans
    ((congrArg (fun a ↦ a%2^j) hmod).trans (Nat.mod_mod_of_dvd y dv))
  have hx := Nat.div_add_mod x (2^j)
  have hy := Nat.div_add_mod y (2^j)
  nth_rw 1 [←hx] at h
  nth_rw 1 [←hy] at h
  rw [(separate _ _ _).2,(separate _ _ _).2,hm] at h
  have hq := Nat.eq_of_mul_eq_mul_left (by positivity) (Nat.add_right_cancel h)
  rw [←hx,←hy,hm,hq]


end
end CollatzVisits.Transfer
