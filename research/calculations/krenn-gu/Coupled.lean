import Scalar
/-!  The Krenn–Gu equation system. -/
open MonochromaticQuantumGraph
namespace OpenProblemsAttempt.KG
noncomputable section
variable {A : Type}

def cross (K : Binary A) (u v : A) (l r : Multiset A) :=
  K (u ::ₘ l) (v ::ₘ r)

def total (K : Binary A) (u v : A) (e : ℂ) (l r : Multiset A) :=
  K l (u ::ₘ v ::ₘ r) + e * K l r

def unit0 (l r : Multiset A) : ℂ := by classical exact if l=0 ∧ r=0 then 1 else 0

def residual (K : Binary A) (u v : A) (d e : ℂ) (l r : Multiset A) :=
  d * total K u v e l r - unit0 l r

lemma move_residual (K : Binary A) (u v : A) (d e : ℂ) (l r : Multiset A) :
    move (residual K u v d e) l r = d * move (total K u v e) l r := by
  unfold move residual
  simp only [unit0,Multiset.cons_ne_zero,false_and,and_false,
    if_false,sub_zero,each_left,mul_sub]

variable (K : Binary A) (sym : ∀ l r, K l r = K r l) (hK : ∀ l r, move K l r = 0)

include sym hK in
lemma transfer_C (u v : A) (d e : ℂ) (l r : Multiset A) :
    d * move (cross K u v) l r = residual K u v d e r l - residual K u v d e l r := by
  have z := move_add K l r (u ::ₘ 0) (v ::ₘ 0)
  rw [hK] at z
  simp only [Multiset.cons_add,zero_add] at z
  have t : 0 = (K l (u ::ₘ v ::ₘ r) - K (v ::ₘ u ::ₘ l) r) + move (cross K u v) l r := by
    simpa only [move,each_cons,each_nil,add_zero,Multiset.cons_add,zero_add,cross] using z
  have h0 : unit0 r l = unit0 l r := by unfold unit0; split_ifs <;> tauto
  rw [Multiset.cons_swap v u l,sym (u ::ₘ v ::ₘ l) r] at t
  rw [show move (cross K u v) l r = K r (u ::ₘ v ::ₘ l) - K l (u ::ₘ v ::ₘ r) by
    linear_combination -t]
  unfold residual total
  rw [h0,sym r l]
  ring

include sym hK in
lemma transfer_A (u v : A) (d e : ℂ) (l r : Multiset A) :
    move (residual K u v d e) l r = d * (cross K u v l r + cross K u v r l) := by
  let g : Binary A := fun x y => K x (u ::ₘ v ::ₘ y)
  have z := move_add K l r 0 (u ::ₘ v ::ₘ 0)
  rw [hK] at z
  have t : 0 = -(K (u ::ₘ l) (v ::ₘ r) + K (v ::ₘ l) (u ::ₘ r)) + move g l r := by
    simpa only [move,each_cons,each_nil,add_zero,Multiset.cons_add,zero_add,zero_sub,g] using z
  have h : move (total K u v e) l r = move g l r + e * move K l r := by
    simp only [move,total,g,each_plus,each_left]
    ring
  rw [move_residual,h,hK,mul_zero,add_zero]
  unfold cross
  rw [sym (u ::ₘ r) (v ::ₘ l)]
  congr 1
  linear_combination -t
end
end OpenProblemsAttempt.KG

namespace OpenProblemsAttempt.KG
noncomputable section
variable {A : Type}

def pull (f : Bool → A) (F : Binary A) : Kernel := fun l r => F (l.map f) (r.map f)

/-- The endpoint conclusion from the four boundary tests. -/
lemma endpoint_reduce (K : Binary A) (sym : ∀ l r, K l r = K r l)
    (transfer : ∀ l r, move K l r = 0) (f : Bool → A) (u v : A) (d e : ℂ) (hd : d ≠ 0)
    (N : ℕ) (bound : ∀ l r : Multiset A, N < l.card + r.card → K l r = 0)
    (bc : ∀ l r : Chain, true ∉ l →
      pull f (cross K u v) (true ::ₘ false ::ₘ l) r =
        -(d * (l.card+1)) * pull f (cross K u v) l r)
    (bt : ∀ l r : Chain, true ∉ l →
      pull f (total K u v e) (true ::ₘ false ::ₘ l) r =
        unit0 l r - d * (l.card+1) * pull f (total K u v e) l r)
    (rc : ∀ l r : Chain, true ∉ l → pull f (cross K u v) r l = 0)
    (rt : ∀ l r : Chain, true ∉ l → l ≠ 0 → pull f (total K u v e) r l = 0)
    (yc : ∀ r, pull f (cross K u v) {true} r = 0) :
    d * total K u v e 0 0 = 1 := by
  let C := pull f (cross K u v)
  let F := pull f (total K u v e)
  let Z := pull f (residual K u v d e)
  have ze (l r : Chain) : Z l r = d * F l r - unit0 l r := by
    simp [Z,F,pull,residual,unit0]
  have hC (l r) : d * move C l r = Z r l - Z l r := by
    have h := transfer_C K sym transfer u v d e (l.map f) (r.map f)
    rw [move_map] at h
    exact h
  have hA (l r) : move Z l r = d * (C l r + C r l) := by
    have h := transfer_A K sym transfer u v d e (l.map f) (r.map f)
    rw [move_map] at h
    exact h
  have hz (l r : Chain) (ht : true ∉ l) :
      Z (true ::ₘ false ::ₘ l) r = -(d * (l.card+1)) * Z l r := by
    rw [ze,ze]
    change d * pull f (total K u v e) _ _ - _ = _
    rw [bt l r ht]
    have a : unit0 (true ::ₘ false ::ₘ l) r = 0 := by simp [unit0]
    rw [a,sub_zero]
    by_cases h : l=0
    · subst l; simp; ring
    · simp only [unit0,h,false_and,if_false]
      ring
  have rev (l r : Chain) (ht : true ∉ l) (ne : l ≠ 0) : Z r l = 0 := by
    rw [ze]
    change d * pull f (total K u v e) r l - _ = _
    rw [rt l r ht ne]
    simp [unit0,ne]
  have lim (l r : Chain) (hn : N < l.card + r.card) : C l r = 0 ∧ Z l r = 0 := by
    have z : unit0 l r = 0 := by
      unfold unit0
      rw [if_neg (by rintro ⟨rfl,rfl⟩;simp at hn)]
    rw [ze,z]
    unfold C F pull cross total
    rw [bound (u ::ₘ l.map f) _ (by simp only [Multiset.card_cons,Multiset.card_map];omega),
      bound (l.map f) (u ::ₘ v ::ₘ r.map f) (by simp only [Multiset.card_cons,Multiset.card_map];omega),
      bound (l.map f) (r.map f) (by simpa using hn)]
    simp
  have q := (homogeneous C Z d hd hC hA bc hz rc rev yc N lim 0 0).2
  rw [ze,sub_eq_zero] at q
  simpa [F,pull,unit0] using q
end
end OpenProblemsAttempt.KG

