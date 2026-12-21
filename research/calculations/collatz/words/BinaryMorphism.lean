import PrimitiveTiles
import FiniteKernel

/-!
# Binary automatic sequences admit exponentially growing substitutions

The letters are Boolean columns indexed by the kernel. Equal columns
have equal pairs of children, so replacing one column by its two children
is a well-defined uniform substitution on the occurring alphabet.
-/

namespace CollatzAlphabet
open Substitution Function
open scoped Classical

/-- A coding of the expanding images of one letter by a finite substitution.
Growth is required only for the initial letter. Other images may be empty. -/
def IsExponentiallyMorphic (y : ℕ → Bool) : Prop :=
  ∃ (A : Type) (_ : Finite A) (φ : A → List A) (τ : A → Bool) (c : A),
    Generates φ τ c y ∧ Exponential φ c

variable {y : ℕ → Bool}

lemma IsExponentiallyMorphic.repeated_tiles (h : IsExponentiallyMorphic y) : RepeatedTiles y := by
  obtain ⟨A,hA,φ,τ,c,hg,he⟩ := h
  exact hg.repeated_of_exponential he

lemma Reads.append {a : ℕ} {u v : List Bool} (hu : Reads y a u)
    (hv : Reads y (a+u.length) v) : Reads y a (u++v) := by
  intro i
  rw [List.get_eq_getElem]
  by_cases hi : i.val < u.length
  · rw [List.getElem_append_left hi]
    exact hu ⟨i.val,hi⟩
  have hl : i.val < u.length+v.length := i.isLt.trans_eq List.length_append
  rw [List.getElem_append_right (by omega)]
  have h := hv ⟨i.val-u.length,by omega⟩
  rw [show a + u.length + (i.val-u.length) = a+i.val by omega] at h
  exact h

private lemma binary_images {A : Type} (φ : A → List A) (τ : A → Bool) (u : ℕ → A)
    (hφ : ∀ n, φ (u n) = [u (2*n),u (2*n+1)]) (hτ : ∀ n, τ (u n) = y n)
    (e n : ℕ) : (expand φ e [u n]).length = 2^e ∧
      Reads y (2^e*n) (tile φ τ e (u n)) := by
  induction e generalizing n with
  | zero =>
    refine ⟨rfl,?_⟩
    change Reads y (2^0*n) [τ (u n)]
    rw [pow_zero,one_mul,hτ]
    intro i
    simp
  | succ e ih =>
    obtain ⟨hl,h₀⟩ := ih (2*n)
    obtain ⟨hr,h₁⟩ := ih (2*n+1)
    have hs : expand φ (e+1) [u n] =
        expand φ e [u (2*n)] ++ expand φ e [u (2*n+1)] := by
      rw [expand_add,show expand φ 1 [u n] = φ (u n) by simp [expand],hφ]
      exact expand_append φ e [u (2*n)] [u (2*n+1)]
    rw [tile,hs,List.length_append,List.map_append,hl,hr,pow_succ,mul_assoc]
    refine ⟨by omega,Reads.append h₀ ?_⟩
    rw [List.length_map,hl]
    rw [mul_add,mul_one] at h₁
    exact h₁

private lemma binary_closure (f : kKernel 2 y) (d : ℕ) (hd : d < 2) :
    (fun n ↦ f.val (2*n+d)) ∈ kKernel 2 y := by
  obtain ⟨e,r,hr,hf⟩ := f.property
  refine ⟨e+1,2^e*d+r,?_,?_⟩
  · rw [pow_succ]
    have hm := Nat.mul_le_mul_left (2^e) (show d+1 ≤ 2 from hd)
    rw [mul_add,mul_one] at hm
    omega
  · funext n
    rw [hf,pow_succ]
    change y (2^e * (2*n+d) + r) = _
    rw [mul_add,←mul_assoc,add_assoc]

theorem IsExponentiallyMorphic.of_binary_kernel (h : (kKernel 2 y).Finite) :
    IsExponentiallyMorphic y := by
  let : Finite (kKernel 2 y) := h.to_subtype
  let A := (kKernel 2 y) → Bool
  let u : ℕ → A := fun n f ↦ f.val n
  let child (n : ℕ) := [u (2*n),u (2*n+1)]
  have hy : y ∈ kKernel 2 y := ⟨0,0,by simp,by simp⟩
  let τ : A → Bool := fun v ↦ v ⟨y,hy⟩
  let φ : A → List A := extend u child (fun _ ↦ [])
  have hc : child.FactorsThrough u := by
    intro m n he
    have hnext (d : ℕ) (hd : d < 2) : u (2*m+d) = u (2*n+d) :=
      funext fun f ↦ congrFun he ⟨_,binary_closure f d hd⟩
    exact congrArg₂ List.cons (hnext 0 (by decide))
      (congrArg (fun v ↦ [v]) (hnext 1 (by decide)))
  have hφ (n : ℕ) : φ (u n) = [u (2*n),u (2*n+1)] := hc.extend_apply _ _
  have hb (e : ℕ) := binary_images (y:=y) φ τ u hφ (fun _ ↦ rfl) e 0
  refine ⟨A,inferInstance,φ,τ,u 0,?_,0,2,?_⟩
  · intro e
    simpa only [mul_zero] using (hb e).2
  · intro M
    refine ⟨M,?_⟩
    rw [(hb _).1,zero_add,two_mul,pow_add]
    exact Nat.mul_lt_mul_of_pos_right Nat.lt_two_pow_self (by positivity)

end CollatzAlphabet
