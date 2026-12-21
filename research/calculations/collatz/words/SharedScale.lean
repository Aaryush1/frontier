import WordAxis

/-! Signs, heights and the repeated-word affine identity. -/

namespace CollatzAlphabet
open Finset CollatzVisits CollatzPieces
open scoped Classical
noncomputable section

def palette (V : Finset Letter) (x : ℕ) : Finset ℤ :=
  insert ((denom V:ℤ)*x) (V.image (coeff V) ∪ V.image (fun v ↦ -coeff V v))

lemma palette_card {q : ℕ} {V : Finset Letter} (hq : #V ≤ q) (x : ℕ) :
    #(palette V x) ≤ 2*q+1 := by
  apply le_trans (card_insert_le _ _)
  have hc : #(V.image (coeff V) ∪ V.image (fun v ↦ -coeff V v)) ≤ #V+#V :=
    (card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)
  omega

lemma denom_bound {q H n : ℕ} {V : Finset Letter}
    (hq : #V ≤ q) (hH : ∀ v ∈ V, v.1 ≤ H*n) :
    denom V ≤ 2^(2*H*q*n) := by
  calc
    _ ≤ ∏ _v ∈ V, 2^(2*H*n) := by
      apply prod_le_prod (fun _ _ ↦ Nat.zero_le _)
      intro v hv
      apply (axis v).hd'.trans
      exact Nat.pow_le_pow_right (by decide) (by rw [mul_assoc];exact Nat.mul_le_mul_left _ (hH v hv))
    _ = 2^(2*H*n*#V) := by rw [prod_const,←pow_mul]
    _ ≤ _ := by
      rw [mul_right_comm (2*H) n]
      exact Nat.pow_le_pow_right (by decide)
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hq))

lemma palette_bound {q H n x : ℕ} {V : Finset Letter} (hn : 0<n)
    (hq : #V ≤ q) (hH : ∀ v ∈ V, v.1 ≤ H*n) {z : ℤ} (hz : z ∈ palette V x) :
    z.natAbs ≤ 2^((2*H*(q+1)+x)*n) := by
  have hd := denom_bound hq hH
  have hmul : denom V * 2^((2*H+x)*n) ≤ 2^((2*H*(q+1)+x)*n) := by
    apply (Nat.mul_le_mul_right _ hd).trans
    rw [←pow_add,show 2*H*q*n+(2*H+x)*n=(2*H*(q+1)+x)*n by ring]
  have hc (v : Letter) (hv : v ∈ V) : (coeff V v).natAbs ≤ 2^((2*H*(q+1)+x)*n) := by
    rw [coeff,Int.natAbs_mul,Int.natAbs_natCast]
    apply le_trans _ hmul
    apply Nat.mul_le_mul (Nat.div_le_self _ _)
    apply (axis v).hc.trans
    apply Nat.pow_le_pow_right (by decide)
    rw [add_mul,mul_assoc 2]
    exact (Nat.mul_le_mul_left 2 (hH v hv)).trans (Nat.le_add_right _ _)
  rcases mem_insert.mp hz with rfl|hz
  · rw [Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_natCast]
    apply le_trans _ hmul
    apply Nat.mul_le_mul_left
    apply Nat.lt_two_pow_self.le.trans
    exact Nat.pow_le_pow_right (by decide)
      ((Nat.le_add_left _ _).trans (Nat.le_mul_of_pos_right _ hn))
  rcases mem_union.mp hz with hz|hz
  · obtain ⟨v,hv,rfl⟩ := mem_image.mp hz
    exact hc v hv
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hz
  rw [Int.natAbs_neg]
  exact hc v hv

/-- Apply the fixed coordinate change for all repetitions of the same
vocabulary entry. No inequality between the start and end is assumed. -/
lemma repeat_identity {x a p t : ℕ} {V : Finset Letter}
    (hp : 0<p) (hv : block (bits x) a p ∈ V) (hd : p ∣ t)
    (rep : ∀ i < t, bits x (a+i) = bits x (a+i%p)) :
    ∃ k ≤ t, (2:ℤ)^t * (denom V * T^[a+t] x + coeff V (block (bits x) a p)) =
      3^k * (denom V * T^[a] x + coeff V (block (bits x) a p)) := by
  let v := block (bits x) a p
  let y := T^[a] x
  let k := (axis v).k
  have hcopy (r : ℕ) (hr : p*r+p ≤ t) :
      (2:ℤ)^p * (denom V*T^[p] (T^[p*r] y)+coeff V v) =
        3^k * (denom V*T^[p*r] y+coeff V v) := by
    apply scaled_word hv hp
    funext i
    change decide (Even (T^[i.val] (T^[p*r] (T^[a] x)))) = bits x (a+i.val)
    have hi : i.val < p := i.isLt
    have hh := rep (p*r+i.val) (by omega)
    rw [Nat.mul_add_mod,Nat.mod_eq_of_lt hi] at hh
    rw [←hh,bits,←Function.iterate_add_apply,←Function.iterate_add_apply,
      show i.val+p*r+a=a+(p*r+i.val) by omega]
  have he (r : ℕ) (hr : p*r ≤ t) :
      (2:ℤ)^(p*r) * (denom V*T^[p*r] y+coeff V v) =
        3^(k*r) * (denom V*y+coeff V v) := by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [Nat.mul_succ] at hr
      specialize ih (by omega)
      rw [Nat.mul_succ p,Nat.mul_succ k,pow_add,pow_add,
        Nat.add_comm (p*r) p, Function.iterate_add_apply]
      linear_combination (2:ℤ)^(p*r) * hcopy r hr + (3:ℤ)^k * ih
  obtain ⟨r,hr⟩ := hd
  refine ⟨k*r,by rw [hr];exact Nat.mul_le_mul_right r (axis v).hk,?_⟩
  have hn := he r hr.ge
  rw [hr,add_comm a,Function.iterate_add_apply]
  exact hn

end
end CollatzAlphabet
