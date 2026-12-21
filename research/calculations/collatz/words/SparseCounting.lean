import DigitPotential

/-!
# Counting integers of bounded digit sum and grouping well-separated times

Below 2^(2k), a binary odd or ternary unit integer of digit sum at most
r+1 is one plus at most r powers with exponent below 2k. For larger
states, a time block and a residue determine the visit when short gaps
are bounded by a fixed constant.
-/

namespace CollatzAlphabet.Digits
open CollatzVisits Finset
open scoped Classical
noncomputable section

def Light (b r x : ℕ) := x%b ≠ 0 ∧ weight b x ≤ r+1

def cover (b r k : ℕ) : Finset ℕ :=
  (range (r+1)).biUnion fun l =>
    univ.image (fun e : Fin l → Fin (2*k) => 1 + ∑ i, b^((e i).val))

lemma weight_step {b : ℕ} (hb : 1 < b) (x : ℕ) :
    weight b x = x%b + weight b (x/b) := by
  by_cases hx : x = 0
  · simp [hx]
  rw [weight,Nat.digits_def' hb (Nat.pos_of_ne_zero hx),List.sum_cons]
  rfl

lemma weight_pred {b x : ℕ} (hb : b = 2 ∨ b = 3) (hx : x%b ≠ 0) :
    weight b (x-1)+1 = weight b x := by
  have h : 1 < b := by omega
  rw [weight_step h (x-1),weight_step h x]
  have he : (x-1)/b = x/b := by rcases hb with rfl|rfl <;> omega
  rw [he]
  rcases hb with rfl|rfl <;> omega

lemma Light.mem {b x r k : ℕ} (h : Light b r x) (hb : b = 2 ∨ b = 3)
    (hx : x < 2^(2*k)) : x ∈ cover b r k := by
  have hp : 0 < x := Nat.pos_of_ne_zero (by rintro rfl; exact h.1 (Nat.zero_mod _))
  have hn : 1 < b := by omega
  have hr : weight b (x-1) ≤ r := Nat.le_of_succ_le_succ ((weight_pred hb h.1).le.trans h.2)
  obtain ⟨e,he⟩ := as_powers hn (x-1)
  have hl (i : Fin (weight b (x-1))) : e i < 2*k := by
    by_contra! hc
    have hl : 2^(2*k) ≤ x-1 := by
      rw [he]
      exact (Nat.pow_le_pow_left hn _).trans
        ((Nat.pow_le_pow_right (by omega : 0 < b) hc).trans
          (single_le_sum (f:=fun i => b^(e i)) (fun _ _ => Nat.zero_le _) (mem_univ i)))
    omega
  refine mem_biUnion.mpr ⟨weight b (x-1),mem_range.mpr (Nat.lt_succ_of_le hr),?_⟩
  refine mem_image.mpr ⟨(fun i => ⟨e i,hl i⟩),mem_univ _,?_⟩
  change 1 + ∑ i, b^(e i) = x
  omega

lemma cover_card {b r k : ℕ} (hk : 0 < k) : #(cover b r k) ≤ (r+1)*(2*k)^r := by
  apply le_trans (b:=∑ _i ∈ range (r+1), (2*k)^r) _ (by simp)
  apply card_biUnion_le.trans
  apply sum_le_sum
  intro i hi
  apply card_image_le.trans
  rw [card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin]
  exact Nat.pow_le_pow_right (by omega) (Nat.le_of_lt_succ (mem_range.mp hi))

lemma bucket_card {S : Finset ℕ} {N k B : ℕ} (hk : 0 < k)
    (hN : ∀ i ∈ S, i < N)
    (hsep : ∀ i ∈ S, ∀ j ∈ S, i ≤ j → j-i ≤ k → j-i ≤ B) :
    #S ≤ (N/k+1)*(B+1) := by
  let code (i : ℕ) := (i/k,i%(B+1))
  have one (i : ℕ) (hi : i ∈ S) (j : ℕ) (hj : j ∈ S) (hij : code i = code j)
      (h : i ≤ j) : i = j := by
    have hd : i/k = j/k := congrArg Prod.fst hij
    have hm : i%(B+1) = j%(B+1) := congrArg Prod.snd hij
    have hshort : j-i ≤ k := by
      have h₁ := Nat.mod_add_div i k
      have h₂ := Nat.mod_add_div j k
      rw [hd] at h₁
      have := Nat.mod_lt j hk
      omega
    have hgap := hsep i hi j hj h hshort
    have hv : i/(B+1) ≤ j/(B+1) := Nat.div_le_div_right h
    have h₁ := Nat.mod_add_div i (B+1)
    have h₂ := Nat.mod_add_div j (B+1)
    rcases lt_or_eq_of_le hv with ht|he
    · have hh := Nat.mul_le_mul_left (B+1) ht
      rw [Nat.mul_succ] at hh
      omega
    rw [he] at h₁
    omega
  have hinj : Set.InjOn code ↑S := by
    intro i hi j hj hij
    rcases le_total i j with h|h
    · exact one i hi j hj hij h
    exact (one j hj i hi hij.symm h).symm
  have hs : S.image code ⊆ (range (N/k+1)) ×ˢ (range (B+1)) := by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le
      (Nat.div_le_div_right (hN i hi).le)),mem_range.mpr (Nat.mod_lt _ (Nat.succ_pos _))⟩
  have he := card_le_card hs
  rwa [card_image_of_injOn hinj,card_product,card_range,card_range] at he

end
end CollatzAlphabet.Digits
