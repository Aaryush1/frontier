import SharedScale

/-!
# One initial term and two signed terms per parsed segment

An encoded prefix represents the exact scaled trajectory value. Appending
a segment multiplies all old terms by a power of 3 and introduces two
opposite coefficients from that segment's word. Their powers of 2 and 3
account for the two endpoints. Only the number of terms depends on the
number of segments.
-/

namespace CollatzAlphabet
open Finset CollatzVisits
open scoped Classical
noncomputable section

def Encoded (x : ℕ) (V : Finset Letter) (j m : ℕ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (a b : ι → ℕ) (c : ι → ℤ),
    Fintype.card ι ≤ 2*m+1 ∧ (∀ i, a i + b i ≤ j) ∧
    (∀ i, c i ∈ palette V x) ∧
    (∑ i, (2:ℤ)^(a i) * 3^(b i) * c i) = 2^j * ((denom V:ℤ) * T^[j] x)

lemma encoded_zero (x : ℕ) (V : Finset Letter) : Encoded x V 0 0 := by
  refine ⟨Unit,inferInstance,fun _ ↦ 0,fun _ ↦ 0,fun _ ↦ (denom V:ℤ)*x,
    by simp,by simp,fun _ ↦ mem_insert_self _ _,?_⟩
  simp

lemma Encoded.advance {x j m k t : ℕ} {V : Finset Letter} {v : Letter}
    (h : Encoded x V j m) (hv : v ∈ V) (hk : k ≤ t)
    (he : (2:ℤ)^t * (denom V * T^[j+t] x + coeff V v) =
       3^k * (denom V * T^[j] x + coeff V v)) :
    Encoded x V (j+t) (m+1) := by
  obtain ⟨ι,F,a,b,c,hN,hab,hc,hf⟩ := h
  let a' : ι ⊕ Bool → ℕ := Sum.elim a (fun e ↦ if e then j else j+t)
  let b' : ι ⊕ Bool → ℕ := Sum.elim (fun i ↦ b i+k) (fun e ↦ if e then k else 0)
  let c' : ι ⊕ Bool → ℤ := Sum.elim c (fun e ↦ if e then coeff V v else -coeff V v)
  refine ⟨ι ⊕ Bool,inferInstance,a',b',c',?_,?_,?_,?_⟩
  · rw [Fintype.card_sum,Fintype.card_bool];omega
  · rintro (i|e)
    · change a i + (b i+k) ≤ j+t
      have := hab i
      omega
    cases e <;> simp [a',b',hk]
  · rintro (i|e)
    · exact hc i
    cases e
    · exact mem_insert_of_mem (mem_union_right _ (mem_image_of_mem _ hv))
    exact mem_insert_of_mem (mem_union_left _ (mem_image_of_mem _ hv))
  have hs : (∑ i, (2:ℤ)^a i * 3^(b i+k) * c i) =
      3^k * (2^j * ((denom V:ℤ) * T^[j] x)) := by
    rw [←hf,mul_sum]
    refine sum_congr rfl (fun i _ ↦ ?_)
    rw [pow_add]
    ring
  rw [Fintype.sum_sum_type,Fintype.sum_bool]
  simp only [a',b',c',Sum.elim_inl,Sum.elim_inr,if_true,if_false,Bool.false_eq_true]
  rw [hs,pow_add (2:ℤ) j]
  linear_combination -(2:ℤ)^j * he

lemma Parses.encode {x j t m : ℕ} {V : Finset Letter}
    (h : Parses (bits x) V j t m) :
    ∀ r, Encoded x V j r → Encoded x V (j+t) (r+m) := by
  induction h with
  | nil => exact fun _ h ↦ h
  | one hp _ hd hv rep =>
    obtain ⟨k,hk,he⟩ := repeat_identity hp hv hd rep
    exact fun _ h ↦ h.advance hv hk he
  | @append j t u n m _ _ ih₁ ih₂ =>
    intro r hr
    rw [←add_assoc,←add_assoc]
    exact ih₂ (r+n) (ih₁ r hr)

/-- The scaled endpoint is encoded by a bounded vocabulary, regardless
of the multiplicity of any word or the number of its repetitions. -/
theorem codingLaw : CodingLaw := by
  intro x q H
  refine ⟨2*q+1,2*H*(q+1)+x,fun r ↦ ⟨2*r+1,?_⟩⟩
  intro n hn V t s hq hH hs hp
  have hc := hp.encode 0 (encoded_zero x V)
  rw [zero_add,zero_add] at hc
  obtain ⟨ι,F,a,b,c,hN,hab,hc,hf⟩ := hc
  refine ⟨ι,F,a,b,c,denom V * T^[t] x,by omega,hab,?_,?_,?_,?_⟩
  · apply le_trans _ (palette_card hq x)
    apply card_le_card
    intro z hz
    obtain ⟨i,_,rfl⟩ := mem_image.mp hz
    exact hc i
  · exact fun i ↦ palette_bound hn hq hH (hc i)
  · rw [Nat.cast_mul]
    exact hf
  exact Nat.le_mul_of_pos_left _ (denom_pos V)

end
end CollatzAlphabet
