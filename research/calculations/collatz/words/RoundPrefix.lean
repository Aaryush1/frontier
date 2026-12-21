import PrefixDef

/-! # Extending the prefix bound from multiples of four to all lengths -/

namespace CollatzAlphabet
open Finset CollatzVisits

lemma prefixCount_mono (y : ℕ → Bool) {A B u v : ℕ} (ha : A ≤ B) (hu : u ≤ v) :
    prefixCount y u A ≤ prefixCount y v B := by
  let trim (f : Fin v → Bool) (k : Fin u) := f (Fin.castLE hu k)
  have h : (range A).image (Rauzy.word y u) ⊆
      ((range B).image (Rauzy.word y v)).image trim := by
    intro f hf
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hf
    exact mem_image.mpr ⟨Rauzy.word y v i,mem_image.mpr
      ⟨i,mem_range.mpr ((mem_range.mp hi).trans_le ha),rfl⟩,rfl⟩
  exact (card_le_card h).trans card_image_le

theorem prefix_of_four (h : ∀ C J : ℕ, ∃ R n₀ : ℕ, 1 ≤ R ∧
    ∀ n ≥ n₀, ∀ x ≤ 2^(J*n),
      Set.InjOn (fun t : ℕ => T^[t] x) (Set.Iic (R*n)) →
      C*(4*n) < prefixCount (bits x) (4*n) (R*n)) : PrefixGrowth T bits := by
  intro C J
  obtain ⟨R,n₀,hR,hf⟩ := h (2*C) (J*8)
  refine ⟨R,4*n₀+4,hR,?_⟩
  intro n hn x hx hi
  let k := n/4
  have hk : n₀ ≤ k := by unfold k;omega
  have hu : 4*k ≤ n := by unfold k;omega
  have hb : n ≤ 8*k := by unfold k;omega
  have hsize : x ≤ 2^(J*8*k) := hx.trans (Nat.pow_le_pow_right (by decide) (by
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ hb))
  have hr : R*k ≤ R*n := Nat.mul_le_mul_left _ (by omega)
  have hinj := hi.mono (Set.Iic_subset_Iic.mpr hr)
  calc
    C*n ≤ C*(8*k) := Nat.mul_le_mul_left _ hb
    _ = 2*C*(4*k) := by ring
    _ < prefixCount (bits x) (4*k) (R*k) := hf k hk x hsize hinj
    _ ≤ prefixCount (bits x) n (R*n) := prefixCount_mono _ hr hu

end CollatzAlphabet
