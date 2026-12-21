import PassageFirst
import PassageBand
/-!
# A finite concentration range for first entrance times

For starts in the upper half of the prefix with parity fluctuations at
most L the hitting times differ by at most 18+12L on the shortcut clock
and 27+19L on the ordinary clock.
-/
open CollatzConjecture
namespace CollatzVisits.Passage
noncomputable section

variable {N M s L x y u v t : ℕ}

lemma Band.above_half (h : Band N M s) (hx : N ≤ 2*x) : M < x := by
  have hb := h.base
  have hl := Nat.mul_le_mul_right (M+1)
    (Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ 2*s by omega))
  have := hl.trans h.low
  rw [pow_one] at this
  omega

lemma comparison (h : Band N M s) (hx : N ≤ 2*x) (hy : N ≤ 2*y) (hz : y < N)
    (hu : first T (Set.Iic M) x u) (hv : first T (Set.Iic M) y v) (he : v ≤ 24*s) :
    2^v * 3^(odds u x) ≤ 2^3 * 2^u * 3^(odds v y) := by
  have h₁ := (lower u x).trans (Nat.mul_le_mul_left _ (show T^[u] x ≤ M from hu.1))
  have h₂ := first_floor hv (h.above_half hy)
  have h₃ : y + 2^v ≤ 2*N := by have := h.fits (by omega : v ≤ 64*s);omega
  have h₄ := (upper v y).trans (Nat.mul_le_mul_left _ h₃)
  apply Nat.le_of_mul_le_mul_right _ h.npos
  calc
    _ ≤ 2^v * 3^(odds u x) * (2*x) := Nat.mul_le_mul_left _ hx
    _ = 2*2^v * (3^(odds u x)*x) := by ring
    _ ≤ 2*2^v * (2^u*M) := Nat.mul_le_mul_left _ h₁
    _ ≤ 2*2^v * (2^u*(2*T^[v] y)) := Nat.mul_le_mul_left _
          (Nat.mul_le_mul_left _ ((Nat.le_succ _).trans h₂))
    _ = 4*2^u * (2^v*T^[v] y) := by ring
    _ ≤ 4*2^u * (3^(odds v y)*(2*N)) := Nat.mul_le_mul_left _ h₄
    _ = _ := by ring

structure Located (N M s L x u : ℕ) : Prop where
  half : N ≤ 2*x
  lt : x < N
  good : Good (24*s) L x
  early : u ≤ 24*s
  reach : first T (Set.Iic M) x u

lemma locate (h : Band N M s) (hx : N ≤ 2*x) (hy : x < N)
    (hk : L ≤ s) (hg : Good (24*s) L x) : ∃ u, Located N M s L x u := by
  obtain ⟨j,hj,hu⟩ := has_first (show T^[24*s] x ∈ Set.Iic M from h.cross hy hk hg)
  exact ⟨j,hx,hy,hg,hj,hu⟩

lemma Located.compare (h : Band N M s) (hx : Located N M s L x u) (hy : Located N M s L y v) :
    v ≤ u+18+12*L ∧ v+odds v y ≤ u+odds u x+27+19*L := by
  have he := comparison h hx.half hy.half hy.lt hx.reach hy.reach hy.early
  have h₁ := (hx.good u hx.early).1
  have h₂ := (hy.good v hy.early).2
  have := gain (by omega : u+2*odds v y ≤ v+2*odds u x+2*L) he
  omega

def middle (N s L : ℕ) (x : ℕ) := N ≤ 2*x ∧ x < N ∧ Good (24*s) L x

theorem middle_compare (h : Band N M s) (hk : L ≤ s) (hx : middle N s L x) (hy : middle N s L y)
    {F : ℕ → ℕ} (hf : F = T ∨ F = collatzStep) (ht : first F (Set.Iic M) x t) :
    ∃ j, first F (Set.Iic M) y j ∧ j ≤ t+27+19*L ∧ t ≤ j+27+19*L := by
  obtain ⟨u,ha⟩ := locate h hx.1 hx.2.1 hk hx.2.2
  obtain ⟨v,hb⟩ := locate h hy.1 hy.2.1 hk hy.2.2
  obtain ⟨h₁,h₂⟩ := Located.compare h ha hb
  obtain ⟨h₃,h₄⟩ := Located.compare h hb ha
  rcases hf with rfl|rfl
  · rw [time_unique ht ha.reach]
    exact ⟨v,hb.reach,by omega,by omega⟩
  rw [time_unique ht (first_ordinary ha.reach)]
  exact ⟨_,first_ordinary hb.reach,h₂,h₄⟩

end
end CollatzVisits.Passage
