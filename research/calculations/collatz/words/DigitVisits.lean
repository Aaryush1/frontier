import DigitClock

/-!
# A power saving for visits to sparse integers

For distinct states, the count is at most the number of small permitted
states plus the number of time blocks times a bounded multiplicity.
Balancing the scale gives a power saving for every fixed digit sum.
-/

namespace CollatzAlphabet.Digits
open CollatzVisits CollatzConjecture Finset
open scoped Classical
noncomputable section

def visits (f : ℕ → ℕ) (b r x N : ℕ) := (range N).filter fun i => Light b r (f^[i] x)

variable {f : ℕ → ℕ} {x N k b r B : ℕ}

lemma small_low {S : Finset ℕ} (hb : b = 2 ∨ b = 3)
    (hi : Set.InjOn (fun i : ℕ => f^[i] x) (Set.Iio N)) (hk : 0 < k)
    (hS : S ⊆ visits f b r x N) (hs : ∀ i ∈ S, f^[i] x < 2^(2*k)) :
    #S ≤ (r+1)*(2*k)^r := by
  have hinj : Set.InjOn (fun i : ℕ => f^[i] x) ↑S :=
    hi.mono (fun _ h => mem_range.mp (mem_filter.mp (hS h)).1)
  have hsub : S.image (fun i : ℕ => f^[i] x) ⊆ cover b r k := by
    intro z hz
    obtain ⟨i,hj,rfl⟩ := mem_image.mp hz
    exact Light.mem (mem_filter.mp (hS hj)).2 hb (hs i hj)
  rw [← card_image_of_injOn hinj]
  exact (card_le_card hsub).trans (cover_card hk)

lemma high_blocks {S : Finset ℕ} (g : Gap f r B) (hb : b = 2 ∨ b = 3) (hk : 0 < k)
    (hS : S ⊆ visits f b r x N) (hs : ∀ i ∈ S, 2^(2*k) ≤ f^[i] x) :
    #S ≤ (N/k+1)*(B+1) := by
  apply bucket_card hk (fun _ h => mem_range.mp (mem_filter.mp (hS h)).1)
  intro i hi j hj hij ht
  have hh : Light b r (f^[j-i] (f^[i] x)) := by
    rw [← Function.iterate_add_apply,Nat.sub_add_cancel hij]
    exact (mem_filter.mp (hS hj)).2
  exact g b hb _ _ (mem_filter.mp (hS hi)).2 hh
    ((Nat.mul_le_mul_left _ ht).trans (Nat.le_log_of_pow_le (by decide) (hs i hi)))

theorem visit_estimate (g : Gap f r B) (hb : b = 2 ∨ b = 3)
    (hi : Set.InjOn (fun i : ℕ => f^[i] x) (Set.Iio N)) (hk : 0 < k) :
    #(visits f b r x N) ≤ (r+1)*(2*k)^r + (N/k+1)*(B+1) := by
  let S := visits f b r x N
  let A := S.filter fun i => f^[i] x < 2^(2*k)
  let H := S.filter fun i => 2^(2*k) ≤ f^[i] x
  have hsub : S ⊆ A ∪ H := by
    intro i h
    rcases lt_or_ge (f^[i] x) (2^(2*k)) with hl|hl
    · exact mem_union_left _ (mem_filter.mpr ⟨h,hl⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨h,hl⟩)
  apply (card_le_card hsub).trans
  apply (card_union_le _ _).trans
  exact Nat.add_le_add
    (small_low hb hi hk (S:=A) (r:=r) (filter_subset _ _) (fun _ h => (mem_filter.mp h).2))
    (high_blocks g hb hk (S:=H) (x:=x) (filter_subset _ _) (fun _ h => (mem_filter.mp h).2))

lemma balance (r : ℕ) (hN : 0 < N) :
    ∃ k : ℕ, 0 < k ∧ N/k + 1 ≤ k^r ∧ k^(r+1) ≤ 2^(r+1)*N := by
  have he : ∃ k : ℕ, N < k^(r+1) := ⟨N+1,(Nat.lt_succ_self _).trans_le
    (Nat.le_self_pow (Nat.succ_ne_zero _ ) _)⟩
  let k := Nat.find he
  have hk : N < k^(r+1) := Nat.find_spec he
  have h1 : 1 < k := by
    by_contra! h
    have := Nat.pow_le_pow_left h (r+1)
    rw [one_pow] at this
    omega
  refine ⟨k,by omega,?_,?_⟩
  · change N/k < k^r
    rw [Nat.div_lt_iff_lt_mul (by omega)]
    rwa [← pow_succ]
  have hl : (k-1)^(r+1) ≤ N := not_lt.mp
    (Nat.find_min he (show k-1 < k by omega))
  apply (Nat.pow_le_pow_left (show k ≤ 2*(k-1) by omega) (r+1)).trans
  rw [mul_pow]
  exact Nat.mul_le_mul_left _ hl

def PowerSaving (f : ℕ → ℕ) (r C : ℕ) : Prop :=
  ∀ b, b = 2 ∨ b = 3 → ∀ x N, Set.InjOn (fun i : ℕ => f^[i] x) (Set.Iio N) →
    #(visits f b r x N)^(r+1) ≤ C*N^r

def savingConstant (r B : ℕ) := ((r+1)*2^r + (B+1))^(r+1) * (2^(r+1))^r

theorem Gap.saving (g : Gap f r B) : PowerSaving f r (savingConstant r B) := by
  intro b hb x N hi
  by_cases h : N = 0
  · subst N
    simp [visits]
  obtain ⟨k,hk,hlo,hhi⟩ := balance r (Nat.pos_of_ne_zero h)
  have hcnt : #(visits f b r x N) ≤ ((r+1)*2^r + (B+1))*k^r := by
    apply (visit_estimate g hb hi hk).trans
    rw [mul_pow,← mul_assoc,add_mul ((r+1)*2^r) (B+1) (k^r),mul_comm _ (B+1)]
    exact Nat.add_le_add le_rfl (Nat.mul_le_mul_left _ hlo)
  apply (Nat.pow_le_pow_left hcnt (r+1)).trans
  rw [mul_pow,savingConstant,mul_assoc,← mul_pow (2^(r+1)) N r,← pow_mul k,Nat.mul_comm r (r+1),pow_mul k]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hhi _)

theorem sparse_visits (r : ℕ) :
    ∃ C, PowerSaving T r C ∧ PowerSaving collatzStep r C := by
  obtain ⟨B,h,h'⟩ := gaps r
  exact ⟨savingConstant r B,h.saving,h'.saving⟩

end
end CollatzAlphabet.Digits
