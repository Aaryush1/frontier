import LatticeCycles
/-!
# Full ordinary-step statement and its two possible obstructions
-/
open CollatzVisits CollatzConjecture Finset
namespace CollatzLattice

lemma tiny_ordinary (i : ℕ) : collatzStep^[i] 1 = 1 ∨ collatzStep^[i] 1 = 2 ∨ collatzStep^[i] 1 = 4 := by
  induction i with
  | zero => exact .inl rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    rcases ih with h | h | h <;> rw [h] <;> decide

lemma ordinary_tiny {x : ℕ} (hx : 0 < x) :
    (∃ j : ℕ, collatzStep^[j] x = 1) ↔ ∃ k : ℕ, T^[k] x ≤ 2 := by
  constructor
  · rintro ⟨j,hj⟩
    refine ⟨j+1,?_⟩
    rw [Function.iterate_succ_apply',←ordinary,add_comm,Function.iterate_add_apply,hj]
    rcases tiny_ordinary (odds j x) with h|h|h <;> rw [h] <;> decide
  rintro ⟨k,hk⟩
  have hp := orbit_pos hx k
  rcases (show T^[k] x = 1 ∨ T^[k] x = 2 by omega) with h|h
  · exact ⟨k+odds k x,(ordinary k x).trans h⟩
  exact ⟨k+odds k x+1,by rw [Function.iterate_succ_apply',ordinary,h];decide⟩

lemma Escapes.large {x : ℕ} (h : Escapes x) (i : ℕ) : 2 < T^[i] x := by
  by_contra! he
  have h' : T^[2] (T^[i] x) = T^[i] x := by
    generalize T^[i] x = y at he ⊢
    interval_cases y <;> decide
  rw [←Function.iterate_add_apply] at h'
  exact (by omega : 2+i ≠ i) (h h')

lemma Escapes.unbounded {x : ℕ} (h : Escapes x) (L : ℕ) :
    ∃ i : ℕ, L < collatzStep^[i] x := by
  by_contra! he
  let S := range (L+2)
  have hs : S.image (fun i ↦ T^[i] x) ⊆ range (L+1) := by
    intro y hy
    obtain ⟨i,_,rfl⟩ := mem_image.mp hy
    rw [mem_range,←ordinary]
    exact Nat.lt_succ_of_le (he _)
  have hc := card_le_card hs
  rw [card_image_iff.mpr (Function.Injective.injOn h),card_range] at hc
  simp at hc

lemma escapes_of_unbounded {x : ℕ} (h : ∀ L : ℕ, ∃ i : ℕ, L < collatzStep^[i] x) :
    Escapes x := by
  by_contra he
  obtain ⟨i,p,hp,he⟩ := not_escapes he
  let a := i + odds i x
  let b := p + odds p (T^[i] x)
  have hper : collatzStep^[b] (collatzStep^[a] x) = collatzStep^[a] x := by
    rw [show collatzStep^[a] x = T^[i] x from ordinary i x]
    exact (ordinary _ _).trans he
  have hb : 0 < b := by unfold b; omega
  let F (k : ℕ) := collatzStep^[k] x
  let L := ∑ i ∈ range (b+a), F i
  obtain ⟨j,hj⟩ := h L
  suffices hL : ∀ t, F t ≤ L from hj.not_ge (hL j)
  intro t
  induction t using Nat.strong_induction_on with
  | h t ih =>
    by_cases ht : t < b+a
    · exact single_le_sum (f:=F) (fun _ _ ↦ by omega) (mem_range.mpr ht)
    obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le (le_of_not_gt ht)
    rw [hj,add_comm (b+a)]
    have hh : F (j+(b+a)) = F (j+a) := by
      unfold F
      rw [Function.iterate_add_apply,Function.iterate_add_apply,hper,Function.iterate_add_apply collatzStep j a]
    rw [hh]
    exact ih _ (by omega)

theorem convergence_iff : Converges ↔ ¬Nontrivial ∧ ¬Escape := by
  constructor
  · intro h
    constructor
    · rintro ⟨y,hy,p,hp,he⟩
      have hp' : 0 < y := by omega
      obtain ⟨k,hk⟩ := (ordinary_tiny hp').mp (h y hp')
      exact (loop_large hy hp he k).not_ge hk
    rintro ⟨x,hx,he⟩
    obtain ⟨k,hk⟩ := (ordinary_tiny hx).mp (h x hx)
    exact (he.large k).not_ge hk
  rintro ⟨hloop,hesc⟩ x hx
  obtain ⟨k,he⟩ := not_escapes (x:=x) fun h ↦ hesc ⟨x,hx,h⟩
  exact (ordinary_tiny hx).mpr ⟨k,le_of_not_gt fun h ↦ hloop ⟨_,h,he⟩⟩

end CollatzLattice
