import PassagePair
import PassageFirst
/-!
# Converting a persistent odd-count gap into a first-time gap

When the offset is small compared with the lower endpoint, a gap
of B+1 in shortcut odd counts forces a factor at least 2^(B+1) between
the current states. This gives a time gap on both clocks.
-/
open Finset CollatzConjecture
namespace CollatzVisits.Passage
noncomputable section

def separated (F : ℕ → ℕ) (M H B x : ℕ) : Prop :=
  ∃ u ∈ Ico x (x+H), ∃ v ∈ Ico x (x+H), ∃ t,
    first F (Set.Iic M) u t ∧ ∀ j ≤ t+B, M < F^[j] v

def splitTimes (M H B x : ℕ) :=
  separated T M H B x ∧ separated collatzStep M H B x

variable {m B x u v M k t H : ℕ}

lemma large_ratio (hu : u ∈ Ico x (x+H)) (hv : v ∈ Ico x (x+H))
    (hx : 2*H + 2*2^t ≤ x) (hq : odds t u+B < odds t v) :
    2^(B+1)*T^[t] u ≤ T^[t] v := by
  have he : 2*(u+2^t) ≤ 3*v := by
    obtain ⟨_,hu⟩ := mem_Ico.mp hu
    obtain ⟨hv,_⟩ := mem_Ico.mp hv
    omega
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 2^t)
  apply le_trans _ (lower t v)
  calc
    _ = 2^(B+1) * (2^t*T^[t] u) := by ring
    _ ≤ 2^(B+1) * (3^(odds t u)*(u+2^t)) := Nat.mul_le_mul_left _ (upper _ _)
    _ = 3^(odds t u) * 2^B * (2*(u+2^t)) := by rw [pow_succ];ring
    _ ≤ 3^(odds t u) * 3^B * (3*v) := Nat.mul_le_mul
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) B)) he
    _ = 3^(odds t u+B+1)*v := by rw [pow_succ,pow_add];ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hq)

lemma delayed (hu : u ∈ Ico x (x+H)) (hv : v ∈ Ico x (x+H))
    (hx : 2*H + 2*2^t ≤ x) (hm : 2^m*(M+1) ≤ x)
    (ht : first T (Set.Iic M) u t)
    (hq : ∀ j, m ≤ j → j ≤ t → odds j u+B < odds j v) :
    splitTimes M H B x := by
  have hx' := hm.trans (mem_Ico.mp hu).1
  have hv' := hm.trans (mem_Ico.mp hv).1
  have hl : m < t := by
    by_contra! he
    exact (not_lt_of_ge ht.1) (above hx' he (Or.inl rfl))
  have hr (j : ℕ) (hj : m ≤ j) (h : j ≤ t) :
      2^(B+1)*T^[j] u ≤ T^[j] v := by
    have := Nat.pow_le_pow_right (by decide : 0 < 2) h
    exact large_ratio hu hv (by omega) (hq j hj h)
  have h₁ : ∀ j < t, M < T^[j] v := by
    intro j hj
    by_cases he : j ≤ m
    · exact above hv' he (Or.inl rfl)
    have h₂ : M < T^[j] u := not_le.mp (ht.2 j hj)
    exact h₂.trans_le ((le_mul_of_one_le_left (Nat.zero_le _) (one_le_pow₀ (by decide))).trans
      (hr j (by omega) hj.le))
  have h₂ : 2^B*(M+1) ≤ T^[t] v := by
    apply le_trans (Nat.mul_le_mul_left (2^B) (first_floor ht (barrier hx').1))
    rw [←mul_assoc,←pow_succ]
    exact hr t hl.le le_rfl
  constructor
  · refine ⟨u,hu,v,hv,t,ht,fun j hj => ?_⟩
    rcases lt_or_ge j t with h|h
    · exact h₁ j h
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [add_comm,Function.iterate_add_apply]
    exact above h₂ (by omega) (Or.inl rfl)
  refine ⟨u,hu,v,hv,_,first_ordinary ht,fun j hj => before h₁ j ?_⟩
  have := hq t hl.le le_rfl
  omega

lemma against_centre (hu : u ∈ Ico x (x+H)) (ht : first T (Set.Iic M) x t)
    (hm : t + odds t x + B ≤ k) (h : ¬∃ i ≤ k, first T (Set.Iic M) u i) :
    splitTimes M H B x := by
  have h₁ : ∀ j < k+1, M < T^[j] u := by
    intro j hj
    by_contra! hl
    obtain ⟨i,hi,hi'⟩ := has_first (show T^[j] u ∈ Set.Iic M from hl)
    exact h ⟨i,by omega,hi'⟩
  have h₂ : x ∈ Ico x (x+H) := mem_Ico.mpr ⟨le_rfl,by have := mem_Ico.mp hu;omega⟩
  exact ⟨⟨x,h₂,u,hu,t,ht,fun j hj => h₁ j (by omega)⟩,
    ⟨x,h₂,u,hu,_,first_ordinary ht,fun j hj => before h₁ j (by omega)⟩⟩

end
end CollatzVisits.Passage
