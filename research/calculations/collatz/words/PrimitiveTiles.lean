import ExponentialTiles

/-!
# A graph condition covering primitive substitutions

If some reachable letter occurs at least twice in an iterate of itself,
then the initial images grow exponentially. Every primitive substitution
with an initial image of length at least two satisfies this condition.
-/

namespace CollatzAlphabet.Substitution

variable {A : Type} {φ : A → List A} {c x : A} {τ : A → Bool} {y : ℕ → Bool}

/-- A single power of the incidence matrix has every entry positive. -/
def Primitive (φ : A → List A) : Prop := ∃ r : ℕ, ∀ a b : A, b ∈ expand φ r [a]

theorem Twice.exponential (h : Twice φ x x) (hx : Reachable φ c x) : Exponential φ c := by
  obtain ⟨r,P,M,S,hr⟩ := h
  obtain ⟨j,hj⟩ := hx
  obtain ⟨U,V,hj⟩ := List.append_of_mem hj
  have hpow (n : ℕ) : 2^n ≤ (expand φ (r*n) [x]).length := by
    induction n with
    | zero => simp [expand]
    | succ n ih =>
      rw [pow_succ,Nat.mul_succ r n,expand_add,hr]
      simp only [expand_append,List.length_append]
      omega
  refine ⟨j,r*2,?_⟩
  intro L
  refine ⟨L,?_⟩
  have hL : L*2^L < 2^(2*L) := by
    rw [two_mul,pow_add]
    exact Nat.mul_lt_mul_of_pos_right Nat.lt_two_pow_self (by positivity)
  refine hL.trans_le ((hpow (2*L)).trans ?_)
  rw [mul_assoc,add_comm j,expand_add,hj,expand_append,expand_cons φ _ x V]
  simp only [List.length_append]
  omega

theorem Primitive.twice (h : Primitive φ) (hg : ∃ e, 2 ≤ (expand φ e [c]).length) :
    Twice φ c c := by
  obtain ⟨r,hr⟩ := h
  obtain ⟨e,he⟩ := hg
  obtain ⟨a,b,L,hl⟩ : ∃ a b L, expand φ e [c] = a::b::L := by
    cases h : expand φ e [c] with
    | nil => simp [h] at he
    | cons a L =>
      cases L with
      | nil => simp [h] at he
      | cons b L => exact ⟨a,b,L,rfl⟩
  obtain ⟨P,U,hP⟩ := List.append_of_mem (hr a c)
  obtain ⟨V,S,hS⟩ := List.append_of_mem (hr b c)
  refine ⟨r+e,P,U++V,S++expand φ r L,?_⟩
  rw [expand_add,hl,expand_cons,expand_cons φ r b,hP,hS]
  simp

theorem Generates.repeated_of_branching [Finite A] (hg : Generates φ τ c y)
    (hx : Reachable φ c x) (ht : Twice φ x x) : RepeatedTiles y :=
  hg.repeated_of_exponential (ht.exponential hx)

theorem Generates.repeated_of_primitive [Finite A] (hg : Generates φ τ c y)
    (hp : Primitive φ) (hl : ∃ e, 2 ≤ (expand φ e [c]).length) : RepeatedTiles y :=
  hg.repeated_of_branching (reachable_initial φ c) (hp.twice hl)

end CollatzAlphabet.Substitution
