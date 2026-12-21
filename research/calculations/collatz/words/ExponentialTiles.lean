import ReachableTiles

/-!
# Every exponentially growing morphic word has the prohibited repetitions

Take the first crossing of a sufficiently high exponential envelope.
Expanding through r fixed steps, letters occurring only once contribute
at most a fixed multiple of the earlier height. Repeated letters must
therefore contribute a sizeable fraction. A second, much longer shift
makes that contribution impossible unless a repeated letter dominates
all earlier tiles at arbitrarily large scales.
-/

namespace CollatzAlphabet.Substitution
open Finset
open scoped Classical

variable {A : Type} {φ : A → List A} {c : A} {τ : A → Bool} {y : ℕ → Bool}

/-- Length outgrows every multiple of 2^n along an arithmetic progression.
In particular this holds when the initial letter reaches any letter
occurring twice in one of its own iterates. -/
def Exponential (φ : A → List A) (c : A) : Prop :=
  ∃ j p : ℕ, ∀ M : ℕ, ∃ n : ℕ, M * 2^n < (expand φ (j+p*n) [c]).length

private lemma crossing (f : ℕ → ℕ) (h : ∀ M : ℕ, ∃ n, M * 2^n < f n)
    (N T : ℕ) : ∃ Z n : ℕ, N ≤ Z ∧ T < n ∧ Z * 2^n < f n ∧
      ∀ m < n, f m ≤ Z * 2^m := by
  let Z := N + (range (T+1)).sup f
  let n := Nat.find (h Z)
  have hi : Z * 2^n < f n := Nat.find_spec (h Z)
  refine ⟨Z,n,Nat.le_add_right _ _,?_,hi,?_⟩
  · by_contra! ht
    have hf : f n ≤ (range (T+1)).sup f := le_sup (f:=f) (mem_range.mpr (by omega))
    have hZ : f n ≤ Z := hf.trans (Nat.le_add_left _ _)
    exact hi.not_ge (hZ.trans (Nat.le_mul_of_pos_right _ (by positivity)))
  · exact fun m hm ↦ not_lt.mp (Nat.find_min (h Z) hm)

variable [Fintype A]

private lemma bounded_repeats (h : ∀ x : A, Twice φ c x → ¬ Dominates φ c x) :
    ∃ K : ℕ, ∀ d : ℕ, ∃ N : ℕ, ∀ e B : ℕ, N ≤ B → largest φ c e ≤ B →
      ∀ x : A, Twice φ c x → (expand φ (e+d) [x]).length ≤ K*B := by
  have each (x : A) : ∃ K : ℕ, ∀ d : ℕ, ∃ N : ℕ,
      ∀ e B : ℕ, N ≤ B → largest φ c e ≤ B → Twice φ c x →
      (expand φ (e+d) [x]).length ≤ K*B := by
    by_cases ht : Twice φ c x
    · have hn := h x ht
      unfold Dominates at hn
      push Not at hn
      obtain ⟨K,hK⟩ := hn
      refine ⟨K,fun d ↦ ?_⟩
      obtain ⟨N,hN⟩ := hK d
      exact ⟨N,fun e B hB hL _ ↦ (hN e B hB
        (fun b hb ↦ (Reachable.le_largest hb e).trans hL)).le⟩
    exact ⟨0,fun _ ↦ ⟨0,fun _ _ _ _ h' ↦ (ht h').elim⟩⟩
  choose k hk using each
  refine ⟨univ.sup k,fun d ↦ ?_⟩
  choose n hn using fun x ↦ hk x d
  refine ⟨univ.sup n,?_⟩
  intro e B hN he x hx
  have h₁ : n x ≤ univ.sup n := le_sup (f:=n) (mem_univ x)
  have h₂ : k x ≤ univ.sup k := le_sup (f:=k) (mem_univ x)
  exact (hn x e B (h₁.trans hN) he hx).trans (Nat.mul_le_mul_right _ h₂)

/-- Some repeated letter grows large compared to every earlier tile. -/
theorem Exponential.find_repeat (h : Exponential φ c) :
    ∃ x : A, Twice φ c x ∧ Dominates φ c x := by
  by_contra! hnone
  obtain ⟨K,hK⟩ := bounded_repeats hnone
  obtain ⟨j,p,hp⟩ := h
  let f (n : ℕ) := largest φ c (j+p*n)
  have hlarge (M : ℕ) : ∃ n, M*2^n < f n := by
    obtain ⟨n,hn⟩ := hp M
    exact ⟨n,hn.trans_le ((reachable_initial φ c).le_largest _)⟩
  let r := Fintype.card A + 1
  let d := largest φ c (p*r) * K
  obtain ⟨N,hN⟩ := hK (p*d)
  obtain ⟨Z,n,hZ,hn,hl,hu⟩ := crossing f hlarge N (d+r)
  let m := n-(d+r)
  have heq : n = m+d+r := by unfold m; omega
  have hm : m < n := by unfold r at heq; omega
  have hmd : m+d < n := by unfold r at *; omega
  have h₁ := hu m hm
  have h₂ := hu (m+d) hmd
  have hv := hN (j+p*m) (Z*2^m) (hZ.trans (Nat.le_mul_of_pos_right _ (by positivity))) h₁
  rw [show j+p*m+p*d = j+p*(m+d) by ring] at hv
  have hsplit := largest_split φ c (j+p*(m+d)) (p*r) _ hv
  have hlast : largest φ c (p*r) * (K * (Z*2^m)) ≤ Z*2^(m+d) := by
    calc
      _ = d * (Z*2^m) := by rw [←mul_assoc]
      _ ≤ 2^d * (Z*2^m) := Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le
      _ = _ := by rw [pow_add]; ring
  apply hl.not_ge
  change largest φ c (j+p*n) ≤ _
  rw [heq,show j+p*(m+d+r) = j+p*(m+d)+p*r by ring]
  refine hsplit.trans ((Nat.add_le_add (Nat.mul_le_mul_left _ h₂) hlast).trans ?_)
  calc
    _ = r*(Z*2^(m+d)) := by rw [show r = Fintype.card A+1 from rfl,Nat.succ_mul]
    _ ≤ 2^r * (Z*2^(m+d)) := Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le
    _ = _ := by rw [pow_add 2 (m+d) r]; ring

omit [Fintype A] in
theorem Generates.repeated_of_exponential [Finite A] (hg : Generates φ τ c y)
    (he : Exponential φ c) : RepeatedTiles y := by
  let := Fintype.ofFinite A
  obtain ⟨x,ht,hd⟩ := he.find_repeat
  exact hg.repeated_tiles ht hd

end CollatzAlphabet.Substitution
