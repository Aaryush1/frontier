import FirstHits

/-!
# Lempel–Ziv phrases and first occurrences

The phrase ending at e may copy every letter strictly before e from
any earlier starting position. The final symbol is unrestricted, and
overlap of source and target is permitted. A one-letter phrase is
always allowed. No greedy or optimal rule is required.
-/

namespace CollatzAlphabet.Novel
open Finset
open scoped Classical

/-- An inclusive interval [a,e] may be a literal or may have a copied
proper prefix followed by one freely chosen symbol. -/
def Phrase (y : ℕ → Bool) (a e : ℕ) : Prop :=
  a = e ∨ ∃ b < a, ∀ d < e-a, y (a+d) = y (b+d)

/-- Even overlapping intervals are allowed in this relaxed cover. -/
def CopyCover (y : ℕ → Bool) (N : ℕ) (P : Finset (ℕ × ℕ)) : Prop :=
  ∀ i < N, ∃ p ∈ P, p.1 ≤ i ∧ i ≤ p.2 ∧ p.2 < N ∧ Phrase y p.1 p.2

/-- A parse of the first N symbols into k consecutive phrases. The
boundary map starts at 0 and ends at N. -/
def LZParse (y : ℕ → Bool) (N k : ℕ) : Prop :=
  ∃ p : ℕ → ℕ, p 0 = 0 ∧ p k = N ∧
    ∀ j < k, p j < p (j+1) ∧ Phrase y (p j) (p (j+1)-1)

variable {y : ℕ → Bool} {N k : ℕ} {P : Finset (ℕ × ℕ)}

theorem CopyCover.first (h : CopyCover y N P) :
    FirstHits y N (P.image Prod.snd) (fun _ ↦ ∅) := by
  intro w a hw hb first _
  obtain ⟨p,hp,ha,he,_,hcopy⟩ := h a (by omega)
  refine ⟨p.2,mem_image_of_mem _ hp,he,?_⟩
  by_contra! hh
  rcases hcopy with h|⟨b,hb',hc⟩
  · omega
  have hd : b+(a-p.1) < a := by omega
  apply first _ hd
  funext j
  have hj : j.val < w := j.isLt
  have hmatch := hc (a-p.1+j.val) (by omega)
  rw [show p.1+(a-p.1+j.val) = a+j.val by omega,
    ← Nat.add_assoc b] at hmatch
  exact hmatch.symm

theorem LZParse.cover (h : LZParse y N k) :
    ∃ P : Finset (ℕ × ℕ), #P ≤ k ∧ CopyCover y N P := by
  obtain ⟨p,hp,he,h⟩ := h
  have mono (i j : ℕ) (hij : i ≤ j) (hj : j ≤ k) : p i ≤ p j := by
    induction j, hij using Nat.le_induction with
    | base => exact le_rfl
    | succ j _ ih => exact (ih (by omega)).trans (h j hj).1.le
  let f (j : ℕ) := (p j,p (j+1)-1)
  refine ⟨(range k).image f,card_image_le.trans_eq (card_range _),?_⟩
  intro i hi
  have hh : ∃ j, i < p j := ⟨k,by omega⟩
  have hle : Nat.find hh ≤ k := Nat.find_min' hh (by omega : i < p k)
  have hu : i < p (Nat.find hh) := Nat.find_spec hh
  cases heq : Nat.find hh with
  | zero => rw [heq,hp] at hu;omega
  | succ j =>
    rw [heq] at hu hle
    have hj : p j ≤ i := le_of_not_gt (Nat.find_min hh (by omega : j < Nat.find hh))
    have hv := mono (j+1) k hle le_rfl
    refine ⟨f j,mem_image_of_mem _ (mem_range.mpr hle),hj,?_,?_,(h j hle).2⟩
    · change i ≤ p (j+1)-1
      omega
    change p (j+1)-1 < N
    omega

/-- The minimum exists because parsing each symbol as a literal works. -/
lemma literal_parse (y : ℕ → Bool) (N : ℕ) : LZParse y N N := by
  exact ⟨id,rfl,rfl,fun _ _ ↦ ⟨Nat.lt_succ_self _,Or.inl rfl⟩⟩

noncomputable def lzMin (y : ℕ → Bool) (N : ℕ) : ℕ :=
  Nat.find (show ∃ k, LZParse y N k from ⟨N,literal_parse y N⟩)

theorem lzMin_parse (y : ℕ → Bool) (N : ℕ) : LZParse y N (lzMin y N) :=
  Nat.find_spec (show ∃ k, LZParse y N k from ⟨N,literal_parse y N⟩)

theorem LZParse.min_le (h : LZParse y N k) : lzMin y N ≤ k :=
  Nat.find_min' (show ∃ k, LZParse y N k from ⟨N,literal_parse y N⟩) h

end CollatzAlphabet.Novel
