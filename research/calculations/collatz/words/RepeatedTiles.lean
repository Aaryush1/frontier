import Coding

/-!
# An obstruction to repetitions following short descriptions

For each multiplicative length K we allow an arbitrarily large but fixed
number of tile occurrences. Only the number of distinct tiles must stay
bounded independently of K. The empty tile is allowed.
-/

namespace CollatzAlphabet
open Finset CollatzVisits
open scoped Classical

def Reads (y : ℕ → Bool) (a : ℕ) (u : List Bool) : Prop :=
  ∀ i : Fin u.length, y (a+i.val) = u.get i

variable {y : ℕ → Bool} {a b i j r s B : ℕ} {u v : List Bool} {V W : Finset (List Bool)}

lemma Reads.left (h : Reads y a (u++v)) : Reads y a u := by
  intro i
  have h' := h ⟨i.val,by simp; omega⟩
  simpa only [List.get_eq_getElem,List.getElem_append_left i.isLt] using h'

lemma Reads.right (h : Reads y a (u++v)) : Reads y (a+u.length) v := by
  intro i
  have h' := h ⟨u.length+i.val,by simp⟩
  simpa only [List.get_eq_getElem,List.getElem_append_right (Nat.le_add_right _ _),
    Nat.add_sub_cancel_left,add_assoc] using h'

/-- A length b interval from a, with at most r tiles. -/
inductive Tiled (y : ℕ → Bool) (V : Finset (List Bool)) : ℕ → ℕ → ℕ → Prop
  | nil {a r : ℕ} : Tiled y V a 0 r
  | cons {a b r : ℕ} {u : List Bool} (hu : u ∈ V) (h : Reads y a u)
      (tail : Tiled y V (a+u.length) b r) : Tiled y V a (u.length+b) (r+1)

lemma Tiled.mono (h : Tiled y V a b r) (hw : V ⊆ W) (hs : r ≤ s) :
    Tiled y W a b s := by
  induction h generalizing s with
  | nil => exact .nil
  | cons hu h _ ih =>
    cases s with
    | zero => omega
    | succ s => exact .cons (hw hu) h (ih (by omega))

lemma Tiled.append (h : Tiled y V a b r) (h' : Tiled y V (a+b) i s) :
    Tiled y V a (b+i) (r+s) := by
  induction h with
  | nil =>
    rw [zero_add]
    exact h'.mono (Subset.rfl) (Nat.le_add_left _ _)
  | cons hu h _ ih =>
    rw [add_assoc,Nat.succ_add]
    rw [←add_assoc] at h'
    exact .cons hu h (ih h')

lemma Tiled.length_le (h : Tiled y V a b r) (hb : ∀ u ∈ V, u.length ≤ B) :
    b ≤ r * B := by
  induction h with
  | nil => exact Nat.zero_le _
  | cons hu _ _ ih =>
    rw [Nat.succ_mul,add_comm]
    exact Nat.add_le_add ih (hb _ hu)

def tileLetter (u : List Bool) : Letter := ⟨u.length,u.get⟩

lemma Tiled.parses (h : Tiled y V a b r) :
    ∃ s ≤ r, Parses y (V.image tileLetter) a b s := by
  induction h with
  | nil => exact ⟨0,Nat.zero_le _,.nil⟩
  | @cons a b r u hu hr _ ih =>
    obtain ⟨s,hs,hp⟩ := ih
    by_cases h0 : u.length = 0
    · rw [h0,add_zero] at hp
      rw [h0,zero_add]
      exact ⟨s,by omega,hp⟩
    have he : block y a u.length = tileLetter u := by
      unfold block tileLetter
      exact congrArg (Sigma.mk u.length) (funext hr)
    have hone : Parses y (V.image tileLetter) a u.length 1 :=
      .one (Nat.pos_of_ne_zero h0) (Nat.pos_of_ne_zero h0) (dvd_refl _)
        (he ▸ mem_image_of_mem _ hu) (fun i hi ↦ by rw [Nat.mod_eq_of_lt hi])
    exact ⟨1+s,by omega,.append hone hp⟩

/-- Two equal windows much longer than the individual tiles that describe
both prefixes. The order of the quantifiers on q and R is crucial. -/
def RepeatedTiles (y : ℕ → Bool) : Prop :=
  ∃ q : ℕ, ∀ K : ℕ, ∃ R : ℕ, ∀ N : ℕ, ∃ B ≥ N, ∃ V : Finset (List Bool),
    #V ≤ q ∧ (∀ u ∈ V, u.length ≤ B) ∧ ∃ i j : ℕ, i < j ∧
    Tiled y V 0 i R ∧ Tiled y V 0 j R ∧ ∀ d < K*B, y (i+d) = y (j+d)

theorem no_repeated_tiles (height : HeightLaw) {x : ℕ}
    (hi : Function.Injective (fun i : ℕ ↦ T^[i] x)) : ¬RepeatedTiles (bits x) := by
  rintro ⟨q,hq⟩
  obtain ⟨q',H',hcode⟩ := codingLaw x q 1
  obtain ⟨L,hL⟩ := height q' H'
  obtain ⟨R,hR⟩ := hq (L+1)
  obtain ⟨r,hr⟩ := hcode R
  obtain ⟨N,hN⟩ := hL r R
  obtain ⟨B,hB,V,hv,hb,i,j,hij,ti,tj,hrep⟩ := hR (max N 1)
  have bound (t : ℕ) (ht : Tiled (bits x) V 0 t R) : T^[t] x < 2^((L+1)*B) := by
    obtain ⟨s,hs,hp⟩ := ht.parses
    have hw : ∀ v ∈ V.image tileLetter, v.1 ≤ 1*B := by
      intro v hh
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hh
      rw [one_mul]
      exact hb u hu
    obtain ⟨ι,I,a,b,c,z,hι,hab,hc,hcoeff,he,hz⟩ :=
      hr B (by omega) _ t s (card_image_le.trans hv) hw hs hp
    have hl := hN B (by omega) t (ht.length_le hb) ι hι a b c hab hc hcoeff z he
    refine (hz.trans hl).trans_lt (pow_lt_pow_right₀ (by decide : 1 < (2:ℕ)) ?_)
    rw [Nat.succ_mul]
    omega
  apply hij.ne
  apply hi
  apply CollatzPieces.word_injective (bound i ti) (bound j tj)
  funext d
  simpa only [CollatzPieces.word,bits,add_comm i d.val,add_comm j d.val,
    Function.iterate_add_apply] using hrep d.val d.isLt

end CollatzAlphabet
