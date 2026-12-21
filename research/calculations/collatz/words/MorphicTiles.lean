import RepeatedTiles

/-!
# Repeated factors in images of substitutions

Iterated images of the letters provide tiles. A repeated letter whose
higher-order images dominate these tiles gives the two equal windows.
The other letters need no lower growth bound and may even be erased.
-/

namespace CollatzAlphabet
open Finset
open scoped Classical

variable {A : Type} {y : ℕ → Bool} {a r : ℕ} {V : Finset (List Bool)}

lemma Tiled.of_flatMap {f : A → List Bool} {p : List A} (hr : p.length ≤ r)
    (h : Reads y a (p.flatMap f)) (hv : ∀ x ∈ p, f x ∈ V) :
    Tiled y V a (p.flatMap f).length r := by
  induction p generalizing a r with
  | nil => exact .nil
  | cons x p ih =>
    cases r with
    | zero => simp at hr
    | succ r =>
      rw [List.flatMap_cons] at h
      rw [List.flatMap_cons,List.length_append]
      apply Tiled.cons (hv x (by simp)) h.left
      exact ih (by simpa using hr) h.right (fun b hb ↦ hv b (List.mem_cons_of_mem x hb))

namespace Substitution

def expand (φ : A → List A) (e : ℕ) (P : List A) : List A :=
  (fun W ↦ W.flatMap φ)^[e] P

def tile (φ : A → List A) (τ : A → Bool) (e : ℕ) (x : A) :=
  (expand φ e [x]).map τ

variable {φ : A → List A} {τ : A → Bool} {c x : A}

/-- All the coded iterates of the initial letter are prefixes. -/
def Generates (φ : A → List A) (τ : A → Bool) (c : A) (y : ℕ → Bool) : Prop :=
  ∀ e, Reads y 0 (tile φ τ e c)

/-- Two occurrences in one fixed iterate, with no constraint on the gap. -/
def Twice (φ : A → List A) (c x : A) : Prop :=
  ∃ r : ℕ, ∃ P M S : List A, expand φ r [c] = P ++ [x] ++ M ++ [x] ++ S

/-- For each fixed K some forward shift d lets one image dominate all
reachable letters by K, at arbitrarily large scales. -/
def Dominates (φ : A → List A) (c x : A) : Prop :=
  ∀ K : ℕ, ∃ d : ℕ, ∀ N : ℕ, ∃ e B : ℕ, N ≤ B ∧
    (∀ b : A, (∃ j, b ∈ expand φ j [c]) → (expand φ e [b]).length ≤ B) ∧
    K*B ≤ (expand φ (e+d) [x]).length

lemma expand_add (φ : A → List A) (e d : ℕ) (P : List A) :
    expand φ (e+d) P = expand φ e (expand φ d P) :=
  Function.iterate_add_apply _ _ _ _

lemma expand_append (φ : A → List A) (e : ℕ) (P Q : List A) :
    expand φ e (P++Q) = expand φ e P ++ expand φ e Q := by
  induction e generalizing P Q with
  | zero => rfl
  | succ e ih =>
    rw [expand_add,expand_add,expand_add]
    change expand φ e ((P++Q).flatMap φ) = expand φ e (P.flatMap φ) ++ expand φ e (Q.flatMap φ)
    rw [List.flatMap_append,ih]

lemma expand_empty (φ : A → List A) (e : ℕ) : expand φ e [] = [] := by
  induction e with
  | zero => rfl
  | succ e ih =>
    rw [expand_add]
    exact ih

lemma as_tiles (φ : A → List A) (τ : A → Bool) (e : ℕ) (P : List A) :
    (expand φ e P).map τ = P.flatMap (tile φ τ e) := by
  induction P with
  | nil => simp [expand_empty]
  | cons x P ih =>
    rw [show x::P = [x]++P from rfl,expand_append,List.map_append,ih]
    rfl

private lemma tiled_prefix {e d r R B : ℕ} {P S : List A}
    (hg : Generates φ τ c y) (hp : expand φ r [c] = P ++ [x] ++ S)
    (hr : (expand φ d P).length ≤ R)
    (hb : ∀ b : A, (∃ j, b ∈ expand φ j [c]) → (expand φ e [b]).length ≤ B)
    (hv : ∀ b : A, (expand φ e [b]).length ≤ B → tile φ τ e b ∈ V) :
    Tiled y V 0 (expand φ (e+d) P).length R ∧
    Reads y (expand φ (e+d) P).length (tile φ τ (e+d) x) := by
  have h := hg (e+d+r)
  unfold tile at h
  rw [expand_add _ (e+d) r,hp,expand_append,expand_append,List.map_append,List.map_append] at h
  have ht := h.left
  constructor
  · have h₁ := ht.left
    rw [expand_add,as_tiles] at h₁
    have hl : (expand φ (e+d) P).length = ((expand φ d P).flatMap (tile φ τ e)).length := by
      rw [←as_tiles,List.length_map,expand_add]
    rw [hl]
    apply Tiled.of_flatMap hr h₁
    intro b hmem
    apply hv
    refine hb b ⟨d+r,?_⟩
    rw [expand_add,hp,expand_append,expand_append]
    exact List.mem_append_left _ (List.mem_append_left _ hmem)
  · simpa only [tile,zero_add,List.length_map] using ht.right

theorem Generates.repeated_tiles [Finite A] (hg : Generates φ τ c y)
    (ht : Twice φ c x) (hd : Dominates φ c x) : RepeatedTiles y := by
  let := Fintype.ofFinite A
  obtain ⟨r,P,M,S,hp⟩ := ht
  refine ⟨Fintype.card A,?_⟩
  intro K
  obtain ⟨d,hs⟩ := hd (K+1)
  let Q := P ++ [x] ++ M
  refine ⟨(expand φ d P).length + (expand φ d Q).length,?_⟩
  intro N
  obtain ⟨e,B,hB,hb,hl⟩ := hs (max N 1)
  let U := univ.filter (fun b : A ↦ (expand φ e [b]).length ≤ B)
  let W := U.image (tile φ τ e)
  have hv (b : A) (hm : (expand φ e [b]).length ≤ B) : tile φ τ e b ∈ W :=
    mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,hm⟩)
  refine ⟨B,by omega,W,card_image_le.trans (card_le_univ _),?_,?_⟩
  · intro u hu
    obtain ⟨b,hmem,rfl⟩ := mem_image.mp hu
    rw [tile,List.length_map]
    exact (mem_filter.mp hmem).2
  · have hp' : expand φ r [c] = P ++ [x] ++ (M ++ [x] ++ S) := by
      simpa only [List.append_assoc] using hp
    obtain ⟨ti,ri⟩ := tiled_prefix hg hp' (Nat.le_add_right _ (expand φ d Q).length) hb hv
    obtain ⟨tj,rj⟩ := tiled_prefix hg (P:=Q) (x:=x) (S:=S) (r:=r) hp
      (Nat.le_add_left (expand φ d Q).length (expand φ d P).length) hb hv
    refine ⟨_,_,?_,ti,tj,?_⟩
    · unfold Q
      rw [expand_append,expand_append,List.length_append,List.length_append]
      rw [Nat.succ_mul] at hl
      omega
    · intro k hk
      have hk' : k < (tile φ τ (e+d) x).length := by
        rw [tile,List.length_map]
        rw [Nat.succ_mul] at hl
        omega
      exact (ri ⟨k,hk'⟩).trans (rj ⟨k,hk'⟩).symm

end Substitution
end CollatzAlphabet
