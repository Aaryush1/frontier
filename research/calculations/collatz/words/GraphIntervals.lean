import GraphTiling

/-!
# One common vocabulary for arbitrary intervals up to endpoint effects

A translate of the infinite word inherits the same graph vocabulary and
the same cost bounds. This permits intervals to start at arbitrary offsets.
-/

namespace CollatzAlphabet
open Finset
variable {y : ℕ → Bool} {C n : ℕ}

def tailAt (y : ℕ → Bool) (i : ℕ) : ℕ → Bool := fun a ↦ y (i+a)

lemma block_tail (i a p : ℕ) : block (tailAt y i) a p = block y (i+a) p := by
  simp only [block,tailAt,Nat.add_assoc]

lemma parses_tail {V : Finset Letter} {i a t s : ℕ} :
    Parses (tailAt y i) V a t s ↔ Parses y V (i+a) t s := by
  constructor
  · intro h
    induction h with
    | nil => exact .nil
    | one hp ht hd hv rep =>
      exact .one hp ht hd (by rwa [← block_tail]) (fun j hj ↦ by
        simpa only [tailAt,Nat.add_assoc] using rep j hj)
    | append _ _ ih₁ ih₂ =>
      apply Parses.append ih₁
      rwa [Nat.add_assoc]
  intro h
  generalize he : i+a = b at h
  induction h generalizing a with
  | nil => exact .nil
  | one hp ht hd hv rep =>
    refine .one hp ht hd (by rwa [block_tail,he]) ?_
    intro j hj
    simpa only [tailAt,Nat.add_assoc,← he] using rep j hj
  | append _ _ ih₁ ih₂ =>
    apply Parses.append (ih₁ he)
    apply ih₂
    rw [← Nat.add_assoc,he]

namespace ParseGraph

variable (G : ParseGraph y C n)

/-- Translate the graph without changing either the special colors or
the vocabulary of words used for jumps and arcs. -/
def shifted (i : ℕ) : ParseGraph (tailAt y i) C n where
  S := G.S
  V := G.V
  color a := G.color (i+a)
  cs := G.cs
  cv := G.cv
  size := G.size
  near a := by
    obtain ⟨b,hb,hb',hc⟩ := G.near (i+a)
    exact ⟨b-i,by omega,by omega,by rwa [show i+(b-i)=b by omega]⟩
  arc a b hab ha hb hs := by
    have hh : ∀ k : ℕ, i+a < k → k < i+b → G.color k ∉ G.S := by
      intro k hk hk'
      have := hs (k-i) (by omega) (by omega)
      rwa [show i+(k-i)=k by omega] at this
    apply parses_tail.mpr
    have := G.arc (i+a) (i+b) (by omega) ha hb hh
    rwa [show i+b-(i+a)=b-a by omega] at this
  jump a b hab hn ha hb := by
    apply parses_tail.mpr
    have := G.jump (i+a) (i+b) (by omega) (by omega) ha hb
    rwa [show i+b-(i+a)=b-a by omega] at this

theorem interval (hn : 0 < n) (i : ℕ) {R t : ℕ} (ht : t ≤ R*n) :
    ∃ (V : Finset Letter) (s : ℕ), G.V ⊆ V ∧ #V ≤ #G.V+2 ∧
      (∀ v ∈ V, v.1 ≤ (4*C+1)*n) ∧ s ≤ 4*C*R+2 ∧ Parses y V i t s := by
  obtain ⟨V,s,hsub,hcard,hsize,hs,p⟩ := (G.shifted i).tile hn ht
  exact ⟨V,s,hsub,hcard,hsize,hs,by simpa using parses_tail.mp p⟩

end ParseGraph
end CollatzAlphabet
