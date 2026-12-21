import Clock

/-!
# Reading ordinary parity templates at shortcut times

The first letter of a repeating raw segment might be the forced halving
of an odd input immediately before that segment. We allow one separate
letter at the beginning when needed. The upper bound on the template
period itself is preserved.
-/
namespace CollatzPieces
open CollatzConjecture CollatzVisits

variable {x t k j p P n : ℕ}

lemma RawRepeats.tile (h : RawRepeats x t p) (c : Cut x t k)
    (hp : 0 < p) (hP : p ≤ P) : ∃ m ≤ 2, Tiling P m x k := by
  by_cases hk : k = 0
  · subst k; exact ⟨0,by decide,.nil⟩
  by_cases hkp : k ≤ p
  · refine ⟨1,by decide,.one (by omega) hp hP ?_⟩
    intro i hi
    rw [Nat.mod_eq_of_lt (hi.trans_le hkp)]
  obtain ⟨q,⟨he,_⟩|⟨he,ho,_⟩⟩ := ordinary_represent x p
  · have hq : tick x q = p := he.symm
    have hj : 0 < q := by
      by_contra! hc
      rw [Nat.eq_zero_of_le_zero hc,tick_zero] at hq
      omega
    have hu := tick_lower x q
    exact ⟨1,by decide,.one (by omega) hj (by omega) (h.aligned c hq hp)⟩
  have pt := c.length.1
  have hx : Even x := (h 0 (by omega)).mp ho
  have h1 : tick x 1 = 1 := by
    rw [tick_succ x 0, tick_zero,Function.iterate_zero_apply,if_pos hx]
  have he' : tick x q = p+1 := he.symm
  cases q with
  | zero => simp at he'
  | succ q =>
    have ht : tick (T x) q = p := by
      rw [Nat.add_comm,tick_add,h1] at he'
      change 1 + tick (T x) q = p + 1 at he'
      omega
    have hq : 0 < q := by
      by_contra! hc
      rw [Nat.eq_zero_of_le_zero hc,tick_zero] at ht
      omega
    have hpq := tick_lower (T x) q
    have hc : Cut (T x) (t-1) (k-1) := by
      have cp : Cut x (1+(t-1)) k := by rwa [Nat.add_sub_of_le (by omega : 1 ≤ t)]
      exact (Cut.exact h1).tail cp (e:=0) (by omega)
    have hr : RawRepeats (T x) (t-1) p := by
      have e : T x = collatzStep^[1] x := by rw [← h1, read_tick]; rfl
      rw [e]
      exact h.suffix _
    have q' := Tiling.one (by omega : 0 < k-1) hq (show q ≤ P by omega) (hr.aligned hc ht hp)
    have r : Repeats x 1 1 := by
      intro i hi
      rw [Nat.mod_eq_of_lt hi]
    have hq' : Tiling P 2 x (1+(k-1)) :=
      Tiling.cons (by decide) (by decide) (by omega) r q'
    rw [Nat.add_sub_of_le (by omega : 1 ≤ k)] at hq'
    exact ⟨2,by decide,hq'⟩

/-- Consecutive periodic parity segments for the original Collatz step. -/
inductive RawTiling (P : ℕ) : (n x t : ℕ) → Prop
  | nil {x : ℕ} : RawTiling P 0 x 0
  | cons {p x u n v : ℕ} (hu : 0 < u) (hp : 0 < p) (hP : p ≤ P)
      (rep : RawRepeats x u p) (tail : RawTiling P n (collatzStep^[u] x) v) :
      RawTiling P (n+1) x (u+v)

private lemma RawTiling.aux (q : RawTiling P n x t)
    {d : ℕ} (hd : d ≤ 1) (c : Cut (collatzStep^[d] x) (t-d) k) :
    ∃ m ≤ 2*n, Tiling P m (collatzStep^[d] x) k := by
  induction q generalizing d k with
  | nil =>
    have := c.length.1
    obtain rfl : k = 0 := by omega
    exact ⟨0,le_rfl,.nil⟩
  | @cons p x u n v hu hp hP rep tail ih =>
    obtain ⟨j,cj⟩ := chooseCut (collatzStep^[d] x) (u-d)
    obtain ⟨l,hl,ql⟩ := (rep.suffix d).tile cj hp hP
    obtain ⟨e,he,het⟩ := cj.excess
    rw [show u+v-d=u-d+v by omega] at c
    have hj := cj.mono c (by omega)
    have cc := cj.tail c het
    have hstep : T^[j] (collatzStep^[d] x) = collatzStep^[e] (collatzStep^[u] x) := by
      rw [← read_tick,het,← Function.iterate_add_apply,
        ← Function.iterate_add_apply]
      congr 1
      omega
    rw [hstep] at cc
    obtain ⟨r,hr,qr⟩ := ih he cc
    rw [← hstep] at qr
    have hm := ql.append qr
    rw [Nat.add_sub_of_le hj] at hm
    exact ⟨l+r,by omega,hm⟩

lemma RawTiling.compress (q : RawTiling P n x t) (c : Cut x t k) :
    ∃ m ≤ 2*n, Tiling P m x k :=
  q.aux (d:=0) (by decide) c

end CollatzPieces
