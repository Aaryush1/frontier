import Parity
/-!
# Changing the origin of a periodic word

Cutting an orbit into two consecutive parts costs at most one
additional segment. Thus a bound at a least point of a cycle also
gives a bound at every other point.
-/
namespace CollatzPieces
open CollatzVisits

variable {P n x t p k v a : ℕ}

lemma Repeats.prefix (h : Repeats x t p) (hk : k ≤ t) : Repeats x k p :=
  fun i hi => h i (hi.trans_le hk)

lemma Repeats.suffix (h : Repeats x t p) (k : ℕ) :
    Repeats (T^[k] x) (t-k) p := by
  intro i hi
  have hm := Nat.mod_le i p
  have he : (i%p+k)%p = (i+k)%p := by simp [Nat.add_mod]
  rw [← Function.iterate_add_apply,← Function.iterate_add_apply]
  exact (h (i+k) (by omega)).trans (by rw [← he]; exact (h _ (by omega)).symm)

lemma Tiling.one (ht : 0 < t) (hp : 0 < p) (hpP : p ≤ P) (h : Repeats x t p) :
    Tiling P 1 x t := by
  simpa only [Nat.add_zero] using
    (Tiling.cons ht hp hpP h Tiling.nil : Tiling P (0+1) x (t+0))

lemma Tiling.append (q : Tiling P n x t) (r : Tiling P k (T^[t] x) v) :
    Tiling P (n+k) x (t+v) := by
  induction q with
  | nil => simpa using r
  | @cons p x u n w hu hp hP rep tail ih =>
    have he : T^[u+w] x = T^[w] (T^[u] x) := by rw [Nat.add_comm,Function.iterate_add_apply]
    rw [he] at r
    rw [Nat.add_assoc u,show n+1+k = n+k+1 by omega]
    exact .cons hu hp hP rep (ih r)

lemma Tiling.split (q : Tiling P n x t) (ha : a ≤ t) :
    ∃ l r, l+r ≤ n+1 ∧ Tiling P l x a ∧ Tiling P r (T^[a] x) (t-a) := by
  induction q generalizing a with
  | nil =>
    obtain rfl := Nat.eq_zero_of_le_zero ha
    exact ⟨0,0,by decide,.nil,.nil⟩
  | @cons p x u n w hu hp hP rep tail ih =>
    by_cases haz : a = 0
    · subst a
      refine ⟨0,n+1,by omega,.nil,?_⟩
      simpa using Tiling.cons hu hp hP rep tail
    by_cases hau : a < u
    · refine ⟨1,n+1,by omega,.one (by omega) hp hP (rep.prefix hau.le),?_⟩
      rw [show u+w-a = u-a+w by omega]
      apply Tiling.cons (by omega) hp hP (rep.suffix a)
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel hau.le]
      exact tail
    · obtain ⟨l,r,hlr,ql,qr⟩ := ih (show a-u ≤ w by omega)
      refine ⟨l+1,r,by omega,?_,?_⟩
      · have e := Tiling.cons hu hp hP rep ql
        rwa [show u+(a-u) = a by omega] at e
      · rwa [← Function.iterate_add_apply, show a-u+u=a by omega,
          show w-(a-u) = u+w-a by omega] at qr

lemma Tiling.rotate (q : Tiling P n x t) (hb : T^[t] x = x) (ha : a ≤ t) :
    ∃ m, m ≤ n+1 ∧ Tiling P m (T^[a] x) t := by
  obtain ⟨l,r,hlr,ql,qr⟩ := q.split ha
  refine ⟨r+l,by omega,?_⟩
  have e := qr.append (k:=l) (v:=a) (by
    rw [← Function.iterate_add_apply,Nat.sub_add_cancel ha,hb]
    exact ql)
  rwa [Nat.sub_add_cancel ha] at e

/-- A primitive periodic orbit of the shortcut map, with arbitrary origin. -/
structure Primitive (x t : ℕ) : Prop where
  pos : 0 < x
  length : 0 < t
  back : T^[t] x = x
  first : ∀ j, 0 < j → j < t → T^[j] x ≠ x

lemma Primitive.shift (h : Primitive x t) (ha : a ≤ t) :
    Primitive (T^[a] x) t := by
  refine ⟨orbit_pos h.pos a,h.length,?_,?_⟩
  · rw [← Function.iterate_add_apply,Nat.add_comm,Function.iterate_add_apply,h.back]
  intro j hj hjt he
  apply h.first j hj hjt
  have eq := congrArg (T^[t-a]) he
  rw [← Function.iterate_add_apply T (t-a) j,Nat.add_comm (t-a),
    Function.iterate_add_apply T j (t-a),← Function.iterate_add_apply T (t-a) a,
    Nat.sub_add_cancel ha,h.back] at eq
  exact eq

lemma Primitive.minimum (h : Primitive x t) :
    ∃ a < t, Return (T^[a] x) t := by
  obtain ⟨a,ha,hmin⟩ := Finset.exists_min_image (Finset.range t)
    (fun a => T^[a] x) (Finset.nonempty_range_iff.mpr h.length.ne')
  have hat := Finset.mem_range.mp ha
  have har := h.shift hat.le
  refine ⟨a,hat,har.pos,har.length,har.back,?_⟩
  intro i
  rw [← Function.iterate_add_apply]
  have per : Function.IsPeriodicPt T t x := h.back
  rw [← per.iterate_mod_apply (i+a)]
  exact hmin _ (Finset.mem_range.mpr (Nat.mod_lt _ h.length))

end CollatzPieces
