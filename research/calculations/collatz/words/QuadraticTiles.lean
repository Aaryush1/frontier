import ArithmeticGaps
import BinaryMorphism

/-!
# A quadratic-growth substitution family

Take c ↦ cU, U ↦ UW, W ↦ W on the level of words, with U and W
nonempty. The successive new tails are U, UW, UWW, ... . The alphabet
and the Boolean coding are arbitrary.
-/

namespace AffineGap
open CollatzAlphabet CollatzAlphabet.Substitution

variable {A : Type} {φ : A → List A} {τ : A → Bool} {c : A}
  {U W : List A} {y : ℕ → Bool}

private lemma fixed_word (hW : W.flatMap φ = W) (i : ℕ) : expand φ i W = W := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [expand_add,show expand φ 1 W = W from hW,ih]

private lemma grow_word (hU : U.flatMap φ = U ++ W) (hW : W.flatMap φ = W) (i : ℕ) :
    expand φ (i+1) U = expand φ i U ++ W := by
  rw [expand_add,show expand φ 1 U = U ++ W from hU,expand_append,fixed_word hW]

private lemma grow_length (hU : U.flatMap φ = U ++ W) (hW : W.flatMap φ = W) (i : ℕ) :
    (expand φ i U).length = U.length + W.length*i := by
  induction i with
  | zero => simp [expand]
  | succ i ih => rw [grow_word hU hW,List.length_append,ih,Nat.mul_succ,add_assoc]

private lemma read_pieces (hU : U.flatMap φ = U ++ W) (hW : W.flatMap φ = W)
    {i t : ℕ} (hr : Reads y t ((expand φ i U).map τ)) :
    Reads y t (U.map τ) ∧
    ∀ j < i, Reads y (t+U.length+W.length*j) (W.map τ) := by
  induction i with
  | zero => exact ⟨hr,fun _ h ↦ (Nat.not_lt_zero _ h).elim⟩
  | succ i ih =>
    rw [grow_word hU hW,List.map_append] at hr
    obtain ⟨hh,hs⟩ := ih hr.left
    refine ⟨hh,fun j hj ↦ ?_⟩
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with h|rfl
    · exact hs _ h
    have := hr.right
    rwa [List.length_map,grow_length hU hW,←add_assoc] at this

private def padded (L : List Bool) (k : ℕ) : Bool :=
  if hk : k < L.length then L.get ⟨k,hk⟩ else false

private lemma padded_eq {t : ℕ} {L : List Bool} (hr : Reads y t L)
    (k : ℕ) (hk : k < L.length) : y (t+k) = padded L k := by
  rw [padded,dif_pos hk]
  exact hr ⟨k,hk⟩

theorem quadratic_schedule (hg : Generates φ τ c y)
    (hc : φ c = c::U) (hU : U.flatMap φ = U ++ W) (hW : W.flatMap φ = W)
    (hu : 0 < U.length) (hw : 0 < W.length) :
    Schedule y U.length W.length (fun i ↦ (expand φ i [c]).length) := by
  let t (i : ℕ) := (expand φ i [c]).length
  have he (i : ℕ) : expand φ (i+1) [c] = expand φ i [c] ++ expand φ i U := by
    rw [expand_add,show expand φ 1 [c] = c::U by simp [expand,hc]]
    exact expand_append φ i [c] U
  have hr (i : ℕ) : Reads y (t i) ((expand φ i U).map τ) := by
    have h := hg (i+1)
    rw [tile,he,List.map_append] at h
    simpa only [zero_add,List.length_map] using h.right
  refine ⟨padded (U.map τ),padded (W.map τ),hu,hw,?_,?_,?_⟩
  · intro i
    change (expand φ (i+1) [c]).length = (expand φ i [c]).length + U.length + W.length*i
    rw [he,List.length_append,grow_length hU hW,add_assoc]
  · intro i k hk
    exact padded_eq (read_pieces hU hW (hr i)).1 k (by simpa using hk)
  intro i j hj k hk
  exact padded_eq ((read_pieces hU hW (hr i)).2 j hj) k (by simpa using hk)

theorem quadratic_coding (hg : Generates φ τ c y)
    (hc : φ c = c::U) (hU : U.flatMap φ = U ++ W) (hW : W.flatMap φ = W)
    (hu : 0 < U.length) (hw : 0 < W.length) : ArithmeticGaps y :=
  ⟨_,_,_,quadratic_schedule hg hc hU hW hu hw⟩

theorem quadratic_period {f : ℕ → ℕ} {x : ℕ} (hf : Law f)
    (hg : Generates φ τ c (Trace f x)) (hc : φ c = c::U)
    (hU : U.flatMap φ = U ++ W) (hW : W.flatMap φ = W)
    (hu : 0 < U.length) (hw : 0 < W.length) :
    Function.IsPeriodicPt f (U.length.gcd W.length) (f x) := by
  obtain ⟨h₁,h₂,_⟩ := hf.periods (quadratic_schedule hg hc hU hW hu hw)
  exact h₁.gcd h₂

theorem no_quadratic_coding {f : ℕ → ℕ} {x : ℕ} (hf : Law f)
    (hi : Function.Injective (fun i : ℕ ↦ f^[i] x)) (hc : φ c = c::U)
    (hU : U.flatMap φ = U ++ W) (hW : W.flatMap φ = W)
    (hu : 0 < U.length) (hw : 0 < W.length) : ¬Generates φ τ c (Trace f x) :=
  fun hg ↦ hf.no_arithmetic_gaps hi (quadratic_coding hg hc hU hW hu hw)

open CollatzVisits CollatzConjecture

theorem shortcut_no_coprime_coding {x : ℕ} (hx : 0 < x) (hc : φ c = c::U)
    (hU : U.flatMap φ = U ++ W) (hW : W.flatMap φ = W)
    (hu : 0 < U.length) (hw : 0 < W.length) (hcop : U.length.Coprime W.length) :
    ¬Generates φ τ c (bits x) := by
  intro hg
  have h := quadratic_period shortcut_law hg hc hU hW hu hw
  rw [hcop.gcd_eq_one] at h
  have he : T (T x) = T x := h
  have hp := T_pos hx
  by_cases hh : Even (T x)
  · have := peel_even hh; omega
  have := peel_odd hh; omega

theorem ordinary_no_coprime_coding {x : ℕ} (hx : 0 < x) (hc : φ c = c::U)
    (hU : U.flatMap φ = U ++ W) (hW : W.flatMap φ = W)
    (hu : 0 < U.length) (hw : 0 < W.length) (hcop : U.length.Coprime W.length) :
    ¬Generates φ τ c (Trace collatzStep x) := by
  intro hg
  have h := quadratic_period ordinary_law hg hc hU hW hu hw
  rw [hcop.gcd_eq_one] at h
  have he : collatzStep (collatzStep x) = collatzStep x := h
  have hp : 0 < collatzStep x := by
    rw [collatzStep]
    split
    · rename_i h₀; rw [Nat.even_iff] at h₀; omega
    omega
  rw [collatzStep] at he
  split at he <;> omega

variable {f : ℕ → ℕ} {x : ℕ}

private lemma add_tail (hc : φ c = c::U) (i : ℕ) :
    expand φ (i+1) [c] = expand φ i [c] ++ expand φ i U := by
  rw [expand_add,show expand φ 1 [c] = c::U by simp [expand,hc]]
  exact expand_append φ i [c] U

private lemma shorter (hc : φ c = c::U) {i L : ℕ} (hi : i ≤ L)
    (hr : Reads y 0 (tile φ τ L c)) : Reads y 0 (tile φ τ i c) := by
  induction L with
  | zero => rwa [Nat.eq_zero_of_le_zero hi]
  | succ L ih =>
    rcases Nat.eq_or_lt_of_le hi with rfl|h
    · exact hr
    rw [tile,add_tail hc,List.map_append] at hr
    exact ih (by omega) hr.left

private lemma same_start {a b : ℕ} {u : List Bool}
    (h : f^[a] x = f^[b] x) (hr : Reads (Trace f x) a u) : Reads (Trace f x) b u := by
  intro i
  have hh := hr i
  rw [trace_add,h,←trace_add] at hh
  exact hh

private lemma periodic_length (hp : Function.IsPeriodicPt f (U.length.gcd W.length) (f x))
    (hU : U.flatMap φ = U ++ W) (hW : W.flatMap φ = W) (i : ℕ) :
    Function.IsPeriodicPt f (expand φ i U).length (f x) := by
  induction i with
  | zero => exact hp.trans_dvd (Nat.gcd_dvd_left _ _)
  | succ i ih =>
    rw [grow_word hU hW,List.length_append]
    exact ih.add (hp.trans_dvd (Nat.gcd_dvd_right _ _))

private lemma period_returns (hc : φ c = c::U)
    (hp : Function.IsPeriodicPt f (U.length.gcd W.length) (f x))
    (hU : U.flatMap φ = U ++ W) (hW : W.flatMap φ = W) (i : ℕ) :
    f^[(expand φ i [c]).length] x = f x := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [add_tail hc,List.length_append,add_comm,Function.iterate_add_apply,ih]
    exact periodic_length hp hU hW i

/-- An exact finite test. Check the second coded iterate and one return. -/
theorem quadratic_iff (hf : Law f) (hc : φ c = c::U) (hU : U.flatMap φ = U ++ W)
    (hW : W.flatMap φ = W) (hu : 0 < U.length) (hw : 0 < W.length) :
    Generates φ τ c (Trace f x) ↔ Reads (Trace f x) 0 (tile φ τ 2 c) ∧
      Function.IsPeriodicPt f (U.length.gcd W.length) (f x) := by
  refine ⟨fun h ↦ ⟨h 2,quadratic_period hf h hc hU hW hu hw⟩,?_⟩
  rintro ⟨hr,hp⟩
  have h₀ := shorter hc (by decide : 0 ≤ 2) hr
  have h₁ := shorter hc (by decide : 1 ≤ 2) hr
  rw [tile,add_tail hc 0,List.map_append] at h₁
  have hreadU : Reads (Trace f x) 1 (U.map τ) := h₁.right
  rw [tile,add_tail hc 1,grow_word hU hW 0,List.map_append,List.map_append] at hr
  have hreadW := hr.right.right
  have hret : f^[0 + ((expand φ 1 [c]).map τ).length + ((expand φ 0 U).map τ).length] x = f x := by
    rw [zero_add,List.length_map,List.length_map,add_comm,Function.iterate_add_apply,
      period_returns hc hp hU hW 1]
    exact periodic_length hp hU hW 0
  have hw' := same_start (b:=1) hret hreadW
  have htail (i : ℕ) : Reads (Trace f x) 1 ((expand φ i U).map τ) := by
    induction i with
    | zero => exact hreadU
    | succ i ih =>
      rw [grow_word hU hW,List.map_append]
      refine ih.append (same_start ?_ hw')
      rw [List.length_map,add_comm,Function.iterate_add_apply]
      exact (periodic_length hp hU hW i).eq.symm
  intro i
  induction i with
  | zero => exact h₀
  | succ i ih =>
    rw [tile,add_tail hc,List.map_append]
    refine Reads.append ih (same_start ?_ (htail i))
    rw [List.length_map,zero_add]
    exact (period_returns hc hp hU hW i).symm

theorem quadratic_prefix {L : ℕ} (hg : Reads y 0 (tile φ τ (L+1) c))
    (hc : φ c = c::U) (hU : U.flatMap φ = U ++ W) (hW : W.flatMap φ = W)
    (hu : 0 < U.length) (hw : 0 < W.length) :
    Prefix y U.length W.length (fun i ↦ (expand φ i [c]).length) L := by
  let t (i : ℕ) := (expand φ i [c]).length
  have hr (i : ℕ) (hi : i ≤ L) : Reads y (t i) ((expand φ i U).map τ) := by
    have h := shorter hc (Nat.succ_le_succ hi) hg
    rw [tile,add_tail hc,List.map_append] at h
    simpa only [zero_add,List.length_map] using h.right
  refine ⟨padded (U.map τ),padded (W.map τ),hu,hw,?_,?_,?_⟩
  · intro i _
    change (expand φ (i+1) [c]).length = (expand φ i [c]).length + U.length + W.length*i
    rw [add_tail hc,List.length_append,grow_length hU hW,add_assoc]
  · intro i hi k hk
    exact padded_eq (read_pieces hU hW (hr i hi)).1 k (by simpa using hk)
  intro i hi j hj k hk
  exact padded_eq ((read_pieces hU hW (hr i hi)).2 j hj) k (by simpa using hk)

/-- One sufficiently long iterate determines the complete coding.
No independent return test is needed in this version. -/
theorem quadratic_read_iff {L B r : ℕ} (hf : Law f)
    (hc : φ c = c::U) (hU : U.flatMap φ = U ++ W) (hW : W.flatMap φ = W)
    (hu : 0 < U.length) (hw : 0 < W.length)
    (hB : f x ≤ 2^B) (hr : 0 < r) (hL : 10*r+1 ≤ L)
    (hl : 8*(24*U.length + 16*W.length + 12) ≤ W.length*r)
    (hh : 8*(B + 2*U.length + 2*W.length + 3) < W.length*r*r) :
    Generates φ τ c (Trace f x) ↔ Reads (Trace f x) 0 (tile φ τ (L+1) c) := by
  refine ⟨fun h ↦ h (L+1),fun h ↦ (quadratic_iff hf hc hU hW hu hw).mpr
    ⟨shorter hc (by omega) h,?_⟩⟩
  by_contra hn
  have hp := quadratic_prefix h hc hU hW hu hw
  exact hh.not_ge (hf.square_bound hp hB hr hL hn hl)

end AffineGap
