import SegmentHeight

/-!
# Rigidity of arithmetic-gap parity words

If the prescribed tiles continue for long enough, the orbit is periodic
at the very start of the tiled part. The threshold grows at most as the
square root of the bit length for any two fixed tile lengths.
-/

namespace AffineGap
open CollatzVisits CollatzConjecture

variable {f : ℕ → ℕ} {x s p L B r : ℕ} {t : ℕ → ℕ}

private lemma periodic_of_two (ht : ∀ i ≤ L, t (i+1) = t i+s+p*i)
    (hL : 2 ≤ L) (h₁ : f^[t 1] x = f^[t 0] x) (h₂ : f^[t 2] x = f^[t 0] x) :
    Function.IsPeriodicPt f (s.gcd p) (f^[t 0] x) := by
  have hs := h₁
  rw [ht 0 (by omega),mul_zero,add_zero,add_comm (t 0) s,Function.iterate_add_apply] at hs
  rw [ht 1 (by omega),mul_one,add_comm _ p,Function.iterate_add_apply,add_comm (t 1) s,
    Function.iterate_add_apply,h₁,hs] at h₂
  exact Function.IsPeriodicPt.gcd (f:=f) (m:=s) (n:=p) hs h₂

/-- A finite disjunction, valid on either clock. The state at the
start of the tiled part is bounded by 2^B. -/
theorem Law.finite_schedule (hf : Law f) (hy : Prefix (Trace f x) s p t L)
    (hB : f^[t 0] x ≤ 2^B) (hr : 0 < r) (hL : 10*r+1 ≤ L) :
    Function.IsPeriodicPt f (s.gcd p) (f^[t 0] x) ∨
    p*r*r ≤ 4*(B + 2*s + 2*p + 3) + 4*(24*s + 16*p + 12)*r := by
  obtain ⟨G,hG⟩ := hf.segments hy (by omega)
  by_cases hn : G.shift ≠ 0 ∨ G.value 0 ≠ 0
  · exact Or.inr (G.bits hn (by rwa [hG]) hr hL)
  push Not at hn
  obtain ⟨_,_,_,_,ht,_,_⟩ := hy
  have he (i : ℕ) (hi : i ≤ L+1) : f^[t i] x = f^[t 0] x := by
    rw [←hG i,←hG 0]
    exact G.trivial hn.1 hn.2 i hi
  exact Or.inl (periodic_of_two ht (by omega) (he 1 (by omega)) (he 2 (by omega)))

/-- Above a tile-dependent constant, a nonperiodic prefix has length
parameter r bounded by the square root of an affine function of B. -/
theorem Law.square_bound (hf : Law f) (hy : Prefix (Trace f x) s p t L)
    (hB : f^[t 0] x ≤ 2^B) (hr : 0 < r) (hL : 10*r+1 ≤ L)
    (hn : ¬Function.IsPeriodicPt f (s.gcd p) (f^[t 0] x))
    (hl : 8*(24*s + 16*p + 12) ≤ p*r) :
    p*r*r ≤ 8*(B + 2*s + 2*p + 3) := by
  have he := (hf.finite_schedule hy hB hr hL).resolve_left hn
  nlinarith [Nat.mul_le_mul_right r hl]

private lemma boundaries (ht : ∀ i, t (i+1) = t i+s+p*i)
    (h : Function.IsPeriodicPt f (s.gcd p) (f^[t 0] x)) :
    ∀ i, f^[t i] x = f^[t 0] x := by
  have h₁ := h.trans_dvd (Nat.gcd_dvd_left s p)
  have h₂ := h.trans_dvd (Nat.gcd_dvd_right s p)
  intro i
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [ht,add_assoc,add_comm (t i),Function.iterate_add_apply,ih]
    exact h₁.add (h₂.mul_const i)

/-- The orbit is periodic immediately at the start of the schedule,
with the same state at all separator boundaries. -/
theorem Law.periods (hf : Law f) (h : Schedule (Trace f x) s p t) :
    Function.IsPeriodicPt f s (f^[t 0] x) ∧ Function.IsPeriodicPt f p (f^[t 0] x) ∧
    ∀ i, f^[t i] x = f^[t 0] x := by
  have hg : Function.IsPeriodicPt f (s.gcd p) (f^[t 0] x) := by
    by_contra hn
    have hprefix := h.prefix
    obtain ⟨_,_,_,hp,_,_,_⟩ := h
    let B := f^[t 0] x
    let r := 8*(B + 2*s + 2*p + 3) + 8*(24*s + 16*p + 12) + 1
    have hr : 0 < r := by unfold r; omega
    have hB : f^[t 0] x ≤ 2^B := (Nat.lt_pow_self (by decide : 1 < 2) (n:=B)).le
    have h₁ : r ≤ p*r := Nat.le_mul_of_pos_left _ hp
    have h₂ : p*r ≤ p*r*r := Nat.le_mul_of_pos_right _ hr
    have h₃ := hf.square_bound (hprefix (10*r+1)) hB hr le_rfl hn
      (by unfold r at *; omega)
    unfold r at *
    omega
  obtain ⟨_,_,_,_,ht,_,_⟩ := h
  exact ⟨hg.trans_dvd (Nat.gcd_dvd_left s p),hg.trans_dvd (Nat.gcd_dvd_right s p),
    boundaries ht hg⟩

/-- Exact classification for specified lengths and start times. -/
theorem Law.schedule_iff (hf : Law f)
    (hs : 0 < s) (hp : 0 < p) (ht : ∀ i, t (i+1) = t i+s+p*i) :
    Schedule (Trace f x) s p t ↔ Function.IsPeriodicPt f (s.gcd p) (f^[t 0] x) := by
  constructor
  · intro h
    obtain ⟨h₁,h₂,_⟩ := hf.periods h
    exact h₁.gcd h₂
  intro h
  have h₁ := h.trans_dvd (Nat.gcd_dvd_left s p)
  have h₂ := h.trans_dvd (Nat.gcd_dvd_right s p)
  have he (i j : ℕ) : f^[t i+s+p*j] x = f^[t 0] x := by
    rw [add_assoc,add_comm (t i),Function.iterate_add_apply,boundaries ht h i]
    exact h₁.add (h₂.mul_const j)
  refine ⟨Trace f (f^[t 0] x),Trace f (f^[t 0] x),hs,hp,ht,?_,?_⟩
  · intro i k _
    rw [trace_add,boundaries ht h]
  intro i j _ k _
  rw [trace_add,he i j]

/-- Sufficient finite observation determines the infinite schedule. -/
theorem Law.prefix_iff (hf : Law f)
    (hs : 0 < s) (hp : 0 < p) (ht : ∀ i, t (i+1) = t i+s+p*i)
    (hB : f^[t 0] x ≤ 2^B) (hr : 0 < r) (hL : 10*r+1 ≤ L)
    (hl : 8*(24*s + 16*p + 12) ≤ p*r) (hh : 8*(B + 2*s + 2*p + 3) < p*r*r) :
    Prefix (Trace f x) s p t L ↔ Schedule (Trace f x) s p t := by
  refine ⟨fun hy ↦ (hf.schedule_iff hs hp ht).mpr ?_,fun hy ↦ hy.prefix L⟩
  by_contra hn
  exact hh.not_ge (hf.square_bound hy hB hr hL hn hl)

theorem Law.no_arithmetic_gaps {f : ℕ → ℕ} {x : ℕ} (hf : Law f)
    (hi : Function.Injective (fun i : ℕ ↦ f^[i] x)) : ¬ArithmeticGaps (Trace f x) := by
  rintro ⟨s,p,t,h⟩
  have he : t 1 = t 0 := hi ((hf.periods h).2.2 1)
  obtain ⟨_,_,hs,_,ht,_,_⟩ := h
  have heq : t 1 = t 0 + s := by simpa only [zero_add,mul_zero,add_zero] using ht 0
  omega

theorem shortcut_no_arithmetic_gaps {x : ℕ}
    (hi : Function.Injective (fun i : ℕ ↦ T^[i] x)) : ¬ArithmeticGaps (CollatzAlphabet.bits x) :=
  shortcut_law.no_arithmetic_gaps hi

theorem ordinary_no_arithmetic_gaps {x : ℕ}
    (hi : Function.Injective (fun i : ℕ ↦ collatzStep^[i] x)) :
    ¬ArithmeticGaps (Trace collatzStep x) := ordinary_law.no_arithmetic_gaps hi

end AffineGap
