import ParityLaw
import FiniteDifference

/-!
# Parity words with arithmetic gaps

After an arbitrary starting position the word is
S, SW, SWW, SWWW, ... for two fixed nonempty words S and W.
A nonzero initial number of copies can be absorbed into S and any
positive increment into W.
-/

namespace AffineGap

def Schedule (y : ℕ → Bool) (s p : ℕ) (t : ℕ → ℕ) : Prop :=
  ∃ S W : ℕ → Bool, 0 < s ∧ 0 < p ∧
    (∀ i, t (i+1) = t i+s+p*i) ∧
    (∀ i k, k < s → y (t i+k) = S k) ∧
    ∀ i j, j < i → ∀ k, k < p → y (t i+s+p*j+k) = W k

/-- The evidence from a finite prefix through tile L, inclusively. -/
def Prefix (y : ℕ → Bool) (s p : ℕ) (t : ℕ → ℕ) (L : ℕ) : Prop :=
  ∃ S W : ℕ → Bool, 0 < s ∧ 0 < p ∧
    (∀ i ≤ L, t (i+1) = t i+s+p*i) ∧
    (∀ i ≤ L, ∀ k, k < s → y (t i+k) = S k) ∧
    ∀ i ≤ L, ∀ j, j < i → ∀ k, k < p → y (t i+s+p*j+k) = W k

lemma Schedule.prefix {y : ℕ → Bool} {s p : ℕ} {t : ℕ → ℕ} (hy : Schedule y s p t)
    (L : ℕ) : Prefix y s p t L := by
  obtain ⟨S,W,hs,hp,ht,hS,hW⟩ := hy
  exact ⟨S,W,hs,hp,fun i _ ↦ ht i,fun i _ ↦ hS i,fun i _ ↦ hW i⟩

def ArithmeticGaps (y : ℕ → Bool) : Prop :=
  ∃ (s p : ℕ) (t : ℕ → ℕ), Schedule y s p t

/-- All separator and repeated-word images are governed by their
respective affine maps. -/
structure Segments (s p L : ℕ) where
  a : ℕ
  b : ℕ
  c : ℕ
  u : ℕ
  v : ℕ
  h : ℕ
  Y : ℕ → ℕ
  Z : ℕ → ℕ → ℕ
  ha : 0 < a
  hb : b ≤ a
  lap : p ≤ 2*a
  ap : a ≤ p
  cp : c ≤ 3^p
  us : u ≤ s
  vs : v ≤ s
  hs : h ≤ 3^s
  sep : ∀ i ≤ L, 2^u * Z i 0 = 3^v * Y i + h
  run : ∀ i ≤ L, ∀ j, j < i → 2^a * Z i (j+1) = 3^b * Z i j + c
  join : ∀ i ≤ L, Z i i = Y (i+1)

variable {f : ℕ → ℕ} {x : ℕ}

lemma trace_add (f : ℕ → ℕ) (x a k : ℕ) :
    Trace f x (a+k) = Trace f (f^[a] x) k := by
  rw [Trace,Trace,add_comm a k,Function.iterate_add_apply]

lemma Law.segments {s p L : ℕ} {t : ℕ → ℕ} (hf : Law f)
    (hy : Prefix (Trace f x) s p t L) (hL : 2 ≤ L) : ∃ G : Segments s p L, ∀ i, G.Y i = f^[t i] x := by
  obtain ⟨S,W,hs,hp,ht,hS,hW⟩ := hy
  let Y (i : ℕ) := f^[t i] x
  let z (i j : ℕ) := t i+s+p*j
  let Z (i j : ℕ) := f^[z i j] x
  have hY (i : ℕ) (hi : i ≤ L) (k : ℕ) (hk : k < s) : Trace f (Y i) k = S k := by
    rw [show Y i = f^[t i] x from rfl,←trace_add]
    exact hS i hi k hk
  have hZ (i : ℕ) (hi : i ≤ L) (j : ℕ) (hj : j < i) (k : ℕ) (hk : k < p) : Trace f (Z i j) k = W k := by
    rw [show Z i j = f^[z i j] x from rfl,←trace_add]
    exact hW i hi j hj k hk
  have htrace : Trace f (Z 2 0) 0 = Trace f (Z 2 0) p := by
    have he : Trace f (Z 2 0) p = Trace f (Z 2 1) 0 := by
      unfold Z z
      rw [←trace_add,←trace_add]
      simp
    rw [he,hZ 2 hL 0 (by decide) 0 hp,hZ 2 hL 1 (by decide) 0 hp]
  obtain ⟨a,b,c,hab,ha,_,hc,hbalance,hr⟩ := hf (Z 2 0) p
  have hb : b ≤ a := hbalance (decide_eq_decide.mp htrace)
  obtain ⟨u,v,h,_,hu,hv,hh,_,he⟩ := hf (Y 0) s
  refine ⟨⟨a,b,c,u,v,h,Y,Z,by omega,hb,by omega,ha,hc,hu,hv,hh,?_,?_,?_⟩,fun _ ↦ rfl⟩
  · intro i hi
    have hs' := he (Y i) (fun k hk ↦ by
      exact decide_eq_decide.mp ((hY i hi k hk).trans (hY 0 (by omega) k hk).symm))
    have hz : Z i 0 = f^[s] (Y i) := by
      unfold Z z Y
      rw [mul_zero,add_zero,add_comm,Function.iterate_add_apply]
    rwa [hz]
  · intro i hi j hj
    have hr' := hr (Z i j) (fun k hk ↦ by
      exact decide_eq_decide.mp ((hZ i hi j hj k hk).trans (hZ 2 hL 0 (by decide) k hk).symm))
    have hz : Z i (j+1) = f^[p] (Z i j) := by
      unfold Z z
      rw [Nat.mul_succ,←add_assoc,add_comm _ p,Function.iterate_add_apply]
    rwa [hz]
  · intro i hi
    unfold Z z Y
    rw [ht i hi]

end AffineGap

namespace AffineGap
lemma distinct_powers (a b : ℕ) (ha : 0 < a) : (3:ℤ)^b - 2^a ≠ 0 := by
  have h₃ : Odd ((3:ℤ)^b) := (by decide : Odd (3:ℤ)).pow
  have h₂ : Even ((2:ℤ)^a) := even_two.pow_of_ne_zero ha.ne'
  intro h
  exact Int.not_even_iff_odd.mpr h₃ (by rwa [sub_eq_zero.mp h])

namespace Segments

variable {s p L : ℕ} (G : Segments s p L)

def axis (z : ℕ) : ℤ := ((3:ℤ)^G.b - 2^G.a) * z + G.c

def shift : ℤ :=
  ((3:ℤ)^G.v - 2^G.u) * G.c - ((3:ℤ)^G.b - 2^G.a) * G.h

def value (i : ℕ) : ℤ := (3:ℤ)^G.v * G.axis (G.Y i)

lemma value_eq {i j : ℕ} (h : G.value i = G.value j) : G.Y i = G.Y j := by
  unfold value axis at h
  have h₁ := mul_left_cancel₀ (by positivity : (3:ℤ)^G.v ≠ 0) h
  have h₂ := mul_left_cancel₀ (distinct_powers G.a G.b G.ha) (add_right_cancel h₁)
  exact_mod_cast h₂

lemma axis_sep (i : ℕ) (hi : i ≤ L) : (2:ℤ)^G.u * G.axis (G.Z i 0) = G.value i - G.shift := by
  have he : (2:ℤ)^G.u * G.Z i 0 = 3^G.v * G.Y i + G.h := by exact_mod_cast G.sep i hi
  unfold value axis shift
  linear_combination ((3:ℤ)^G.b - 2^G.a) * he

lemma axis_step (i j : ℕ) (hi : i ≤ L) (hj : j < i) :
    (2:ℤ)^G.a * G.axis (G.Z i (j+1)) = 3^G.b * G.axis (G.Z i j) := by
  have he : (2:ℤ)^G.a * G.Z i (j+1) = 3^G.b * G.Z i j + G.c := by
    exact_mod_cast G.run i hi j hj
  unfold axis
  linear_combination ((3:ℤ)^G.b - 2^G.a) * he

lemma axis_run (i j : ℕ) (hi : i ≤ L) (hj : j ≤ i) :
    ((2:ℤ)^G.a)^j * G.axis (G.Z i j) = ((3:ℤ)^G.b)^j * G.axis (G.Z i 0) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ,mul_assoc,G.axis_step i j hi hj,mul_left_comm,ih (by omega),
      pow_succ',mul_assoc]


def window (hn : G.shift ≠ 0 ∨ G.value 0 ≠ 0) : Window where
  P := 2^G.a
  Q := 3^G.b
  R := 3^G.a
  U := 2^G.u
  V := 3^G.v
  A := G.shift
  d := G.value
  pos := by positivity
  qpos := by positivity
  diff := by
    intro he
    exact distinct_powers _ _ G.ha (sub_eq_zero.mpr (by exact_mod_cast he.symm))
  leP := Nat.pow_le_pow_left (by decide) _
  leQ := Nat.pow_le_pow_right (by decide) G.hb
  cop := ((by decide : Nat.Coprime 2 3).pow_left _).pow_right _
  hu := by positivity
  hv := by positivity
  nontriv := hn

lemma step (i : ℕ) (hi : i ≤ L) :
    (3:ℤ)^G.v * ((3^G.b:ℕ):ℤ)^i * (G.value i-G.shift) =
      (2:ℤ)^G.u * ((2^G.a:ℕ):ℤ)^i * G.value (i+1) := by
  have hr := G.axis_run i i hi le_rfl
  rw [G.join i hi] at hr
  rw [←G.axis_sep i hi,value]
  push_cast
  linear_combination -((3:ℤ)^G.v * (2:ℤ)^G.u) * hr

lemma valid (hn : G.shift ≠ 0 ∨ G.value 0 ≠ 0) : (G.window hn).Valid L := G.step

lemma trivial (hs : G.shift = 0) (h₀ : G.value 0 = 0) (i : ℕ) (hi : i ≤ L+1) :
    G.Y i = G.Y 0 := by
  have hv : G.value i = 0 := by
    induction i with
    | zero => exact h₀
    | succ i ih =>
      have h := G.step i (by omega)
      rw [ih (by omega),hs,sub_zero,mul_zero] at h
      exact (mul_eq_zero.mp h.symm).resolve_left (by positivity)
  exact G.value_eq (hv.trans h₀.symm)

end Segments
end AffineGap
