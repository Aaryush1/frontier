import FormalConjectures.Arxiv.«2507.17780».«3»

/-!
# Verifying a cubic counterexample to TxGraffiti conjecture 3

Graph and explicit witnesses from the anonymous release contributors,
* A 48-vertex cubic counterexample to independent domination versus minimum maximal matching *
(v0.1.0-candidate, CC0-1.0), https://github.com/ipitchford/txgraffiti-order48-successor
counterexample.json SHA-256 a231f7aaa6c437dc977eaa6603f3dae40a81fad4065cad6cac22a45174ff65ac.

For a disproof we only need the two inequalities. We verify a maximal matching of
size 15. Each independent dominating set selects one of the three possibilities
at each matching edge (left vertex only, right vertex only, neither). This
determines its membership on all 18 unmatched vertices. The lower bound uses a
new bit-parallel calculation in which bit t models the t-th ternary assignment.
-/

open Arxiv
open Arxiv.«2507.17780»
open SimpleGraph

namespace OpenProblemsAttempt

set_option maxHeartbeats 0
set_option maxRecDepth 4096

abbrev V := Fin 48

def nbr : V → V × V × V := ![
  (1, 31, 40),
  (0, 32, 39),
  (3, 25, 46),
  (2, 36, 44),
  (5, 38, 42),
  (4, 6, 43),
  (5, 7, 42),
  (6, 35, 38),
  (9, 13, 32),
  (8, 35, 38),
  (11, 43, 47),
  (10, 34, 37),
  (13, 32, 35),
  (8, 12, 39),
  (15, 44, 46),
  (14, 33, 37),
  (17, 40, 41),
  (16, 31, 36),
  (19, 41, 45),
  (18, 40, 44),
  (21, 31, 39),
  (20, 34, 47),
  (23, 36, 41),
  (22, 30, 45),
  (25, 30, 33),
  (2, 24, 45),
  (27, 37, 46),
  (26, 30, 34),
  (29, 42, 43),
  (28, 33, 47),
  (23, 24, 27),
  (0, 17, 20),
  (1, 8, 12),
  (15, 24, 29),
  (11, 21, 27),
  (7, 9, 12),
  (3, 17, 22),
  (11, 15, 26),
  (4, 7, 9),
  (1, 13, 20),
  (0, 16, 19),
  (16, 18, 22),
  (4, 6, 28),
  (5, 10, 28),
  (3, 14, 19),
  (18, 23, 25),
  (2, 14, 26),
  (10, 21, 29)]

def rel (v w : V) : Prop := w = (nbr v).1 ∨ w = (nbr v).2.1 ∨ w = (nbr v).2.2

instance (v w : V) : Decidable (rel v w) := by unfold rel; infer_instance

def G : SimpleGraph V where
  Adj := rel
  symm := by
    have h : ∀ a b : V, rel a b → rel b a := by decide +kernel
    exact ⟨h⟩
  loopless := by
    have h : ∀ a : V, ¬ rel a a := by decide +kernel
    exact ⟨h⟩

instance (v w : V) : Decidable (G.Adj v w) := inferInstanceAs (Decidable (rel v w))

theorem regular : ∀ v, G.degree v = 3 := by decide +kernel

def edges : Finset (Sym2 V) := {
  s(0, 1), s(2, 3), s(4, 5), s(6, 7), s(8, 9), s(10, 11), s(12, 13), s(14, 15), s(16, 17), s(18, 19), s(20, 21), s(22, 23), s(24, 25), s(26, 27), s(28, 29)}

theorem boundMatching : G.saturationNumber ≤ 15 := by
  have hm : G.IsEdgeMatching edges := by decide +kernel
  have hcover : ∀ a b : V, rel a b → ∃ e ∈ edges, a ∈ e ∨ b ∈ e := by decide +kernel
  refine Nat.sInf_le ⟨edges, ⟨hm, ?_⟩, by decide +kernel⟩
  intro e he hn h
  induction e using Sym2.inductionOn with
  | _ a b =>
    obtain ⟨f,hf,hi⟩ := hcover a b he
    rcases h.2 _ (Finset.mem_insert_self ..) f (Finset.mem_insert_of_mem hf) with eq | dis
    · exact hn (eq.symm ▸ hf)
    · rcases hi with ha | hb
      · exact dis a ⟨by simp, ha⟩
      · exact dis b ⟨by simp, hb⟩

def exampleDom : Finset V := {
  0, 5, 8, 11, 19, 21, 27, 28, 33, 35, 36, 38, 39, 41, 45, 46}

theorem existsDom : G.IsNIndepDominatingSet 16 exampleDom := by
  have ind : ∀ a b : V, a ∈ exampleDom → b ∈ exampleDom → ¬ rel a b := by decide +kernel
  have dom : ∀ a : V, a ∈ exampleDom ∨ ∃ b : V, b ∈ exampleDom ∧ rel a b := by decide +kernel
  exact ⟨fun a ha b hb _ => ind a b ha hb, dom, by decide +kernel⟩

theorem paired :
    ∀ i : Fin 15, G.Adj ⟨2 * i.val, by omega⟩ ⟨2 * i.val + 1, by omega⟩ := by
  decide +kernel

theorem links :
    ∀ v : V, 30 ≤ v.val → (nbr v).1.val < 30 ∧
      (nbr v).2.1.val < 30 ∧ (nbr v).2.2.val < 30 := by decide +kernel
def ones (n : ℕ) := (1 <<< n : ℕ) - 1

@[simp] theorem ones_test (n t : ℕ) : (ones n).testBit t = decide (t < n) := by
  rw [ones, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one]

def triples (n x : ℕ) :=
  let a := x &&& ones n
  a ||| (a <<< n) ||| (a <<< (n+n))

theorem triple_test {n t : ℕ} (ht : t < n) (x : ℕ)
    {u : ℕ} (hu : u = t ∨ u = t+n ∨ u = t+n+n) :
    (triples n x).testBit u = x.testBit t := by
  rcases hu with rfl | rfl | rfl
  · simp [triples, ht, show ¬ u ≥ n by omega, show ¬ u ≥ n+n by omega]
  · simp [triples, ht, show ¬ t+n ≥ n+n by omega]
  · simp [triples, ht, show t+n+n ≥ n+n by omega, show t+n+n-(n+n) = t by omega]

/-- Each matching edge contributes one ternary digit. -/
noncomputable def pairMask : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k+1, i =>
    if i < 2*k then triples (3^k) (pairMask k i)
    else if i = 2*k then ones (3^k) else ones (3^k) <<< (3^k)

theorem selected {k : ℕ} (P : ℕ → Prop)
    (h : ∀ i < k, ¬(P (2*i) ∧ P (2*i+1))) :
    ∃ t < 3^k, ∀ i < 2*k, ((pairMask k i).testBit t = true ↔ P i) := by
  induction k with
  | zero => exact ⟨0, by decide, by intros; omega⟩
  | succ k ih =>
    obtain ⟨t, ht, hs⟩ := ih fun i hi => h i (by omega)
    obtain ⟨u, hu, hu₁, hu₂⟩ : ∃ u, (u = t ∨ u = t+3^k ∨ u = t+3^k+3^k) ∧
        (u < 3^k ↔ P (2*k)) ∧ ((u ≥ 3^k ∧ u-3^k < 3^k) ↔ P (2*k+1)) := by
      have hn := h k (by omega)
      by_cases h₀ : P (2*k)
      · have h₁ : ¬ P (2*k+1) := fun hp => hn ⟨h₀,hp⟩
        exact ⟨t, Or.inl rfl, by simp [h₀, ht], by simp [h₁, show ¬ t ≥ 3^k by omega]⟩
      by_cases h₁ : P (2*k+1)
      · exact ⟨t+3^k, Or.inr (Or.inl rfl), by simp [h₀], by simp [ht,h₁]⟩
      exact ⟨t+3^k+3^k, Or.inr (Or.inr rfl), by simp [h₀], by simp [h₁]⟩
    refine ⟨u, by rw [pow_succ]; omega, ?_⟩
    intro i hi
    by_cases e : i < 2*k
    · rw [pairMask, if_pos e, triple_test ht _ hu]
      exact hs i e
    have ei : i = 2*k ∨ i = 2*k+1 := by omega
    rcases ei with rfl | rfl
    · simpa [pairMask] using hu₁
    · simpa [pairMask] using hu₂


noncomputable section
open scoped Fin.NatCast

/-- Membership at an endpoint of one of the 15 matching edges. -/
def leftMask (v : V) : ℕ := pairMask 15 v.val

def adjacentMask (m : V → ℕ) (v : V) :=
  m (nbr v).1 ||| m (nbr v).2.1 ||| m (nbr v).2.2

def width := 3^15

/-- A vertex outside the matching must be selected precisely when all three
neighboring matched vertices are absent. -/
def memberMask (v : V) : ℕ :=
  if v.val < 30 then leftMask v else ones width ^^^ adjacentMask leftMask v

/-- If a vertex and one of its neighbors are both selected, independence fails.
If none of them are selected, domination fails. -/
def violation (v : V) : ℕ :=
  ones width ^^^ (memberMask v ^^^ adjacentMask memberMask v)

noncomputable def invalid : ℕ → ℕ
  | 0 => 0
  | k+1 => invalid k ||| violation (k : V)

/-- The four low bits count modulo 16, and the top bit records overflow.
Each field is a plane of bits, one per assignment. -/
structure Planes where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  e : ℕ

def Planes.add (s : Planes) (m : ℕ) : Planes :=
  let b := s.a &&& m
  let c := s.b &&& b
  let d := s.c &&& c
  let e := s.d &&& d
  ⟨s.a ^^^ m, s.b ^^^ b, s.c ^^^ c, s.d ^^^ d, s.e ||| e⟩

noncomputable def census : ℕ → Planes
  | 0 => ⟨0, 0, 0, 0, 0⟩
  | k+1 => (census k).add (memberMask (k : V))

theorem certificate : invalid 30 ||| (census 48).e = ones width := by decide +kernel

def Planes.read (s : Planes) (t : ℕ) : ℕ :=
  (s.a.testBit t).toNat + 2 * (s.b.testBit t).toNat +
    4 * (s.c.testBit t).toNat + 8 * (s.d.testBit t).toNat + 16 * (s.e.testBit t).toNat

theorem carry (a b : Bool) :
    (a ^^ b).toNat + 2 * (a && b).toNat = a.toNat + b.toNat := by
  cases a <;> cases b <;> decide

theorem top_carry (a b : Bool) : (a || b).toNat ≤ a.toNat + b.toNat := by
  cases a <;> cases b <;> decide

theorem increment (s : Planes) (m t : ℕ) :
    (s.add m).read t ≤ s.read t + (m.testBit t).toNat := by
  have h₁ := carry (s.a.testBit t) (m.testBit t)
  have h₂ := carry (s.b.testBit t) (s.a.testBit t && m.testBit t)
  have h₃ := carry (s.c.testBit t) (s.b.testBit t && (s.a.testBit t && m.testBit t))
  have h₄ := carry (s.d.testBit t)
    (s.c.testBit t && (s.b.testBit t && (s.a.testBit t && m.testBit t)))
  have h₅ := top_carry (s.e.testBit t) (s.d.testBit t &&
    (s.c.testBit t && (s.b.testBit t && (s.a.testBit t && m.testBit t))))
  simp only [Planes.read, Planes.add, Nat.testBit_or, Nat.testBit_and, Nat.testBit_xor]
  omega

theorem census_le (n t : ℕ) :
    (census n).read t ≤ ∑ i ∈ Finset.range n, ((memberMask (i : V)).testBit t).toNat := by
  induction n with
  | zero => simp [census, Planes.read]
  | succ k ih =>
    rw [census, Finset.sum_range_succ]
    exact (increment ..).trans (Nat.add_le_add_right ih _)

theorem xor_true {a b : Bool} (h : a = true ↔ ¬ b = true) : (a ^^ b) = true := by
  cases a <;> cases b <;> simp_all

theorem boundDom (D : Finset V) (hind : G.IsIndepSet D) (hdom : G.IsDominating D) :
    16 ≤ D.card := by
  have hp : ∀ i < 15, ¬ (((2*i : ℕ) : V) ∈ D ∧ ((2*i+1 : ℕ) : V) ∈ D) := by
    intro i hi hp
    have h : G.Adj ((2*i : ℕ) : V) ((2*i+1 : ℕ) : V) := by
      have h₁ : ((2*i : ℕ) : V) = ⟨2*i, by omega⟩ :=
        Fin.ext <| Fin.val_cast_of_lt (by omega)
      have h₂ : ((2*i+1 : ℕ) : V) = ⟨2*i+1, by omega⟩ :=
        Fin.ext <| Fin.val_cast_of_lt (by omega)
      rw [h₁, h₂]
      exact paired ⟨i,hi⟩
    exact hind hp.1 hp.2 h.ne h
  obtain ⟨t, ht, hsel⟩ := selected (k := 15) (fun i => (i : V) ∈ D) hp
  change t < width at ht
  have raw (v : V) (hv : v.val < 30) :
      (leftMask v).testBit t = true ↔ v ∈ D := by
    simpa only [leftMask, Fin.cast_val_eq_self] using hsel v.val hv
  have localRule (v : V) : v ∈ D ↔
      ¬ ((nbr v).1 ∈ D ∨ (nbr v).2.1 ∈ D ∨ (nbr v).2.2 ∈ D) := by
    constructor
    · intro hv hw
      have aux (w : V) (hw : w ∈ D) (hadj : G.Adj v w) : False :=
        hind hv hw hadj.ne hadj
      rcases hw with h | h | h
      · exact aux _ h (Or.inl rfl)
      · exact aux _ h (Or.inr (Or.inl rfl))
      · exact aux _ h (Or.inr (Or.inr rfl))
    · intro hn
      rcases hdom v with h | ⟨w, hw, hadj⟩
      · exact h
      exfalso
      apply hn
      change rel v w at hadj
      rcases hadj with rfl | rfl | rfl
      · exact Or.inl hw
      · exact Or.inr (Or.inl hw)
      · exact Or.inr (Or.inr hw)
  have mem (v : V) : (memberMask v).testBit t = true ↔ v ∈ D := by
    unfold memberMask
    split
    · exact raw v (by assumption)
    · obtain ⟨h₁, h₂, h₃⟩ := links v (by omega)
      have hn : (adjacentMask leftMask v).testBit t = true ↔
          ((nbr v).1 ∈ D ∨ (nbr v).2.1 ∈ D ∨ (nbr v).2.2 ∈ D) := by
        simp only [adjacentMask, Nat.testBit_or, Bool.or_eq_true, raw _ h₁, raw _ h₂, raw _ h₃, or_assoc]
      rw [localRule v, ← hn, Nat.testBit_xor, ones_test, decide_eq_true ht]
      cases (adjacentMask leftMask v).testBit t <;> decide
  have nv (v : V) : (violation v).testBit t = false := by
    have h : (memberMask v).testBit t = true ↔ ¬ (adjacentMask memberMask v).testBit t = true := by
      simp only [adjacentMask, Nat.testBit_or, Bool.or_eq_true, mem, or_assoc]
      exact localRule v
    rw [violation, Nat.testBit_xor, ones_test, decide_eq_true ht, Nat.testBit_xor, xor_true h]
    rfl
  have inv (n : ℕ) : (invalid n).testBit t = false := by
    induction n with
    | zero => simp [invalid]
    | succ k ih => simp [invalid, ih, nv]
  have hcert := congrArg (fun x : ℕ => x.testBit t) certificate
  change (invalid 30 ||| (census 48).e).testBit t = (ones width).testBit t at hcert
  rw [Nat.testBit_or, inv, Bool.false_or, ones_test, decide_eq_true ht] at hcert
  calc
    16 ≤ (census 48).read t := by
      unfold Planes.read
      rw [hcert]
      change 16 ≤ _ + 16 * 1
      omega
    _ ≤ _ := census_le 48 t
    _ = D.card := by
      rw [Finset.sum_range]
      simp only [Fin.cast_val_eq_self]
      rw [Finset.card_eq_sum_ite (Finset.subset_univ D)]
      apply Finset.sum_congr rfl
      intro x _
      obtain hx := mem x
      by_cases h : x ∈ D
      · rw [hx.mpr h, if_pos h]; rfl
      · have f : (memberMask x).testBit t = false := Bool.eq_false_iff.mpr (mt hx.mp h)
        rw [f, if_neg h]; rfl

theorem lower : 16 ≤ G.indepDominationNumber := by
  apply le_csInf
  · exact ⟨16, exampleDom, existsDom⟩
  rintro n ⟨D, hD⟩
  rw [← hD.card_eq]
  exact boundDom D hD.isIndep hD.isDominating

theorem solution : ¬ (∀ (V : Type) [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (r : ℕ) (_hReg : ∀ v, G.degree v = r) (_hr : 1 ≤ r), G.indepDominationNumber ≤ G.saturationNumber) := by
  intro h
  have hbad := h V G 3 regular (by decide)
  have h₁ := boundMatching
  have h₂ := lower
  omega

end
end OpenProblemsAttempt
