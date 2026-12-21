import MixedFragments
import CutGrowth
import RadiusBudget

/-!
# Concatenation programs with periodic extensions

Each rule either supplies an arbitrary word of linear factor complexity,
concatenates two shorter words, or extends a shorter word by copying from
an earlier position in its own output. The last rule permits arbitrary
powers and partial final repetitions. A rule may be reused without limit.

One cut at the split in the first occurrence of each rule suffices. In a
later occurrence, the whole interval is an earlier copy. At an uncut
first occurrence we may descend to a shorter rule, unless the interval
already lies in the repeated suffix.
-/

namespace CollatzAlphabet.Fragments
open Finset
open scoped Classical
noncomputable section

variable {ι : Type} {y z : ℕ → Bool} {N K : ℕ}

structure Program (ι : Type) (y : ℕ → Bool) (N K : ℕ) where
  len : ι → ℕ
  txt : ι → ℕ → Bool
  split : ι → ℕ
  root : ι
  size : len root = N
  output : Occurs y 0 (txt root) (len root)
  law : ∀ v, Low (txt v) K 0 (len v) ∨
    (0 < split v ∧ split v < len v ∧
      (∃ u, len u = split v ∧ Occurs (txt v) 0 (txt u) (len u)) ∧
      ((∃ u, split v + len u = len v ∧ Occurs (txt v) (split v) (txt u) (len u)) ∨
        Earlier (txt v) (split v) (len v)))

lemma Occurs.inner {p l a m : ℕ} {u : ℕ → Bool}
    (h : Occurs y p z l) (ha : a+m ≤ l) (ho : Occurs z a u m) :
    Occurs y (p+a) u m := by
  intro i hi
  rw [Nat.add_assoc,h _ (by omega),ho _ hi]

lemma Occurs.repeat_tail {p l a b d : ℕ} (h : Occurs y p z l)
    (ht : Earlier z d l) (hd : d < l) (ha : p+d ≤ a) (hb : b ≤ p+l) :
    Earlier y a b := by
  obtain ⟨q,hq,hz⟩ := ht
  let u := fun i => z (d+i)
  have ho : Occurs z d u (l-d) := fun _ _ => rfl
  have hr : Occurs z q u (l-d) := fun i hi => (hz i hi).symm
  exact (h.inner (by omega) ho).earlier (h.inner (by omega) hr) (by omega) ha (by omega)

def firstPos (y z : ℕ → Bool) (l : ℕ) :=
  if h : ∃ p, Occurs y p z l then Nat.find h else 0

lemma Occurs.first {p l : ℕ} (h : Occurs y p z l) :
    firstPos y z l ≤ p ∧ Occurs y (firstPos y z l) z l := by
  have he : ∃ q, Occurs y q z l := ⟨p,h⟩
  rw [firstPos,dif_pos he]
  exact ⟨Nat.find_min' he h,Nat.find_spec he⟩

namespace Program
variable [Fintype ι] (g : Program ι y N K)

def marks := univ.image (fun v => firstPos y (g.txt v) (g.len v) + g.split v)

lemma card_marks : #g.marks ≤ Fintype.card ι := card_image_le.trans_eq card_univ

lemma classify {a b : ℕ} (hs : g.marks ∩ Ioo a b = ∅)
    (v : ι) (p : ℕ) (h : Occurs y p (g.txt v) (g.len v))
    (ha : p ≤ a) (hb : b ≤ p+g.len v) : Earlier y a b ∨ Low y K a b := by
  obtain ⟨hle,hfirst⟩ := h.first
  rcases lt_or_eq_of_le hle with hl|he
  · exact .inl (h.earlier hfirst hl ha hb)
  have hmark : p + g.split v ∈ g.marks := by
    rw [← he]
    exact mem_image_of_mem _ (mem_univ v)
  have avoid : ¬ (a < p+g.split v ∧ p+g.split v < b) := by
    intro ht
    have hm := mem_inter.mpr ⟨hmark,mem_Ioo.mpr ht⟩
    rw [hs] at hm
    exact notMem_empty _ hm
  rcases g.law v with hl|⟨hp,hv,⟨u,hu,hou⟩,hr⟩
  · exact .inr (h.low hl ha hb)
  by_cases hleft : b ≤ p + g.split v
  · exact classify hs u (p+0) (h.inner (by omega) hou) (by omega) (by omega)
  have hright : p + g.split v ≤ a := by omega
  rcases hr with ⟨u',hu',hou'⟩|hr
  · exact classify hs u' _ (h.inner hu'.le hou') hright (by omega)
  exact .inl (h.repeat_tail hr hv hright hb)
termination_by g.len v
decreasing_by all_goals omega

theorem pieces : Pieces y N K g.marks := by
  intro a b _ hb hs
  exact g.classify hs _ _ g.output (Nat.zero_le _) (by rw [zero_add,g.size]; exact hb)

theorem bounds : Novel.BoundsFactors y N K g.marks := g.pieces.bounds

end Program
end
end CollatzAlphabet.Fragments

namespace CollatzAlphabet.Fragments
open Finset Novel CollatzVisits CollatzConjecture

/-- A common threshold works for mixed parses and for all straight-line
programs with low-complexity leaves and optional periodic extensions. -/
def HighCost (f : ℕ → ℕ) (seq : ℕ → ℕ → Bool) : Prop :=
  ∀ A K : ℕ, ∃ H : ℕ, ∀ {N J x : ℕ}, H < N → J^2 ≤ N → x ≤ 2^J →
    Set.InjOn (fun i : ℕ => f^[i] x) (Set.Iio N) →
    (∀ S, Pieces (seq x) N K S → A * Nat.log 2 N < #S) ∧
    ∀ (ι : Type) [Fintype ι], Program ι (seq x) N K → A * Nat.log 2 N < Fintype.card ι

theorem high_cost {f : ℕ → ℕ} {seq : ℕ → ℕ → Bool} (h : RichPrefixes f seq) :
    HighCost f seq := by
  intro A K
  obtain ⟨H,hH⟩ := h.cost A K
  refine ⟨H,?_⟩
  intro N J x hN hJ hx hi
  constructor
  · intro S hs
    exact hH hN hJ hx hi hs.bounds
  intro ι I g
  exact (hH hN hJ hx hi g.bounds).trans_le g.card_marks

theorem shortcut_cost : HighCost T bits := high_cost shortcut_rich

theorem ordinary_cost : HighCost collatzStep ordinaryBits := high_cost ordinary_rich

end CollatzAlphabet.Fragments
