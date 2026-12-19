import FormalConjectures.ErdosProblems.«70»

/-!
# A negative partition relation at omega one

The peak coloring is due to A. L. Jones, "A short proof of a partition
relation for triples", EJC 7 (2000), R24, Theorem 3. See also the earlier
Lean disproof https://github.com/lefttosolve2/open-math-agents/pull/5241.
Here we encode a peak-free set directly by its consecutive gaps. A rational
can be crossed upwards only once and downwards only once. This concerns the
uncountable ordinal variant exclusively.
-/

open Erdos70 Cardinal Ordinal Classical
open scoped Cardinal

namespace OpenProblemsAttempt
noncomputable section
universe u
variable {α : Type u} [LinearOrder α]

def gap (f : α → ℝ) (x : α) : Option (Bool × ℚ) → Prop
  | none => ∀ y, y ≤ x
  | some (true,q) => ∃ u, x < u ∧ (∀ y, x < y → u ≤ y) ∧ f x < q ∧ (q : ℝ) < f u
  | some (false,q) => ∃ u, x < u ∧ (∀ y, x < y → u ≤ y) ∧ f u < q ∧ (q : ℝ) < f x

theorem has_gap [WellFoundedLT α] (f : α → ℝ) (hi : Function.Injective f) (x : α) :
    ∃ c, gap f x c := by
  by_cases h : (Set.Ioi x).Nonempty
  · let u := wellFounded_lt.min _ h
    have hx : x < u := wellFounded_lt.min_mem _ h
    have hu : ∀ y, x < y → u ≤ y := fun _ hy => wellFounded_lt.min_le hy
    rcases (hi.ne hx.ne).lt_or_gt with p|p
    · obtain ⟨q,hq,hq'⟩ := exists_rat_btwn p
      exact ⟨some (true,q), u, hx, hu, hq, hq'⟩
    · obtain ⟨q,hq,hq'⟩ := exists_rat_btwn p
      exact ⟨some (false,q), u, hx, hu, hq, hq'⟩
  · exact ⟨none,fun y => le_of_not_gt fun hy => h ⟨y,hy⟩⟩

theorem gap_countable [WellFoundedLT α] (f : α → ℝ) (hi : Function.Injective f)
    (hp : ∀ x y z, x < y → y < z → f x < f y → f z < f y → False) :
    Countable α := by
  choose c hc using has_gap f hi
  have hne {x y : α} (h : x < y) : c x ≠ c y := by
    intro he
    have hx := hc x
    have hy := hc y
    rw [he] at hx
    match hk : c y with
    | none => rw [hk] at hx; exact h.not_ge (hx y)
    | some (true,q) =>
      rw [hk] at hx hy
      obtain ⟨u,hxu,hmin,hxq,hqu⟩ := hx
      obtain ⟨v,_,_,hyq,_⟩ := hy
      exact hp x u y hxu ((hmin y h).lt_of_ne (fun e => by subst u;exact hyq.not_ge hqu.le))
        (hxq.trans hqu) (hyq.trans hqu)
    | some (false,q) =>
      rw [hk] at hx hy
      obtain ⟨u,hxu,hmin,huq,_⟩ := hx
      obtain ⟨v,hyv,_,hvq,hqy⟩ := hy
      exact hp u y v ((hmin y h).lt_of_ne (fun e => by subst u;exact huq.not_ge hqy.le))
        hyv (huq.trans hqy) (hvq.trans hqy)
  exact Function.Injective.countable (f := c) (fun x y h =>
    le_antisymm (le_of_not_gt fun hn => hne hn h.symm) (le_of_not_gt fun hn => hne hn h))

def red (f : α → ℝ) (x y z : α) : Prop :=
  ∀ a ∈ ({x,y,z} : Set α), ∀ b ∈ ({x,y,z} : Set α), ∀ c ∈ ({x,y,z} : Set α),
    a < b → b < c → f a < f b → f c < f b → False

lemma peak_of_blue (f : α → ℝ) {x y z : α} (h : ¬ red f x y z) (hx : x < y) (hy : y < z) :
    f x < f y ∧ f z < f y := by
  unfold red at h
  push Not at h
  obtain ⟨a,ha,b,hb,c,hc,hab,hbc,h1,h2⟩ := h
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at ha hb hc
  grind

theorem no_blue_four (f : α → ℝ) (s : Set α) (hs : #s = (4 : ℕ))
    (ht : s.Triplewise (fun x y z => ¬ red f x y z)) : False := by
  obtain ⟨t,_,h⟩ := mk_eq_nat_iff_finset.mp hs
  let e : Fin 4 ↪o s := t.orderEmbOfFin h
  have p (i j k : Fin 4) (hi : i < j) (hj : j < k) :
      f (e i) < f (e j) ∧ f (e k) < f (e j) := by
    have h1 : (e i).val < (e j).val := e.strictMono hi
    have h2 : (e j).val < (e k).val := e.strictMono hj
    exact peak_of_blue f
      (ht (e i).property (e j).property (e k).property h1.ne h2.ne (h1.trans h2).ne) h1 h2
  exact (p 0 1 2 (by decide) (by decide)).2.not_ge (p 1 2 3 (by decide) (by decide)).1.le

theorem red_countable [WellFoundedLT α] (f : α → ℝ) (hi : Function.Injective f)
    (s : Set α) (h : s.Triplewise (red f)) : Countable s := by
  apply gap_countable (fun x : s => f x) (hi.comp Subtype.val_injective)
  intro x y z hx hy
  have h1 : x.val < y.val := hx
  have h2 : y.val < z.val := hy
  exact h x.property y.property z.property h1.ne h2.ne (h1.trans h2).ne
    x (by simp) y (by simp) z (by simp) h1 h2

theorem main70 : ¬ ∀ᵉ (n : ℕ) (_ : 2 ≤ n),
    OrdinalCardinalRamsey3 (𝔠 : Cardinal.{u}).ord (Cardinal.aleph 1).ord n := by
  intro h
  have heq : #((𝔠 : Cardinal.{u}).ord.ToType) = #(ULift.{u} ℝ) := by
    simp [mk_real]
  obtain ⟨e⟩ := Cardinal.eq.mp heq
  let f := e.trans Equiv.ulift
  have symm (x y z : (𝔠 : Cardinal.{u}).ord.ToType) (_ : x ≠ y) (_ : y ≠ z) (_ : x ≠ z) :
      (red f x y z ↔ red f y x z) ∧ (red f x y z ↔ red f x z y) := by
    have h1 : ({x,y,z} : Set _) = {y,x,z} := by ext;simp;tauto
    have h2 : ({x,y,z} : Set _) = {x,z,y} := by ext;simp;tauto
    unfold red
    exact ⟨by rw [h1],by rw [h2]⟩
  rcases h 4 (by decide) (red f) symm with ⟨s,hs,ht⟩|⟨s,hs,ht⟩
  · have hc := Cardinal.mk_le_aleph0_iff.mpr (red_countable f f.injective s ht)
    have he : #s = ℵ_ 1 := (card_type _).symm.trans ((congrArg Ordinal.card hs).trans (card_ord _))
    exact aleph0_lt_aleph_one.not_ge (he ▸ hc)
  · exact no_blue_four f s hs ht

end
end OpenProblemsAttempt


open Erdos70
open Erdos70.erdos_70
open Erdos70.erdos_70.variants
open Cardinal Ordinal
open scoped Cardinal

namespace OpenProblemsAttempt

theorem solution : ¬ (∀ᵉ (n : ℕ) (_ : 2 ≤ n),
      OrdinalCardinalRamsey3 (𝔠).ord (Cardinal.aleph 1).ord n) := by
  exact main70

end OpenProblemsAttempt
