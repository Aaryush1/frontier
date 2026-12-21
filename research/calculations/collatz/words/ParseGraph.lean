import RauzyWalk
import ShortPeriods

/-!
# A uniformly bounded vocabulary for words of low factor complexity

Each right-special factor supplies two arc templates and one period
template. A single low-complexity length 4n suffices for this construction.
-/

namespace CollatzAlphabet
open Finset
open scoped Classical
noncomputable section
namespace Rauzy

variable {y : ℕ → Bool} {w i j M : ℕ}

def exampleArc (y : ℕ → Bool) (w : ℕ) (key : Letter × Bool) : ℕ × ℕ :=
  Classical.epsilon (fun r : ℕ × ℕ =>
    Arc y w r.1 r.2 ∧ block y r.1 w = key.1 ∧ y (r.1+w) = key.2)

def arcTemplate (y : ℕ → Bool) (w : ℕ) (key : Letter × Bool) : Letter :=
  let r := exampleArc y w key
  block y r.1 (r.2-r.1)

lemma Arc.template (h : Arc y w i j) (hw : 0 < w) :
    arcTemplate y w (block y i w,y (i+w)) = block y i (j-i) := by
  let key := (block y i w,y (i+w))
  let r := exampleArc y w key
  have hh : ∃ p : ℕ × ℕ, Arc y w p.1 p.2 ∧ block y p.1 w = key.1 ∧
      y (p.1+w) = key.2 := ⟨(i,j),h,rfl,rfl⟩
  have hg : Arc y w r.1 r.2 ∧ block y r.1 w = key.1 ∧ y (r.1+w) = key.2 :=
    Classical.epsilon_spec hh
  exact hg.1.unique h hw hg.2.1 hg.2.2

def exampleVertex (y : ℕ → Bool) (w : ℕ) (v : Letter) : ℕ :=
  Classical.epsilon (fun k : ℕ => block y k w = v)

def rootTemplate (y : ℕ → Bool) (w : ℕ) (v : Letter) : Letter :=
  let a := exampleVertex y w v
  block y a (leastPeriod y a w)

def vocabulary (y : ℕ → Bool) (w M : ℕ) : Finset Letter :=
  (((special y w ×ˢ (univ : Finset Bool)).image (arcTemplate y w)) ∪
    (special y w).image (rootTemplate y w)).filter (fun v => v.1 ≤ M)

lemma vocabulary_card (y : ℕ → Bool) (w M : ℕ) :
    #(vocabulary y w M) ≤ 3 * #(special y w) := by
  unfold vocabulary
  refine (card_filter_le _ _).trans ((card_union_le _ _).trans
    ((Nat.add_le_add card_image_le card_image_le).trans ?_))
  rw [card_product,card_univ,Fintype.card_bool]
  omega

lemma Arc.parse (h : Arc y w i j) (hw : 0 < w) (hm : j-i ≤ M) :
    Parses y (vocabulary y w M) i (j-i) 1 := by
  have hp := Nat.sub_pos_of_lt h.lt
  apply Parses.one hp hp (dvd_refl _)
  · refine mem_filter.mpr ⟨mem_union_left _ (mem_image.mpr ?_),hm⟩
    exact ⟨(block y i w,y (i+w)),mem_product.mpr ⟨h.start,mem_univ _⟩,h.template hw⟩
  intro k hk
  rw [Nat.mod_eq_of_lt hk]

lemma parse_return (hij : i < j) (hs : block y i w ∈ special y w)
    (he : block y j w = block y i w) (hw : 2*(j-i) ≤ w) (hm : j-i ≤ M) :
    Parses y (vocabulary y w M) i (j-i) 1 := by
  let a := exampleVertex y w (block y i w)
  have ha : block y a w = block y i w := Classical.epsilon_spec
    (show ∃ k, block y k w = block y i w from ⟨i,rfl⟩)
  have hd := Nat.sub_pos_of_lt hij
  have hr : IsPeriod y a w (j-i) := by
    intro k hk
    have hk' : k < w := by omega
    rw [block_at ha hk',block_at ha hk,show i+(k+(j-i))=j+k by omega]
    exact block_at he.symm hk'
  let p := leastPeriod y a w
  obtain ⟨hp,hper⟩ := least_spec y a w
  have hpd : p ≤ j-i := least_le hr hd
  apply Parses.one hp hd (least_dvd hr hd hw)
  · refine mem_filter.mpr ⟨mem_union_right _ (mem_image.mpr ?_),hpd.trans hm⟩
    refine ⟨block y i w,hs,?_⟩
    change block y a p = block y i p
    exact block_ext fun k hk => block_at ha (by omega)
  intro k hk
  have hk' : k < w := by omega
  have hkp : k%p < w := lt_of_le_of_lt (Nat.mod_le _ _) hk'
  rw [← block_at ha hk',← block_at ha hkp]
  exact hper.repeat hp k hk'

end Rauzy

open Rauzy

/-- A local complexity bound at a single scale gives a graph of size
independent of that scale, with bounded gaps between marked positions. -/
theorem parseGraph_at_scale {y : ℕ → Bool} {C n : ℕ}
    (h4 : factors y (4*n) ≤ C*(4*n))
    (ha : ∀ i j : ℕ, i < j → ∃ k, y (i+k) ≠ y (j+k)) (hn : 0 < n) :
    Nonempty (ParseGraph y C n) := by
  obtain ⟨w,hl,hu,hs⟩ := choose_width h4 hn
  have hw : 0 < w := by omega
  have hf : factors y w ≤ 4*C*n :=
    ((factors_mono y hu).trans h4).trans_eq (by ring)
  let M := (4*C+1)*n
  have hM : M = 4*C*n+n := by unfold M; ring
  refine ⟨{
    color := fun i => block y i w
    S := special y w
    V := vocabulary y w M
    cs := hs
    cv := (vocabulary_card y w M).trans (by omega)
    size := fun _ hv => (mem_filter.mp hv).2
    near := ?_
    arc := ?_
    jump := ?_
  }⟩
  · intro i
    obtain ⟨j,hij,hj,hb⟩ := hit_special hw ha i
    exact ⟨j,hij,by omega,hb⟩
  · intro i j hij hi hj hk
    have h : Arc y w i j := ⟨hij,hi,hj,hk⟩
    exact h.parse hw ((h.bound hw ha).trans (by omega))
  intro i j hij hji hi he
  exact parse_return hij hi he (by omega) (by omega)

/-- Any low-complexity length can be used, with a factor of two
absorbing the rounding down to the previous multiple of four. -/
theorem parseGraph_at_width {y : ℕ → Bool} {C w : ℕ}
    (h : factors y w ≤ C*w)
    (ha : ∀ i j : ℕ, i < j → ∃ k, y (i+k) ≠ y (j+k)) (hw : 4 ≤ w) :
    Nonempty (ParseGraph y (2*C) (w/4)) := by
  apply parseGraph_at_scale _ ha (by omega)
  calc
    _ ≤ factors y w := factors_mono y (by omega)
    _ ≤ C*w := h
    _ ≤ C*(2*(4*(w/4))) := Nat.mul_le_mul_left _ (by omega)
    _ = _ := by ring

theorem parseGraph_exists {y : ℕ → Bool} {C n : ℕ}
    (hc : ∀ w : ℕ, 0 < w → factors y w ≤ C*w)
    (ha : ∀ i j : ℕ, i < j → ∃ k, y (i+k) ≠ y (j+k)) (hn : 0 < n) :
    Nonempty (ParseGraph y C n) :=
  parseGraph_at_scale (hc _ (by omega)) ha hn

end
end CollatzAlphabet
