import FormalConjectures.WrittenOnTheWallII.GraphConjecture72
/-!  Written on the Wall II 72 -/
open SimpleGraph WrittenOnTheWallII
/-
We use five layers. The terminal layers are cliques of size ten, each joined
to a single gate. Both gates are joined to the same three independent vertices.
This yields a 25-vertex counterexample in every universe.

Prior counterexamples include J. J. Gebendorfer (Formal Conjectures issue
7662) and C. Rolando, DOI 10.5281/zenodo.24662163. Our argument bounds
induced trees by using true twins, a 4-cycle, and a cut at the missing gate.
-/
namespace OpenProblemsAttempt
universe u_1

abbrev V := ULift.{u_1} (Fin 25)
def ht (i : Fin 25) : ℕ :=
  if i.val < 10 then 0 else if i.val = 10 then 1 else
  if i.val < 14 then 2 else if i.val = 14 then 3 else 4

def lev (x : V.{u_1}) : ℕ := ht x.down

def H : SimpleGraph V where
  Adj x y := x ≠ y ∧ (lev x ≠ 2 ∨ lev y ≠ 2) ∧ lev x ≤ lev y + 1 ∧ lev y ≤ lev x + 1
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.1.symm,h.2.2.2,h.2.2.1⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

lemma bound (x : V.{u_1}) : lev x ≤ 4 := by
  unfold lev ht
  split_ifs <;> decide

def v (i : Fin 25) : V := ULift.up i

lemma connect : H.{u_1}.Connected := by
  have g (x : V.{u_1}) : H.Reachable x (v 11) := by
    have le := bound x
    by_cases h : lev x ≤ 2
    · have t : H.Reachable x (v 10) := by
        by_cases e : x = v 10
        · rw [e]
        · have a : H.Adj x (v 10) :=
            ⟨e,.inr (by decide),by change lev x ≤ 1+1; omega,by change 1 ≤ lev x + 1; omega⟩
          exact a.reachable
      exact t.trans (Adj.reachable (show H.Adj (v 10) (v 11) from
        ⟨by decide,.inl (by decide),by decide,by decide⟩))
    · have t : H.Reachable x (v 14) := by
        by_cases e : x = v 14
        · rw [e]
        · have a : H.Adj x (v 14) :=
            ⟨e,.inr (by decide),by change lev x ≤ 3+1; omega,by change 3 ≤ lev x + 1; omega⟩
          exact a.reachable
      exact t.trans (Adj.reachable (show H.Adj (v 14) (v 11) from
        ⟨by decide,.inl (by decide),by decide,by decide⟩))
  exact ⟨fun x y => (g x).trans (g y).symm⟩

lemma walk_bound {x y : V.{u_1}} (w : H.Walk x y) :
    lev x ≤ lev y + w.length ∧ lev y ≤ lev x + w.length := by
  induction w with
  | nil => simp
  | cons h w ih =>
    have := h.2.2
    rw [Walk.length_cons]
    omega

lemma ecc_bound (x y : V.{u_1}) :
    lev x ≤ lev y + (H.eccent x).toNat ∧ lev y ≤ lev x + (H.eccent x).toNat := by
  obtain ⟨z, hz⟩ := H.exists_edist_eq_eccent_of_finite x
  have hn : H.eccent x ≠ ⊤ := by
    obtain ⟨w, h⟩ := connect.exists_walk_length_eq_edist x z
    rw [← hz,← h]
    simp
  have e := ENat.toNat_le_toNat (edist_le_eccent (G := H) (u := x) (v := y)) hn
  obtain ⟨w,h⟩ := connect.exists_walk_length_eq_edist x y
  rw [← h,ENat.toNat_natCast] at e
  have := walk_bound w
  omega

def score (i : Fin 25) := max (ht i) (4 - ht i)

lemma avg : 92 / 25 ≤ H.{u_1}.averageEccentricity := by
  have e : (∑ x : V.{u_1}, score x.down) = 92 := by
    rw [Fintype.sum_equiv Equiv.ulift (fun x => score x.down) score (fun _ => rfl)]
    decide +kernel
  have b : 92 ≤ ∑ x : V.{u_1}, (H.eccent x).toNat := by
    rw [← e]
    refine Finset.sum_le_sum ?_
    intro x _
    have l := (ecc_bound x (v 0)).1
    have r := (ecc_bound x (v 24)).2
    change lev x ≤ 0 + _ at l
    change 4 ≤ lev x + _ at r
    change max (lev x) (4 - lev x) ≤ _
    omega
  unfold averageEccentricity
  rw [Fintype.card_congr Equiv.ulift,Fintype.card_fin]
  push_cast
  gcongr
  exact_mod_cast b

lemma local_score : 4 ≤ H.{u_1}.indepNeighborsCard (v 10) := by
  let a : H.{u_1}.neighborSet (v 10) := ⟨v 0, by
    exact ⟨by decide,.inl (by decide),by decide,by decide⟩⟩
  let b : H.{u_1}.neighborSet (v 10) := ⟨v 11, by
    exact ⟨by decide,.inl (by decide),by decide,by decide⟩⟩
  let c : H.{u_1}.neighborSet (v 10) := ⟨v 12, by
    exact ⟨by decide,.inl (by decide),by decide,by decide⟩⟩
  let d : H.{u_1}.neighborSet (v 10) := ⟨v 13, by
    exact ⟨by decide,.inl (by decide),by decide,by decide⟩⟩
  let s : Finset (H.{u_1}.neighborSet (v 10)) := {a,b,c,d}
  have k : s.card = 4 := by unfold s a b c d; decide
  rw [← k]
  apply IsIndepSet.card_le_indepNum
  intro x hx y hy _
  simp only [s,Finset.mem_coe,Finset.mem_insert,Finset.mem_singleton] at hx hy
  rcases hx with rfl|rfl|rfl|rfl <;> rcases hy with rfl|rfl|rfl|rfl <;>
    rw [induce_adj] <;> simp [H,lev,ht,v,a,b,c,d]

section
variable {α : Type*} {G : SimpleGraph α}

/-- A nonempty subset closed under stepping along edges contains every vertex. -/
lemma propagate (hg : G.Connected) (P : α → Prop)
    (he : ∀ a b, G.Adj a b → P a → P b) {x : α} (hx : P x) (y : α) : P y := by
  obtain ⟨w⟩ := hg x y
  induction w with
  | nil => exact hx
  | cons h w ih => exact ih (he _ _ h hx)

/-- In an induced tree, two adjacent true twins exhaust their component. -/
lemma twins (hg : G.IsTree) {x y : α} (h : G.Adj x y)
    (htw : ∀ z, x ≠ z → y ≠ z → (G.Adj x z ↔ G.Adj y z)) (z : α) :
    z = x ∨ z = y := by
  apply propagate hg.connected (fun a => a=x ∨ a=y) _ (Or.inl (rfl : x=x))
  intro a b hab ha
  by_contra! hb
  have e : G.Adj x b ↔ G.Adj y b := htw b (Ne.symm hb.1) (Ne.symm hb.2)
  have g : G.Adj x b ∧ G.Adj y b := by
    rcases ha with rfl|rfl
    · exact ⟨hab,e.mp hab⟩
    · exact ⟨e.mpr hab,hab⟩
  exact (hg.dist_ne_of_adj b h)
    ((dist_eq_one_iff_adj.mpr g.1.symm).trans (dist_eq_one_iff_adj.mpr g.2.symm).symm)

/-- Two distinct vertices of a tree have at most one common neighbour. -/
lemma no_square (hg : G.IsTree) {a b i j : α} (hne : a ≠ b)
    (ai : G.Adj a i) (ib : G.Adj i b) (aj : G.Adj a j) (jb : G.Adj j b) : i = j := by
  let p : G.Path a b := ⟨.cons ai (.cons ib .nil), by
    simp [Walk.cons_isPath_iff,hne,ai.ne,ib.ne]⟩
  let q : G.Path a b := ⟨.cons aj (.cons jb .nil), by
    simp [Walk.cons_isPath_iff,hne,aj.ne,jb.ne]⟩
  have h : p = q := (hg.isAcyclic.subsingleton_path a b).elim _ _
  exact congrArg (fun k : G.Path a b => k.val.snd) h
end

section
variable {S : Set V.{u_1}} [Fintype S]

lemma unique_level (h : (H.induce S).IsTree) (hs : 5 < Fintype.card S)
    (x y : S) (hl : lev x = lev y) (hn : lev x ≠ 2) : x = y := by
  by_contra hne
  have e : (H.induce S).Adj x y := induce_adj.mpr
    ⟨(fun he => hne (Subtype.ext he)), .inl hn,by omega,by omega⟩
  have ew : ∀ z : S, x ≠ z → y ≠ z → ((H.induce S).Adj x z ↔ (H.induce S).Adj y z) := by
    intro z xz yz
    have xz' : x.val ≠ z.val := fun he => xz (Subtype.ext he)
    have yz' : y.val ≠ z.val := fun he => yz (Subtype.ext he)
    simp only [induce_adj,H,xz',yz',ne_eq,hl]
  have sub : (Finset.univ : Finset S) ⊆ {x,y} := by
    intro z _
    simpa using twins h e ew z
  have hle := Finset.card_le_card sub
  rw [Finset.card_univ] at hle
  have hi : ({x,y} : Finset S).card = 2 := by simp [hne]
  rw [hi] at hle
  omega

lemma reduced (h : (H.induce S).IsTree)
    {a b : S} (hl : lev a = 2) (hr : lev b = 2) (hab : a ≠ b) :
    (∀ z : S, lev z ≤ 2) ∨ ∀ z : S, 2 ≤ lev z := by
  by_cases h1 : ∃ i : S, lev i = 1
  · obtain ⟨i,hi⟩ := h1
    have hm (j : S) : lev j ≠ 3 := by
      intro hj
      have link (x y : S) (hx : lev x = 2) (hy : lev y = 1 ∨ lev y = 3) :
          (H.induce S).Adj x y := by
        rw [induce_adj]
        exact ⟨by intro e; rw [e] at hx; omega,.inr (by omega),by omega,by omega⟩
      have eq := no_square h hab (link a i hl (.inl hi)) (link b i hr (.inl hi)).symm
        (link a j hl (.inr hj)) (link b j hr (.inr hj)).symm
      rw [eq] at hi
      omega
    left
    apply propagate h.connected (fun z : S => lev z ≤ 2) _ hl.le
    intro x y he hx
    have g : lev y ≤ lev x + 1 := (induce_adj.mp he).2.2.2
    have := hm y
    change lev x ≤ 2 at hx
    change lev y ≤ 2
    omega
  · push Not at h1
    right
    apply propagate h.connected (fun z : S => 2 ≤ lev z) _ hl.ge
    intro x y he hx
    have g : lev x ≤ lev y + 1 := (induce_adj.mp he).2.2.1
    have := h1 y
    change 2 ≤ lev x at hx
    change 2 ≤ lev y
    omega

lemma tree_size (h : (H.induce S).IsTree) : Fintype.card S ≤ 5 := by
  by_contra! hs
  have by_colors (f : S → ℕ) (hf : ∀ z, f z < 5) (hg : Function.Injective f) : False := by
    let g (x : S) : Fin 5 := ⟨f x,hf x⟩
    have gi : Function.Injective g := fun _ _ e => hg (congrArg Fin.val e)
    have b := Fintype.card_le_of_injective g gi
    rw [Fintype.card_fin] at b
    omega
  by_cases hm : ∃ a b : S, lev a = 2 ∧ lev b = 2 ∧ a ≠ b
  · obtain ⟨a,b,ha,hb,hn⟩ := hm
    have side := reduced h ha hb hn
    have mid (x : S) (hx : lev x = 2) :
        11 ≤ x.val.down.val ∧ x.val.down.val < 14 := by
      unfold lev ht at hx
      split_ifs at hx <;> omega
    apply by_colors fun z => if lev z = 2 then z.val.down.val - 9 else min (lev z) (4 - lev z)
    · intro z
      split
      · have := mid z ‹_›
        omega
      · have := bound z
        omega
    · intro x y he
      by_cases hx : lev x = 2
      · have mx := mid x hx
        by_cases hy : lev y = 2
        · have my := mid y hy
          simp only [hx,hy,if_true] at he
          apply Subtype.ext
          exact Equiv.ulift.injective (Fin.ext (show x.val.down.val = y.val.down.val by omega))
        · simp only [hx,hy,if_true,if_false] at he
          omega
      · apply unique_level h hs x y _ hx
        have bx := bound x
        have by' := bound y
        by_cases hy : lev y = 2
        · have my := mid y hy
          simp only [hx,hy,if_true,if_false] at he
          omega
        · simp only [hx,hy,if_false] at he
          rcases side with t|t <;> have := t x <;> have q := t y <;> omega
  · apply by_colors fun z => lev z
    · exact fun z => Nat.lt_succ_of_le (bound z)
    · intro x y he
      change lev x = lev y at he
      by_cases hx : lev x = 2
      · by_contra hne
        exact hm ⟨x,y,hx,he.symm.trans hx,hne⟩
      · exact unique_level h hs x y he hx
end

lemma tree_bound : H.{u_1}.largestInducedTreeSize ≤ 5 := by
  apply csSup_le'
  rintro _ ⟨s,rfl,h⟩
  simpa using tree_size h

theorem solution : ¬ (∀ {α : Type u_1} [Fintype α] [DecidableEq α] [Nontrivial α]
    (G : SimpleGraph α), G.Connected →
    let maxL := (Finset.univ.image (fun v => indepNeighborsCard G v)).max' (by simp)
    (⌈averageEccentricity G + (maxL : ℝ) / 3⌉ : ℝ) ≤ (largestInducedTreeSize G : ℝ)) := by
  intro h
  let M := Finset.univ.image (fun x => H.{u_1}.indepNeighborsCard x)
  have ha : H.{u_1}.indepNeighborsCard (v 10) ∈ M :=
    Finset.mem_image_of_mem _ (Finset.mem_univ _)
  let m := M.max' ⟨_,ha⟩
  have lo : 4 ≤ m := local_score.trans (Finset.le_max' M _ ha)
  have hlo : (4 : ℝ) ≤ m := by exact_mod_cast lo
  have hi : (H.{u_1}.largestInducedTreeSize : ℝ) ≤ 5 := by exact_mod_cast tree_bound.{u_1}
  have hh : H.{u_1}.averageEccentricity + (m : ℝ)/3 ≤ H.{u_1}.largestInducedTreeSize :=
    (Int.le_ceil _).trans (h H connect)
  linarith [avg.{u_1}]

end OpenProblemsAttempt

