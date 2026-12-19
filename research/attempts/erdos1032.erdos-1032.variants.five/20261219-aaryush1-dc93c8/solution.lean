import FormalConjectures.ErdosProblems.«1032»
/-!
# A 5-critical graph from two odd cycles and a parity partition

A prior result on 12t+6 vertices is recorded in the open-math-agents
file for this variant. See lefttosolve2/open-math-agents PR 66159
by Jakeybakeypants. Its section headings and declaration names suggested
two odd cycles, a family of middle vertices, two pairs of anchors and
spike colorings. We worked from those names without reading the earlier
adjacency formulas or proof bodies.

Here a partition by parity gives 8t+8 vertices. Every pair of vertices
on different rims is covered by a unique middle vertex. A spike can be
placed at the first index in either parity class, allowing one chosen
low color to be absent throughout that neighborhood. This also gives
a coloring after deleting any one pole-to-hub edge.
-/
namespace OpenProblemsAttempt
open SimpleGraph Filter

abbrev Index5 (t : ℕ) := Fin (2*t+1)
abbrev Mid5 (t : ℕ) := Bool × Index5 t
abbrev Vertex5 (t : ℕ) := (Bool × Bool) ⊕ (Mid5 t ⊕ Mid5 t)
def pole5 {t : ℕ} (b : Bool) : Vertex5 t := Sum.inl (false,b)
def cap5 {t : ℕ} (d : Bool) : Vertex5 t := Sum.inl (true,d)
def rim5 {t : ℕ} (d : Bool) (i : Index5 t) : Vertex5 t := Sum.inr (Sum.inl (d,i))
def hub5 {t : ℕ} (w : Mid5 t) : Vertex5 t := Sum.inr (Sum.inr w)

def Step5 {t : ℕ} (a b : Index5 t) : Prop :=
  a.val+1=b.val ∨ (a.val=2*t ∧ b.val=0 ∧ 0<t)

/-- Each hub has one singled-out neighbor on its own rim.
On the other rim use the same parity for a singled-out right vertex,
and opposite parity for a singled-out left vertex. -/
def Conn5 {t : ℕ} (d : Bool) (a : Index5 t) (w : Mid5 t) : Prop :=
  if d = w.1 then a = w.2
  else if w.1 then a.val % 2 = w.2.val % 2
  else a.val % 2 ≠ w.2.val % 2

inductive Arc5 (t : ℕ) : Vertex5 t → Vertex5 t → Prop
  | poles : Arc5 t (pole5 false) (pole5 true)
  | caps : Arc5 t (cap5 false) (cap5 true)
  | ceiling (b : Bool) (w : Mid5 t) : Arc5 t (pole5 b) (hub5 w)
  | radial (d : Bool) (i : Index5 t) : Arc5 t (cap5 d) (rim5 d i)
  | side (d : Bool) (i j : Index5 t) (h : Step5 i j) : Arc5 t (rim5 d i) (rim5 d j)
  | spoke (d : Bool) (i : Index5 t) (w : Mid5 t) (h : Conn5 d i w) :
      Arc5 t (rim5 d i) (hub5 w)

def Fault5 {t : ℕ} (a b : Vertex5 t) : Prop :=
  ∃ f : Vertex5 t → Fin 4, ∀ x y, Arc5 t x y → (x = a ∧ y = b) ∨ f x ≠ f y

def Obstruction5 (t : ℕ) : Prop :=
  ∀ f : Vertex5 t → Fin 4, (∀ x y, Arc5 t x y → f x ≠ f y) → False

def Rich5 (t : ℕ) : Prop :=
  ∀ x : Vertex5 t, ∃ e : Fin (t+1) ↪ Vertex5 t, ∀ i, Arc5 t x (e i) ∨ Arc5 t (e i) x

def Hit5P (t : ℕ) : Prop :=
  ∀ (_ht : 1 ≤ t) (c : Index5 t → Fin 4) (a : Fin 4)
    (_ha : ∀ i, c i ≠ a) (_hp : ∀ i j, Step5 i j → c i ≠ c j),
    ∀ b : Fin 4, b ≠ a → ∃ i, c i = b
def Pulse5P (t : ℕ) : Prop :=
  ∀ (_ht : 1 ≤ t) (z : Index5 t) (s : Fin 4)
    (_hs : s = 2 ∨ s = 3),
    ∃ c : Index5 t → Fin 4, c z = s ∧
      (∀ i, i ≠ z → c i = 0 ∨ c i = 1) ∧
      (∀ i j, Step5 i j → c i ≠ c j) ∧
      (∀ i, z ≤ i → i.val % 2 = z.val % 2 → c i ≠ 0)
def Open5P (t : ℕ) : Prop :=
  ∀ (_ht : 1 ≤ t) (u v : Index5 t) (_h : Step5 u v),
    ∃ c : Index5 t → Fin 4, (∀ i, c i = 0 ∨ c i = 1) ∧
      (∀ i j, Step5 i j → (i=u ∧ j=v) ∨ c i ≠ c j)
def Common5P (t : ℕ) : Prop :=
  ∀ (x y : Index5 t),
    ∃! w : Mid5 t, Conn5 false x w ∧ Conn5 true y w
def Picks5P (t : ℕ) : Prop :=
  ∀ (_ht : 1 ≤ t) (w : Mid5 t),
    ∃ z : Bool → Index5 t, (∀ d, Conn5 d (z d) w) ∧
      ∀ d i, Conn5 d i w → z d ≤ i ∧ i.val % 2 = (z d).val % 2

/-- The relation has no loops. For a rim edge this uses odd-cycle
length at least three in the wraparound case. -/
theorem arc5_distinct {t : ℕ} {a b : Vertex5 t} (h : Arc5 t a b) : a ≠ b := by
  cases h with
  | side d i j hs =>
    simp only [rim5, ne_eq, Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq, true_and]
    rintro rfl
    unfold Step5 at hs
    omega
  | _ => simp [pole5, cap5, rim5, hub5]

/-- Four colors suffice off each edge, so five suffice everywhere.
At a nonisolated vertex, one can also restrict a coloring obtained
by deleting an incident edge. -/
theorem critical_of_deletions5 {V : Type} [Nonempty V] (G : SimpleGraph V)
    (hi : ∀ v, ∃ w, G.Adj v w) (hbad : ¬G.Colorable 4)
    (hdel : ∀ v w, G.Adj v w → (G.deleteEdges {s(v,w)}).Colorable 4) :
    Erdos1032.IsKCritical G 5 := by
  classical
  have off : ∀ v, ∃ f : V → Fin 4, ∀ x y, G.Adj x y → x ≠ v → y ≠ v → f x ≠ f y := by
    intro v
    obtain ⟨w, hw⟩ := hi v
    obtain ⟨f⟩ := hdel v w hw
    refine ⟨f, fun x y hxy hx hy => f.valid ?_⟩
    exact deleteEdges_adj.mpr ⟨hxy, by simp [hx, hy]⟩
  have hfive : G.Colorable 5 := by
    obtain ⟨v⟩ := ‹Nonempty V›
    obtain ⟨f, hf⟩ := off v
    refine ⟨Coloring.mk (fun x => if x = v then Fin.last 4 else (f x).castSucc) ?_⟩
    intro x y hxy
    by_cases hx : x = v
    · have hy : y ≠ v := fun hy => hxy.ne (hx.trans hy.symm)
      simpa only [if_pos hx, if_neg hy] using (Fin.castSucc_ne_last (f y)).symm
    by_cases hy : y = v
    · simpa only [if_neg hx, if_pos hy] using Fin.castSucc_ne_last (f x)
    simpa only [if_neg hx, if_neg hy, ne_eq, Fin.castSucc_inj] using hf x y hxy hx hy
  have hlt := lt_chromaticNumber_iff_not_colorable.mpr hbad
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · simpa only [← Nat.cast_add_one] using (chromaticNumber_eq_iff_colorable_not_colorable (G := G) (n := 4)).mpr
      ⟨hfive, hbad⟩
  · intro v
    obtain ⟨f, hf⟩ := off v
    let H := (⊤ : G.Subgraph).deleteVerts {v}
    have hc : H.coe.Colorable 4 := by
      refine ⟨Coloring.mk (fun x => f x.val) ?_⟩
      intro x y hxy
      exact hf x.val y.val (H.coe_adj_sub _ _ hxy) x.property.2 y.property.2
    unfold Subgraph.IsCriticalVertex Subgraph.IsCriticalVerts
    rw [chromaticNumber_congr (Subgraph.topIso (G := G))]
    exact hc.chromaticNumber_le.trans_lt hlt
  · intro e
    induction e using Sym2.inductionOn with
    | _ v w =>
      intro he
      exact (hdel v w he).chromaticNumber_le.trans_lt hlt

open scoped Classical in
theorem pack5 {t : ℕ} (ht : 1 ≤ t) (h : Obstruction5 t)
    (hcrit : ∀ a b, Arc5 t a b → Fault5 a b) (hdeg : Rich5 t) :
    ∃ G : SimpleGraph (Fin (8*t+8)), Erdos1032.IsKCritical G 5 ∧ t+1 ≤ G.minDegree := by
  let e : Fin (8*t+8) ≃ Vertex5 t := Fintype.equivOfCardEq (by
    simp [Vertex5, Mid5, Index5]
    omega)
  let G := SimpleGraph.fromRel (fun v w => Arc5 t (e v) (e w))
  have mkAdj {v w} (ha : Arc5 t (e v) (e w)) : G.Adj v w :=
    ⟨fun he => arc5_distinct ha (congrArg e he), Or.inl ha⟩
  let : DecidableRel G.Adj := fun _ _ => Classical.propDecidable _
  have hd : ∀ v, t+1 ≤ G.degree v := by
    intro v
    obtain ⟨r, hr⟩ := hdeg (e v)
    have ha : ∀ i, G.Adj v (e.symm (r i)) := by
      intro i
      rcases hr i with hij | hji
      · exact mkAdj (by simpa using hij)
      · exact (mkAdj (by simpa using hji) : G.Adj (e.symm (r i)) v).symm
    let f : Fin (t+1) → G.neighborSet v := fun i => ⟨e.symm (r i), ha i⟩
    have hf : Function.Injective f := by
      intro i j hij
      exact r.injective (e.symm.injective (congrArg Subtype.val hij))
    rw [← G.card_neighborSet_eq_degree]
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective f hf
  refine ⟨G, critical_of_deletions5 G ?_ ?_ ?_, G.le_minDegree_of_forall_le_degree (t+1) hd⟩
  · intro v
    exact (G.degree_pos_iff_exists_adj v).mp (ht.trans ((Nat.le_succ t).trans (hd v)))
  · rintro ⟨f⟩
    apply h (fun a => f (e.symm a))
    intro a b hab
    exact f.valid (mkAdj (by simpa using hab))
  · have erase : ∀ v w, Arc5 t (e v) (e w) → (G.deleteEdges {s(v,w)}).Colorable 4 := by
      intro v w hvw
      obtain ⟨f, hf⟩ := hcrit _ _ hvw
      refine ⟨Coloring.mk (fun x => f (e x)) ?_⟩
      intro x y hxy
      obtain ⟨hadj, hne⟩ := deleteEdges_adj.mp hxy
      rcases hadj.2 with h₁ | h₂
      · rcases hf _ _ h₁ with ⟨hx, hy⟩ | hdiff
        · exact (hne (Sym2.eq_iff.mpr (.inl ⟨e.injective hx, e.injective hy⟩))).elim
        · exact hdiff
      · rcases hf _ _ h₂ with ⟨hy, hx⟩ | hdiff
        · exact (hne (Sym2.eq_iff.mpr (.inr ⟨e.injective hx, e.injective hy⟩))).elim
        · exact hdiff.symm
    intro v w hvw
    rcases hvw.2 with h₁ | h₂
    · exact erase v w h₁
    · rw [Sym2.eq_swap]
      exact erase w v h₂

theorem common5 {t : ℕ} (x y : Index5 t) : ∃! w : Mid5 t, Conn5 false x w ∧ Conn5 true y w := by
  by_cases h : x.val % 2 = y.val % 2
  · refine ⟨(true, y), by simp [Conn5, h], ?_⟩
    rintro ⟨_|_, k⟩ hk
    · simp [Conn5] at hk
      exact (hk.2 (h.symm.trans (congrArg (fun i : Index5 t ↦ i.val % 2) hk.1))).elim
    · simp [Conn5] at hk
      rw [hk.2]
  · refine ⟨(false, x), by simp [Conn5, Ne.symm h], ?_⟩
    rintro ⟨_|_, k⟩ hk
    · simp [Conn5] at hk
      rw [hk.1]
    · simp [Conn5] at hk
      exact (h (hk.1.trans (congrArg (fun i : Index5 t ↦ i.val % 2) hk.2.symm))).elim

theorem picks5 {t : ℕ} (ht : 1 ≤ t) (w : Mid5 t) :
    ∃ z : Bool → Index5 t, (∀ d, Conn5 d (z d) w) ∧
      ∀ d i, Conn5 d i w → z d ≤ i ∧ i.val % 2 = (z d).val % 2 := by
  rcases w with ⟨_|_, k⟩
  · refine ⟨(fun | false => k | true => ⟨1 - k.val % 2, by omega⟩), ?_, ?_⟩
    · rintro (_|_) <;> simp [Conn5]
      omega
    · rintro (_|_) i hi
      · simp only [Conn5, if_true] at hi
        simp [hi]
      · simp [Conn5] at hi
        change 1 - k.val % 2 ≤ i.val ∧ i.val % 2 = (1 - k.val % 2) % 2
        omega
  · refine ⟨(fun | false => ⟨k.val % 2, by omega⟩ | true => k), ?_, ?_⟩
    · rintro (_|_) <;> simp [Conn5]
    · rintro (_|_) i hi
      · simp [Conn5] at hi
        change k.val % 2 ≤ i.val ∧ i.val % 2 = k.val % 2 % 2
        omega
      · simp only [Conn5, if_true] at hi
        simp [hi]

private theorem fan5 {t : ℕ} (x : Vertex5 t) (f : Index5 t → Vertex5 t)
    (hf : Function.Injective f) (p : ℕ) (hp : p ≤ 1)
    (u : Vertex5 t) (hu : u ∉ Set.range f) (he : Arc5 t x u ∨ Arc5 t u x)
    (adj : ∀ j : Index5 t, j.val % 2 = p → Arc5 t x (f j) ∨ Arc5 t (f j) x) :
    ∃ e : Fin (t+1) ↪ Vertex5 t, ∀ i, Arc5 t x (e i) ∨ Arc5 t (e i) x := by
  let g : Fin t → Index5 t := fun i ↦ ⟨2 * i.val + p, by omega⟩
  have hg : Function.Injective g := by
    intro i j hij
    have h := congrArg Fin.val hij
    change 2 * i.val + p = 2 * j.val + p at h
    exact Fin.ext (by omega)
  have hv : u ∉ Set.range (f ∘ g) := by
    rintro ⟨i,hi⟩
    exact hu ⟨g i,hi⟩
  refine ⟨⟨_, Fin.cons_injective_of_injective hv (hf.comp hg)⟩, ?_⟩
  intro i
  cases i using Fin.cases with
  | zero => exact he
  | succ j =>
    simp only [Function.Embedding.coeFn_mk,Fin.cons_succ,Function.comp_apply]
    apply adj
    change (2 * j.val + p) % 2 = p
    omega

theorem rich5 {t : ℕ} (_ht : 1 ≤ t) : Rich5 t := by
  rintro (⟨_|_, b⟩ | (⟨_|_, i⟩ | ⟨_|_, i⟩))
  · apply fan5 _ (fun j ↦ hub5 (false, j)) (by simp [Function.Injective, hub5]) 0 (by decide)
      (pole5 (!b)) (by simp [pole5,hub5])
      (by cases b; exact .inl .poles; exact .inr .poles)
    exact fun j _ ↦ Or.inl (Arc5.ceiling b (false, j))
  · apply fan5 _ (rim5 b) (by simp [Function.Injective, rim5]) 0 (by decide)
      (cap5 (!b)) (by simp [cap5,rim5])
      (by cases b; exact .inl .caps; exact .inr .caps)
    exact fun j _ ↦ Or.inl (Arc5.radial b j)
  · apply fan5 _ (fun j ↦ hub5 (true, j)) (by simp [Function.Injective, hub5])
      (i.val % 2) (by omega)
      (cap5 false) (by simp [cap5,hub5]) (.inr (.radial false i))
    exact fun j hj ↦ Or.inl (Arc5.spoke false i (true, j) (by simpa [Conn5] using hj.symm))
  · apply fan5 _ (fun j ↦ hub5 (false, j)) (by simp [Function.Injective, hub5])
      (1 - i.val % 2) (by omega)
      (cap5 true) (by simp [cap5,hub5]) (.inr (.radial true i))
    exact fun j hj ↦ Or.inl (Arc5.spoke true i (false, j) (by simp [Conn5]; omega))
  · apply fan5 _ (rim5 true) (by simp [Function.Injective, rim5]) (1 - i.val % 2) (by omega)
      (pole5 false) (by simp [pole5,rim5]) (.inr (.ceiling false (false,i)))
    exact fun j hj ↦ Or.inr (Arc5.spoke true j (false, i) (by simp [Conn5]; omega))
  · apply fan5 _ (rim5 false) (by simp [Function.Injective, rim5]) (i.val % 2) (by omega)
      (pole5 false) (by simp [pole5,rim5]) (.inr (.ceiling false (true,i)))
    exact fun j hj ↦ Or.inr (Arc5.spoke false j (true, i) (by simpa [Conn5] using hj))

/-- If two colors were missing, every second vertex would have the same color. -/
theorem hit5 {t : ℕ} (ht : 1 ≤ t) (c : Index5 t → Fin 4) (a : Fin 4)
    (ha : ∀ i, c i ≠ a) (hp : ∀ i j, Step5 i j → c i ≠ c j) :
    ∀ b : Fin 4, b ≠ a → ∃ i, c i = b := by
  intro b hba
  by_contra! hb
  have two : ∀ x y z : Fin 4, x ≠ a → y ≠ a → z ≠ a →
      x ≠ b → y ≠ b → z ≠ b → x ≠ y → y ≠ z → z = x := by
    intro x y z
    omega
  have ev : ∀ k : ℕ, ∀ hk : k ≤ t, c ⟨2*k, by omega⟩ = c ⟨0, by omega⟩ := by
    intro k
    induction k with
    | zero => intro hk; rfl
    | succ k ih =>
      intro hk
      let m : Index5 t := ⟨2*k+1, by omega⟩
      refine Eq.trans ?_ (ih (by omega))
      exact two _ (c m) _ (ha _) (ha m) (ha _) (hb _) (hb m) (hb _)
        (hp _ m (.inl rfl)) (hp m _ (.inl (by dsimp [m]; omega)))
  exact hp _ _ (.inr ⟨rfl, rfl, ht⟩) (ev t le_rfl)

/-- Alternate on either side of the spike with opposite phases.
The same parity on the right receives color 1. -/
theorem pulse5 {t : ℕ} (ht : 1 ≤ t) (z : Index5 t) (s : Fin 4)
    (hs : s = 2 ∨ s = 3) :
    ∃ c : Index5 t → Fin 4, c z = s ∧
      (∀ i, i ≠ z → c i = 0 ∨ c i = 1) ∧
      (∀ i j, Step5 i j → c i ≠ c j) ∧
      (∀ i, z ≤ i → i.val % 2 = z.val % 2 → c i ≠ 0) := by
  let c : Index5 t → Fin 4 := fun i =>
    if i.val = z.val then s else
    if i.val % 2 = z.val % 2 then (if i.val < z.val then 0 else 1)
    else (if i.val < z.val then 1 else 0)
  refine ⟨c, by simp [c], ?_, ?_, ?_⟩
  · intro i hi
    have hne : i.val ≠ z.val := fun h => hi (Fin.ext h)
    unfold c
    split_ifs <;> omega
  · intro i j hij
    have hi : i.val < 2*t+1 := i.isLt
    have hj : j.val < 2*t+1 := j.isLt
    have hz : z.val < 2*t+1 := z.isLt
    unfold Step5 at hij
    unfold c
    split_ifs <;> omega
  · intro i hi he
    change z.val ≤ i.val at hi
    unfold c
    split_ifs <;> omega

/-- Changing phase immediately after the deleted edge opens the odd cycle. -/
theorem open5 {t : ℕ} (_ht : 1 ≤ t) (u v : Index5 t) (h : Step5 u v) :
    ∃ c : Index5 t → Fin 4, (∀ i, c i = 0 ∨ c i = 1) ∧
      (∀ i j, Step5 i j → (i=u ∧ j=v) ∨ c i ≠ c j) := by
  let c : Index5 t → Fin 4 := fun i =>
    if i.val % 2 = 0 then (if i.val ≤ u.val then 0 else 1)
    else (if i.val ≤ u.val then 1 else 0)
  refine ⟨c, ?_, ?_⟩
  · intro i
    unfold c
    split_ifs <;> omega
  · intro i j hij
    have hi : i.val < 2*t+1 := i.isLt
    have hj : j.val < 2*t+1 := j.isLt
    have hu : u.val < 2*t+1 := u.isLt
    have hv : v.val < 2*t+1 := v.isLt
    unfold Step5 at h hij
    suffices (i.val = u.val ∧ j.val = v.val) ∨ c i ≠ c j from
      this.imp_left (fun ⟨hi,hj⟩ => ⟨Fin.ext hi, Fin.ext hj⟩)
    unfold c
    split_ifs <;> omega

section
variable {t : ℕ}

def high5 : Bool → Fin 4 := fun d ↦ if d then 3 else 2

theorem highRange5 (d : Bool) : high5 d = 2 ∨ high5 d = 3 := by
  cases d <;> decide

theorem highFlip5 (d : Bool) : high5 (!d) ≠ high5 d := by
  cases d <;> decide

theorem highInj5 : Function.Injective high5 := by
  intro a b
  cases a <;> cases b <;> decide

theorem highLow5 {c : Fin 4} (hc : c = 0 ∨ c = 1) (b : Bool) : high5 b ≠ c := by
  have := highRange5 b
  omega

/-- Two colors remain available to the middle vertices after coloring
the poles. They can be ordered so each occurs on its designated rim. -/
theorem split5 (a b c d : Fin 4) (hab : a ≠ b) (hcd : c ≠ d) :
    ∃ x y : Fin 4, x ≠ c ∧ y ≠ d ∧ ∀ z : Fin 4, a ≠ z → b ≠ z → x ≠ z → y ≠ z → False := by
  have spare : ∀ u v : Fin 4, ∃ i j : Fin 4,
      u ≠ i ∧ u ≠ j ∧ v ≠ i ∧ v ≠ j ∧ i ≠ j := by decide
  obtain ⟨i,j,hai,haj,hbi,hbj,hij⟩ := spare a b
  have full (z : Fin 4) (ha : a ≠ z) (hb : b ≠ z) (hi : i ≠ z) (hj : j ≠ z) :
      False := by omega
  by_cases h : i = c ∨ j = d
  · exact ⟨j,i,by omega,by omega,fun z ha hb hj hi ↦ full z ha hb hi hj⟩
  · exact ⟨i,j,by omega,by omega,full⟩

theorem obstruction5 (ht : 1 ≤ t) (hit : Hit5P t) (common : Common5P t) :
    Obstruction5 t := by
  intro f hf
  obtain ⟨x,y,hx,hy,h⟩ := split5 _ _ _ _ (hf _ _ .poles) (hf _ _ .caps)
  have get (d : Bool) (c : Fin 4) (hc : c ≠ f (cap5 d)) :
      ∃ i, f (rim5 d i) = c :=
    hit ht (fun i ↦ f (rim5 d i)) _ (fun i ↦ (hf _ _ (.radial d i)).symm)
      (fun i j h' ↦ hf _ _ (.side d i j h')) c hc
  obtain ⟨i,rfl⟩ := get false x hx
  obtain ⟨j,rfl⟩ := get true y hy
  obtain ⟨w,⟨hw,hw'⟩,_⟩ := common i j
  exact h (f (hub5 w)) (hf _ _ (.ceiling false w)) (hf _ _ (.ceiling true w))
    (hf _ _ (.spoke false i w hw)) (hf _ _ (.spoke true j w hw'))

def ink5 (p k : Bool → Fin 4) (r : Bool → Index5 t → Fin 4) (m : Mid5 t → Fin 4) :
    Vertex5 t → Fin 4 :=
  Sum.elim (fun z ↦ if z.1 then k z.2 else p z.2) (Sum.elim (fun z ↦ r z.1 z.2) m)

def same5 (a b x y : Vertex5 t) : Prop := x = a ∧ y = b

theorem check5 {a b : Vertex5 t} (p k : Bool → Fin 4)
    (r : Bool → Index5 t → Fin 4) (m : Mid5 t → Fin 4)
    (hp : same5 a b (pole5 false) (pole5 true) ∨ p false ≠ p true)
    (hk : same5 a b (cap5 false) (cap5 true) ∨ k false ≠ k true)
    (hw : ∀ j w, same5 a b (pole5 j) (hub5 w) ∨ p j ≠ m w)
    (hc : ∀ d i, same5 a b (cap5 d) (rim5 d i) ∨ k d ≠ r d i)
    (hs : ∀ d i j, Step5 i j → same5 a b (rim5 d i) (rim5 d j) ∨ r d i ≠ r d j)
    (hf : ∀ d i w, Conn5 d i w → same5 a b (rim5 d i) (hub5 w) ∨ r d i ≠ m w) :
    Fault5 a b := by
  refine ⟨ink5 p k r m,?_⟩
  intro x y h
  cases h with
  | poles => exact hp
  | caps => exact hk
  | ceiling j w => exact hw j w
  | radial d i => exact hc d i
  | side d i j e => exact hs d i j e
  | spoke d i w e => exact hf d i w e

/-- At the special hub w, both spikes are present. At every other hub
one spike is absent, so its color can be used at that hub. -/
theorem special5 (ht : 1 ≤ t) (pulse : Pulse5P t) (common : Common5P t)
    {a b : Vertex5 t} (w : Mid5 t) (z : Bool → Index5 t) (hz : ∀ d, Conn5 d (z d) w)
    (p : Bool → Fin 4) (v : Fin 4)
    (hlo : ∀ j, p j = 0 ∨ p j = 1)
    (hp : same5 a b (pole5 false) (pole5 true) ∨ p false ≠ p true)
    (hw : ∀ j, same5 a b (pole5 j) (hub5 w) ∨ p j ≠ v)
    (hv : v = 0 ∨ v = 2 ∨ v = 3)
    (hzero : v = 0 → ∀ d i, Conn5 d i w → z d ≤ i ∧ i.val % 2 = (z d).val % 2)
    (hhi : ∀ d, v = high5 d → same5 a b (rim5 d (z d)) (hub5 w)) : Fault5 a b := by
  choose r hr hlow hstep havoid using fun d ↦ pulse ht (z d) (high5 d) (highRange5 d)
  have pick (u : Mid5 t) : ∃ l : Bool, u = w ∨ ¬ Conn5 l (z l) u := by
    by_cases h : Conn5 false (z false) u
    · exact ⟨true, or_iff_not_imp_right.mpr (fun h' ↦ (common _ _).unique ⟨h,not_not.mp h'⟩
        ⟨hz false,hz true⟩)⟩
    · exact ⟨false,.inr h⟩
  choose l hl using pick
  let m := fun u ↦ if u = w then v else high5 (l u)
  refine check5 p (fun d ↦ high5 (!d)) r m hp (.inr (by decide)) ?_ ?_
    (fun d i j h ↦ .inr (hstep d i j h)) ?_
  · intro j u
    by_cases e : u = w
    · subst u
      simpa only [m,if_pos rfl] using hw j
    · exact .inr (by simp only [m,if_neg e]; exact (highLow5 (hlo j) _).symm)
  · intro d i
    apply Or.inr
    by_cases he : i = z d
    · rw [he,hr]
      exact highFlip5 _
    · exact highLow5 (hlow d i he) _
  · intro d i u h
    by_cases e : u = w
    · subst u
      simp only [m,if_pos rfl]
      rcases hv with rfl|hv
      · exact .inr (havoid d i (hzero rfl d i h).1 (hzero rfl d i h).2)
      by_cases hi : i = z d
      · subst i
        rw [hr]
        exact (eq_or_ne (high5 d) v).imp (fun e ↦ hhi d e.symm) id
      · exact .inr (by have := hlow d i hi; omega)
    · apply Or.inr
      simp only [m,if_neg e]
      by_cases hi : i = z d
      · subst i
        rw [hr]
        exact fun h' ↦ (hl u).resolve_left e ((highInj5 h') ▸ h)
      · exact (highLow5 (hlow d i hi) _).symm

theorem spokeFault5 (ht : 1 ≤ t) (pulse : Pulse5P t) (common : Common5P t)
    (picks : Picks5P t) (d : Bool) (i : Index5 t) (w : Mid5 t) (h : Conn5 d i w) :
    Fault5 (rim5 d i) (hub5 w) := by
  obtain ⟨z,hz,_⟩ := picks ht w
  let y := fun b ↦ if b = d then i else z b
  have hy (b : Bool) : Conn5 b (y b) w := by
    by_cases e : b = d
    · subst b
      simpa [y] using h
    · simpa [y,e] using hz b
  refine special5 ht pulse common w y hy (fun b ↦ if b then 1 else 0) (high5 d)
    (by decide) (.inr (by decide)) ?_ (.inr (highRange5 d)) ?_ ?_
  · intro j
    exact .inr (highLow5 (c := if j then 1 else 0) (by cases j <;> decide) _).symm
  · exact fun e ↦ (highLow5 (.inl rfl) _ e).elim
  · intro b he
    have e := highInj5 he
    subst b
    exact ⟨by simp [y],rfl⟩

theorem ceilingFault5 (ht : 1 ≤ t) (pulse : Pulse5P t) (common : Common5P t)
    (picks : Picks5P t) (j : Bool) (w : Mid5 t) : Fault5 (pole5 j) (hub5 w) := by
  obtain ⟨z,hz,hz'⟩ := picks ht w
  refine special5 ht pulse common w z hz (fun b ↦ if b = j then 0 else 1) 0
    ?_ (.inr ?_) ?_ (.inl rfl) (fun _ ↦ hz') ?_
  · intro b
    split <;> simp
  · cases j <;> decide
  · intro b
    by_cases e : b = j
    · exact .inl ⟨by rw [e],rfl⟩
    · exact .inr (by simp [e])
  · exact fun d h ↦ (highLow5 (.inl rfl) d h.symm).elim

theorem polesFault5 (ht : 1 ≤ t) (pulse : Pulse5P t) (common : Common5P t)
    (picks : Picks5P t) : Fault5 (pole5 (t:=t) false) (pole5 true) := by
  let w : Mid5 t := (false,⟨0,by omega⟩)
  obtain ⟨z,hz,hz'⟩ := picks ht w
  exact special5 ht pulse common w z hz (fun _ ↦ 1) 0 (fun _ ↦ .inr rfl)
    (.inl ⟨rfl,rfl⟩) (fun _ ↦ .inr (by decide)) (.inl rfl) (fun _ ↦ hz')
    (fun d h ↦ (highLow5 (.inl rfl) d h.symm).elim)

/-- One high color for all hubs, the other high color for each
rim spike. The exceptional edge can be between the caps, a radial
edge or a rim edge. -/
theorem uniform5 {a b : Vertex5 t} (e : Bool) (k : Bool → Fin 4)
    (r : Bool → Index5 t → Fin 4)
    (hk : same5 a b (cap5 false) (cap5 true) ∨ k false ≠ k true)
    (hc : ∀ d i, same5 a b (cap5 d) (rim5 d i) ∨ k d ≠ r d i)
    (hs : ∀ d i j, Step5 i j → same5 a b (rim5 d i) (rim5 d j) ∨ r d i ≠ r d j)
    (hr : ∀ d i, r d i ≠ high5 e) : Fault5 a b :=
  check5 (fun b ↦ if b then 1 else 0) k r (fun _ ↦ high5 e)
    (.inr (by decide)) hk
    (fun j _ ↦ .inr (highLow5 (c := if j then 1 else 0) (by cases j <;> decide) e).symm)
    hc hs (fun d i _ _ ↦ .inr (hr d i))

theorem radialFault5 (ht : 1 ≤ t) (pulse : Pulse5P t) (d : Bool) (z : Index5 t) :
    Fault5 (cap5 d) (rim5 d z) := by
  obtain ⟨c,hc,hlo,hs,_⟩ := pulse ht z (high5 (!d)) (highRange5 _)
  refine uniform5 d (fun j ↦ high5 (!j)) (fun _ ↦ c) (.inr (by decide)) ?_
    (fun _ i k h ↦ .inr (hs i k h)) ?_
  · intro j i
    by_cases e : i = z
    · subst i
      rw [hc]
      by_cases h : j = d
      · subst j
        exact .inl ⟨rfl,rfl⟩
      · exact .inr fun he ↦ h (by simpa using highInj5 he)
    · exact .inr (highLow5 (hlo _ e) _)
  · intro _ i
    by_cases e : i = z
    · rw [e,hc]
      exact highFlip5 _
    · exact (highLow5 (hlo _ e) _).symm

theorem capsFault5 (ht : 1 ≤ t) (pulse : Pulse5P t) :
    Fault5 (cap5 (t:=t) false) (cap5 true) := by
  let z : Index5 t := ⟨0,by omega⟩
  obtain ⟨c,hc,hlo,hs,_⟩ := pulse ht z (high5 true) (highRange5 _)
  have h (i : Index5 t) : c i ≠ high5 false := by
    by_cases e : i = z
    · rw [e,hc]
      decide
    · exact (highLow5 (hlo _ e) _).symm
  exact uniform5 false (fun _ ↦ high5 false) (fun _ ↦ c) (.inl ⟨rfl,rfl⟩)
    (fun _ i ↦ .inr (h i).symm) (fun _ i j h ↦ .inr (hs i j h)) (fun _ ↦ h)

theorem sideFault5 (ht : 1 ≤ t) (pulse : Pulse5P t) (cut : Open5P t)
    (d : Bool) (u v : Index5 t) (h : Step5 u v) :
    Fault5 (rim5 d u) (rim5 d v) := by
  obtain ⟨c,hc,hlo,hs,_⟩ := pulse ht u (high5 (!d)) (highRange5 _)
  obtain ⟨a,ha,hb⟩ := cut ht u v h
  let r := fun j ↦ if j = d then a else c
  refine uniform5 d (fun j ↦ high5 (!j)) r (.inr (by decide)) ?_ ?_ ?_
  · intro j i
    apply Or.inr
    unfold r
    split
    · exact highLow5 (ha _) _
    next hj =>
      by_cases hi : i = u
      · rw [hi,hc]
        exact fun he ↦ hj (by simpa using highInj5 he)
      · exact highLow5 (hlo _ hi) _
  · intro j i l e
    by_cases hj : j = d
    · subst j
      simp only [r,if_pos rfl]
      rcases hb i l e with ⟨rfl,rfl⟩|he
      · exact .inl ⟨rfl,rfl⟩
      · exact .inr he
    · exact .inr (by simp only [r,if_neg hj]; exact hs i l e)
  · intro j i
    unfold r
    split
    · exact (highLow5 (ha _) _).symm
    · by_cases hi : i = u
      · rw [hi,hc]
        exact highFlip5 _
      · exact (highLow5 (hlo _ hi) _).symm

theorem faults5 (ht : 1 ≤ t) (pulse : Pulse5P t) (cut : Open5P t)
    (common : Common5P t) (picks : Picks5P t) :
    ∀ a b, Arc5 t a b → Fault5 a b := by
  intro a b h
  cases h with
  | poles => exact polesFault5 ht pulse common picks
  | caps => exact capsFault5 ht pulse
  | ceiling j w => exact ceilingFault5 ht pulse common picks j w
  | radial d i => exact radialFault5 ht pulse d i
  | side d i j e => exact sideFault5 ht pulse cut d i j e
  | spoke d i w e => exact spokeFault5 ht pulse common picks d i w e

end

open scoped Classical in
theorem finish5
    (hit : ∀ t, Hit5P t) (pulse : ∀ t, Pulse5P t) (cut : ∀ t, Open5P t)
    (common : ∀ t, Common5P t) (picks : ∀ t, Picks5P t)
    (rich : ∀ t, 1 ≤ t → Rich5 t)
    (pack : ∀ {t : ℕ}, 1 ≤ t → Obstruction5 t →
      (∀ a b, Arc5 t a b → Fault5 a b) → Rich5 t →
        ∃ G : SimpleGraph (Fin (8*t+8)), Erdos1032.IsKCritical G 5 ∧ t+1 ≤ G.minDegree) :
    ∃ c : ℝ, 0 < c ∧ ∃ᶠ n : ℕ in atTop,
      ∃ G : SimpleGraph (Fin n), Erdos1032.IsKCritical G 5 ∧ c * (n : ℝ) ≤ (G.minDegree : ℝ) := by
  refine ⟨1/8,by norm_num,frequently_atTop.mpr ?_⟩
  intro N
  let t := N+1
  have ht : 1 ≤ t := by omega
  obtain ⟨G,hG,hd⟩ := pack ht (obstruction5 ht (hit t) (common t))
    (faults5 ht (pulse t) (cut t) (common t) (picks t)) (rich t ht)
  refine ⟨8*t+8,by omega,G,hG,?_⟩
  have hle : ((8*t+8:ℕ):ℝ) ≤ 8 * (G.minDegree:ℝ) := by
    exact_mod_cast (show 8*t+8 ≤ 8 * G.minDegree by omega)
  linarith

open scoped Classical in
theorem solution :
    ∃ c : ℝ, 0 < c ∧ ∃ᶠ n : ℕ in atTop,
      ∃ G : SimpleGraph (Fin n), Erdos1032.IsKCritical G 5 ∧ c * (n : ℝ) ≤ (G.minDegree : ℝ) :=
  finish5 (fun _ ↦ hit5) (fun _ ↦ pulse5) (fun _ ↦ open5)
    (fun _ ↦ common5) (fun _ ↦ picks5) (fun _ ↦ rich5) pack5

end OpenProblemsAttempt
