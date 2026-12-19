import FormalConjectures.WrittenOnTheWallII.GraphConjecture84

/-!
# Written on the Wall II, conjecture 84

The stronger cut-vertex bound and deletion strategy are due to Jonas J.
Gebendorfer, "Induced trees in graphs with a cut vertex" (2026).
See https://github.com/google-deepmind/formal-conjectures/issues/7663,
which also records Yixing Zhang's earlier Lean formalization
(PALOMAR-2026-11-03-000005). This is a separate proof for the Frontier pin.

Instead of decomposing the graph into blocks we use a finite matching.
In a minimal counterexample, each non-cut vertex is uniquely farthest from
some center. Every vertex also has an arm to a non-cut vertex, seen through
its base from every center. These two facts force the set of centers to be
geodesically convex and the arms of the centers to have the same height.
A geodesic of length s between two centers with their arms of height h then
gives an induced comb on (s+1)(h+1) vertices. We can take s and h positive
with s+h equal to the radius, so this comb already gives twice the radius.
-/

namespace OpenProblemsAttempt
noncomputable section
open SimpleGraph Classical Finset
universe u

variable {α : Type u} {G : SimpleGraph α} {r : ℕ}

structure Side (G : SimpleGraph α) (c : α) (U : Set α) : Prop where
  inside : U.Nonempty
  except : c ∉ U
  outside : ∃ z, z ≠ c ∧ z ∉ U
  closed : ∀ ⦃x y⦄, x ∈ U → G.Adj x y → y = c ∨ y ∈ U

def Cut (G : SimpleGraph α) (c : α) : Prop := ∃ U, Side G c U

def Survives (G : SimpleGraph α) (z : α) : Prop :=
  ∃ c U, Side G c U ∧ c ≠ z ∧ (∃ x, x ≠ z ∧ x ∈ U) ∧ (∃ y, y ≠ z ∧ y ≠ c ∧ y ∉ U)

def Central (G : SimpleGraph α) (r : ℕ) (x : α) : Prop :=
  ∀ y, G.dist x y ≤ r

def Radius (G : SimpleGraph α) (r : ℕ) : Prop :=
  ∀ x, ∃ y, r ≤ G.dist x y

def Tip (G : SimpleGraph α) (r : ℕ) (x y : α) : Prop :=
  G.dist x y = r ∧ ∀ z, z ≠ y → G.dist x z < r

def Critical (G : SimpleGraph α) (r : ℕ) : Prop :=
  ∀ z, ¬ Cut G z → Survives G z → ∃ x, Tip G r x z

def Gate (G : SimpleGraph α) (r : ℕ) (x z : α) : Prop :=
  ¬ Cut G z ∧ ∀ y, Central G r y → G.dist y z = G.dist y x + G.dist x z

def Covers (G : SimpleGraph α) (r : ℕ) : Prop :=
  ∀ x, ∃ z, Gate G r x z

def Segment (G : SimpleGraph α) (x y z : α) : Prop :=
  G.dist x z = G.dist x y + G.dist y z

def CombBound : Prop :=
  ∀ {β : Type u} [Fintype β] {H : SimpleGraph β}, H.Connected →
    ∀ (D : Set β) (f : β → β) (a b : β) (h : ℕ),
      a ∈ D → b ∈ D → (∀ x, Segment H a x b → x ∈ D) →
      (∀ x ∈ D, H.dist x (f x) = h) →
      (∀ x ∈ D, ∀ y ∈ D, x ≠ y →
        ∀ z w, Segment H x z (f x) → Segment H y w (f y) →
          H.dist z w = H.dist x z + H.dist x y + H.dist y w) →
      (H.dist a b + 1)*(h+1) ≤ H.largestInducedTreeSize
def SideMetric : Prop :=
  ∀ {β : Type u} {H : SimpleGraph β}, H.Connected →
    ∀ {c : β} {U : Set β}, Side H c U →
      ∀ {x y : β}, x ∈ U → y ∉ U → Segment H x c y

def Geodesic : Prop :=
  ∀ {β : Type u} {H : SimpleGraph β}, H.Connected →
    ∀ (x y : β) (i : ℕ), i ≤ H.dist x y → ∃ z, H.dist x z = i ∧ Segment H x z y

def Arm (G : SimpleGraph α) (r : ℕ) (x z : α) : Prop :=
  Gate G r x z ∧ (x = z ∨ ∃ U, Side G x U ∧ z ∈ U ∧ ∀ y, Central G r y → y ∉ U)

def AllArms : Prop :=
  ∀ {β : Type u} [Fintype β] {H : SimpleGraph β} {s : ℕ},
    H.Connected → Radius H s → ∀ x, ∃ z, Arm H s x z

def InductionStep : Prop :=
  ∀ {β : Type u} [Fintype β] {H : SimpleGraph β} {s : ℕ},
    H.Connected → Radius H s → H.largestInducedTreeSize < 2*s →
    (∀ {γ : Type u} [Fintype γ], Fintype.card γ < Fintype.card β →
      ∀ (J : SimpleGraph γ), J.Connected → Radius J s → (∃ c, Cut J c) →
        2*s ≤ J.largestInducedTreeSize) → Critical H s

/-- The other side of a separation is also a side. -/
theorem opposite {c : α} {U : Set α} (h : Side G c U) :
    Side G c {y | y ≠ c ∧ y ∉ U} := by
  refine ⟨h.outside,fun h => h.1 rfl,?_,?_⟩
  · obtain ⟨v,hv⟩ := h.inside
    exact ⟨v,fun e => h.except (e ▸ hv),fun hy => hy.2 hv⟩
  · intro x y hx he
    by_cases hy : y = c
    · exact Or.inl hy
    · exact Or.inr ⟨hy,fun hu => hx.2 ((h.closed hu he.symm).resolve_left hx.1)⟩

theorem avoids {c : α} (h : Cut G c) (a : α) :
    ∃ U, Side G c U ∧ a ∉ U := by
  obtain ⟨U,hu⟩ := h
  by_cases ha : a ∈ U
  · exact ⟨_,opposite hu,fun hx => hx.2 ha⟩
  · exact ⟨U,hu,ha⟩

theorem Tip.central {x y : α} (h : Tip G r x y) : Central G r x := by
  intro z
  by_cases he : z = y
  · exact he ▸ h.1.le
  · exact (h.2 z he).le

theorem Tip.unique {x y z : α} (h : Tip G r x y) (k : Tip G r x z) : y = z :=
  by_contra fun hne => (k.2 y hne).ne h.1

/-- The only possible exceptional deletion is a leaf at the sole cut vertex. -/
theorem exception_side {q c : α} (hcut : Cut G c) (hq : ¬ Cut G q)
    (he : ¬ Survives G q) : Side G c {q} := by
  have hc : c ≠ q := fun h => hq (h ▸ hcut)
  obtain ⟨U,hu,hqu⟩ := avoids hcut q
  have hx : ∃ x, x ≠ q ∧ x ∈ U := by
    obtain ⟨x,hx⟩ := hu.inside
    exact ⟨x,fun h => hqu (h ▸ hx),hx⟩
  have hs : {y | y ≠ c ∧ y ∉ U} = {q} := by
    ext y
    exact ⟨fun hy => by_contra fun hn => he ⟨c,U,hu,hc,hx,y,hn,hy⟩,
      fun h => (Set.mem_singleton_iff.mp h).symm ▸
        (show q ≠ c ∧ q ∉ U from ⟨hc.symm,hqu⟩)⟩
  rw [←hs]
  exact opposite hu

theorem no_exception [Fintype α] (sm : SideMetric.{u}) (ge : Geodesic.{u})
    (hg : G.Connected) (hr : Radius G r) (hr' : 2 ≤ r)
    (hk : ∃ c, Cut G c) (hh : Critical G r) (q : α) (hq : ¬ Cut G q) :
    Survives G q := by
  by_contra he
  obtain ⟨c,hcut⟩ := hk
  have hc : q ≠ c := fun h => hq (h.symm ▸ hcut)
  have hs := exception_side hcut hq he
  have hqc : G.Adj q c := by
    obtain ⟨i,hi,hi'⟩ := ge hg q c 1 (hg.pos_dist_of_ne hc)
    have hiq : i ≠ q := by intro e; rw [e,SimpleGraph.dist_self] at hi;omega
    have hic : i = c := (hs.closed (Set.mem_singleton q) (dist_eq_one_iff_adj.mp hi)).resolve_right hiq
    rw [←hic]
    exact dist_eq_one_iff_adj.mp hi
  have hdc : G.dist q c = 1 := dist_eq_one_iff_adj.mpr hqc
  obtain ⟨a,ha⟩ := hr c
  obtain ⟨b,hb,_⟩ := ge hg c a r ha
  obtain ⟨z,hz,hza⟩ := ge hg c a (r-1) (by omega)
  have hqb : q ≠ b := by
    intro h
    rw [←h,SimpleGraph.dist_comm,hdc] at hb
    omega
  have hqz : q ≠ z := by
    intro h
    have hx : G.dist c a = G.dist c z + G.dist z a := by
      exact hza
    have hqa := sm hg hs (Set.mem_singleton q)
      (show a ∉ ({q} : Set α) by intro h; rw [Set.mem_singleton_iff.mp h,SimpleGraph.dist_comm,hdc] at ha;omega)
    unfold Segment at hqa
    rw [←h,SimpleGraph.dist_comm (u := c) (v := q)] at hx
    omega
  have hbc : b ≠ c := fun h => by rw [h,SimpleGraph.dist_self] at hb;omega
  have hzc : z ≠ c := fun h => by rw [h,SimpleGraph.dist_self] at hz;omega
  have hbz : b ≠ z := fun h => by rw [h] at hb; omega
  have hbq := sm hg hs (Set.mem_singleton q) hqb.symm
  have hzq := sm hg hs (Set.mem_singleton q) hqz.symm
  unfold Segment at hbq hzq
  have hall (v : α) (hv : v ≠ q) (hv' : v ≠ c) : ∃ x, Tip G r x v := by
    apply hh
    · intro hvcut
      obtain ⟨U,hu,hqu⟩ := avoids hvcut q
      have hcu : c ∉ U := fun hh =>
        hqu ((hu.closed hh hqc.symm).resolve_left hv.symm)
      obtain ⟨x,hx⟩ := hu.inside
      exact he ⟨v,U,hu,hv,⟨x,fun h => hqu (h ▸ hx),hx⟩,c,hc.symm,hv'.symm,hcu⟩
    · refine ⟨c,{q},hs,hv'.symm,⟨q,hv.symm,rfl⟩,?_⟩
      by_cases h : b = v
      · exact ⟨z,by rw [←h];exact hbz.symm,hzc,hqz.symm⟩
      · exact ⟨b,h,hbc,hqb.symm⟩
  have hx (x v : α) (hv : v ≠ q) (h : Tip G r x v) : x ≠ q ∧ x ≠ b ∧ x ≠ z := by
    have hh := h.central b
    have hl := h.2 q hv.symm
    constructor
    · intro he; rw [he] at hh; omega
    constructor
    · intro he; rw [he,SimpleGraph.dist_comm] at hl; omega
    · intro he; rw [he,SimpleGraph.dist_comm] at hl; omega
  let S : Finset α := univ.filter fun v => v ≠ q ∧ v ≠ c
  let T : Finset α := univ.filter fun v => v ≠ q ∧ v ≠ b ∧ v ≠ z
  have hlt : #T < #S := by
    have hS : S = (univ.erase q).erase c := by
      ext; simp [S,and_comm]
    have hT : T = ((univ.erase q).erase b).erase z := by
      ext; simp [T];tauto
    rw [hS,hT,card_erase_of_mem (by simp [hqz.symm,hbz.symm]),
      card_erase_of_mem (by simp [hqb.symm]),card_erase_of_mem (show c ∈ (univ.erase q : Finset α) by simp [hc.symm])]
    have hmany : 2 ≤ #(univ.erase q) := by
      simpa [hbz] using card_le_card (show ({b,z} : Finset α) ⊆ univ.erase q by
        intro v hv
        simp at hv
        rcases hv with rfl|rfl
        · simp [hqb.symm]
        · simp [hqz.symm])
    omega
  let _ : Nonempty α := ⟨q⟩
  choose! f hf using hall
  apply hlt.not_ge
  apply card_le_card_of_injOn f
  · intro v hv
    obtain ⟨i,j⟩ := (mem_filter.mp hv).2
    exact mem_filter.mpr ⟨mem_univ _,hx _ _ i (hf v i j)⟩
  · intro v hv w hw h
    have hv' := hf v (mem_filter.mp hv).2.1 (mem_filter.mp hv).2.2
    rw [h] at hv'
    exact hv'.unique (hf w (mem_filter.mp hw).2.1 (mem_filter.mp hw).2.2)

/-- A walk leaving a side passes through its point of attachment. -/
theorem sideWalkBound {c : α} {U : Set α} (hg : G.Connected) (hu : Side G c U)
    {x y : α} (p : G.Walk x y) (hx : x ∈ U) (hy : y ∉ U) :
    G.dist x c + G.dist c y ≤ p.length := by
  induction p with
  | nil => exact (hy hx).elim
  | @cons x v y a p ih =>
    rw [Walk.length_cons]
    have ha := dist_eq_one_iff_adj.mpr a
    rcases hu.closed hx a with rfl | hv
    · have hp := dist_le p
      omega
    · have hp := ih hv hy
      have ht : G.dist x c ≤ G.dist x v + G.dist v c := hg.dist_triangle
      omega

theorem sideMetric : SideMetric.{u} := by
  intro β H hg c U hu x y hx hy
  obtain ⟨p,hp⟩ := hg.exists_walk_length_eq_dist x y
  exact le_antisymm hg.dist_triangle ((sideWalkBound hg hu p hx hy).trans hp.le)

theorem armSegmentReverse {x y z : α} (h : Segment G x y z) : Segment G z y x := by
  unfold Segment at *
  rw [dist_comm, h, add_comm, dist_comm (u := y) (v := z), dist_comm (u := x) (v := y)]

/-- Every vertex is on a route to a non-cut vertex as seen from every center.
At a cut vertex choose a side opposite a sufficiently distant vertex.
A farthest vertex on this side cannot itself be a cut vertex. -/
theorem allArms (sm : SideMetric.{u}) : AllArms.{u} := by
  intro β inst H s hg hr x
  by_cases hcut : Cut H x
  · obtain ⟨a,ha⟩ := hr x
    obtain ⟨U,hu,hout⟩ := avoids hcut a
    have away : ∀ y, Central H s y → y ∉ U := by
      intro y hy hyu
      have hseg : H.dist y a = H.dist y x + H.dist x a := sm hg hu hyu hout
      have hpos := hg.pos_dist_of_ne (show y ≠ x from fun e => hu.except (e ▸ hyu))
      have hle := hy a
      omega
    obtain ⟨b,hb⟩ := hu.inside
    obtain ⟨z,hzu,hmax⟩ := Finset.exists_max_image (univ.filter (· ∈ U)) (H.dist x)
      ⟨b, mem_filter.mpr ⟨mem_univ _,hb⟩⟩
    have hz := (mem_filter.mp hzu).2
    refine ⟨z,⟨?_,fun y hy => armSegmentReverse (sm hg hu hz (away y hy))⟩,
      Or.inr ⟨U,hu,hz,away⟩⟩
    intro hcz
    obtain ⟨W,hw,hx⟩ := avoids hcz x
    obtain ⟨w,hw'⟩ := hw.inside
    have hseg : H.dist x w = H.dist x z + H.dist z w :=
      armSegmentReverse (sm hg hw hw' hx)
    have hpos := hg.pos_dist_of_ne (show z ≠ w from fun e => hw.except (e.symm ▸ hw'))
    have hin : w ∈ U := by
      by_contra ho
      have hwz : H.dist z w = H.dist z x + H.dist x w := sm hg hu hz ho
      have hzpos := hg.pos_dist_of_ne (show z ≠ x from fun e => hu.except (e ▸ hz))
      omega
    have hle := hmax w (mem_filter.mpr ⟨mem_univ _,hin⟩)
    omega
  · exact ⟨x,⟨hcut,fun _ _ => by simp⟩,Or.inl rfl⟩



lemma combSegment {a b : α} (p : G.Walk a b) (hp : p.length = G.dist a b)
    {i : ℕ} (hi : i ≤ p.length) :
    G.dist a (p.getVert i) = i ∧ Segment G a (p.getVert i) b := by
  have ht := length_eq_dist_of_subwalk hp (p.isSubwalk_take i)
  rw [p.take_length, inf_eq_left.mpr hi] at ht
  have hd := length_eq_dist_of_subwalk hp (p.isSubwalk_drop i)
  rw [p.drop_length] at hd
  exact ⟨ht.symm, by unfold Segment; omega⟩

theorem geodesic : Geodesic.{u} := by
  intro β H hc a b i hi
  obtain ⟨p, hp⟩ := hc.exists_walk_length_eq_dist a b
  exact ⟨p.getVert i, combSegment p hp (hp.symm ▸ hi)⟩

lemma combDist {a b : α} (p : G.Walk a b) (hp : p.length = G.dist a b)
    {i j : ℕ} (hi : i ≤ p.length) (hj : j ≤ p.length) :
    G.dist (p.getVert i) (p.getVert j) = (i - j) + (j - i) := by
  have aux : ∀ k l : ℕ, k ≤ l → l ≤ p.length →
      G.dist (p.getVert k) (p.getVert l) = l - k := by
    intro k l hkl hl
    have ht := length_eq_dist_of_subwalk hp
      (((p.take l).isSubwalk_drop k).trans (p.isSubwalk_take l))
    rw [Walk.drop_length, p.take_length, inf_eq_left.mpr hl,
      p.take_getVert, inf_eq_right.mpr hkl] at ht
    exact ht.symm
  rcases le_total i j with h | h
  · rw [aux i j h hj]
    omega
  · rw [dist_comm, aux j i h hi]
    omega

lemma combRankTree {ι : Type*} (v : ι → α) (hinj : Function.Injective v)
    (w : ι → ℕ) (o : ι) (ho : w o = 0) (hzero : ∀ i, w i = 0 → i = o)
    (t : Finset ι) (ht : o ∈ t)
    (hp : ∀ i ∈ t, i ≠ o → ∃ j ∈ t, w j < w i ∧ G.Adj (v i) (v j) ∧
      ∀ k, w k ≤ w i → G.Adj (v i) (v k) → k = j) :
    (G.induce (↑(t.image v) : Set α)).IsTree := by
  classical
  induction t using Finset.strongInductionOn with
  | _ t ih =>
    obtain ⟨i, hi, hmax⟩ := t.exists_max_image w ⟨o, ht⟩
    by_cases he : i = o
    · have ht' : t = {o} := by
        ext k
        simp only [mem_singleton]
        constructor
        · intro hk
          apply hzero
          have h := hmax k hk
          rw [he, ho] at h
          omega
        · rintro rfl
          exact ht
      rw [ht', image_singleton, coe_singleton]
      let : Nonempty ↥({v o} : Set α) := ⟨⟨v o, rfl⟩⟩
      exact IsTree.of_subsingleton
    obtain ⟨j, hj, hwj, hij, hu⟩ := hp i hi he
    have hj' : j ∈ t.erase i := mem_erase.mpr ⟨ne_of_apply_ne w hwj.ne, hj⟩
    have hT := ih (t.erase i) (erase_ssubset hi) (mem_erase.mpr ⟨Ne.symm he, ht⟩) (by
      intro k hk hk'
      obtain ⟨l, hl, hlk, hkl, hul⟩ := hp k (mem_of_mem_erase hk) hk'
      have hli := hlk.trans_le (hmax k (mem_of_mem_erase hk))
      exact ⟨l, mem_erase.mpr ⟨ne_of_apply_ne w hli.ne, hl⟩, hlk, hkl, hul⟩)
    have hvm : v i ∉ (t.erase i).image v := by
      intro h
      obtain ⟨k, hk, hki⟩ := mem_image.mp h
      exact (mem_erase.mp hk).1 (hinj hki)
    have hs : t.image v = insert (v i) ((t.erase i).image v) := by
      rw [← image_insert, insert_erase hi]
    rw [hs]
    apply hT.induce_insert_of_unique_adj hvm (mem_image_of_mem v hj') hij
    intro z hz haz
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hz
    exact congrArg v (hu k (hmax k (mem_of_mem_erase hk)) haz)

lemma combSize [Fintype α] {s h : ℕ} (v : Fin (s+1) × Fin (h+1) → α)
    (hd : ∀ i j k l, G.dist (v (i,j)) (v (k,l)) =
      if i = k then (j.val - l.val) + (l.val - j.val)
      else j.val + ((i.val - k.val) + (k.val - i.val)) + l.val) :
    (s+1)*(h+1) ≤ G.largestInducedTreeSize := by
  classical
  have hinj : Function.Injective v := by
    rintro ⟨i,j⟩ ⟨k,l⟩ he
    have hdist := hd i j k l
    rw [he, dist_self] at hdist
    split at hdist
    · exact Prod.ext (by dsimp; omega) (by dsimp; omega)
    · omega
  let w : Fin (s+1) × Fin (h+1) → ℕ := fun x => x.1.val + x.2.val
  let o : Fin (s+1) × Fin (h+1) := (0,0)
  have hz : ∀ x, w x = 0 → x = o := by
    rintro ⟨i,j⟩ he
    dsimp [w] at he
    exact Prod.ext (Fin.ext (show i.val = 0 by omega)) (Fin.ext (show j.val = 0 by omega))
  have htree : (G.induce (↑(univ.image v) : Set α)).IsTree := by
    apply combRankTree v hinj w o rfl hz univ (mem_univ o)
    rintro ⟨i,j⟩ _ hne
    have hw : 0 < i.val + j.val := Nat.pos_of_ne_zero (fun he => hne (hz _ he))
    by_cases hj : j.val = 0
    · let p : Fin (s+1) := ⟨i.val - 1, by omega⟩
      have hp : p.val = i.val - 1 := rfl
      refine ⟨(p,j), mem_univ _, by dsimp [w]; omega, ?_, ?_⟩
      · rw [← dist_eq_one_iff_adj, hd, if_neg (show i ≠ p by omega)]
        omega
      · rintro ⟨k,l⟩ hw' hadj
        dsimp [w] at hw'
        rw [← dist_eq_one_iff_adj, hd] at hadj
        split at hadj
        · omega
        · exact Prod.ext (by dsimp; omega) (by dsimp; omega)
    · let p : Fin (h+1) := ⟨j.val - 1, by omega⟩
      have hp : p.val = j.val - 1 := rfl
      refine ⟨(i,p), mem_univ _, by dsimp [w]; omega, ?_, ?_⟩
      · rw [← dist_eq_one_iff_adj, hd, if_pos rfl]
        omega
      · rintro ⟨k,l⟩ hw' hadj
        dsimp [w] at hw'
        rw [← dist_eq_one_iff_adj, hd] at hadj
        split at hadj
        · exact Prod.ext (by dsimp; omega) (by dsimp; omega)
        · omega
  have hs := card_le_largestInducedTreeSize htree
  rw [card_image_of_injective _ hinj, card_univ, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_fin] at hs
  exact hs

theorem combBound : CombBound.{u} := by
  intro β inst H hc D f a b h _ _ hD hf hx
  obtain ⟨p, hp⟩ := hc.exists_walk_length_eq_dist a b
  let x : Fin (H.dist a b + 1) → β := fun i => p.getVert i.val
  have hlen (i : Fin (H.dist a b + 1)) : i.val ≤ p.length := by omega
  have hxD (i) : x i ∈ D := hD _ (combSegment p hp (hlen i)).2
  choose q hq using fun i => hc.exists_walk_length_eq_dist (x i) (f (x i))
  have hh (i) : (q i).length = h := (hq i).trans (hf _ (hxD i))
  let v : Fin (H.dist a b + 1) × Fin (h+1) → β := fun t => (q t.1).getVert t.2.val
  apply combSize v
  intro i j k l
  have hj : j.val ≤ (q i).length := by rw [hh]; omega
  have hl : l.val ≤ (q k).length := by rw [hh]; omega
  split
  · rename_i e
    subst k
    exact combDist (q i) (hq i) hj hl
  · rename_i ne
    have he : x i ≠ x k := by
      intro he
      have hd : H.dist (x i) (x k) = _ := combDist p hp (hlen i) (hlen k)
      rw [he, dist_self] at hd
      omega
    obtain ⟨hji, hseg⟩ := combSegment (q i) (hq i) hj
    obtain ⟨hlk, hseg'⟩ := combSegment (q k) (hq k) hl
    have heq := hx (x i) (hxD i) (x k) (hxD k) he _ _ hseg hseg'
    have hd : H.dist (x i) (x k) = _ := combDist p hp (hlen i) (hlen k)
    rw [hji, hlk, hd] at heq
    exact heq


/-- An induced tree of an induced subgraph is still induced in the original graph. -/
theorem treeSize_induce_le [Fintype α] (G : SimpleGraph α) (S : Set α) [Fintype S] :
    (G.induce S).largestInducedTreeSize ≤ G.largestInducedTreeSize := by
  unfold largestInducedTreeSize
  apply csSup_le'
  rintro n ⟨t, rfl, ht⟩
  let e : S ↪ α := ⟨Subtype.val, Subtype.val_injective⟩
  let u := t.map e
  let f : ↥(t : Set S) → ↥(u : Set α) := fun x =>
    ⟨e x.val, Finset.mem_map.mpr ⟨x.val, x.property, rfl⟩⟩
  have hf : Function.Bijective f := by
    constructor
    · intro x y heq
      have h := congrArg (fun w : ↥(u : Set α) => w.val) heq
      exact Subtype.ext (e.injective h)
    · intro y
      obtain ⟨x, hx, heq⟩ := Finset.mem_map.mp y.property
      exact ⟨⟨x, hx⟩, Subtype.ext heq⟩
  let i : (G.induce S).induce (t : Set S) ≃g G.induce (u : Set α) :=
    { toEquiv := Equiv.ofBijective f hf
      map_rel_iff' := by intro x y; exact Iff.rfl }
  have hu := SimpleGraph.card_le_largestInducedTreeSize (i.isTree_iff.mp ht)
  rw [show u.card = t.card from Finset.card_map e] at hu
  exact hu

theorem erase_preserves_cut {z : α} (hz : Survives G z) :
    ∃ c, Cut (G.induce ({z} : Set α)ᶜ) c := by
  obtain ⟨c, U, hU, hcz, ⟨x, hxz, hx⟩, ⟨y, hyz, hyc, hy⟩⟩ := hz
  refine ⟨⟨c, hcz⟩, {v | v.val ∈ U}, ⟨⟨x, hxz⟩, hx⟩, hU.except,
    ⟨⟨y, hyz⟩, fun h => hyc (congrArg Subtype.val h), hy⟩, ?_⟩
  intro a b ha hab
  exact (hU.closed (x := a.val) (y := b.val) ha hab).imp (fun h => Subtype.ext h) id

theorem erase_connected {z : α} (hz : ¬ Cut G z) (hne : Nonempty ↥({z} : Set α)ᶜ) :
    (G.induce ({z} : Set α)ᶜ).Connected := by
  let S := ({z} : Set α)ᶜ
  let J := G.induce S
  refine {preconnected := ?_, nonempty := hne}
  intro a b
  by_contra hab
  apply hz
  let U : Set α := {v | ∃ hv : v ∈ S, J.Reachable a ⟨v, hv⟩}
  refine ⟨U, ⟨a.val, a.property, .rfl⟩, ?_, ⟨b.val, b.property, ?_⟩, ?_⟩
  · rintro ⟨h, -⟩
    exact h rfl
  · rintro ⟨_, h⟩
    exact hab h
  · rintro x y ⟨hx, h⟩ hxy
    by_cases hy : y = z
    · exact .inl hy
    · have hadj : J.Adj ⟨x, hx⟩ ⟨y, hy⟩ := hxy
      exact .inr ⟨hy, h.trans hadj.reachable⟩

theorem inductionStep (ge : Geodesic.{u}) : InductionStep.{u} := by
  intro β _ H s hH hrad hlt ih z hz hs
  let S := ({z} : Set β)ᶜ
  let J := H.induce S
  obtain ⟨c, hc⟩ := erase_preserves_cut hs
  have hJ : J.Connected := erase_connected hz ⟨c⟩
  have hsmall : Fintype.card S < Fintype.card β :=
    Fintype.card_subtype_lt (x := z) (p := fun v => v ∈ S) (fun h => h rfl)
  have hnr : ¬ Radius J s := by
    intro h
    exact (not_le_of_gt hlt) ((ih hsmall J hJ h ⟨c, hc⟩).trans (treeSize_induce_le H S))
  unfold Radius at hnr
  push Not at hnr
  obtain ⟨x, hx⟩ := hnr
  have hnear : ∀ y, y ≠ z → H.dist x.val y < s := by
    intro y hy
    let f : J →g H := ⟨Subtype.val, fun h => h⟩
    obtain ⟨p, hp⟩ := hJ.exists_walk_length_eq_dist x ⟨y, hy⟩
    have hle := SimpleGraph.dist_le (p.map f)
    rw [SimpleGraph.Walk.length_map, hp] at hle
    exact lt_of_le_of_lt hle (hx ⟨y, hy⟩)
  refine ⟨x.val, ?_, hnear⟩
  obtain ⟨y, hy⟩ := hrad x.val
  obtain ⟨w, hw, -⟩ := ge hH x.val y s hy
  have hwz : w = z := by
    by_contra h
    exact (hnear w h).ne hw
  exact hwz ▸ hw


section centers

variable {f : α → α}

theorem gate_injective (hg : G.Connected) (hf : ∀ x, Arm G r x (f x))
    {x y : α} (hx : Central G r x) (hy : Central G r y) (he : f x = f y) : x = y := by
  have h := (hf x).1.2 y hy
  have k := (hf y).1.2 x hx
  rw [he] at h
  by_contra hn
  have := hg.pos_dist_of_ne hn
  omega

/-- Matching: send a non-cut vertex to the end of its unique-farthest
center's arm. The map is injective, hence onto on this finite set. -/
theorem match_arms [Fintype α] (hg : G.Connected) (hf : ∀ x, Arm G r x (f x))
    (ht : ∀ z, ¬ Cut G z → ∃ x, Tip G r x z) (y : α) :
    ∃ c, Central G r c ∧ f c = f y := by
  let S := {z : α | ¬ Cut G z}
  choose g h using fun z : S => ht z z.property
  let F : S → S := fun z => ⟨f (g z),(hf _).1.1⟩
  have hi : Function.Injective F := by
    intro z w he
    have he' := gate_injective hg hf (h z).central (h w).central (congrArg Subtype.val he)
    have hz := h z
    rw [he'] at hz
    exact Subtype.ext (hz.unique (h w))
  obtain ⟨z,hz⟩ := Finite.surjective_of_injective hi ⟨f y,(hf y).1.1⟩
  exact ⟨g z,(h z).central,congrArg Subtype.val hz⟩

/-- A point on a geodesic between centers must be its matched center. -/
theorem convex_centers (hg : G.Connected) (hf : ∀ x, Arm G r x (f x))
    (hm : ∀ y, ∃ c, Central G r c ∧ f c = f y) {a b y : α}
    (ha : Central G r a) (hb : Central G r b) (hy : Segment G a y b) :
    Central G r y := by
  obtain ⟨c,hc,he⟩ := hm y
  have eqn (t : α) (ht : Central G r t) : G.dist t y = G.dist t c + G.dist c y := by
    have ht' := (hf y).1.2 t ht
    have hc' := (hf c).1.2 t ht
    have h := (hf y).1.2 c hc
    rw [he] at hc'
    omega
  have h1 := eqn a ha
  have h2 := eqn b hb
  rw [SimpleGraph.dist_comm (u := b) (v := y),SimpleGraph.dist_comm (u := b) (v := c)] at h2
  have h3 : G.dist a b ≤ G.dist a c + G.dist c b := hg.dist_triangle
  unfold Segment at hy
  have hey : c = y := by
    by_contra hn
    have := hg.pos_dist_of_ne hn
    omega
  exact hey ▸ hc

theorem adjacent_height (hg : G.Connected) (hf : ∀ x, Arm G r x (f x))
    (ht : ∀ z, ¬ Cut G z → ∃ x, Tip G r x z) {x y : α}
    (hx : Central G r x) (hy : Central G r y) (hd : G.dist x y = 1) :
    G.dist y (f y) ≤ G.dist x (f x) := by
  have hne : f y ≠ f x := by
    intro he
    have he' := gate_injective hg hf hy hx he
    rw [he',SimpleGraph.dist_self] at hd
    omega
  obtain ⟨a,ha⟩ := ht (f x) (hf x).1.1
  have h1 := ha.1
  have h2 := ha.2 (f y) hne
  have h3 := (hf x).1.2 a ha.central
  have h4 := (hf y).1.2 a ha.central
  have h5 : G.dist a x ≤ G.dist a y + G.dist y x := hg.dist_triangle
  rw [SimpleGraph.dist_comm (u := y) (v := x)] at h5
  omega

theorem uniform_height (ge : Geodesic.{u}) (hg : G.Connected)
    (hf : ∀ x, Arm G r x (f x)) (ht : ∀ z, ¬ Cut G z → ∃ x, Tip G r x z)
    (hm : ∀ y, ∃ c, Central G r c ∧ f c = f y) {x y : α}
    (hx : Central G r x) (hy : Central G r y) : G.dist x (f x) = G.dist y (f y) := by
  by_cases h : x = y
  · rw [h]
  obtain ⟨z,hz,hseg⟩ := ge hg x y 1 (hg.pos_dist_of_ne h)
  have hzc := convex_centers hg hf hm hx hy hseg
  have hzx : G.dist z x = 1 := SimpleGraph.dist_comm.trans hz
  exact (le_antisymm (adjacent_height hg hf ht hzc hx hzx)
    (adjacent_height hg hf ht hx hzc hz)).trans (uniform_height ge hg hf ht hm hzc hy)
termination_by G.dist x y
decreasing_by unfold Segment at hseg;omega


theorem gate_along (hg : G.Connected)
    {x z y : α} (h : Arm G r x (f x)) (hy : Central G r y)
    (hz : Segment G x z (f x)) : G.dist y z = G.dist y x + G.dist x z := by
  have h1 := h.1.2 y hy
  have h2 : G.dist y (f x) ≤ G.dist y z + G.dist z (f x) := hg.dist_triangle
  have h3 : G.dist y z ≤ G.dist y x + G.dist x z := hg.dist_triangle
  unfold Segment at hz
  omega

theorem cross_dist (sm : SideMetric.{u}) (hg : G.Connected) (hf : ∀ x, Arm G r x (f x))
    {x y z w : α} (hx : Central G r x) (hy : Central G r y) (hne : x ≠ y)
    (hz : Segment G x z (f x)) (hw : Segment G y w (f y)) :
    G.dist z w = G.dist x z + G.dist x y + G.dist y w := by
  have h1 := gate_along hg (hf y) hx hw
  by_cases he : z = x
  · rw [he,SimpleGraph.dist_self,zero_add,h1]
  have hd := hg.pos_dist_of_ne (Ne.symm he)
  rcases (hf x).2 with heq|⟨U,hu,hfx,haway⟩
  · unfold Segment at hz
    rw [←heq,SimpleGraph.dist_self] at hz
    omega
  have hzu : z ∈ U := by
    by_contra hn
    have h := sm hg hu hfx hn
    unfold Segment at hz h
    rw [SimpleGraph.dist_comm (u := f x) (v := z),
      SimpleGraph.dist_comm (u := f x) (v := x)] at h
    omega
  have hwu : w ∉ U := by
    intro hw'
    have h := sm hg hu hw' (haway y hy)
    unfold Segment at h
    rw [SimpleGraph.dist_comm (u := w) (v := y),
      SimpleGraph.dist_comm (u := w) (v := x)] at h
    have := hg.pos_dist_of_ne hne
    omega
  have h := sm hg hu hzu hwu
  unfold Segment at h
  rw [SimpleGraph.dist_comm (u := z) (v := x)] at h
  omega


theorem long_spine (hg : G.Connected) (sm : SideMetric.{u})
    (hf : ∀ x, Arm G r x (f x)) (ht : ∀ z, ¬ Cut G z → ∃ x, Tip G r x z)
    (hm : ∀ y, ∃ c, Central G r c ∧ f c = f y) (hk : ∃ c, Cut G c) :
    ∃ a b, Central G r a ∧ Central G r b ∧ 1 ≤ G.dist a b ∧
      1 ≤ G.dist a (f a) ∧ r = G.dist a b + G.dist a (f a) := by
  obtain ⟨x,hx⟩ := hk
  obtain ⟨a,ha,he⟩ := hm x
  have hpos : 1 ≤ G.dist a (f a) := by
    have hne : x ≠ f x := fun h => (hf x).1.1 (h ▸ hx)
    have hp := hg.pos_dist_of_ne hne
    rw [he,(hf x).1.2 a ha]
    omega
  obtain ⟨b,hb⟩ := ht (f a) (hf a).1.1
  have heq : r = G.dist a b + G.dist a (f a) := by
    rw [←hb.1,(hf a).1.2 b hb.central,SimpleGraph.dist_comm (u := b) (v := a)]
  refine ⟨a,b,ha,hb.central,hg.pos_dist_of_ne ?_,hpos,heq⟩
  intro h
  rw [←h,SimpleGraph.dist_self,zero_add] at heq
  rcases (hf a).2 with ha'|⟨U,hu,hfa,_⟩
  · rw [←ha',SimpleGraph.dist_self] at hpos
    omega
  obtain ⟨y,hne,hy⟩ := hu.outside
  have hne' : f y ≠ f a := by
    intro he'
    have h1 := (hf y).1.2 a ha
    rw [he'] at h1
    have h2 := sm hg hu hfa hy
    unfold Segment at h2
    rw [SimpleGraph.dist_comm (u := f a) (v := y),
      SimpleGraph.dist_comm (u := f a) (v := a)] at h2
    have := hg.pos_dist_of_ne hne.symm
    omega
  obtain ⟨c,hc⟩ := ht (f y) (hf y).1.1
  have hx' : c ≠ a := by
    intro he'
    rw [he',h] at hc
    exact hne' (hc.unique hb)
  have h1 := (hf a).1.2 c hc.central
  have h2 := hc.central (f a)
  have := hg.pos_dist_of_ne hx'
  omega

theorem critical_bound [Fintype α] (hg : G.Connected) (sm : SideMetric.{u})
    (ge : Geodesic.{u}) (cb : CombBound.{u}) (hf : ∀ x, Arm G r x (f x))
    (ht : ∀ z, ¬ Cut G z → ∃ x, Tip G r x z) (hk : ∃ c, Cut G c) :
    2*r ≤ G.largestInducedTreeSize := by
  have hm := match_arms hg hf ht
  obtain ⟨a,b,ha,hb,hs,hh,heq⟩ := long_spine hg sm hf ht hm hk
  have lower := cb hg {x | Central G r x} f a b (G.dist a (f a)) ha hb
    (fun _ => convex_centers hg hf hm ha hb)
    (fun _ hx => uniform_height ge hg hf ht hm hx ha)
    (fun _ hx _ hy hn _ _ => cross_dist sm hg hf hx hy hn)
  apply le_trans _ lower
  rw [heq]
  obtain ⟨s,hs'⟩ := Nat.exists_eq_add_of_le hs
  obtain ⟨t,ht'⟩ := Nat.exists_eq_add_of_le hh
  rw [hs',ht']
  nlinarith [Nat.zero_le (s*t)]

end centers


/-- A single geodesic is a comb of height zero. -/
theorem path_bound [Fintype α] (hg : G.Connected) (a b : α) :
    G.dist a b + 1 ≤ G.largestInducedTreeSize := by
  suffices h : (G.dist a b + 1)*(0+1) ≤ G.largestInducedTreeSize by simpa using h
  refine combBound hg Set.univ id a b 0 trivial trivial (fun _ _ => trivial)
    (fun _ _ => SimpleGraph.dist_self) ?_
  intro x _ y _ _ z w hz hw
  have he : ∀ v t : α, Segment G v t (id v) → v = t := by
    intro v t h
    unfold Segment at h
    rw [id_eq,SimpleGraph.dist_self] at h
    exact hg.dist_eq_zero_iff.mp (by omega)
  rw [←he x z hz,←he y w hw,SimpleGraph.dist_self,SimpleGraph.dist_self,zero_add,add_zero]

/-- Gebendorfer's stronger bound, by induction under vertex deletion. -/
theorem cut_bound (r n : ℕ) :
    ∀ {β : Type u} [Fintype β], Fintype.card β = n →
    ∀ (H : SimpleGraph β), H.Connected → Radius H r → (∃ c, Cut H c) →
      2*r ≤ H.largestInducedTreeSize := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro β inst hn H hg hr hk
    by_contra! hsmall
    have hr' : 2 ≤ r := by
      obtain ⟨c,_⟩ := hk
      obtain ⟨a,ha⟩ := hr c
      have := path_bound hg c a
      omega
    have hc : Critical H r := by
      apply inductionStep geodesic hg hr hsmall
      intro γ i hlt
      exact ih (Fintype.card γ) (by omega) rfl
    have ht (z : β) (hz : ¬ Cut H z) : ∃ x, Tip H r x z :=
      hc z hz (no_exception sideMetric geodesic hg hr hr' hk hc z hz)
    choose f hf using allArms sideMetric hg hr
    exact hsmall.not_ge (critical_bound hg sideMetric geodesic combBound hf ht hk)

theorem has_radius [Fintype α] (hg : G.Connected) : Radius G G.radius.toNat := by
  intro x
  obtain ⟨y,hy⟩ := G.exists_edist_eq_eccent_of_finite x
  exact ⟨y, ENat.toNat_le_toNat (G.radius_le_eccent.trans hy.ge)
    (edist_ne_top_iff_reachable.mpr (hg x y))⟩

theorem wow84 [Fintype α] [DecidableEq α] [Nontrivial α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected) (hδ : 0 < G.minDegree) :
    2 * (G.radius.toNat : ℝ) / (G.minDegree : ℝ) ≤ (largestInducedTreeSize G : ℝ) := by
  rw [div_le_iff₀ (by exact_mod_cast hδ : (0 : ℝ) < G.minDegree)]
  suffices hh : 2 * G.radius.toNat ≤ G.largestInducedTreeSize * G.minDegree by exact_mod_cast hh
  have hr := has_radius h
  obtain ⟨q,hq⟩ := G.exists_minimal_degree_vertex
  obtain ⟨a,ha⟩ := hr q
  have hb := path_bound h q a
  by_cases hd : 2 ≤ G.minDegree
  · rw [mul_comm]
    exact Nat.mul_le_mul (by omega) hd
  have heq : G.minDegree = 1 := by omega
  rw [heq,mul_one]
  obtain ⟨c,hc,hc'⟩ := degree_eq_one_iff_existsUnique_adj.mp (hq.symm.trans heq)
  by_cases hl : G.radius.toNat ≤ 1
  · omega
  apply cut_bound _ _ rfl G h hr
  refine ⟨c,{q},⟨q,rfl⟩,hc.ne.symm,⟨a,?_,?_⟩,?_⟩
  · intro he
    rw [he,dist_eq_one_iff_adj.mpr hc] at ha
    omega
  · intro he
    rw [Set.mem_singleton_iff.mp he,SimpleGraph.dist_self] at ha
    omega
  · intro x y hx hxy
    rw [Set.mem_singleton_iff.mp hx] at hxy
    exact Or.inl (hc' y hxy)

end
end OpenProblemsAttempt

open WrittenOnTheWallII
open WrittenOnTheWallII.GraphConjecture84
open SimpleGraph
variable {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]

namespace OpenProblemsAttempt

theorem solution (G : SimpleGraph α) [DecidableRel G.Adj]
    (h : G.Connected) (hδ : 0 < G.minDegree) : 2 * (G.radius.toNat : ℝ) / (G.minDegree : ℝ) ≤ (largestInducedTreeSize G : ℝ) := by
  exact wow84 G h hδ

end OpenProblemsAttempt
