import FormalConjectures.ErdosProblems.«602»

/-!
# Property B for almost disjoint families

A recent previous proof is credited to Cameron-Lyons and Claude Opus 5.5
in https://github.com/lefttosolve2/open-math-agents/pull/43816.
The argument here was developed independently.

Build a partial coloring in countably many steps, keeping reservations
for each color. When a newly assigned point x creates a demand for the
other color, choose a witness edge through x. It meets every other
edge through x at a second point. If this second point has to retain
a conflicting reservation, use its witness edge to find a third point,
continuing in strictly later levels of the reservation process.

Each missing color in an edge that has been touched has either a finite
protected set of reserved points or infinitely many reserved points.
Schedule both kinds of tasks fairly, so at the limit every touched edge
is split. A maximal partial coloring then splits all edges.
-/

open Erdos602 Set
namespace OpenProblemsAttempt

set_option maxHeartbeats 1200000

universe u v
variable {α : Type u} {I : Type v} {A : I → Set α}

private def Hit602 (U V : Set α) : Prop := ∃ x ∈ U, x ∈ V

private structure Hyp602 (A : I → Set α) : Prop where
  ct : ∀ i, (A i).Countable
  non : ∀ i, (A i).Nonempty
  fin : ∀ i j, i ≠ j → (A i ∩ A j).Finite
  more : ∀ i j, ∀ x ∈ A i, x ∈ A j → ∃ y ∈ A i, y ∈ A j ∧ y ≠ x

private structure Partial602 (A : I → Set α) (P : Bool → Set α) : Prop where
  diff : ∀ c x, x ∈ P c → x ∉ P (!c)
  inside : ∀ c x, x ∈ P c → ∃ i, x ∈ A i
  split : ∀ c i, Hit602 (A i) (P c) → Hit602 (A i) (P (!c))

private def Piece602 (A : I → Set α) : Prop :=
  ∃ P : Bool → Set α, Partial602 A P ∧ ∃ c, (P c).Nonempty

private structure Frame602 (α : Type u) where
  n : ℕ
  P : Bool → Set α
  R : Bool → ℕ → Set α

private def Frame602.pool (s : Frame602 α) (c : Bool) := s.R c s.n

private structure Legal602 (A : I → Set α) (s : Frame602 α) : Prop where
  diff : ∀ c x, x ∈ s.P c → x ∉ s.P (!c)
  inside : ∀ c x, x ∈ s.P c → ∃ i, x ∈ A i
  unused : ∀ c b x, x ∈ s.pool c → x ∉ s.P b
  separate : ∀ c x, x ∈ s.pool c → x ∉ s.pool (!c)
  mono : ∀ c, Monotone (s.R c)
  zero : ∀ c, s.R c 0 = ∅
  last : ∀ c k, s.R c k ⊆ s.pool c
  cover : ∀ c, ∃ T : Set I, T.Finite ∧ ∀ x ∈ s.pool c,
    ∃ i ∈ T, x ∈ A i ∧ ∃ b, Hit602 (A i) (s.P b)
  safe : ∀ c i, Hit602 (A i) (s.P (!c)) → ¬Hit602 (A i) (s.P c) →
    Hit602 (A i) (s.pool c)

private structure Step602 (A : I → Set α) (s t : Frame602 α) : Prop where
  time : s.n ≤ t.n
  grow : ∀ c, s.P c ⊆ t.P c
  shrink : ∀ c k, k ≤ s.n → t.R c k ⊆ s.R c k
  alive : ∀ c i, (A i ∩ s.pool c).Infinite → (A i ∩ t.pool c).Infinite
  keep : ∀ c i, Hit602 (A i) (s.P (!c)) → ¬Hit602 (A i) (t.P c) →
    (A i ∩ s.pool c).Finite →
    (A i ∩ t.pool c).Finite ∧ ∀ k, Hit602 (A i) (s.R c k) → Hit602 (A i) (t.R c k)

private def Extend602 (A : I → Set α) : Prop :=
  ∀ s : Frame602 α, Legal602 A s → ∀ x, (∃ i, x ∈ A i) → (∀ c, x ∉ s.P c) →
    ∀ c, x ∉ s.pool (!c) → ∃ t, Legal602 A t ∧ Step602 A s t ∧ x ∈ t.P c

/- ## Intersection hypotheses -/

private theorem buildHyp602
    (hc : ∀ i, (A i).Countable ∧ (A i).Infinite)
    (hf : ∀ i j, i ≠ j → (A i ∩ A j).Finite)
    (hn : ∀ i j, i ≠ j → Set.ncard (A i ∩ A j) ≠ 1) : Hyp602 A where
  ct i := (hc i).1
  non i := (hc i).2.nonempty
  fin := hf
  more := by
    intro i j x hxi hxj
    by_contra no
    have he : A i ∩ A j = {x} := by
      ext y
      constructor
      · rintro ⟨hyi,hyj⟩
        exact mem_singleton_iff.mpr (by_contra fun ne ↦ no ⟨y,hyi,hyj,ne⟩)
      · rintro rfl
        exact ⟨hxi,hxj⟩
    by_cases hij : i = j
    · subst j
      rw [inter_self] at he
      exact (hc i).2 (by rw [he]; exact finite_singleton x)
    · exact hn i j hij (by rw [he,ncard_singleton])

/- ## Processing reservations by increasing level -/

private theorem prune602 (R : ℕ → Set α) (n : ℕ) (rm : Monotone R) (rz : R 0 = ∅)
    (old : Set α) (Y D U : Set I) (uf : U.Finite)
    (tf : ∀ j ∈ U ∪ D, (A j ∩ R n).Finite)
    (init : ∀ i ∈ Y, ∃ y ∈ A i, y ∉ old ∧ ∃ j ∈ U, y ∈ A j)
    (cross : ∀ i ∈ Y, ∀ j ∈ D, ∀ y ∈ A i, y ∈ A j →
      ∃ z ∈ A i, z ∈ A j ∧ z ≠ y ∧ z ∉ old) :
    ∃ (B : Set α) (T : Set I), B.Finite ∧ T.Finite ∧ U ⊆ T ∧ T ⊆ U ∪ D ∧
      (∀ i ∈ D, ∀ k, Hit602 (A i) (R k) → Hit602 (A i) (R k \ B)) ∧
      (∀ i ∈ Y, ∃ y ∈ A i, y ∉ old ∧ y ∉ R n \ B ∧ ∃ j ∈ T, y ∈ A j) := by
  classical
  induction n with
  | zero =>
    refine ⟨∅, U, finite_empty, uf, Subset.rfl, subset_union_left, ?_, ?_⟩
    · intro i hi k hk
      simpa only [sdiff_empty] using hk
    · intro i hi
      obtain ⟨y, hy, hy', hj⟩ := init i hi
      exact ⟨y, hy, hy', by simp [rz], hj⟩
  | succ n ih =>
    obtain ⟨B, T, bf, ht, ut, tu, save, good⟩ := ih (fun j hj ↦
      (tf j hj).subset (inter_subset_inter_right _ (rm (Nat.le_succ n))))
    -- Only finitely many points of this level lie on the current witnesses.
    let V := (⋃ j ∈ T, A j ∩ R (n+1)) \ R n
    have vf : V.Finite := (ht.biUnion (fun j hj ↦ tf j (tu hj))).sdiff
    let P : Set α → Prop := fun E ↦
      ∀ i ∈ D, ∀ k, Hit602 (A i) (R k) → Hit602 (A i) (R k \ E)
    let L := {E : Set α | B ⊆ E ∧ E ⊆ B ∪ V ∧ P E}
    have lf : L.Finite :=
      (bf.union vf).powerset.subset (fun _ hE ↦ hE.2.1)
    obtain ⟨E, ⟨be, ev, safe⟩, hmax⟩ := lf.exists_maximal
      ⟨B, Subset.rfl, subset_union_left, save⟩
    -- Every point retained at the new level is indispensable for some prefix.
    have witness : ∀ y : ↥(V \ E), ∃ j ∈ D, y.val ∈ A j ∧
        ∀ z ∈ A j, z ≠ y.val → z ∉ R (n+1) \ E := by
      intro y
      have yn : y.val ∉ R n := y.prop.1.2
      have hbad : ¬P (insert y.val E) := by
        intro hp
        have hi : insert y.val E ∈ L :=
          ⟨be.trans (subset_insert ..), insert_subset (Or.inr y.prop.1) ev, hp⟩
        exact y.prop.2 (hmax hi (subset_insert ..) (mem_insert ..))
      unfold P at hbad
      push Not at hbad
      obtain ⟨j, hj, k, hk, hn⟩ := hbad
      obtain ⟨a, ha, hak, hae⟩ := safe j hj k hk
      have ay : a = y.val := by
        by_contra hne
        exact hn ⟨a, ha, hak, by simpa [hne] using hae⟩
      subst a
      have nk : n + 1 ≤ k := by
        by_contra! hlt
        exact yn (rm (Nat.le_of_lt_succ hlt) hak)
      refine ⟨j, hj, ha, ?_⟩
      rintro z hz hne ⟨hzk, hze⟩
      exact hn ⟨z, hz, rm nk hzk, by simpa [hne] using hze⟩
    choose w hw using witness
    have : Finite ↥(V \ E) := vf.sdiff.to_subtype
    refine ⟨E, T ∪ range w, (bf.union vf).subset ev, ht.union (finite_range w),
      ut.trans subset_union_left, ?_, safe, ?_⟩
    · rintro j (hj | ⟨y, rfl⟩)
      · exact tu hj
      · exact Or.inr (hw y).1
    · intro i hi
      obtain ⟨y, hy, hny, hr, j, hj, hyj⟩ := good i hi
      by_cases hy' : y ∈ R (n+1) \ E
      · have yv : y ∈ V := ⟨mem_biUnion hj ⟨hyj, hy'.1⟩,
          fun he ↦ hr ⟨he, fun hb ↦ hy'.2 (be hb)⟩⟩
        let q : ↥(V \ E) := ⟨y, yv, hy'.2⟩
        obtain ⟨hwd, hyw, hlast⟩ := hw q
        obtain ⟨z, hz, hzw, hne, hzo⟩ := cross i hi (w q) hwd y hy hyw
        exact ⟨z, hz, hzo, hlast z hzw hne, w q, Or.inr (mem_range_self q), hzw⟩
      · exact ⟨y, hy, hny, hy', j, Or.inl hj, hyj⟩

/- ## The finite support of each reservation set -/

private def span602 (A : I → Set α) (T : Set I) : Set α :=
  {y | ∃ j ∈ T, y ∈ A j}

private theorem cut602 (h : Hyp602 A) {T : Set I} (tf : T.Finite) {i : I}
    (hnt : i ∉ T) : (A i ∩ span602 A T).Finite := by
  have he := tf.biUnion (fun j hj ↦ h.fin i j (by rintro rfl; contradiction))
  apply he.subset
  rintro y ⟨hy,j,hj,hyj⟩
  exact mem_biUnion hj ⟨hy,hyj⟩

private theorem freeFinite602 (h : Hyp602 A) {s : Frame602 α} (g : Legal602 A s)
    (c : Bool) {i : I} (hi : ∀ b, ¬Hit602 (A i) (s.P b)) :
    (A i ∩ s.pool c).Finite := by
  obtain ⟨T, tf, ht⟩ := g.cover c
  let U := {j ∈ T | ∃ b, Hit602 (A j) (s.P b)}
  have hni : i ∉ U := by
    rintro ⟨hj, b, hb⟩
    exact hi b hb
  apply (cut602 h (tf.subset (show U ⊆ T from fun _ hu ↦ hu.1)) hni).subset
  rintro y ⟨hy,hr⟩
  obtain ⟨j,hj,hyj,hb⟩ := ht y hr
  exact ⟨hy,j,⟨hj,hb⟩,hyj⟩

private def extra602 (A : I → Set α) (s : Frame602 α) (c : Bool) (x : α)
    (B : Set α) (T : Set I) : Set α :=
  {y | (∀ b, y ∉ s.P b) ∧ y ≠ x ∧ y ∉ s.pool c \ B ∧ y ∈ span602 A T}

private structure Choice602 (A : I → Set α) (s : Frame602 α) (c : Bool) (x : α)
    (B : Set α) (T : Set I) : Prop where
  bf : B.Finite
  tf : T.Finite
  touch : ∀ j ∈ T, ¬Hit602 (A j) (s.P c) ∧ (x ∈ A j ∨ Hit602 (A j) (s.P (!c)))
  save : ∀ i, Hit602 (A i) (s.P (!c)) → ¬Hit602 (A i) (s.P c) → x ∉ A i →
    (A i ∩ s.pool c).Finite → ∀ k, Hit602 (A i) (s.R c k) →
      Hit602 (A i) (s.R c k \ insert x B)
  fresh : ∀ i, x ∈ A i → (∀ b, ¬Hit602 (A i) (s.P b)) →
    Hit602 (A i) (extra602 A s c x B T)

/- ## Choosing new reservations after assigning a vertex -/

private theorem choice602 (h : Hyp602 A) {s : Frame602 α} (g : Legal602 A s)
    (c : Bool) (x : α) : ∃ B T, Choice602 A s c x B T := by
  let raw := fun i ↦ x ∈ A i ∧ (∀ b, ¬Hit602 (A i) (s.P b))
  by_cases hex : ∃ i, raw i
  · obtain ⟨w,hw⟩ := hex
    let D := {i | Hit602 (A i) (s.P (!c)) ∧ ¬Hit602 (A i) (s.P c) ∧ x ∉ A i ∧
      (A i ∩ s.pool c).Finite}
    let Y := {i | raw i}
    let old := {y | y = x ∨ ∃ b, y ∈ s.P b}
    have un : ∀ i, raw i → ∀ y ∈ A i, y ≠ x → y ∉ old := by
      rintro i hi y hy ne (he | ⟨b,hb⟩)
      · exact ne he
      · exact hi.2 b ⟨y,hy,hb⟩
    have fw := freeFinite602 h g c hw.2
    obtain ⟨B,T,bf,tf,wt,sub,save,new⟩ := prune602 (A := A) (s.R c) s.n (g.mono c) (g.zero c)
      old Y D {w} (finite_singleton _) (by
        rintro j (hj | hj)
        · obtain rfl := Set.mem_singleton_iff.mp hj
          exact fw
        · exact hj.2.2.2) (by
        intro i hi
        obtain ⟨y,hy,hyw,ny⟩ := h.more i w x hi.1 hw.1
        exact ⟨y,hy,un i hi y hy ny,w,rfl,hyw⟩) (by
        intro i hi j hj y hy hyj
        obtain ⟨z,hz,hzj,nz⟩ := h.more i j y hy hyj
        have zx : z ≠ x := by rintro rfl; exact hj.2.2.1 hzj
        exact ⟨z,hz,hzj,nz,un i hi z hz zx⟩)
    refine ⟨B,T,bf,tf,?_,?_,?_⟩
    · intro j hj
      rcases sub hj with hw' | hd
      · obtain rfl := Set.mem_singleton_iff.mp hw'
        exact ⟨hw.2 c,Or.inl hw.1⟩
      · exact ⟨hd.2.1,Or.inr hd.1⟩
    · intro i h1 h2 h3 h4 k he
      obtain ⟨y,hy,hy',hyb⟩ := save i ⟨h1,h2,h3,h4⟩ k he
      have ne : y ≠ x := by rintro rfl; exact h3 hy
      exact ⟨y,hy,hy',by simpa [ne] using hyb⟩
    · intro i hi hb
      obtain ⟨y,hy,hny,hr,ht⟩ := new i ⟨hi,hb⟩
      exact ⟨y,hy,fun b hy' ↦ hb b ⟨y,hy,hy'⟩, fun e ↦ hny (Or.inl e),hr,ht⟩
  · refine ⟨∅,∅,finite_empty,finite_empty,by simp,?_,?_⟩
    · rintro i h1 h2 h3 h4 k ⟨y,hy,hyr⟩
      have ny : y ≠ x := by rintro rfl; exact h3 hy
      exact ⟨y,hy,hyr,by simp [ny]⟩
    · exact fun i hi hb ↦ (hex ⟨i,hi,hb⟩).elim

/- ## Preserving old obligations -/

private theorem cases602 (b c : Bool) : b = c ∨ b = (!c) := by
  cases b <;> cases c <;> simp

private structure Move602 (A : I → Set α) (s t : Frame602 α) (c : Bool) (x : α)
    (B : Set α) (T : Set I) : Prop where
  time : t.n = s.n+1
  pc : t.P c = insert x (s.P c)
  pd : t.P (!c) = s.P (!c)
  rc : ∀ k, t.R c k = s.R c k \ insert x B
  rd : ∀ k, t.R (!c) k = if k ≤ s.n then s.R (!c) k else
    s.pool (!c) ∪ extra602 A s c x B T
  qc : t.pool c = s.pool c \ insert x B
  qd : t.pool (!c) = s.pool (!c) ∪ extra602 A s c x B T

private theorem make602 (A : I → Set α) {s : Frame602 α} (g : Legal602 A s)
    (c : Bool) (x : α) (B : Set α) (T : Set I) :
    ∃ t : Frame602 α, Move602 A s t c x B T := by
  let t : Frame602 α := {
    n := s.n + 1
    P := fun b ↦ if b = c then insert x (s.P c) else s.P (!c)
    R := fun b k ↦ if b = c then s.R c k \ insert x B else
      if k ≤ s.n then s.R (!c) k else s.pool (!c) ∪ extra602 A s c x B T
  }
  have nc : (!c) ≠ c := by cases c <;> decide
  have last : s.R c (s.n+1) = s.pool c :=
    Subset.antisymm (g.last ..) (g.mono c (Nat.le_succ _))
  exact ⟨t,rfl, by simp [t],by simp [t,nc],by simp [t],by simp [t,nc],
    by simp [t,Frame602.pool,last],by simp [t,Frame602.pool,nc]⟩

variable {s t : Frame602 α} {c : Bool} {x : α} {B : Set α} {T : Set I}

private theorem moveStep602 (h : Hyp602 A) (g : Legal602 A s)
    (z : Choice602 A s c x B T) (m : Move602 A s t c x B T) : Step602 A s t := by
  refine ⟨by rw [m.time]; exact Nat.le_succ _,?_,?_,?_,?_⟩
  · intro b
    rcases cases602 b c with rfl | rfl
    · rw [m.pc]; exact subset_insert ..
    · rw [m.pd]
  · intro b k hk
    rcases cases602 b c with rfl | rfl
    · rw [m.rc]; exact sdiff_subset
    · rw [m.rd,if_pos hk]
  · intro b i hi
    rcases cases602 b c with rfl | rfl
    · rw [m.qc, ← inter_sdiff_assoc]
      exact hi.sdiff (z.bf.insert _)
    · rw [m.qd]
      exact hi.mono (inter_subset_inter_right _ subset_union_left)
  · intro b i hi hn hf
    rcases cases602 b c with rfl | rfl
    · rw [m.pc] at hn
      have hs : ¬Hit602 (A i) (s.P b) := by
        rintro ⟨y,hy,hy'⟩
        exact hn ⟨y,hy,Or.inr hy'⟩
      have hx : x ∉ A i := fun hx ↦ hn ⟨x,hx,mem_insert ..⟩
      constructor
      · rw [m.qc]
        exact hf.subset (inter_subset_inter_right _ sdiff_subset)
      · intro k he
        rw [m.rc]
        exact z.save i hi hs hx hf k he
    · rw [Bool.not_not] at hi
      have hnt : i ∉ T := fun h' ↦ (z.touch _ h').1 hi
      constructor
      · rw [m.qd,inter_union_distrib_left]
        exact hf.union ((cut602 h z.tf hnt).subset
          (inter_subset_inter_right _ (fun _ hp ↦ hp.2.2.2)))
      · rintro k ⟨y,hy,hy'⟩
        rw [m.rd]
        split
        · exact ⟨y,hy,hy'⟩
        · exact ⟨y,hy,Or.inl (g.last _ _ hy')⟩

/- ## Checking the state invariants -/

private theorem moveSafety602 (g : Legal602 A s)
    (z : Choice602 A s c x B T) (m : Move602 A s t c x B T)
    (st : Step602 A s t) :
    ∀ b i, Hit602 (A i) (t.P (!b)) → ¬Hit602 (A i) (t.P b) → Hit602 (A i) (t.pool b) := by
  intro b i hi hn
  by_cases ho : Hit602 (A i) (s.P (!b))
  · have hm : ¬Hit602 (A i) (s.P b) := by
      rintro ⟨y,hy,hyp⟩
      exact hn ⟨y,hy,st.grow _ hyp⟩
    by_cases hf : (A i ∩ s.pool b).Finite
    · obtain ⟨y,hy,hyr⟩ := (st.keep b i ho hn hf).2 s.n (g.safe b i ho hm)
      refine ⟨y,hy,?_⟩
      rcases cases602 b c with rfl | rfl
      · rw [m.rc] at hyr
        rw [m.qc]
        exact hyr
      · rw [m.rd, if_pos le_rfl] at hyr
        rw [m.qd]
        exact Or.inl hyr
    · obtain ⟨y,hy,hyp⟩ := (st.alive b i hf).nonempty
      exact ⟨y,hy,hyp⟩
  rcases cases602 b c with rfl | rfl
  · rw [m.pd] at hi
    exact (ho hi).elim
  · rw [Bool.not_not] at hi ho
    rw [m.pc] at hi
    rw [m.pd] at hn
    obtain ⟨y,hy,hyp⟩ := hi
    have hx : x ∈ A i := by
      rcases mem_insert_iff.mp hyp with rfl | he
      · exact hy
      · exact (ho ⟨y,hy,he⟩).elim
    obtain ⟨u,hu,hue⟩ := z.fresh i hx (fun b ↦ by
      rcases cases602 b c with rfl | rfl
      · exact ho
      · exact hn)
    rw [m.qd]
    exact ⟨u,hu,Or.inr hue⟩

private theorem moveLegal602 (h : Hyp602 A) (g : Legal602 A s)
    (z : Choice602 A s c x B T) (m : Move602 A s t c x B T)
    (xi : ∃ i, x ∈ A i) (xp : ∀ b, x ∉ s.P b) (xr : x ∉ s.pool (!c)) :
    Legal602 A t := by
  have st := moveStep602 h g z m
  have dif : ∀ y ∈ t.P c, y ∉ t.P (!c) := by
    rw [m.pc,m.pd]
    intro y hy
    rcases mem_insert_iff.mp hy with rfl | he
    · exact xp _
    · exact g.diff c _ he
  have sep : ∀ y ∈ t.pool c, y ∉ t.pool (!c) := by
    rw [m.qc,m.qd]
    rintro y ⟨hy,ny⟩ (hr | he)
    · exact g.separate _ _ hy hr
    · exact he.2.2.1 ⟨hy,fun hyb ↦ ny (Or.inr hyb)⟩
  have un : ∀ b y, y ∈ t.pool b → (∀ d, y ∉ s.P d) ∧ y ≠ x := by
    intro b y hy
    rcases cases602 b c with rfl | rfl
    · rw [m.qc] at hy
      exact ⟨fun d ↦ g.unused _ d _ hy.1,fun e ↦ hy.2 (Or.inl e)⟩
    · rw [m.qd] at hy
      rcases hy with hr | he
      · exact ⟨fun d ↦ g.unused _ d _ hr,fun e ↦ xr (e ▸ hr)⟩
      · exact ⟨he.1,he.2.1⟩
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,moveSafety602 g z m st⟩
  · intro b y hy
    rcases cases602 b c with rfl | rfl
    · exact dif y hy
    · rw [Bool.not_not]
      exact fun he ↦ dif y he hy
  · intro b y hy
    rcases cases602 b c with rfl | rfl
    · rw [m.pc] at hy
      rcases mem_insert_iff.mp hy with rfl | he
      · exact xi
      · exact g.inside _ _ he
    · rw [m.pd] at hy
      exact g.inside _ _ hy
  · intro b d y hy
    obtain ⟨hp,ne⟩ := un _ _ hy
    rcases cases602 d c with rfl | rfl
    · rw [m.pc]
      simp [ne,hp]
    · rw [m.pd]
      exact hp _
  · intro b y hy
    rcases cases602 b c with rfl | rfl
    · exact sep y hy
    · rw [Bool.not_not]
      exact fun he ↦ sep y he hy
  · intro b j k hjk
    rcases cases602 b c with rfl | rfl
    · rw [m.rc,m.rc]
      exact sdiff_subset_sdiff (g.mono _ hjk) (Subset.refl _)
    · rw [m.rd,m.rd]
      split_ifs with h1 h2 h3
      · exact g.mono _ hjk
      · exact (g.last _ _).trans subset_union_left
      · omega
      · exact Subset.refl _
  · intro b
    rcases cases602 b c with rfl | rfl
    · rw [m.rc,g.zero,empty_sdiff]
    · rw [m.rd,if_pos (Nat.zero_le _),g.zero]
  · intro b k
    rcases cases602 b c with rfl | rfl
    · rw [m.rc,m.qc]
      exact sdiff_subset_sdiff (g.last _ _) (Subset.refl _)
    · rw [m.rd,m.qd]
      split
      · exact (g.last _ _).trans subset_union_left
      · exact Subset.refl _
  · intro b
    obtain ⟨U,uf,hu⟩ := g.cover b
    refine ⟨U ∪ T,uf.union z.tf,?_⟩
    intro y hy
    by_cases hs : y ∈ s.pool b
    · obtain ⟨i,hi,hyi,d,u,hui,hup⟩ := hu y hs
      exact ⟨i,Or.inl hi,hyi,d,u,hui,st.grow d hup⟩
    rcases cases602 b c with rfl | rfl
    · rw [m.qc] at hy
      exact (hs hy.1).elim
    · rw [m.qd] at hy
      obtain ⟨i,hi,hyi⟩ := (hy.resolve_left hs).2.2.2
      refine ⟨i,Or.inr hi,hyi,?_⟩
      rcases (z.touch i hi).2 with hx | ⟨u,hui,hup⟩
      · exact ⟨c,x,hx,by rw [m.pc]; exact mem_insert ..⟩
      · exact ⟨!c,u,hui,st.grow _ hup⟩

private theorem extend602 (h : Hyp602 A) : Extend602 A := by
  intro s g x xi xp c xr
  obtain ⟨B,T,z⟩ := choice602 h g c x
  obtain ⟨t,m⟩ := make602 A g c x B T
  exact ⟨t,moveLegal602 h g z m xi xp xr,moveStep602 h g z m,by rw [m.pc]; exact mem_insert ..⟩

/- ## A countable schedule produces a nonempty partial coloring -/

/-- Diagonal enumeration of countably many requirements arising at each natural stage.
A task is attempted at a stage no earlier than its creation. -/
private theorem fairSeries602 {β : Type u} (start : β) (r : β → β → Prop)
    (rid : ∀ x, r x x) (T : β → Set (β → Prop)) (ct : ∀ x, (T x).Countable) :
    ∃ s : ℕ → β, s 0 = start ∧ (∀ n, r (s n) (s (n+1))) ∧
      ∀ i q, q ∈ T (s i) → ∃ m ≥ i, (∃ y, r (s m) y ∧ q y) → q (s (m+1)) := by
  classical
  have enum : ∀ x, ∃ e : ℕ → β → Prop, T x ⊆ range e := by
    intro x
    obtain ⟨e,he⟩ := ((ct x).insert (fun _ ↦ True)).exists_eq_range (insert_nonempty ..)
    exact ⟨e,he ▸ subset_insert ..⟩
  choose e he using enum
  have act : ∀ x (q : β → Prop), ∃ y, r x y ∧ ((∃ z, r x z ∧ q z) → q y) := by
    intro x q
    by_cases h : ∃ z, r x z ∧ q z
    · obtain ⟨y,hy,hq⟩ := h
      exact ⟨y,hy,fun _ ↦ hq⟩
    · exact ⟨x,rid x,fun hb ↦ (h hb).elim⟩
  choose f hf ha using act
  let ind : (n : ℕ) → ((m : ℕ) → m < n → β) → β := by
    intro n
    cases n with
    | zero => exact fun _ ↦ start
    | succ m =>
      exact fun p ↦ f (p m (Nat.lt_succ_self m))
        (e (p m.unpair.1 (Nat.lt_succ_of_le (Nat.unpair_left_le m))) m.unpair.2)
  let s : ℕ → β := Nat.strongRec (motive := fun _ ↦ β) ind
  have recs (m : ℕ) : s (m+1) = f (s m) (e (s m.unpair.1) m.unpair.2) :=
    Nat.strongRec_eq (motive := fun _ ↦ β) ind (m+1)
  refine ⟨s,Nat.strongRec_eq (motive := fun _ ↦ β) ind 0,?_,?_⟩
  · intro m
    rw [recs]
    exact hf _ _
  · intro i q hq
    obtain ⟨k,rfl⟩ := he (s i) hq
    refine ⟨Nat.pair i k,Nat.left_le_pair i k,?_⟩
    rw [recs,Nat.unpair_pair]
    exact ha _ _

private theorem reflStep602 (s : Frame602 α) : Step602 A s s :=
  ⟨le_rfl,fun _ ↦ Subset.rfl,fun _ _ _ ↦ Subset.rfl,fun _ _ ↦ id,
    fun _ _ _ _ h ↦ ⟨h,fun _ ↦ id⟩⟩

private def tasks602 (A : I → Set α) (s : Frame602 α) : Set (Frame602 α → Prop) :=
  ⋃ c : Bool, ((fun x t ↦ ∃ b, x ∈ t.P b) '' s.pool c) ∪
    ((fun i t ↦ Hit602 (A i) (t.P c)) '' {i | (A i ∩ s.pool c).Infinite})

private theorem tasks_countable602 (h : Hyp602 A) {s : Frame602 α} (g : Legal602 A s) :
    (tasks602 A s).Countable := by
  apply countable_iUnion
  intro c
  obtain ⟨T,ht,hcover⟩ := g.cover c
  have hc : (⋃ j ∈ T, A j).Countable := ht.countable.biUnion (fun j _ ↦ h.ct j)
  have hpool : s.pool c ⊆ ⋃ j ∈ T, A j := by
    intro x hx
    obtain ⟨j,hj,hxj,-⟩ := hcover x hx
    exact mem_biUnion hj hxj
  have hfull : {i | (A i ∩ s.pool c).Infinite} ⊆ T := by
    intro i hi
    by_contra hnt
    have hf : (⋃ j ∈ T, A i ∩ A j).Finite :=
      ht.biUnion (fun j hj ↦ h.fin i j (by rintro rfl; contradiction))
    apply hi
    apply hf.subset
    rintro x ⟨hx,hx'⟩
    obtain ⟨j,hj,hxj,-⟩ := hcover x hx'
    exact mem_biUnion hj ⟨hx,hxj⟩
  exact ((hc.mono hpool).image _).union ((ht.countable.mono hfull).image _)

private theorem schedule_base602 (h : Hyp602 A) {start : Frame602 α}
    (g : Legal602 A start) :
    ∃ s : ℕ → Frame602 α, s 0 = start ∧ (∀ n, Legal602 A (s n)) ∧
      (∀ n, Step602 A (s n) (s (n+1))) ∧ ∀ i q, q ∈ tasks602 A (s i) →
        ∃ m ≥ i, (∃ t, Legal602 A t ∧ Step602 A (s m) t ∧ q t) → q (s (m+1)) := by
  let β := {s : Frame602 α // Legal602 A s}
  let T := fun y : β ↦ (fun q : Frame602 α → Prop ↦ fun z : β ↦ q z.val) '' tasks602 A y.val
  let r := fun x y : β ↦ Step602 A x.val y.val
  obtain ⟨s,hs,st,ht⟩ := fairSeries602 (⟨start,g⟩ : β) r (fun x ↦ reflStep602 x.val)
    T (fun x ↦ (tasks_countable602 h x.prop).image _)
  refine ⟨fun n ↦ (s n).val,by simp only [hs],fun n ↦ (s n).prop,st,?_⟩
  intro i q hq
  obtain ⟨m,hm,hg⟩ := ht i (fun z ↦ q z.val) ⟨q,hq,rfl⟩
  refine ⟨m,hm,?_⟩
  rintro ⟨t,gt,step,qt⟩
  exact hg ⟨⟨t,gt⟩,step,qt⟩

private theorem chainStep602 {s : ℕ → Frame602 α}
    (st : ∀ n, Step602 A (s n) (s (n+1))) {n m : ℕ} (hn : n ≤ m) :
    Step602 A (s n) (s m) := by
  induction m, hn using Nat.le_induction with
  | base => exact reflStep602 _
  | succ m _ hs =>
    have p := st m
    refine ⟨hs.time.trans p.time, fun c ↦ (hs.grow c).trans (p.grow c),
      fun c k hk ↦ (p.shrink c k (hk.trans hs.time)).trans (hs.shrink c k hk),
      fun c i hx ↦ p.alive c i (hs.alive c i hx), ?_⟩
    intro c i hi hn hf
    have hni : ¬Hit602 (A i) ((s m).P c) := by
      rintro ⟨x,hx,hp⟩
      exact hn ⟨x,hx,p.grow c hp⟩
    obtain ⟨hf',hb⟩ := hs.keep c i hi hni hf
    obtain ⟨x,hx,hp⟩ := hi
    obtain ⟨hf'',hb'⟩ := p.keep c i ⟨x,hx,hs.grow _ hp⟩ hn hf'
    exact ⟨hf'',fun k hk ↦ hb' k (hb k hk)⟩

private theorem legalStart602 (h : Hyp602 A) (ext : Extend602 A) (hn : Nonempty I) :
    ∃ t : Frame602 α, Legal602 A t ∧ (t.P true).Nonempty := by
  let e : Frame602 α := ⟨0,fun _ ↦ ∅,fun _ _ ↦ ∅⟩
  have g : Legal602 A e := by
    constructor
    · simp [e]
    · simp [e]
    · simp [e,Frame602.pool]
    · simp [e,Frame602.pool]
    · exact fun _ _ _ _ ↦ Subset.rfl
    · exact fun _ ↦ rfl
    · exact fun _ _ ↦ Subset.rfl
    · exact fun _ ↦ ⟨∅,finite_empty,by simp [e,Frame602.pool]⟩
    · simp [e,Hit602]
  obtain ⟨i⟩ := hn
  obtain ⟨x,hx⟩ := h.non i
  obtain ⟨t,gt,-,ht⟩ := ext e g x ⟨i,hx⟩ (by simp [e]) true (by simp [Frame602.pool,e])
  exact ⟨t,gt,x,ht⟩

private theorem assignPoint602 (ext : Extend602 A) {s : Frame602 α}
    (g : Legal602 A s) {x : α} (hx : ∃ i, x ∈ A i) :
    ∃ t, Legal602 A t ∧ Step602 A s t ∧ ∃ b, x ∈ t.P b := by
  by_cases h : ∃ b, x ∈ s.P b
  · exact ⟨s,g,reflStep602 s,h⟩
  push Not at h
  have hf : ∃ b : Bool, x ∉ s.pool (!b) := by
    by_cases hr : x ∈ s.pool true
    · exact ⟨true,g.separate true x hr⟩
    · exact ⟨false,hr⟩
  obtain ⟨c,hc⟩ := hf
  obtain ⟨t,gt,st,ht⟩ := ext s g x hx h c hc
  exact ⟨t,gt,st,c,ht⟩

private structure Scheduled602 (A : I → Set α) (s : ℕ → Frame602 α) : Prop where
  legal : ∀ n, Legal602 A (s n)
  first : ((s 0).P true).Nonempty
  advance : ∀ {n m}, n ≤ m → Step602 A (s n) (s m)
  vertex : ∀ n c x, x ∈ (s n).pool c → ∃ m b, x ∈ (s m).P b
  edge : ∀ n c i, (A i ∩ (s n).pool c).Infinite → ∃ m, Hit602 (A i) ((s m).P c)

private theorem schedule602 (h : Hyp602 A) (ext : Extend602 A) (hn : Nonempty I) :
    ∃ s, Scheduled602 A s := by
  obtain ⟨start,g,h0⟩ := legalStart602 h ext hn
  obtain ⟨s,hs,lg,st,serve⟩ := schedule_base602 h g
  refine ⟨s,lg,hs.symm ▸ h0,fun {_ _} hn ↦ chainStep602 st hn,?_,?_⟩
  · intro n c x hx
    obtain ⟨T,-,cov⟩ := (lg n).cover c
    obtain ⟨i,-,hxi,-⟩ := cov x hx
    have htask : (fun t ↦ ∃ b, x ∈ t.P b) ∈ tasks602 A (s n) :=
      mem_iUnion.mpr ⟨c,Or.inl ⟨x,hx,rfl⟩⟩
    obtain ⟨m,-,hm⟩ := serve n _ htask
    exact ⟨m+1,hm (assignPoint602 ext (lg m) ⟨i,hxi⟩)⟩
  · intro n c i hi
    have htask : (fun t ↦ Hit602 (A i) (t.P c)) ∈ tasks602 A (s n) :=
      mem_iUnion.mpr ⟨c,Or.inr ⟨i,hi,rfl⟩⟩
    obtain ⟨m,hnm,hm⟩ := serve n _ htask
    obtain ⟨x,hxi,hxr⟩ := ((chainStep602 st hnm).alive c i hi).nonempty
    obtain ⟨t,gt,st',ht⟩ := ext (s m) (lg m) x ⟨i,hxi⟩
      (fun b ↦ (lg m).unused c b x hxr) c ((lg m).separate c x hxr)
    exact ⟨m+1,hm ⟨t,gt,st',x,hxi,ht⟩⟩

/-- A finite protected trace runs out once its finitely many initial vertices all receive
a permanent color. The level at its creation prevents younger reservations from entering. -/
private theorem supplied602 {s : ℕ → Frame602 α} (g : Scheduled602 A s)
    (c : Bool) (i : I) (n : ℕ) (hi : Hit602 (A i) ((s n).P (!c))) :
    ∃ m, Hit602 (A i) ((s m).P c) := by
  by_contra hn
  push Not at hn
  by_cases hf : (A i ∩ (s n).pool c).Finite
  · have hev : ∀ᶠ m in Filter.atTop, ∀ x ∈ A i ∩ (s n).pool c, ∃ b, x ∈ (s m).P b := by
      apply hf.eventually_all.mpr
      intro x hx
      obtain ⟨k,b,hb⟩ := g.vertex n c x hx.2
      filter_upwards [Filter.eventually_ge_atTop k] with m hm
      exact ⟨b,(g.advance hm).grow _ hb⟩
    obtain ⟨m,hm,ass⟩ := ((Filter.eventually_ge_atTop n).and hev).exists
    have he := (g.legal n).safe c i hi (hn n)
    obtain ⟨x,hx,hxr⟩ := ((g.advance hm).keep c i hi (hn m) hf).2 (s n).n he
    obtain ⟨b,hb⟩ := ass x ⟨hx,(g.advance hm).shrink _ _ le_rfl hxr⟩
    exact (g.legal m).unused c b x ((g.legal m).last c _ hxr) hb
  · obtain ⟨m,hm⟩ := g.edge n c i hf
    exact hn m hm

private theorem local602 (h : Hyp602 A) (ext : Extend602 A)
    (hn : Nonempty I) : Piece602 A := by
  obtain ⟨s,g⟩ := schedule602 h ext hn
  let P := fun c ↦ ⋃ n, (s n).P c
  refine ⟨P,⟨?_,?_,?_⟩,true,?_⟩
  · intro c x hx hy
    obtain ⟨n,hx⟩ := mem_iUnion.mp hx
    obtain ⟨m,hy⟩ := mem_iUnion.mp hy
    exact (g.legal (max n m)).diff c x ((g.advance (le_max_left n m)).grow c hx)
      ((g.advance (le_max_right n m)).grow _ hy)
  · intro c x hx
    obtain ⟨n,hx⟩ := mem_iUnion.mp hx
    exact (g.legal n).inside c x hx
  · rintro c i ⟨x,hxi,hx⟩
    obtain ⟨n,hx⟩ := mem_iUnion.mp hx
    obtain ⟨m,y,hyi,hy⟩ := supplied602 g (!c) i n
      ⟨x,hxi,by rw [Bool.not_not]; exact hx⟩
    exact ⟨y,hyi,mem_iUnion.mpr ⟨m,hy⟩⟩
  · obtain ⟨x,hx⟩ := g.first
    exact ⟨x,mem_iUnion.mpr ⟨0,hx⟩⟩

/- ## Extending the partial coloring by maximality -/

/-- A maximal partial coloring splits every edge touching its domain. -/
private theorem maximal602 (A : I → Set α) :
    ∃ P : Bool → Set α, Partial602 A P ∧
      ∀ Q, Partial602 A Q → P ≤ Q → Q ≤ P := by
  apply zorn_le₀ {P | Partial602 A P}
  intro C hC hc
  let U := fun b ↦ {x | ∃ P ∈ C, x ∈ P b}
  have hi : ∀ P ∈ C, P ≤ U := fun P hP b _ hx ↦ ⟨P,hP,hx⟩
  refine ⟨U, ⟨?_,?_,?_⟩, hi⟩
  · rintro c x ⟨P,hP,hx⟩ ⟨Q,hQ,hy⟩
    obtain ⟨R,hR,hPR,hQR⟩ := hc.directedOn _ hP _ hQ
    exact (hC hR).diff c x (hPR c hx) (hQR (!c) hy)
  · rintro c x ⟨P,hP,hx⟩
    exact (hC hP).inside c x hx
  · rintro c i ⟨x,hx,P,hP,hxc⟩
    obtain ⟨y,hy,hyc⟩ := (hC hP).split c i ⟨x,hx,hxc⟩
    exact ⟨y,hy,hi P hP _ hyc⟩

private theorem global602
    (solv : ∀ {J : Type v} {E : J → Set α}, Hyp602 E → Nonempty J → Piece602 E)
    (h : Hyp602 A) : HasPropertyB I A := by
  classical
  obtain ⟨P, hp, largest⟩ := maximal602 A
  let untouched := fun i ↦ ∀ c, ¬Hit602 (A i) (P c)
  have both : ∀ i c, Hit602 (A i) (P c) := by
    intro i c
    by_contra hc
    have hi : untouched i := by
      intro b hb
      by_cases e : b = c
      · exact hc (e ▸ hb)
      · have eb : (!b) = c := by cases b <;> cases c <;> simp_all
        have he := hp.split b i hb
        rw [eb] at he
        exact hc he
    let J := {j : I // untouched j}
    let E := fun j : J ↦ A j.val
    have sub : Hyp602 E :=
      ⟨fun j ↦ h.ct j.val, fun j ↦ h.non j.val,
       fun j k hjk ↦ h.fin j.val k.val (fun e ↦ hjk (Subtype.ext e)),
       fun j k ↦ h.more j.val k.val⟩
    obtain ⟨Q,hq,b,x,hx⟩ := solv sub ⟨⟨i,hi⟩⟩
    have fresh : ∀ d e y, y ∈ Q e → y ∉ P d := by
      intro d e y hy he
      obtain ⟨j,hj⟩ := hq.inside e y hy
      exact j.prop d ⟨y,hj,he⟩
    let R := fun d ↦ P d ∪ Q d
    have hr : Partial602 A R := by
      constructor
      · rintro d y (hy | hy) (hz | hz)
        · exact hp.diff d y hy hz
        · exact fresh _ _ _ hz hy
        · exact fresh _ _ _ hy hz
        · exact hq.diff d y hy hz
      · rintro d y (hy | hy)
        · exact hp.inside d y hy
        · obtain ⟨j,hj⟩ := hq.inside d y hy
          exact ⟨j.val,hj⟩
      · intro d j hj
        by_cases cold : untouched j
        · have hhit : Hit602 (E ⟨j,cold⟩) (Q d) := by
            obtain ⟨y,hy,hyr⟩ := hj
            exact ⟨y,hy,hyr.resolve_left (fun hy' ↦ cold d ⟨y,hy,hy'⟩)⟩
          obtain ⟨y,hy,hyq⟩ := hq.split d _ hhit
          exact ⟨y,hy,Or.inr hyq⟩
        · unfold untouched at cold
          push Not at cold
          obtain ⟨e,he⟩ := cold
          have hit : Hit602 (A j) (P (!d)) := by
            by_cases ee : e = d
            · subst e
              exact hp.split d j he
            · have e' : (!d) = e := by cases d <;> cases e <;> simp_all
              rw [e']
              exact he
          obtain ⟨y,hy,hy'⟩ := hit
          exact ⟨y,hy,Or.inl hy'⟩
    have subP : P ≤ R := fun _ ↦ subset_union_left
    exact fresh b b x hx (largest R hr subP b (Or.inr hx))
  refine ⟨fun x ↦ if x ∈ P true then 1 else 0, ?_⟩
  intro i mono
  obtain ⟨x,hx,hxt⟩ := both i true
  obtain ⟨y,hy,hyf⟩ := both i false
  have hyt : y ∉ P true := hp.diff false y hyf
  have eq := mono x hx y hy
  simp [hxt,hyt] at eq

theorem solution : ∀ {α : Type*} {I : Type*} (A : I → Set α),
      (∀ i, (A i).Countable ∧ (A i).Infinite) →
      (∀ i j, i ≠ j → (A i ∩ A j).Finite) →
      (∀ i j, i ≠ j → Set.ncard (A i ∩ A j) ≠ 1) →
      HasPropertyB I A := by
  intro α I A hc hf hn
  refine global602 ?_ (buildHyp602 hc hf hn)
  intro J E h hJ
  exact local602 h (extend602 h) hJ

end OpenProblemsAttempt
