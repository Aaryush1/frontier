import FormalConjectures.ErdosProblems.«740»
/-!
# A graph of partial maps for Erdős 740

Johan Land's earlier counterexample, of chromatic cardinal aleph one,
is recorded in PALOMAR-2026-12-07-000014. See also the public description
and mathematical comments for lefttosolve2/open-math-agents PR 18636,
which outline a tree of coinfinite injective sequences. The present
argument was developed without consulting that proof code.

Here vertices are arbitrary partial maps from the naturals to sets of
naturals with coinfinite domain. A new entry can record the support
of a predecessor, recovering that predecessor from any common extension.
No order on the domain is needed. This argument gives the uncountable
lower bound sufficient for the problem.
-/
namespace OpenProblemsAttempt
open Cardinal SimpleGraph

universe u

/-- Each occupied natural number records a subset of the naturals.
The empty positions must be unbounded. -/
abbrev Board740 := {s : ℕ → Option (Set ℕ) // ∀ n, ∃ i > n, s i = none}

def support740 (s : Board740) : Set ℕ := {i | s.val i ≠ none}

/-- An arrow retains all old entries. Some new entry records the entire
support of the predecessor. -/
def Link740 (s t : Board740) : Prop :=
  (∀ i ∈ support740 s, t.val i = s.val i) ∧
  ∃ i, s.val i = none ∧ t.val i = some (support740 s)

theorem linkNe740 {s t : Board740} (h : Link740 s t) : s ≠ t := by
  rintro rfl
  obtain ⟨i,h₁,h₂⟩ := h.2
  rw [h₁] at h₂
  contradiction

/-- Among predecessors of a fixed board, the support determines the board. -/
theorem ext740 {x y z : Board740} (hx : Link740 x z) (hy : Link740 y z)
    (he : support740 x = support740 y) : x = y := by
  apply Subtype.ext
  funext i
  by_cases hi : i ∈ support740 x
  · exact (hx.1 i hi).symm.trans (hy.1 i (he ▸ hi))
  · have hj : i ∉ support740 y := he ▸ hi
    simp only [support740, Set.mem_ofPred_eq, not_not] at hi hj
    exact hi.trans hj.symm

theorem linkTrans740 {x y z : Board740} (h : Link740 x y) (g : Link740 y z) :
    Link740 x z := by
  constructor
  · intro i hi
    have hi' : i ∈ support740 y := fun e ↦ hi ((h.1 i hi).symm.trans e)
    exact (g.1 i hi').trans (h.1 i hi)
  · obtain ⟨i,hi,ht⟩ := h.2
    have hi' : i ∈ support740 y := by
      change y.val i ≠ none
      rw [ht]
      simp
    exact ⟨i,hi,(g.1 i hi').trans ht⟩

/-- An extension with an initial segment kept unchanged. -/
def Reserve740 (s : Board740) (b : ℕ) (t : Board740) : Prop :=
  Link740 s t ∧ ∀ i ≤ b, t.val i = s.val i

theorem fresh740 (s : Board740) (b : ℕ) : ∃ t, Reserve740 s b t := by
  obtain ⟨i,hi,he⟩ := s.property b
  let f := fun j ↦ if j = i then some (support740 s) else s.val j
  have hf (n : ℕ) : ∃ j > n, f j = none := by
    obtain ⟨j,hj,h⟩ := s.property (n+i)
    exact ⟨j,by omega,by simpa [f,show j ≠ i by omega] using h⟩
  refine ⟨⟨f,hf⟩, ⟨?_, i, he, if_pos rfl⟩, ?_⟩
  · intro j hj
    exact if_neg (fun h : j = i ↦ hj (h ▸ he))
  · intro j hj
    exact if_neg (by omega)

abbrev State740 := Board740 × ℕ

def Next740 (c : Board740 → ℕ) (n : ℕ) (x y : State740) : Prop :=
  Reserve740 x.1 x.2 y.1 ∧ x.2 ≤ y.2 ∧ n < y.2 ∧ y.1.val y.2 = none ∧
  ∀ z, Reserve740 x.1 x.2 z → c z = n → c y.1 = n

/-- Pursue color n when possible, then protect another empty position. -/
theorem next740 (c : Board740 → ℕ) (n : ℕ) (x : State740) :
    ∃ y, Next740 c n x y := by
  have h : ∃ t, Reserve740 x.1 x.2 t ∧ ∀ z, Reserve740 x.1 x.2 z → c z = n → c t = n := by
    by_cases e : ∃ t, Reserve740 x.1 x.2 t ∧ c t = n
    · obtain ⟨t,ht,hc⟩ := e
      exact ⟨t,ht,fun _ _ _ ↦ hc⟩
    · obtain ⟨t,ht⟩ := fresh740 x.1 x.2
      exact ⟨t,ht,fun z hz hc ↦ (e ⟨z,hz,hc⟩).elim⟩
  obtain ⟨t,ht,hc⟩ := h
  obtain ⟨i,hi,he⟩ := t.property (x.2+n)
  exact ⟨(t,i),ht,by change x.2 ≤ i; omega,by change n < i; omega,he,hc⟩

/-- Every attempted countable coloring has a monochromatic arrow. -/
theorem diagonal740 (c : Board740 → ℕ) : ∃ s t, Link740 s t ∧ c s = c t := by
  choose step hstep using next740 c
  let root : Board740 := ⟨fun _ ↦ none, fun n ↦ ⟨n+1,Nat.lt_succ_self n,rfl⟩⟩
  let x : ℕ → State740 := Nat.rec (motive := fun _ ↦ State740) (root, 0) step
  have hs (n : ℕ) : Next740 c n (x n) (x (n+1)) := hstep n (x n)
  have hb (n m : ℕ) (h : n ≤ m) : (x n).2 ≤ (x m).2 := by
    induction m, h using Nat.le_induction with
    | base => exact le_rfl
    | succ m _ ih => exact ih.trans (hs m).2.1
  have same (n i : ℕ) (hi : i ≤ (x n).2 ∨ i ∈ support740 (x n).1)
      (m : ℕ) (h : n ≤ m) : (x m).1.val i = (x n).1.val i := by
    induction m, h using Nat.le_induction with
    | base => rfl
    | succ m hm ih =>
      refine Eq.trans ?_ ih
      rcases hi with h|h
      · exact (hs m).1.2 i (h.trans (hb _ _ hm))
      · exact (hs m).1.1.1 i (fun e ↦ h (ih.symm.trans e))
  let f := fun i ↦ (x (i+1)).1.val i
  have lim (n i : ℕ) (hi : i ≤ (x n).2 ∨ i ∈ support740 (x n).1) : f i = (x n).1.val i :=
    (same (i+1) i (.inl (hs i).2.2.1.le) (n+i+1) (by omega)).symm.trans
      (same n i hi (n+i+1) (by omega))
  have hf (n : ℕ) : ∃ i > n, f i = none :=
    ⟨(x (n+1)).2, (hs n).2.2.1, (lim (n+1) _ (.inl le_rfl)).trans (hs n).2.2.2.1⟩
  let w : Board740 := ⟨f,hf⟩
  have hw (n : ℕ) : Reserve740 (x n).1 (x n).2 w := by
    refine ⟨⟨fun i hi ↦ lim n i (.inr hi), ?_⟩, fun i hi ↦ lim n i (.inl hi)⟩
    obtain ⟨i,hi,hit⟩ := (hs n).1.1.2
    have hu : i ∈ support740 (x (n+1)).1 := by
      change (x (n+1)).1.val i ≠ none
      rw [hit]
      simp
    exact ⟨i,hi,(lim (n+1) i (.inr hu)).trans hit⟩
  exact ⟨_,w,(hw (c w + 1)).1,(hs (c w)).2.2.2.2 w (hw (c w)) rfl⟩

theorem triangle740 {V : Type*} {G : SimpleGraph V} (hG : Erdos740.NoShortOddCycle G 3)
    {x y z : V} (hxy : G.Adj x y) (hyz : G.Adj y z) (hzx : G.Adj z x) : False := by
  let p := Walk.cons hxy (.cons hyz (.cons hzx .nil))
  have h : p.IsCycle := by
    simp [p, Walk.cons_isCycle_iff, Walk.isPath_def, hxy.ne, hyz.ne, hzx.ne,
      hxy.ne.symm, hzx.ne.symm]
  have he : p.length = 3 := rfl
  exact (lt_irrefl 3) (he ▸ hG x p h (by rw [he]; decide))

/-- A triangle-free subgraph has a countable coloring. When a vertex
has an incoming arrow, choose a position recording the support of some
incoming neighbor. Adjacent vertices with equal chosen position would
have the same incoming neighbor. -/
theorem countColor740 {V : Type u} (G : SimpleGraph V)
    (v : V → Board740) (inj : Function.Injective v)
    (hc : ∀ x y, G.Adj x y → Link740 (v x) (v y) ∨ Link740 (v y) (v x))
    (hG : Erdos740.NoShortOddCycle G 3) : G.chromaticCardinal ≤ ℵ₀ := by
  let L := fun x y ↦ G.Adj x y ∧ Link740 (v x) (v y)
  have pick (x : V) : ∃ n : ℕ,
      (n = 0 ∧ ∀ y, ¬ L y x) ∨
        ∃ y i, L y x ∧ n = i + 1 ∧ (v x).val i = some (support740 (v y)) := by
    by_cases h : ∃ y, L y x
    · obtain ⟨y,hy⟩ := h
      obtain ⟨i,_,hi⟩ := hy.2.2
      exact ⟨i+1,.inr ⟨y,i,hy,rfl,hi⟩⟩
    · exact ⟨0,.inl ⟨rfl,fun y hy ↦ h ⟨y,hy⟩⟩⟩
  choose f hf using pick
  have valid (x y : V) (h : L x y) : f x ≠ f y := by
    intro eq
    rcases hf y with ⟨_,hn⟩|⟨b,j,hb,hj,he⟩
    · exact hn x h
    rcases hf x with ⟨hz,_⟩|⟨a,i,ha,hi,hd⟩
    · omega
    have hij : j = i := by omega
    subst j
    have hu : i ∈ support740 (v x) := by
      change (v x).val i ≠ none
      rw [hd]
      simp
    have hsup : support740 (v a) = support740 (v b) :=
      Option.some.inj (hd.symm.trans ((h.2.1 _ hu).symm.trans he))
    have hab : a = b := inj (ext740 (linkTrans740 ha.2 h.2) hb.2 hsup)
    subst b
    exact triangle740 hG ha.1 h.1 hb.1.symm
  have hv : ∀ {x y}, G.Adj x y → f x ≠ f y := by
    intro x y h
    rcases hc x y h with hx|hy
    · exact valid x y ⟨h,hx⟩
    · exact (valid y x ⟨h.symm,hy⟩).symm
  apply csInf_le'
  refine ⟨ULift.{u} ℕ,by simp, ⟨Coloring.mk (fun x ↦ ULift.up (f x)) ?_⟩⟩
  exact fun h he ↦ hv h (ULift.up_injective he)

/-- An uncountably chromatic graph whose triangle-free subgraphs are
countably colorable, in any universe. -/
theorem witness740 :
    ∃ V : Type u, ∃ G : SimpleGraph V, ℵ₀ < G.chromaticCardinal ∧
      ∀ H : G.Subgraph, Erdos740.NoShortOddCycle H.coe 3 → H.coe.chromaticCardinal ≤ ℵ₀ := by
  let V := ULift.{u} Board740
  let G : SimpleGraph V := fromRel fun x y ↦ Link740 x.down y.down
  refine ⟨V,G,?_,?_⟩
  · apply aleph_one_le_iff.mp
    apply le_csInf
    · exact ⟨#V,V,rfl,⟨Coloring.mk id (fun h ↦ h.ne)⟩⟩
    rintro _ ⟨C,rfl,⟨f⟩⟩
    apply aleph_one_le_iff.mpr
    by_contra! h
    have : Countable C := mk_le_aleph0_iff.mp h
    obtain ⟨g,hg⟩ := Countable.exists_injective_nat C
    obtain ⟨s,t,hs,he⟩ := diagonal740 (fun x ↦ g (f (ULift.up x)))
    have hadj : G.Adj (ULift.up s) (ULift.up t) :=
      (fromRel_adj _ _ _).mpr ⟨fun e ↦ linkNe740 hs (congrArg ULift.down e), .inl hs⟩
    exact f.valid hadj (hg he)
  · intro H hH
    apply countColor740 H.coe (fun x ↦ x.val.down) _ _ hH
    · exact fun x y h ↦ Subtype.ext (ULift.down_injective h)
    · intro x y h
      exact ((fromRel_adj _ _ _).mp (H.adj_sub h)).2

theorem solution.{u_1} :
    ¬ ∀ (V : Type u_1) (G : SimpleGraph V),
      ℵ₀ ≤ G.chromaticCardinal →
        ∀ (r : ℕ),
          ∃ (H : G.Subgraph), H.coe.chromaticCardinal = G.chromaticCardinal ∧
            Erdos740.NoShortOddCycle H.coe r := by
  intro h
  obtain ⟨V,G,hG,htri⟩ := witness740.{u_1}
  obtain ⟨H,hH,hs⟩ := h V G hG.le 3
  exact hG.not_ge (hH ▸ htri H hs)

end OpenProblemsAttempt
