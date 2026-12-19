import FormalConjectures.ErdosProblems.«1199»
/-!
# Two colors and infinite monochromatic sumsets

We follow the strategy of Huang, Lian, Shao, Xiao, Xu and Zhang,
arXiv 2607.17333. Our guide to the strategy was the public mathematical
documentation of HongJin HE's earlier formalization, as adapted in
lefttosolve2/open-math-agents, proofs/Erdos1199.erdos_1199.lean.
Only explanatory comments were consulted there. This proof was
implemented afresh with the pinned import.

The finite-word reflection lemma comes from our earlier exploration.
It shortens the argument for a thick color class. A sufficiently long
run propagates to its opposite at twice the index. Reflect this new
run back to get another run of the original color a bounded positive
distance ahead. These bounded gaps preclude thick opposite runs.
The other ingredients are an idempotent in a compact left ideal and
a continuous binary observation of a symbolic orbit.
-/
namespace OpenProblemsAttempt
open Filter Topology
open scoped Pointwise

/-- Pick each term from the intersection of the finitely many large sets
specified by the earlier terms and the two large sets in the hypotheses. -/
theorem extract1199 {c : ℕ → Fin 2} {U : Ultrafilter ℕ}
    (hU : (U : Filter ℕ) ≤ atTop) {i : Fin 2}
    (hd : ∀ᶠ n in U, c (n+n) = i)
    (hs : ∀ᶠ n in U, ∀ᶠ m in U, c (n+m) = i) :
    ∃ A : Set ℕ, A.Infinite ∧ ∀ n ∈ (A+A), ∀ m ∈ (A+A), c n = c m := by
  let P (x : ℕ) := c (x+x) = i ∧ ∀ᶠ y in U, c (x+y) = i
  let R (x y : ℕ) := x < y ∧ c (x+y) = i
  have hstep (s : Finset ℕ) (hp : ∀ x ∈ s, P x) : ∃ y, P y ∧ ∀ x ∈ s, R x y := by
    have hnext : ∀ᶠ y in U, ∀ x ∈ s, R x y := by
      apply (eventually_all_finset s).mpr
      intro x hx
      exact ((eventually_gt_atTop x).filter_mono hU).and (hp x hx).2
    exact ((hd.and hs).and hnext).exists
  obtain ⟨f,hf,hr⟩ := exists_seq_of_forall_finset_exists P R hstep
  have hmono : StrictMono f := fun _ _ h ↦ (hr _ _ h).1
  have hsum (n : ℕ) (hn : n ∈ Set.range f + Set.range f) : c n = i := by
    obtain ⟨_,⟨x,rfl⟩,_,⟨y,rfl⟩,rfl⟩ := Set.mem_add.mp hn
    rcases lt_trichotomy x y with h|rfl|h
    · exact (hr x y h).2
    · exact (hf x).1
    · rw [add_comm]
      exact (hr y x h).2
  exact ⟨Set.range f, Set.infinite_range_of_injective hmono.injective,
    fun n hn m hm ↦ (hsum n hn).trans (hsum m hm).symm⟩

/-- In a counterexample, the iterated off-diagonal color would disagree
with the diagonal color at every nonprincipal ultrafilter. -/
theorem opposite1199 {c : ℕ → Fin 2}
    (h : ¬ (∃ A : Set ℕ, A.Infinite ∧ ∀ n ∈ (A+A), ∀ m ∈ (A+A), c n = c m))
    {U : Ultrafilter ℕ} (hU : (U : Filter ℕ) ≤ atTop) :
    ∀ᶠ n in U, ∀ᶠ m in U, c (n+m) ≠ c (n+n) := by
  obtain ⟨i,hi⟩ : ∃ i, ∀ᶠ n in U, c (n+n) = i :=
    Ultrafilter.eventually_exists_iff.mp (Eventually.of_forall fun n ↦ ⟨_,rfl⟩)
  have hn : ¬ (∀ᶠ n in U, ∀ᶠ m in U, c (n+m) = i) :=
    fun hs ↦ h (extract1199 hU hi hs)
  filter_upwards [hi, Ultrafilter.eventually_not.mpr hn] with n hd hs
  rw [hd]
  exact Ultrafilter.eventually_not.mpr hs

/-- Conversely, any infinite monochromatic sumset gives an ultrafilter
where the diagonal and iterated colors agree. -/
theorem criterion1199 {c : ℕ → Fin 2} :
    (∃ A : Set ℕ, A.Infinite ∧ ∀ n ∈ (A+A), ∀ m ∈ (A+A), c n = c m) ↔
    ∃ U : Ultrafilter ℕ, (U : Filter ℕ) ≤ atTop ∧
      ∃ i : Fin 2, (∀ᶠ n in U, c (n+n) = i) ∧ (∀ᶠ n in U, ∀ᶠ m in U, c (n+m) = i) := by
  constructor
  · rintro ⟨A,hA,hc⟩
    obtain ⟨a,ha⟩ := hA.nonempty
    have hfreq := hA.frequently_cofinite
    rw [Nat.cofinite_eq_atTop] at hfreq
    have hne : (atTop ⊓ 𝓟 A : Filter ℕ).NeBot := frequently_mem_iff_neBot.mp hfreq
    let U : Ultrafilter ℕ := Ultrafilter.of (atTop ⊓ 𝓟 A)
    have hU : (U : Filter ℕ) ≤ atTop ⊓ 𝓟 A := Ultrafilter.of_le _
    have hmem : ∀ᶠ n in U, n ∈ A := le_principal_iff.mp (hU.trans inf_le_right)
    have hs {x y : ℕ} (hx : x ∈ A) (hy : y ∈ A) : c (x+y) = c (a+a) :=
      hc _ (Set.mem_add.mpr ⟨x,hx,y,hy,rfl⟩) _ (Set.mem_add.mpr ⟨a,ha,a,ha,rfl⟩)
    exact ⟨U,hU.trans inf_le_left,_,hmem.mono (fun _ h ↦ hs h h),
      hmem.mono fun _ h ↦ hmem.mono fun _ h' ↦ hs h h'⟩
  · rintro ⟨U,hU,i,hd,hs⟩
    exact extract1199 hU hd hs

/-- Every translated even subsequence satisfies the same opposition law
in sum coordinates, obtained from the affine index map n ↦ 2n+k. -/
theorem shift1199 {c : ℕ → Fin 2}
    (h : ¬ (∃ A : Set ℕ, A.Infinite ∧ ∀ n ∈ (A+A), ∀ m ∈ (A+A), c n = c m))
    {U : Ultrafilter ℕ} (hU : (U : Filter ℕ) ≤ atTop) (k : ℕ) :
    let g (n : ℕ) := c (2*n)
    ∀ᶠ n in U, ∀ᶠ m in U, g (n+m+k) ≠ g (2*n+k) := by
  let V := Ultrafilter.map (fun n ↦ 2*n+k) U
  have hV : (V : Filter ℕ) ≤ atTop := by
    rw [show (V : Filter ℕ) = Filter.map (fun n ↦ 2*n+k) U from Ultrafilter.coe_map _ _]
    apply tendsto_atTop.2
    intro b
    filter_upwards [(eventually_ge_atTop b).filter_mono hU] with n hn
    omega
  have he := opposite1199 h hV
  simp only [V, Ultrafilter.coe_map, eventually_map] at he
  intro g
  filter_upwards [he] with n hn
  filter_upwards [hn] with m hm
  unfold g
  rwa [show 2*(n+m+k) = 2*n+k+(2*m+k) by omega,
       show 2*(2*n+k) = 2*n+k+(2*n+k) by omega]

/-- Every fixed-length segment starting at a sufficiently large doubled
index has its color complement starting a bounded distance to the right
of the original index, even with an arbitrary fixed lower bound on the
offset. The bound is independent of the particular segment. -/
theorem reflect1199 {c : ℕ → Fin 2}
    (h : ¬ (∃ A : Set ℕ, A.Infinite ∧ ∀ n ∈ (A+A), ∀ m ∈ (A+A), c n = c m))
    (r L : ℕ) :
    let g (n : ℕ) := c (2*n)
    ∃ K, ∀ n ≥ K, ∃ i, r ≤ i ∧ i ≤ K ∧ ∀ j ≤ L, g (n+i+j) ≠ g (2*n+j) := by
  intro g
  by_contra! bad
  choose f hf hb using bad
  let P : Ultrafilter ℕ := Ultrafilter.of atTop
  have hP : (P : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  let U := Ultrafilter.map f P
  have hU : (U : Filter ℕ) ≤ atTop := by
    rw [show (U : Filter ℕ) = Filter.map f P from Ultrafilter.coe_map _ _]
    apply tendsto_atTop.2
    intro N
    filter_upwards [(eventually_ge_atTop N).filter_mono hP] with n hn
    exact hn.trans (hf n)
  let W := fun n (j : Fin (L+1)) ↦ g (2*n+j.val)
  obtain ⟨w,hw⟩ : ∃ w, ∀ᶠ n in P, W (f n) = w :=
    Ultrafilter.eventually_exists_iff.mp (Eventually.of_forall fun n ↦ ⟨_,rfl⟩)
  have he : ∀ᶠ n in U, ∀ᶠ m in U, ∀ j : Fin (L+1), g (n+m+j.val) ≠ g (2*n+j.val) := by
    have hp : ∀ᶠ n in U, ∀ j : Fin (L+1), ∀ᶠ m in U, g (n+m+j.val) ≠ g (2*n+j.val) :=
      eventually_all.mpr (fun j ↦ shift1199 h hU j.val)
    exact hp.mono fun _ hx ↦ eventually_all.mpr hx
  simp only [U, Ultrafilter.coe_map, eventually_map] at he
  obtain ⟨n, hn, hn', hnr⟩ :=
    (he.and (hw.and ((eventually_ge_atTop r).filter_mono hP))).exists
  obtain ⟨m, hm, hm', hmn⟩ :=
    (hn.and (hw.and ((eventually_ge_atTop (f n)).filter_mono hP))).exists
  obtain ⟨j, hj, heq⟩ := hb m (f n) (hnr.trans (hf n)) hmn
  let k : Fin (L+1) := ⟨j,by omega⟩
  apply hm k
  exact (show g (f n+f m+k.val) = g (f m+f n+j) by rw [add_comm (f n)]).trans
    (heq.trans (congrFun (hm'.trans hn'.symm) k))

/-- A shift identity restricted to any arithmetic subsequence of the
even coordinates. -/
theorem progression1199 {c : ℕ → Fin 2}
    (h : ¬ (∃ A : Set ℕ, A.Infinite ∧ ∀ n ∈ (A+A), ∀ m ∈ (A+A), c n = c m))
    (a d : ℕ) (hd : 0 < d) {U : Ultrafilter ℕ} (hU : (U : Filter ℕ) ≤ atTop) (k : ℕ) :
    let g (n : ℕ) := c (2*(a+d*n))
    ∀ᶠ n in U, ∀ᶠ m in U, g (n+m+k) ≠ g (2*n+k) := by
  let V := Ultrafilter.map (fun n ↦ d*n) U
  have hV : (V : Filter ℕ) ≤ atTop := by
    rw [show (V : Filter ℕ) = Filter.map (fun n ↦ d*n) U from Ultrafilter.coe_map _ _]
    apply tendsto_atTop.2
    intro b
    filter_upwards [(eventually_ge_atTop b).filter_mono hU] with n hn
    exact hn.trans (Nat.le_mul_of_pos_left n hd)
  have he := shift1199 h hV (a+d*k)
  simp only [V, Ultrafilter.coe_map, eventually_map] at he
  intro g
  filter_upwards [he] with n hn
  filter_upwards [hn] with m hm
  unfold g
  rwa [show a+d*(n+m+k) = d*n+d*m+(a+d*k) by ring,
       show a+d*(2*n+k) = 2*(d*n)+(a+d*k) by ring]

/-- In a counterexample, every sufficiently long constant block of the even
subsequence forces a block at least as long of the opposite color at twice
the starting point. The bounds work uniformly in the length. -/
private theorem expandRuns1199 {c : ℕ → Fin 2}
    (bad : ¬ (∃ A : Set ℕ, A.Infinite ∧ ∀ n ∈ (A+A), ∀ m ∈ (A+A), c n = c m)) :
    let g (n : ℕ) := c (2*n)
    ∃ K, ∀ a ≥ K, ∀ L ≥ 2*K+2, ∀ i : Fin 2,
      (∀ j ≤ L, g (a+j) = i) → ∀ j ≤ L, g (2*a+j) ≠ i := by
  intro g
  obtain ⟨K,hK⟩ := reflect1199 bad 0 1
  refine ⟨K, ?_⟩
  intro a ha L hL i h j hj
  obtain ⟨t,_,ht,hw⟩ := hK (a+j/2) (by omega)
  have he : g (a+j/2+t+j%2) ≠ g (2*(a+j/2)+j%2) := hw (j%2) (by omega)
  rw [show a+j/2+t+j%2 = a+(j/2+t+j%2) by omega,
    show 2*(a+j/2)+j%2 = 2*a+j by omega, h _ (by omega)] at he
  exact he.symm

/-- Thick sets of positions of a fixed color in the even subsequence suffice.
Once a long block occurs far out, reflect the block forced at twice its
position. This gives another copy at a bounded positive displacement.
Hence the color occurs with bounded gaps in the tail, contradicting the
arbitrarily long blocks forced there of the opposite color. -/
theorem evenRuns1199 (c : ℕ → Fin 2) (i : Fin 2)
    (h : ∀ L N : ℕ, ∃ n ≥ N, ∀ a ≤ L, c (2*(n+a)) = i) :
    ∃ A : Set ℕ, A.Infinite ∧ ∀ n ∈ (A+A), ∀ m ∈ (A+A), c n = c m := by
  by_contra bad
  let g (n : ℕ) := c (2*n)
  obtain ⟨K,hK⟩ := expandRuns1199 bad
  let L := 2*K+2
  obtain ⟨T,hT⟩ := reflect1199 bad 1 L
  let P (a : ℕ) := K ≤ a ∧ T ≤ a ∧ ∀ j ≤ L, g (a+j) = i
  have step (a : ℕ) (ha : P a) : ∃ b, a < b ∧ b ≤ a+T ∧ P b := by
    obtain ⟨t,ht,ht',hw⟩ := hT a ha.2.1
    refine ⟨a+t, by omega, by omega, ha.1.trans (by omega), ha.2.1.trans (by omega), ?_⟩
    intro j hj
    have h₁ : g (a+t+j) ≠ g (2*a+j) := hw j hj
    have h₂ : g (2*a+j) ≠ i := hK a ha.1 L le_rfl i ha.2.2 j hj
    omega
  obtain ⟨a,ha,hw⟩ := h L (K+T)
  have syndetic (n : ℕ) : ∃ b, n ≤ b ∧ b ≤ n+(a+T) ∧ P b := by
    induction n with
    | zero => exact ⟨a, by omega, by omega, by omega, by omega, hw⟩
    | succ n ih =>
      obtain ⟨b,hb,hb',hp⟩ := ih
      by_cases he : n = b
      · obtain ⟨d,hd,hd',hdp⟩ := step b hp
        exact ⟨d,by omega,by omega,hdp⟩
      · exact ⟨b,by omega,by omega,hp⟩
  obtain ⟨d,hd,hd'⟩ := h (a+T+L) K
  obtain ⟨b,hb,hb',hp⟩ := syndetic (2*d)
  have he : g (2*d+(b-2*d)) ≠ i := hK d hd (a+T+L) (by unfold L; omega) i hd' _ (by omega)
  rw [Nat.add_sub_of_le hb] at he
  exact he (hp.2.2 0 (Nat.zero_le _))

theorem runs1199 (c : ℕ → Fin 2) (i : Fin 2)
    (h : ∀ L N : ℕ, ∃ n ≥ N, ∀ a : ℕ, a < L → c (n+a) = i) :
    ∃ A : Set ℕ, A.Infinite ∧ ∀ n ∈ (A+A), ∀ m ∈ (A+A), c n = c m := by
  apply evenRuns1199 c i
  intro L N
  obtain ⟨n,hn,hw⟩ := h (2*L+3) (2*N)
  refine ⟨n/2+1, by omega, fun a ha ↦ ?_⟩
  rw [show 2*(n/2+1+a) = n+(2*(n/2+1+a)-n) by omega]
  exact hw _ (by omega)

attribute [local instance] Ultrafilter.addSemigroup

/-- Continuous finite-valued observations on ultrafilters are almost surely
constant at the observed value when sampled at principal ultrafilters. -/
theorem observe1199 (f : Ultrafilter ℕ → Fin 2) (hf : Continuous f)
    (p : Ultrafilter ℕ) : ∀ᶠ n in p, f (pure n) = f p := by
  have h := (hf.tendsto p).comp (Ultrafilter.tendsto_pure_self p)
  rw [nhds_discrete] at h
  exact tendsto_pure.mp h

/-- A coordinate records a strictly positive speed and a nonnegative offset.
Only the doubling map on speeds will be needed. -/
abbrev Space1199 := ℕ × ℕ → Fin 2

noncomputable def move1199 (p : Ultrafilter ℕ) (x : Space1199) (u : ℕ × ℕ) : Fin 2 :=
  Ultrafilter.extend (fun n ↦ x (u.1, u.2 + (u.1+1)*n)) p

theorem moveCont1199 (x : Space1199) : Continuous (fun p ↦ move1199 p x) :=
  continuous_pi fun _ ↦ continuous_ultrafilter_extend _

theorem movePure1199 (n : ℕ) (x : Space1199) (u : ℕ × ℕ) :
    move1199 (pure n) x u = x (u.1, u.2 + (u.1+1)*n) :=
  ultrafilter_extend_pure (fun m ↦ x (u.1, u.2 + (u.1+1)*m)) n

theorem moveEvent1199 (p : Ultrafilter ℕ) (x : Space1199) (u : ℕ × ℕ) :
    ∀ᶠ n in p, x (u.1, u.2 + (u.1+1)*n) = move1199 p x u := by
  have h := observe1199 (fun q ↦ move1199 q x u)
    ((continuous_apply u).comp (moveCont1199 x)) p
  simpa only [movePure1199] using h

theorem moveAdd1199 (p q : Ultrafilter ℕ) (x : Space1199) :
    move1199 (p+q) x = move1199 p (move1199 q x) := by
  funext u
  have h := moveEvent1199 (p+q) x u
  rw [Ultrafilter.eventually_add] at h
  obtain ⟨n,hn,hn'⟩ := (h.and (moveEvent1199 p (move1199 q x) u)).exists
  obtain ⟨m,hm,hm'⟩ := (hn.and (moveEvent1199 q x (u.1,u.2+(u.1+1)*n))).exists
  rw [← hm, ← hn', ← hm', mul_add, ← add_assoc]

/-- The pointwise color swap. -/
def swap1199 (x : Space1199) : Space1199 := fun u ↦ (x u).rev

theorem swapCont1199 : Continuous swap1199 := by
  have h : Continuous (Fin.rev : Fin 2 → Fin 2) := continuous_of_discreteTopology
  exact continuous_pi fun u ↦ h.comp (continuous_apply u)

theorem swapInv1199 : Function.Involutive swap1199 :=
  fun _ ↦ funext fun _ ↦ Fin.rev_rev _

theorem swapFix1199 (x : Space1199) : swap1199 x ≠ x := by
  intro he
  have h : (x (0,0)).rev = x (0,0) := congrFun he (0,0)
  generalize x (0,0) = i at h
  fin_cases i <;> contradiction

theorem swapMove1199 (p : Ultrafilter ℕ) (x : Space1199) :
    move1199 p (swap1199 x) = swap1199 (move1199 p x) := by
  funext u
  obtain ⟨n,hn,hn'⟩ := ((moveEvent1199 p (swap1199 x) u).and (moveEvent1199 p x u)).exists
  exact hn.symm.trans (congrArg Fin.rev hn')

/-- Select the coordinates with doubled speed. -/
def speed1199 (x : Space1199) : Space1199 := fun u ↦ x (2*u.1+1,u.2)

/-- The base point records the even positions of the coloring. -/
def base1199 (c : ℕ → Fin 2) : Space1199 := fun u ↦ c (2*u.2)

/-- The affine opposition law holds simultaneously at all coordinates
of the orbit of the base point under any free ultrafilter. -/
theorem baseOpp1199 {c : ℕ → Fin 2}
    (bad : ¬ (∃ A : Set ℕ, A.Infinite ∧ ∀ n ∈ (A+A), ∀ m ∈ (A+A), c n = c m))
    (p : Ultrafilter ℕ) (hp : (p : Filter ℕ) ≤ atTop) :
    move1199 (p+p) (base1199 c) = swap1199 (speed1199 (move1199 p (base1199 c))) := by
  funext u
  have h := moveEvent1199 (p+p) (base1199 c) u
  rw [Ultrafilter.eventually_add] at h
  obtain ⟨n,hn,hn',hb⟩ := (h.and ((moveEvent1199 p (base1199 c) (2*u.1+1,u.2)).and
    (progression1199 bad u.2 (u.1+1) (by omega) hp 0))).exists
  obtain ⟨m,hm,hm'⟩ := (hn.and hb).exists
  have hne : move1199 (p+p) (base1199 c) u ≠ move1199 p (base1199 c) (2*u.1+1,u.2) := by
    rw [← hm, ← hn']
    simp only [base1199, Nat.add_zero] at hm' ⊢
    rwa [show (2*u.1+1+1)*n = (u.1+1)*(2*n) by ring]
  exact (show ∀ a b : Fin 2, a ≠ b → a = b.rev by decide) _ _ hne

/-- Choose a closed minimal left ideal of βℕ inside the free ultrafilters.
In particular it contains an idempotent, and from any of its elements
we can reach any other element by adding on the left. -/
private theorem ideal1199 :
    ∃ L : Set (Ultrafilter ℕ), IsCompact L ∧
      (∀ p ∈ L, (p : Filter ℕ) ≤ atTop) ∧
      (∀ q p, p ∈ L → q + p ∈ L) ∧
      (∀ p ∈ L, ∀ r ∈ L, ∃ q, q + p = r) ∧
      ∃ p ∈ L, p + p = p := by
  let S : Set (Set (Ultrafilter ℕ)) := {L | IsClosed L ∧ L.Nonempty ∧
    ∀ q p, p ∈ L → q + p ∈ L}
  let F : Set (Ultrafilter ℕ) := {p | (p : Filter ℕ) ≤ atTop}
  have hF : F ∈ S := by
    refine ⟨?_, ⟨Ultrafilter.of atTop, Ultrafilter.of_le _⟩, ?_⟩
    · have eqF : F = ⋂ s ∈ (atTop : Filter ℕ), {p : Ultrafilter ℕ | s ∈ p} := by
        ext p
        rw [Set.mem_iInter₂]
        exact ⟨fun h s hs ↦ h hs, fun h _ hs ↦ h _ hs⟩
      rw [eqF]
      exact isClosed_iInter fun s ↦ isClosed_iInter fun _ ↦ ultrafilter_isClosed_basic s
    · intro q p hp
      change ((q + p : Ultrafilter ℕ) : Filter ℕ) ≤ atTop
      apply tendsto_id'.mp
      apply tendsto_atTop.2
      intro N
      change ∀ᶠ n in (q + p : Ultrafilter ℕ), N ≤ n
      rw [Ultrafilter.eventually_add]
      exact Eventually.of_forall fun n ↦
        ((eventually_ge_atTop N).filter_mono hp).mono fun m hm ↦ hm.trans (Nat.le_add_left _ _)
  have hz : ∀ c ⊆ S, IsChain (· ⊆ ·) c → c.Nonempty → ∃ B ∈ S, ∀ L ∈ c, B ⊆ L := by
    intro c hcs hcc hcn
    have : Nonempty c := hcn.coe_sort
    refine ⟨⋂₀ c, ⟨isClosed_sInter fun _ ht ↦ (hcs ht).1, ?_, ?_⟩,
      fun _ ht ↦ Set.sInter_subset_of_mem ht⟩
    · exact IsCompact.nonempty_sInter_of_directed_nonempty_isCompact_isClosed
        (IsChain.directedOn hcc.symm) (fun _ ht ↦ (hcs ht).2.1)
        (fun _ ht ↦ (hcs ht).1.isCompact) fun _ ht ↦ (hcs ht).1
    · exact fun q p hp ↦ Set.mem_sInter.mpr fun t ht ↦
        (hcs ht).2.2 q p (Set.mem_sInter.mp hp t ht)
  obtain ⟨L, hl, hm⟩ := zorn_superset_nonempty S hz F hF
  obtain ⟨hc, hn, ha⟩ := hm.prop
  refine ⟨L, hc.isCompact, fun _ hp ↦ hl hp, ha, ?_,
    exists_idempotent_in_compact_add_subsemigroup Ultrafilter.continuous_add_left
      L hn hc.isCompact (fun q _ p hp ↦ ha q p hp)⟩
  intro p hp r hr
  have eqL : Set.range (· + p) = L := by
    apply hm.eq_of_subset
    · refine ⟨(isCompact_range (Ultrafilter.continuous_add_left p)).isClosed,
        Set.range_nonempty _, ?_⟩
      rintro q _ ⟨t, rfl⟩
      exact ⟨q + t, add_assoc q t p⟩
    · rintro _ ⟨q, rfl⟩
      exact ha q p hp
  change r ∈ Set.range (· + p)
  rwa [eqL]

/-- The image of the left ideal in the orbit of x is compact and invariant.
The opposition law forces the image to be disjoint from its J-translate. -/
theorem mini1199 {X : Type} [TopologicalSpace X] [T2Space X]
    (A : Ultrafilter ℕ → X → X) (hc : ∀ x : X, Continuous (fun p ↦ A p x))
    (ha : ∀ p q x, A (p+q) x = A p (A q x)) (J Δ : X → X)
    (hj : ∀ p x, A p (J x) = J (A p x))
    (hi : Function.Involutive J) (hf : ∀ x, J x ≠ x)
    (hd : ∀ x, Δ (J x) = J (Δ x)) (x : X)
    (he : ∀ p : Ultrafilter ℕ, (p : Filter ℕ) ≤ atTop → A (p+p) x = J (Δ (A p x))) :
    ∃ M : Set X, M.Nonempty ∧ IsCompact M ∧
      (∀ y ∈ M, ∃ p : Ultrafilter ℕ, (p : Filter ℕ) ≤ atTop ∧ A p x = y) ∧
      (∀ p y, y ∈ M → A p y ∈ M) ∧ (∀ y ∈ M, J y ∉ M) := by
  obtain ⟨L, hL, hfree, hleft, hreach, e, heL, hee⟩ := ideal1199
  let M : Set X := (fun p ↦ A p x) '' L
  have hM (p : Ultrafilter ℕ) (y : X) (hy : y ∈ M) : A p y ∈ M := by
    obtain ⟨q, hq, rfl⟩ := hy
    exact ⟨p+q, hleft p q hq, ha p q x⟩
  refine ⟨M, ⟨A e x, e, heL, rfl⟩, hL.image (hc x), ?_, hM, ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    exact ⟨p, hfree p hp, rfl⟩
  rintro _ ⟨p, hp, rfl⟩ hjp
  -- Transfer the overlap to the image of the idempotent e.
  obtain ⟨q, hq⟩ := hreach p hp e heL
  have hjm := hM q _ hjp
  change A q (J (A p x)) ∈ M at hjm
  rw [hj, ← ha, hq] at hjm
  obtain ⟨u, hu, hux⟩ := hjm
  obtain ⟨r, hr⟩ := hreach e heL u hu
  have hue : u + e = u := by rw [← hr, add_assoc, hee]
  change A u x = J (A e x) at hux
  have hfix := he e (hfree e heL)
  rw [hee] at hfix
  have swap := he u (hfree u hu)
  rw [ha, hux, hj, ← ha, hue, hux, hi, hd, ← hfix] at swap
  exact hf _ swap.symm

/-- A free continuous involution on a profinite space admits a clopen choice of
one point per orbit. A prescribed compact set meeting every orbit at most once
can be required to lie on the zero side. -/
theorem clopen1199 {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [TotallyDisconnectedSpace X] (J : X → X) (hJ : Continuous J)
    (hI : Function.Involutive J) (hfix : ∀ x, J x ≠ x) (M : Set X)
    (hM : IsCompact M) (hd : ∀ x ∈ M, J x ∉ M) :
    ∃ G : X → Fin 2, Continuous G ∧ (∀ x, G (J x) ≠ G x) ∧ (∀ x ∈ M, G x = 0) := by
  classical
  let patch (S : Set X) := ∃ U : Set X, IsClopen U ∧ (∀ x ∈ U, J x ∉ U) ∧
    (∀ x ∈ S, x ∈ U ∨ J x ∈ U)
  -- Give priority to the first patch on every orbit it meets.
  have merge {S T : Set X} (hs : patch S) (ht : patch T) : patch (S ∪ T) := by
    obtain ⟨U,hU,hu,hs⟩ := hs
    obtain ⟨V,hV,hv,ht⟩ := ht
    refine ⟨U ∪ (V \ (J ⁻¹' U)), hU.union (hV.diff (hU.preimage hJ)), ?_, ?_⟩
    · intro x hx hJx
      rcases hx with hx | ⟨hx,hxu⟩ <;> rcases hJx with hy | ⟨hy,hyu⟩
      · exact hu x hx hy
      · exact hyu (show J (J x) ∈ U by rwa [hI x])
      · exact hxu hy
      · exact hv x hx hy
    · intro x hx
      by_cases hxU : x ∈ U
      · exact Or.inl (Or.inl hxU)
      by_cases hyU : J x ∈ U
      · exact Or.inr (Or.inl hyU)
      rcases hx with hx | hx
      · exact ((hs x hx).elim hxU hyU).elim
      rcases ht x hx with hv | hv
      · exact Or.inl (Or.inr ⟨hv,hyU⟩)
      · exact Or.inr (Or.inr ⟨hv,show J (J x) ∉ U by rwa [hI x]⟩)
  have cover : patch Set.univ := by
    refine isCompact_univ.induction_on (p := patch) ?_ ?_ (fun _ _ ↦ merge) ?_
    · exact ⟨∅, isClopen_empty, by simp, by simp⟩
    · rintro S T hST ⟨U,hU,hu,ht⟩
      exact ⟨U,hU,hu,fun x hx ↦ ht x (hST hx)⟩
    · intro x _
      obtain ⟨U,hU,hx,hy⟩ := exists_isClopen_of_totally_separated (hfix x).symm
      have hc := hU.diff (hU.preimage hJ)
      refine ⟨U \ (J ⁻¹' U), mem_nhdsWithin_of_mem_nhds (hc.isOpen.mem_nhds ⟨hx,hy⟩),
        _,hc,fun z hz hz' ↦ hz.2 hz'.1,fun z hz ↦ Or.inl hz⟩
  -- Use a clopen neighborhood of M to override the choice on the prescribed orbits.
  obtain ⟨V,hV,hMV,hVM⟩ := exists_clopen_of_closed_subset_open hM.isClosed
    (hM.isClosed.preimage hJ).isOpen_compl (fun x hx ↦ hd x hx)
  obtain ⟨U,hU,hu,hcov⟩ := cover
  let C := (V \ (J ⁻¹' V)) ∪ (U \ (J ⁻¹' (V \ (J ⁻¹' V))))
  have hv := hV.diff (hV.preimage hJ)
  have hc : IsClopen C := hv.union (hU.diff (hv.preimage hJ))
  refine ⟨fun x ↦ if x ∈ C then 0 else 1, ?_, ?_, ?_⟩
  · apply Continuous.if _ continuous_const continuous_const
    change ∀ a ∈ frontier C, (0 : Fin 2) = 1
    simp [hc.frontier_eq]
  · intro x
    have hx := hcov x (Set.mem_univ x)
    have hy := hu x
    simp only [C, Set.mem_union, Set.mem_sdiff, Set.mem_preimage, hI x]
    split_ifs <;> first | decide | tauto
  · intro x hx
    have hy : J x ∉ V := fun he ↦ hVM he (show J (J x) ∈ M by rwa [hI x])
    exact if_pos (Or.inl ⟨hMV hx,hy⟩)

/-- On the orbit of the base point, doubling the speed is the same as
doubling the sampling variable. -/
theorem speedMove1199 (p : Ultrafilter ℕ) (c : ℕ → Fin 2) :
    move1199 (Ultrafilter.map (fun n ↦ 2*n) p) (base1199 c) =
      speed1199 (move1199 p (base1199 c)) := by
  funext u
  have h := moveEvent1199 (Ultrafilter.map (fun n ↦ 2*n) p) (base1199 c) u
  simp only [Ultrafilter.coe_map, eventually_map] at h
  obtain ⟨n,hn,hn'⟩ := (h.and (moveEvent1199 p (base1199 c) (2*u.1+1,u.2))).exists
  unfold speed1199
  rw [← hn, ← hn']
  simp only [base1199, show (2*u.1+1+1)*n = (u.1+1)*(2*n) by ring]

/-- If a continuous observation vanishes along a full orbit of a free
ultrafilter translate, it contains arbitrarily late arbitrarily long
runs of zeros at principal ultrafilters. -/
theorem orbitRuns1199 {f : Ultrafilter ℕ → Fin 2} (hf : Continuous f)
    (p : Ultrafilter ℕ) (hp : (p : Filter ℕ) ≤ atTop)
    (h : ∀ q : Ultrafilter ℕ, f (q+p) = 0) (L N : ℕ) :
    ∃ n ≥ N, ∀ a : ℕ, a < L → f (pure (n+a)) = 0 := by
  have he (a : ℕ) : ∀ᶠ n in p, f (pure (n+a)) = 0 := by
    have e := observe1199 f hf ((pure a : Ultrafilter ℕ)+p)
    rw [h, Ultrafilter.eventually_add] at e
    change ∀ᶠ n in p, f (pure (a+n)) = 0 at e
    simpa only [add_comm a] using e
  have he' : ∀ᶠ n in p, ∀ a ∈ Finset.range L, f (pure (n+a)) = 0 :=
    (eventually_all_finset _).mpr fun a _ ↦ he a
  obtain ⟨n,hn,hn'⟩ := (((eventually_ge_atTop N).filter_mono hp).and he').exists
  exact ⟨n, hn, fun a ha ↦ hn' a (Finset.mem_range.mpr ha)⟩

/-- In a counterexample the binary code of the orbit would inherit the
same opposition law. This is impossible for a code admitting long runs. -/
theorem solution :
    ∀ c : ℕ → Fin 2, ∃ A : Set ℕ, A.Infinite ∧ ∀ n ∈ (A+A), ∀ m ∈ (A+A), c n = c m := by
  intro c
  by_contra bad
  obtain ⟨M,⟨y,hy⟩,hcomp,hreach,hinv,hdis⟩ := mini1199 move1199 moveCont1199
    moveAdd1199 swap1199 speed1199 swapMove1199 swapInv1199 swapFix1199
    (fun _ ↦ rfl) (base1199 c) (baseOpp1199 bad)
  obtain ⟨p,hp,he⟩ := hreach y hy
  obtain ⟨G,hG,hopp,hzero⟩ :=
    clopen1199 swap1199 swapCont1199 swapInv1199 swapFix1199 M hcomp hdis
  let f := fun q ↦ G (move1199 q (base1199 c))
  have hf : Continuous f := hG.comp (moveCont1199 _)
  have hz (q : Ultrafilter ℕ) : f (q+p) = 0 := by
    unfold f
    rw [moveAdd1199, he]
    exact hzero _ (hinv _ _ hy)
  obtain ⟨q,hq,i,hd,hs⟩ := criterion1199.mp
    (runs1199 (fun n ↦ f (pure n)) 0 (orbitRuns1199 hf p hp hz))
  have hs' : f (q+q) = i := by
    have e := observe1199 f hf (q+q)
    rw [Ultrafilter.eventually_add] at e
    obtain ⟨n,hn,hn'⟩ := (e.and hs).exists
    obtain ⟨m,hm,hm'⟩ := (hn.and hn').exists
    exact hm.symm.trans hm'
  have hd' : f (Ultrafilter.map (fun n ↦ 2*n) q) = i := by
    have e := observe1199 f hf (Ultrafilter.map (fun n ↦ 2*n) q)
    simp only [Ultrafilter.coe_map, eventually_map] at e
    obtain ⟨n,hn,hn'⟩ := (e.and hd).exists
    rw [two_mul] at hn
    exact hn.symm.trans hn'
  unfold f at hs' hd'
  rw [baseOpp1199 bad q hq] at hs'
  rw [speedMove1199] at hd'
  exact hopp _ (hs'.trans hd'.symm)

end OpenProblemsAttempt
