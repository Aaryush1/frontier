import FormalConjectures.ErdosProblems.«1199»
/-! Ultrafilter, finite-word and recurrence criteria for Erdős 1199. -/
namespace OpenProblemsAttempt
open Filter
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
/-- A long constant run therefore forces the opposite color near twice
the starting position. -/
theorem block1199 {c : ℕ → Fin 2}
    (h : ¬ (∃ A : Set ℕ, A.Infinite ∧ ∀ n ∈ (A+A), ∀ m ∈ (A+A), c n = c m))
    (r j : ℕ) :
    let g (n : ℕ) := c (2*n)
    ∃ K, ∀ n ≥ K, ∀ b : Fin 2, (∀ k ≤ K, g (n+r+k) = b) → g (2*n+j) ≠ b := by
  intro g
  obtain ⟨K,hK⟩ := reflect1199 h r j
  refine ⟨K+j, fun n hn b hb he ↦ ?_⟩
  obtain ⟨i,hi,hik,hw⟩ := hK n (by omega)
  apply hw j le_rfl
  change g (n+i+j) = g (2*n+j)
  rw [he, show n+i+j=n+r+(i-r+j) by omega]
  exact hb _ (by omega)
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

/-- Every return ultrafilter in a hypothetical counterexample would
toggle the whole sequence when dilated by two. -/
private theorem toggle1199 {c : ℕ → Fin 2}
    (h : ¬ (∃ A : Set ℕ, A.Infinite ∧ ∀ n ∈ (A+A), ∀ m ∈ (A+A), c n = c m))
    (a d : ℕ) (hd : 0 < d) {U : Ultrafilter ℕ} (hU : (U : Filter ℕ) ≤ atTop) :
    let g (n : ℕ) := c (2*(a+d*n))
    (∀ k, ∀ᶠ n in U, g (n+k) = g k) → ∀ k, ∀ᶠ n in U, g (2*n+k) ≠ g k := by
  intro g hrecur k
  have he : ∀ᶠ n in U, ∀ᶠ m in U, g (n+m+k) ≠ g (2*n+k) := progression1199 h a d hd hU k
  filter_upwards [he,hrecur k] with n hn hn'
  obtain ⟨m,hm,hm'⟩ := (hn.and (hrecur (n+k))).exists
  rw [show n+m+k = m+(n+k) by omega,hm',hn'] at hm
  exact Ne.symm hm

/-- If every finite prefix of one arithmetic subsequence of c(2n)
appears again arbitrarily far to the right, then c admits an infinite
monochromatic sumset. Use the same return ultrafilter twice. A dilation
of it must toggle colors, yet two such toggles act identically. -/
theorem recurrent1199 {c : ℕ → Fin 2} (a d : ℕ) (hd : 0 < d)
    (hr : ∀ N : ℕ, ∃ m ≥ N, ∀ k ≤ N, c (2*(a+d*(m+k))) = c (2*(a+d*k))) :
    ∃ A : Set ℕ, A.Infinite ∧ ∀ n ∈ (A+A), ∀ m ∈ (A+A), c n = c m := by
  by_contra h
  let g (n : ℕ) := c (2*(a+d*n))
  choose f hf hmatch using hr
  let P : Ultrafilter ℕ := Ultrafilter.of atTop
  have hP : (P : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  let U := Ultrafilter.map f P
  have hU : (U : Filter ℕ) ≤ atTop := by
    rw [show (U : Filter ℕ) = Filter.map f P from Ultrafilter.coe_map _ _]
    apply tendsto_atTop.2
    intro N
    filter_upwards [(eventually_ge_atTop N).filter_mono hP] with n hn
    exact hn.trans (hf n)
  have hu (k : ℕ) : ∀ᶠ n in U, g (n+k) = g k := by
    simp only [U, Ultrafilter.coe_map, eventually_map]
    filter_upwards [(eventually_ge_atTop k).filter_mono hP] with n hn
    exact hmatch n k hn
  let V : Ultrafilter ℕ := (· + ·) <$> U <*> U
  have hV : (V : Filter ℕ) ≤ atTop := by
    unfold atTop
    apply le_iInf
    intro N
    apply le_principal_iff.mpr
    change ∀ᶠ n in U, ∀ᶠ m in U, N ≤ n + m
    filter_upwards [(eventually_ge_atTop N).filter_mono hU] with n hn
    exact Eventually.of_forall fun _ ↦ by omega
  have hv (k : ℕ) : ∀ᶠ n in V, g (n+k) = g k := by
    change ∀ᶠ n in U, ∀ᶠ m in U, g (n+m+k) = g k
    filter_upwards [hu k] with n hn
    filter_upwards [hu (n+k)] with m hm
    rwa [show n+m+k = m+(n+k) by omega,hm]
  have hflip (k : ℕ) : ∀ᶠ n in U, g (2*n+k) ≠ g k := toggle1199 h a d hd hU hu k
  have hdouble : ∀ᶠ n in U, ∀ᶠ m in U, g (2*(n+m)+0) ≠ g 0 :=
    toggle1199 h a d hd hV hv 0
  obtain ⟨n,hn,hn'⟩ := (hdouble.and (hflip 0)).exists
  obtain ⟨m,hm,hm'⟩ := (hn.and (hflip (2*n+0))).exists
  rw [show 2*(n+m)+0 = 2*m+(2*n+0) by omega] at hm
  omega

/-- Return of an initial word up to a global color swap already entails
an exact return. If two successive long returns both flip colors, add
their offsets. -/
private theorem return1199 (g : ℕ → Fin 2)
    (hr : ∀ N : ℕ, ∃ m ≥ N,
      (∀ k ≤ N, g (m+k) = g k) ∨ (∀ k ≤ N, g (m+k) ≠ g k)) :
    ∀ N : ℕ, ∃ m ≥ N, ∀ k ≤ N, g (m+k) = g k := by
  intro N
  obtain ⟨a,ha,he|he⟩ := hr N
  · exact ⟨a,ha,he⟩
  obtain ⟨b,hb,hf|hf⟩ := hr (a+N)
  · exact ⟨b,by omega,fun k hk ↦ hf k (by omega)⟩
  refine ⟨b+a,by omega,fun k hk ↦ ?_⟩
  have hn := he k hk
  have hm := hf (a+k) (by omega)
  rw [add_assoc]
  omega

/-- It even suffices to have a recurrent sequence of equality marks
between consecutive terms of one arithmetic subsequence. -/
theorem differences1199 {c : ℕ → Fin 2} (a d : ℕ) (hd : 0 < d)
    (hr : let g (n : ℕ) := c (2*(a+d*n))
          ∀ N : ℕ, ∃ m ≥ N, ∀ k < N,
            (g (m+k+1) = g (m+k) ↔ g (k+1) = g k)) :
    ∃ A : Set ℕ, A.Infinite ∧ ∀ n ∈ (A+A), ∀ m ∈ (A+A), c n = c m := by
  let g (n : ℕ) := c (2*(a+d*n))
  refine recurrent1199 a d hd (return1199 g ?_)
  intro N
  obtain ⟨m,hm,he⟩ := hr N
  have hstep (k : ℕ) (hk : k ≤ N) : g (m+k) = g k ↔ g m = g 0 := by
    induction k with
    | zero => simp
    | succ k ih =>
      have h₁ := ih (by omega)
      have h₂ : g (m+k+1) = g (m+k) ↔ g (k+1) = g k := he k (by omega)
      rw [← add_assoc]
      omega
  by_cases h : g m = g 0
  · exact ⟨m,hm,.inl (fun k hk ↦ (hstep k hk).mpr h)⟩
  · exact ⟨m,hm,.inr (fun k hk ↦ fun e ↦ h ((hstep k hk).mp e))⟩

/-- In a counterexample arbitrarily many disjoint copies of a prescribed
short complement must occur within a bounded window around the half
index. The window size depends only on the length and number of copies. -/
theorem copies1199 {c : ℕ → Fin 2}
    (h : ¬ (∃ A : Set ℕ, A.Infinite ∧ ∀ n ∈ (A+A), ∀ m ∈ (A+A), c n = c m))
    (L M : ℕ) :
    let g (n : ℕ) := c (2*n)
    ∃ K, ∀ n ≥ K, ∃ s : Finset ℕ, s.card = M ∧
      (∀ i ∈ s, i ≤ K ∧ ∀ j ≤ L, g (n+i+j) ≠ g (2*n+j)) ∧
      ∀ i ∈ s, ∀ k ∈ s, i < k → i+L < k := by
  intro g
  induction M with
  | zero => exact ⟨0,fun _ _ ↦ ⟨∅,by simp⟩⟩
  | succ M ih =>
    obtain ⟨K,hK⟩ := ih
    obtain ⟨T,hT⟩ := reflect1199 h (K+L+1) L
    refine ⟨K+T, fun n hn ↦ ?_⟩
    obtain ⟨s,hs,hp,hsep⟩ := hK n (by omega)
    obtain ⟨t,ht,ht',hword⟩ := hT n (by omega)
    have hnew : t ∉ s := fun hmem ↦ by have := (hp t hmem).1; omega
    refine ⟨insert t s,by rw [Finset.card_insert_of_notMem hnew,hs],?_,?_⟩
    · intro i hi
      rcases Finset.mem_insert.mp hi with rfl|hsi
      · exact ⟨by omega,hword⟩
      · exact ⟨(hp i hsi).1.trans (by omega),(hp i hsi).2⟩
    · intro i hi k hk hik
      rcases Finset.mem_insert.mp hi with rfl|hsi
      · rcases Finset.mem_insert.mp hk with rfl|hsk
        · omega
        · have := (hp k hsk).1
          omega
      · rcases Finset.mem_insert.mp hk with rfl|hsk
        · have := (hp i hsi).1
          omega
        exact hsep i hsi k hsk hik
end OpenProblemsAttempt
