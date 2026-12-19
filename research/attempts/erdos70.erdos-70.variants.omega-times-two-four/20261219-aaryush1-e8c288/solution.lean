import FormalConjectures.ErdosProblems.«70»

/-!
# Two infinite increasing rows for a coloring of triples of reals

The relation follows from A. Jones, "Partitioning triples and partially
ordered sets", Proc. Amer. Math. Soc. 136 (2008), doi:10.1090/S0002-9939-07-09170-8.
The approach here follows the countably supported ultrafilter and block
arguments in Open Math Agents, especially @avivorly's PR 37098 and
@hafidh561's PR 167249. That work credits G1 and g5 for the two cases
and interleaved selection. We consulted their mathematical outlines
and lemma interfaces, then wrote separate proofs for the Frontier pin.

* Prove a finite-color theorem for pairs with countably many exceptions
  above each vertex. Maximize the excludable colors directly, then use
  only countably many rounds of sampling over finite tests.
* Use the same two-row selection principle for pairs and triples.
  If two rows are impossible, almost every external point sees blue
  on any fixed countably supported left-limit pair.
* Build finite blocks of increasing size keeping uncountably many future
  points on both sides. A filter on the disjoint union of the blocks
  discards sets of bounded width. A blue triple limit would yield a blue
  four-set by doubling the first point in its block. Thus all eight
  row patterns are red and a single diagonal selection suffices.

See https://github.com/lefttosolve2/open-math-agents/pull/37098 and
https://github.com/lefttosolve2/open-math-agents/pull/167249.
-/
namespace OpenProblemsAttempt
noncomputable section
open Set Ordinal Cardinal Filter Classical

def Rows (s : Set ℝ) (a b : ℕ → ℝ) : Prop :=
  StrictMono a ∧ StrictMono b ∧ (∀ i j, a i < b j) ∧ range a ∪ range b ⊆ s

def PairRows (s : Set ℝ) (p : ℝ → ℝ → Prop) : Prop :=
  ∃ a b, Rows s a b ∧ ∀ x ∈ range a ∪ range b, ∀ y ∈ range a ∪ range b, x < y → p x y

def Rich (s : Set ℝ) (p : ℝ → ℝ → Prop) : Prop :=
  ∀ t ⊆ s, ¬t.Countable → ∃ x ∈ t, ¬{y ∈ t | x < y ∧ p x y}.Countable

def LeftAt (C : Set ℝ) (F : Ultrafilter ℝ) (z : ℝ) : Prop :=
  C ∈ F ∧ ∀ a < z, Ioo a z ∈ F

def Mixed (p q : ℝ → ℝ → ℝ → Prop) (a b : ℕ → ℝ) : Prop :=
  (∀ i j k, i < j → p (b i) (b j) (a k)) ∧
  (∀ i j k, j < k → q (b i) (a j) (a k))

def Interleave : Prop := ∀ (p q : ℝ → ℝ → ℝ → Prop)
    (C T : Set ℝ) (F : Ultrafilter ℝ) (z : ℝ),
    C.Countable → LeftAt C F z → ¬ T.Countable →
    (∀ b ∈ T, ∀ᶠ x in F, ∀ᶠ y in F, q b x y) →
    (∀ D : Finset ℝ, (D : Set ℝ) ⊆ C →
      Rich T (fun b b' => (∀ x ∈ D, p b b' x) ∧ ∀ᶠ x in F, p b b' x)) →
    ∃ a b : ℕ → ℝ, StrictMono a ∧ StrictMono b ∧ range a ⊆ C ∧ range b ⊆ T ∧ Mixed p q a b

def Regularize : Prop := ∀ (K : Type) [Finite K] (s : Set ℝ) (p : K → ℝ → ℝ → Prop),
    ¬s.Countable →
    (∀ x ∈ s, {y ∈ s | x < y ∧ ¬∃ c, p c x y}.Countable) →
    ∃ (t : Set ℝ) (g : ℝ → ℝ → Option K) (J : Set (Option K)),
      t ⊆ s ∧ ¬t.Countable ∧ (∀ x y, g x y = g y x) ∧
      (∀ x ∈ t, {y ∈ t | x < y ∧ g x y ∈ J}.Countable) ∧
      ∀ c ∉ J, Rich t (fun x y => g x y = c) ∧
        ∃ k, ∀ x ∈ t, ∀ y ∈ t, x < y → g x y = c → p k x y

def Binary : Prop := ∀ (K : Type) [Finite K] (s : Set ℝ) (p : K → ℝ → ℝ → Prop),
    ¬s.Countable →
    (∀ x ∈ s, {y ∈ s | x < y ∧ ¬∃ c, p c x y}.Countable) →
    ∃ c, PairRows s (p c)

variable {K : Type}

def Available (s : Set ℝ) (g : ℝ → ℝ → K) (J : Set K) (D C E : Set ℝ) (z : ℝ) : Prop :=
  z ∈ s ∧ ∃ F : Ultrafilter ℝ,
    C ∩ s ∈ F ∧
    (∀ a < z, Ioc a z ∈ F) ∧
    (∀ d ∈ D, ∀ᶠ x in F, g d x = g d z) ∧
    ∀ y ∈ s, z < y → y ∉ E → ∀ᶠ x in F, g x y ∉ J

def CanAvoid (s : Set ℝ) (g : ℝ → ℝ → K) (J : Set K) : Prop :=
  ∀ D : Set ℝ, D.Countable →
    ¬ {z | ∃ C E : Set ℝ, C.Countable ∧ E.Countable ∧ Available s g J D C E z}.Countable

def Approximate : Prop := ∀ (K : Type) [Finite K] (s : Set ℝ) (g : ℝ → ℝ → K)
    (J : Set K), CanAvoid s g J → ∀ D E : Set ℝ, D.Countable → E.Countable →
    ∃ (z : ℝ) (B W : Set ℝ), z ∈ s ∧ z ∉ W ∧ D ⊆ B ∧ E ⊆ W ∧ B.Countable ∧ W.Countable ∧
      ∀ a < z, ∀ T : Finset ℝ, (T : Set ℝ) ⊆ B →
        ∃ w ∈ Ioo a z, Available s g J T B W w ∧ ∀ d ∈ T, g d w = g d z


/-- A sequence realizing a triple filter limit at strictly increasing stages.
Each step imposes only finitely many conditions. A pair condition becomes
active when its first point is good, and similarly for a triple. -/
theorem select_stages {A : Type} (F : Filter A) [F.NeBot] (stage : A → ℕ)
    (hf : Tendsto stage F atTop) (q : A → A → A → Prop)
    (h : ∀ᶠ x in F, ∀ᶠ y in F, ∀ᶠ z in F, q x y z) :
    ∃ f : ℕ → A, StrictMono (stage ∘ f) ∧
      ∀ i j k, i < j → j < k → q (f i) (f j) (f k) := by
  classical
  let Q (x y : A) := ∀ᶠ z in F, q x y z
  let P (x : A) := ∀ᶠ y in F, Q x y
  have extend (s : Finset A) :
      ∃ z, P z ∧ ∀ x ∈ s, stage x < stage z ∧ (P x → Q x z) ∧
        ∀ y ∈ s, Q x y → q x y z := by
    apply Filter.Eventually.exists (f := F)
    refine h.and ((eventually_all_finset s).2 fun x _ => ?_)
    refine (hf.eventually (eventually_gt_atTop (stage x))).and (Eventually.and ?_ ?_)
    · by_cases hx : P x
      · exact Eventually.mono (show ∀ᶠ z in F, Q x z from hx) fun _ hz _ => hz
      · exact Eventually.of_forall fun _ hx' => (hx hx').elim
    · refine (eventually_all_finset s).2 fun y _ => ?_
      by_cases hxy : Q x y
      · exact Eventually.mono (show ∀ᶠ z in F, q x y z from hxy) fun _ hz _ => hz
      · exact Eventually.of_forall fun _ hxy' => (hxy hxy').elim
  choose pick hp he using extend
  let step (s : Finset A) := insert (pick s) s
  let S (n : ℕ) := step^[n] ∅
  let f (n : ℕ) := pick (S n)
  have recS (n : ℕ) : S (n+1) = insert (f n) (S n) := by
    unfold S
    rw [Function.iterate_succ_apply']
  have mono : Monotone S := monotone_nat_of_le_succ fun n => by
    rw [recS]
    exact Finset.subset_insert _ _
  have mem {i j : ℕ} (hij : i < j) : f i ∈ S j :=
    mono (Nat.succ_le_of_lt hij) (show f i ∈ S (i+1) by rw [recS]; simp)
  refine ⟨f,fun i j hij => (he (S j) (f i) (mem hij)).1,?_⟩
  intro i j k hij hjk
  exact (he (S k) (f i) (mem (hij.trans hjk))).2.2 (f j) (mem hjk)
    ((he (S j) (f i) (mem hij)).2.1 (hp (S i)))


/-- Specialize the selection theorem to the natural numbering of the stages. -/
theorem ramsey_diagonal (p : ℕ → ℕ → ℕ → Prop) (U : Filter ℕ) [U.NeBot]
    (hu : U ≤ atTop) (h : ∀ᶠ i in U, ∀ᶠ j in U, ∀ᶠ k in U, p i j k) :
    ∃ f : ℕ → ℕ, StrictMono f ∧ ∀ i j k, i < j → j < k → p (f i) (f j) (f k) :=
  select_stages U id (tendsto_id.mono_right hu) p h

/-- The two adjacent transpositions suffice to sort every triple. -/
theorem ramsey_sort (r : ℝ → ℝ → ℝ → Prop)
    (hs : ∀ x y z, x ≠ y → y ≠ z → x ≠ z →
      (r x y z ↔ r y x z) ∧ (r x y z ↔ r x z y))
    (a : ℕ → ℝ) (ha : StrictMono a)
    (h : ∀ i j k, i < j → j < k → r (a i) (a j) (a k)) :
    (Set.range a).Triplewise r := by
  have sw (i j k : ℕ) (ij : i ≠ j) (jk : j ≠ k) (ik : i ≠ k) :=
    hs _ _ _ (ha.injective.ne ij) (ha.injective.ne jk) (ha.injective.ne ik)
  have first (i j k : ℕ) (ij : i < j) (jk : j ≠ k) (ik : i ≠ k) :
      r (a i) (a j) (a k) := by
    rcases jk.lt_or_gt with h'|h'
    · exact h i j k ij h'
    apply (sw i j k ij.ne jk ik).2.mpr
    rcases ik.lt_or_gt with h''|h''
    · exact h i k j h'' h'
    exact (sw i k j ik jk.symm ij.ne).1.mpr (h k i j h'' ij)
  rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ _ ⟨k,rfl⟩ hij hjk hik
  have ij : i ≠ j := fun e => hij (congrArg a e)
  have jk : j ≠ k := fun e => hjk (congrArg a e)
  have ik : i ≠ k := fun e => hik (congrArg a e)
  rcases ij.lt_or_gt with hl|hl
  · exact first i j k hl jk ik
  · exact (sw i j k ij jk ik).1.mpr (first j i k hl ik jk)

/-- On an increasing sequence, the blue homogeneous case is impossible
if there is no blue four-set. -/
theorem thin_red (r : ℝ → ℝ → ℝ → Prop)
    (hs : ∀ x y z, x ≠ y → y ≠ z → x ≠ z →
      (r x y z ↔ r y x z) ∧ (r x y z ↔ r x z y))
    (hn : ¬ ∃ s : Set ℝ, #s = (4 : ℕ) ∧ s.Triplewise (fun x y z => ¬ r x y z))
    (a : ℕ → ℝ) (ha : StrictMono a) :
    ∃ b : ℕ → ℝ, StrictMono b ∧ Set.range b ⊆ Set.range a ∧ (Set.range b).Triplewise r := by
  let U := hyperfilter ℕ
  by_cases h : ∀ᶠ i in U, ∀ᶠ j in U, ∀ᶠ k in U, r (a i) (a j) (a k)
  · obtain ⟨f,hf,H⟩ := ramsey_diagonal (fun i j k => r (a i) (a j) (a k)) U
      Nat.hyperfilter_le_atTop h
    refine ⟨a ∘ f,ha.comp hf,?_,ramsey_sort r hs _ (ha.comp hf) H⟩
    rintro _ ⟨i,rfl⟩
    exact ⟨f i,rfl⟩
  have blue : ∀ᶠ i in U, ∀ᶠ j in U, ∀ᶠ k in U, ¬ r (a i) (a j) (a k) := by
    simpa only [Ultrafilter.eventually_not] using h
  obtain ⟨f,hf,H⟩ := ramsey_diagonal (fun i j k => ¬ r (a i) (a j) (a k)) U
    Nat.hyperfilter_le_atTop blue
  have hb : (Set.range (a ∘ f)).Triplewise (fun x y z => ¬ r x y z) := by
    refine ramsey_sort (fun x y z => ¬r x y z) ?_ _ (ha.comp hf) H
    intro x y z hxy hyz hxz
    exact ⟨not_congr (hs x y z hxy hyz hxz).1,not_congr (hs x y z hxy hyz hxz).2⟩
  let emb : ℕ ↪ ℝ := ⟨a ∘ f,(ha.comp hf).injective⟩
  let s := (Finset.range 4).map emb
  exfalso
  apply hn
  refine ⟨s,mk_set_eq_nat_iff_finset.mpr ⟨s,rfl,by simp [s]⟩,hb.mono ?_⟩
  intro x hx
  obtain ⟨i,_,hix⟩ := Finset.mem_map.mp hx
  exact ⟨i,hix⟩


/-- Two strictly increasing sequences separated by a cut give a copy of
the ordinal sum of two copies of the natural numbers. -/
theorem finish_order (red : ℝ → ℝ → ℝ → Prop) (a b : ℕ → ℝ) (ha : StrictMono a)
    (hb : StrictMono b) (hab : ∀ i j, a i < b j)
    (hr : (Set.range a ∪ Set.range b).Triplewise red) :
    ∃ e : (ω * 2 : Ordinal.{0}).ToType ↪o ℝ, (Set.range e).Triplewise red := by
  have ht : typeLT ((ω * 2 : Ordinal.{0}).ToType) =
      Ordinal.type (Sum.Lex (· < · : ℕ → ℕ → Prop) (· < · : ℕ → ℕ → Prop)) := by
    rw [type_toType, type_sum_lex, type_nat_lt, Ordinal.mul_two]
  obtain ⟨e⟩ := Ordinal.type_eq.mp ht
  have mono (x y : ℕ ⊕ ℕ) (h : Sum.Lex (· < ·) (· < ·) x y) :
      Sum.elim a b x < Sum.elim a b y := by
    cases h with
    | inl h => exact ha h
    | inr h => exact hb h
    | sep i j => exact hab i j
  let f := fun x => Sum.elim a b (e x)
  have hf : StrictMono f := fun x y h => mono (e x) (e y) (e.map_rel_iff.mpr h)
  refine ⟨OrderEmbedding.ofStrictMono f hf, hr.mono ?_⟩
  rintro _ ⟨x,rfl⟩
  change Sum.elim a b (e x) ∈ Set.range a ∪ Set.range b
  cases e x with
  | inl i => exact Or.inl ⟨i,rfl⟩
  | inr j => exact Or.inr ⟨j,rfl⟩


abbrev TriplePred := ℝ → ℝ → ℝ → Prop

def BlueFour (r : TriplePred) : Prop :=
  ∃ s : Set ℝ, #s = (4 : ℕ) ∧ s.Triplewise (fun x y z => ¬r x y z)

def HasRows (r : TriplePred) : Prop :=
  ∃ e : (ω * 2 : Ordinal.{0}).ToType ↪o ℝ, (Set.range e).Triplewise r

structure Paint (r : TriplePred) : Prop where
  flip : ∀ a b c, r a b c ↔ r b a c
  last : ∀ a b c, r a b c ↔ r a c b
  diff : ∀ a b c, ¬r a b c → a ≠ b ∧ b ≠ c ∧ a ≠ c
  small : ¬BlueFour r
  no : ¬HasRows r

section triple

variable {r : TriplePred}

theorem Paint.force (h : Paint r) {a b c d : ℝ}
    (habc : ¬r a b c) (habd : ¬r a b d) (hacd : ¬r a c d) : r b c d := by
  by_contra hbcd
  obtain ⟨hab,hbc,hac⟩ := h.diff _ _ _ habc
  obtain ⟨_,hbd,had⟩ := h.diff _ _ _ habd
  obtain ⟨_,hcd,_⟩ := h.diff _ _ _ hacd
  let v : Finset ℝ := {a,b,c,d}
  apply h.small
  have hv : v.card = 4 := by simp [v,hab,hac,had,hbc,hbd,hcd]
  refine ⟨v,mk_set_eq_nat_iff_finset.mpr ⟨v,rfl,hv⟩,?_⟩
  have roll {x y z} (hh : ¬r x y z) : ¬r x y z ∧ ¬r y x z ∧ ¬r y z x :=
    ⟨hh,mt (h.flip _ _ _).mpr hh,mt ((h.flip _ _ _).trans (h.last _ _ _)).mpr hh⟩
  have rev {x y z} (hh : ¬r x y z) : ¬r x z y := mt (h.last _ _ _).mpr hh
  change Set.Triplewise (v : Set ℝ) _
  simp only [v,Finset.coe_insert,Finset.coe_singleton]
  refine Set.Triplewise.insert ((Set.triplewise_pair _).insert ?_) ?_
  · intro y hy z hz _ _ hne
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hy hz
    apply roll
    have := rev hbcd
    grind
  · intro y hy z hz _ _ hne
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hy hz
    apply roll
    have b1 := rev habc
    have b2 := rev habd
    have b3 := rev hacd
    grind

theorem Paint.by_order (h : Paint r) (s : Set ℝ)
    (hp : ∀ x ∈ s, ∀ y ∈ s, ∀ z ∈ s, x < y → y < z → r x y z) :
    s.Triplewise r := by
  have ord (x y z : ℝ) (hx : x ∈ s) (hy : y ∈ s) (hz : z ∈ s)
      (hxy : x < y) (hyz : y ≠ z) (hxz : x ≠ z) : r x y z := by
    rcases hyz.lt_or_gt with hh|hh
    · exact hp _ hx _ hy _ hz hxy hh
    apply (h.last _ _ _).mpr
    rcases hxz.lt_or_gt with h'|h'
    · exact hp _ hx _ hz _ hy h' hh
    · exact (h.flip _ _ _).mpr (hp _ hz _ hx _ hy h' hxy)
  intro x hx y hy z hz hxy hyz hxz
  rcases hxy.lt_or_gt with hh|hh
  · exact ord _ _ _ hx hy hz hh hyz hxz
  · exact (h.flip _ _ _).mpr (ord _ _ _ hy hx hz hh hxz hyz)

theorem Paint.end_mixed (h : Paint r) (a b : ℕ → ℝ)
    (ha : StrictMono a) (hb : StrictMono b) (sep : ∀ i j, a i < b j)
    (h1 : ∀ i j k, i < j → r (a i) (a j) (b k))
    (h2 : ∀ i j k, j < k → r (a i) (b j) (b k)) : False := by
  have thin (f : ℕ → ℝ) (hf : StrictMono f) :=
    thin_red r (fun x y z _ _ _ => ⟨h.flip x y z,h.last x y z⟩) h.small f hf
  obtain ⟨u,hu,hua,hru⟩ := thin a ha
  obtain ⟨v,hv,hvb,hrv⟩ := thin b hb
  have hs {x y : ℝ} (hx : x ∈ range u) (hy : y ∈ range v) : x < y := by
    obtain ⟨i,rfl⟩ := hua hx
    obtain ⟨j,rfl⟩ := hvb hy
    exact sep i j
  apply h.no
  refine finish_order r u v hu hv (fun i j => hs ⟨i,rfl⟩ ⟨j,rfl⟩) (h.by_order _ ?_)
  intro x hx y hy z hz hxy hyz
  rcases hy with hy|hy
  · have hxu := hx.resolve_right fun hx => hxy.not_ge (hs hy hx).le
    rcases hz with hz|hz
    · exact hru hxu hy hz hxy.ne hyz.ne (hxy.trans hyz).ne
    obtain ⟨i,rfl⟩ := hua hxu
    obtain ⟨j,rfl⟩ := hua hy
    obtain ⟨k,rfl⟩ := hvb hz
    exact h1 _ _ _ (ha.lt_iff_lt.mp hxy)
  · have hzv := hz.resolve_left fun hz => hyz.not_ge (hs hz hy).le
    rcases hx with hx|hx
    · obtain ⟨i,rfl⟩ := hua hx
      obtain ⟨j,rfl⟩ := hvb hy
      obtain ⟨k,rfl⟩ := hvb hzv
      exact h2 _ _ _ (hb.lt_iff_lt.mp hyz)
    exact hrv hx hy hzv hxy.ne hyz.ne (hxy.trans hyz).ne

end triple


section pairs

variable {K : Type} {s : Set ℝ} {g : ℝ → ℝ → K} {J : Set K}

theorem shade [Finite K] (F : Ultrafilter ℝ) (f : ℝ → K) :
    ∃ k, ∀ᶠ x in F, f x = k := by
  by_contra! h
  have he : ∀ᶠ x in F, ∀ k, f x ≠ k := by
    apply eventually_all.mpr
    intro k
    simpa only [ne_eq,Ultrafilter.eventually_not] using h k
  obtain ⟨x,hx⟩ := he.exists
  exact hx _ rfl

/-- A color is scarce if a countably supported left limit of its own
color sees it on only countably many further points. -/
def Scarce (s : Set ℝ) (g : ℝ → ℝ → K) (c : K) : Prop :=
  ∀ (z : ℝ) (C : Set ℝ) (F : Ultrafilter ℝ), C.Countable → C ⊆ s → LeftAt C F z →
    (∀ᶠ x in F, ∀ᶠ y in F, g x y = c) →
    {y ∈ s | z < y ∧ ∀ᶠ x in F, g x y = c}.Countable

theorem scarce_of_no_rows (inter : Interleave) (c : K)
    (hr : Rich s (fun x y => g x y = c)) (hn : ¬ PairRows s (fun x y => g x y = c)) :
    Scarce s g c := by
  intro z C F hc hs hl h
  let T := {y ∈ s | z < y ∧ ∀ᶠ x in F, g x y = c}
  change T.Countable
  by_contra ht
  let p := fun (b b' _ : ℝ) => g b b' = c
  let q := fun (b x y : ℝ) => g x y = c ∧ g x b = c
  have hp (D : Finset ℝ) (_ : (D : Set ℝ) ⊆ C) :
      Rich T (fun b b' => (∀ x ∈ D, p b b' x) ∧ ∀ᶠ x in F, p b b' x) := by
    intro t ht' ht''
    obtain ⟨x,hx,hx'⟩ := hr t (fun _ h => (ht' h).1) ht''
    refine ⟨x,hx,fun hbad => hx' (hbad.mono ?_)⟩
    intro y hy
    exact ⟨hy.1,hy.2.1,fun _ _ => hy.2.2,Eventually.of_forall fun _ => hy.2.2⟩
  have hq (b : ℝ) (hb : b ∈ T) : ∀ᶠ x in F, ∀ᶠ y in F, q b x y :=
    (h.and hb.2.2).mono fun _ hh => hh.1.mono fun _ hy => ⟨hy,hh.2⟩
  have hleft : LeftAt (C ∩ Ioo (z-1) z) F z :=
    ⟨inter_mem hl.1 (hl.2 _ (by linarith)),hl.2⟩
  obtain ⟨a,b,ha,hb,hac,hbt,hp',hq'⟩ := inter p q (C ∩ Ioo (z-1) z) T F z
    (hc.mono inter_subset_left) hleft ht hq (fun D h => hp D (h.trans inter_subset_left))
  have sep (i j : ℕ) : a i < b j :=
    (hac ⟨i,rfl⟩).2.2.trans (hbt ⟨j,rfl⟩).2.1
  apply hn
  refine ⟨a,b,⟨ha,hb,sep,?_⟩,?_⟩
  · intro x hx
    exact hx.elim (fun h => hs (hac h).1) (fun h => (hbt h).1)
  rintro _ (⟨i,rfl⟩|⟨i,rfl⟩) _ (⟨j,rfl⟩|⟨j,rfl⟩) hij
  · exact (hq' 0 i j (ha.lt_iff_lt.mp hij)).1
  · exact (hq' j i (i+1) (Nat.lt_succ_self _)).2
  · exact (hij.not_ge (sep j i).le).elim
  · exact hp' i j 0 (hb.lt_iff_lt.mp hij)


/-- Combine the sampled ultrafilters. The index filter makes every finite
set of order and color tests eventually active. -/
theorem limit_filter (z : ℝ) (B W : Set ℝ)
    (h : ∀ a < z, ∀ T : Finset ℝ, (T : Set ℝ) ⊆ B →
      ∃ w ∈ Ioo a z, Available s g J T B W w ∧ ∀ d ∈ T, g d w = g d z) :
    ∃ F : Ultrafilter ℝ, LeftAt (B ∩ s) F z ∧
      (∀ d ∈ B, ∀ᶠ x in F, g d x = g d z) ∧
      ∀ y ∈ s, z ≤ y → y ∉ W → ∀ᶠ x in F, g x y ∉ J := by
  have lower (L : Finset ℝ) : ∃ a < z, ∀ x ∈ L, x < z → x ≤ a := by
    induction L using Finset.induction_on with
    | empty => exact ⟨z-1,by linarith,by simp⟩
    | @insert x L _ ih =>
      obtain ⟨a,ha,ht⟩ := ih
      by_cases hx : x < z
      · refine ⟨max x a,max_lt hx ha,?_⟩
        intro y hy h'
        rcases Finset.mem_insert.mp hy with rfl|h''
        · exact le_max_left _ _
        · exact (ht y h'' h').trans (le_max_right _ _)
      · refine ⟨a,ha,fun y hy h' => ht y ?_ h'⟩
        exact (Finset.mem_insert.mp hy).resolve_left (fun he => hx (he ▸ h'))
  have pick (M : Finset ℝ) : ∃ U : Ultrafilter ℝ,
      B ∩ s ∈ U ∧ (∀ a ∈ M, a < z → Ioo a z ∈ U) ∧
      (∀ d ∈ M, d ∈ B → ∀ᶠ x in U, g d x = g d z) ∧
      ∀ y ∈ s, z ≤ y → y ∉ W → ∀ᶠ x in U, g x y ∉ J := by
    obtain ⟨a,ha,hM⟩ := lower M
    obtain ⟨w,hw,⟨_,U,hU,hf,hm,he⟩,hg⟩ := h a ha (M.filter (· ∈ B))
      (fun _ h => (Finset.mem_filter.mp h).2)
    refine ⟨U,hU,?_,?_,fun y hy hzy => he y hy (hw.2.trans_le hzy)⟩
    · exact fun t ht ht' => mem_of_superset (hf a hw.1) fun x hx =>
        ⟨lt_of_le_of_lt (hM _ ht ht') hx.1,hx.2.trans_lt hw.2⟩
    · intro d hd hd'
      have hmem := Finset.mem_filter.mpr (show d ∈ M ∧ d ∈ B from ⟨hd,hd'⟩)
      exact (hm _ hmem).mono fun _ hh => hh.trans (hg _ hmem)
  choose U hU h0 h1 h2 using pick
  let V := Ultrafilter.of (atTop : Filter (Finset ℝ))
  have hv (a : ℝ) : ∀ᶠ (M : Finset ℝ) in V, a ∈ M := by
    exact ((eventually_ge_atTop ({a} : Finset ℝ)).mono fun _ h =>
      h (Finset.mem_singleton_self _)).filter_mono (Ultrafilter.of_le _)
  refine ⟨V.bind U,⟨?_,?_⟩,?_,?_⟩
  · exact (Eventually.of_forall hU : ∀ᶠ (M : Finset ℝ) in V, B ∩ s ∈ U M)
  · intro a ha
    exact (hv a).mono fun M hM => h0 M _ hM ha
  · intro d hd
    exact (hv d).mono fun M hM => h1 M _ hM hd
  · intro y hy hy' hW
    exact (Eventually.of_forall (fun M => h2 M _ hy hy' hW) :
      ∀ᶠ (M : Finset ℝ) in V, ∀ᶠ x in U M, g x y ∉ J)

theorem enlarge [Finite K] (approx : Approximate) (ha : CanAvoid s g J)
    (hr : ∀ c ∉ J, Scarce s g c) :
    ∃ c ∉ J, CanAvoid s g (insert c J) := by
  by_contra! h
  unfold CanAvoid at h
  push Not at h
  choose! D hd he using h
  let E (c : K) := {z | ∃ C T : Set ℝ, C.Countable ∧ T.Countable ∧
    Available s g (insert c J) (D c) C T z}
  have hdc : (⋃ c ∈ Jᶜ, D c).Countable := Set.Countable.biUnion (Set.to_countable Jᶜ) (fun c hc => hd c hc)
  have hec : (⋃ c ∈ Jᶜ, E c).Countable := Set.Countable.biUnion (Set.to_countable Jᶜ) (fun c hc => he c hc)
  obtain ⟨z,B,W,hz,hz',hB,hW,hbc,hwc,hh⟩ := approx K s g J ha _ _ hdc hec
  obtain ⟨F,hf,hm,ht⟩ := limit_filter z B W hh
  obtain ⟨c,hc⟩ := shade F fun x => g x z
  have hc' : c ∉ J := by
    obtain ⟨x,hx,hx'⟩ := (hc.and (ht z hz le_rfl hz')).exists
    exact hx ▸ hx'
  have hself : ∀ᶠ x in F, ∀ᶠ y in F, g x y = c := by
    have hb : ∀ᶠ x in F, x ∈ B ∩ s := hf.1
    exact (hc.and hb).mono fun x hx => (hm x hx.2.1).mono fun _ hy => hy.trans hx.1
  have hcount := hr c hc' z _ F (hbc.mono inter_subset_left) inter_subset_right hf hself
  apply hz'
  apply hW
  apply Set.mem_biUnion hc'
  refine ⟨B,W ∪ _,hbc,hwc.union hcount,hz,F,hf.1,?_,?_,?_⟩
  · exact fun a h => mem_of_superset (hf.2 a h) Ioo_subset_Ioc_self
  · exact fun d hd => hm d (hB (Set.mem_biUnion hc' hd))
  · intro y hy hzy hw
    have hne : ∀ᶠ x in F, g x y ≠ c := by
      rw [show (fun x => g x y ≠ c) = (fun x => ¬g x y = c) from rfl,
        Ultrafilter.eventually_not]
      exact fun he' => hw (Or.inr ⟨hy,hzy,he'⟩)
    exact (hne.and (ht y hy hzy.le fun h => hw (Or.inl h))).mono fun x h =>
      fun h' => (mem_insert_iff.mp h').elim h.1 h.2


theorem base_avoid (hu : ¬s.Countable)
    (h : ∀ x ∈ s, {y ∈ s | x < y ∧ g x y ∈ J}.Countable) : CanAvoid s g J := by
  intro D _ hbad
  apply hu
  apply hbad.mono
  intro x hx
  refine ⟨{x},_,countable_singleton x,h x hx,hx,pure x,?_,?_,?_,?_⟩
  · exact ⟨rfl,hx⟩
  · exact fun a ha => ⟨ha,le_rfl⟩
  · exact fun _ _ => rfl
  · exact fun y hy hxy hn hh => hn ⟨hy,hxy,hh⟩

theorem binary (regular : Regularize) (approx : Approximate) (inter : Interleave) :
    Binary := by
  intro K inst S p hu hp
  obtain ⟨t,g,J,ht,hunc,_,hbad,hprop⟩ := regular K S p hu hp
  let A := {L : Set (Option K) | J ⊆ L ∧ CanAvoid t g L}
  have hJ : J ∈ A := ⟨Subset.rfl,base_avoid hunc hbad⟩
  obtain ⟨L,hL,hmax⟩ := (Set.toFinite A).exists_maximalFor id A ⟨J,hJ⟩
  by_contra! hn
  have he (c : Option K) (hc : c ∉ L) : Scarce t g c := by
    obtain ⟨hr,k,hk⟩ := hprop c (fun h => hc (hL.1 h))
    apply scarce_of_no_rows inter c hr
    rintro ⟨a,b,hab,hcol⟩
    exact hn k ⟨a,b,⟨hab.1,hab.2.1,hab.2.2.1,hab.2.2.2.trans ht⟩,fun x hx y hy hxy =>
      hk x (hab.2.2.2 hx) y (hab.2.2.2 hy) hxy (hcol x hx y hy hxy)⟩
  obtain ⟨c,hc,h⟩ := enlarge approx hL.2 he
  have hi : insert c L ∈ A := ⟨hL.1.trans (subset_insert _ _),h⟩
  exact hc (hmax hi (subset_insert _ _) (mem_insert _ _))

end pairs


section mixed

variable {r : TriplePred}

theorem Paint.turn (h : Paint r) (x y z : ℝ) : r x y z ↔ r y z x :=
  (h.flip x y z).trans (h.last y x z)

/-- Failure of a rich set of links would give two rows of pairs blue at
one fixed test, or blue at an ultrafilter limit. Either alternative makes
all triples of those rows red. -/
theorem Paint.rich_links (h : Paint r) (bin : Binary) (T : Set ℝ) (F : Ultrafilter ℝ)
    (D : Finset ℝ) :
    Rich T (fun x y => (∀ d ∈ D, r x y d) ∧ ∀ᶠ d in F, r x y d) := by
  intro S _ hs
  by_contra! hn
  let p : Option (↥D) → ℝ → ℝ → Prop
    | some d, x, y => ¬r x y d
    | none, x, y => ∀ᶠ d in F, ¬r x y d
  have hp (x : ℝ) (hx : x ∈ S) : {y ∈ S | x < y ∧ ¬∃ k, p k x y}.Countable := by
    apply (hn x hx).mono
    rintro y ⟨hy,hxy,hm⟩
    refine ⟨hy,hxy,fun d hd => by_contra (fun he => hm ⟨some ⟨d,hd⟩,he⟩),?_⟩
    by_contra he
    exact hm ⟨none,by simpa only [p,Ultrafilter.eventually_not] using he⟩
  obtain ⟨k,a,b,hab,hk⟩ := bin _ S p hs hp
  apply h.no
  refine finish_order _ a b hab.1 hab.2.1 hab.2.2.1 (h.by_order _ ?_)
  intro x hx y hy z hz hxy hyz
  have h1 := hk x hx y hy hxy
  have h2 := hk x hx z hz (hxy.trans hyz)
  have h3 := hk y hy z hz hyz
  have force (d : ℝ) (hd : ¬r x y d ∧ ¬r x z d ∧ ¬r y z d) : r x y z :=
    h.force (mt (h.turn d x y).mp hd.1) (mt (h.turn d x z).mp hd.2.1)
      (mt (h.turn d y z).mp hd.2.2)
  cases k with
  | some d => exact force d ⟨h1,h2,h3⟩
  | none =>
    simp only [p] at h1 h2 h3
    exact (h1.and (h2.and h3)).exists.elim force

theorem Paint.sparse (h : Paint r) (bin : Binary) (inter : Interleave)
    {C T : Set ℝ} {F : Ultrafilter ℝ} {z : ℝ}
    (hc : C.Countable) (hl : LeftAt C F z)
    (apart : (∀ x ∈ C, ∀ y ∈ T, x < y) ∨ (∀ y ∈ T, ∀ x ∈ C, y < x)) :
    {b ∈ T | ∀ᶠ x in F, ∀ᶠ y in F, r x y b}.Countable := by
  by_contra hn
  let S := {b ∈ T | ∀ᶠ x in F, ∀ᶠ y in F, r x y b}
  obtain ⟨a,b,ha,hb,hc',ht',h1,h2⟩ :=
    inter r (fun b x y => r x y b) C S F z hc hl hn (fun _ h => h.2)
      (fun D _ => h.rich_links bin _ F D)
  rcases apart with hsep|hsep
  · exact h.end_mixed a b ha hb
      (fun i j => hsep _ (hc' ⟨i,rfl⟩) _ (ht' ⟨j,rfl⟩).1)
      (fun i j k hij => h2 k i j hij)
      (fun i j k hjk => (h.turn _ _ _).mpr (h1 j k i hjk))
  · exact h.end_mixed b a hb ha
      (fun i j => hsep _ (ht' ⟨i,rfl⟩).1 _ (hc' ⟨j,rfl⟩))
      h1
      (fun i j k hjk => (h.turn _ _ _).mpr (h2 i j k hjk))

theorem find_split (s : Set ℝ) (hs : ¬s.Countable) :
    ∃ a : ℝ, ¬ (s ∩ Iio a).Countable ∧ ¬ (s ∩ Ioi a).Countable := by
  by_contra! hn
  let A := {q : ℚ | (s ∩ Iio (q : ℝ)).Countable}
  let B := {q : ℚ | (s ∩ Ioi (q : ℝ)).Countable}
  let U := (⋃ q ∈ A, s ∩ Iio (q : ℝ)) ∪ (⋃ q ∈ B, s ∩ Ioi (q : ℝ))
  have hu : U.Countable :=
    ((Set.to_countable A).biUnion fun _ h => h).union
      ((Set.to_countable B).biUnion fun _ h => h)
  have ng (x y : ℝ) (hx : x ∈ s \ U) (hy : y ∈ s \ U) : ¬ x < y := by
    intro h
    obtain ⟨q,hq,hq'⟩ := exists_rat_btwn h
    have hna : q ∉ A := fun he => hx.2 (Or.inl (Set.mem_biUnion he ⟨hx.1,hq⟩))
    have hb : q ∈ B := hn q hna
    exact hy.2 (Or.inr (Set.mem_biUnion hb ⟨hy.1,hq'⟩))
  have sub : (s \ U).Subsingleton := fun x hx y hy =>
    le_antisymm (le_of_not_gt (ng y x hy hx)) (le_of_not_gt (ng x y hx hy))
  exact hs ((sub.countable.union hu).mono (by intro x hx;by_cases h : x ∈ U <;> simp [h,hx]))

theorem source_filter (bin : Binary) (S : Set ℝ) (hs : ¬ S.Countable) :
    ∃ (C : Set ℝ) (F : Ultrafilter ℝ) (z : ℝ), C ⊆ S ∧ C.Countable ∧ LeftAt C F z := by
  obtain ⟨_,a,b,hab,_⟩ := bin Unit S (fun _ _ _ => True) hs (by simp)
  let z := sSup (range a)
  have hup : BddAbove (range a) := by
    refine ⟨b 0,?_⟩
    rintro _ ⟨i,rfl⟩
    exact (hab.2.2.1 i 0).le
  have hlt (n : ℕ) : a n < z :=
    (hab.1 (Nat.lt_succ_self n)).trans_le (le_csSup hup (mem_range_self _))
  refine ⟨range a,(hyperfilter ℕ).map a,z,subset_union_left.trans hab.2.2.2,
    countable_range _,?_,?_⟩
  · exact (Eventually.of_forall (fun i => mem_range_self i) :
      ∀ᶠ i in hyperfilter ℕ, a i ∈ range a)
  · intro x hx
    obtain ⟨_,⟨i,rfl⟩,hi⟩ := exists_lt_of_lt_csSup (range_nonempty a) hx
    exact ((eventually_ge_atTop i).mono fun j hj =>
      show a j ∈ Ioo x z from ⟨hi.trans_le (hab.1.monotone hj),hlt _⟩).filter_mono
      Nat.hyperfilter_le_atTop

end mixed

section

section approximation

variable {K : Type} {s : Set ℝ} {g : ℝ → ℝ → K} {J : Set K}

lemma Available.adjust {D C E D' C' E' : Set ℝ} {z : ℝ}
    (h : Available s g J D C E z) (hd : D' ⊆ D) (hc : C ⊆ C') (he : E ⊆ E') :
    Available s g J D' C' E' z := by
  obtain ⟨hz,F,hF,hz',hd',he'⟩ := h
  exact ⟨hz,F,mem_of_superset hF (fun _ hm => ⟨hc hm.1,hm.2⟩),hz',
    fun d h => hd' d (hd h),fun y hy hzy hn => he' y hy hzy (fun h => hn (he h))⟩

/-- A countable sample containing a point at or below every member of a set.
One point below each rational bound suffices, together with the minimum if present. -/
lemma lower_sample (S : Set ℝ) :
    ∃ R ⊆ S, R.Countable ∧ ∀ z ∈ S, ∃ w ∈ R, w ≤ z := by
  let Q := {q : ℚ | ∃ x ∈ S, x < q}
  choose f hf hf' using fun q : Q => q.property
  let M := {z | IsLeast S z}
  have hM : M.Subsingleton := fun _ hx _ hy => IsLeast.unique hx hy
  refine ⟨M ∪ range f,?_,hM.countable.union (countable_range f),?_⟩
  · rintro x (hx|⟨i,rfl⟩)
    · exact hx.1
    · exact hf i
  · intro z hz
    by_cases hm : IsLeast S z
    · exact ⟨z,Or.inl hm,le_rfl⟩
    have hl : ∃ x ∈ S, x < z := by
      by_contra! h
      exact hm ⟨hz,fun _ hx => h _ hx⟩
    obtain ⟨x,hx,hxz⟩ := hl
    obtain ⟨q,hq,hq'⟩ := exists_rat_btwn hxz
    let i : Q := ⟨q,x,hx,hq⟩
    exact ⟨f i,Or.inr (mem_range_self i),(hf' i).le.trans hq'.le⟩

def ChoicesAt (s : Set ℝ) (g : ℝ → ℝ → K) (J : Set K) (D : Set ℝ) : Set ℝ :=
  {z | ∃ C E : Set ℝ, C.Countable ∧ E.Countable ∧ Available s g J D C E z}

/-- Sample all finite color profiles over a countable set simultaneously.
The sampled points themselves, their supports and their exceptions are
folded into a single countable enlargement. -/
lemma grow_sample [Finite K] (s : Set ℝ) (g : ℝ → ℝ → K) (J : Set K)
    (D : Set ℝ) (hD : D.Countable) :
    ∃ B : Set ℝ, B.Countable ∧ D ⊆ B ∧
      ∀ z ∈ ChoicesAt s g J D, z ∉ B → ∀ a < z, ∀ T : Finset ℝ, (T : Set ℝ) ⊆ D →
        ∃ w ∈ Ioo a z, Available s g J T B B w ∧ ∀ d ∈ T, g d w = g d z := by
  let _ : Countable D := hD.to_subtype
  let I := ℚ × Finset (D × K)
  let P (i : I) : Set ℝ :=
    {z ∈ ChoicesAt s g J D | i.1 < z ∧ ∀ p ∈ i.2, g p.1.val z = p.2}
  choose R hr hrc hlo using fun i => lower_sample (P i)
  let A := ⋃ i, R i
  have hA : A.Countable := countable_iUnion hrc
  have hgood : ∀ x ∈ A, ∃ C E : Set ℝ, C.Countable ∧ E.Countable ∧
      Available s g J D C E x := by
    intro x hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    exact (hr i hi).1
  choose! C E hc he hav using hgood
  let B := D ∪ A ∪ ⋃ w ∈ A, (C w ∪ E w)
  have hB : B.Countable := (hD.union hA).union (hA.biUnion fun w hw => (hc w hw).union (he w hw))
  refine ⟨B,hB,fun _ h => Or.inl (Or.inl h),?_⟩
  intro z hz hn a ha T ht
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn ha
  let test (d : T) : D × K := (⟨d.val,ht d.property⟩,g d.val z)
  let i : I := (q,T.attach.image test)
  have hp : z ∈ P i := by
    refine ⟨hz,hq',?_⟩
    intro p h
    obtain ⟨d,_,rfl⟩ := Finset.mem_image.mp h
    rfl
  obtain ⟨w,hw,hlez⟩ := hlo i z hp
  have hwA : w ∈ A := mem_iUnion.mpr ⟨i,hw⟩
  have hwB : w ∈ B := Or.inl (Or.inr hwA)
  have hsub : C w ∪ E w ⊆ B := fun _ h => Or.inr (mem_biUnion hwA h)
  have hwp := hr i hw
  refine ⟨w,⟨hq.trans hwp.2.1,hlez.lt_of_ne (fun h => hn (h ▸ hwB))⟩,
    (hav w hwA).adjust ht (subset_union_left.trans hsub) (subset_union_right.trans hsub),?_⟩
  intro d hd
  exact hwp.2.2 (test ⟨d,hd⟩) (Finset.mem_image.mpr
    ⟨⟨d,hd⟩,Finset.mem_attach _ _,rfl⟩)

/-- Every finite test on the union appears at some earlier stage.
Choosing the final point outside the whole union makes the sampled
inequality strict. -/
theorem approximate : Approximate := by
  intro K inst s g J ha D E hd he
  let Stage := {B : Set ℝ // B.Countable}
  choose b hb inc good using fun M : Stage => grow_sample s g J M.val M.property
  let step (M : Stage) : Stage := ⟨b M,hb M⟩
  let M (n : ℕ) := step^[n] ⟨D ∪ E,hd.union he⟩
  let A (n : ℕ) := (M n).val
  have stepA (n : ℕ) : A (n+1) = b (M n) := by
    unfold A M
    rw [Function.iterate_succ_apply']
  have hm : Monotone A := by
    apply monotone_nat_of_le_succ
    intro n
    rw [stepA]
    exact inc (M n)
  let B := ⋃ n, A n
  have hB : B.Countable := countable_iUnion fun n => (M n).property
  have h0 : D ∪ E ⊆ B := subset_iUnion A 0
  have hex : ∃ z ∈ ChoicesAt s g J B, z ∉ B := by
    by_contra! h
    exact ha B hB (hB.mono h)
  obtain ⟨z,hz,hn⟩ := hex
  obtain ⟨C,F,hc,hf,hw⟩ := hz
  refine ⟨z,B,B,hw.1,hn,subset_union_left.trans h0,subset_union_right.trans h0,hB,hB,?_⟩
  intro a ha' T ht
  obtain ⟨n,hT⟩ := hm.directed_le.exists_mem_subset_of_finset_subset_biUnion ht
  have hz' : z ∈ ChoicesAt s g J (M n).val :=
    ⟨C,F,hc,hf,hw.adjust (subset_iUnion A n) Subset.rfl Subset.rfl⟩
  have hb' : b (M n) ⊆ B := by
    rw [← stepA n]
    exact subset_iUnion _ _
  obtain ⟨w,hwa,hw',heq⟩ := good (M n) z hz' (fun h => hn (hb' h)) a ha' T hT
  exact ⟨w,hwa,hw'.adjust Subset.rfl hb' hb',heq⟩

end approximation

end

section

namespace TwoRows

variable {p q : ℝ → ℝ → ℝ → Prop} {C T : Set ℝ} {F : Ultrafilter ℝ} {z : ℝ}

/-- A point of the second row is admissible if it obeys all constraints
with earlier entries and the remaining one-point tests are filter-large. -/
structure Admissible (p q : ℝ → ℝ → ℝ → Prop) (T : Set ℝ) (F : Ultrafilter ℝ)
    (A B : Finset ℝ) (b : ℝ) : Prop where
  mem : b ∈ T
  pair : ∀ x ∈ A, ∀ y ∈ A, x < y → q b x y
  extend : ∀ x ∈ A, ∀ᶠ y in F, q b x y
  link : ∀ u ∈ B, u < b → (∀ x ∈ A, p u b x) ∧ ∀ᶠ x in F, p u b x

def choices (p q : ℝ → ℝ → ℝ → Prop) (T : Set ℝ) (F : Ultrafilter ℝ)
    (A B : Finset ℝ) : Set ℝ :=
  {b | (∀ u ∈ B, u < b) ∧ Admissible p q T F A B b}

structure Stage (p q : ℝ → ℝ → ℝ → Prop) (C T : Set ℝ) (F : Ultrafilter ℝ) (z : ℝ) where
  A : Finset ℝ
  B : Finset ℝ
  left : ∀ x ∈ A, x ∈ C ∧ x < z
  right : ∀ b ∈ B, Admissible p q T F A B b
  many : ¬ (choices p q T F A B).Countable

variable {A B : Finset ℝ} {b : ℝ}

theorem Admissible.append_left (h : Admissible p q T F A B b)
    (h0 : ∀ᶠ x in F, ∀ᶠ y in F, q b x y)
    (h1 : ∀ᶠ y in F, ∀ x ∈ A, x < y) :
    ∀ᶠ y in F, Admissible p q T F (insert y A) B b := by
  have h2 : ∀ᶠ y in F, ∀ x ∈ A, q b x y := (eventually_all_finset A).mpr h.extend
  have h3 : ∀ᶠ y in F, ∀ u ∈ B, u < b → p u b y := by
    apply (eventually_all_finset B).mpr
    intro u hu
    by_cases hh : u < b
    · exact (h.link u hu hh).2.mono fun _ hp _ => hp
    · exact Eventually.of_forall fun _ hf => (hh hf).elim
  filter_upwards [h0,h1,h2,h3] with y hy hlt hp hq
  refine ⟨h.mem,?_,?_,?_⟩
  · intro x hx w hw hxw
    rcases Finset.mem_insert.mp hx with rfl|hx'
    · rcases Finset.mem_insert.mp hw with rfl|hw
      · exact (lt_irrefl _ hxw).elim
      · exact (hxw.not_ge (hlt w hw).le).elim
    rcases Finset.mem_insert.mp hw with rfl|hw
    · exact hp _ hx'
    exact h.pair _ hx' _ hw hxw
  · intro x hx
    rcases Finset.mem_insert.mp hx with rfl|hx'
    · exact hy
    exact h.extend x hx'
  · intro u hu hub
    refine ⟨?_,(h.link u hu hub).2⟩
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl|hx'
    · exact hq _ hu hub
    exact (h.link u hu hub).1 _ hx'

theorem Admissible.append_right (h : Admissible p q T F A B b)
    (d : ℝ) (hd : d < b → (∀ x ∈ A, p d b x) ∧ ∀ᶠ x in F, p d b x) :
    Admissible p q T F A (insert d B) b := by
  refine ⟨h.mem,h.pair,h.extend,?_⟩
  intro u hu
  rcases Finset.mem_insert.mp hu with rfl|hu
  · exact hd
  exact h.link u hu

/-- A countable support lets us meet the finitely many old requirements
while retaining uncountably many candidates for future points. -/
theorem Stage.left_step (s : Stage p q C T F z) (hc : C.Countable) (hl : LeftAt C F z)
    (hq : ∀ b ∈ T, ∀ᶠ x in F, ∀ᶠ y in F, q b x y) :
    ∃ x, ∃ t : Stage p q C T F z, t.A = insert x s.A ∧ t.B = s.B ∧
      ∀ y ∈ s.A, y < x := by
  have hlt : ∀ᶠ x in F, ∀ y ∈ s.A, y < x := by
    apply (eventually_all_finset s.A).mpr
    intro y hy
    exact mem_of_superset (hl.2 y (s.left y hy).2) fun _ h => h.1
  have step (b : ℝ) (hb : Admissible p q T F s.A s.B b) :
      ∀ᶠ x in F, Admissible p q T F (insert x s.A) s.B b :=
    hb.append_left (hq b hb.mem) hlt
  let D := {x | x ∈ C ∧ x < z ∧ (∀ y ∈ s.A, y < x) ∧
    ∀ b ∈ s.B, Admissible p q T F (insert x s.A) s.B b}
  have hD : D ∈ F := by
    have hh : ∀ᶠ x in F, ∀ b ∈ s.B, Admissible p q T F (insert x s.A) s.B b :=
      (eventually_all_finset s.B).mpr fun b hb => step b (s.right b hb)
    exact inter_mem hl.1 (inter_mem (mem_of_superset (hl.2 (z-1) (by linarith))
      (fun _ h => h.2)) (inter_mem hlt hh))
  let E (x : ℝ) := choices p q T F (insert x s.A) s.B
  have hh : ∃ x ∈ D, ¬ (E x).Countable := by
    by_contra! hn
    have hdc : D.Countable := hc.mono fun _ h => h.1
    apply s.many
    apply (hdc.biUnion hn).mono
    intro b hb
    obtain ⟨x,hx,hb'⟩ := ((show ∀ᶠ x in F, x ∈ D from hD).and (step b hb.2)).exists
    exact mem_biUnion hx (show b ∈ E x from ⟨hb.1,hb'⟩)
  obtain ⟨x,hx,he⟩ := hh
  refine ⟨x,⟨insert x s.A,s.B,?_,hx.2.2.2,he⟩,rfl,rfl,hx.2.2.1⟩
  intro y hy
  rcases Finset.mem_insert.mp hy with rfl|hy
  · exact ⟨hx.1,hx.2.1⟩
  exact s.left _ hy

theorem Stage.right_step (s : Stage p q C T F z)
    (hp : ∀ D : Finset ℝ, (D : Set ℝ) ⊆ C →
      Rich T (fun b b' => (∀ x ∈ D, p b b' x) ∧ ∀ᶠ x in F, p b b' x)) :
    ∃ b, ∃ t : Stage p q C T F z, t.A = s.A ∧ t.B = insert b s.B ∧
      ∀ d ∈ s.B, d < b := by
  have hc : (s.A : Set ℝ) ⊆ C := fun x hx => (s.left x hx).1
  have ht : choices p q T F s.A s.B ⊆ T := fun _ h => h.2.mem
  obtain ⟨b,hb,hb'⟩ := hp s.A hc _ ht s.many
  refine ⟨b,⟨s.A,insert b s.B,s.left,?_,?_⟩,rfl,rfl,hb.1⟩
  · intro d hd
    rcases Finset.mem_insert.mp hd with rfl|hd
    · exact hb.2.append_right _ fun h => (lt_irrefl _ h).elim
    exact (s.right d hd).append_right _ fun h => (h.not_ge (hb.1 d hd).le).elim
  · intro hs
    apply hb'
    apply hs.mono
    intro d hd
    refine ⟨?_,hd.1.2.append_right b (fun _ => hd.2.2)⟩
    intro e he
    rcases Finset.mem_insert.mp he with rfl|he
    · exact hd.2.1
    exact hd.1.1 e he

end TwoRows

open TwoRows in
theorem interleave : Interleave := by
  intro p q C T F z hc hl ht hq hp
  let S := Stage p q C T F z
  have start : S := by
    refine ⟨∅,∅,by simp,by simp,?_⟩
    intro hf
    apply ht
    apply hf.mono
    intro b hb
    exact ⟨by simp,⟨hb,by simp,by simp,by simp⟩⟩
  have extend (s : S) :
      ∃ (x y : ℝ) (t : S), t.A = insert x s.A ∧ t.B = insert y s.B ∧
        (∀ u ∈ s.A, u < x) ∧ (∀ v ∈ s.B, v < y) := by
    obtain ⟨x,r,ha,hb,hx⟩ := s.left_step hc hl hq
    obtain ⟨y,t,ha',hb',hy⟩ := r.right_step hp
    refine ⟨x,y,t,ha'.trans ha,hb'.trans ?_,hx,?_⟩
    · rw [hb]
    · rwa [← hb]
  choose pickA pickB step ha hb hax hby using extend
  let st (n : ℕ) := step^[n] start
  let a (n : ℕ) := pickA (st n)
  let b (n : ℕ) := pickB (st n)
  have hA (n : ℕ) : (st (n+1)).A = insert (a n) (st n).A := by
    unfold st a
    rw [Function.iterate_succ_apply']
    exact ha _
  have hB (n : ℕ) : (st (n+1)).B = insert (b n) (st n).B := by
    unfold st b
    rw [Function.iterate_succ_apply']
    exact hb _
  have ma : Monotone fun n => (st n).A := monotone_nat_of_le_succ fun n => by
    rw [hA]
    exact Finset.subset_insert _ _
  have mb : Monotone fun n => (st n).B := monotone_nat_of_le_succ fun n => by
    rw [hB]
    exact Finset.subset_insert _ _
  have memA (i n : ℕ) (hi : i < n) : a i ∈ (st n).A := by
    apply ma (Nat.succ_le_of_lt hi)
    change a i ∈ (st (i+1)).A
    rw [hA]
    exact Finset.mem_insert_self _ _
  have memB (i n : ℕ) (hi : i < n) : b i ∈ (st n).B := by
    apply mb (Nat.succ_le_of_lt hi)
    change b i ∈ (st (i+1)).B
    rw [hB]
    exact Finset.mem_insert_self _ _
  have ha' : StrictMono a := fun i j hij => hax (st j) _ (memA i _ hij)
  have hb' : StrictMono b := fun i j hij => hby (st j) _ (memB i _ hij)
  refine ⟨a,b,ha',hb',?_,?_,?_,?_⟩
  · rintro _ ⟨i,rfl⟩
    exact ((st (i+1)).left _ (memA i _ (by omega))).1
  · rintro _ ⟨i,rfl⟩
    exact ((st (i+1)).right _ (memB i _ (by omega))).mem
  · intro i j k hij
    let n := j+k+1
    have h := (st n).right _ (memB j n (by unfold n;omega))
    exact (h.link _ (memB i n (by unfold n;omega)) (hb' hij)).1 _ (memA k n (by unfold n;omega))
  · intro i j k hjk
    let n := i+k+1
    have h := (st n).right _ (memB i n (by unfold n;omega))
    exact h.pair _ (memA j n (by unfold n;omega)) _ (memA k n (by unfold n;omega)) (ha' hjk)

end

section

/-- Maximize the family of colors with only countably many forward
neighbors per point, allowing restriction to an uncountable subset.
Every other color must occur abundantly on each uncountable subset. -/
theorem regularize : Regularize := by
  intro K inst s p hs hp
  let pick (x y : ℝ) : Option K :=
    if h : ∃ k, p k x y then some h.choose else none
  let g (x y : ℝ) := pick (min x y) (max x y)
  have ordered {x y : ℝ} (h : x < y) : g x y = pick x y := by
    simp [g,min_eq_left h.le,max_eq_right h.le]
  let A := {J : Set (Option K) | none ∈ J ∧ ∃ t ⊆ s, ¬t.Countable ∧
    ∀ x ∈ t, {y ∈ t | x < y ∧ g x y ∈ J}.Countable}
  have ha : {none} ∈ A := by
    refine ⟨rfl,s,Subset.rfl,hs,?_⟩
    intro x hx
    apply (hp x hx).mono
    rintro y ⟨hy,hxy,hc⟩
    refine ⟨hy,hxy,fun h => ?_⟩
    simp [ordered hxy,pick,h] at hc
  obtain ⟨J,⟨hj,t,ht,hu,hsmall⟩,hmax⟩ := (Set.toFinite A).exists_maximalFor id A ⟨_,ha⟩
  refine ⟨t,g,J,ht,hu,?_,hsmall,?_⟩
  · intro x y
    simp only [g,min_comm x y,max_comm x y]
  intro c hc
  constructor
  · intro u hut hnu
    by_contra! hn
    have hi : insert c J ∈ A := by
      refine ⟨mem_insert_of_mem _ hj,u,hut.trans ht,hnu,?_⟩
      intro x hx
      apply ((hn x hx).union (hsmall x (hut hx))).mono
      rintro y ⟨hy,hxy,hyc⟩
      rcases mem_insert_iff.mp hyc with he|he
      · exact Or.inl ⟨hy,hxy,he⟩
      · exact Or.inr ⟨hut hy,hxy,he⟩
    exact hc (hmax hi (subset_insert _ _) (mem_insert _ _))
  · cases c with
    | none => exact (hc hj).elim
    | some k =>
      refine ⟨k,?_⟩
      intro x _ y _ hxy he
      rw [ordered hxy] at he
      unfold pick at he
      split at he
      · rename_i h
        exact Option.some.inj he ▸ h.choose_spec
      · contradiction

end


abbrev Cell := Σ n : ℕ, Fin (n+1)

def omitted (A : Set Cell) (n : ℕ) : Finset (Fin (n+1)) :=
  Finset.univ.filter fun i => (⟨n,i⟩ : Cell) ∉ A

/-- The complements of sets of uniformly bounded width form a filter. -/
def wide : Filter Cell where
  sets := {S | ∃ k, ∀ n, (omitted S n).card ≤ k}
  univ_sets := ⟨0,by simp [omitted]⟩
  sets_of_superset := by
    rintro A B ⟨k,hk⟩ hsub
    refine ⟨k,fun n => le_trans (Finset.card_le_card ?_) (hk n)⟩
    intro i hi
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,fun ha => (Finset.mem_filter.mp hi).2 (hsub ha)⟩
  inter_sets := by
    rintro A B ⟨k,hk⟩ ⟨l,hl⟩
    refine ⟨k+l,fun n => ?_⟩
    have hi : omitted (A ∩ B) n ⊆ omitted A n ∪ omitted B n := by
      intro i hi
      simp only [omitted,Finset.mem_union,Finset.mem_filter,Finset.mem_univ,true_and,mem_inter_iff]
        at hi ⊢
      tauto
    exact (Finset.card_le_card hi).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add (hk n) (hl n)))

theorem wide_ultra :
    ∃ U : Ultrafilter Cell, Tendsto (fun x : Cell => x.1) (U : Filter Cell) atTop ∧
     ∀ p : Cell → Prop, (∀ᶠ x in U, p x) →
       ∃ (n : ℕ) (i j : Fin (n+1)), i ≠ j ∧ p ⟨n,i⟩ ∧ p ⟨n,j⟩ := by
  have hn : NeBot wide := by
    constructor
    intro he
    have he' : (∅ : Set Cell) ∈ wide := by rw [he];trivial
    obtain ⟨k,hk⟩ := he'
    simpa [omitted] using hk k
  let U := Ultrafilter.of wide
  have hu : (U : Filter Cell) ≤ wide := Ultrafilter.of_le _
  refine ⟨U,tendsto_atTop.mpr ?_,?_⟩
  · intro k
    apply hu
    refine ⟨k,fun n => ?_⟩
    by_cases h : k ≤ n
    · simp [omitted,h]
    · exact (Finset.card_le_univ _).trans (by simp;omega)
  · intro p hp
    by_contra! hn'
    have hc : {x | ¬ p x} ∈ wide := by
      refine ⟨1,fun n => Finset.card_le_one.mpr ?_⟩
      intro i hi j hj
      simp only [omitted,Finset.mem_filter,Finset.mem_univ,true_and,mem_ofPred_eq,not_not] at hi hj
      exact by_contra fun h => hn' n i j h hi hj
    obtain ⟨_,hx,hy⟩ := (hp.and (show ∀ᶠ x in U, ¬p x from hu hc)).exists
    exact hy hx

structure Blocks (r : TriplePred) where
  pt : Cell → Bool → ℝ
  step : ∀ x y, x.1 < y.1 → ∀ h, pt x h < pt y h
  sep : ∀ x y, pt x false < pt y true
  blue : ∀ n (i j : Fin (n+1)), i ≠ j → ∀ x : Cell, n < x.1 → ∀ h t,
    ¬r (pt ⟨n,i⟩ h) (pt ⟨n,j⟩ h) (pt x t)

section blocks
variable {r : TriplePred}

theorem Paint.no_blocks (h : Paint r) (B : Blocks r) : False := by
  obtain ⟨U,hU,hpair⟩ := wide_ultra
  have red (s t u : Bool) :
      ∀ᶠ a in U, ∀ᶠ b in U, ∀ᶠ c in U, r (B.pt a s) (B.pt b t) (B.pt c u) := by
    by_contra hn
    have hb : ∀ᶠ a in U, ∀ᶠ b in U, ∀ᶠ c in U, ¬r (B.pt a s) (B.pt b t) (B.pt c u) := by
      simpa only [Ultrafilter.eventually_not] using hn
    obtain ⟨n,i,j,hij,hi,hj⟩ := hpair _ hb
    have hk : ∀ᶠ (x : Cell) in U, n < x.1 := hU.eventually (eventually_gt_atTop _)
    obtain ⟨b,hnb,hi',hj'⟩ := (hk.and (hi.and hj)).exists
    obtain ⟨c,hnc,hi'',hj''⟩ := (hk.and (hi'.and hj')).exists
    exact hj'' (h.force (B.blue _ _ _ hij b hnb s t) (B.blue _ _ _ hij c hnc s u) hi'')
  let P (a b c : Cell) := ∀ s t u, r (B.pt a s) (B.pt b t) (B.pt c u)
  have hall : ∀ᶠ a in U, ∀ᶠ b in U, ∀ᶠ c in U, P a b c := by
    simpa only [P,eventually_all] using red
  obtain ⟨f,hf,hg⟩ := select_stages U _ hU P hall
  let x (i : ℕ) (s : Bool) := B.pt (f i) s
  have ordered (i j k : ℕ) (s t u : Bool) (hij : i < j) (hjk : j ≠ k) (hik : i ≠ k) :
      r (x i s) (x j t) (x k u) := by
    rcases hjk.lt_or_gt with e|e
    · exact hg i j k hij e s t u
    apply (h.last _ _ _).mpr
    rcases hik.lt_or_gt with d|d
    · exact hg i k j d e s u t
    · exact (h.flip _ _ _).mpr (hg k i j d hij u s t)
  exact h.end_mixed (fun i => x (2*i) false) (fun j => x (2*j+1) true)
    (fun _ _ h' => B.step _ _ (hf (by omega)) false)
    (fun _ _ h' => B.step _ _ (hf (by omega)) true)
    (fun _ _ => B.sep _ _)
    (fun i j k hij => ordered _ _ _ _ _ _ (by omega) (by omega) (by omega))
    (fun i j k hjk => (h.turn _ _ _).mpr (ordered _ _ _ _ _ _ (by omega) (by omega) (by omega)))

end blocks


section choose_blocks

variable {r : TriplePred}

theorem preserve_many {C T : Set ℝ} {F : Ultrafilter ℝ} (hc : C.Countable)
    (hC : C ∈ F) (hT : ¬T.Countable) (p : ℝ → ℝ → Prop)
    (h : ∀ y ∈ T, ∀ᶠ x in F, p y x) :
    ∀ᶠ x in F, ¬{y ∈ T | p y x}.Countable := by
  rw [Ultrafilter.eventually_not]
  intro hn
  let D := {x ∈ C | {y ∈ T | p y x}.Countable}
  have hd : D.Countable := hc.mono fun _ hx => hx.1
  have hd' : ∀ x ∈ D, {y ∈ T | p y x}.Countable := fun _ hx => hx.2
  apply hT
  apply (hd.biUnion hd').mono
  intro y hy
  have hev : ∀ᶠ x in F, x ∈ D := inter_mem hC hn
  obtain ⟨x,hx,hxy⟩ := (hev.and (h y hy)).exists
  exact mem_biUnion hx (show y ∈ {u ∈ T | p u x} from ⟨hy,hxy⟩)

/-- Choose a block of arbitrary finite size retaining uncountably many
future targets in each of two reservoirs. -/
theorem Paint.choose_many (h : Paint r) {C : Set ℝ} {F : Ultrafilter ℝ}
    (hc : C.Countable) (hC : C ∈ F) (n : ℕ) (T : Bool → Set ℝ)
    (ht : ∀ b, ¬(T b).Countable)
    (hblue : ∀ b, ∀ y ∈ T b, ∀ᶠ x in F, ∀ᶠ z in F, ¬r x z y)
    (p : ℝ → ℝ → Prop) (hp : ∀ b, ∀ y ∈ T b, ∀ᶠ x in F, p y x) :
    ∃ (v : Fin n → ℝ) (W : Bool → Set ℝ), (∀ i, v i ∈ C) ∧
      (∀ b, W b ⊆ T b ∧ ¬(W b).Countable) ∧
      ∀ b, ∀ y ∈ W b, (∀ i, p y (v i)) ∧ ∀ i j, i ≠ j → ¬r (v i) (v j) y := by
  induction n generalizing T p with
  | zero =>
    exact ⟨Fin.elim0,T,fun i => i.elim0,fun b => ⟨Subset.rfl,ht b⟩,
      fun _ _ _ => ⟨fun i => i.elim0,fun i => i.elim0⟩⟩
  | succ n ih =>
    let q (y x : ℝ) := p y x ∧ ∀ᶠ z in F, ¬r x z y
    have hev : ∀ᶠ x in F, ∀ b, ¬{y ∈ T b | q y x}.Countable := by
      apply eventually_all.mpr
      exact fun b => preserve_many hc hC (ht b) q
        (fun y hy => (hp b y hy).and (hblue b y hy))
    obtain ⟨x,hx,hx'⟩ := ((show ∀ᶠ x in F, x ∈ C from hC).and hev).exists
    let R (b : Bool) := {y ∈ T b | q y x}
    obtain ⟨v,W,hv,hW,hr⟩ := ih R hx' (fun b y hy => hblue b y hy.1)
      (fun y z => p y z ∧ ¬r x z y) (fun b y hy => (hp b y hy.1).and hy.2.2)
    refine ⟨Fin.cons x v,W,?_,fun b => ⟨fun _ h => ((hW b).1 h).1,(hW b).2⟩,?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => exact hx
      | succ i => exact hv i
    · intro b y hy
      have hb := hr b y hy
      constructor
      · intro i
        cases i using Fin.cases with
        | zero => exact ((hW b).1 hy).2.1
        | succ i => exact (hb.1 i).1
      · intro i j hij
        cases i using Fin.cases <;> cases j using Fin.cases
        · exact (hij rfl).elim
        · exact (hb.1 _).2
        · exact mt (h.flip _ _ _).mp (hb.1 _).2
        · exact hb.2 _ _ (fun e => hij (congrArg Fin.succ e))

def Before (S T : Set ℝ) : Prop := ∀ x ∈ S, ∀ y ∈ T, x < y

theorem Paint.grow (h : Paint r) (bin : Binary) (S : Set ℝ) (hs : ¬ S.Countable)
    (T : Bool → Set ℝ) (ht : ∀ b, ¬(T b).Countable)
    (sep : ∀ b, Before S (T b) ∨ Before (T b) S) (n : ℕ) :
    ∃ (v : Fin n → ℝ) (W : Bool → Set ℝ), (∀ i, v i ∈ S) ∧
      (∀ b, W b ⊆ T b ∧ ¬(W b).Countable) ∧
      ∀ b, ∀ y ∈ W b, ∀ i j, i ≠ j → ¬r (v i) (v j) y := by
  obtain ⟨C,F,z,hcs,hc,hl⟩ := source_filter bin S hs
  let Q (y : ℝ) := ∀ᶠ x in F, ∀ᶠ w in F, r x w y
  let R (b : Bool) := {y ∈ T b | ¬Q y}
  have hu (b : Bool) : ¬(R b).Countable := by
    have hp : Before C (T b) ∨ Before (T b) C :=
      (sep b).imp (fun h x hx => h x (hcs hx)) (fun h y hy x hx => h y hy x (hcs hx))
    have hh := h.sparse bin interleave hc hl hp
    intro h'
    apply ht b
    apply (hh.union h').mono
    intro y hy
    by_cases h : Q y
    · exact Or.inl ⟨hy,h⟩
    · exact Or.inr ⟨hy,h⟩
  have hb (b : Bool) (y : ℝ) (hy : y ∈ R b) : ∀ᶠ x in F, ∀ᶠ w in F, ¬r x w y := by
    simpa only [Ultrafilter.eventually_not] using hy.2
  obtain ⟨v,W,hv,hw,hh⟩ := h.choose_many hc hl.1 n R hu hb
    (fun _ _ => True) (fun _ _ _ => Eventually.of_forall fun _ => trivial)
  exact ⟨v,W,fun i => hcs (hv i),fun b => ⟨fun _ hy => ((hw b).1 hy).1,(hw b).2⟩,
    fun b y hy => (hh b y hy).2⟩

end choose_blocks


structure Pool where
  sets : Bool → Set ℝ
  many : ∀ b, ¬(sets b).Countable
  sep : Before (sets false) (sets true)

section growth

variable {r : TriplePred}

theorem Paint.one (h : Paint r) (bin : Binary) (n : ℕ) (T : Pool) (t : Bool) :
    ∃ (v : Fin (n+1) → ℝ) (W : Pool),
      (∀ i, v i ∈ T.sets t) ∧ (∀ b, W.sets b ⊆ T.sets b) ∧
      (∀ i, ∀ y ∈ W.sets t, v i < y) ∧
      ∀ i j, i ≠ j → ∀ b, ∀ y ∈ W.sets b, ¬r (v i) (v j) y := by
  obtain ⟨z,hz,hz'⟩ := find_split (T.sets t) (T.many t)
  let A := T.sets t ∩ Iio z
  let U (b : Bool) := if b = t then T.sets t ∩ Ioi z else T.sets b
  have sub (b : Bool) : U b ⊆ T.sets b := by
    by_cases he : b = t
    · subst b;simp [U]
    · simp [U,he]
  have hu (b : Bool) : ¬(U b).Countable := by
    unfold U
    split
    · exact hz'
    · exact T.many _
  have hs (b : Bool) : Before A (U b) ∨ Before (U b) A := by
    by_cases he : b = t
    · subst b
      left
      intro x hx y hy
      simp only [U,if_true] at hy
      exact lt_trans hx.2 hy.2
    cases t <;> cases b
    · contradiction
    · exact Or.inl fun x hx y hy => T.sep _ hx.1 _ (sub _ hy)
    · exact Or.inr fun y hy x hx => T.sep _ (sub _ hy) _ hx.1
    · contradiction
  obtain ⟨v,W,hv,hw,hb⟩ := h.grow bin A hz U hu hs (n+1)
  have incl (b : Bool) : W b ⊆ T.sets b := (hw b).1.trans (sub b)
  let V : Pool := ⟨W,fun b => (hw b).2,fun x hx y hy =>
    T.sep x (incl _ hx) y (incl _ hy)⟩
  refine ⟨v,V,fun i => (hv i).1,incl,?_,fun i j hij b y hy => hb b y hy i j hij⟩
  intro i y hy
  have hy' := (hw t).1 hy
  simp only [U,if_true] at hy'
  exact lt_trans (hv i).2 hy'.2

theorem Paint.two (h : Paint r) (bin : Binary) (n : ℕ) (T : Pool) :
    ∃ (v : Bool → Fin (n+1) → ℝ) (W : Pool),
      (∀ b i, v b i ∈ T.sets b) ∧ (∀ b, W.sets b ⊆ T.sets b) ∧
      (∀ b i, ∀ y ∈ W.sets b, v b i < y) ∧
      ∀ b i j, i ≠ j → ∀ t, ∀ y ∈ W.sets t, ¬r (v b i) (v b j) y := by
  obtain ⟨v,S,hv,hs,hsep,hb⟩ := h.one bin n T false
  obtain ⟨w,W,hw,hw',hsep',hb'⟩ := h.one bin n S true
  refine ⟨fun b => if b then w else v,W,?_,fun b => (hw' b).trans (hs b),?_,?_⟩
  · rintro (_|_) i
    · exact hv i
    · exact hs _ (hw i)
  · rintro (_|_) i y hy
    · exact hsep i y (hw' _ hy)
    · exact hsep' i y hy
  · rintro (_|_) i j hij t y hy
    · exact hb i j hij t y (hw' t hy)
    · exact hb' i j hij t y hy

theorem Paint.done (h : Paint r) : False := by
  have bin := binary regularize approximate interleave
  obtain ⟨z,hz,hz'⟩ := find_split Set.univ (fun hc => not_countable (Set.countable_univ_iff.mp hc))
  let start : Pool := ⟨fun b => if b then Set.univ ∩ Ioi z else Set.univ ∩ Iio z,
    by rintro (_|_);exact hz;exact hz',fun _ hx _ hy => lt_trans hx.2 hy.2⟩
  choose v next hv hs hsep hb using fun n T => h.two bin n T
  let R : ℕ → Pool := Nat.rec start next
  have anti (b : Bool) : Antitone (fun n => (R n).sets b) :=
    antitone_nat_of_succ_le fun n => hs n (R n) b
  let pt (x : Cell) (b : Bool) := v x.1 (R x.1) b x.2
  have keep (x : Cell) (b : Bool) (n : ℕ) (hn : n ≤ x.1) : pt x b ∈ (R n).sets b :=
    anti b hn (hv _ _ _ _)
  apply h.no_blocks
  exact ⟨pt,fun x y hxy b => hsep x.1 (R x.1) b x.2 _ (keep y b _ (Nat.succ_le_of_lt hxy)),
    fun x y => start.sep _ (keep x false 0 (Nat.zero_le _)) _ (keep y true 0 (Nat.zero_le _)),
    fun n i j hij x hnx b t =>
      hb n (R n) b i j hij t _ (keep x t _ (Nat.succ_le_of_lt hnx))⟩

end growth


/-- Extend a coloring by declaring every triple with a repetition red. -/
theorem answer : Erdos70.RealCardinalRamsey3 (ω * 2) 4 := by
  intro r hs
  by_contra hn
  obtain ⟨hred,hblue⟩ := not_or.mp hn
  let p (x y z : ℝ) := x ≠ y → y ≠ z → x ≠ z → r x y z
  apply Paint.done (r := p)
  constructor
  · intro x y z
    exact ⟨fun h hyx hxz hyz =>
      (hs x y z hyx.symm hyz hxz).1.mp (h hyx.symm hyz hxz),
      fun h hxy hyz hxz =>
      (hs x y z hxy hyz hxz).1.mpr (h hxy.symm hxz hyz)⟩
  · intro x y z
    exact ⟨fun h hxz hzy hxy =>
      (hs x y z hxy hzy.symm hxz).2.mp (h hxy hzy.symm hxz),
      fun h hxy hyz hxz =>
      (hs x y z hxy hyz hxz).2.mpr (h hxz hyz.symm hxy)⟩
  · intro x y z h
    unfold p at h
    push Not at h
    exact ⟨h.1,h.2.1,h.2.2.1⟩
  · rintro ⟨s,hcard,h⟩
    apply hblue
    exact ⟨s,by simpa using hcard,fun _ hx _ hy _ hz hxy hyz hxz hc =>
      h hx hy hz hxy hyz hxz (fun _ _ _ => hc)⟩
  · rintro ⟨e,h⟩
    apply hred
    exact ⟨e,fun _ hx _ hy _ hz hxy hyz hxz => h hx hy hz hxy hyz hxz hxy hyz hxz⟩

end
end OpenProblemsAttempt


open Erdos70
open Erdos70.erdos_70
open Erdos70.erdos_70.variants
open Cardinal Ordinal
open scoped Cardinal

namespace OpenProblemsAttempt

theorem solution : RealCardinalRamsey3 (ω * 2) 4 := by
  exact answer

end OpenProblemsAttempt
