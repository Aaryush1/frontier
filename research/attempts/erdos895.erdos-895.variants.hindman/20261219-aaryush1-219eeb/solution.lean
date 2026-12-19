import FormalConjectures.ErdosProblems.«895»
/-!
# Independent finite sums with a clique bound

The stronger result works for every fixed forbidden clique size r.
The generators are positive and each dominates the sum of its
predecessors, so there are exactly 2^k - 1 nonempty sums.

The earlier formal proof of the triangle-free statement was reported
in lefttosolve2/open-math-agents PR 3096 (and a shorter proof in PR
13004). Our argument and Lean development were derived independently.
Afterwards we learned from PR 3096's description that it too uses an
idempotent ultrafilter, a pair analysis and compactness.

We represent the joint distribution of two sums by a word with three
idempotent letters. A two-letter block can be realized simultaneously
on every ordered pair of r rows. Composing these blocks using
idempotence shows that any word involving both coordinates has this
property and therefore cannot concentrate on the edges.
-/
namespace OpenProblemsAttempt
open Cardinal SimpleGraph Filter
attribute [local instance] Ultrafilter.addSemigroup

def Rapid895 {k : ℕ} (a : Fin k → ℕ) : Prop :=
  StrictMono a ∧ ∀ i, (∑ j ∈ Finset.Iio i, a j) < a i

def FS895 {k : ℕ} (a : Fin k → ℕ) : Set ℕ :=
  {m | ∃ S : Finset (Fin k), S.Nonempty ∧ m = ∑ i ∈ S, a i}

def InfiniteClaim895 (r k : ℕ) : Prop :=
  ∀ E : ℕ → ℕ → Prop, (¬ ∃ f : Fin r → ℕ, ∀ i j, i < j → E (f i) (f j)) →
    ∃ a : Fin k → ℕ, Rapid895 a ∧ ∀ x ∈ FS895 a, ∀ y ∈ FS895 a, ¬ E x y

def FiniteClaim895 (r k : ℕ) : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ G : SimpleGraph (Set.Icc 1 n), G.CliqueFree r →
    ∃ a : Fin k → ℕ, Rapid895 a ∧ ∃ I : Set (Set.Icc 1 n), G.IsIndepSet I ∧
      Subtype.val '' I = FS895 a

abbrev Pair895 := Ultrafilter (ℕ × ℕ)
def a895 (p : Ultrafilter ℕ) : Pair895 := p.map (fun n ↦ (n,0))
def b895 (p : Ultrafilter ℕ) : Pair895 := p.map (fun n ↦ (0,n))
def c895 (p : Ultrafilter ℕ) : Pair895 := p.map (fun n ↦ (n,n))
def Letter895 (p : Ultrafilter ℕ) (q : Pair895) : Prop :=
  q = a895 p ∨ q = b895 p ∨ q = c895 p

def Same895 (r : ℕ) (q : Pair895) : Prop :=
  ∃ u : Ultrafilter (Fin r → ℕ), ∀ i j, i < j → u.map (fun x ↦ (x i,x j)) = q

inductive Word895 (p : Ultrafilter ℕ) : Pair895 → Prop
  | empty : Word895 p (pure (0 : ℕ × ℕ))
  | snoc {q t} : Word895 p q → Letter895 p t → Word895 p (q+t)

def Sample895 (k : ℕ) (p : Ultrafilter ℕ) : Prop :=
  ∃ u : Ultrafilter (Fin k → ℕ), (∀ᶠ a in (u : Filter (Fin k → ℕ)), Rapid895 a) ∧
    ∀ S T : Finset (Fin k), Word895 p (u.map (fun a ↦ ((∑ i ∈ S, a i), ∑ i ∈ T, a i)))

theorem uMapAdd895 {M N : Type} [AddSemigroup M] [AddSemigroup N]
    (f : M → N) (hf : ∀ a b, f (a+b) = f a + f b) (u v : Ultrafilter M) :
    (u+v).map f = u.map f + v.map f := by
  apply Ultrafilter.coe_inj.mp
  apply Filter.ext'
  intro Q
  simp only [Ultrafilter.coe_map, eventually_map, Ultrafilter.eventually_add, hf]

theorem uMapComp895 {X Y Z : Type} (u : Ultrafilter X) (f : X → Y) (g : Y → Z) :
    (u.map f).map g = u.map (fun x ↦ g (f x)) := by
  apply Ultrafilter.coe_inj.mp
  simp only [Ultrafilter.coe_map, Filter.map_map, Function.comp_def]

theorem uMapPure895 {X Y : Type} (f : X → Y) (x : X) :
    (pure x : Ultrafilter X).map f = pure (f x) := by
  apply Ultrafilter.coe_inj.mp
  apply Filter.ext'
  intro Q
  rfl

theorem uMapConst895 {X Y : Type} (u : Ultrafilter X) (y : Y) :
    u.map (fun _ ↦ y) = pure y := by
  apply Ultrafilter.coe_inj.mp
  apply Filter.ext'
  intro Q
  change (∀ᶠ _ in (u : Filter X), Q y) ↔ Q y
  exact eventually_const

theorem uZeroAdd895 {M : Type} [AddMonoid M] (u : Ultrafilter M) : pure (0:M) + u = u := by
  apply Ultrafilter.coe_inj.mp
  apply Filter.ext'
  intro Q
  change (∀ᶠ x in u, Q (0+x)) ↔ ∀ᶠ x in u, Q x
  simp only [zero_add]

theorem uAddZero895 {M : Type} [AddMonoid M] (u : Ultrafilter M) : u + pure (0:M) = u := by
  apply Ultrafilter.coe_inj.mp
  apply Filter.ext'
  intro Q
  change (∀ᶠ x in u, Q (x+0)) ↔ ∀ᶠ x in u, Q x
  simp only [add_zero]

theorem letterIdem895 {p : Ultrafilter ℕ} (hp : p+p=p) {q : Pair895}
    (hq : Letter895 p q) : q+q=q := by
  have h (f : ℕ → ℕ × ℕ) (hf : ∀ a b, f (a+b) = f a + f b) :
      p.map f + p.map f = p.map f := by
    rw [← uMapAdd895 f hf, hp]
  rcases hq with rfl|rfl|rfl
  · exact h (fun n ↦ (n,0)) (fun _ _ ↦ rfl)
  · exact h (fun n ↦ (0,n)) (fun _ _ ↦ rfl)
  · exact h (fun n ↦ (n,n)) (fun _ _ ↦ rfl)

/-- The free ultrafilters form a compact subsemigroup under ordered
addition and hence contain an idempotent. -/
theorem free895 : ∃ p : Ultrafilter ℕ, (p : Filter ℕ) ≤ atTop ∧ p+p=p := by
  let F : Set (Ultrafilter ℕ) := {p | (p : Filter ℕ) ≤ atTop}
  have hc : IsClosed F := by
    have eqF : F = ⋂ s ∈ (atTop : Filter ℕ), {p : Ultrafilter ℕ | s ∈ p} := by
      ext p
      rw [Set.mem_iInter₂]
      exact ⟨fun h s hs ↦ h hs, fun h _ hs ↦ h _ hs⟩
    rw [eqF]
    exact isClosed_iInter fun s ↦ isClosed_iInter fun _ ↦ ultrafilter_isClosed_basic s
  refine exists_idempotent_in_compact_add_subsemigroup Ultrafilter.continuous_add_left F
    ⟨Ultrafilter.of atTop, Ultrafilter.of_le _⟩ hc.isCompact ?_
  intro q _ p hp
  change ((q + p : Ultrafilter ℕ) : Filter ℕ) ≤ atTop
  apply tendsto_id'.mp
  apply tendsto_atTop.2
  intro N
  change ∀ᶠ n in (q + p : Ultrafilter ℕ), N ≤ n
  rw [Ultrafilter.eventually_add]
  exact Eventually.of_forall fun n ↦
    ((eventually_ge_atTop N).filter_mono hp).mono fun m hm ↦ hm.trans (Nat.le_add_left _ _)

/-- Fill one coordinate without changing earlier coordinates. -/
private def pulse895 {k : ℕ} (i : Fin k) (n : ℕ) (j : Fin k) : ℕ :=
  if j = i then n else 0

private theorem sumPulse895 {k : ℕ} (i : Fin k) (n : ℕ) (S : Finset (Fin k)) :
    (∑ j ∈ S, pulse895 i n j) = if i ∈ S then n else 0 := by
  simp [pulse895]

private def observeSums895 {k : ℕ} (S T : Finset (Fin k)) (a : Fin k → ℕ) : ℕ × ℕ :=
  ((∑ i ∈ S, a i), ∑ i ∈ T, a i)

/-- Each new coordinate contributes a left, right or shared letter, or
nothing if omitted by both subsets. -/
private theorem pulseWord895 {k : ℕ} {p : Ultrafilter ℕ}
    (i : Fin k) (S T : Finset (Fin k)) (u : Ultrafilter (Fin k → ℕ))
    (hu : Word895 p (u.map (observeSums895 S T))) :
    Word895 p ((u + p.map (pulse895 i)).map (observeSums895 S T)) := by
  have hadd (a b : Fin k → ℕ) :
      observeSums895 S T (a+b) = observeSums895 S T a + observeSums895 S T b := by
    ext <;> simp [observeSums895, Finset.sum_add_distrib]
  rw [uMapAdd895 _ hadd, uMapComp895]
  by_cases hi : i ∈ S
  · by_cases hj : i ∈ T
    · apply Word895.snoc hu
      right; right
      simp [observeSums895, sumPulse895, hi, hj, c895]
    · apply Word895.snoc hu
      left
      simp [observeSums895, sumPulse895, hi, hj, a895]
  · by_cases hj : i ∈ T
    · apply Word895.snoc hu
      right; left
      simp [observeSums895, sumPulse895, hi, hj, b895]
    · have he : (fun n ↦ observeSums895 S T (pulse895 i n)) = fun _ ↦ (0 : ℕ × ℕ) := by
        funext n
        simp [observeSums895, sumPulse895, hi, hj]
      rwa [he, uMapConst895, uAddZero895]

/-- Sample the coordinates in increasing order from a free ultrafilter.
Each new coordinate can dominate all earlier entries combined. Every
pair of subset sums has an ordered word as its distribution. -/
theorem sample895 (k : ℕ) {p : Ultrafilter ℕ} (hp : (p : Filter ℕ) ≤ atTop) :
    Sample895 k p := by
  have build (m : ℕ) (hm : m ≤ k) :
      ∃ u : Ultrafilter (Fin k → ℕ),
        (∀ᶠ a in (u : Filter (Fin k → ℕ)),
          ∀ i : Fin k, i.val < m → (∑ j ∈ Finset.Iio i, a j) < a i) ∧
        ∀ S T : Finset (Fin k), Word895 p (u.map (observeSums895 S T)) := by
    induction m with
    | zero =>
      refine ⟨pure (0 : Fin k → ℕ), Eventually.of_forall fun _ _ h ↦ (Nat.not_lt_zero _ h).elim,
        fun S T ↦ ?_⟩
      rw [uMapPure895]
      have hz : observeSums895 S T 0 = 0 := by simp [observeSums895]
      rw [hz]
      exact Word895.empty
    | succ m ih =>
      obtain ⟨u,hu,hw⟩ := ih (by omega)
      let i : Fin k := ⟨m,hm⟩
      refine ⟨u + p.map (pulse895 i), ?_, fun S T ↦ pulseWord895 i S T u (hw S T)⟩
      rw [Ultrafilter.eventually_add]
      filter_upwards [hu] with a ha
      rw [Ultrafilter.coe_map, eventually_map]
      filter_upwards [(eventually_gt_atTop (∑ j ∈ Finset.Iio i, a j)).filter_mono hp] with n hn
      intro j hj
      have he : i ∉ Finset.Iio j := by
        rw [Finset.mem_Iio]
        change ¬ m < j.val
        omega
      simp only [Pi.add_apply, Finset.sum_add_distrib, sumPulse895, if_neg he, add_zero]
      by_cases h : j = i
      · subst j
        simpa [pulse895] using hn.trans_le (Nat.le_add_left n (a i))
      · have hlt : j.val < m := by
          have hne : j.val ≠ m := fun e ↦ h (Fin.ext e)
          omega
        simpa [pulse895,h] using ha j hlt
  obtain ⟨u,hu,hw⟩ := build k le_rfl
  refine ⟨u,?_,hw⟩
  filter_upwards [hu] with a ha
  refine ⟨?_,fun i ↦ ha i i.isLt⟩
  intro i j hij
  exact (Finset.single_le_sum (fun r _ ↦ Nat.zero_le (a r))
    (Finset.mem_Iio.mpr hij)).trans_lt (ha j j.isLt)

/-- For an ordered pair of rows, a sequence of zero or idempotent
increments realizes x+y as soon as all occurrences of x precede all
occurrences of y and each occurs at least once. -/
private theorem stages895 {r : ℕ} {x y : Pair895} (hx : x+x=x) (hy : y+y=y)
    (u : ℕ → Ultrafilter (Fin r → ℕ))
    (h : ∀ i j : Fin r, i < j → ∃ s t : ℕ, s < t ∧ t < r ∧
      ∀ k, let v := (u k).map fun z ↦ (z i,z j)
           (k < s → v = pure (0 : ℕ × ℕ)) ∧
           (k = s → v = x) ∧
           (s < k → k < t → v = x ∨ v = pure (0 : ℕ × ℕ)) ∧
           (k = t → v = y) ∧
           (t < k → v = y ∨ v = pure (0 : ℕ × ℕ))) :
    Same895 r (x+y) := by
  let w : ℕ → Ultrafilter (Fin r → ℕ) :=
    Nat.rec (motive := fun _ ↦ Ultrafilter (Fin r → ℕ)) (pure 0) (fun k z ↦ z + u k)
  refine ⟨w r,?_⟩
  intro i j hij
  obtain ⟨s,t,hst,htr,step⟩ := h i j hij
  let f := fun z : Fin r → ℕ ↦ (z i,z j)
  have ind (k : ℕ) : (w k).map f =
      if k ≤ s then pure (0 : ℕ × ℕ) else if k ≤ t then x else x+y := by
    induction k with
    | zero =>
      rw [if_pos (Nat.zero_le _)]
      exact uMapPure895 f _
    | succ k ih =>
      change (w k + u k).map f = _
      rw [uMapAdd895 f (fun _ _ ↦ rfl),ih]
      obtain ⟨a,b,c,d,e⟩ := step k
      rcases lt_trichotomy k s with h|h|h
      · rw [if_pos h.le, if_pos (by omega : k+1 ≤ s),uZeroAdd895]
        exact a h
      · rw [if_pos h.le, if_neg (by omega : ¬ k+1 ≤ s), if_pos (by omega : k+1 ≤ t),uZeroAdd895]
        exact b h
      rw [if_neg h.not_ge,if_neg (by omega : ¬ k+1 ≤ s)]
      rcases lt_trichotomy k t with ht|ht|ht
      · rw [if_pos ht.le, if_pos (by omega : k+1 ≤ t)]
        rcases c h ht with he|he
        · exact (congrArg (x + ·) he).trans hx
        · exact (congrArg (x + ·) he).trans (uAddZero895 _)
      · rw [if_pos ht.le, if_neg (by omega : ¬ k+1 ≤ t)]
        exact congrArg (x + ·) (d ht)
      · rw [if_neg ht.not_ge, if_neg (by omega : ¬ k+1 ≤ t)]
        rcases e ht with he|he
        · exact (congrArg (x+y + ·) he).trans ((add_assoc x y y).trans (congrArg (x + ·) hy))
        · exact (congrArg (x+y + ·) he).trans (uAddZero895 _)
  simpa only [if_neg (show ¬r ≤ s by omega), if_neg htr.not_ge] using ind r

/-- Singleton rows produce the ordered pair AB. -/
private theorem singleton895 (r : ℕ) {p : Ultrafilter ℕ} (hp : p+p=p) :
    Same895 r (a895 p + b895 p) := by
  let u := fun k : ℕ ↦ p.map fun n (i : Fin r) ↦ if i.val = k then n else 0
  refine stages895 (letterIdem895 hp (.inl rfl))
    (letterIdem895 hp (.inr (.inl rfl))) u ?_
  intro i j h
  refine ⟨i,j,h,j.isLt,?_⟩
  intro k
  dsimp only [u]
  rw [uMapComp895]
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro hk
    simp only [if_neg (show i.val ≠ k by omega),if_neg (show j.val ≠ k by omega)]
    exact uMapConst895 p _
  · intro hk
    simp only [if_pos hk.symm,if_neg (show j.val ≠ k by omega)]
    rfl
  · intro h₁ h₂
    right
    simp only [if_neg (show i.val ≠ k by omega),if_neg (show j.val ≠ k by omega)]
    exact uMapConst895 p _
  · intro hk
    simp only [if_pos hk.symm,if_neg (show i.val ≠ k by omega)]
    rfl
  · intro hk
    right
    simp only [if_neg (show i.val ≠ k by omega),if_neg (show j.val ≠ k by omega)]
    exact uMapConst895 p _

/-- Nested suffixes produce AC. -/
private theorem suffix895 (r : ℕ) {p : Ultrafilter ℕ} (hp : p+p=p) :
    Same895 r (a895 p + c895 p) := by
  let u := fun k : ℕ ↦ p.map fun n (i : Fin r) ↦ if i.val ≤ k then n else 0
  refine stages895 (letterIdem895 hp (.inl rfl))
    (letterIdem895 hp (.inr (.inr rfl))) u ?_
  intro i j h
  refine ⟨i,j,h,j.isLt,?_⟩
  intro k
  dsimp only [u]
  rw [uMapComp895]
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro hk
    simp only [if_neg (show ¬i.val ≤ k by omega),if_neg (show ¬j.val ≤ k by omega)]
    exact uMapConst895 p _
  · intro hk
    simp only [if_pos (show i.val ≤ k by omega),if_neg (show ¬j.val ≤ k by omega)]
    rfl
  · intro h₁ h₂
    left
    simp only [if_pos (show i.val ≤ k by omega),if_neg (show ¬j.val ≤ k by omega)]
    rfl
  · intro hk
    simp only [if_pos (show i.val ≤ k by omega),if_pos (show j.val ≤ k by omega)]
    rfl
  · intro hk
    left
    simp only [if_pos (show i.val ≤ k by omega),if_pos (show j.val ≤ k by omega)]
    rfl

/-- Nested prefixes produce CB. -/
private theorem prefix895 (r : ℕ) {p : Ultrafilter ℕ} (hp : p+p=p) :
    Same895 r (c895 p + b895 p) := by
  let u := fun k : ℕ ↦ p.map fun n (i : Fin r) ↦ if k ≤ i.val then n else 0
  refine stages895 (letterIdem895 hp (.inr (.inr rfl)))
    (letterIdem895 hp (.inr (.inl rfl))) u ?_
  intro i j h
  refine ⟨0,i.val+1,by omega,by omega,?_⟩
  intro k
  dsimp only [u]
  rw [uMapComp895]
  refine ⟨by omega,?_,?_,?_,?_⟩
  · intro hk
    simp only [if_pos (show k ≤ i.val by omega),if_pos (show k ≤ j.val by omega)]
    rfl
  · intro h₁ h₂
    left
    simp only [if_pos (show k ≤ i.val by omega),if_pos (show k ≤ j.val by omega)]
    rfl
  · intro hk
    simp only [if_neg (show ¬k ≤ i.val by omega),if_pos (show k ≤ j.val by omega)]
    rfl
  · intro hk
    by_cases hj : k ≤ j.val
    · left
      simp only [if_neg (show ¬k ≤ i.val by omega),if_pos hj]
      rfl
    · right
      simp only [if_neg (show ¬k ≤ i.val by omega),if_neg hj]
      exact uMapConst895 p _

private theorem reverse895 {r : ℕ} {x y : Pair895} (h : Same895 r (x+y)) :
    Same895 r (x.map Prod.swap + y.map Prod.swap) := by
  obtain ⟨u,hu⟩ := h
  refine ⟨u.map (fun z i ↦ z i.rev),?_⟩
  intro i j hij
  rw [← uMapAdd895 Prod.swap (fun _ _ ↦ rfl), ← hu j.rev i.rev (Fin.rev_lt_rev.mpr hij)]
  rw [uMapComp895, uMapComp895]
  rfl

/-- Each two-letter block with distinct letters can be realized with
the same ordered pair marginal on every pair of rows. -/
theorem block895 (r : ℕ) {p : Ultrafilter ℕ} (hp : p+p=p) {x y : Pair895}
    (hx : Letter895 p x) (hy : Letter895 p y) (hne : x ≠ y) : Same895 r (x+y) := by
  have ha : (a895 p).map Prod.swap = b895 p := by unfold a895; rw [uMapComp895]; rfl
  have hb : (b895 p).map Prod.swap = a895 p := by unfold b895; rw [uMapComp895]; rfl
  have hc : (c895 p).map Prod.swap = c895 p := by unfold c895; rw [uMapComp895]; rfl
  rcases hx with rfl|rfl|rfl <;> rcases hy with rfl|rfl|rfl
  · exact (hne rfl).elim
  · exact singleton895 r hp
  · exact suffix895 r hp
  · simpa only [ha,hb] using reverse895 (singleton895 r hp)
  · exact (hne rfl).elim
  · simpa only [ha,hc] using reverse895 (suffix895 r hp)
  · simpa only [hb,hc] using reverse895 (prefix895 r hp)
  · exact prefix895 r hp
  · exact (hne rfl).elim

/-- Simultaneously realizable pair distributions are closed under
ordered addition of independent samples. -/
theorem sameAdd895 {r : ℕ} {x y : Pair895} (hx : Same895 r x) (hy : Same895 r y) :
    Same895 r (x+y) := by
  obtain ⟨u,hu⟩ := hx
  obtain ⟨v,hv⟩ := hy
  refine ⟨u+v,fun i j hij ↦ ?_⟩
  rw [uMapAdd895 _ (fun _ _ ↦ rfl), hu i j hij, hv i j hij]

theorem sameDiag895 (r : ℕ) (p : Ultrafilter ℕ) : Same895 r (c895 p) := by
  refine ⟨p.map (fun n (_ : Fin r) ↦ n),fun i j _ ↦ ?_⟩
  rw [uMapComp895]
  rfl

def Blocks895 (r : ℕ) (p : Ultrafilter ℕ) : Prop :=
  ∀ {x y : Pair895}, Letter895 p x → Letter895 p y → x ≠ y → Same895 r (x+y)

/-- A word of idempotent letters is either empty, confined to one axis,
or simultaneously realizable with an absorbable last letter. For the
inductive step, if the new letter t differs from the last letter s,
realize the two-letter block s+t and use q+(s+t) = q+t. -/
theorem pattern895 {r : ℕ} {p : Ultrafilter ℕ} (hp : p+p=p) (hblock : Blocks895 r p)
    {q : Pair895} (hw : Word895 p q) :
    q = pure (0 : ℕ × ℕ) ∨ q = a895 p ∨ q = b895 p ∨
      (Same895 r q ∧ ∃ t, Letter895 p t ∧ q+t=q) := by
  induction hw with
  | empty => exact .inl rfl
  | @snoc q t _ ht ih =>
    have htail : ∃ s, Letter895 p s ∧ (q+t)+s = q+t :=
      ⟨t,ht,by rw [add_assoc, letterIdem895 hp ht]⟩
    have hlast (hs : Same895 r (q+t)) := And.intro hs htail
    rcases ih with rfl | rfl | rfl | ⟨h, s, hs, he⟩
    · rw [uZeroAdd895]
      rcases ht with rfl | rfl | rfl
      · exact .inr (.inl rfl)
      · exact .inr (.inr (.inl rfl))
      · exact .inr (.inr (.inr ⟨sameDiag895 r p, c895 p, .inr (.inr rfl),
          letterIdem895 hp (.inr (.inr rfl))⟩))
    · by_cases e : a895 p = t
      · subst t
        exact .inr (.inl (letterIdem895 hp ht))
      · exact .inr (.inr (.inr (hlast (hblock (.inl rfl) ht e))))
    · by_cases e : b895 p = t
      · subst t
        exact .inr (.inr (.inl (letterIdem895 hp ht)))
      · exact .inr (.inr (.inr (hlast (hblock (.inr (.inl rfl)) ht e))))
    · refine .inr (.inr (.inr (hlast ?_)))
      by_cases e : s = t
      · rwa [← e,he]
      · have h' := sameAdd895 h (hblock hs ht e)
        rwa [← add_assoc, he] at h'

/-- If a relation holds with a simultaneously realizable distribution,
the relation contains a forward complete pattern on r positions. -/
theorem null895 {r : ℕ} {E : ℕ → ℕ → Prop}
    (hc : ¬ ∃ f : Fin r → ℕ, ∀ i j, i < j → E (f i) (f j))
    {q : Pair895} (h : Same895 r q) : ∀ᶠ z in (q : Filter (ℕ × ℕ)), ¬ E z.1 z.2 := by
  obtain ⟨u,hu⟩ := h
  apply Ultrafilter.eventually_not.mpr
  intro he
  have pair (i j : Fin r) : ∀ᶠ f in (u : Filter (Fin r → ℕ)), i < j → E (f i) (f j) := by
    by_cases hij : i < j
    · have h' := he
      rw [← hu i j hij, Ultrafilter.coe_map, eventually_map] at h'
      exact h'.mono fun _ h' _ ↦ h'
    · exact Eventually.of_forall fun _ h ↦ (hij h).elim
  exact hc ((eventually_all.mpr fun i ↦ eventually_all.mpr (pair i)).exists)

/-- Any two nonempty sums have a distribution giving a null set to
the edges. The excluded axial cases would force one of the sums zero. -/
theorem noEdge895 {r k : ℕ} {E : ℕ → ℕ → Prop}
    (hc : ¬ ∃ f : Fin r → ℕ, ∀ i j, i < j → E (f i) (f j))
    {p : Ultrafilter ℕ} (hp : p+p=p) (hb : Blocks895 r p)
    {u : Ultrafilter (Fin k → ℕ)} (hu : ∀ᶠ a in (u : Filter (Fin k → ℕ)), Rapid895 a)
    (S T : Finset (Fin k)) (hS : S.Nonempty) (hT : T.Nonempty)
    (hw : Word895 p (u.map (fun a ↦ ((∑ i ∈ S, a i), ∑ i ∈ T, a i)))) :
    ∀ᶠ a in (u : Filter (Fin k → ℕ)), ¬ E (∑ i ∈ S, a i) (∑ i ∈ T, a i) := by
  let q := u.map (fun a ↦ ((∑ i ∈ S, a i), ∑ i ∈ T, a i))
  have hpos : ∀ᶠ z in (q : Filter (ℕ × ℕ)), 0 < z.1 ∧ 0 < z.2 := by
    unfold q
    rw [Ultrafilter.coe_map, eventually_map]
    filter_upwards [hu] with a ha
    have h (i : Fin k) : 0 < a i := lt_of_le_of_lt (Nat.zero_le _) (ha.2 i)
    exact ⟨Finset.sum_pos (fun i _ ↦ h i) hS, Finset.sum_pos (fun i _ ↦ h i) hT⟩
  have hreal : Same895 r q := by
    change Word895 p q at hw
    rcases pattern895 hp hb hw with h|h|h|h
    · rw [h] at hpos
      have h0 : 0 < (0 : ℕ) := (show 0 < (0:ℕ) ∧ 0 < (0:ℕ) from hpos).1
      omega
    · rw [h,a895,Ultrafilter.coe_map,eventually_map] at hpos
      obtain ⟨_,_,he⟩ := hpos.exists
      exact (lt_irrefl 0 he).elim
    · rw [h,b895,Ultrafilter.coe_map,eventually_map] at hpos
      obtain ⟨_,he,_⟩ := hpos.exists
      exact (lt_irrefl 0 he).elim
    · exact h.1
  exact null895 hc hreal

theorem base895 {r k : ℕ} {p : Ultrafilter ℕ} (hp : p+p=p)
    (hb : Blocks895 r p) (hs : Sample895 k p) : InfiniteClaim895 r k := by
  intro E hc
  obtain ⟨u,hu,hw⟩ := hs
  have h : ∀ᶠ a in (u : Filter (Fin k → ℕ)),
      ∀ S T : Finset (Fin k), S.Nonempty → T.Nonempty →
        ¬ E (∑ i ∈ S, a i) (∑ i ∈ T, a i) := by
    apply eventually_all.mpr
    intro S
    apply eventually_all.mpr
    intro T
    by_cases hs' : S.Nonempty ∧ T.Nonempty
    · exact (noEdge895 hc hp hb hu S T hs'.1 hs'.2 (hw S T)).mono fun _ h _ _ ↦ h
    · exact Eventually.of_forall fun _ hS hT ↦ (hs' ⟨hS,hT⟩).elim
  obtain ⟨a,ha,h'⟩ := (hu.and h).exists
  refine ⟨a,ha,?_⟩
  rintro _ ⟨S,hS,rfl⟩ _ ⟨T,hT,rfl⟩
  exact h' S T hS hT

/-- Every two different subfamilies have different sums. At the last
position where they differ, that entry dominates all previous ones. -/
theorem rapidInj895 {k : ℕ} {a : Fin k → ℕ} (h : Rapid895 a) :
    Function.Injective (fun S : Finset (Fin k) ↦ ∑ i ∈ S, a i) := by
  intro S T he
  change (∑ i ∈ S, a i) = ∑ i ∈ T, a i at he
  let C := S ∩ T
  let U := S \ C
  let V := T \ C
  have hu : (∑ i ∈ U, a i) + (∑ i ∈ C, a i) = ∑ i ∈ S, a i :=
    Finset.sum_sdiff (Finset.inter_subset_left ..)
  have hv : (∑ i ∈ V, a i) + (∑ i ∈ C, a i) = ∑ i ∈ T, a i :=
    Finset.sum_sdiff (Finset.inter_subset_right ..)
  have eq : (∑ i ∈ U, a i) = ∑ i ∈ V, a i := add_right_cancel (hu.trans (he.trans hv.symm))
  by_cases hn : (U ∪ V).Nonempty
  · let m := (U ∪ V).max' hn
    have hm : m ∈ U ∪ V := Finset.max'_mem _ hn
    have hd : ¬ (m ∈ U ∧ m ∈ V) := by
      simp only [U,V,C,Finset.mem_sdiff,Finset.mem_inter]
      tauto
    have small (A : Finset (Fin k)) (ha : A ⊆ U ∪ V) (hnot : m ∉ A) :
        (∑ i ∈ A, a i) < a m := by
      apply lt_of_le_of_lt _ (h.2 m)
      apply Finset.sum_le_sum_of_subset
      intro i hi
      exact Finset.mem_Iio.mpr (lt_of_le_of_ne (Finset.le_max' _ i (ha hi))
        (fun e ↦ hnot (e ▸ hi)))
    rcases Finset.mem_union.mp hm with hx|hx
    · have hs := small V Finset.subset_union_right (fun hy ↦ hd ⟨hx,hy⟩)
      have hb := Finset.single_le_sum (fun i _ ↦ Nat.zero_le (a i)) hx
      exact (hs.not_ge (hb.trans eq.le)).elim
    · have hs := small U Finset.subset_union_left (fun hy ↦ hd ⟨hy,hx⟩)
      have hb := Finset.single_le_sum (fun i _ ↦ Nat.zero_le (a i)) hx
      exact (hs.not_ge (hb.trans eq.ge)).elim
  · ext i
    have hi : i ∉ U ∪ V := fun hm ↦ hn ⟨i,hm⟩
    simp only [U,V,C,Finset.mem_union,Finset.mem_sdiff,Finset.mem_inter] at hi
    tauto

/-- All nonempty subsums are distinct. -/
theorem cardFS895 {k : ℕ} {a : Fin k → ℕ} (h : Rapid895 a) :
    (FS895 a).ncard = 2^k - 1 := by
  let S := (Finset.univ : Finset (Finset (Fin k))).erase ∅
  let f := fun A : Finset (Fin k) ↦ ∑ i ∈ A, a i
  have he : FS895 a = f '' (S : Set (Finset (Fin k))) := by
    ext x
    simp only [FS895,Set.mem_ofPred_eq,Set.mem_image,Finset.mem_coe,S,Finset.mem_erase,
      Finset.mem_univ,and_true,Finset.nonempty_iff_ne_empty,f]
    exact exists_congr fun A ↦ and_congr_right fun _ ↦ eq_comm
  rw [he,Set.ncard_image_of_injective _ (rapidInj895 h)]
  simp [S]

/-- A forward clique in the adjacency relation of a simple graph
gives a copy of the complete graph. Injectivity is automatic. -/
private theorem noForward895 {V : Type} {r : ℕ} {G : SimpleGraph V}
    (hg : G.CliqueFree r) (f : Fin r → V) (h : ∀ i j, i < j → G.Adj (f i) (f j)) : False := by
  have ha {i j : Fin r} (hne : i ≠ j) : G.Adj (f i) (f j) := by
    rcases lt_or_gt_of_ne hne with hlt|hgt
    · exact h i j hlt
    · exact (h j i hgt).symm
  have hi : Function.Injective f := fun _ _ he ↦ by_contra fun hn ↦ (ha hn).ne he
  have hc : completeGraph (Fin r) ⊑ G :=
    ⟨⟨⟨f,fun h ↦ ha h.ne⟩,hi⟩⟩
  exact hc.not_cliqueFree hg

/-- The set of nonempty finite sums is finite and all its entries are positive. -/
private theorem fsBounds895 {k : ℕ} {a : Fin k → ℕ} (ha : Rapid895 a) :
    (FS895 a).Finite ∧ ∀ x ∈ FS895 a, 1 ≤ x := by
  constructor
  · refine (Set.finite_range (fun S : Finset (Fin k) ↦ ∑ i ∈ S, a i)).subset ?_
    rintro x ⟨S,_,rfl⟩
    exact ⟨S,rfl⟩
  · rintro x ⟨S,hS,rfl⟩
    obtain ⟨i,hi⟩ := hS
    have hpos : 1 ≤ a i := Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le _) (ha.2 i))
    exact hpos.trans (Finset.single_le_sum (fun j _ ↦ Nat.zero_le (a j)) hi)

/-- If counterexamples exist on unbounded intervals, pull their edges
back to the naturals and take an ultrafilter limit. A single clique
or a single finite family of nonedges transfers to one finite instance. -/
theorem transfer895 {r k : ℕ} (hinf : InfiniteClaim895 r k) :
    FiniteClaim895 r k := by
  classical
  unfold FiniteClaim895
  by_contra hf
  have bad (m : ℕ) : ∃ n ≥ m+1, ∃ G : SimpleGraph (Set.Icc 1 n), G.CliqueFree r ∧
      ¬ (∃ a : Fin k → ℕ, Rapid895 a ∧ ∃ I : Set (Set.Icc 1 n), G.IsIndepSet I ∧
              Subtype.val '' I = FS895 a) := by
    obtain ⟨n,hn,h⟩ :=
      frequently_atTop.1 (not_eventually.mp hf) (m+1)
    push Not at h
    obtain ⟨G,hG,hg⟩ := h
    refine ⟨n,hn,G,hG,?_⟩
    rintro ⟨a,ha,I,hI,he⟩
    exact hg a ha I hI he
  choose n hn G hG hbad using bad
  let v : (m : ℕ) → ℕ → Set.Icc 1 (n m) :=
    fun m x ↦ if hx : x ∈ Set.Icc 1 (n m) then ⟨x,hx⟩ else ⟨1,le_rfl,by have := hn m; omega⟩
  let U : Ultrafilter ℕ := Ultrafilter.of atTop
  let E (x y : ℕ) := ∀ᶠ m in U, (G m).Adj (v m x) (v m y)
  have he : ¬ ∃ f : Fin r → ℕ, ∀ i j, i < j → E (f i) (f j) := by
    rintro ⟨f,hf'⟩
    have hs : ∀ᶠ m in U, ∀ i j : Fin r, i < j → (G m).Adj (v m (f i)) (v m (f j)) := by
      apply eventually_all.mpr
      intro i
      apply eventually_all.mpr
      intro j
      by_cases hij : i < j
      · exact (hf' i j hij).mono fun _ h _ ↦ h
      · exact Eventually.of_forall fun _ h ↦ (hij h).elim
    obtain ⟨m,hm⟩ := hs.exists
    exact noForward895 (hG m) (v m ∘ f) hm
  obtain ⟨a,ha,hpair⟩ := hinf E he
  obtain ⟨hfin,hpos⟩ := fsBounds895 ha
  have hU : (U : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  have hgood : ∀ᶠ m in U, ∀ x ∈ FS895 a, (v m x).val = x ∧
      ∀ y ∈ FS895 a, ¬ (G m).Adj (v m x) (v m y) := by
    apply (eventually_all_finite hfin).mpr
    intro x hx
    apply Eventually.and
    · filter_upwards [(eventually_ge_atTop x).filter_mono hU] with m hm
      have hmem : x ∈ Set.Icc 1 (n m) := ⟨hpos x hx,hm.trans ((Nat.le_succ _).trans (hn m))⟩
      simp only [v,dif_pos hmem]
    · apply (eventually_all_finite hfin).mpr
      intro y hy
      exact Ultrafilter.eventually_not.mpr (hpair x hx y hy)
  obtain ⟨m,hm⟩ := hgood.exists
  refine hbad m ⟨a,ha,v m '' FS895 a,?_,?_⟩
  · rw [isIndepSet_iff]
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ _
    exact (hm x hx).2 y hy
  · ext x
    constructor
    · rintro ⟨_,⟨z,hz,rfl⟩,rfl⟩
      rwa [(hm z hz).1]
    · intro hx
      exact ⟨v m x,⟨x,hx,rfl⟩,(hm x hx).1⟩

/-- Arbitrary forbidden clique size and all subset sums distinct. -/
theorem strengthened895 (r k : ℕ) : FiniteClaim895 r k := by
  obtain ⟨p,hp,hi⟩ := free895
  exact transfer895 (base895 hi (block895 r hi) (sample895 k hp))

theorem solution :
    ∀ k : ℕ, ∀ᶠ n in atTop, ∀ G : SimpleGraph (Set.Icc 1 n), G.CliqueFree 3 →
      ∃ a : Fin k → ℕ, StrictMono a ∧ ∃ I : Set (Set.Icc 1 n), G.IsIndepSet I ∧
        Subtype.val '' I = {m | ∃ S : Finset (Fin k), S.Nonempty ∧ m = ∑ i ∈ S, a i} := by
  intro k
  have h : FiniteClaim895 3 k := strengthened895 3 k
  unfold FiniteClaim895 at h
  filter_upwards [h] with n hn
  intro G hG
  obtain ⟨a,ha,I,hI,he⟩ := hn G hG
  exact ⟨a,ha.1,I,hI,he⟩

end OpenProblemsAttempt
