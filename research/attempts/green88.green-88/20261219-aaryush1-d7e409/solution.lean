import FormalConjectures.GreensOpenProblems.«88»

/-!
# A power saving for pairwise two-comparable triples

Inspired by Mira Leung's qualitative estimate and rectangular induction
(https://github.com/miraleung/formal-conjectures-proofs/tree/main/green-88).
The proof uses the triangle removal lemma, counts incidences of residues in
coarse boxes, and covers all long fibers of heavy boxes at once.

On a fiber of a two-comparable set on which one coordinate is fixed, the
two remaining coordinates have the same strict order (`Laws`). After a
partition into boxes this becomes a weak monotonicity condition on those
boxes containing particular residues. We can bound the number of these
marked boxes if the lines have bounded multiplicity. To do so, tag each
vertex of a triangle with all three line labels and use Mathlib's graph
`TripartiteFromTriangles`. This gives `Sparse`, hence `Residual` by averaging.

In the rectangular induction the light boxes are inexpensive thanks to
a bound on the sum of their projection sizes (`Slices`). Dense boxes on
long lines are estimated together, applying the induction hypothesis once
to the union along each long line. The remaining dense boxes are few by
`Residual`. This gives a power saving with a uniform leading constant.
Finally, lexicographic powers remove that constant.
-/

namespace OpenProblemsAttempt
noncomputable section
open Classical Finset
open Arxiv.«1609.08688»

abbrev Axis := Fin 3
abbrev V := Axis → ℕ

def Laws (S : Finset V) : Prop :=
  ∀ p ∈ S, ∀ q ∈ S, ∀ i : Axis, p i = q i →
    (p (i+1) < q (i+1) ↔ p (i+2) < q (i+2))

def WeakLaws (S : Finset V) : Prop :=
  ∀ p ∈ S, ∀ q ∈ S, ∀ i : Axis, p i = q i →
    p (i+1) < q (i+1) → p (i+2) ≤ q (i+2)

def shadow (i : Axis) (p : V) : ℕ × ℕ := (p (i+1), p (i+2))

def line (R : Finset V) (i : Axis) (a : ℕ × ℕ) : Finset V :=
  R.filter fun p => shadow i p = a

def Cubic (m : ℕ) (T : Finset V) := ∀ p ∈ T, ∀ i, p i < m

def Cap (J : ℕ) (R : Finset V) : Prop :=
  ∀ (i : Axis) (a : ℕ × ℕ), #(line R i a) ≤ J

def axisSet (S : Finset V) (i : Axis) : Finset ℕ := S.image fun p => p i

def Bounds (A : V) (S : Finset V) : Prop := ∀ p ∈ S, ∀ i : Axis, p i < A i

def Grid (m : ℕ) (L : V) (S : Finset V) : Prop :=
  (∀ i, 0 < L i) ∧ ∀ p ∈ S, ∀ i, p i < m * L i

def key (L : V) (p : V) : V := fun i => p i / L i

def cells (S : Finset V) (L : V) : Finset V := S.image (key L)

def cut (S : Finset V) (L b : V) : Finset V := S.filter fun p => key L p = b

def region (S : Finset V) (L : V) (T : Finset V) : Finset V :=
  S.filter fun p => key L p ∈ T

def weight (S : Finset V) (L b : V) (i : Axis) : ℝ :=
  (#(axisSet (cut S L b) i) : ℝ) / (L i : ℝ)

def Heavy (E : ℕ) (S : Finset V) (L b : V) : Prop :=
  ∀ i, L i ≤ E * #(axisSet (cut S L b) i)

def Sparse : Prop :=
  ∀ (J C : ℕ), 0 < J → 0 < C → ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m →
    ∀ T : Finset V, Cubic m T → WeakLaws T → Cap J T → C * #T ≤ m^2

def Residual : Prop :=
  ∀ (E J : ℕ), 0 < E → 0 < J → ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m →
    ∀ (S : Finset V) (L : V) (R : Finset V),
    Laws S → Grid m L S → R ⊆ cells S L → (∀ b ∈ R, Heavy E S L b) →
    Cap J R → 1000 * #R ≤ m^2

def Slices : Prop :=
  ∀ (m : ℕ) (S : Finset V) (L : V), Laws S → Grid m L S →
    ∀ i : Axis, ∑ b ∈ cells S L, weight S L b i ≤ 2 * (m : ℝ)^2

def Compress : Prop :=
  ∀ (S : Finset V), Laws S →
    ∃ T : Finset V, Laws T ∧ Bounds (fun i => #(axisSet S i)) T ∧ #T = #S

section

namespace ColoredTriples

open SimpleGraph TripartiteFromTriangles

/-- The indexed triangles of a tripartite graph are sparse when they are
edge-disjoint and there are no other triangles. -/
theorem small (D : ℕ) (hd : 0 < D) :
    ∃ n₀ : ℕ, ∀ {α : Type} [Fintype α], n₀ ≤ Fintype.card α →
      ∀ U : Finset (α × α × α), ExplicitDisjoint U → NoAccidental U →
      D * #U ≤ (Fintype.card α)^2 := by
  let ε : ℝ := (9 * (D:ℝ))⁻¹
  have hε : 0 < ε := by unfold ε; positivity
  have hp := triangleRemovalBound_pos hε
  obtain ⟨n₀, hn⟩ := exists_nat_gt (triangleRemovalBound ε)⁻¹
  refine ⟨n₀, ?_⟩
  intro α inst hnα U hdis hnacc
  have hu : #U ≤ (Fintype.card α)^2 := by
    rw [sq, ← Fintype.card_prod, ← card_univ]
    apply Finset.card_le_card_of_injOn (fun p => (p.1,p.2.1)) (fun _ _ => mem_univ _)
    rintro ⟨a,b,c⟩ hc ⟨d,e,f⟩ hf he
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    exact congrArg (fun z => (a,b,z)) (ExplicitDisjoint.inj₂ hc hf)
  let n := Fintype.card α
  have h : (triangleRemovalBound ε)⁻¹ < (n:ℝ) :=
    hn.trans_le (Nat.cast_le.mpr hnα)
  have hn' : 0 < (n:ℝ) := lt_trans (by positivity) h
  have hlt : (n:ℝ)^2 < triangleRemovalBound ε * ((n:ℝ)+n+n)^3 := by
    have h' := (inv_lt_iff_one_lt_mul₀ hp).mp h
    calc
      _ < (n:ℝ)^2 * (n * triangleRemovalBound ε) :=
        lt_mul_of_one_lt_right (by positivity) h'
      _ = triangleRemovalBound ε * (n:ℝ)^3 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by gcongr; linarith) hp.le
  by_contra! hb
  have hfar : ε * (↑((n+n+n)^2) : ℝ) ≤ #U := by
    have h₁ : (n:ℝ)^2 ≤ D * (#U:ℝ) := by exact_mod_cast hb.le
    apply (inv_mul_le_iff₀ (by positivity : 0 < 9 * (D:ℝ))).mpr
    push_cast
    nlinarith
  have hrem := (farFromTriangleFree U hfar).le_card_cliqueFinset
  rw [card_triangles, Fintype.card_sum, Fintype.card_sum, ← add_assoc] at hrem
  push_cast at hrem
  exact hlt.not_ge (hrem.trans (by exact_mod_cast hu))

variable {m J : ℕ} {T : Finset V}

abbrev Tag (J : ℕ) := Axis → Fin J
abbrev Node (m J : ℕ) := Fin m × Tag J

def Separated (c : T → Tag J) : Prop :=
  ∀ (p q : T) (i : Axis), shadow i p = shadow i q → c p = c q → p = q

/-- Give each point a tag recording its label in each of the three fibers. -/
theorem tagging (hj : 0 < J) (hc : Cap J T) :
    ∃ c : T → Tag J, Separated c := by
  have hex (i : Axis) (a : ℕ × ℕ) :
      ∃ f : V → Fin J, Set.InjOn f (line T i a : Set V) := by
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
      (show Fintype.card ↥(line T i a) ≤ Fintype.card (Fin J) by simpa using hc i a)
    refine ⟨fun p => if h : p ∈ line T i a then e ⟨p,h⟩ else ⟨0,hj⟩, ?_⟩
    intro p hp q hq he
    dsimp only at he
    change p ∈ line T i a at hp
    change q ∈ line T i a at hq
    rw [dif_pos hp, dif_pos hq] at he
    exact congrArg Subtype.val (e.injective he)
  choose f hf using hex
  refine ⟨fun p i => f i (shadow i p) p, ?_⟩
  intro p q i hs he
  have h := congrFun he i
  change f i (shadow i p) p = f i (shadow i q) q at h
  rw [hs] at h
  exact Subtype.ext (hf i _ (mem_filter.mpr ⟨p.property, hs⟩)
    (mem_filter.mpr ⟨q.property, rfl⟩) h)

variable (h : Cubic m T) (c : T → Tag J)

def vertex (p : T) (i : Axis) : Node m J :=
  (⟨p.val i, h p p.property i⟩, c p)

def triple (p : T) : Node m J × Node m J × Node m J :=
  (vertex h c p 0, vertex h c p 1, vertex h c p 2)

def triangles := univ.image (triple h c)

theorem value_eq {p q : T} {i : Axis} (he : vertex h c p i = vertex h c q i) :
    p.val i = q.val i := congrArg (fun u => u.1.val) he

theorem pair_unique (hs : Separated c) (i : Axis) {p q : T}
    (he : vertex h c p (i+1) = vertex h c q (i+1))
    (hf : vertex h c p (i+2) = vertex h c q (i+2)) : p = q :=
  hs p q i (Prod.ext (value_eq h c he) (value_eq h c hf)) (congrArg Prod.snd he)

theorem triangle_count (hs : Separated c) : #(triangles h c) = #T := by
  have hi : Function.Injective (triple h c) := by
    intro p q he
    exact pair_unique h c hs 2 (congrArg Prod.fst he)
      (congrArg (fun t => t.2.1) he)
  rw [triangles, card_image_of_injective _ hi, card_univ, Fintype.card_coe]

theorem unpack {a b d : Node m J} (ht : (a,b,d) ∈ triangles h c) :
    ∃ p : T, vertex h c p 0 = a ∧ vertex h c p 1 = b ∧ vertex h c p 2 = d := by
  obtain ⟨p,_,he⟩ := mem_image.mp ht
  exact ⟨p,by simpa [triple] using he⟩

theorem edge_disjoint (hs : Separated c) : ExplicitDisjoint (triangles h c) := by
  constructor
  · intro a b d a' h₁ h₂
    obtain ⟨p,rfl,rfl,rfl⟩ := unpack h c h₁
    obtain ⟨q,rfl,hb,hd⟩ := unpack h c h₂
    rw [pair_unique h c hs 0 hb hd]
  · intro a b d b' h₁ h₂
    obtain ⟨p,rfl,rfl,rfl⟩ := unpack h c h₁
    obtain ⟨q,ha,rfl,hd⟩ := unpack h c h₂
    rw [pair_unique h c hs 1 hd ha]
  · intro a b d d' h₁ h₂
    obtain ⟨p,rfl,rfl,rfl⟩ := unpack h c h₁
    obtain ⟨q,ha,hb,rfl⟩ := unpack h c h₂
    rw [pair_unique h c hs 2 ha hb]

/-- Three pairwise coordinate coincidences in a triangle would force
a cycle of strict inequalities unless one of its triples is present. -/
theorem exact_triangles (hw : WeakLaws T) : NoAccidental (triangles h c) := by
  constructor
  intro a a' b b' d d' ha hb hd
  obtain ⟨p,rfl,rfl,rfl⟩ := unpack h c ha
  obtain ⟨q,rfl,rfl,h₂⟩ := unpack h c hb
  obtain ⟨r,h₀,h₁,rfl⟩ := unpack h c hd
  have he : q.val 0 = p.val 0 ∨ p.val 1 = q.val 1 ∨ p.val 2 = r.val 2 := by
    have e₀ := value_eq h c h₀
    have e₁ := value_eq h c h₁
    have e₂ := value_eq h c h₂
    have a₁ : r.val 1 < q.val 1 → r.val 2 ≤ q.val 2 :=
      hw _ r.property _ q.property 0 e₀
    have a₂ : q.val 1 < r.val 1 → q.val 2 ≤ r.val 2 :=
      hw _ q.property _ r.property 0 e₀.symm
    have b₁ : r.val 2 < p.val 2 → r.val 0 ≤ p.val 0 :=
      hw _ r.property _ p.property 1 e₁
    have b₂ : p.val 2 < r.val 2 → p.val 0 ≤ r.val 0 :=
      hw _ p.property _ r.property 1 e₁.symm
    have d₁ : q.val 0 < p.val 0 → q.val 1 ≤ p.val 1 :=
      hw _ q.property _ p.property 2 e₂
    have d₂ : p.val 0 < q.val 0 → p.val 1 ≤ q.val 1 :=
      hw _ p.property _ q.property 2 e₂.symm
    omega
  have hc₂ : c q = c p := congrArg Prod.snd h₂
  have hc₁ : c r = c p := congrArg Prod.snd h₁
  rcases he with he|he|he
  · exact Or.inl (Prod.ext (Fin.ext he) (hc₂))
  · exact Or.inr (Or.inl (Prod.ext (Fin.ext he) (hc₂.symm)))
  · exact Or.inr (Or.inr (Prod.ext (Fin.ext he) (hc₁.symm)))

end ColoredTriples

open ColoredTriples in
theorem sparse : Sparse := by
  intro J C hj hc
  obtain ⟨n₀, hn⟩ := small ((J^3)^2 * C) (by positivity)
  refine ⟨n₀, ?_⟩
  intro m hm T ht hw hcap
  obtain ⟨c,hs⟩ := tagging hj hcap
  have hd : Fintype.card (Node m J) = m * J^3 := by
    simp [Node,Tag,Axis]
  have hn' : n₀ ≤ Fintype.card (Node m J) :=
    hd.symm ▸ hm.trans (Nat.le_mul_of_pos_right m (by positivity))
  have h := hn hn' (triangles ht c) (edge_disjoint ht c hs) (exact_triangles ht c hw)
  rw [triangle_count ht c hs, hd, mul_pow, mul_assoc, mul_comm (m^2)] at h
  exact Nat.le_of_mul_le_mul_left h (by positivity)

end

section

namespace ResidueMarks

variable {S R : Finset V} {L b t : V} {m E J : ℕ}

def options (L : V) : Finset V := Fintype.piFinset fun i => range (L i)

def residues (S : Finset V) (L b : V) (i : Axis) : Finset ℕ :=
  (axisSet (cut S L b) i).image fun x => x % L i

/-- A mark selects its three coordinates independently from the projected cell. -/
def marks (S : Finset V) (L b : V) : Finset V := Fintype.piFinset (residues S L b)

def selected (S : Finset V) (L : V) (R : Finset V) (t : V) : Finset V :=
  R.filter fun b => t ∈ marks S L b

theorem lift_mark (ht : t ∈ marks S L b) (i : Axis) :
    ∃ p ∈ S, key L p = b ∧ p i % L i = t i := by
  obtain ⟨x,hx,hr⟩ := mem_image.mp (Fintype.mem_piFinset.mp ht i)
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
  exact ⟨p,(mem_filter.mp hp).1,(mem_filter.mp hp).2,hr⟩

theorem marks_sub (hL : ∀ i, 0 < L i) (b : V) : marks S L b ⊆ options L := by
  intro t ht
  apply Fintype.mem_piFinset.mpr
  intro i
  obtain ⟨p,_,_,hr⟩ := lift_mark ht i
  exact mem_range.mpr (hr ▸ Nat.mod_lt _ (hL i))

theorem recover {x y d : ℕ} (hq : x/d = y/d) (hr : x%d = y%d) : x = y := by
  calc
    x = x%d + d * (x/d) := (Nat.mod_add_div x d).symm
    _ = y%d + d * (y/d) := by rw [hq,hr]
    _ = y := Nat.mod_add_div y d

theorem residue_count (S : Finset V) (L b : V) (i : Axis) :
    #(residues S L b i) = #(axisSet (cut S L b) i) := by
  apply card_image_of_injOn
  intro x hx y hy hr
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hy
  exact recover (congrFun ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm) i) hr

theorem mark_count (hb : Heavy E S L b) : #(options L) ≤ E^3 * #(marks S L b) := by
  rw [options,marks,Fintype.card_piFinset,Fintype.card_piFinset]
  calc
    _ ≤ ∏ i, E * #(residues S L b i) := by
      apply prod_le_prod (fun i _ => Nat.zero_le _)
      intro i _
      rw [residue_count,card_range]
      exact hb i
    _ = _ := by rw [prod_mul_distrib,prod_const,card_univ]; simp [Axis]

theorem weak (hl : Laws S) (L : V) (R : Finset V) (t : V) :
    WeakLaws (selected S L R t) := by
  intro b hb c hc i he hlt
  obtain ⟨p,hp,hpb,hpt⟩ := lift_mark (mem_filter.mp hb).2 i
  obtain ⟨q,hq,hqc,hqt⟩ := lift_mark (mem_filter.mp hc).2 i
  subst b c
  have hi : p i = q i := recover he (hpt.trans hqt.symm)
  have hnext : p (i+1) < q (i+1) := by
    by_contra! h
    exact hlt.not_ge (Nat.div_le_div_right h)
  exact Nat.div_le_div_right ((hl p hp q hq i hi).mp hnext).le

theorem cubic (hg : Grid m L S) (hr : R ⊆ cells S L) (t : V) :
    Cubic m (selected S L R t) := by
  intro b hb i
  obtain ⟨p,hp,rfl⟩ := mem_image.mp (hr (mem_filter.mp hb).1)
  exact (Nat.div_lt_iff_lt_mul (hg.1 i)).mpr (hg.2 p hp i)

theorem cap (hc : Cap J R) (S : Finset V) (L t : V) : Cap J (selected S L R t) := by
  intro i a
  refine le_trans (card_le_card ?_) (hc i a)
  exact fun _ h => mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp h).1).1,(mem_filter.mp h).2⟩

theorem incidences (hL : ∀ i, 0 < L i) (S R : Finset V) :
    ∑ b ∈ R, #(marks S L b) = ∑ t ∈ options L, #(selected S L R t) := by
  refine Eq.trans ?_ (sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
    (s := R) (t := options L) (fun b t => t ∈ marks S L b))
  refine sum_congr rfl fun b _ => ?_
  rw [bipartiteAbove,filter_mem_eq_inter,inter_eq_right.mpr (marks_sub hL b)]

end ResidueMarks

open ResidueMarks in
theorem residual (hs : Sparse) : Residual := by
  intro E J hE hJ
  obtain ⟨m₀, h₀⟩ := hs J (1000 * E^3) hJ (by positivity)
  refine ⟨m₀, fun m hm S L R hl hg hr hh hc => ?_⟩
  have hpos : 0 < #(options L) :=
    card_pos.mpr ⟨fun _ => 0, Fintype.mem_piFinset.mpr fun i => mem_range.mpr (hg.1 i)⟩
  apply Nat.le_of_mul_le_mul_left _ hpos
  calc
    _ = 1000 * (∑ _ ∈ R, #(options L)) := by rw [sum_const, smul_eq_mul]; ring
    _ ≤ 1000 * (∑ b ∈ R, E^3 * #(marks S L b)) :=
      Nat.mul_le_mul_left _ (sum_le_sum fun b hb => mark_count (hh b hb))
    _ = ∑ t ∈ options L, (1000 * E^3) * #(selected S L R t) := by
      rw [← mul_sum, incidences hg.1, ← mul_sum, mul_assoc]
    _ ≤ ∑ _ ∈ options L, m^2 :=
      sum_le_sum fun t _ => h₀ m hm _ (cubic hg hr t) (weak hl L R t) (cap hc S L t)
    _ = _ := by rw [sum_const, smul_eq_mul]

end

section

namespace SliceCount

variable {S : Finset V} {L : V} {m : ℕ}

theorem axes : ∀ i j : Axis, j = i ∨ j = i+1 ∨ j = i+2 := by decide

/-- On a slice the two remaining coordinates are ordered together. -/
theorem ordered (hs : Laws S) {p q : V} (hp : p ∈ S) (hq : q ∈ S)
    {i : Axis} (h : p i = q i) (ha : p (i+1) ≤ q (i+1)) :
    p (i+2) ≤ q (i+2) :=
  le_of_not_gt fun hb => ha.not_gt ((hs q hq p hp i h.symm).mpr hb)

def height (i : Axis) (b : V) : ℕ := b (i+1) + b (i+2)

theorem same_key_of_le (hs : Laws S) {p q : V} (hp : p ∈ S) (hq : q ∈ S)
    {i : Axis} (h : p i = q i) (ha : p (i+1) ≤ q (i+1))
    (hh : height i (key L p) = height i (key L q)) :
    key L p = key L q := by
  have h₁ : key L p (i+1) ≤ key L q (i+1) := Nat.div_le_div_right ha
  have h₂ : key L p (i+2) ≤ key L q (i+2) := Nat.div_le_div_right (ordered hs hp hq h ha)
  unfold height at hh
  funext j
  rcases axes i j with rfl | rfl | rfl
  · simp only [key, h]
  · omega
  · omega

theorem same_key (hs : Laws S) {p q : V} (hp : p ∈ S) (hq : q ∈ S)
    {i : Axis} (h : p i = q i) (hh : height i (key L p) = height i (key L q)) :
    key L p = key L q := by
  rcases le_total (p (i+1)) (q (i+1)) with ha | ha
  · exact same_key_of_le hs hp hq h ha hh
  · exact (same_key_of_le hs hq hp h.symm ha hh.symm).symm

theorem witness {b : V} {x : ℕ} {i : Axis} (hx : x ∈ axisSet (cut S L b) i) :
    ∃ p ∈ S, key L p = b ∧ p i = x := by
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
  exact ⟨p,(mem_filter.mp hp).1,(mem_filter.mp hp).2,rfl⟩

/-- Encode each cell and its occupied coordinate value by the value and height. -/
theorem sum_card (hs : Laws S) (hg : Grid m L S) (i : Axis) :
    ∑ b ∈ cells S L, #(axisSet (cut S L b) i) ≤ (m * L i) * (2*m) := by
  let U := (cells S L).sigma (fun b => axisSet (cut S L b) i)
  let T := range (m * L i) ×ˢ range (2*m)
  have h : #U ≤ #T := by
    refine card_le_card_of_injOn (fun t : Σ _ : V, ℕ => (t.2,height i t.1)) ?_ ?_
    · rintro ⟨b,x⟩ ht
      obtain ⟨p,hp,rfl,rfl⟩ := witness (mem_sigma.mp ht).2
      have hk (j : Axis) : key L p j < m :=
        (Nat.div_lt_iff_lt_mul (hg.1 j)).mpr (hg.2 p hp j)
      refine mem_product.mpr ⟨mem_range.mpr (hg.2 p hp i),mem_range.mpr ?_⟩
      change height i (key L p) < 2*m
      unfold height
      have := hk (i+1)
      have := hk (i+2)
      omega
    · rintro ⟨b,x⟩ hb ⟨c,y⟩ hc he
      obtain ⟨p,hp,rfl,rfl⟩ := witness (mem_sigma.mp hb).2
      obtain ⟨q,hq,rfl,rfl⟩ := witness (mem_sigma.mp hc).2
      have he₁ : p i = q i := congrArg Prod.fst he
      have he₂ : height i (key L p) = height i (key L q) := congrArg Prod.snd he
      have hb := same_key hs hp hq he₁ he₂
      rw [hb,he₁]
  simpa only [U,T,card_sigma,card_product,card_range] using h

def rank (A : Finset ℕ) (x : ℕ) : ℕ := #{y ∈ A | y < x}

theorem rank_lt {A : Finset ℕ} {x : ℕ} (hx : x ∈ A) : rank A x < #A := by
  apply card_lt_card
  refine ⟨filter_subset _ _,fun h => ?_⟩
  exact (lt_irrefl x) (mem_filter.mp (h hx)).2

theorem rank_strict {A : Finset ℕ} {x y : ℕ} (hx : x ∈ A) (h : x < y) :
    rank A x < rank A y := by
  apply card_lt_card
  constructor
  · intro z hz
    obtain ⟨ha,hz⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨ha,lt_trans hz h⟩
  · intro hs
    exact (lt_irrefl x) (mem_filter.mp (hs (mem_filter.mpr ⟨hx,h⟩))).2

theorem rank_lt_iff {A : Finset ℕ} {x y : ℕ} (hx : x ∈ A) :
    rank A x < rank A y ↔ x < y := by
  refine ⟨fun hr => lt_of_not_ge fun h => hr.not_ge (card_le_card ?_),rank_strict hx⟩
  intro z hz
  obtain ⟨ha,hz⟩ := mem_filter.mp hz
  exact mem_filter.mpr ⟨ha,lt_of_lt_of_le hz h⟩

theorem rank_eq {A : Finset ℕ} {x y : ℕ} (hx : x ∈ A) (hy : y ∈ A)
    (he : rank A x = rank A y) : x = y := by
  exact le_antisymm (le_of_not_gt fun h => he.le.not_gt (rank_strict hy h))
    (le_of_not_gt fun h => he.ge.not_gt (rank_strict hx h))

end SliceCount

theorem slices : Slices := by
  intro m S L hs hg i
  have h := SliceCount.sum_card hs hg i
  have hi : (0:ℝ) < L i := by exact_mod_cast hg.1 i
  unfold weight
  rw [← sum_div, ← Nat.cast_sum]
  apply (div_le_iff₀ hi).mpr
  calc
    _ ≤ ((m * L i * (2*m) : ℕ) : ℝ) := by exact_mod_cast h
    _ = _ := by push_cast; ring

open SliceCount in
theorem compress : Compress := by
  intro S hs
  let f : V → V := fun p i => rank (axisSet S i) (p i)
  have mem {p : V} (hp : p ∈ S) (i : Axis) : p i ∈ axisSet S i := mem_image_of_mem _ hp
  have eq {p q : V} (hp : p ∈ S) (hq : q ∈ S) (i : Axis) (h : f p i = f q i) :
      p i = q i := rank_eq (mem hp i) (mem hq i) h
  refine ⟨S.image f, ?_, ?_, card_image_of_injOn ?_⟩
  · intro a ha b hb i hi
    obtain ⟨p,hp,rfl⟩ := mem_image.mp ha
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hb
    exact (rank_lt_iff (mem hp (i+1))).trans
      ((hs p hp q hq i (eq hp hq i hi)).trans (rank_lt_iff (mem hp (i+2))).symm)
  · intro a ha i
    obtain ⟨p,hp,rfl⟩ := mem_image.mp ha
    exact rank_lt (mem hp i)
  · intro p hp q hq he
    exact funext fun i => eq hp hq i (congrFun he i)

end

section

namespace LexPowers

theorem digit_lt {u v n : ℕ} (hv : v < n) (a b : ℕ) (hab : a < b) :
    a * n + v < b * n + u := by
  have h : (a+1) * n ≤ b * n := Nat.mul_le_mul_right _ hab
  rw [Nat.succ_mul] at h
  omega

theorem lex_lt {a b u v n : ℕ} (hu : u < n) (hv : v < n) :
    a * n + u < b * n + v ↔ a < b ∨ (a = b ∧ u < v) := by
  rcases lt_trichotomy a b with hab | rfl | hba
  · exact iff_of_true (digit_lt hu a b hab) (Or.inl hab)
  · simp
  · have h : b*n+v < a*n+u := digit_lt hv b a hba
    omega

theorem lex_eq {a b u v n : ℕ} (hu : u < n) (hv : v < n)
    (h : a * n + u = b * n + v) : a = b ∧ u = v := by
  have hab : a = b := le_antisymm
    (le_of_not_gt fun hba => h.le.not_gt (digit_lt hv _ _ hba))
    (le_of_not_gt fun hab => h.ge.not_gt (digit_lt hu _ _ hab))
  subst b
  exact ⟨rfl,Nat.add_left_cancel h⟩

def pair (N : ℕ) (t : V × V) : V := fun i => t.1 i * N + t.2 i

theorem product {M N : ℕ} {T S : Finset V}
    (ht : Cubic M T) (hs : Cubic N S) (lt : Laws T) (ls : Laws S) :
    Cubic (M*N) ((T ×ˢ S).image (pair N)) ∧ Laws ((T ×ˢ S).image (pair N)) ∧
    #((T ×ˢ S).image (pair N)) = #T * #S := by
  refine ⟨?_,?_,?_⟩
  · intro x hx i
    obtain ⟨⟨p,q⟩,h,rfl⟩ := mem_image.mp hx
    obtain ⟨hp,hq⟩ := mem_product.mp h
    simpa [pair] using digit_lt (u := 0) (hs q hq i) (p i) M (ht p hp i)
  · intro x hx y hy i hi
    obtain ⟨⟨p,q⟩,h,rfl⟩ := mem_image.mp hx
    obtain ⟨⟨a,b⟩,g,rfl⟩ := mem_image.mp hy
    obtain ⟨hp,hq⟩ := mem_product.mp h
    obtain ⟨ha,hb⟩ := mem_product.mp g
    obtain ⟨hpa,hqb⟩ := lex_eq (hs q hq i) (hs b hb i) hi
    have h₁ := lt p hp a ha i hpa
    have h₂ := lt a ha p hp i hpa.symm
    have h₃ := ls q hq b hb i hqb
    simp only [pair]
    rw [lex_lt (hs q hq (i+1)) (hs b hb (i+1)), lex_lt (hs q hq (i+2)) (hs b hb (i+2))]
    omega
  · rw [card_image_of_injOn,card_product]
    rintro ⟨p,q⟩ h ⟨a,b⟩ g he
    have hq : q ∈ S := (mem_product.mp h).2
    have hb : b ∈ S := (mem_product.mp g).2
    have he' (i : Axis) : p i = a i ∧ q i = b i :=
      lex_eq (hs q hq i) (hs b hb i) (congrFun he i)
    exact Prod.ext (funext fun i => (he' i).1) (funext fun i => (he' i).2)

theorem power {N : ℕ} {S : Finset V} (hs : Cubic N S) (ls : Laws S) (n : ℕ) :
    ∃ T : Finset V, Cubic (N^n) T ∧ Laws T ∧ #T = #S^n := by
  induction n with
  | zero =>
    refine ⟨{0}, ?_, ?_, ?_⟩ <;> simp [Cubic,Laws]
  | succ n ih =>
    obtain ⟨T,ht,lt,hc⟩ := ih
    rw [pow_succ,pow_succ,← hc]
    exact ⟨_,product ht hs lt ls⟩

end LexPowers

/-- Iterated lexicographic products eliminate the uniform multiplicative constant. -/
theorem tensor (m : ℕ) (d : ℝ) (hd : 0 < d)
    (h : ∀ (N : ℕ) (S : Finset V), Cubic N S → Laws S → (#S : ℝ) ≤ m * (N : ℝ) ^ d) :
    ∀ (N : ℕ) (S : Finset V), Cubic N S → Laws S → (#S : ℝ) ≤ (N : ℝ) ^ d := by
  intro N S hs ls
  by_cases hn : N = 0
  · subst N
    simpa [Real.zero_rpow hd.ne'] using h 0 S hs ls
  have hn' : 0 < (N : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hp : 0 < (N : ℝ)^d := by positivity
  by_contra! hbad
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (m : ℝ) ((one_lt_div hp).mpr hbad)
  rw [div_pow,lt_div_iff₀ (pow_pos hp _)] at hn
  obtain ⟨T,ht,lt,hc⟩ := LexPowers.power hs ls n
  have hb := h _ T ht lt
  rw [hc,Nat.cast_pow,Nat.cast_pow,← Real.rpow_natCast_mul hn'.le,
    mul_comm (n : ℝ) d, Real.rpow_mul_natCast hn'.le] at hb
  exact hn.not_ge hb

end

section

namespace TripleBridge

/-- Once one coordinate ties, both of the remaining coordinates must witness
the two strict inequalities. -/
theorem tied {N : ℕ} {p q : Axis → Fin N} {i : Axis}
    (he : p i = q i) (h : lt₂ p q) (j : Axis) (hj : i ≠ j) : p j < q j := by
  obtain ⟨a,b,hab,ha,hb⟩ := h
  have hai : a ≠ i := by rintro rfl; exact ha.ne he
  have hbi : b ≠ i := by rintro rfl; exact hb.ne he
  have cover : ∀ a b i j : Axis, a ≠ b → a ≠ i → b ≠ i → i ≠ j → j = a ∨ j = b := by
    decide
  rcases cover _ _ _ _ hab hai hbi hj with rfl|rfl
  · exact ha
  · exact hb

end TripleBridge

open TripleBridge in
theorem bridge {N : ℕ} (S : Finset (Fin 3 → Fin N))
    (hp : (S : Set (Fin 3 → Fin N)).Pairwise IsComparable₂) :
    ∃ T : Finset V, Cubic N T ∧ Laws T ∧ #T = #S := by
  let forget : (Axis → Fin N) → V := fun p i => (p i).val
  have hinj : Function.Injective forget := fun _ _ h => funext fun i => Fin.ext (congrFun h i)
  refine ⟨S.image forget, ?_, ?_, card_image_of_injective _ hinj⟩
  · intro x hx i
    obtain ⟨p,_,rfl⟩ := mem_image.mp hx
    exact (p i).isLt
  · intro x hx y hy i h
    obtain ⟨p,hp',rfl⟩ := mem_image.mp hx
    obtain ⟨q,hq',rfl⟩ := mem_image.mp hy
    have he : p i = q i := Fin.ext h
    change p (i+1) < q (i+1) ↔ p (i+2) < q (i+2)
    by_cases hpq : p = q
    · subst q; simp
    have h₁ : i ≠ i+1 := (by decide : ∀ j : Axis, j ≠ j+1) i
    have h₂ : i ≠ i+2 := (by decide : ∀ j : Axis, j ≠ j+2) i
    rcases hp hp' hq' hpq with hl|hl
    · exact ⟨fun _ => tied he hl _ h₂, fun _ => tied he hl _ h₁⟩
    · exact iff_of_false (tied he.symm hl _ h₁).not_gt (tied he.symm hl _ h₂).not_gt

end

namespace Scale

def vol (A : V) : ℕ := A 0 * A 1 * A 2

def ranks (T : Finset V) : V := fun i => #(axisSet T i)

def spread (S : Finset V) (L b : V) : ℝ :=
  weight S L b 0 * weight S L b 1 * weight S L b 2

/-- The scale-free ceiling on one subproblem, measured in units of one box. -/
def Covered (S : Finset V) (L : V) (m : ℕ) (r K : ℝ) : Prop :=
  ∀ T ⊆ S, vol (ranks T) ≤ m * vol L →
    (#T : ℝ) ≤ K * ((vol (ranks T) : ℝ) / vol L) ^ r

def target (m : ℕ) (r : ℝ) (A : V) : ℝ := m * (vol A : ℝ) ^ r

def sides (m : ℕ) (A : V) : V := fun i => A i / m + 1

structure Params (m E J : ℕ) (r : ℝ) : Prop where
  big : 32 ≤ m
  low : 7/12 ≤ r
  high : r < 2/3
  scale : (m:ℝ)^2 ≤ 2 * ((m:ℝ)^3)^r
  tiny : 1000^12 ≤ E
  many : (1000*E)^3 ≤ J

variable {m E J : ℕ} {r K : ℝ} {A L b : V} {S : Finset V}

open Filter Topology in
theorem exponent (hm : 0 < m) : ∃ r : ℝ, 7/12 ≤ r ∧ r < 2/3 ∧
    (m:ℝ)^2 ≤ 2 * ((m:ℝ)^3)^r := by
  have he : ((m:ℝ)^3)^((2:ℝ)/3) = (m:ℝ)^2 := by
    rw [← Real.rpow_natCast_mul (by positivity)]
    norm_num
  have ht : Tendsto (fun r : ℝ => 2 * ((m:ℝ)^3)^r) (𝓝[<] ((2:ℝ)/3))
      (𝓝 (2 * ((m:ℝ)^3)^((2:ℝ)/3))) :=
    (continuous_const.mul (Real.continuous_const_rpow (by positivity))).continuousWithinAt
  have h : (m:ℝ)^2 < 2 * ((m:ℝ)^3)^((2:ℝ)/3) := by
    rw [he]; nlinarith [show 0 < (m:ℝ) by positivity]
  have he₁ : ∀ᶠ r : ℝ in 𝓝[<] (2/3), 7/12 < r :=
    (eventually_gt_nhds (by norm_num : (7:ℝ)/12 < 2/3)).filter_mono nhdsWithin_le_nhds
  have he₂ : ∀ᶠ r : ℝ in 𝓝[<] (2/3), r < 2/3 := self_mem_nhdsWithin
  obtain ⟨r,hr,hl,hu⟩ := (he₁.and (he₂.and (ht.eventually_const_lt h))).exists
  exact ⟨r,hr.le,hl,hu.le⟩

theorem Params.pos (h : Params m E J r) : 0 < r := by linarith [h.low]

theorem root_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x ≤ y^2) :
    x^((1:ℝ)/2) ≤ y := by
  apply le_of_pow_le_pow_left₀ (n := 2) (by decide) hy
  rw [← Real.rpow_mul_natCast hx]
  simpa using h

theorem light_bound (par : Params m E J r) (x y z : ℝ)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hz' : z ≤ 1)
    (hl : (E:ℝ) * (x*y*z) ≤ 1) :
    1000 * (x*y*z)^r ≤ x+y+z := by
  let u := x*y*z
  have hu : 0 ≤ u := by unfold u; positivity
  have hh : 1000^12 * u ≤ 1 := by
    have he : (1000:ℝ)^12 ≤ E := by exact_mod_cast par.tiny
    exact (mul_le_mul_of_nonneg_right he hu).trans hl
  have hu₁ : u ≤ 1 := by linarith
  have ha : 1000 * u^((1:ℝ)/12) ≤ 1 := by
    apply le_of_pow_le_pow_left₀ (n:=12) (by decide) (by norm_num)
    rw [mul_pow, ← Real.rpow_mul_natCast hu]
    norm_num at hh ⊢
    exact hh
  have hb : u^((1:ℝ)/2) ≤ x+y := by
    apply root_le hu (by positivity)
    exact (mul_le_of_le_one_right (by positivity : 0 ≤ x*y) hz').trans (by nlinarith)
  have hr : u^r ≤ u^((7:ℝ)/12) := by
    rcases hu.eq_or_lt with he|ht
    · rw [← he, Real.zero_rpow par.pos.ne', Real.zero_rpow (by norm_num : (7:ℝ)/12 ≠ 0)]
    · exact Real.rpow_le_rpow_of_exponent_ge ht hu₁ par.low
  rw [show (7:ℝ)/12 = 1/12 + 1/2 by norm_num, Real.rpow_add' hu (by norm_num)] at hr
  calc
    _ ≤ 1000 * (u^((1:ℝ)/12) * u^((1:ℝ)/2)) := by gcongr
    _ ≤ 1 * (x+y) := by rw [← mul_assoc]; gcongr
    _ ≤ _ := by linarith

theorem line_bound (par : Params m E J r) {t : ℕ} (ht : J ≤ t) :
    1000 * (E:ℝ) * (t:ℝ)^r ≤ t := by
  have he : 0 < E := by have := par.tiny; omega
  have ht' : 1 ≤ t := le_trans (by positivity : 0 < (1000*E)^3) (par.many.trans ht)
  have ht₁ : 1 ≤ (t:ℝ) := by exact_mod_cast ht'
  have hh : (1000 * (E:ℝ))^3 ≤ t := by exact_mod_cast par.many.trans ht
  calc
    _ ≤ 1000 * (E:ℝ) * (t:ℝ)^((2:ℝ)/3) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le ht₁ par.high.le) (by positivity)
    _ ≤ _ := by
      apply le_of_pow_le_pow_left₀ (n:=3) (by decide) (by positivity)
      rw [mul_pow, ← Real.rpow_mul_natCast (Nat.cast_nonneg t)]
      rw [show (2:ℝ)/3 * ↑(3:ℕ) = 2 by norm_num, Real.rpow_two]
      exact (mul_le_mul_of_nonneg_right hh (sq_nonneg _)).trans (le_of_eq (by ring))

theorem vol_mono {A B : V} (h : ∀ i, A i ≤ B i) : vol A ≤ vol B :=
  Nat.mul_le_mul (Nat.mul_le_mul (h 0) (h 1)) (h 2)

theorem vol_pos (h : ∀ i, 0 < L i) : 0 < vol L :=
  Nat.mul_pos (Nat.mul_pos (h 0) (h 1)) (h 2)

theorem fixed_bound {T : Finset V} {i : Axis} {a : ℕ} (hl : 0 < L i)
    (h : ∀ p ∈ T, key L p i = a) : ranks T i ≤ L i := by
  rw [← Finset.card_range (L i)]
  refine Finset.card_le_card_of_injOn (fun z => z % L i)
    (fun z _ => mem_range.mpr (Nat.mod_lt z hl)) ?_
  rintro z hz w hw he
  obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hz
  obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hw
  have hd : q i / L i = p i / L i := (h q hq).trans (h p hp).symm
  exact (Nat.mod_add_div (q i) (L i)).symm.trans
    ((congrArg₂ (· + ·) he (congrArg (L i * ·) hd)).trans (Nat.mod_add_div (p i) (L i)))

theorem region_bound (T : Finset V) (i : Axis) (hl : 0 < L i) :
    ranks (region S L T) i ≤ #T * L i := by
  let R := axisSet T i ×ˢ Finset.range (L i)
  have hr : #R ≤ #T * L i := by
    rw [show #R = #(axisSet T i) * L i by simp [R]]
    exact Nat.mul_le_mul_right _ card_image_le
  refine le_trans ?_ hr
  apply card_le_card_of_injOn (fun z => (z / L i, z % L i))
  · intro z hz
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hz
    exact mem_product.mpr ⟨mem_image.mpr ⟨_, (mem_filter.mp hp).2, rfl⟩,mem_range.mpr (Nat.mod_lt _ hl)⟩
  · intro x _ y _ he
    have h := congrArg (fun p : ℕ × ℕ => p.2 + L i * p.1) he
    simpa [Nat.mod_add_div] using h

theorem cut_bound (hg : Grid m L S) (b : V) (i : Axis) :
    ranks (cut S L b) i ≤ L i :=
  fixed_bound (a := b i) (hg.1 i) fun _ hp => congrFun (mem_filter.mp hp).2 i

theorem right_axis (i : Axis) (j : Axis) (h : j ≠ i) : j = i+1 ∨ j = i+2 := by
  revert i j; decide

theorem line_card (hg : Grid m L S) {H : Finset V} (hh : H ⊆ cells S L)
    (i : Axis) (a : ℕ × ℕ) : #(line H i a) ≤ m := by
  rw [← Finset.card_range m]
  apply card_le_card_of_injOn (fun b => b i)
  · intro b hb
    obtain ⟨p,hp,rfl⟩ := mem_image.mp (hh (mem_filter.mp hb).1)
    exact mem_range.mpr ((Nat.div_lt_iff_lt_mul (hg.1 i)).mpr (hg.2 p hp i))
  · intro b hb c hc he
    have h := (mem_filter.mp hb).2.trans (mem_filter.mp hc).2.symm
    funext j
    by_cases hj : j = i
    · exact hj.symm ▸ he
    rcases right_axis i j hj with h' | h'
    · subst j; exact congrArg Prod.fst h
    · subst j; exact congrArg Prod.snd h

theorem line_vol (hg : Grid m L S) {H : Finset V}
    (i : Axis) (a : ℕ × ℕ) :
    vol (ranks (region S L (line H i a))) ≤ #(line H i a) * vol L := by
  let T := line H i a
  let R := region S L T
  have h : ∀ j, ranks R j ≤ (if j = i then #T else 1) * L j := by
    intro j
    by_cases hj : j = i
    · rw [if_pos hj]; exact region_bound T j (hg.1 j)
    rw [if_neg hj, one_mul]
    rcases right_axis i j hj with h | h
    · subst j
      exact fixed_bound (a := a.1) (hg.1 _) fun p hp =>
        congrArg Prod.fst (mem_filter.mp (mem_filter.mp hp).2).2
    · subst j
      exact fixed_bound (a := a.2) (hg.1 _) fun p hp =>
        congrArg Prod.snd (mem_filter.mp (mem_filter.mp hp).2).2
  refine (vol_mono h).trans (le_of_eq ?_)
  change vol (fun j => (if j = i then #T else 1) * L j) = #T * vol L
  fin_cases i <;> simp [vol] <;> ring

def mass (S : Finset V) (L b : V) : ℝ := #(cut S L b)

theorem mass_nn (S : Finset V) (L b : V) : 0 ≤ mass S L b := Nat.cast_nonneg _

theorem mass_region (S : Finset V) (L : V) (T : Finset V) :
    ∑ b ∈ T, mass S L b = (#(region S L T) : ℝ) := by
  unfold mass region cut
  rw [← Nat.cast_sum, sum_card_fiberwise_eq_card_filter]

theorem mass_total (S : Finset V) (L : V) :
    ∑ b ∈ cells S L, mass S L b = (#S : ℝ) := by
  rw [mass_region]
  have h : region S L (cells S L) = S := filter_true_of_mem fun _ hp => mem_image_of_mem _ hp
  rw [h]

theorem weight_nn (S : Finset V) (L b : V) (i : Axis) : 0 ≤ weight S L b i := by
  unfold weight
  positivity

theorem weight_le (hg : Grid m L S) (b : V) (i : Axis) : weight S L b i ≤ 1 := by
  have h : (0:ℝ) < L i := by exact_mod_cast hg.1 i
  exact (div_le_one h).mpr (by exact_mod_cast cut_bound hg b i)

theorem spread_eq (S : Finset V) (L b : V) :
    spread S L b = (vol (ranks (cut S L b)) : ℝ) / vol L := by
  simp only [spread, weight, ranks, vol, Nat.cast_mul, div_mul_div_comm]

theorem spread_le (hg : Grid m L S) (b : V) (i : Axis) :
    spread S L b ≤ weight S L b i := by
  have h0 := weight_nn S L b 0
  have h1 := weight_nn S L b 1
  have h2 := weight_nn S L b 2
  have h01 := mul_le_one₀ (weight_le hg b 0) h1 (weight_le hg b 1)
  have h := mul_le_of_le_one_right (mul_nonneg h0 h1) (weight_le hg b 2)
  fin_cases i
  · exact h.trans (mul_le_of_le_one_right h0 (weight_le hg b 1))
  · exact h.trans (mul_le_of_le_one_left h1 (weight_le hg b 0))
  · exact mul_le_of_le_one_left h2 h01

theorem mass_bound (par : Params m E J r) (hg : Grid m L S)
    (hv : Covered S L m r K) (b : V) : mass S L b ≤ K * spread S L b ^ r := by
  rw [spread_eq]
  exact hv _ (filter_subset _ _)
    ((vol_mono (cut_bound hg b)).trans (Nat.le_mul_of_pos_left _ (by have := par.big; omega)))

theorem mass_one (par : Params m E J r) (hg : Grid m L S)
    (hk : 0 ≤ K) (hv : Covered S L m r K) (b : V) : mass S L b ≤ K := by
  refine (mass_bound par hg hv b).trans (mul_le_of_le_one_right hk ?_)
  apply Real.rpow_le_one _ ((spread_le hg b 0).trans (weight_le hg b 0)) par.pos.le
  rw [spread_eq]; positivity

theorem light_mass (par : Params m E J r) (hg : Grid m L S)
    (hk : 0 ≤ K) (hv : Covered S L m r K) (hl : ¬ Heavy E S L b) :
    1000 * mass S L b ≤
      K * (weight S L b 0 + weight S L b 1 + weight S L b 2) := by
  have h : (E:ℝ) * spread S L b ≤ 1 := by
    unfold Heavy at hl
    push Not at hl
    obtain ⟨i,hi⟩ := hl
    refine (mul_le_mul_of_nonneg_left (spread_le hg b i) (Nat.cast_nonneg _)).trans ?_
    rw [weight,← mul_div_assoc]
    have hp : (0:ℝ) < L i := by exact_mod_cast hg.1 i
    exact (div_le_one hp).mpr (by exact_mod_cast hi.le)
  calc
    _ ≤ 1000 * (K * spread S L b ^ r) :=
      mul_le_mul_of_nonneg_left (mass_bound par hg hv b) (by norm_num)
    _ = K * (1000 * spread S L b ^ r) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (light_bound par _ _ _ (weight_nn _ _ _ _)
            (weight_nn _ _ _ _) (weight_nn _ _ _ _) (weight_le hg b 2) h) hk

theorem heavy_weight (hg : Grid m L S) (hh : Heavy E S L b) (i : Axis) :
    1 ≤ (E:ℝ) * weight S L b i := by
  have hp : (0:ℝ) < L i := by exact_mod_cast hg.1 i
  rw [weight,← mul_div_assoc]
  exact (one_le_div hp).mpr (by exact_mod_cast hh i)

theorem slices_sub (hs : Slices) (hl : Laws S) (hg : Grid m L S)
    {T : Finset V} (ht : T ⊆ cells S L) (i : Axis) :
    ∑ b ∈ T, weight S L b i ≤ 2 * (m : ℝ)^2 :=
  (sum_le_sum_of_subset_of_nonneg ht fun b _ _ => weight_nn S L b i).trans (hs m S L hl hg i)

theorem light_sum (par : Params m E J r) (hs : Slices) (hl : Laws S)
    (hg : Grid m L S) (hk : 0 ≤ K) (hv : Covered S L m r K)
    {T : Finset V} (ht : T ⊆ cells S L) (ht' : ∀ b ∈ T, ¬ Heavy E S L b) :
    1000 * (∑ b ∈ T, mass S L b) ≤ 6 * K * (m:ℝ)^2 := by
  rw [Finset.mul_sum]
  refine (Finset.sum_le_sum fun b hb => light_mass par hg hk hv (ht' b hb)).trans ?_
  rw [← Finset.mul_sum, sum_add_distrib, sum_add_distrib]
  have h := slices_sub hs hl hg ht
  exact (mul_le_mul_of_nonneg_left (add_le_add (add_le_add (h 0) (h 1)) (h 2)) hk).trans
    (le_of_eq (by ring))

theorem heavy_count (hs : Slices) (hl : Laws S) (hg : Grid m L S)
    {H : Finset V} (hh : H ⊆ cells S L) (hh' : ∀ b ∈ H, Heavy E S L b) :
    (#H : ℝ) ≤ E * (2 * (m : ℝ)^2) := by
  have h := Finset.sum_le_sum fun b hb => heavy_weight hg (hh' b hb) 0
  rw [← Finset.mul_sum, sum_const, nsmul_eq_mul, mul_one] at h
  exact h.trans (mul_le_mul_of_nonneg_left (slices_sub hs hl hg hh 0) (Nat.cast_nonneg _))

theorem line_mass (par : Params m E J r) (hg : Grid m L S) (hk : 0 ≤ K)
    (hv : Covered S L m r K) {H : Finset V} (hh : H ⊆ cells S L)
    (i : Axis) (a : ℕ × ℕ) (ht : J ≤ #(line H i a)) :
    1000 * (E:ℝ) * (∑ b ∈ line H i a, mass S L b) ≤ K * #(line H i a) := by
  let T := line H i a
  have hp : (0:ℝ) < vol L := by exact_mod_cast vol_pos hg.1
  have hb := line_vol hg (H := H) i a
  have hu := hv (region S L T) (filter_subset _ _)
    (hb.trans (Nat.mul_le_mul_right _ (line_card hg hh i a)))
  have hv' : (vol (ranks (region S L T)) : ℝ) / vol L ≤ #T :=
    (div_le_iff₀ hp).mpr (by exact_mod_cast hb)
  have h : (#(region S L T) : ℝ) ≤ K * (#T : ℝ)^r :=
    hu.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) hv' par.pos.le) hk)
  rw [mass_region]
  calc
    _ ≤ 1000 * (E:ℝ) * (K * (#T : ℝ)^r) := mul_le_mul_of_nonneg_left h (by positivity)
    _ = K * (1000 * (E:ℝ) * (#T:ℝ)^r) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (line_bound par ht) hk

def long (J : ℕ) (H : Finset V) (i : Axis) : Finset V :=
  H.filter fun b => J ≤ #(line H i (shadow i b))

theorem long_sum (par : Params m E J r) (hg : Grid m L S) (hk : 0 ≤ K)
    (hv : Covered S L m r K) {H : Finset V} (hh : H ⊆ cells S L)
    (i : Axis) : 1000 * (E:ℝ) * (∑ b ∈ long J H i, mass S L b) ≤ K * #H := by
  let T := (H.image (shadow i)).filter fun a => J ≤ #(line H i a)
  have h : long J H i = H.filter (fun b => shadow i b ∈ T) := by
    apply Finset.filter_congr
    intro b hb
    simp [T,mem_image_of_mem (shadow i) hb]
  rw [h, ← sum_fiberwise_eq_sum_filter H T (shadow i) (mass S L), Finset.mul_sum]
  refine (sum_le_sum fun a ha => line_mass par hg hk hv hh i a (mem_filter.mp ha).2).trans ?_
  rw [← Finset.mul_sum, ← Nat.cast_sum]
  refine mul_le_mul_of_nonneg_left ?_ hk
  unfold line
  rw [sum_card_fiberwise_eq_card_filter]
  exact_mod_cast card_filter_le _ _

def rest (J : ℕ) (H : Finset V) : Finset V :=
  H.filter fun b => ∀ i, #(line H i (shadow i b)) < J

theorem rest_cap (J : ℕ) (H : Finset V) : Cap J (rest J H) := by
  intro i a
  rcases (line (rest J H) i a).eq_empty_or_nonempty with h|⟨b,hb⟩
  · simp [h]
  have h := (mem_filter.mp (mem_filter.mp hb).1).2 i
  rw [(mem_filter.mp hb).2] at h
  exact (card_le_card (filter_subset_filter _ (filter_subset _ _))).trans h.le

theorem heavy_split (J : ℕ) (S : Finset V) (L : V) (H : Finset V) :
    ∑ b ∈ H, mass S L b ≤
      (∑ b ∈ rest J H, mass S L b) +
      (∑ b ∈ long J H 0, mass S L b) +
      (∑ b ∈ long J H 1, mass S L b) +
      (∑ b ∈ long J H 2, mass S L b) := by
  simp only [rest, long, sum_filter, ← sum_add_distrib]
  apply sum_le_sum
  intro b _
  have h := mass_nn S L b
  have hs : (∀ i : Axis, #(line H i (shadow i b)) < J) ∨
      J ≤ #(line H 0 (shadow 0 b)) ∨ J ≤ #(line H 1 (shadow 1 b)) ∨
      J ≤ #(line H 2 (shadow 2 b)) := by
    by_cases h' : ∀ i : Axis, #(line H i (shadow i b)) < J
    · exact Or.inl h'
    push Not at h'
    obtain ⟨i,hi⟩ := h'
    right
    fin_cases i
    · exact Or.inl hi
    · exact Or.inr (Or.inl hi)
    · exact Or.inr (Or.inr hi)
  split_ifs <;> first | linarith only [h] | tauto

def ResidueEstimate (m E J : ℕ) : Prop :=
  ∀ (S : Finset V) (L : V) (R : Finset V),
    Laws S → Grid m L S → R ⊆ cells S L → (∀ b ∈ R, Heavy E S L b) →
    Cap J R → 1000 * #R ≤ m^2

theorem heavy_sum (par : Params m E J r) (hs : Slices) (hr : ResidueEstimate m E J)
    (hl : Laws S) (hg : Grid m L S) (hk : 0 ≤ K) (hv : Covered S L m r K)
    {H : Finset V} (hh : H ⊆ cells S L) (hh' : ∀ b ∈ H, Heavy E S L b) :
    1000 * (∑ b ∈ H, mass S L b) ≤ 7 * K * (m:ℝ)^2 := by
  have he₀ : 0 < E := by have := par.tiny; omega
  have he : 0 < (E:ℝ) := by positivity
  have ht (i : Axis) :
      1000 * (∑ b ∈ long J H i, mass S L b) ≤ K * (2 * (m : ℝ)^2) := by
    apply le_of_mul_le_mul_left _ he
    have h := long_sum par hg hk hv hh i
    have h' := mul_le_mul_of_nonneg_left (heavy_count hs hl hg hh hh') hk
    linarith only [h, h']
  have hb : 1000 * (∑ b ∈ rest J H, mass S L b) ≤ K * (m:ℝ)^2 := by
    let R := rest J H
    have hR : R ⊆ H := filter_subset _ _
    have h₁ := hr S L R hl hg (hR.trans hh) (fun b hb => hh' b (hR hb)) (rest_cap J H)
    have h₂ : (1000:ℝ) * #R ≤ (m:ℝ)^2 := by exact_mod_cast h₁
    have h₃ := sum_le_sum (s := R) fun b _ => mass_one par hg hk hv b
    rw [sum_const, nsmul_eq_mul] at h₃
    change 1000 * (∑ b ∈ R, mass S L b) ≤ _
    linarith only [h₃, mul_le_mul_of_nonneg_left h₂ hk]
  linarith only [heavy_split J S L H, ht 0, ht 1, ht 2, hb]

theorem subdivision (par : Params m E J r) (hs : Slices) (hr : ResidueEstimate m E J)
    (hl : Laws S) (hg : Grid m L S) (hk : 0 ≤ K) (hv : Covered S L m r K) :
    16 * (#S : ℝ) ≤ K * (m:ℝ)^2 := by
  let T := cells S L
  have hh := heavy_sum par hs hr hl hg hk hv (filter_subset (Heavy E S L) T)
    (fun _ h => (mem_filter.mp h).2)
  have hl' := light_sum par hs hl hg hk hv (filter_subset (fun b => ¬ Heavy E S L b) T)
    (fun _ h => (mem_filter.mp h).2)
  have h := sum_filter_add_sum_filter_not T (Heavy E S L) (mass S L)
  have h' : ∑ b ∈ T, mass S L b = (#S:ℝ) := mass_total S L
  linarith only [hh,hl',h,h',show 0 ≤ K * (m:ℝ)^2 by positivity]

theorem shadow_inj (hl : Laws S) (i : Axis) : Set.InjOn (shadow i) S := by
  have h : ∀ p ∈ S, ∀ q ∈ S, shadow i p = shadow i q → q i ≤ p i := by
    intro p hp q hq he
    have he₁ : p (i+1) = q (i+1) := congrArg Prod.fst he
    have he₂ : p (i+2) = q (i+2) := congrArg Prod.snd he
    have hc := hl p hp q hq (i+1) he₁
    rw [add_assoc i 1 1, add_assoc i 1 2, show (1:Axis)+1 = 2 by decide,
      show (1:Axis)+2 = 0 by decide, add_zero] at hc
    exact le_of_not_gt fun hlt => he₂.not_lt (hc.mpr hlt)
  intro p hp q hq he
  funext j
  by_cases hj : j = i
  · subst j; exact le_antisymm (h q hq p hp he.symm) (h p hp q hq he)
  rcases right_axis i j hj with hj'|hj'
  · subst j; exact congrArg Prod.fst he
  · subst j; exact congrArg Prod.snd he

theorem projection (hl : Laws S) (hb : Bounds A S) (i : Axis) :
    #S ≤ A (i+1) * A (i+2) := by
  let T := range (A (i+1)) ×ˢ range (A (i+2))
  have he : #T = A (i+1) * A (i+2) := by simp [T]
  rw [← he]
  exact card_le_card_of_injOn (shadow i)
    (fun p hp => mem_product.mpr ⟨mem_range.mpr (hb p hp _), mem_range.mpr (hb p hp _)⟩)
    (shadow_inj hl i)

theorem small (par : Params m E J r) (hl : Laws S)
    (hb : Bounds A S) (i : Axis) (hi : A i ≤ m) : (#S : ℝ) ≤ target m r A := by
  have ha : #S ^ 2 ≤ m * vol A := by
    rw [sq]
    refine (Nat.mul_le_mul (projection hl hb (i+1)) (projection hl hb (i+2))).trans ?_
    refine le_trans (le_of_eq ?_) (Nat.mul_le_mul_right (vol A) hi)
    fin_cases i
    · change A 2 * A 0 * (A 0 * A 1) = A 0 * vol A
      unfold vol; ring
    · change A 0 * A 1 * (A 1 * A 2) = A 1 * vol A
      unfold vol; ring
    · change A 1 * A 2 * (A 2 * A 0) = A 2 * vol A
      unfold vol; ring
  rcases Nat.eq_zero_or_pos (vol A) with h|h
  · have he : #S = 0 := by simpa [h] using ha
    rw [he, Nat.cast_zero]; unfold target; positivity
  have h₁ : 1 ≤ (vol A:ℝ) := by exact_mod_cast show 1 ≤ vol A from h
  have hm : 1 ≤ (m:ℝ) := by exact_mod_cast show 1 ≤ m by have := par.big; omega
  have ht : (#S : ℝ)^2 ≤ m * (vol A:ℝ) := by exact_mod_cast ha
  unfold target
  apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (by positivity)
  rw [mul_pow,← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
  have hh : (vol A:ℝ) ≤ (vol A:ℝ)^(r * ↑(2:ℕ)) := by
    simpa using Real.rpow_le_rpow_of_exponent_le h₁
      (by norm_num; linarith [par.low] : (1:ℝ) ≤ r * ↑(2:ℕ))
  exact ht.trans (mul_le_mul (by nlinarith) hh (by positivity) (by positivity))

theorem grid_sides (hm : 0 < m) (hb : Bounds A S) : Grid m (sides m A) S := by
  refine ⟨fun _ => Nat.succ_pos _, fun p hp i => (hb p hp i).trans ?_⟩
  rw [sides, Nat.mul_add, Nat.mul_one, Nat.mul_comm m]
  exact Nat.lt_div_mul_add hm

theorem sides_bound (h : ∀ i, m < A i) :
    m^3 * vol (sides m A) ≤ 8 * vol A := by
  have hh (i : Axis) : m * sides m A i ≤ 2 * A i := by
    rw [sides, Nat.mul_add, Nat.mul_one]
    have := Nat.mul_div_le (A i) m
    have := h i
    omega
  calc
    _ = vol (fun i => m * sides m A i) := by unfold vol; ring
    _ ≤ vol (fun i => 2 * A i) := vol_mono hh
    _ = _ := by unfold vol; ring

theorem decrease (par : Params m E J r) (h : ∀ i, m < A i) :
    m * vol (sides m A) < vol A := by
  have h₁ : 8 * m < m ^ 3 := by
    rw [pow_succ]
    have hm := par.big
    exact Nat.mul_lt_mul_of_pos_right (by nlinarith) (by omega)
  have h₂ := Nat.mul_lt_mul_of_pos_right h₁ (vol_pos (L := sides m A) fun _ => Nat.succ_pos _)
  have h₃ := h₂.trans_le (sides_bound h)
  rw [Nat.mul_assoc] at h₃
  exact Nat.lt_of_mul_lt_mul_left h₃

theorem scale_bound (par : Params m E J r) (h : ∀ i, m < A i) :
    target m r (sides m A) * (m:ℝ)^2 ≤ 16 * target m r A := by
  have h₁ : (m:ℝ)^3 * vol (sides m A) ≤ 8 * (vol A : ℝ) := by exact_mod_cast sides_bound h
  have h₂ := Real.rpow_le_rpow (by positivity) h₁ par.pos.le
  rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by norm_num) (by positivity)] at h₂
  have h₃ : (8:ℝ)^r ≤ 8 := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 8)
      (by linarith [par.high] : r ≤ 1)
  unfold target
  calc
    _ ≤ _ * (2 * ((m:ℝ)^3)^r) := mul_le_mul_of_nonneg_left par.scale (by positivity)
    _ = 2 * m * (((m:ℝ)^3)^r * (vol (sides m A):ℝ)^r) := by ring
    _ ≤ 2 * m * (8 * (vol A:ℝ)^r) := by
      exact mul_le_mul_of_nonneg_left
        (h₂.trans (mul_le_mul_of_nonneg_right h₃ (by positivity))) (by positivity)
    _ = _ := by ring

theorem rectangular (par : Params m E J r) (hs : Slices) (hc : Compress)
    (hr : ResidueEstimate m E J) (S : Finset V) (hl : Laws S) (A : V) (hb : Bounds A S) :
    (#S : ℝ) ≤ target m r A := by
  induction hn : vol A using Nat.strong_induction_on generalizing A S with
  | h n ih =>
    by_cases ha : ∀ i, m < A i
    · let L := sides m A
      have hm : 0 < m := by have := par.big; omega
      have hg : Grid m L S := grid_sides hm hb
      have hk : 0 ≤ target m r L := by unfold target; positivity
      have hv : Covered S L m r (target m r L) := by
        intro T ht ht'
        have hlt : Laws T := fun p hp q hq => hl p (ht hp) q (ht hq)
        obtain ⟨U,hu,hb',he⟩ := hc T hlt
        have hd : vol (ranks T) < n := by rw [← hn]; exact ht'.trans_lt (decrease par ha)
        have hi := ih (vol (ranks T)) hd U hu (ranks T) hb' rfl
        rw [he] at hi
        refine hi.trans (le_of_eq ?_)
        have hp : (0:ℝ) < vol L := by exact_mod_cast vol_pos hg.1
        unfold target
        rw [mul_assoc, ← Real.mul_rpow (by positivity) (by positivity),
          mul_div_cancel₀ _ hp.ne']
      linarith only [subdivision par hs hr hl hg hk hv, scale_bound par ha]
    · push Not at ha
      obtain ⟨i,hi⟩ := ha
      exact small par hl hb i hi

theorem cube_estimate (hs : Slices) (hc : Compress) (hr : Residual) :
    ∃ m : ℕ, ∃ d : ℝ, 0 < d ∧ d < 2 ∧
      ∀ (N : ℕ) (S : Finset V), Cubic N S → Laws S → (#S : ℝ) ≤ m * (N : ℝ)^d := by
  let E := 1000^12
  let J := (1000*E)^3
  obtain ⟨m₀,h₀⟩ := hr E J (by unfold E; positivity) (by unfold J E; positivity)
  let m := m₀+32
  obtain ⟨r,hr₁,hr₂,hr₃⟩ := exponent (m:=m) (by unfold m; omega)
  have par : Params m E J r := ⟨by unfold m; omega, hr₁, hr₂, hr₃, le_rfl, le_rfl⟩
  have hres : ResidueEstimate m E J := h₀ m (by unfold m; omega)
  refine ⟨m,3*r,by linarith,by linarith,?_⟩
  intro N S hN hl
  have h := rectangular par hs hc hres S hl (fun _ => N) hN
  refine h.trans (le_of_eq ?_)
  unfold target vol
  rw [show (3:ℝ) = ↑(3:ℕ) by norm_num, Real.rpow_natCast_mul (Nat.cast_nonneg _)]
  simp [pow_succ]
end Scale

theorem solution :
    ∃ δ > (0 : ℝ), ∀ (N : ℕ) (S : Finset (Fin 3 → Fin N)),
      (S : Set (Fin 3 → Fin N)).Pairwise IsComparable₂ →
        (S.card : ℝ) ≤ (N : ℝ) ^ (2 - δ) := by
  obtain ⟨m,d,hd,hd',hb⟩ := Scale.cube_estimate slices compress (residual sparse)
  refine ⟨2-d, by linarith, ?_⟩
  intro N S hs
  obtain ⟨T,ht,hl,he⟩ := bridge S hs
  rw [sub_sub_cancel, ← he]
  exact tensor m d hd hb N T ht hl

end
end OpenProblemsAttempt
