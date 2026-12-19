import FormalConjectures.ErdosProblems.«338»

/-!
# A local criterion for restricted additive bases

Start with an ordinary basis of order at most h. We show that a bound depending
only on h suffices for its restricted order whenever every residue modulo each
positive integer is realized by a finite sum of distinct labels from the basis.

* Extract a dense collection of restricted sums by comparing representations
  of maximal support. Strip off overrepresented labels.
* Take popular sums of disjoint pairs. A second pigeonhole argument gives a
  center C and a dense symmetric set of steps P such that each C+p is a sum
  of two popular values.
* A collision between translates of P yields a small modulus d. Every small
  multiple of d can be reached with a bounded number of steps.
* Use moderately large labels and a bounded residue correction to bring the
  target into that range. Popularity lets us avoid every earlier label as
  the remaining summands are chosen.
-/

open Erdos338
open Filter
namespace OpenProblemsAttempt

set_option maxHeartbeats 1200000

/-- Reciprocal density parameters, to keep all cardinality estimates integral. -/
private def pop (a : ℕ) := 16*a*a
private def radius (a : ℕ) := 16*pop a*pop a
private def steps (a : ℕ) := 100*radius a
private def thin (h a : ℕ) := 1000*radius a*(h+1)*(steps a+1)

/-- Distinct values and a selected, repetition-free representation for each. -/
private structure Family (A : Set ℕ) (h N : ℕ) where
  B : Finset ℕ
  S : ℕ → Finset ℕ
  small : ∀ b ∈ B, b ≤ N
  size : ∀ b ∈ B, (S b).card ≤ h
  labels : ∀ b ∈ B, ∀ x ∈ S b, x ∈ A
  total : ∀ b ∈ B, (S b).sum id = b

private def wt {A : Set ℕ} {h N : ℕ} (F : Family A h N) (x : ℕ) : ℕ :=
  (F.B.filter (fun b => x ∈ F.S b)).card

/-- A repetition-free part and a surplus multiset of a representation. -/
private def dfSplit (A : Set ℕ) (h n : ℕ) (S : Finset ℕ) (U : Multiset ℕ) : Prop :=
  (∀ x ∈ S, x ∈ A) ∧ (∀ x ∈ U, x ∈ A) ∧ S.card + U.card ≤ h ∧ S.sum id + U.sum = n

/-- Maximality of the distinct part forces all surplus terms to belong to
every replacement of that part with the same size and sum. -/
private def dfRigid (A : Set ℕ) (h n : ℕ) (S : Finset ℕ) (U : Multiset ℕ) : Prop :=
  dfSplit A h n S U ∧ ∀ T : Finset ℕ, (∀ x ∈ T, x ∈ A) → T.card = S.card →
    T.sum id = S.sum id → ∀ x ∈ U, x ∈ T

private theorem df_rigid_exists {A : Set ℕ} {h n : ℕ}
    (hn : ∃ V : Multiset ℕ, (∀ x ∈ V, x ∈ A) ∧ V.card ≤ h ∧ V.sum = n) :
    ∃ S U, dfRigid A h n S U := by
  classical
  let C := (Finset.range (h+1)).filter fun k =>
    ∃ S U, dfSplit A h n S U ∧ S.card = k
  have hC : C.Nonempty := by
    obtain ⟨V, hv, hl, he⟩ := hn
    refine ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ∅, V, ?_, rfl⟩⟩
    exact ⟨by simp, hv, by simpa, by simpa⟩
  have hmax (T : Finset ℕ) (V : Multiset ℕ) (hv : dfSplit A h n T V) :
      T.card ≤ C.max' hC := by
    have := hv.2.2.1
    exact Finset.le_max' _ _ (Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega), T, V, hv, rfl⟩)
  obtain ⟨_, S, U, hu, hk⟩ := Finset.mem_filter.mp (C.max'_mem hC)
  refine ⟨S, U, hu, ?_⟩
  intro T hT hc he x hx
  by_contra hxt
  have hv : dfSplit A h n (insert x T) (U.erase x) := by
    obtain ⟨_, ha, hl, ht⟩ := hu
    refine ⟨?_, fun y hy => ha y (Multiset.mem_of_mem_erase hy), ?_, ?_⟩
    · intro y hy
      rcases Finset.mem_insert.mp hy with rfl | hy
      · exact ha _ hx
      · exact hT _ hy
    · have hcard := congrArg Multiset.card (Multiset.cons_erase hx)
      rw [Multiset.card_cons] at hcard
      rw [Finset.card_insert_of_notMem hxt]
      omega
    · have hsum := congrArg Multiset.sum (Multiset.cons_erase hx)
      rw [Multiset.sum_cons] at hsum
      rw [Finset.sum_insert hxt, id_eq, he]
      omega
  have := hmax _ _ hv
  rw [Finset.card_insert_of_notMem hxt] at this
  omega

/-- A fiber with fixed support size and sum embeds into the functions
recording at most h copies of each label of one representative support. -/
private theorem df_fiber_bound {A : Set ℕ} {h : ℕ}
    (S : ℕ → Finset ℕ) (U : ℕ → Multiset ℕ) (Y : Finset ℕ) (r s : ℕ)
    (hY : ∀ n ∈ Y, dfRigid A h n (S n) (U n))
    (hc : ∀ n ∈ Y, (S n).card = r) (hs : ∀ n ∈ Y, (S n).sum id = s) :
    Y.card ≤ (h+1)^h := by
  classical
  rcases Y.eq_empty_or_nonempty with he | ⟨m, hm⟩
  · simp [he]
  let T := S m
  have hT : T.card ≤ h := by
    have := (hY m hm).1.2.2.1
    exact le_trans (Nat.le_add_right ..) this
  have hall (n : ℕ) (hn : n ∈ Y) : ∀ x ∈ U n, x ∈ T :=
    (hY n hn).2 (S m) (hY m hm).1.1 ((hc m hm).trans (hc n hn).symm)
      ((hs m hm).trans (hs n hn).symm)
  let code (n : Y) (x : T) : Fin (h+1) :=
    ⟨(U n).count x.val, by
      have := (hY n n.property).1.2.2.1
      have := Multiset.count_le_card x.val (U n)
      omega⟩
  have hinj : Function.Injective code := by
    intro n n' he
    apply Subtype.ext
    have hu : U n = U n' := by
      apply Multiset.ext.mpr
      intro x
      by_cases hx : x ∈ T
      · exact congrArg Fin.val (congrFun he ⟨x,hx⟩)
      · rw [Multiset.count_eq_zero_of_notMem (show x ∉ U n from fun k => hx (hall n n.property x k)),
          Multiset.count_eq_zero_of_notMem (show x ∉ U n' from fun k => hx (hall n' n'.property x k))]
    have hn := (hY n n.property).1.2.2.2
    have hn' := (hY n' n'.property).1.2.2.2
    rw [hs n n.property, hu] at hn
    rw [hs n' n'.property] at hn'
    exact hn.symm.trans hn'
  have hcard := Fintype.card_le_of_injective code hinj
  rw [Fintype.card_coe, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin] at hcard
  exact hcard.trans (Nat.pow_le_pow_right (by omega) hT)

private theorem df_initial {A : Set ℕ} {h N : ℕ} (X : Finset ℕ)
    (hsmall : ∀ n ∈ X, n ≤ N) (hsize : N ≤ 2 * X.card)
    (hrep : ∀ n ∈ X, ∃ V : Multiset ℕ, (∀ x ∈ V, x ∈ A) ∧ V.card ≤ h ∧ V.sum = n) :
    ∃ F : Family A h N, N ≤ (2*(h+1)*(h+1)^h) * F.B.card := by
  classical
  have hrigid : ∀ n ∈ X, ∃ S U, dfRigid A h n S U :=
    fun n hn => df_rigid_exists (hrep n hn)
  choose! S U hSU using hrigid
  let B := X.image fun n => (S n).sum id
  have hs (n : ℕ) (hn : n ∈ X) : (S n).card ≤ h :=
    le_trans (Nat.le_add_right ..) (hSU n hn).1.2.2.1
  have hb (b : ℕ) (hb : b ∈ B) :
      ∃ T : Finset ℕ, T.card ≤ h ∧ (∀ x ∈ T, x ∈ A) ∧ T.sum id = b := by
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hb
    exact ⟨S n, hs n hn, (hSU n hn).1.1, rfl⟩
  choose! T hT using hb
  have hsmallB (b : ℕ) (hb : b ∈ B) : b ≤ N := by
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hb
    have := (hSU n hn).1.2.2.2
    have := hsmall n hn
    omega
  refine ⟨⟨B, T, hsmallB, fun b hb => (hT b hb).1, fun b hb => (hT b hb).2.1,
    fun b hb => (hT b hb).2.2⟩, ?_⟩
  change N ≤ (2*(h+1)*(h+1)^h) * B.card
  let key (n : ℕ) := ((S n).card, (S n).sum id)
  let C := (Finset.range (h+1)) ×ˢ B
  have hmap : Set.MapsTo key (↑X) (↑C) := by
    intro n hn
    exact Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hs n hn)), Finset.mem_image_of_mem _ hn⟩
  have hbound : X.card ≤ C.card * (h+1)^h := by
    rw [Finset.card_eq_sum_card_fiberwise hmap, ← smul_eq_mul, ← Finset.sum_const]
    apply Finset.sum_le_sum
    intro y _
    apply df_fiber_bound (A := A) S U _ y.1 y.2
    · intro n hn
      exact hSU n (Finset.mem_filter.mp hn).1
    · intro n hn
      exact congrArg Prod.fst (Finset.mem_filter.mp hn).2
    · intro n hn
      exact congrArg Prod.snd (Finset.mem_filter.mp hn).2
  have he : C.card = (h+1)*B.card := by simp [C]
  rw [he] at hbound
  exact hsize.trans ((Nat.mul_le_mul_left 2 hbound).trans_eq (by ring))

/-- Keep just the representations containing x and remove x from all of
them. Translation of their values is injective, so the new cardinality is
exactly the old incidence of x. -/
private theorem df_remove {A : Set ℕ} {h N k : ℕ} (F : Family A h N)
    (hk : ∀ b ∈ F.B, (F.S b).card ≤ k+1) (x : ℕ) :
    ∃ G : Family A h N, G.B.card = wt F x ∧ ∀ b ∈ G.B, (G.S b).card ≤ k := by
  let C := F.B.filter fun b => x ∈ F.S b
  let B := C.image fun b => b-x
  let T (b : ℕ) := (F.S (b+x)).erase x
  have hle (b : ℕ) (hb : b ∈ C) : x ≤ b := by
    obtain ⟨hb', hx⟩ := Finset.mem_filter.mp hb
    have h := Finset.sum_erase_add (F.S b) id hx
    rw [id_eq, F.total b hb'] at h
    omega
  have hinj : Set.InjOn (fun b => b-x) (↑C) := by
    intro b hb c hc he
    change b-x = c-x at he
    have := hle b hb
    have := hle c hc
    omega
  have hcard : B.card = wt F x := Finset.card_image_of_injOn hinj
  have hmem (b : ℕ) (hb : b ∈ B) : b+x ∈ F.B ∧ x ∈ F.S (b+x) := by
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hb
    rw [Nat.sub_add_cancel (hle c hc)]
    exact Finset.mem_filter.mp hc
  have hsmall (b : ℕ) (hb : b ∈ B) : b ≤ N :=
    (Nat.le_add_right b x).trans (F.small _ (hmem b hb).1)
  have hsize (b : ℕ) (hb : b ∈ B) : (T b).card ≤ h :=
    Finset.card_erase_le.trans (F.size _ (hmem b hb).1)
  have hlabels (b : ℕ) (hb : b ∈ B) (u : ℕ) (hu : u ∈ T b) : u ∈ A :=
    F.labels _ (hmem b hb).1 _ (Finset.mem_of_mem_erase hu)
  have htotal (b : ℕ) (hb : b ∈ B) : (T b).sum id = b := by
    have h := Finset.sum_erase_add (F.S (b+x)) id (hmem b hb).2
    rw [id_eq, F.total _ (hmem b hb).1] at h
    exact Nat.add_right_cancel h
  refine ⟨⟨B,T,hsmall,hsize,hlabels,htotal⟩,hcard,?_⟩
  intro b hb
  change ((F.S (b+x)).erase x).card ≤ k
  rw [Finset.card_erase_of_mem (hmem b hb).2]
  have := hk _ (hmem b hb).1
  omega

/-- At most k removals are needed. At each stage a bound for the
next reciprocal density parameter depends only on h, k and the current a. -/
private theorem df_thin (h k a : ℕ) (ha : 1 ≤ a) :
    ∃ L : ℕ, 1 ≤ L ∧ ∀ A : Set ℕ, ∀ N : ℕ, ∀ F : Family A h N,
      (∀ b ∈ F.B, (F.S b).card ≤ k) → N ≤ a*F.B.card →
      ∃ (G : Family A h N) (d : ℕ), 1 ≤ d ∧ d ≤ L ∧ N ≤ d*G.B.card ∧
        ∀ x : ℕ, thin h d * wt G x ≤ N := by
  induction k generalizing a with
  | zero =>
    refine ⟨a,ha,?_⟩
    intro A N F hk hn
    refine ⟨F,a,ha,le_rfl,hn,?_⟩
    intro x
    have hz : wt F x = 0 := by
      apply Finset.card_eq_zero.mpr
      apply Finset.filter_eq_empty_iff.mpr
      intro b hb
      have hs : F.S b = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero (hk b hb))
      simp [hs]
    simp [hz]
  | succ k ih =>
    have hp : 1 ≤ thin h a := by
      change 0 < thin h a
      unfold thin radius pop
      positivity
    obtain ⟨L,hL,huse⟩ := ih (thin h a) hp
    refine ⟨max a L,hL.trans (le_max_right _ _),?_⟩
    intro A N F hk hn
    by_cases hlow : ∀ x : ℕ, thin h a * wt F x ≤ N
    · exact ⟨F,a,ha,le_max_left _ _,hn,hlow⟩
    push Not at hlow
    obtain ⟨x,hx⟩ := hlow
    obtain ⟨G,hcard,hg⟩ := df_remove F hk x
    obtain ⟨H,d,hd,hdl,hdh,hwt⟩ := huse A N G hg (by rw [hcard]; exact hx.le)
    exact ⟨H,d,hd,hdl.trans (le_max_right _ _),hdh,hwt⟩

private theorem diffuse_for (h : ℕ) (hh : 0 < h) :
    ∃ L : ℕ, 1 ≤ L ∧ ∀ A : Set ℕ, HasOrder A h → ∀ᶠ N : ℕ in atTop,
      ∃ (F : Family A h N) (a : ℕ), 1 ≤ a ∧ a ≤ L ∧ N ≤ a*F.B.card ∧
        ∀ x : ℕ, thin h a * wt F x ≤ N := by
  let a := 2*(h+1)*(h+1)^h
  have ha : 1 ≤ a := by change 0 < a; unfold a; positivity
  obtain ⟨L,hL,huse⟩ := df_thin h h a ha
  refine ⟨L,hL,?_⟩
  intro A hA
  obtain ⟨m,hm⟩ := Filter.eventually_atTop.1 hA
  filter_upwards [Filter.eventually_ge_atTop (2*m)] with N hN
  have hsmall : ∀ n ∈ Finset.Icc m N, n ≤ N := fun _ hn => (Finset.mem_Icc.mp hn).2
  have hsize : N ≤ 2 * (Finset.Icc m N).card := by rw [Nat.card_Icc]; omega
  obtain ⟨F,hF⟩ := df_initial (A := A) (h := h) _ hsmall hsize
    (fun n hn => hm n (Finset.mem_Icc.mp hn).1)
  exact huse A N F F.size hF

section Popular
open Finset
variable {A : Set ℕ} {h N a : ℕ}

private theorem pop_ge (ha : 1 ≤ a) : a ≤ pop a := by
  unfold pop
  nlinarith

private theorem radius_ge (ha : 1 ≤ a) : pop a ≤ radius a := by
  have hp := pop_ge ha
  unfold radius
  nlinarith

private theorem thin_ge (ha : 1 ≤ a) (h : ℕ) :
    100*pop a*(4*h+1)*(steps a+1) ≤ thin h a := by
  unfold thin
  have hp := radius_ge ha
  apply Nat.mul_le_mul_right
  nlinarith only [hp, Nat.mul_le_mul_right h hp, Nat.zero_le (radius a*h), Nat.zero_le (radius a)]

private theorem thin_basic (ha : 1 ≤ a) (h : ℕ) :
    0 < thin h a ∧ 2*a*h ≤ thin h a := by
  have hp := pop_ge ha
  have h1 : 2*a*(h+1) ≤ 100*pop a*(4*h+1) :=
    Nat.mul_le_mul (by omega) (by omega)
  have h2 := (h1.trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos (steps a)))).trans
    (thin_ge ha h)
  constructor <;> nlinarith

private theorem count_total (F : Family A h N) (hN : 0 < N) :
    (∑ x ∈ range (N+1), wt F x) ≤ 2*h*N := by
  have hb : F.B.card ≤ N+1 := by
    rw [← card_range (N+1)]
    exact card_le_card fun b hb => mem_range.mpr (Nat.lt_succ_of_le (F.small b hb))
  calc
    _ = ∑ b ∈ F.B, ((range (N+1)).filter (fun x => x ∈ F.S b)).card := by
      simp only [wt, Finset.card_filter]
      rw [sum_comm]
    _ ≤ ∑ _ ∈ F.B, h := sum_le_sum fun b hb =>
      (card_le_card (fun x hx => (mem_filter.mp hx).2)).trans (F.size b hb)
    _ ≤ _ := by
      rw [sum_const, smul_eq_mul]
      nlinarith only [Nat.mul_le_mul_right h (show F.B.card ≤ 2*N by omega)]

private def hit (F : Family A h N) (W : Finset ℕ) :=
  F.B.filter fun b => ¬Disjoint (F.S b) W

private theorem hit_bound (F : Family A h N) (W : Finset ℕ) :
    (hit F W).card ≤ ∑ x ∈ W, wt F x := by
  let U (x : ℕ) := F.B.filter fun b => x ∈ F.S b
  have hsub : hit F W ⊆ W.biUnion U := by
    intro b hb
    obtain ⟨hb', hw⟩ := mem_filter.mp hb
    obtain ⟨x,hx,hx'⟩ := Finset.not_disjoint_iff.mp hw
    exact mem_biUnion.mpr ⟨x,hx',mem_filter.mpr ⟨hb',hx⟩⟩
  exact (card_le_card hsub).trans card_biUnion_le

private def edges (F : Family A h N) :=
  (F.B ×ˢ F.B).filter fun z => Disjoint (F.S z.1) (F.S z.2)

private def ways (F : Family A h N) (q : ℕ) :=
  (edges F).filter fun z => z.1+z.2 = q

private def rich (F : Family A h N) (a : ℕ) :=
  (range (2*N+1)).filter fun q => N ≤ pop a * (ways F q).card

private theorem weight_bound (F : Family A h N)
    (hw : ∀ x, thin h a * wt F x ≤ N) (W : Finset ℕ) :
    thin h a * (∑ x ∈ W, wt F x) ≤ W.card*N := by
  rw [mul_sum]
  exact (sum_le_sum (s := W) (g := fun _ => N) (fun x _ => hw x)).trans_eq
    (by rw [sum_const, smul_eq_mul])

private theorem edge_count (F : Family A h N) (ha : 1 ≤ a)
    (hb : N ≤ a*F.B.card) (hw : ∀ x, thin h a * wt F x ≤ N) :
    N*N ≤ 2*a*a*(edges F).card := by
  have degree (b : ℕ) (hmem : b ∈ F.B) :
      F.B.card ≤ 2*((edges F).filter fun z => z.1 = b).card := by
    have hbad : 2*(hit F (F.S b)).card ≤ F.B.card := by
      apply Nat.le_of_mul_le_mul_left _ (thin_basic ha h).1
      have hx := (Nat.mul_le_mul_left (thin h a) (hit_bound F (F.S b))).trans
        ((weight_bound F hw (F.S b)).trans (Nat.mul_le_mul_right _ (F.size b hmem)))
      nlinarith only [hx, Nat.mul_le_mul_left h hb,
        Nat.mul_le_mul_right F.B.card (thin_basic ha h).2]
    let T := F.B.filter fun y => Disjoint (F.S y) (F.S b)
    have hc : T.card + (hit F (F.S b)).card = F.B.card :=
      card_filter_add_card_filter_not (s := F.B) (fun y => Disjoint (F.S y) (F.S b))
    have he : T.card ≤ ((edges F).filter fun z => z.1 = b).card := by
      apply card_le_card_of_injOn (fun y => (b,y))
      · intro y hy
        obtain ⟨h1,h2⟩ := mem_filter.mp hy
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hmem,h1⟩,h2.symm⟩,rfl⟩
      · intro x _ y _ he
        exact congrArg Prod.snd he
    omega
  have hedge : (edges F).card =
      ∑ b ∈ F.B, ((edges F).filter (fun z => z.1 = b)).card := by
    apply card_eq_sum_card_fiberwise (f := Prod.fst)
    exact fun _ hz => (mem_product.mp (mem_filter.mp hz).1).1
  have hc : F.B.card * F.B.card ≤ 2*(edges F).card := by
    rw [hedge, mul_sum]
    exact (show F.B.card * F.B.card = ∑ _ ∈ F.B, F.B.card by simp).le.trans
      (sum_le_sum degree)
  nlinarith only [Nat.mul_le_mul hb hb, Nat.mul_le_mul_left (a*a) hc]

private theorem ways_first (F : Family A h N) (q : ℕ) :
    Set.InjOn Prod.fst (↑(ways F q) : Set (ℕ × ℕ)) := by
  rintro ⟨x,y⟩ hx ⟨u,v⟩ hu he
  have h1 : x+y = q := (mem_filter.mp hx).2
  have h2 : u+v = q := (mem_filter.mp hu).2
  change x = u at he
  exact Prod.ext he (by change y = v; omega)

private theorem ways_second (F : Family A h N) (q : ℕ) :
    Set.InjOn Prod.snd (↑(ways F q) : Set (ℕ × ℕ)) := by
  rintro ⟨x,y⟩ hx ⟨u,v⟩ hu he
  have h1 : x+y = q := (mem_filter.mp hx).2
  have h2 : u+v = q := (mem_filter.mp hu).2
  change y = v at he
  exact Prod.ext (by change x = u; omega) he

private theorem ways_le (F : Family A h N) (q : ℕ) : (ways F q).card ≤ N+1 := by
  rw [← card_range (N+1)]
  apply card_le_card_of_injOn Prod.fst _ (ways_first F q)
  intro z hz
  have h := (mem_product.mp (mem_filter.mp (mem_filter.mp hz).1).1).1
  exact mem_range.mpr (Nat.lt_succ_of_le (F.small _ h))

/-- Many sums have many disjoint representations. -/
private theorem many_rich (F : Family A h N) (ha : 1 ≤ a) (hN : 0 < N)
    (hb : N ≤ a*F.B.card) (hw : ∀ x, thin h a * wt F x ≤ N) :
    N ≤ pop a * (rich F a).card := by
  have he : (edges F).card = ∑ q ∈ range (2*N+1), (ways F q).card := by
    apply card_eq_sum_card_fiberwise (f := fun z : ℕ × ℕ => z.1+z.2)
    intro z hz
    obtain ⟨h1,h2⟩ := mem_product.mp (mem_filter.mp hz).1
    exact mem_range.mpr (Nat.lt_succ_of_le (by
      change z.1+z.2 ≤ 2*N
      have := F.small _ h1
      have := F.small _ h2
      omega))
  have hu : pop a * (edges F).card ≤
      (2*N+1)*N + (rich F a).card * (pop a * (N+1)) := by
    rw [he, mul_sum]
    calc
      _ ≤ ∑ q ∈ range (2*N+1),
          (N + if N ≤ pop a * (ways F q).card then pop a * (N+1) else 0) := by
        refine sum_le_sum fun q _ => ?_
        split
        · exact (Nat.mul_le_mul_left _ (ways_le F q)).trans (Nat.le_add_left _ _)
        · omega
      _ = _ := by
        rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, card_range, smul_eq_mul,
          smul_eq_mul]
        rfl
  have hl : 8*N*N ≤ pop a * (edges F).card := by
    unfold pop
    nlinarith only [edge_count F ha hb hw]
  by_contra! h
  nlinarith only [hu,hl,Nat.mul_le_mul_right (N+1) h.le,
    Nat.mul_le_mul_left N (show 1 ≤ N from hN),hN]

/-- A prescribed popular sum can be made with labels outside any low-weight set. -/
private theorem realize_rich (F : Family A h N) {q : ℕ} (hq : q ∈ rich F a)
    (W : Finset ℕ) (hW : 2*pop a * (∑ x ∈ W, wt F x) < N) :
    ∃ S : Finset ℕ, S.card ≤ 2*h ∧ (∀ x ∈ S, x ∈ A) ∧ Disjoint S W ∧ S.sum id = q := by
  have hab : 2*(hit F W).card < (ways F q).card := by
    have hq' := (mem_filter.mp hq).2
    by_contra! h
    nlinarith only [hW,hq',Nat.mul_le_mul_left (pop a) (h.trans
      (Nat.mul_le_mul_left 2 (hit_bound F W)))]
  let L := (ways F q).filter fun z => z.1 ∈ hit F W
  let R := (ways F q).filter fun z => z.2 ∈ hit F W
  have hl : L.card ≤ (hit F W).card :=
    card_le_card_of_injOn Prod.fst (fun _ hz => (mem_filter.mp hz).2)
      ((ways_first F q).mono (filter_subset _ _))
  have hr : R.card ≤ (hit F W).card :=
    card_le_card_of_injOn Prod.snd (fun _ hz => (mem_filter.mp hz).2)
      ((ways_second F q).mono (filter_subset _ _))
  obtain ⟨z,hz,hz'⟩ : ∃ z ∈ ways F q, z ∉ L ∪ R := by
    by_contra! hs
    have := (card_le_card (show ways F q ⊆ L ∪ R from hs)).trans (card_union_le L R)
    omega
  obtain ⟨he,hs⟩ := mem_filter.mp hz
  obtain ⟨hpair,hd⟩ := mem_filter.mp he
  obtain ⟨h1,h2⟩ := mem_product.mp hpair
  have hw1 : Disjoint (F.S z.1) W := by
    by_contra h
    exact hz' (mem_union.mpr (.inl (mem_filter.mpr ⟨hz,mem_filter.mpr ⟨h1,h⟩⟩)))
  have hw2 : Disjoint (F.S z.2) W := by
    by_contra h
    exact hz' (mem_union.mpr (.inr (mem_filter.mpr ⟨hz,mem_filter.mpr ⟨h2,h⟩⟩)))
  refine ⟨F.S z.1 ∪ F.S z.2, ?_, ?_, Finset.disjoint_union_left.mpr ⟨hw1,hw2⟩, ?_⟩
  · exact (card_union_le _ _).trans ((Nat.add_le_add (F.size _ h1) (F.size _ h2)).trans_eq
      (by omega))
  · intro x hx
    exact (mem_union.mp hx).elim (F.labels _ h1 x) (F.labels _ h2 x)
  · rw [sum_union hd, F.total _ h1, F.total _ h2]
    exact hs

/-- A second pigeonhole step supplies a dense symmetric set of displacements.
Each displaced center splits into two popular sums, to be realized separately. -/
private theorem symmetric_center (Q : Finset ℕ) (hN : 0 < N)
    (hq : N ≤ pop a * Q.card) (hu : ∀ q ∈ Q, q ≤ 2*N) :
    ∃ (C : ℕ) (P : Finset ℤ), C ≤ 4*N ∧ 2*N ≤ radius a * P.card ∧ 0 ∈ P ∧
      (∀ p ∈ P, -((2*N : ℕ) : ℤ) ≤ p ∧ p ≤ ((2*N : ℕ) : ℤ)) ∧
      (∀ p ∈ P, -p ∈ P) ∧
      ∀ p ∈ P, ∃ q ∈ Q, ∃ r ∈ Q, (q : ℤ) + r = (C : ℤ) + p := by
  let T (c : ℕ) := (Q ×ˢ Q).filter fun z => z.1 + z.2 = c
  have he : Q.card*Q.card = ∑ c ∈ range (4*N+1), (T c).card := by
    rw [← card_product]
    apply card_eq_sum_card_fiberwise (f := fun z : ℕ × ℕ => z.1+z.2)
    intro z hz
    obtain ⟨h1,h2⟩ := mem_product.mp hz
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.add_le_add (hu _ h1) (hu _ h2) |>.trans_eq
      (by omega)))
  obtain ⟨C,hC,hT⟩ : ∃ c ∈ range (4*N+1), 2*N ≤ radius a * (T c).card := by
    by_contra! hn
    have hl : radius a * (Q.card*Q.card) ≤ (4*N+1)*(2*N) := by
      rw [he, mul_sum]
      calc
        _ ≤ ∑ _ ∈ range (4*N+1), 2*N := sum_le_sum fun c hc => (hn c hc).le
        _ = _ := by rw [sum_const, smul_eq_mul, card_range]
    unfold radius at hl
    nlinarith only [hl, Nat.mul_le_mul hq hq, hN, Nat.mul_le_mul_left N hN]
  have ht : 0 < (T C).card := by
    by_contra! hz
    rw [show (T C).card = 0 by omega, mul_zero] at hT
    omega
  obtain ⟨u,hu'⟩ := card_pos.mp ht
  have memT (z : ℕ × ℕ) (hz : z ∈ T C) :
      z.1 ∈ Q ∧ z.2 ∈ Q ∧ z.1+z.2 = C := by
    obtain ⟨hp,he⟩ := mem_filter.mp hz
    exact ⟨(mem_product.mp hp).1,(mem_product.mp hp).2,he⟩
  obtain ⟨hu1,hu2,hue⟩ := memT u hu'
  let f (z : ℕ × ℕ) := (z.1 : ℤ) - u.1
  let P := (T C).image f ∪ (T C).image fun z => -f z
  have hcard : (T C).card ≤ P.card := by
    apply card_le_card_of_injOn f
    · exact fun z hz => mem_union.mpr (.inl (mem_image_of_mem f hz))
    · intro y hy z hz hyz
      have h1 := (memT y hy).2.2
      have h2 := (memT z hz).2.2
      unfold f at hyz
      exact Prod.ext (by omega) (by omega)
  have memP (p : ℤ) (hp : p ∈ P) : ∃ z ∈ T C, f z = p ∨ -f z = p := by
    rcases mem_union.mp hp with h | h
    · obtain ⟨z,hz,he⟩ := mem_image.mp h
      exact ⟨z,hz,.inl he⟩
    · obtain ⟨z,hz,he⟩ := mem_image.mp h
      exact ⟨z,hz,.inr he⟩
  refine ⟨C,P,Nat.lt_succ_iff.mp (mem_range.mp hC),
    hT.trans (Nat.mul_le_mul_left _ hcard), ?_, ?_, ?_, ?_⟩
  · exact mem_union.mpr (.inl (mem_image.mpr ⟨u,hu',sub_self _⟩))
  · intro p hp
    obtain ⟨z,hz,he⟩ := memP p hp
    have h1 := hu _ (memT z hz).1
    have h2 := hu _ hu1
    unfold f at he
    omega
  · intro p hp
    obtain ⟨z,hz,h | h⟩ := memP p hp
    · exact mem_union.mpr (.inr (mem_image.mpr ⟨z,hz,congrArg Neg.neg h⟩))
    · exact mem_union.mpr (.inl (mem_image.mpr ⟨z,hz,by omega⟩))
  · intro p hp
    obtain ⟨z,hz,he⟩ := memP p hp
    obtain ⟨hz1,hz2,hze⟩ := memT z hz
    unfold f at he
    rcases he with he | he
    · exact ⟨z.1,hz1,u.2,hu2,by omega⟩
    · exact ⟨u.1,hu1,z.2,hz2,by omega⟩

private theorem radius_mono {a b : ℕ} (hab : a ≤ b) : radius a ≤ radius b := by
  unfold radius pop
  gcongr

private theorem steps_mono {a b : ℕ} (hab : a ≤ b) : steps a ≤ steps b :=
  Nat.mul_le_mul_left _ (radius_mono hab)

private theorem allowed_weight (F : Family A h N) (ha : 1 ≤ a) (hN : 0 < N)
    (hw : ∀ x, thin h a * wt F x ≤ N)
    (U V : Finset ℕ) (hU : 100 * radius a * (∑ x ∈ U, wt F x) ≤ N)
    (hV : V.card ≤ (4*h+1)*(steps a+1)) :
    2*pop a * (∑ x ∈ U ∪ V, wt F x) < N := by
  have h1 : 100*pop a * (∑ x ∈ U, wt F x) ≤ N :=
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (radius_ge ha))).trans hU
  have h2 : 100*pop a * (∑ x ∈ V, wt F x) ≤ N := by
    apply Nat.le_of_mul_le_mul_left _ (thin_basic ha h).1
    calc
      _ = 100*pop a*(thin h a * (∑ x ∈ V, wt F x)) := by ring
      _ ≤ 100*pop a*(V.card*N) := Nat.mul_le_mul_left _ (weight_bound F hw V)
      _ = 100*pop a*V.card*N := by ring
      _ ≤ thin h a*N := Nat.mul_le_mul_right _ (by
        have he := Nat.mul_le_mul_left (100*pop a) hV
        rw [← mul_assoc] at he
        exact he.trans (thin_ge ha h))
  have he : (∑ x ∈ U ∪ V, wt F x) + (∑ x ∈ U ∩ V, wt F x) =
      (∑ x ∈ U, wt F x) + (∑ x ∈ V, wt F x) := Finset.sum_union_inter
  have h3 : (∑ x ∈ U ∪ V, wt F x) ≤ (∑ x ∈ U, wt F x) + (∑ x ∈ V, wt F x) := by omega
  nlinarith only [hN,h1,h2,Nat.mul_le_mul_left (pop a) h3]

/-- Realize the targets one at a time, excluding all labels used earlier. -/
private theorem extract_list (F : Family A h N) (ha : 1 ≤ a) (hN : 0 < N)
    (hw : ∀ x, thin h a * wt F x ≤ N)
    (U V : Finset ℕ) (hU : 100 * radius a * (∑ x ∈ U, wt F x) ≤ N)
    (hV : V.card ≤ steps a)
    (qs : List ℕ) (hq : ∀ q ∈ qs, q ∈ rich F a) (hlen : qs.length ≤ 2 * steps a) :
    ∃ S : Finset ℕ, S.card ≤ 2*h*qs.length ∧ (∀ x ∈ S, x ∈ A) ∧
      Disjoint S (U ∪ V) ∧ S.sum id = qs.sum := by
  induction qs with
  | nil => exact ⟨∅, by simp⟩
  | cons q qs ih =>
    rw [List.length_cons] at hlen
    obtain ⟨S,hs,hm,hd,he⟩ := ih (fun x hx => hq x (List.mem_cons_of_mem _ hx)) (by omega)
    have hsz : (V ∪ S).card ≤ (4*h+1)*(steps a+1) := by
      have h1 := card_union_le V S
      have h2 := Nat.mul_le_mul_left (2*h) (show qs.length ≤ 2*steps a by omega)
      nlinarith only [h1,h2,hs,hV,Nat.zero_le (4*h)]
    obtain ⟨T,ht,hm',hd',he'⟩ := realize_rich F (hq _ (List.mem_cons_self ..))
      (U ∪ (V ∪ S)) (allowed_weight F ha hN hw U (V ∪ S) hU hsz)
    rw [← Finset.union_assoc, Finset.disjoint_union_right] at hd'
    refine ⟨T ∪ S, ?_, ?_, Finset.disjoint_union_left.mpr ⟨hd'.1,hd⟩, ?_⟩
    · rw [List.length_cons, mul_add, mul_one, add_comm _ (2*h)]
      exact (card_union_le _ _).trans (Nat.add_le_add ht hs)
    · intro x hx
      exact (mem_union.mp hx).elim (hm' x) (hm x)
    · rw [sum_union hd'.2, he', he, List.sum_cons]

private theorem split_steps (Q : Finset ℕ) (C : ℕ) (ps : List ℤ)
    (hp : ∀ p ∈ ps, ∃ q ∈ Q, ∃ r ∈ Q, (q:ℤ) + r = (C:ℤ)+p) :
    ∃ qs : List ℕ, (∀ q ∈ qs, q ∈ Q) ∧ qs.length = 2*ps.length ∧
      (qs.sum : ℤ) = (ps.length:ℤ)*C + ps.sum := by
  induction ps with
  | nil => exact ⟨[], by simp⟩
  | cons p ps ih =>
    obtain ⟨q,hq,r,hr,he⟩ := hp p (List.mem_cons_self ..)
    obtain ⟨qs,hs,hl,hu⟩ := ih (fun x hx => hp x (List.mem_cons_of_mem _ hx))
    refine ⟨q::r::qs, ?_, ?_, ?_⟩
    · simp only [List.mem_cons]
      rintro x (rfl | rfl | hx)
      · exact hq
      · exact hr
      · exact hs x hx
    · simp only [List.length_cons]
      omega
    · simp only [List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
      nlinarith only [he,hu]

end Popular

/-- Two of any 4R translates of P by centers in [0,M] intersect. -/
private theorem walk_collision (R M : ℕ) (hR : 1 ≤ R) (hM : 4*R ≤ M)
    (P : Finset ℤ) (hp : M ≤ R*P.card)
    (hb : ∀ p ∈ P, -(M : ℤ) ≤ p ∧ p ≤ (M : ℤ))
    (c : ℕ → ℕ) (hc : ∀ i, i < 4*R → c i ≤ M) :
    ∃ i j : ℕ, i < j ∧ j < 4*R ∧
      ∃ p ∈ P, ∃ q ∈ P, (c i : ℤ) + p = (c j : ℤ) + q := by
  let S := (Finset.range (4*R)) ×ˢ P
  let T := Finset.Icc (-(M : ℤ)) (2*M)
  let f : ℕ × ℤ → ℤ := fun x => (c x.1 : ℤ) + x.2
  have hcard : T.card < S.card := by
    simp only [S, T, Int.card_Icc, Finset.card_product, Finset.card_range, mul_assoc]
    omega
  have hmap : Set.MapsTo f (↑S) (↑T) := by
    rintro ⟨i, p⟩ h
    obtain ⟨hi, hp'⟩ := Finset.mem_product.mp h
    have := hc i (Finset.mem_range.mp hi)
    obtain ⟨hlo, hhi⟩ := hb p hp'
    change (c i : ℤ) + p ∈ T
    exact Finset.mem_Icc.mpr (by omega)
  obtain ⟨⟨i,p⟩, hi, ⟨j,q⟩, hj, hne, heq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard hmap
  obtain ⟨hi', hp'⟩ := Finset.mem_product.mp hi
  obtain ⟨hj', hq'⟩ := Finset.mem_product.mp hj
  change (c i : ℤ) + p = (c j : ℤ) + q at heq
  rcases lt_trichotomy i j with h | h | h
  · exact ⟨i, j, h, Finset.mem_range.mp hj', p, hp', q, hq', heq⟩
  · subst j
    exact (hne (Prod.ext rfl (add_left_cancel heq))).elim
  · exact ⟨j, i, h, Finset.mem_range.mp hi', q, hq', p, hp', heq.symm⟩

/-- Sums reached with at most k steps of P. -/
private def walkReach (P : Finset ℤ) (k x : ℕ) : Prop :=
  ∃ ps : List ℤ, ps.length ≤ k ∧ ps.sum = (x : ℤ) ∧ ∀ p ∈ ps, p ∈ P

private theorem walk_mono {P : Finset ℤ} {k l x : ℕ} (h : k ≤ l)
    (hx : walkReach P k x) : walkReach P l x := by
  obtain ⟨ps, hlen, hsum, hmem⟩ := hx
  exact ⟨ps, hlen.trans h, hsum, hmem⟩

private theorem walk_extend {P : Finset ℤ} {k x y : ℕ} {p q : ℤ}
    (hs : ∀ p ∈ P, -p ∈ P) (hp : p ∈ P) (hq : q ∈ P)
    (he : (x : ℤ) + p = (y : ℤ) + q)
    (hx : walkReach P k x) : walkReach P (k+2) y := by
  obtain ⟨ps, hlen, hsum, hmem⟩ := hx
  refine ⟨p :: -q :: ps, ?_, ?_, ?_⟩
  · simp only [List.length_cons]
    omega
  · rw [List.sum_cons, List.sum_cons, hsum]
    omega
  · intro t ht
    simp only [List.mem_cons] at ht
    rcases ht with rfl | rfl | ht
    · exact hp
    · exact hs q hq
    · exact hmem t ht

/-- If the last multiple of d costs more than k steps, then the first multiple
that costs more than k steps can be reached using at most k+2 steps. -/
private theorem walk_layer {P : Finset ℤ} {k d m : ℕ} {p q : ℤ}
    (hs : ∀ p ∈ P, -p ∈ P) (hp : p ∈ P) (hq : q ∈ P)
    (hd : (d : ℤ) = p - q) (hn : ¬walkReach P k (d*m)) :
    ∃ x ≤ d*m, ¬walkReach P k x ∧ walkReach P (k+2) x := by
  classical
  have hex : ∃ j, ¬walkReach P k (d*j) := ⟨m, hn⟩
  let j := Nat.find hex
  have hsmall : j ≤ m := Nat.find_min' hex hn
  have hbad : ¬walkReach P k (d*j) := Nat.find_spec hex
  have hpos : 0 < j := by
    by_contra! h
    rw [show j = 0 by omega, mul_zero] at hbad
    exact hbad ⟨[], by simp⟩
  have hprev : walkReach P k (d*(j-1)) := by
    by_contra h
    have : j ≤ j-1 := Nat.find_min' hex h
    omega
  refine ⟨d*j, Nat.mul_le_mul_left d hsmall, hbad, walk_extend hs hp hq ?_ hprev⟩
  have he : d*j = d*(j-1) + d := by
    rw [← Nat.mul_succ, show (j-1).succ = j by omega]
  rw [he, Nat.cast_add]
  omega

/-- The translates at levels 4i+1 through 4i+2 must be disjoint. A collision
would reach the higher level using only two more steps from the lower one. -/
private theorem walk_short {R M : ℕ} (hR : 1 ≤ R) (hM : 4*R ≤ M)
    {P : Finset ℤ} (hp : M ≤ R*P.card)
    (hb : ∀ p ∈ P, -(M : ℤ) ≤ p ∧ p ≤ (M : ℤ))
    (hs : ∀ p ∈ P, -p ∈ P) {d m : ℕ} {p q : ℤ}
    (hp' : p ∈ P) (hq' : q ∈ P) (hd : (d : ℤ) = p - q) (hm : d*m ≤ M) :
    walkReach P (100*R) (d*m) := by
  classical
  by_contra hn
  have aux : ∀ i : ℕ, ∃ x ≤ M, i < 4*R →
      ¬walkReach P (4*i) x ∧ walkReach P (4*i+2) x := by
    intro i
    by_cases hi : i < 4*R
    · have hbad : ¬walkReach P (4*i) (d*m) :=
        fun h => hn (walk_mono (by omega) h)
      obtain ⟨x, hx, hx'⟩ := walk_layer hs hp' hq' hd hbad
      exact ⟨x, hx.trans hm, fun _ => hx'⟩
    · exact ⟨0, Nat.zero_le _, fun h => (hi h).elim⟩
  choose c hc hlevel using aux
  obtain ⟨i,j,hij,hj,u,hu,v,hv,he⟩ :=
    walk_collision R M hR hM P hp hb c (fun i _ => hc i)
  have hi := (hlevel i (hij.trans hj)).2
  exact (hlevel j hj).1 (walk_mono (by omega) (walk_extend hs hu hv he hi))

private theorem walk_bound (R M : ℕ) (hR : 1 ≤ R) (hM : 4*R ≤ M)
    (P : Finset ℤ) (hp : M ≤ R*P.card) (hz : 0 ∈ P)
    (hb : ∀ p ∈ P, -(M : ℤ) ≤ p ∧ p ≤ (M : ℤ))
    (hs : ∀ p ∈ P, -p ∈ P) :
    ∃ d : ℕ, 0 < d ∧ d ≤ 100*R ∧ ∀ z : ℕ, z ≤ M → d ∣ z →
      ∃ ps : List ℤ, ps.length = 100*R ∧ ps.sum = (z : ℤ) ∧ ∀ p ∈ ps, p ∈ P := by
  obtain ⟨i,j,hij,hj,p,hp',q,hq',he⟩ :=
    walk_collision R M hR hM P hp hb id (fun i hi => hi.le.trans hM)
  change (i : ℤ) + p = (j : ℤ) + q at he
  have hd : ((j-i : ℕ) : ℤ) = p - q := by omega
  refine ⟨j-i, by omega, by omega, ?_⟩
  rintro z hzm ⟨m, rfl⟩
  obtain ⟨ps, hlen, hsum, hmem⟩ := walk_short hR hM hp hb hs hp' hq' hd hzm
  refine ⟨ps ++ List.replicate (100*R - ps.length) 0, ?_, ?_, ?_⟩
  · rw [List.length_append, List.length_replicate]
    omega
  · simp [List.sum_append, List.sum_replicate, hsum]
  · intro t ht
    rcases List.mem_append.mp ht with h | h
    · exact hmem t h
    · rw [List.eq_of_mem_replicate h]
      exact hz

section Medium
open Finset

/-- Distinct integers below the cutoff which have an unrestricted short representation. -/
private noncomputable def medLevel (A : Set ℕ) (k N : ℕ) : Finset ℕ := by
  classical
  exact (range (N+1)).filter fun n => ∃ S : Multiset ℕ,
    (∀ x ∈ S, x ∈ A) ∧ S.card ≤ k ∧ S.sum = n

/-- Available terms at least a 1/m fraction of the cutoff. -/
private noncomputable def medPool (A : Set ℕ) (m N : ℕ) : Finset ℕ := by
  classical
  exact (range (N+1)).filter fun x => x ∈ A ∧ N ≤ m*x

private theorem medLevel_mem {A : Set ℕ} {n k N : ℕ} :
    n ∈ medLevel A k N ↔ n ≤ N ∧ ∃ S : Multiset ℕ,
      (∀ x ∈ S, x ∈ A) ∧ S.card ≤ k ∧ S.sum = n := by
  classical
  simp only [medLevel, mem_filter, mem_range, Nat.lt_succ_iff]

private theorem medPool_mem {A : Set ℕ} {x m N : ℕ} :
    x ∈ medPool A m N ↔ x ≤ N ∧ x ∈ A ∧ N ≤ m*x := by
  classical
  simp only [medPool, mem_filter, mem_range, Nat.lt_succ_iff]

private theorem med_sum_le (S : Multiset ℕ) (m N : ℕ)
    (h : ∀ x ∈ S, m*x < N) : m*S.sum ≤ S.card*N := by
  induction S using Multiset.induction_on with
  | empty => simp
  | cons x S ih =>
    have hx := h x (Multiset.mem_cons.mpr (Or.inl rfl))
    have hS := ih fun z hz => h z (Multiset.mem_cons.mpr (Or.inr hz))
    rw [Multiset.sum_cons, Multiset.card_cons, mul_add, add_mul, one_mul]
    omega

/-- If the large-label pool is small, the preceding level is still dense.
We count all pairs of a large term and a shorter sum, without selecting
representatives or requiring the pairs to have distinct sums. -/
private theorem med_descend {A : Set ℕ} {k N a m H : ℕ} (ha : 0 < a)
    (hm : m = 2*a*(k+1)) (hN : 4*a ≤ N)
    (hlev : N ≤ a*(medLevel A (k+1) N).card) (hfew : (medPool A m N).card ≤ H) :
    N ≤ (4*a*H)*(medLevel A k N).card := by
  let P := medPool A m N ×ˢ medLevel A k N
  let f : ℕ × ℕ → ℕ := fun p => p.1 + p.2
  have hsub : medLevel A (k+1) N ⊆ range (N/(2*a)+1) ∪ P.image f := by
    intro n hn
    obtain ⟨hnN, S, hA, hcard, hsum⟩ := medLevel_mem.mp hn
    by_cases hs : n ≤ N/(2*a)
    · exact mem_union.mpr (Or.inl (mem_range.mpr (by omega)))
    have hgt := (Nat.div_lt_iff_lt_mul (by omega : 0 < 2*a)).mp (lt_of_not_ge hs)
    have hex : ∃ x ∈ S, N ≤ m*x := by
      by_contra! h
      have hsum' := (med_sum_le S m N h).trans (Nat.mul_le_mul_right N hcard)
      rw [hsum, hm] at hsum'
      nlinarith only [hsum', Nat.mul_lt_mul_of_pos_left hgt (show 0 < k+1 by omega)]
    obtain ⟨x, hx, hbig⟩ := hex
    obtain ⟨T, rfl⟩ := Multiset.exists_cons_of_mem hx
    rw [Multiset.card_cons] at hcard
    rw [Multiset.sum_cons] at hsum
    refine mem_union.mpr (Or.inr (mem_image.mpr ⟨(x,T.sum), ?_, hsum⟩))
    exact mem_product.mpr ⟨medPool_mem.mpr ⟨by omega, hA x hx, hbig⟩,
      medLevel_mem.mpr ⟨by omega, T, fun z hz => hA z (Multiset.mem_cons.mpr (Or.inr hz)),
        by omega, rfl⟩⟩
  have hp : P.card ≤ H*(medLevel A k N).card := by
    unfold P
    rw [card_product]
    exact Nat.mul_le_mul_right _ hfew
  have hc := ((card_le_card hsub).trans (card_union_le _ _)).trans
    (Nat.add_le_add_left (card_image_le.trans hp) _)
  rw [card_range] at hc
  have hi := hlev.trans (Nat.mul_le_mul_left a hc)
  nlinarith only [hi, Nat.div_mul_le_self N (2*a), hN]

/-- For an arbitrary required supply H(m), at one of finitely many scales
there are at least H(m) distinct labels. Each unsuccessful step removes
one term, and the zero-term level has only the value zero. -/
private theorem med_abundance (H : ℕ → ℕ) (hH : ∀ m, 0 < H m)
    (k a : ℕ) (ha : 0 < a) :
    ∃ M : ℕ, ∀ A : Set ℕ, ∀ᶠ N : ℕ in atTop,
      N ≤ a*(medLevel A k N).card →
        ∃ m : ℕ, 0 < m ∧ m ≤ M ∧ H m ≤ (medPool A m N).card := by
  induction k generalizing a with
  | zero =>
    refine ⟨1, fun A => ?_⟩
    filter_upwards [eventually_ge_atTop (a+1)] with N hN
    intro hd
    have hsub : medLevel A 0 N ⊆ ({0} : Finset ℕ) := by
      intro n hn
      obtain ⟨_, S, _, hc, he⟩ := medLevel_mem.mp hn
      have hS : S = 0 := Multiset.card_eq_zero.mp (by omega)
      rw [hS, Multiset.sum_zero] at he
      exact mem_singleton.mpr he.symm
    have hcard := card_le_card hsub
    rw [card_singleton] at hcard
    have := Nat.mul_le_mul_left a hcard
    omega
  | succ k ih =>
    let m := 2*a*(k+1)
    have hm : 0 < m := by unfold m; positivity
    have hnew : 0 < 4*a*H m := mul_pos (by positivity) (hH m)
    obtain ⟨M, hM⟩ := ih (4*a*H m) hnew
    refine ⟨max m M, fun A => ?_⟩
    filter_upwards [hM A, eventually_ge_atTop (4*a)] with N hN hN'
    intro hd
    by_cases h : H m ≤ (medPool A m N).card
    · exact ⟨m, hm, le_max_left _ _, h⟩
    obtain ⟨j, hj, hj', hj''⟩ := hN (med_descend ha rfl hN' hd (le_of_not_ge h))
    exact ⟨j, hj, hj'.trans (le_max_right _ _), hj''⟩

/-- The total weight hypothesis rules out too many heavy labels. Choose
exactly J labels from the rest, so their combined weight is small. -/
private theorem med_light_subset {J h R N : ℕ} (hJ : 0 < J) (hN : 0 < N)
    (P : Finset ℕ) (hP : P ⊆ range (N+1)) (hcard : 200*h*R*J + J ≤ P.card)
    (w : ℕ → ℕ) (hw : (∑ x ∈ range (N+1), w x) ≤ 2*h*N) :
    ∃ U ⊆ P, U.card = J ∧ 100*R*(∑ x ∈ U, w x) ≤ N := by
  let light := fun x => 100*R*J*w x ≤ N
  let T := P.filter light
  let V := P.filter fun x => ¬light x
  have hV : V.card ≤ 200*h*R*J := by
    apply Nat.le_of_mul_le_mul_right _ hN
    calc
      V.card * N = ∑ _x ∈ V, N := by rw [sum_const, smul_eq_mul]
      _ ≤ ∑ x ∈ V, 100*R*J*w x := by
        apply sum_le_sum
        intro x hx
        exact le_of_not_ge (mem_filter.mp hx).2
      _ = 100*R*J*(∑ x ∈ V, w x) := (mul_sum _ _ _).symm
      _ ≤ 100*R*J*(2*h*N) := Nat.mul_le_mul_left _
        ((sum_le_sum_of_subset ((filter_subset _ _).trans hP)).trans hw)
      _ = 200*h*R*J*N := by ring
  have hsum : T.card + V.card = P.card := card_filter_add_card_filter_not light
  obtain ⟨U, hU, hsize⟩ := exists_subset_card_eq (show J ≤ T.card by omega)
  refine ⟨U, hU.trans (filter_subset _ _), hsize, ?_⟩
  apply Nat.le_of_mul_le_mul_left _ hJ
  calc
    J * (100*R*(∑ x ∈ U, w x)) = 100*R*J*(∑ x ∈ U, w x) := by ring
    _ = ∑ x ∈ U, 100*R*J*w x := mul_sum _ _ _
    _ ≤ ∑ _x ∈ U, N := sum_le_sum fun x hx => (mem_filter.mp (hU hx)).2
    _ = J*N := by rw [sum_const, smul_eq_mul, hsize]

/-- Discard terms while the remaining sum still suffices. The last step
changes the sum by at most N. -/
private theorem med_trim {N y : ℕ} (hy : 2*N ≤ y) (U : Finset ℕ)
    (hsmall : ∀ x ∈ U, x ≤ N) (hbig : y ≤ U.sum id + 2*N) :
    ∃ S ⊆ U, S.sum id + N ≤ y ∧ y ≤ S.sum id + 2*N := by
  induction U using Finset.induction_on with
  | empty =>
    exact ⟨∅, Subset.rfl, by rw [sum_empty]; omega, hbig⟩
  | @insert x U hx ih =>
    by_cases h : y ≤ U.sum id + 2*N
    · obtain ⟨S,hS,hlo,hhi⟩ := ih (fun a ha => hsmall a (mem_insert_of_mem ha)) h
      exact ⟨S, hS.trans (subset_insert _ _), hlo, hhi⟩
    · refine ⟨insert x U, Subset.rfl, ?_, hbig⟩
      have := hsmall x (mem_insert_self _ _)
      rw [sum_insert hx, id_eq]
      change x + U.sum id + N ≤ y
      omega

private theorem medium_terms (h K R : ℕ) (hh : 0 < h) (hK : 0 < K) (hR : 0 < R) :
    ∃ J : ℕ, ∀ A : Set ℕ, HasOrder A h → ∀ L : ℕ, ∀ᶠ N : ℕ in atTop,
      ∀ w : ℕ → ℕ, (∑ x ∈ Finset.range (N+1), w x) ≤ 2*h*N →
        ∀ y : ℕ, 2*N ≤ y → y ≤ 2*K*N →
          ∃ S : Finset ℕ, (∀ x ∈ S, x ∈ A ∧ L < x ∧ x ≤ N) ∧ S.card ≤ J ∧
            100*R*(∑ x ∈ S, w x) ≤ N ∧ S.sum id + N ≤ y ∧ y ≤ S.sum id + 2*N := by
  let H := fun m : ℕ => 200*h*R*(2*K*m) + 2*K*m + h*R
  have hH : ∀ m, 0 < H m := by intro m; unfold H; positivity
  obtain ⟨M,hM⟩ := med_abundance H hH h 2 (by decide)
  refine ⟨2*K*M, ?_⟩
  intro A hA L
  unfold HasOrder at hA
  obtain ⟨D,hD⟩ := eventually_atTop.mp hA
  filter_upwards [hM A, eventually_ge_atTop (2*D), eventually_ge_atTop (M*L+1)]
    with N hN hD' hL
  have hlev : N ≤ 2*(medLevel A h N).card := by
    have hsub : Icc D N ⊆ medLevel A h N := by
      intro n hn
      obtain ⟨hnD,hnN⟩ := mem_Icc.mp hn
      exact medLevel_mem.mpr ⟨hnN, hD n hnD⟩
    have hcard := card_le_card hsub
    rw [Nat.card_Icc] at hcard
    omega
  obtain ⟨m,hm,hmM,hpool⟩ := hN hlev
  intro w hw y hy hy'
  have hP : medPool A m N ⊆ range (N+1) := by
    intro x hx
    exact mem_range.mpr (Nat.lt_succ_of_le (medPool_mem.mp hx).1)
  have hcard : 200*h*R*(2*K*m) + 2*K*m ≤ (medPool A m N).card :=
    le_trans (Nat.le_add_right _ _) hpool
  obtain ⟨U,hU,hu,huw⟩ := med_light_subset (by positivity) (by omega)
    (medPool A m N) hP hcard w hw
  have he (x : ℕ) (hx : x ∈ U) : x ≤ N ∧ x ∈ A ∧ N ≤ m*x :=
    medPool_mem.mp (hU hx)
  have htot : 2*K*N ≤ U.sum id := by
    apply Nat.le_of_mul_le_mul_left _ hm
    calc
      m*(2*K*N) = U.card*N := by rw [hu]; ring
      _ = ∑ _x ∈ U, N := by rw [sum_const, smul_eq_mul]
      _ ≤ ∑ x ∈ U, m*x := sum_le_sum fun x hx => (he x hx).2.2
      _ = m*U.sum id := by rw [← mul_sum]; rfl
  obtain ⟨S,hS,hlo,hhi⟩ := med_trim hy U (fun x hx => (he x hx).1) (by omega)
  refine ⟨S, ?_, ?_, ?_, hlo, hhi⟩
  · intro x hx
    obtain ⟨hxN,hxA,hxM⟩ := he x (hS hx)
    refine ⟨hxA, ?_, hxN⟩
    by_contra! hxl
    have := Nat.mul_le_mul hmM hxl
    omega
  · exact (card_le_card hS).trans (hu.le.trans (Nat.mul_le_mul_left _ hmM))
  · exact (Nat.mul_le_mul_left _ (sum_le_sum_of_subset hS)).trans huw

end Medium

section Residues
open Finset
variable {A : Set ℕ}

/-- The finite residue obstruction to restricted representations. -/
private def Residues (A : Set ℕ) : Prop :=
  ∀ d : ℕ, 0 < d → ∀ r : ℕ, ∃ S : Finset ℕ, (∀ x ∈ S, x ∈ A) ∧ S.sum id ≡ r [MOD d]

private theorem residues_of_deletions
    (h : ∀ F : Set ℕ, F.Finite → ∃ k, HasOrder (A \ F) k) : Residues A := by
  classical
  intro d hd r
  let C (b : ℕ) := {x ∈ A | x%d = b}
  let I := {b : ℕ | b < d ∧ (C b).Finite}
  let F := ⋃ b ∈ I, C b
  have hI : I.Finite := (Set.finite_Iio d).subset fun _ hb => hb.1
  have hF : F.Finite := hI.biUnion fun _ hb => hb.2
  have hm (x : ℕ) (hx : x ∈ A \ F) : (C (x%d)).Infinite := by
    intro hfin
    exact hx.2 (Set.mem_iUnion.mpr ⟨x%d,Set.mem_iUnion.mpr
      ⟨⟨Nat.mod_lt _ hd,hfin⟩, hx.1,rfl⟩⟩)
  have lift (U : Multiset ℕ) (hu : ∀ x ∈ U, x ∈ A \ F) :
      ∃ S : Finset ℕ, (∀ x ∈ S, x ∈ A) ∧ S.sum id ≡ U.sum [MOD d] := by
    induction U using Multiset.induction_on with
    | empty => exact ⟨∅, by simp [Nat.ModEq]⟩
    | cons x U ih =>
      obtain ⟨S,hS,he⟩ := ih (fun y hy => hu y (Multiset.mem_cons_of_mem hy))
      obtain ⟨y,hy,hy'⟩ := (hm x (hu x (Multiset.mem_cons_self ..))).exists_notMem_finset S
      refine ⟨insert y S, ?_, ?_⟩
      · intro z hz
        rcases mem_insert.mp hz with rfl | hz
        · exact hy.1
        · exact hS z hz
      · rw [sum_insert hy', Multiset.sum_cons]
        exact (show y ≡ x [MOD d] from hy.2).add he
  obtain ⟨k,hk⟩ := h F hF
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp hk
  obtain ⟨U,hu,_,he⟩ := hN (r+d*N)
    ((Nat.le_mul_of_pos_left N hd).trans (Nat.le_add_left _ _))
  obtain ⟨S,hS,hs⟩ := lift U hu
  rw [he] at hs
  exact ⟨S,hS,hs.trans (show r+d*N ≡ r [MOD d] from Nat.add_mul_mod_self_left r d N)⟩

/-- A shortest residue representation has distinct prefix residues. -/
private theorem short_residue (h : Residues A) (d : ℕ) (hd : 0 < d) (r : ℕ) :
    ∃ S : Finset ℕ, (∀ x ∈ S, x ∈ A) ∧ S.card ≤ d ∧ S.sum id ≡ r [MOD d] := by
  classical
  let p (m : ℕ) := ∃ S : Finset ℕ, (∀ x ∈ S, x ∈ A) ∧ S.sum id ≡ r [MOD d] ∧ S.card = m
  have hp : ∃ m, p m := by
    obtain ⟨S,hs,he⟩ := h d hd r
    exact ⟨S.card,S,hs,he,rfl⟩
  obtain ⟨S,hs,he,hc⟩ := Nat.find_spec hp
  let P (x : ℕ) := S.filter (· ≤ x)
  have aux (x y : ℕ) (hy : y ∈ S) (hxy : x < y)
      (heq : (P x).sum id ≡ (P y).sum id [MOD d]) : False := by
    let V := P y \ P x
    have hsub : P x ⊆ P y := by
      intro z hz
      obtain ⟨hz',hz''⟩ := mem_filter.mp hz
      exact mem_filter.mpr ⟨hz', hz''.trans hxy.le⟩
    have hsv : V ⊆ S := fun z hz => (mem_filter.mp (mem_sdiff.mp hz).1).1
    have hyv : y ∈ V :=
      mem_sdiff.mpr ⟨mem_filter.mpr ⟨hy,le_rfl⟩,fun hf => hxy.not_ge (mem_filter.mp hf).2⟩
    have hv0 : V.sum id ≡ 0 [MOD d] := by
      apply Nat.ModEq.add_right_cancel' ((P x).sum id)
      unfold V
      rw [sum_sdiff hsub, zero_add]
      exact heq.symm
    have hm : (S \ V).sum id ≡ r [MOD d] := by
      have h' := Nat.ModEq.refl ((S \ V).sum id) |>.add hv0
      rw [sum_sdiff hsv, add_zero] at h'
      exact h'.symm.trans he
    have hc' : (S \ V).card < Nat.find hp := by
      rw [← hc]
      exact card_lt_card ⟨sdiff_subset, fun h' => (mem_sdiff.mp (h' hy)).2 hyv⟩
    exact Nat.find_min hp hc' ⟨S \ V, fun z hz => hs z (mem_sdiff.mp hz).1,hm,rfl⟩
  refine ⟨S,hs,?_,he⟩
  rw [← card_range d]
  apply card_le_card_of_injOn (fun x => (P x).sum id % d)
  · exact fun _ _ => mem_range.mpr (Nat.mod_lt _ hd)
  · intro x hx y hy hxy
    rcases lt_trichotomy x y with hlt | hlt | hlt
    · exact (aux x y hy hlt hxy).elim
    · exact hlt
    · exact (aux y x hx hlt hxy.symm).elim

private theorem residue_window (h : Residues A) (D : ℕ) :
    ∃ L : ℕ, ∀ d : ℕ, 0 < d → d ≤ D → ∀ y : ℕ, ∃ S : Finset ℕ,
      (∀ x ∈ S, x ∈ A) ∧ S.card ≤ d ∧ S.sum id ≤ L ∧ S.sum id ≡ y [MOD d] := by
  classical
  choose! f hf using short_residue h
  let I := range (D+1) ×ˢ range D
  let L := I.sup fun z => (f z.1 z.2).sum id
  refine ⟨L,?_⟩
  intro d hd hd' y
  have h1 := Nat.mod_lt y hd
  have hm : (d,y%d) ∈ I := mem_product.mpr
    ⟨mem_range.mpr (by omega),mem_range.mpr (by omega)⟩
  obtain ⟨h2,h3,h4⟩ := hf d hd (y%d)
  exact ⟨f d (y%d),h2,h3,Finset.le_sup (f := fun z => (f z.1 z.2).sum id) hm,
    h4.trans (Nat.mod_modEq _ _)⟩

end Residues

section Assembly
open Finset

/-- At one scale N, use moderately large labels to approach the target, a
fixed bounded set for its residue, then the short walk of popular increments. -/
private theorem assemble_at {A : Set ℕ} {N L K J h B n a : ℕ} (F : Family A h N)
    (ha : 1 ≤ a) (haL : a ≤ L) (hb : N ≤ a*F.B.card)
    (hw : ∀ x, thin h a * wt F x ≤ N)
    (hN : 4*radius L ≤ N) (hB : B ≤ N) (hK : 4*steps L+2 ≤ K)
    (hlo : K*N ≤ n) (hhi : n ≤ 2*K*N)
    (hres : ∀ d : ℕ, 0 < d → d ≤ steps L → ∀ y : ℕ, ∃ S : Finset ℕ,
      (∀ x ∈ S, x ∈ A) ∧ S.card ≤ d ∧ S.sum id ≤ B ∧ S.sum id ≡ y [MOD d])
    (hmed : ∀ w : ℕ → ℕ, (∑ x ∈ range (N+1), w x) ≤ 2*h*N →
        ∀ y : ℕ, 2*N ≤ y → y ≤ 2*K*N →
          ∃ S : Finset ℕ, (∀ x ∈ S, x ∈ A ∧ B < x ∧ x ≤ N) ∧ S.card ≤ J ∧
            100*radius L*(∑ x ∈ S, w x) ≤ N ∧ S.sum id + N ≤ y ∧ y ≤ S.sum id + 2*N) :
    ∃ S : Finset ℕ, (∀ x ∈ S, x ∈ A) ∧
      S.card ≤ J+(4*h+1)*steps L ∧ S.sum id = n := by
  have hr := radius_mono haL
  have hr0 := ha.trans ((pop_ge ha).trans (radius_ge ha))
  have hN0 : 0 < N := by omega
  have hR := many_rich F ha hN0 hb hw
  have hsmall (q : ℕ) (hq : q ∈ rich F a) : q ≤ 2*N :=
    Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp hq).1)
  obtain ⟨C,P,hC,hp,hz,hp',hsym,hq⟩ := symmetric_center _ hN0 hR hsmall
  obtain ⟨d,hd,hd',hwalk⟩ := walk_bound (radius a) (2*N) hr0 (by omega) P hp hz hp' hsym
  have hstep : d ≤ steps a := hd'
  have hstep' := steps_mono haL
  have hc : steps a*C + 2*N ≤ n := by
    nlinarith only [Nat.mul_le_mul hstep' hC, Nat.mul_le_mul_right N hK, hlo]
  let y := n - steps a*C
  obtain ⟨U,hu,hus,hu',hu1,hu2⟩ := hmed (wt F) (count_total F hN0) y (by omega) (by omega)
  let w := y-U.sum id
  have hw1 : N ≤ w := by omega
  have hw2 : w ≤ 2*N := by omega
  obtain ⟨V,hv,hvs,hv',hvr⟩ := hres d hd (hstep.trans hstep') w
  have huv : Disjoint U V := by
    apply Finset.disjoint_left.mpr
    intro x hx hx'
    have h1 := (hu x hx).2.1
    have h2 : x ≤ V.sum id := single_le_sum (f := id) (fun _ _ => Nat.zero_le _) hx'
    omega
  let z := w-V.sum id
  have hdv : d ∣ z := (Nat.modEq_iff_dvd' (show V.sum id ≤ w by omega)).mp hvr
  obtain ⟨ps,hpl,hpsum,hpm⟩ := hwalk z (by omega) hdv
  obtain ⟨qs,hqm,hql,hqsum⟩ := split_steps (rich F a) C ps (fun p hm => hq p (hpm p hm))
  change ps.length = steps a at hpl
  rw [hpl] at hql hqsum
  rw [hpsum] at hqsum
  have hsum : qs.sum = steps a*C + z := by exact_mod_cast hqsum
  have hlow : 100*radius a*(∑ x ∈ U, wt F x) ≤ N :=
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hr)).trans hu'
  obtain ⟨W,hws,hwA,hwd,hwe⟩ := extract_list F ha hN0 hw U V hlow (hvs.trans hstep) qs hqm hql.le
  refine ⟨W ∪ (U ∪ V), ?_, ?_, ?_⟩
  · intro x hx
    rcases mem_union.mp hx with hx | hx
    · exact hwA x hx
    · exact (mem_union.mp hx).elim (fun hu' => (hu _ hu').1) (hv x)
  · rw [hql] at hws
    have hcard := (card_union_le W (U ∪ V)).trans
      (Nat.add_le_add hws ((card_union_le U V).trans (Nat.add_le_add hus (hvs.trans hstep))))
    nlinarith only [hcard, hstep', Nat.mul_le_mul_left h hstep']
  · rw [sum_union hwd, sum_union huv, hwe, hsum]
    change steps a*C + z + (U.sum id + V.sum id) = n
    omega

private theorem restricted_bound_pos (h : ℕ) (hh : 0 < h) :
    ∃ t : ℕ, ∀ A : Set ℕ, HasOrder A h → Residues A → HasRestrictedOrder A t := by
  obtain ⟨L,hL,hdiff⟩ := diffuse_for h hh
  have hr := hL.trans ((pop_ge hL).trans (radius_ge hL))
  let K := 4*steps L+2
  have hK : 0 < K := by omega
  obtain ⟨J,hmed⟩ := medium_terms h K (radius L) hh hK hr
  refine ⟨J+(4*h+1)*steps L, ?_⟩
  intro A hA hrA
  obtain ⟨B,hres⟩ := residue_window hrA (steps L)
  obtain ⟨N₀,h₀⟩ := Filter.eventually_atTop.mp ((hdiff A hA).and (hmed A hA B))
  apply Filter.eventually_atTop.mpr
  refine ⟨(N₀+B+4*radius L+1)*K, ?_⟩
  intro n hn
  let N := n/K
  have hl : N₀+B+4*radius L+1 ≤ N := (Nat.le_div_iff_mul_le hK).mpr hn
  obtain ⟨⟨F,a,ha,hal,hb,hw⟩,hm⟩ := h₀ N (by omega)
  have hlo : K*N ≤ n := Nat.mul_div_le _ _
  have hhi : n ≤ 2*K*N := by
    have hd : n%K + K*N = n := Nat.mod_add_div _ _
    have hm := Nat.mod_lt n hK
    have hkn : K ≤ K*N := Nat.le_mul_of_pos_right _ (by omega)
    nlinarith only [hd,hm,hkn]
  exact assemble_at (B := B) (K := K) (J := J) F ha hal hb hw (by omega) (by omega) le_rfl hlo hhi hres hm

private theorem uniform_restricted_bound :
    ∃ f : ℕ → ℕ, ∀ (A : Set ℕ) (h : ℕ), HasOrder A h → Residues A → HasRestrictedOrder A (f h) := by
  choose f hf using fun h : ℕ => restricted_bound_pos (h+1) (Nat.succ_pos _)
  refine ⟨f, ?_⟩
  intro A h ha hr
  apply hf h A _ hr
  filter_upwards [ha] with n hn
  obtain ⟨S,hs,hc,he⟩ := hn
  exact ⟨S,hs,by omega,he⟩

private theorem restricted_from_deletions (A : Set ℕ)
    (h : ∀ F : Set ℕ, F.Finite → ∃ k, HasOrder (A \ F) k) :
    ∃ t, HasRestrictedOrder A t := by
  obtain ⟨k,hk⟩ := h ∅ Set.finite_empty
  rw [Set.sdiff_empty] at hk
  obtain ⟨f,hf⟩ := uniform_restricted_bound
  exact ⟨f k,hf A k hk (residues_of_deletions h)⟩

private theorem restricted_from_same_order (A : Set ℕ)
    (h : ∃ k : ℕ, ∀ F : Set ℕ, F.Finite → basisOrder (A \ F) = (k : ℕ∞)) :
    ∃ t, HasRestrictedOrder A t := by
  obtain ⟨k,hk⟩ := h
  apply restricted_from_deletions A
  intro F hF
  by_contra! hn
  have ht : basisOrder (A \ F) = ⊤ := by simp [basisOrder, hn]
  rw [hk F hF] at ht
  exact ENat.natCast_ne_top k ht

end Assembly

theorem solution : ∀ A : Set ℕ,
      (∃ h : ℕ, ∀ F : Set ℕ, F.Finite → basisOrder (A \ F) = (h : ℕ∞)) →
      ∃ t, HasRestrictedOrder A t := by
  exact restricted_from_same_order

end OpenProblemsAttempt
