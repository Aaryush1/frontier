import FormalConjectures.ErdosProblems.«75»

/-!
# Erdős 75 via Specker triples

Use the Specker graph on increasing triples of countable ordinals.
The near-linear independence bound was pointed out by Przemek Chojecki
in the discussion of https://www.erdosproblems.com/75. See also
https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos75.erdos_75.lean
for an earlier Lean proof. Here a vertex receives a binary scale from the
rank of its first and last coordinates, counting only first coordinates
of the finite sample. At the same scale a single bit distinguishes any
two adjacent vertices. This gives at most 2(1 + floor(log₂ n)) colors.
-/

namespace OpenProblemsAttempt
noncomputable section
open Cardinal Filter Finset Classical

abbrev Index := (ℵ_ 1 : Cardinal.{0}).ord.ToType

structure Vertex (α : Type) [LinearOrder α] where
  a : α
  b : α
  c : α
  ab : a < b
  bc : b < c

variable {α : Type} [LinearOrder α]

def Crosses (x y : Vertex α) : Prop :=
  x.b < y.a ∧ y.a < x.c ∧ x.c < y.b

def specker (α : Type) [LinearOrder α] : SimpleGraph (Vertex α) where
  Adj x y := Crosses x y ∨ Crosses y x
  symm := by constructor; intro x y h; exact Or.symm h
  loopless := by
    constructor
    intro x hx
    rcases hx with h|h <;> exact x.ab.not_ge h.1.le

/-- Every countable coloring of the first uncountable ordinal
has an unbounded color class. -/
theorem specker_fibre (f : Index → ℕ) :
    ∃ k, ∀ x, ∃ y, x < y ∧ f y = k := by
  have hI : #Index = ℵ_ 1 := mk_ord_toType _
  have hω : ℵ₀ < #Index := by rw [hI]; exact aleph0_lt_aleph_one
  by_contra! hn
  choose x hx using hn
  have hcov : (Set.univ : Set Index) ⊆ ⋃ k, Set.Iic (x k) := by
    intro y _
    exact Set.mem_iUnion.mpr ⟨f y, le_of_not_gt (fun h => hx (f y) y h rfl)⟩
  have hcnt (k : ℕ) : (Set.Iic (x k)).Countable := by
    apply le_aleph0_iff_set_countable.mp
    apply lt_aleph_one_iff.mp
    exact (mk_Iic_lt (x k) (by rw [hI]; exact (Ordinal.type_toType _).symm) hω.le).trans_eq hI
  exact hω.not_ge (mk_le_aleph0_iff.mpr <| Set.countable_univ_iff.mp
    ((Set.countable_iUnion hcnt).mono hcov))

/-- Select successive coordinates in the order a,b,d,c,e,t using
cofinal occurrences of one color at each of the three levels. -/
theorem specker_no_coloring (C : (specker Index).Coloring ℕ) : False := by
  let f : Index → Index → Index → ℕ := fun a b c =>
    if h : a < b ∧ b < c then C ⟨a,b,c,h.1,h.2⟩ else 0
  choose g hg using fun a b => specker_fibre (f a b)
  choose k hk using fun a => specker_fibre (g a)
  obtain ⟨n,hn⟩ := specker_fibre k
  have hI : Nonempty Index := by
    apply mk_ne_zero_iff.mp
    rw [show #Index = ℵ_ 1 from mk_ord_toType _]
    exact (aleph0_pos.trans aleph0_lt_aleph_one).ne'
  obtain ⟨a,_,ha⟩ := hn (Classical.choice hI)
  obtain ⟨b,hab,hb⟩ := hk a a
  obtain ⟨d,hbd,hd⟩ := hn b
  obtain ⟨c,hdc,hc⟩ := hg a b d
  obtain ⟨e,hce,he⟩ := hk d c
  obtain ⟨t,het,ht⟩ := hg d e e
  have hbc := hbd.trans hdc
  have hde := hdc.trans hce
  have hadj : (specker Index).Adj ⟨a,b,c,hab,hbc⟩ ⟨d,e,t,hde,het⟩ :=
    Or.inl ⟨hbd,hdc,hce⟩
  apply C.valid hadj
  simpa [f,hab,hbc,hde,het] using
    (hc.trans (hb.trans ha)).trans (ht.trans (he.trans hd)).symm

theorem specker_card : (specker Index).chromaticCardinal = ℵ_ 1 ∧ #(Vertex Index) = ℵ_ 1 := by
  have hI : #Index = ℵ_ 1 := mk_ord_toType _
  have hV : #(Vertex Index) ≤ ℵ_ 1 := by
    let i : Vertex Index → Index × Index × Index := fun v => (v.a,v.b,v.c)
    have hi : Function.Injective i := by
      rintro ⟨a,b,c,hab,hbc⟩ ⟨d,e,t,hde,het⟩ h
      simp only [i, Prod.mk.injEq] at h
      obtain ⟨rfl,rfl,rfl⟩ := h
      rfl
    refine (mk_le_of_injective hi).trans ?_
    rw [mk_prod,mk_prod,lift_id,lift_id,hI, mul_eq_self aleph0_lt_aleph_one.le,
      mul_eq_self aleph0_lt_aleph_one.le]
  let S := {κ : Cardinal | ∃ (C : Type) (_ : #C = κ), Nonempty ((specker Index).Coloring C)}
  have hmem : #(Vertex Index) ∈ S := ⟨_,rfl,⟨(specker Index).selfColoring⟩⟩
  have hle : (specker Index).chromaticCardinal ≤ #(Vertex Index) := csInf_le' hmem
  have hge : ℵ_ 1 ≤ (specker Index).chromaticCardinal := by
    apply le_csInf (show S.Nonempty from ⟨_,hmem⟩)
    rintro κ ⟨D,rfl,⟨C⟩⟩
    by_contra! hlt
    have hD : #D ≤ #ℕ := by rw [mk_nat];exact lt_aleph_one_iff.mp hlt
    obtain ⟨e⟩ := (Cardinal.le_def _ _).mp hD
    exact specker_no_coloring ((specker Index).recolorOfEmbedding e C)
  exact ⟨le_antisymm (hle.trans hV) hge,le_antisymm hV (hge.trans hle)⟩

/-- Distinct ranks in a common dyadic block split at one of its binary places. -/
lemma specker_split {u v k : ℕ} (hu : u < v) (hv : u / 2^k = v / 2^k) :
    ∃ i < k, u / 2^i < v / 2^i ∧ u / 2^i / 2 = v / 2^i / 2 := by
  induction k with
  | zero => simp at hv; omega
  | succ k ih =>
    rcases (Nat.div_le_div_right hu.le : u / 2^k ≤ v / 2^k).eq_or_lt with he|hl
    · obtain ⟨i, hi, hi'⟩ := ih he
      exact ⟨i, Nat.lt_succ_of_lt hi, hi'⟩
    · exact ⟨k, Nat.lt_succ_self _, hl, by
        rwa [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, ← pow_succ]⟩

/-- If crossing intervals split at the same scale, their middle ranks must
lie on opposite sides of the split. -/
lemma specker_side {r : α → ℕ} (hr : Monotone r) {x y : Vertex α} (h : Crosses x y)
    (hx : r x.a < r x.c ∧ r x.a / 2 = r x.c / 2)
    (hy : r y.a < r y.c ∧ r y.a / 2 = r y.c / 2) :
    r x.b = r x.a ∧ r y.b ≠ r y.a := by
  have h1 := hr x.ab.le
  have h2 := hr h.1.le
  have h3 := hr h.2.1.le
  have h4 := hr h.2.2.le
  omega

/-- The finite Specker graph admits at most two colours per dyadic scale.
Use the ranks of the first coordinates alone, counting multiplicities. -/
theorem specker_indep (S : Finset (Vertex α)) (k : ℕ) (hk : S.card < 2^k) :
    ∃ I : Finset (Vertex α), I ⊆ S ∧ (specker α).IsIndepSet (I : Set (Vertex α)) ∧
      S.card ≤ 2*k*I.card := by
  classical
  let r (t : α) := (S.filter fun x => x.a < t).card
  have hr : Monotone r := by
    intro x y h
    exact card_le_card (monotone_filter_right S (fun _ _ h' => lt_of_lt_of_le h' h))
  have hs (x : Vertex α) (hx : x ∈ S) : r x.a < r x.c := by
    apply card_lt_card
    refine ⟨monotone_filter_right S (fun _ _ h => lt_trans h (x.ab.trans x.bc)), ?_⟩
    intro h
    exact lt_irrefl x.a (mem_filter.mp (h (mem_filter.mpr ⟨hx, x.ab.trans x.bc⟩))).2
  have he (t : α) : r t / 2^k = 0 :=
    Nat.div_eq_of_lt ((card_filter_le S _).trans_lt hk)
  choose! i hi hs' he' using fun x hx => specker_split (hs x hx) ((he x.a).trans (he x.c).symm)
  let col (x : Vertex α) := (decide (r x.b / 2^(i x) = r x.a / 2^(i x)), i x)
  have hprop (x y : Vertex α) (hx : x ∈ S) (hy : y ∈ S) (h : Crosses x y) : col x ≠ col y := by
    intro hc
    have hij : i x = i y := congrArg Prod.snd hc
    have hxy := hs' x hx
    have hx' := he' x hx
    rw [hij] at hxy hx'
    have hm : Monotone (fun t => r t / 2^(i y)) :=
      fun _ _ hab => Nat.div_le_div_right (hr hab)
    obtain ⟨h1,h2⟩ := specker_side hm h ⟨hxy,hx'⟩ ⟨hs' y hy,he' y hy⟩
    simp [col, hij, h1, h2] at hc
  by_cases hS : S.Nonempty
  · let C := (univ : Finset Bool) ×ˢ range k
    have hc (x : Vertex α) (hx : x ∈ S) : col x ∈ C :=
      mem_product.mpr ⟨mem_univ _, mem_range.mpr (hi x hx)⟩
    have hn : C.Nonempty := ⟨_,hc hS.choose hS.choose_spec⟩
    let F (c : Bool × ℕ) := S.filter fun x => col x = c
    obtain ⟨c,_,hmax⟩ := exists_max_image C (fun c => (F c).card) hn
    refine ⟨F c, filter_subset _ _, ?_, ?_⟩
    · intro x hx y hy _ h
      obtain ⟨hx',h1⟩ := mem_filter.mp hx
      obtain ⟨hy',h2⟩ := mem_filter.mp hy
      rcases h with h|h
      · exact hprop x y hx' hy' h (h1.trans h2.symm)
      · exact hprop y x hy' hx' h (h2.trans h1.symm)
    · calc
        S.card = ∑ j ∈ C, (F j).card := by
          unfold F
          rw [sum_card_fiberwise_eq_card_filter, filter_true_of_mem hc]
        _ ≤ ∑ _ ∈ C, (F c).card := sum_le_sum hmax
        _ = 2*k*(F c).card := by simp [C]
  · have hnil : S = ∅ := not_nonempty_iff_eq_empty.mp hS
    exact ⟨∅, empty_subset _, by simp [SimpleGraph.isIndepSet_iff], by simp [hnil]⟩


/-- The loss of two colours per binary digit is eventually smaller than any
positive power of the size. -/
theorem specker_eventually (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ (n : ℕ) in Filter.atTop, ∃ k : ℕ, n < 2^k ∧
      ∀ m : ℕ, n ≤ 2*k*m → (m : ℝ) > (n : ℝ) ^ (1 - ε) := by
  have hb : 1 < (2 : ℝ)^ε := Real.one_lt_rpow one_lt_two hε
  obtain ⟨K,hK⟩ := eventually_atTop.1
    ((tendsto_pow_const_div_const_pow_of_one_lt 1 hb).eventually
      (gt_mem_nhds (show (0 : ℝ) < 1/4 by norm_num)))
  filter_upwards [eventually_ge_atTop (2^K), eventually_ge_atTop 2] with n hn hn2
  let j := Nat.log 2 n
  have hn0 : 0 < n := by omega
  have hj : (1 : ℝ) ≤ j := by
    exact_mod_cast (Nat.log_pos one_lt_two hn2 : 1 ≤ j)
  have hsmall : (j : ℝ)^1 / ((2 : ℝ)^ε)^j < 1/4 :=
    hK j (Nat.le_log_of_pow_le one_lt_two hn)
  rw [pow_one, div_lt_iff₀ (by positivity)] at hsmall
  have hlt : 2*((j : ℝ)+1) < (n : ℝ)^ε := by
    calc
      2*((j : ℝ)+1) < ((2 : ℝ)^ε)^j := by linarith
      _ = ((2 : ℝ)^j)^ε := by
        rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2),mul_comm,
          Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2)]
      _ ≤ (n : ℝ)^ε := Real.rpow_le_rpow (by positivity)
        (by exact_mod_cast (Nat.pow_log_le_self 2 hn0.ne')) hε.le
  refine ⟨j+1,Nat.lt_pow_succ_log_self one_lt_two n,?_⟩
  intro m hm
  have hm0 : 0 < m := Nat.pos_of_ne_zero fun he => by
    rw [he,mul_zero] at hm
    omega
  have hn' : 0 < (n : ℝ) := by positivity
  rw [Real.rpow_sub hn',Real.rpow_one,gt_iff_lt,div_lt_iff₀ (by positivity),mul_comm]
  exact lt_of_le_of_lt (by exact_mod_cast hm) (mul_lt_mul_of_pos_right hlt (by positivity))


end
end OpenProblemsAttempt


open Erdos75
open Cardinal

namespace OpenProblemsAttempt

theorem solution : ∃ (V : Type) (G : SimpleGraph V),
      G.chromaticCardinal = ℵ_ 1 ∧
      #V = ℵ_ 1 ∧
      ∀ ε > (0 : ℝ),
        ∀ᶠ (n : ℕ) in Filter.atTop, ∀ (H : G.Subgraph),
            H.verts.ncard = n →
            ∃ (I : Finset V),
              (I : Set V) ⊆ H.verts ∧
              G.IsIndepSet (I : Set V) ∧
              (I.card : ℝ) > (n : ℝ) ^ (1 - ε) := by
  refine ⟨Vertex Index,specker Index,specker_card.1,specker_card.2,?_⟩
  intro ε hε
  filter_upwards [specker_eventually ε hε, Filter.eventually_gt_atTop 0] with n hn hn'
  intro H hcard
  obtain ⟨k,hk,hk'⟩ := hn
  have hfin := Set.finite_of_ncard_pos (show 0 < H.verts.ncard by rwa [hcard])
  rw [Set.ncard_eq_toFinset_card _ hfin] at hcard
  obtain ⟨I,hI,hind,hsize⟩ := specker_indep hfin.toFinset k (hcard.trans_lt hk)
  refine ⟨I,fun x hx => hfin.mem_toFinset.mp (hI hx),hind,hk' I.card ?_⟩
  exact hcard.ge.trans hsize

end OpenProblemsAttempt
