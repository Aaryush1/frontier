import FormalConjectures.Paper.ApproximatelyStableMatching

/-!
# A counting proof for approximate roommates on odd markets

The disproof and matching exchanges are due to prior work. See Y. Chen
(https://doi.org/10.5281/zenodo.24593321) and s66lem
(https://github.com/s66lem/conjectures/blob/main/results/fanelli-moscardelli/PROOF.md).
Here we count directed pairs outside two-step neighborhoods, without
classifying the components of a randomly matchable graph.
-/

namespace OpenProblemsAttempt
open Roommates Finset
noncomputable section
open Classical

open Function

abbrev V (m : ℕ) := Fin (2*m+1)
abbrev Profile (m : ℕ) := CompleteProfile (2*m+1)

section Matchings
variable {α : Type} [DecidableEq α]
variable {G : α → α → Prop} {M : α → α} {a b : α}

def Free [Fintype α] (M : α → α) := univ.filter fun x => M x = x

@[simp] lemma mem_free [Fintype α] {i : α} : i ∈ Free M ↔ M i = i := by simp [Free]

def Pair (M : α → α) (a b : α) : α → α :=
  fun i => if i = a then b else if i = b then a else M i

@[simp] lemma pair_left (M : α → α) (a b : α) : Pair M a b a = b := by simp [Pair]
@[simp] lemma pair_right (M : α → α) (a b : α) : Pair M a b b = a := by
  by_cases h : b = a <;> simp [Pair,h]

lemma pair_rest {i : α} (ha : i ≠ a) (hb : i ≠ b) : Pair M a b i = M i := by
  simp [Pair,ha,hb]

lemma pair_inv (hi : Involutive M) (ha : M a = a) (hb : M b = b) :
    Involutive (Pair M a b) := by
  intro i
  by_cases ia : i = a
  · simp [ia]
  by_cases ib : i = b
  · simp [ib]
  rw [pair_rest ia ib,pair_rest,hi i]
  · exact fun h => ia (hi.injective (h.trans ha.symm))
  · exact fun h => ib (hi.injective (h.trans hb.symm))

def Undo (M : α → α) (a b : α) : α → α :=
  fun i => if i = a ∨ i = b then i else M i

@[simp] lemma undo_left (M : α → α) (a b : α) : Undo M a b a = a := by simp [Undo]
@[simp] lemma undo_right (M : α → α) (a b : α) : Undo M a b b = b := by simp [Undo]

lemma undo_rest {i : α} (ha : i ≠ a) (hb : i ≠ b) : Undo M a b i = M i := by
  simp [Undo,ha,hb]

lemma undo_inv (hi : Involutive M) (hab : M a = b) : Involutive (Undo M a b) := by
  intro i
  by_cases ia : i = a
  · simp [ia]
  by_cases ib : i = b
  · simp [ib]
  rw [undo_rest ia ib,undo_rest,hi i]
  · exact fun h => ib ((hi i).symm.trans ((congrArg M h).trans hab))
  · exact fun h => ia (hi.injective (h.trans hab.symm))

def Fits (G : α → α → Prop) (M : α → α) := ∀ i, M i ≠ i → G i (M i)

structure Greedy (G : α → α → Prop) (M : α → α) : Prop where
  iv : Involutive M
  fits : Fits G M
  full : ∀ i j, M i = i → M j = j → ¬ G i j

lemma pair_fits (h : Fits G M) (hab : G a b) (hba : G b a) : Fits G (Pair M a b) := by
  intro i
  by_cases ia : i = a
  · simp [ia,hab]
  by_cases ib : i = b
  · simp [ib,hba]
  rw [pair_rest ia ib]
  exact h _

lemma extend_matching [Fintype α] {M : α → α} (sym : ∀ i j, G i j → G j i) (irr : ∀ i, ¬ G i i)
    (iv : Involutive M) (fit : Fits G M) :
    ∃ L, Greedy G L ∧ ∀ i, M i ≠ i → L i = M i := by
  by_cases h : ∀ i j, M i = i → M j = j → ¬ G i j
  · exact ⟨M,⟨iv,fit,h⟩,fun _ _ => rfl⟩
  push Not at h
  obtain ⟨i,j,hi,hj,g⟩ := h
  have ij : i ≠ j := by rintro rfl;exact irr i g
  have dec : (Free (Pair M i j)).card < (Free M).card := by
    apply card_lt_card
    constructor
    · intro a ha
      simp only [mem_free] at *
      by_cases ai : a = i
      · exact ai ▸ hi
      by_cases aj : a = j
      · exact aj ▸ hj
      rwa [pair_rest ai aj] at ha
    · exact fun h => ij (by simpa using (mem_free.mp (h (mem_free.mpr hj))))
  obtain ⟨L,hl,he⟩ := extend_matching sym irr (pair_inv iv hi hj) (pair_fits fit g (sym _ _ g))
  refine ⟨L,hl,fun a ha => ?_⟩
  have ai : a ≠ i := by rintro rfl; contradiction
  have aj : a ≠ j := by rintro rfl; contradiction
  rw [he a, pair_rest ai aj]
  rwa [pair_rest ai aj]
termination_by (Free M).card

lemma free_parity {m : ℕ} {M : V m → V m} (h : Involutive M) :
    (Free M).card % 2 = 1 := by
  let A := univ.filter fun i => i < M i
  let B := univ.filter fun i => M i < i
  have ab : A.card = B.card := by
    apply card_bij' (fun i _ => M i) (fun i _ => M i)
    · intro i hi; simpa [B,h i] using (show i < M i from (mem_filter.mp hi).2)
    · intro i hi; simpa [A,h i] using (show M i < i from (mem_filter.mp hi).2)
    · exact fun i _ => h i
    · exact fun i _ => h i
  have hsum : A.card + (B.card + (Free M).card) = 2*m+1 := by
    rw [← card_union_of_disjoint, ← card_union_of_disjoint]
    · have e : A ∪ (B ∪ Free M) = univ := by
        ext i
        simp [A,B]
        exact (lt_or_ge i (M i)).imp_right (fun h => h.lt_or_eq)
      rw [e,card_univ,Fintype.card_fin]
    · simp [disjoint_left,A,B]
      grind
    · simp [disjoint_left,B]
      grind
  omega

lemma complete {m : ℕ} {M : V m → V m} (iv : Involutive M) {s : V m} (hs : M s = s) :
    ∃ L, Involutive L ∧ (∀ i, L i = i ↔ i = s) ∧ ∀ i, M i ≠ i → L i = M i := by
  let R := fun i j => i ≠ j ∧ i ≠ s ∧ j ≠ s
  have fits : Fits R M := by
    intro i hi
    refine ⟨Ne.symm hi,?_,?_⟩
    · rintro rfl; contradiction
    · exact fun h => hi (h.trans (iv.injective (h.trans hs.symm)).symm)
  obtain ⟨L,g,hl⟩ := extend_matching (G:=R) (fun _ _ h => ⟨h.1.symm,h.2.2,h.2.1⟩)
    (fun _ h => h.1 rfl) iv fits
  have sl : L s = s := Classical.byContradiction fun h => (g.fits s h).2.1 rfl
  refine ⟨L,g.iv,?_,hl⟩
  intro i
  refine ⟨fun hi => ?_,fun e => by rw [e,sl]⟩
  by_contra ne
  have hf : Free L = {s,i} := by
    ext j
    simp only [mem_free,mem_insert,mem_singleton]
    refine ⟨fun h => or_iff_not_imp_left.mpr (fun h' => ?_),?_⟩
    · by_contra h''
      exact g.full j i h hi ⟨h'',h',ne⟩
    · rintro (rfl|rfl) <;> assumption
  have := free_parity g.iv
  simp [hf,Ne.symm ne] at this
end Matchings

variable {m : ℕ} {p : Profile m} {M : V m → V m}
variable {a b c i j s t u v w : V m}


/-- Ranks are one based. -/
abbrev R (p : Profile m) (i j : V m) := p.partnerRank i j

lemma rpos (p : Profile m) (i j : V m) : 0 < R p i j := Nat.zero_lt_succ _
lemma rself (p : Profile m) (i : V m) : R p i i = 2*m+1 := p.self_last i

lemma rinj (p : Profile m) (i : V m) : Injective (R p i) :=
  fun _ _ h => (p.rank i).injective (Fin.ext (Nat.succ.inj h))

lemma rlast (p : Profile m) (h : i ≠ j) : R p i j ≤ 2*m := by
  have h' : R p i j ≠ R p i i := fun e => h.symm (rinj p i e)
  have h'' : R p i j ≤ 2*m+1 := p.partnerRank_le _ _
  rw [rself] at h'
  omega

def X (p : Profile m) (i : V m) : V m :=
  (p.rank i).symm ⟨m,by omega⟩

@[simp] lemma rx (p : Profile m) (i : V m) : R p i (X p i) = m+1 := by
  simp [X,R,CompleteProfile.partnerRank]

lemma xne (hp : 0 < m) (p : Profile m) (i : V m) : X p i ≠ i := by
  intro h
  have := rx p i
  rw [h,rself] at this
  omega

def G (p : Profile m) (i j : V m) : Prop := R p i j ≤ m ∧ R p j i ≤ m

lemma gs (e : G p i j) : G p j i := e.symm
lemma gi (p : Profile m) (i : V m) : ¬ G p i i := by
  intro g
  have := g.1
  rw [rself] at this
  omega
lemma gn (e : G p i j) : i ≠ j := by rintro rfl;exact gi p i e

/-- The hypothetical obstruction. -/
structure Bad (p : Profile m) : Prop where
  enough : 3 ≤ m
  block : ∀ M : V m → V m, Involutive M →
    ∃ i j, i ≠ j ∧ R p i j + m ≤ R p i (M i) ∧ R p j i + m ≤ R p j (M j)

lemma Bad.pos (h : Bad p) : 0 < m := by have := h.enough; omega

/-- With a single fixed point, we need only control mutual top-m edges
and the single agent's one extra possible target. -/
lemma pressure (B : Bad p) (iv : Involutive M) (fixed : ∀ i, M i = i ↔ i = s)
    (safe : ∀ i j, G p i j → R p i (M i) < R p i j + m ∨ R p j (M j) < R p j i + m) :
    R p (X p s) s ≤ m ∧ R p (X p s) s + m ≤ R p (X p s) (M (X p s)) := by
  obtain ⟨i,j,ne,hij,hji⟩ := B.block M iv
  have top (a b : V m) (ha : a ≠ s)
      (he : R p a b + m ≤ R p a (M a)) : R p a b ≤ m := by
    have := rlast p (Ne.symm (mt (fixed a).mp ha))
    omega
  have bad : ¬ G p i j := fun h => (safe i j h).elim (not_lt.mpr hij) (not_lt.mpr hji)
  have target (a b : V m) (hab : ¬ G p a b) (ht : R p b a ≤ m)
      (he : R p a b + m ≤ R p a (M a)) : b = X p a := by
    apply rinj p a
    rw [rx]
    have : ¬ R p a b ≤ m := fun h => hab ⟨h,ht⟩
    have hr : R p a (M a) ≤ 2*m+1 := p.partnerRank_le _ _
    omega
  by_cases hi : i = s
  · subst i
    have hj := top j s ne.symm hji
    have := target _ _ bad hj hij
    rw [← this]
    exact ⟨hj,hji⟩
  have ht := top _ _ hi hij
  by_cases hj : j = s
  · subst j
    have := target s i (mt gs bad) ht hji
    rw [← this]
    exact ⟨ht,hij⟩
  exact (bad ⟨ht,top _ _ hj hji⟩).elim

/-- Complete an arbitrary partial matching leaving s alone and including
the edge ij if requested (i=j means no extra edge). -/
lemma fill (iv : Involutive M) (hs : M s = s)
    (hi : M i = i) (hj : M j = j) (si : s ≠ i) (sj : s ≠ j) :
    ∃ L, Involutive L ∧ (∀ v, L v = v ↔ v = s) ∧
      (∀ v, M v ≠ v → L v = M v) ∧ (i ≠ j → L i = j) := by
  have hs' : Pair M i j s = s := by rwa [pair_rest si sj]
  obtain ⟨L,hL,f,g⟩ := complete (pair_inv iv hi hj) hs'
  refine ⟨L,hL,f,?_,fun ne => (g i (by simpa using ne.symm)).trans (pair_left ..)⟩
  intro v hv
  have vi : v ≠ i := by rintro rfl;contradiction
  have vj : v ≠ j := by rintro rfl;contradiction
  rw [g v, pair_rest vi vj]
  rwa [pair_rest vi vj]

lemma covered (p : Profile m) (gr : Greedy (G p) M) {L : V m → V m}
    (keep : ∀ i, M i ≠ i → L i = M i) (hx : M i ≠ i) : R p i (L i) ≤ m := by
  rw [keep _ hx]
  exact (gr.fits i hx).1

lemma pressure_free (B : Bad p) (gr : Greedy (G p) M) {L : V m → V m}
    (iv : Involutive L) (fixed : ∀ i, L i = i ↔ i = s)
    (keep : ∀ i, M i ≠ i → L i = M i) :
    M (X p s) = X p s ∧ R p (X p s) s ≤ m ∧
      R p (X p s) s + m ≤ R p (X p s) (L (X p s)) := by
  have safe (i j : V m) (e : G p i j) :
      R p i (L i) < R p i j + m ∨ R p j (L j) < R p j i + m := by
    by_cases hi : M i = i
    · have hj : M j ≠ j := fun h => gr.full i j hi h e
      have := covered p gr keep hj
      have := rpos p j i
      omega
    · have := covered p gr keep hi
      have := rpos p i j
      omega
  have h := pressure B iv fixed safe
  refine ⟨?_,h⟩
  by_contra hn
  have := covered p gr keep hn
  have := rpos p (X p s) s
  omega

lemma free_next (B : Bad p) (gr : Greedy (G p) M) (hs : M s = s) :
    M (X p s) = X p s ∧ R p (X p s) s ≤ m := by
  obtain ⟨L,iv,f,k⟩ := complete gr.iv hs
  have h := pressure_free B gr iv f k
  exact ⟨h.1,h.2.1⟩

lemma free_first (B : Bad p) (gr : Greedy (G p) M) (hs : M s = s) :
    R p (X p s) s = 1 := by
  obtain ⟨hx,ht⟩ := free_next B gr hs
  obtain ⟨hy,_⟩ := free_next B gr hx
  have hne : s ≠ X p (X p s) := by
    intro h;have he := rx p (X p s);rw [← h] at he; omega
  obtain ⟨L,iv,f,k,he⟩ := fill gr.iv hs hx hy (xne B.pos _ _).symm hne
  have h := (pressure_free B gr iv f k).2.2
  rw [he (xne B.pos _ _).symm,rx] at h
  have := rpos p (X p s) s
  omega

lemma free_prev (B : Bad p) (gr : Greedy (G p) M) (hs : M s = s) :
    ∃ i, M i = i ∧ X p i = s := by
  have hm : Set.MapsTo (X p) (Free M : Set (V m)) (Free M) :=
    fun _ hi => mem_free.mpr (free_next B gr (mem_free.mp hi)).1
  have hi : Set.InjOn (X p) (Free M : Set (V m)) := by
    intro i fi j fj he
    have ei := free_first B gr (mem_free.mp fi)
    rw [he] at ei
    exact rinj p (X p j) (ei.trans (free_first B gr (mem_free.mp fj)).symm)
  obtain ⟨i,fi,he⟩ := surjOn_of_injOn_of_card_le (X p) hm hi (le_refl _) (mem_free.mpr hs)
  exact ⟨i,mem_free.mp fi,he⟩

lemma start_graph (p : Profile m) : ∃ M, Greedy (G p) M := by
  obtain ⟨M,g,_⟩ := extend_matching (M:=id) (G:=G p) (fun _ _ => gs) (gi p)
    (fun _ => rfl) (fun _ h => (h rfl).elim)
  exact ⟨M,g⟩

def Iso (p : Profile m) (i : V m) := ∀ j, ¬G p i j

/-- Exchange an edge meeting a free vertex. Both of its predecessors
would have to become covered. Only one new partner is available. -/
lemma free_iso (B : Bad p) (gr : Greedy (G p) M) (hs : M s = s) : Iso p s := by
  intro a e
  have sa := gn e
  let b := M a
  have ab : a ≠ b := fun h => gr.full s a hs h.symm e
  have sb : s ≠ b := fun h => sa (gr.iv.injective (hs.trans h))
  let U := Undo M a b
  have iv : Involutive U := undo_inv gr.iv rfl
  have us : U s = s := (undo_rest sa sb).trans hs
  have ua : U a = a := undo_left _ _ _
  have fu : Fits (G p) U := by
    intro x hx
    have xa : x ≠ a := by rintro rfl; exact hx (undo_left ..)
    have xb : x ≠ b := by intro h;rw [h] at hx;exact hx (undo_right ..)
    have he : U x = M x := undo_rest xa xb
    rw [he]
    exact gr.fits _ (he ▸ hx)
  obtain ⟨L,gl,keep⟩ := extend_matching (G:=G p) (fun _ _ => gs) (gi p)
    (pair_inv iv us ua) (pair_fits fu e (gs e))
  have sl : L s = a := (keep s (by simpa using sa.symm)).trans (pair_left ..)
  have al : L a = s := by rw [← sl,gl.iv s]
  have only (x : V m) (hx : M x = x) (xs : x ≠ s) (hl : L x ≠ x) : L x = b := by
    have ml : M (L x) ≠ L x := fun h => gr.full _ _ hx h (gl.fits _ hl)
    have ns : L x ≠ s := fun h => ml (by rw [h,hs])
    have na : L x ≠ a := fun h => xs ((gl.iv x).symm.trans ((congrArg L h).trans al))
    by_contra nb
    have he : Pair U s a (L x) = M (L x) := (pair_rest ns na).trans (undo_rest na nb)
    have me := (gl.iv x).symm.trans ((keep _ (he ▸ ml)).trans he)
    exact hl (gr.iv.injective (me.symm.trans hx.symm))
  obtain ⟨i,fi,ei⟩ := free_prev B gr hs
  obtain ⟨j,fj,ej⟩ := free_prev B gr fi
  have ni : L i ≠ i := by
    intro h
    have := (free_next B gl h).1
    rw [ei,sl] at this
    exact sa this.symm
  have nj : L j ≠ j := fun h => ni (ej ▸ (free_next B gl h).1)
  have xis : i ≠ s := fun h => xne B.pos p i (ei.trans h.symm)
  have xji : j ≠ i := fun h => xne B.pos p j (ej.trans h.symm)
  have xjs : j ≠ s := by
    have h := (free_next B gr fi).2
    rw [ei] at h
    intro h'
    have hr := rx p j
    rw [ej,h'] at hr
    omega
  exact xji (gl.iv.injective ((only _ fj xjs nj).trans (only _ fi xis ni).symm))

lemma Iso.free (hi : Iso p i) (gr : Greedy (G p) M) : M i = i :=
  Classical.byContradiction fun h => hi _ (gr.fits _ h)

lemma Iso.next (hi : Iso p i) (B : Bad p) : Iso p (X p i) ∧ R p (X p i) i = 1 := by
  obtain ⟨_,g⟩ := start_graph p
  exact ⟨free_iso B g (free_next B g (hi.free g)).1, free_first B g (hi.free g)⟩

lemma Iso.prev (hi : Iso p i) (B : Bad p) : ∃ j, Iso p j ∧ X p j = i ∧ R p i j = 1 := by
  obtain ⟨_,g⟩ := start_graph p
  obtain ⟨j,hj,he⟩ := free_prev B g (hi.free g)
  exact ⟨j,free_iso B g hj,he,he ▸ free_first B g hj⟩

def J (p : Profile m) := univ.filter fun v => ¬ Iso p v

@[simp] lemma memJ : v ∈ J p ↔ ¬ Iso p v := by simp [J]

lemma iso_exists (B : Bad p) : ∃ i, Iso p i := by
  obtain ⟨M,g⟩ := start_graph p
  have := free_parity g.iv
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (Free M).card by omega)
  exact ⟨i,free_iso B g (mem_free.mp hi)⟩

lemma few (B : Bad p) : (J p).card + 2 ≤ 2*m := by
  obtain ⟨i,hi⟩ := iso_exists B
  let j := X p i
  have hj : Iso p j := (hi.next B).1
  have ej : R p j i = 1 := (hi.next B).2
  have hk := (hj.next B).1
  have ne : i ≠ X p j := by intro he;rw [he,rx] at ej; have := B.enough;omega
  have hs : ({i,j,X p j} : Finset (V m)) ⊆ univ \ J p := by
    intro y hy
    simp only [mem_insert,mem_singleton] at hy
    simp only [mem_sdiff,mem_univ,true_and,memJ,not_not]
    rcases hy with h|h|h <;> rw [h] <;> assumption
  have h := card_le_card hs
  have hij : i ≠ j := (xne B.pos p i).symm
  simp [hij, ne,(xne B.pos p j).symm,card_sdiff_of_subset] at h
  omega

/-- Extend one or two disjoint edges. -/
lemma place_one (e : G p a b) : ∃ M, Greedy (G p) M ∧ M a = b := by
  have iv := pair_inv (M:=id) (a:=a) (b:=b) (fun _ => rfl) rfl rfl
  have fit := pair_fits (M:=id) (fun _ h => (h rfl).elim) e (gs e)
  obtain ⟨L,g,keep⟩ := extend_matching (G:=G p) (fun _ _ => gs) (gi p) iv fit
  exact ⟨L,g,(keep _ (by simpa using (gn e).symm : Pair id a b a ≠ a)).trans (pair_left ..)⟩

lemma place_two (e : G p a b) (f : G p i j)
    (ai : a ≠ i) (aj : a ≠ j) (bi : b ≠ i) (bj : b ≠ j) :
    ∃ M, Greedy (G p) M ∧ M a = b ∧ M i = j := by
  have iv := pair_inv (M:=id) (a:=a) (b:=b) (fun _ => rfl) rfl rfl
  have fit := pair_fits (M:=id) (fun _ h => (h rfl).elim) e (gs e)
  have iv' := pair_inv iv (a:=i) (b:=j) (pair_rest ai.symm bi.symm) (pair_rest aj.symm bj.symm)
  obtain ⟨L,g,k⟩ := extend_matching (G:=G p) (fun _ _ => gs) (gi p) iv'
    (pair_fits fit f (gs f))
  have ha : Pair (Pair id a b) i j a = b := (pair_rest ai aj).trans (pair_left ..)
  exact ⟨L,g,(k a (by rw [ha];exact (gn e).symm)).trans ha,
    (k i (by simpa using (gn f).symm)).trans (pair_left ..)⟩

lemma undo_fits (fit : Fits (G p) M) (a b : V m) : Fits (G p) (Undo M a b) := by
  intro v
  unfold Undo
  split_ifs
  · exact fun h => (h rfl).elim
  exact fit v

lemma moved (B : Bad p) (g : Greedy (G p) M) (e : G p v w) : M v ≠ v :=
  fun h => free_iso B g h w e

/-- In a counterexample every maximal matching acts by a graph
automorphism. Otherwise replacing two edges by one would expose two
nonisolated vertices with no way of matching them. -/
lemma transfer (B : Bad p) (g : Greedy (G p) M) (e : G p v w) : G p (M v) (M w) := by
  by_cases eq : M v = w
  · have eq' := (congrArg M eq).symm.trans (g.iv v)
    rw [eq,eq']; exact gs e
  have eq' : M w ≠ v := fun he => eq ((congrArg M he).symm.trans (g.iv w))
  have vw := gn e
  have vv := moved B g e
  have ww := moved B g (gs e)
  have ne : M v ≠ M w := fun h => vw (g.iv.injective h)
  let U := Undo (Undo M v (M v)) w (M w)
  let L := Pair U v w
  have iu : Involutive U := undo_inv (undo_inv g.iv rfl)
    (undo_rest vw.symm (Ne.symm eq))
  have uv : U v = v := (undo_rest vw eq'.symm).trans (undo_left ..)
  have ul : Involutive L := pair_inv iu uv (undo_left ..)
  have fl : Fits (G p) L := pair_fits (undo_fits (undo_fits g.fits v _) w _) e (gs e)
  have ex : L (M v) = M v := (pair_rest vv eq).trans
    ((undo_rest eq ne).trans (undo_right ..))
  have free (a : V m) (h : L a = a) : Iso p a ∨ a = M v ∨ a = M w := by
    by_cases av : a = v
    · rw [av,show L v = w from pair_left ..] at h
      exact (vw h.symm).elim
    by_cases aw : a = w
    · rw [aw,show L w = v from pair_right ..] at h
      exact (vw h).elim
    by_cases amv : a = M v
    · exact .inr (.inl amv)
    by_cases amw : a = M w
    · exact .inr (.inr amw)
    left
    apply free_iso B g
    simpa only [L,U,pair_rest av aw,undo_rest aw amw,undo_rest av amv] using h
  by_contra bad
  have gl : Greedy (G p) L := by
    refine ⟨ul,fl,?_⟩
    intro i j hi hj h
    rcases free i hi with ii|rfl|rfl
    · exact ii j h
    · rcases free j hj with ij|rfl|rfl
      · exact ij _ (gs h)
      · exact gi _ _ h
      · exact bad h
    · rcases free j hj with ij|rfl|rfl
      · exact ij _ (gs h)
      · exact bad (gs h)
      · exact gi _ _ h
  exact free_iso B gl ex v (gs (g.fits v vv))

def Far (p : Profile m) (v w : V m) :=
  v ≠ w ∧ ¬G p v w ∧ ∀ a, G p v a → ¬G p w a

lemma Far.rev (h : Far p v w) : Far p w v :=
  ⟨h.1.symm,fun e => h.2.1 (gs e),fun a e f => h.2.2 a f e⟩

lemma Far.step (h : Far p v w) (B : Bad p) (e : G p v s) : Far p s w := by
  refine ⟨fun eq => h.2.1 (eq ▸ e),fun ew => h.2.2 _ e (gs ew),?_⟩
  intro t st wt
  have vt : v ≠ t := fun eq => h.2.1 (eq.symm ▸ gs wt)
  have sw : s ≠ w := fun eq => h.2.1 (eq ▸ e)
  obtain ⟨L,g,lv,lw⟩ := place_two e wt h.1 vt sw (gn st)
  have he : G p (L v) (L w) := by rwa [lv,lw]
  have hvw := transfer B g he
  rw [g.iv v,g.iv w] at hvw
  exact h.2.1 hvw

def Nbr (p : Profile m) (v : V m) := univ.filter (G p v)
def Near (p : Profile m) (v : V m) := univ.filter fun u => ¬ Far p v u

@[simp] lemma memNbr : w ∈ Nbr p v ↔ G p v w := by simp [Nbr]
@[simp] lemma memNear : w ∈ Near p v ↔ ¬ Far p v w := by simp [Near]

lemma degree_eq (B : Bad p) (e : G p v s) : (Nbr p v).card = (Nbr p s).card := by
  obtain ⟨L,g,h⟩ := place_one e
  have h' := (congrArg L h).symm.trans (g.iv v)
  apply card_bij' (fun i _ => L i) (fun i _ => L i)
  · intro i hi
    exact memNbr.mpr (h ▸ transfer B g (memNbr.mp hi))
  · intro i hi
    exact memNbr.mpr (h' ▸ transfer B g (memNbr.mp hi))
  · exact fun i _ => g.iv i
  · exact fun i _ => g.iv i

lemma window_bound (B : Bad p) (e : G p v s) :
    (Near p v).card ≤ 2 * (Nbr p v).card := by
  have sub : Near p v ⊆ Nbr p v ∪ Nbr p s := by
    intro w hw
    simp only [mem_union,memNbr]
    by_contra! h
    refine memNear.mp hw ((show Far p s w from ?_).step B (gs e))
    refine ⟨fun he => h.1 (he ▸ e),h.2,?_⟩
    intro t st wt
    have vt : v ≠ t := fun he => h.1 (he.symm ▸ gs wt)
    have vw : v ≠ w := fun he => h.2 (he ▸ gs e)
    have sw : s ≠ w := fun he => h.1 (he ▸ e)
    obtain ⟨L,g,lv,lw⟩ := place_two e wt vw vt sw (gn st)
    have he : G p (L v) (L w) := by rwa [lv,lw]
    have hvw := transfer B g he
    rw [g.iv v,g.iv w] at hvw
    exact h.1 hvw
  exact (card_le_card sub).trans ((card_union_le ..).trans
    (by rw [degree_eq B e,two_mul]))

lemma Iso.other (B : Bad p) (v : V m) : ∃ i, Iso p i ∧ i ≠ v := by
  obtain ⟨i,hi⟩ := iso_exists B
  by_cases h : i = v
  · subst v
    exact ⟨X p i,(hi.next B).1,xne B.pos _ _⟩
  exact ⟨i,hi,h⟩

/-- When completing the graph matching, one isolated agent can be left
single. Protect the extra possible target of a later single if necessary. -/
lemma pad (B : Bad p) (g : Greedy (G p) M) (hi : Iso p i) (s : V m) :
    ∃ L, Involutive L ∧ (∀ j, L j = j ↔ j = i) ∧
      (∀ j, M j ≠ j → L j = M j) ∧
      (Iso p (X p s) → X p s ≠ i → R p (X p s) (L (X p s)) ≤ m+1) := by
  by_cases hx : Iso p (X p s) ∧ X p s ≠ i
  · let u := X p s
    obtain ⟨k,hk,ek,rk⟩ := hx.1.prev B
    have ku : k ≠ u := fun h => xne B.pos p k (ek.trans h.symm)
    have good : ∃ j, Iso p j ∧ j ≠ i ∧ u ≠ j ∧ R p u j ≤ m+1 := by
      by_cases ki : k = i
      · have he : X p u ≠ i := by
          intro h
          have h' := rx p u
          rw [h,← ki] at h'
          have ht : R p u k = 1 := rk
          have := B.enough
          omega
        exact ⟨X p u,(hx.1.next B).1,he,(xne B.pos _ _).symm,(rx ..).le⟩
      · exact ⟨k,hk,ki,ku.symm,rk.le.trans (by omega)⟩
    obtain ⟨j,hj,ji,uj,rj⟩ := good
    obtain ⟨L,iv,f,k,h⟩ := fill g.iv (hi.free g) (hx.1.free g) (hj.free g) hx.2.symm ji.symm
    refine ⟨L,iv,f,k,fun _ _ => ?_⟩
    rw [h uj]
    exact rj
  · obtain ⟨L,iv,f,k⟩ := complete g.iv (hi.free g)
    exact ⟨L,iv,f,k,fun a b => (hx ⟨a,b⟩).elim⟩

/-- Transfer the unique single position from i to s by giving i to v. -/
lemma turn {L : V m → V m} (iv : Involutive L) (f : ∀ j, L j = j ↔ j = i)
    (sv : s ≠ v) (h : L s = v) :
    ∃ K, Involutive K ∧ (∀ j, K j = j ↔ j = s) ∧ K v = i ∧ K i = v ∧
      ∀ j, j ≠ s → j ≠ v → j ≠ i → K j = L j := by
  have li := (f i).mpr rfl
  have si : s ≠ i := fun he => sv (((f s).mpr he).symm.trans h)
  have vi : v ≠ i := fun he => si (iv.injective (h.trans (he.trans li.symm)))
  let K := Pair (Undo L s v) v i
  have iv' : Involutive K := pair_inv (undo_inv iv h) (undo_right ..)
    ((undo_rest si.symm vi.symm).trans li)
  have same (j : V m) (js : j ≠ s) (jv : j ≠ v) (ji : j ≠ i) : K j = L j :=
    (pair_rest jv ji).trans (undo_rest js jv)
  refine ⟨K,iv',?_,pair_left ..,pair_right ..,same⟩
  intro j
  constructor
  · intro e
    by_contra js
    have jv : j ≠ v := by
      intro he; rw [he,show K v = i from pair_left ..] at e
      exact vi e.symm
    have ji : j ≠ i := by
      intro he; rw [he,show K i = v from pair_right ..] at e
      exact vi e
    exact ji ((f j).mp ((same j js jv ji).symm.trans e))
  · rintro rfl
    exact (pair_rest sv si).trans (undo_left ..)

lemma guard_iso (B : Bad p) (e : G p v s) (hx : Iso p (X p s))
    {k : V m} (hk : R p (X p s) k ≤ m+1) :
    R p (X p s) k < R p (X p s) s + m := by
  obtain ⟨j,hj,_,h⟩ := hx.prev B
  have ne : s ≠ j := fun he => hj _ (he ▸ gs e)
  have hn := mt (fun f => rinj p (X p s) f : R p (X p s) s = R p (X p s) j → s = j) ne
  have := rpos p (X p s) s
  omega

lemma good_edge {L : V m → V m} (g : Greedy (G p) M) (B : Bad p) (e : G p v w)
    (h : L v = M v) : R p v (L v) < R p v w + m := by
  rw [h]
  have := (g.fits v (moved B g e)).1
  have := rpos p v w
  omega

def Forced (p : Profile m) (v s w : V m) :=
  X p s = w ∧ R p w s ≤ m ∧ R p w s + m ≤ R p w v

lemma via_isolate (B : Bad p) (e : G p v s) (hw : Iso p w)
    (h : R p v w < R p v s + m) : Forced p v s w := by
  obtain ⟨M,g,hM⟩ := place_one (gs e)
  obtain ⟨L,iv,f,k,guard⟩ := pad B g hw s
  have ls := (k s (moved B g (gs e))).trans hM
  obtain ⟨K,ik,fk,kv,kw,same⟩ := turn iv f (gn (gs e)) ls
  have safe (a b : V m) (ab : G p a b) :
      R p a (K a) < R p a b + m ∨ R p b (K b) < R p b a + m := by
    have ok (i j : V m) (ij : G p i j) (ns : i ≠ s) (nv : i ≠ v) :
        R p i (K i) < R p i j + m := by
      have iw : i ≠ w := fun he => hw j (he ▸ ij)
      exact good_edge g B ij ((same i ns nv iw).trans (k i (moved B g ij)))
    have ne := gn ab
    have kv' : R p v (K v) < R p v s + m := by rwa [kv]
    by_cases a' : a = s ∨ a = v
    · by_cases b' : b = s ∨ b = v
      · rcases a' with rfl|rfl <;> rcases b' with h|h <;> simp_all only [ne_eq] <;> grind
      · exact .inr (ok b a (gs ab) (fun x => b' (.inl x)) (fun x => b' (.inr x)))
    exact .inl (ok a b ab (fun x => a' (.inl x)) (fun x => a' (.inr x)))
  obtain ⟨ht,hgain⟩ := pressure B ik fk safe
  have he : X p s = w := by
    by_contra nx
    have nv : X p s ≠ v := by
      intro h'
      have := rx p s;rw [h'] at this
      have := e.2
      omega
    rw [same _ (xne B.pos _ _) nv nx] at hgain
    by_cases hx : Iso p (X p s)
    · exact (guard_iso B e hx (guard hx nx)).not_ge hgain
    · have hm : M (X p s) ≠ X p s := fun h => hx (free_iso B g h)
      have := covered p g k hm
      have := rpos p (X p s) s
      omega
  rw [he,kw] at hgain
  exact ⟨he,he ▸ ht,hgain⟩

/-- To change partners between far edges, leave s single, pair v with w
and pair t with an isolated i. The only possible obstruction is an
improvement involving the extra choice of s. -/
lemma cross (B : Bad p) (e : G p v s) (f : G p w t) (far : Far p v w)
    (hi : Iso p i) (h : R p v w < R p v s + m)
    (h' : R p w v < R p w t + m ∨ R p t i < R p t w + m) :
    Forced p v s w ∨ (X p s = t ∧ R p t s ≤ m) ∨ X p s = i := by
  have ft := (far.rev.step B f).rev
  have fs := far.step B e
  have fst := ft.step B e
  obtain ⟨M,g,hM,hM'⟩ := place_two (gs e) (gs f) fst.1 fs.1 ft.1 far.1
  obtain ⟨L,iv,fixL,k,guard⟩ := pad B g hi s
  have ls := (k s (moved B g (gs e))).trans hM
  have lt := (k t (moved B g (gs f))).trans hM'
  have si : s ≠ i := fun he => hi _ (he ▸ gs e)
  obtain ⟨D,idD,df,dt,di,drest⟩ := turn iv fixL (gn f) ((congrArg L lt).symm.trans (iv t))
  have ds := (drest s fs.1 fst.1 si).trans ls
  obtain ⟨K,ik,fk,kv,kw,krest⟩ := turn idD df (gn (gs e)) ds
  have kt := (krest t fst.1.symm ft.1.symm (gn (gs f))).trans dt
  have keep (a : V m) (ns : a ≠ s) (nv : a ≠ v) (nt : a ≠ t) (nw : a ≠ w) (ni : a ≠ i) :
      K a = L a := (krest a ns nv nw).trans (drest a nw nt ni)
  have safe (a b : V m) (ab : G p a b) :
      R p a (K a) < R p a b + m ∨ R p b (K b) < R p b a + m := by
    have ok (a b : V m) (ab : G p a b) (ns : a ≠ s) (nv : a ≠ v) (nt : a ≠ t) (nw : a ≠ w) :
        R p a (K a) < R p a b + m := by
      have ai : a ≠ i := fun he => hi b (he ▸ ab)
      exact good_edge g B ab ((keep a ns nv nt nw ai).trans (k a (moved B g ab)))
    have ne := gn ab
    have hvs : R p v (K v) < R p v s + m := by rwa [kv]
    have hwt : R p w (K w) < R p w t + m ∨ R p t (K t) < R p t w + m := by rwa [kw,kt]
    by_cases ha : a = s ∨ a = v ∨ a = t ∨ a = w
    · by_cases hb : b = s ∨ b = v ∨ b = t ∨ b = w
      · have e₁ := far.2.1
        have e₂ := fs.2.1
        have e₃ := ft.2.1
        have e₄ := fst.2.1
        have ba := gs ab
        grind only
      · push Not at hb
        exact .inr (ok b a (gs ab) hb.1 hb.2.1 hb.2.2.1 hb.2.2.2)
    push Not at ha
    exact .inl (ok a b ab ha.1 ha.2.1 ha.2.2.1 ha.2.2.2)
  obtain ⟨ht,hgain⟩ := pressure B ik fk safe
  by_cases hw : X p s = w
  · rw [hw,kw] at hgain
    exact .inl ⟨hw,hw ▸ ht,hgain⟩
  by_cases hx : X p s = t
  · exact .inr (.inl ⟨hx,hx ▸ ht⟩)
  by_cases hn : X p s = i
  · exact .inr (.inr hn)
  have nv : X p s ≠ v := by
    intro h'
    have := rx p s;rw [h'] at this
    have := e.2
    omega
  rw [keep _ (xne B.pos _ _) nv hx hw hn] at hgain
  by_cases hh : Iso p (X p s)
  · exact ((guard_iso B e hh (guard hh hn)).not_ge hgain).elim
  · have hm : M (X p s) ≠ X p s := fun h => hh (free_iso B g h)
    have := covered p g k hm
    have := rpos p (X p s) s
    omega

lemma via_pair (B : Bad p) (e : G p v s) (f : G p w t) (far : Far p v w)
    (h : R p v w < R p v s + m) (h' : R p w v < R p w t + m) :
    Forced p v s w ∨ Forced p w t v := by
  obtain ⟨i,hi,ni⟩ := Iso.other B (X p s)
  obtain ⟨j,hj,nj⟩ := Iso.other B (X p t)
  rcases cross B e f far hi h (.inl h') with he|⟨_,hs⟩|hc
  · exact .inl he
  · rcases cross B f e far.rev hj h' (.inl h) with he|⟨ht,_⟩|hc
    · exact .inr he
    · have := rx p t
      rw [ht] at this
      omega
    · exact (nj hc.symm).elim
  · exact (ni hc.symm).elim

def Top (p : Profile m) (v : V m) (k : ℕ) := univ.filter (fun i => R p v i ≤ k)
@[simp] lemma memTop {k : ℕ} : i ∈ Top p v k ↔ R p v i ≤ k := by simp [Top]

lemma sizeTop (p : Profile m) (v : V m) {k : ℕ} (h : k ≤ 2*m+1) :
    (Top p v k).card = k := by
  conv => rhs; rw [← card_range k]
  refine card_bij (fun i _ => (p.rank v i).val) ?_ ?_ ?_
  · intro i hi
    exact mem_range.mpr (memTop.mp hi)
  · intro i _ j _ he
    exact (p.rank v).injective (Fin.ext he)
  · intro y hy
    have t := mem_range.mp hy
    let z : V m := ⟨y,t.trans_le h⟩
    exact ⟨(p.rank v).symm z, memTop.mpr (by
      simpa [R,CompleteProfile.partnerRank,z] using (show y+1 ≤ k from t)),
      by simp [z]⟩

lemma nbr_max (h : v ∈ J p) : ∃ s, G p v s ∧ ∀ a, G p v a → R p v a ≤ R p v s := by
  have hv : (Nbr p v).Nonempty := by
    have hi := memJ.mp h
    unfold Iso at hi
    push Not at hi
    exact ⟨hi.choose,memNbr.mpr hi.choose_spec⟩
  obtain ⟨s,hs,e⟩ := exists_max_image _ (R p v) hv
  exact ⟨s,memNbr.mp hs,fun a ha => e a (memNbr.mpr ha)⟩

/-- Point to a worst neighbour (unique by the strict ranking). -/
def S (p : Profile m) (v : V m) : V m :=
  if h : v ∈ J p then (nbr_max h).choose else v
def D (p : Profile m) (v : V m) := R p v (S p v)

lemma worst (h : v ∈ J p) : G p v (S p v) ∧ ∀ a, G p v a → R p v a ≤ D p v := by
  unfold D S
  rw [dif_pos h]
  exact (nbr_max h).choose_spec
lemma deg_le (h : v ∈ J p) : (Nbr p v).card ≤ D p v := by
  have he : Nbr p v ⊆ Top p v (D p v) :=
    fun i hi => memTop.mpr ((worst h).2 i (memNbr.mp hi))
  exact (card_le_card he).trans (sizeTop _ _ ((worst h).1.1.trans (by omega))).le

lemma incident (e : G p v w) : v ∈ J p := memJ.mpr (fun h => h w e)

/-- An arc goes to a vertex at graph distance greater than two that
would keep the source from improving to its worst neighbour by m ranks. -/
def Arc (p : Profile m) (v w : V m) :=
  v ∈ J p ∧ Far p v w ∧ R p v w < D p v + m

def Band (p : Profile m) (v w : V m) := v ∈ J p ∧ w ∈ J p ∧ Far p v w

/-- A reciprocal pair of arcs, or an arc to an isolate, must involve
the extra choice of one particular neighbour. -/
def Fee (p : Profile m) (v w : V m) :=
  Arc p v w ∧ (Iso p w ∨ Arc p w v) ∧ Forced p v (S p v) w

lemma fee_iso (B : Bad p) (ha : Arc p v w) (hw : Iso p w) : Fee p v w :=
  ⟨ha,.inl hw,via_isolate B (worst ha.1).1 hw ha.2.2⟩

lemma fee_either (B : Bad p) (ha : Arc p v w) (hb : Arc p w v) :
    Fee p v w ∨ Fee p w v :=
  (via_pair B (worst ha.1).1 (worst hb.1).1 ha.2.1 ha.2.2 hb.2.2).imp
    (fun h => ⟨ha,.inr hb,h⟩) (fun h => ⟨hb,.inr ha,h⟩)

lemma fee_unique (h : Fee p v w) (h' : Fee p v u) : w = u :=
  h.2.2.1.symm.trans h'.2.2.1

def flag (P : Prop) : ℕ := if P then 1 else 0
def cost (p : Profile m) (v w : V m) : ℕ :=
  flag (Band p v w) + 2 * flag (Fee p v w)
def countArc (p : Profile m) (v w : V m) : ℕ := 2 * flag (Arc p v w)

lemma band_sym : Band p v w ↔ Band p w v :=
  ⟨fun h => ⟨h.2.1,h.1,h.2.2.rev⟩,fun h => ⟨h.2.1,h.1,h.2.2.rev⟩⟩

lemma pair_bound (B : Bad p) (v w : V m) :
    countArc p v w + countArc p w v ≤ cost p v w + cost p w v := by
  unfold countArc cost flag
  rw [band_sym]
  have ha : Arc p v w → Band p w v ∨ Fee p v w := by
    intro h
    by_cases hw : Iso p w
    · exact .inr (fee_iso B h hw)
    · exact .inl ⟨memJ.mpr hw,h.1,h.2.1.rev⟩
  have hb : Arc p w v → Band p w v ∨ Fee p w v := by
    intro h
    by_cases hv : Iso p v
    · exact .inr (fee_iso B h hv)
    · exact .inl ⟨h.1,memJ.mpr hv,h.2.1⟩
  have hc : Arc p v w → Arc p w v → Fee p v w ∨ Fee p w v := fee_either B
  split_ifs <;> grind

lemma far_iso (hv : v ∈ J p) (hw : Iso p w) : Far p v w := by
  refine ⟨fun e => memJ.mp hv (e.symm ▸ hw),fun g => hw _ (gs g),fun a _ => hw a⟩

lemma band_size (hv : v ∈ J p) :
    (univ.filter (Band p v)).card + (Near p v).card = (J p).card := by
  have he : univ.filter (Band p v) = J p \ Near p v := by
    ext y
    simp [Band,hv]
  have hs : Near p v ⊆ J p := by
    intro y hy
    exact memJ.mpr (fun e => memNear.mp hy (far_iso hv e))
  rw [he,card_sdiff_add_card_eq_card hs]

lemma arc_size (hv : v ∈ J p) :
    m+D p v ≤ (univ.filter (Arc p v)).card + (Near p v).card := by
  have hm : D p v ≤ m := (worst hv).1.1
  have h₁ := rpos p v (S p v)
  change 0 < D p v at h₁
  have hs : Top p v (D p v + m - 1) ⊆ univ.filter (Arc p v) ∪ (Near p v).erase v := by
    intro i hi
    have r := memTop.mp hi
    apply mem_union.mpr
    by_cases hf : Far p v i
    · exact .inl (mem_filter.mpr ⟨mem_univ _,hv,hf,by omega⟩)
    right
    refine mem_erase.mpr ⟨?_,memNear.mpr hf⟩
    rintro rfl
    rw [rself] at r
    omega
  have h := (card_le_card hs).trans (card_union_le _ _)
  have hn : v ∈ Near p v := memNear.mpr (fun e => e.1 rfl)
  have := card_pos.mpr (show (Near p v).Nonempty from ⟨v,hn⟩)
  rw [card_erase_of_mem hn,sizeTop _ _ (by omega)] at h
  omega

lemma row_data (B : Bad p) (h : v ∈ J p) :
    (∑ w, cost p v w) ≤ (∑ w, countArc p v w) ∧
    ((∑ w, cost p v w) = (∑ w, countArc p v w) →
      (Nbr p v).card = D p v ∧ ∃ w, Fee p v w) := by
  have hc : (∑ w, cost p v w) =
      (univ.filter (Band p v)).card + 2 * (univ.filter (Fee p v)).card := by
    simp only [cost,flag,sum_add_distrib,← mul_sum,card_filter]
  have ha : (∑ w, countArc p v w) = 2*(univ.filter (Arc p v)).card := by
    simp only [countArc,flag,← mul_sum,card_filter]
  have one : (univ.filter (Fee p v)).card ≤ 1 :=
    card_le_one.mpr fun _ h₁ _ h₂ => fee_unique (mem_filter.mp h₁).2 (mem_filter.mp h₂).2
  have h₁ := window_bound B (worst h).1
  have h₂ := few B
  have h₃ := arc_size h
  have h₄ := band_size h
  have h₅ := deg_le h
  rw [hc,ha]
  refine ⟨by omega,fun e => ⟨by omega,?_⟩⟩
  obtain ⟨w,hw⟩ := card_pos.mp (show 0 < (univ.filter (Fee p v)).card by omega)
  exact ⟨w,(mem_filter.mp hw).2⟩

lemma row_bound (B : Bad p) (v : V m) : (∑ w, cost p v w) ≤ (∑ w, countArc p v w) := by
  by_cases h : v ∈ J p
  · exact (row_data B h).1
  have hn (w : V m) : ¬Fee p v w := fun he => h he.1.1
  have hb (w : V m) : ¬Band p v w := fun he => h he.1
  simp [cost,flag,hn,hb]

/-- The local and global inequalities point in opposite directions.
Consequently every row and every unordered pair must have equality. -/
lemma equality {α : Type} [Fintype α] (f g : α → α → ℕ)
    (hr : ∀ i, (∑ j, f i j) ≤ (∑ j, g i j))
    (hp : ∀ i j, g i j + g j i ≤ f i j + f j i) :
    (∀ i, (∑ j, f i j) = (∑ j, g i j)) ∧
    (∀ i j, g i j + g j i = f i j + f j i) := by
  have all (a : α → α → ℕ) :
      (∑ i, ∑ j, (a i j + a j i)) = 2 * (∑ i, ∑ j, a i j) := by
    simp only [sum_add_distrib,two_mul]
    exact congrArg ((∑ i, ∑ j, a i j) + ·) sum_comm
  have hf := sum_le_sum (s:=univ) (fun i _ => hr i)
  have sub (i : α) := sum_le_sum (s:=univ) (fun j _ => hp i j)
  have hg := sum_le_sum (s:=univ) (fun i _ => sub i)
  rw [all g,all f] at hg
  have he : (∑ i, ∑ j, f i j) = (∑ i, ∑ j, g i j) := by omega
  refine ⟨fun i => (sum_eq_sum_iff_of_le (fun i _ => hr i)).mp he i (mem_univ _),?_⟩
  intro i j
  have hp' : (∑ i, ∑ j, (g i j + g j i)) = (∑ i, ∑ j, (f i j + f j i)) := by
    rw [all g,all f,he]
  have hi := (sum_eq_sum_iff_of_le (fun i _ => sub i)).mp hp' i (mem_univ _)
  exact (sum_eq_sum_iff_of_le (fun j _ => hp i j)).mp hi j (mem_univ _)

lemma tight (B : Bad p) (h : v ∈ J p) : (Nbr p v).card = D p v ∧ ∃ w, Fee p v w :=
  (row_data B h).2 ((equality (cost p) (countArc p) (row_bound B) (pair_bound B)).1 v)

lemma oriented (B : Bad p) (hv : v ∈ J p) (hw : w ∈ J p) (far : Far p v w) :
    Arc p v w ∨ Arc p w v := by
  have h := (equality (cost p) (countArc p) (row_bound B) (pair_bound B)).2 v w
  have hb : Band p v w := ⟨hv,hw,far⟩
  by_contra! he
  simp only [cost,countArc,flag,if_neg he.1,if_neg he.2,if_pos hb] at h
  omega

lemma all_neighbors (B : Bad p) (h : v ∈ J p) (hr : R p v w ≤ D p v) : G p v w := by
  have he : Nbr p v ⊆ Top p v (D p v) :=
    fun i hi => memTop.mpr ((worst h).2 i (memNbr.mp hi))
  have eq := eq_of_subset_of_card_le he ((sizeTop _ _ ((worst h).1.1.trans
    (by omega))).le.trans (tight B h).1.ge)
  exact memNbr.mp (eq.symm ▸ memTop.mpr hr)

lemma degree_same (B : Bad p) (e : G p v w) : D p v = D p w :=
  (tight B (incident e)).1.symm.trans ((degree_eq B e).trans
    (tight B (incident (gs e))).1)

/-- A second neighbour would turn the forced (m+1)st choice into an
arc that cannot be accounted for at either endpoint. -/
lemma single_neighbor (B : Bad p) (hv : v ∈ J p) : D p v = 1 := by
  let s := S p v
  have e : G p v s := (worst hv).1
  have hs := incident (gs e)
  obtain ⟨w,fee⟩ := (tight B hv).2
  have xw : X p s = w := fee.2.2.1
  have hw : R p w s ≤ m := fee.2.2.2.1
  have rw : R p s w = m+1 := xw ▸ rx p s
  have far := fee.1.2.1.step B e
  have h₁ := degree_same B e
  have h₂ : 0 < D p v := rpos _ _ _
  by_contra h
  have a : Arc p s w := ⟨hs,far,by omega⟩
  have no : ¬ Fee p s w := by
    intro f
    have := f.2.2.2.2
    have := rpos p w (S p s)
    omega
  by_cases wi : Iso p w
  · exact no (fee_iso B a wi)
  have hj := memJ.mpr wi
  have hd : 0 < D p w := rpos _ _ _
  have b : Arc p w s := ⟨hj,far.rev,by omega⟩
  have f := (fee_either B a b).resolve_left no
  have := f.2.2.2.2
  have edge : G p s (S p w) := all_neighbors B hs (by omega)
  exact far.2.2 _ edge (worst hj).1

lemma first_edge (B : Bad p) (e : G p v w) : R p v w = 1 := by
  have hv := incident e
  have := (worst hv).2 w e
  have := single_neighbor B hv
  have := rpos p v w
  omega

lemma mate_unique (B : Bad p) (e : G p v w) : S p v = w :=
  rinj p v ((single_neighbor B (incident e)).trans (first_edge B e).symm)

lemma two_far (B : Bad p) (h : 1 < R p v w) (ne : v ≠ w) :
    Far p v w := by
  refine ⟨ne,fun e => h.ne' (first_edge B e),?_⟩
  intro u a b
  exact ne (rinj p u ((first_edge B (gs a)).trans (first_edge B (gs b)).symm))

def C (p : Profile m) (v : V m) := X p (S p v)

lemma arc_top (B : Bad p) (h : Arc p v w) : R p v w ≤ m := by
  have := h.2.2
  have := single_neighbor B h.1
  omega

lemma label (B : Bad p) (hv : v ∈ J p) : Fee p v (C p v) ∧ Iso p (C p v) := by
  obtain ⟨w,hw⟩ := (tight B hv).2
  have he : C p v = w := hw.2.2.1
  rw [he]
  exact ⟨hw,hw.2.1.resolve_right fun a => hw.1.2.1.2.1 ⟨arc_top B hw.1,arc_top B a⟩⟩

lemma different (B : Bad p) (e : G p v s) : C p v ≠ C p s := by
  have hv := (label B (incident e)).1.2.2.2.2
  have hs := (label B (incident (gs e))).1.2.2.2.1
  rw [mate_unique B (gs e)] at hs
  intro he
  rw [← he] at hs
  have := rpos p (C p v) (S p v)
  omega

lemma align (B : Bad p) (a : Arc p v w) (e : G p w t) : C p v = C p t := by
  have es := (worst a.1).1
  obtain ⟨pay,iso⟩ := label B (incident (gs e))
  have hw : R p t (C p t) < R p t w + m := by
    have := pay.1.2.2
    unfold D at this
    rwa [mate_unique B (gs e)] at this
  rcases cross B es e a.2.1 iso a.2.2 (.inr hw) with h|h|h
  · have hi := (label B a.1).2
    have he : C p v = w := h.1
    rw [he] at hi
    exact (hi t e).elim
  · have hi := (label B a.1).2
    have he : C p v = t := h.1
    rw [he] at hi
    exact (hi w (gs e)).elim
  · exact h

lemma no_arc (B : Bad p) (a : Arc p v w) (hw : w ∈ J p) : False := by
  have e := (worst a.1).1
  have f := (worst hw).1
  have same := align B a f
  rcases oriented B a.1 (incident (gs f)) (a.2.1.rev.step B f).rev with h|h
  · exact different B f ((align B h (gs f)).symm.trans same)
  · exact different B e (same.trans (align B h e))

lemma impossible (B : Bad p) : False := by
  have h3 := B.enough
  have iso (v : V m) : Iso p v := by
    by_contra hn
    have hv := memJ.mpr hn
    have sub : Top p v m ⊆ {S p v, C p v} := by
      intro w hw
      have h := memTop.mp hw
      by_cases first : R p v w = 1
      · exact mem_insert.mpr (.inl (rinj p v (first.trans (single_neighbor B hv).symm)))
      have ne : v ≠ w := by intro e;rw [← e,rself] at h;omega
      have a : Arc p v w := by
        have := rpos p v w
        have := single_neighbor B hv
        exact ⟨hv,two_far B (by omega) ne,by omega⟩
      have hi : Iso p w := Classical.byContradiction (fun he => no_arc B a (memJ.mpr he))
      have he := (fee_iso B a hi).2.2.1
      exact mem_insert.mpr (.inr (mem_singleton.mpr he.symm))
    have h := (card_le_card sub).trans (card_insert_le ..)
    rw [sizeTop _ _ (by omega),card_singleton] at h
    omega
  -- With no edge at all, a second choice is already good enough
  -- to protect the extra target of the single.
  obtain ⟨M,g⟩ := start_graph p
  obtain ⟨i,_⟩ := iso_exists B
  let x := X p i
  let y := (p.rank x).symm ⟨1,by omega⟩
  have he : R p x y = 2 := by simp [R,CompleteProfile.partnerRank,y]
  have hx : R p x i = 1 := free_first B g ((iso i).free g)
  have yi : i ≠ y := by intro e;rw [e] at hx;omega
  have xy : x ≠ y := by intro e;rw [← e,rself] at he;omega
  obtain ⟨L,iv,f,k,r⟩ := fill g.iv ((iso i).free g) ((iso x).free g) ((iso y).free g)
    (xne B.pos _ _).symm yi
  have h : R p x i + m ≤ R p x (L x) := (pressure_free B g iv f k).2.2
  rw [show L x = y from r xy,he,hx] at h
  omega

theorem odd_market (hm : 3 ≤ m) : stabilityThreshold (2*m+1) ≤ m := by
  apply stabilityThreshold_le (by omega)
  intro p
  by_contra hn
  apply impossible (p:=p)
  refine ⟨hm,fun M iv => ?_⟩
  let μ : Matching (V m) := ⟨Involutive.toPerm M iv,iv⟩
  by_contra hh
  apply hn
  refine ⟨μ,?_,?_⟩
  · intro i
    by_cases h : μ.val i = i
    · exact .inl h
    · exact .inr (Ne.symm h)
  · intro i j bl
    exact hh ⟨i,j,bl.1,bl.2.2.1,bl.2.2.2⟩

theorem solution :
    ¬ (∃ N₀ : ℕ, 3 ≤ N₀ ∧
      ∀ N ≥ N₀, Roommates.stabilityThreshold N = (N + 1) / 2) := by
  rintro ⟨n,hn,ht⟩
  have := odd_market hn
  rw [ht _ (by omega)] at this
  omega

end
end OpenProblemsAttempt

