import FormalConjectures.ErdosProblems.«785»

/-!
# Chen's sharp limsup bound for additive complements

Suppose the excess fails to diverge while the limsup is below 3/2.
From a nearly perfect prefix, extract short and long factors A, B. The
sums a+b and M-a+b each fill [0,L] up to a small error on the scale M.
Choose a period p in [M,2M] by testing the symmetric short factor with
cosines. The truncated sine sums at p and 2p force gaps in the long
factor. Counting at the end of one of the gaps contradicts the cap.

All estimates are finite. The small parameters in the last section
replace passage to a limiting distribution.
-/

open Erdos785
open Erdos785.erdos_785
open Erdos785.erdos_785.variants
open Filter Pointwise
open scoped Topology

namespace OpenProblemsAttempt

open Finset

set_option maxHeartbeats 1200000

private noncomputable def front (A : Finset ℕ) (x : ℝ) : ℝ :=
  ((A.filter (fun (a:ℕ) => (a:ℝ) ≤ x)).card:ℝ)

private def point785 (r : Bool) (M : ℕ) (z : ℕ × ℕ) : ℕ :=
  (if r then M - z.1 else z.1) + z.2

/-- A nearly filled interval of sums, also nearly filled on reflection in the short factor. -/
private structure Tile785 (c σ : ℝ) where
  A : Finset ℕ
  B : Finset ℕ
  M : ℕ
  L : ℕ
  pos : 0 < (M:ℝ)
  tiny : 1 ≤ σ*(M:ℝ)
  long : 3*M ≤ L
  shortA : ∀ a ∈ A, a ≤ M
  shortB : ∀ b ∈ B, M+b ≤ L
  full : ∀ r : Bool, ∃ G ⊆ A ×ˢ B, Set.InjOn (point785 r M) (↑G) ∧
    ((A ×ˢ B).card:ℝ) ≤ (G.card:ℝ) + σ*(M:ℝ) ∧
    (L:ℝ) + 1 ≤ (G.card:ℝ) + σ*(M:ℝ)
  cap : ∀ x : ℝ, (M:ℝ) ≤ x → (A.card:ℝ) * front B x ≤ c*x

private noncomputable def wav785 (p z : ℝ) : ℝ := Real.sin (2*Real.pi*z/p)
private noncomputable def cut785 (p z : ℝ) : ℝ := if 0 ≤ z then wav785 p z else 0
private noncomputable def waveSum (A : Finset ℕ) (m p q : ℝ) : ℝ :=
  ∑ a ∈ A, (cut785 p (q-a) + cut785 p (q-(m-a)))

private noncomputable def band785 (A : Finset ℕ) (q v r : ℝ) : ℝ :=
  ((A.filter fun (a:ℕ) => v-r ≤ q-(a:ℝ) ∧ q-(a:ℝ) ≤ v+r).card:ℝ)

private structure GoodPeriod (A : Finset ℕ) (m p : ℝ) : Prop where
  lo : m ≤ p
  hi : p ≤ 2*m
  nonneg : ∀ q : ℝ, q ≤ m → 0 ≤ waveSum A m p q
  low : ∀ q u η : ℝ, 0 < η → η ≤ u/2 → u*m ≤ q → q ≤ m-u*m →
    η * front A (u*m/2) ≤ waveSum A m p q +
      η * (band785 A q (p/2) (η*m) + band785 A (m-q) (p/2) (η*m))
  early : (∀ q : ℝ, m ≤ q → waveSum A m p q = 0) ∨
    p = m ∧ ∀ y u : ℝ, 0 ≤ y → y ≤ m → 0 < u →
      -(16*u*A.card) - (if u*m ≤ m-y ∧ m-y ≤ m-u*m then 2*(A.card:ℝ) else 0) ≤
        waveSum A m p (2*m-y)

/-- Each collision of reflected sums crosses to a collision of ordinary sums.
Remove the product of the two projections of the exceptional pairs. -/
private theorem almost_injective785 (P Q : Finset ℕ) (N L C : ℕ)
    (hcover : ∀ n : ℕ, N ≤ n → n ≤ L → ∃ a ∈ P, ∃ b ∈ Q, a+b=n)
    (hcard : P.card*Q.card ≤ L+C) :
    L+1 ≤ P.card*Q.card + N ∧
    (∀ U ⊆ P ×ˢ Q, (∀ z ∈ U, L < z.1+z.2) → U.card ≤ N+C) ∧
    ∀ (P' Q' : Finset ℕ), P' ⊆ P → Q' ⊆ Q → ∀ M : ℕ, (∀ a ∈ P', a ≤ M) →
      ∀ r : Bool, ∃ G ⊆ P' ×ˢ Q', Set.InjOn (point785 r M) (↑G) ∧
        (P' ×ˢ Q').card ≤ G.card + (2*(N+C))^2 := by
  let f : ℕ × ℕ → ℕ := fun z => z.1+z.2
  let S := P ×ˢ Q
  have hs : Set.SurjOn f (↑S) (↑(Icc N L)) := by
    intro n hn
    obtain ⟨hN,hL⟩ := mem_Icc.mp hn
    obtain ⟨a,ha,b,hb,e⟩ := hcover n hN hL
    exact ⟨(a,b), mem_product.mpr ⟨ha,hb⟩,e⟩
  obtain ⟨V,hV,hi,he⟩ := exists_subset_injOn_image_eq_of_surjOn _ _ hs
  have hv : V ⊆ S := fun _ h => hV h
  have hv' := card_image_of_injOn hi
  rw [he, Nat.card_Icc] at hv'
  have hsc : S.card = P.card*Q.card := card_product ..
  have hvc := card_le_card hv
  let R := S \ V
  have hr : R.card ≤ N+C := by
    unfold R
    rw [card_sdiff_of_subset hv]
    omega
  refine ⟨by omega, ?_, ?_⟩
  · intro U hU hu
    apply le_trans _ hr
    apply card_le_card
    intro z hz
    refine mem_sdiff.mpr ⟨hU hz, fun h => ?_⟩
    have hh := mem_image_of_mem f h
    rw [he] at hh
    exact (hu z hz).not_ge (mem_Icc.mp hh).2
  let D := V.filter fun z => f z ∈ R.image f
  let E := R ∪ D
  have hD : D.card ≤ R.card := by
    refine (card_le_card_of_injOn f (t := R.image f) ?_ ?_).trans card_image_le
    · intro z hz
      exact (mem_filter.mp hz).2
    · exact hi.mono (fun _ hz => (mem_filter.mp hz).1)
  have hE : E.card ≤ 2*(N+C) := by
    have := card_union_le R D
    unfold E
    omega
  have collision {x y : ℕ × ℕ} (hx : x ∈ S) (hy : y ∈ S)
      (eq : f x = f y) (ne : x ≠ y) : x ∈ E := by
    by_cases hvx : x ∈ V
    · have hvy : y ∉ V := fun hvy => ne (hi hvx hvy eq)
      have hry : y ∈ R := mem_sdiff.mpr ⟨hy,hvy⟩
      exact mem_union_right _ (mem_filter.mpr ⟨hvx, eq.symm ▸ mem_image_of_mem f hry⟩)
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hx,hvx⟩)
  intro P' Q' hP hQ M hM r
  let Z := E.image Prod.fst ×ˢ E.image Prod.snd
  have hz : Z.card ≤ (2*(N+C))^2 := by
    rw [pow_two]
    unfold Z
    rw [card_product]
    exact Nat.mul_le_mul (card_image_le.trans hE) (card_image_le.trans hE)
  refine ⟨(P' ×ˢ Q') \ Z, sdiff_subset, ?_, ?_⟩
  · rintro ⟨a,b⟩ hx ⟨d,e⟩ hy hh
    obtain ⟨hx,hxz⟩ := mem_sdiff.mp hx
    obtain ⟨hy,_⟩ := mem_sdiff.mp hy
    obtain ⟨ha,hb⟩ := mem_product.mp hx
    obtain ⟨hd,he⟩ := mem_product.mp hy
    have haM := hM a ha
    have hdM := hM d hd
    by_contra hne
    have hdif : a ≠ d := by
      simp only [point785] at hh
      simp only [Prod.mk.injEq] at hne
      split_ifs at hh <;> omega
    have hpq {a b : ℕ} (h₁ : a ∈ P') (h₂ : b ∈ Q') : (a,b) ∈ S :=
      mem_product.mpr ⟨hP h₁,hQ h₂⟩
    apply hxz
    cases r
    · have haE := collision (hpq ha hb) (hpq hd he) (by exact hh) hne
      exact mem_product.mpr ⟨mem_image_of_mem Prod.fst haE,mem_image_of_mem Prod.snd haE⟩
    · simp only [point785, if_true] at hh
      have hf : f (a,e) = f (d,b) := by change a+e=d+b; omega
      have hn : (a,e) ≠ (d,b) := by simp [hdif]
      have haE := collision (hpq ha he) (hpq hd hb) hf hn
      have hbE := collision (hpq hd hb) (hpq ha he) hf.symm hn.symm
      exact mem_product.mpr ⟨mem_image_of_mem Prod.fst (a := (a,e)) haE,
        mem_image_of_mem Prod.snd (a := (d,b)) hbE⟩
  · have hsub : P' ×ˢ Q' ⊆ ((P' ×ˢ Q') \ Z) ∪ Z := by
      intro z h
      by_cases hh : z ∈ Z
      · exact mem_union_right _ hh
      · exact mem_union_left _ (mem_sdiff.mpr ⟨h,hh⟩)
    exact (card_le_card hsub).trans ((card_union_le ..).trans (Nat.add_le_add_left hz _))

private theorem front_all785 (P : Finset ℕ) {M : ℕ} (hP : ∀ a ∈ P, a ≤ M)
    (x : ℝ) (hx : (M:ℝ) ≤ x) : front P x = P.card := by
  unfold front
  rw [filter_true_of_mem]
  intro a ha
  exact le_trans (Nat.cast_le.mpr (hP a ha)) hx

private theorem front_nat785 (P : Finset ℕ) (y : ℕ) :
    front P y = ((P.filter fun a : ℕ => a ≤ y).card:ℝ) := by
  simp [front]

private theorem trim785 (P Q : Finset ℕ) (M L d : ℕ)
    (hp : ∃ a ∈ P, M ≤ a)
    (h : ∀ U ⊆ P ×ˢ Q, (∀ z ∈ U, L < z.1+z.2) → U.card ≤ d) :
    Q.card ≤ (Q.filter fun b : ℕ => b ≤ L-M).card + d := by
  obtain ⟨a,ha,haM⟩ := hp
  let R := Q.filter fun b => ¬ b ≤ L-M
  have hh : (({a} : Finset ℕ) ×ˢ R).card ≤ d := by
    apply h
    · rintro ⟨x,y⟩ hxy
      obtain ⟨hx,hy⟩ := mem_product.mp hxy
      simp only [mem_singleton] at hx
      exact mem_product.mpr ⟨by simpa [hx],(mem_filter.mp hy).1⟩
    · rintro ⟨x,y⟩ hxy
      obtain ⟨hx,hy⟩ := mem_product.mp hxy
      have := (mem_filter.mp hy).2
      simp only [mem_singleton] at hx
      omega
  rw [card_product,card_singleton,one_mul] at hh
  have hsub : Q ⊆ (Q.filter fun b => b ≤ L-M) ∪ R := by
    intro b hb
    by_cases hl : b ≤ L-M
    · exact mem_union_left _ (mem_filter.mpr ⟨hb,hl⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hb,hl⟩)
  exact (card_le_card hsub).trans ((card_union_le ..).trans (Nat.add_le_add_left hh _))

private theorem choose_scale785 (N C X : ℕ) (α σ : ℝ) (ha : 0 < α) (hs : 0 < σ) :
    ∃ K : ℕ, X+(N+C)+1 < K ∧ ((N+C:ℕ):ℝ) ≤ α/8*K ∧ ((N+C:ℕ):ℝ) ≤ σ/4*K ∧
      (((2*(N+C))^2 + N + 1:ℕ):ℝ) ≤ σ/2*K := by
  let d := N+C
  obtain ⟨K,hK⟩ := exists_nat_gt
    (max (max (((X+d+1:ℕ):ℝ)) ((d:ℝ)/(α/8)))
      (max ((d:ℝ)/(σ/4)) ((((2*d)^2+N+1:ℕ):ℝ)/(σ/2))))
  simp only [max_lt_iff] at hK
  obtain ⟨⟨h₁,h₂⟩,h₃,h₄⟩ := hK
  refine ⟨K, by exact_mod_cast h₁, ?_, ?_, ?_⟩
  · rw [mul_comm]; exact ((div_lt_iff₀ (by positivity : 0 < α/8)).mp h₂).le
  · rw [mul_comm]; exact ((div_lt_iff₀ (by positivity : 0 < σ/4)).mp h₃).le
  · rw [mul_comm (σ/2)]; exact ((div_lt_iff₀ (by positivity : 0 < σ/2)).mp h₄).le

/-- The shorter maximum M defines the scale. Discard large elements of the other
factor, losing at most a bounded number of elements. The cap forces 3M ≤ L. -/
private theorem finite_tile785 (N C X : ℕ) (c σ : ℝ)
    (hc : 0 < c) (hc' : c < 3/2) (hs : 0 < σ) :
    ∃ K : ℕ, 0 < K ∧ ∀ (P Q : Finset ℕ) (M L : ℕ),
      M ∈ P → (∀ a ∈ P, a ≤ M) → (∃ b ∈ Q, M ≤ b) →
      K ≤ M → M ≤ L → K ≤ P.card → (K:ℝ) ≤ front Q M →
      (∀ n : ℕ, N ≤ n → n ≤ L → ∃ a ∈ P, ∃ b ∈ Q, a+b=n) →
      P.card*Q.card ≤ L+C →
      (∀ x : ℝ, (X:ℝ) ≤ x → front P x * front Q x ≤ c*x) →
      Nonempty (Tile785 c σ) := by
  let α := 1-2*c/3
  have ha : 0 < α := by unfold α; linarith
  obtain ⟨K,hK,hK₁,hK₂,hK₃⟩ := choose_scale785 N C X α σ ha hs
  refine ⟨K, by omega, ?_⟩
  intro P Q M L hM haM hbM hKM hML hKP hKQ hcov hcard hcap
  let Y := L-M
  let P' := P.filter fun a => a ≤ Y
  let Q' := Q.filter fun b => b ≤ Y
  obtain ⟨hl,ho,hi⟩ := almost_injective785 P Q N L C hcov hcard
  have htQ : Q.card ≤ Q'.card + (N+C) := trim785 P Q M L _ ⟨M,hM,le_rfl⟩ ho
  have htP : P.card ≤ P'.card + (N+C) := by
    apply trim785 Q P M L _ hbM
    intro U hU h
    have h' : (U.image Prod.swap).card ≤ N+C := by
      apply ho
      · intro z hz
        obtain ⟨⟨a,b⟩,h,m⟩ := mem_image.mp hz
        obtain ⟨ha,hb⟩ := mem_product.mp (hU h)
        rw [← m]
        exact mem_product.mpr ⟨hb,ha⟩
      · intro z hz
        obtain ⟨⟨a,b⟩,hu,e⟩ := mem_image.mp hz
        rw [← e]
        simpa [add_comm] using h _ hu
    rwa [card_image_of_injective _ Prod.swap_injective] at h'
  have hQ' : Q'.card ≤ Y+1 := by
    have hsub : Q' ⊆ range (Y+1) := fun _ hb => mem_range.mpr
      (Nat.lt_succ_of_le (mem_filter.mp hb).2)
    exact (card_le_card hsub).trans_eq (card_range _)
  have hkq : K ≤ Q.card := by
    refine Nat.cast_le (α := ℝ) |>.mp (hKQ.trans ?_)
    unfold front
    exact Nat.cast_le.mpr (card_filter_le ..)
  have hXY : X ≤ Y := by omega
  have hXM : X ≤ M := by omega
  have hshort : (P'.card:ℝ)*Q'.card ≤ c*Y := by
    have hh := hcap Y (Nat.cast_le.mpr hXY)
    rwa [front_nat785, front_nat785] at hh
  have hreal : (P.card:ℝ)*Q.card ≤ 2*L := by
    exact_mod_cast hcard.trans (show L+C ≤ 2*L by omega)
  have hloss (z w : ℕ) (hw : K ≤ w) (hzw : (z:ℝ)*w ≤ 2*L) :
      (((N+C)*z:ℕ):ℝ) ≤ α/4*L := by
    rw [Nat.cast_mul]
    have h := hK₁.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hw) (by positivity))
    nlinarith only [mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α := ℝ) z),
      mul_le_mul_of_nonneg_left hzw ha.le]
  have hnp : (N:ℝ) ≤ α/4*L := by
    have hk : (K:ℝ) ≤ L := Nat.cast_le.mpr (hKM.trans hML)
    rw [Nat.cast_add] at hK₁
    nlinarith [Nat.cast_nonneg (α := ℝ) C, Nat.cast_nonneg (α := ℝ) L]
  have hn : L+1 ≤ P'.card*Q'.card + (N+C)*P.card + (N+C)*Q.card + N := by
    have hp := card_filter_le P (fun a => a ≤ Y)
    change P'.card ≤ P.card at hp
    nlinarith only [hl, Nat.mul_le_mul_right Q.card htP, Nat.mul_le_mul_left P'.card htQ,
      Nat.mul_le_mul_left (N+C) hp]
  have hlong : 3*M ≤ L := by
    have hn' : (L:ℝ)+1 ≤ (P'.card:ℝ)*Q'.card + (((N+C)*P.card:ℕ):ℝ) +
        (((N+C)*Q.card:ℕ):ℝ) + N := by exact_mod_cast hn
    have hpp := hloss _ _ hkq hreal
    have hqq := hloss Q.card P.card hKP (by rwa [mul_comm])
    have hy : (Y:ℝ)+M=L := by exact_mod_cast (show Y+M=L by unfold Y; omega)
    have hh : (L:ℝ) ≤ c*Y + α*L := by
      nlinarith only [hn', hpp, hqq, hnp, hshort,
        mul_nonneg ha.le (Nat.cast_nonneg (α := ℝ) L)]
    unfold α at hh
    have h₀ : (3:ℝ)*M ≤ L := by
      apply le_of_mul_le_mul_left _ hc
      nlinarith only [hh, congrArg (fun x : ℝ => c*x) hy]
    exact_mod_cast h₀
  have hself := hcap M (Nat.cast_le.mpr hXM)
  rw [front_all785 P haM _ le_rfl] at hself
  have hd : (((N+C)*P.card:ℕ):ℝ) ≤ σ/2*M := by
    rw [Nat.cast_mul]
    have hh := hK₂.trans (mul_le_mul_of_nonneg_left hKQ (by positivity))
    have hm : c*M ≤ 2*(M:ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    nlinarith only [mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg (α := ℝ) P.card),
      mul_le_mul_of_nonneg_left (hself.trans hm) hs.le]
  have hg := hK₃.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hKM) (by positivity))
  have he : (((2*(N+C))^2:ℕ):ℝ) + N + 1 ≤ σ/2*M := by
    simpa only [Nat.cast_add,Nat.cast_one] using hg
  have hm : 0 < (M:ℝ) := by exact_mod_cast (show 0 < M by omega)
  refine ⟨⟨P,Q',M,L,hm,?_,hlong,haM,?_,?_,?_⟩⟩
  · linarith [Nat.cast_nonneg (α := ℝ) ((2*(N+C))^2), Nat.cast_nonneg (α := ℝ) N]
  · intro b hb
    have hb' : b ≤ L-M := (mem_filter.mp hb).2
    omega
  · intro r
    obtain ⟨G,hG,hinj,hclose⟩ := hi P Q' (Subset.refl _) (filter_subset ..) M haM r
    refine ⟨G,hG,hinj,?_,?_⟩
    · have ht : ((P ×ˢ Q').card:ℝ) ≤ G.card + (((2*(N+C))^2:ℕ):ℝ) := by exact_mod_cast hclose
      linarith [Nat.cast_nonneg (α := ℝ) N, mul_pos hs hm]
    · rw [card_product] at hclose
      have h : L+1 ≤ G.card + (2*(N+C))^2 + (N+C)*P.card + N := by
        nlinarith only [hl, hclose, Nat.mul_le_mul_left P.card htQ]
      have h' : (L:ℝ)+1 ≤ G.card + (((2*(N+C))^2:ℕ):ℝ) + (((N+C)*P.card:ℕ):ℝ) + N := by
        exact_mod_cast h
      linarith only [h',he,hd]
  · intro x hx
    have hh := hcap x ((Nat.cast_le.mpr hXM).trans hx)
    rw [front_all785 P haM x hx] at hh
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) hh
    unfold front
    exact Nat.cast_le.mpr (card_le_card (filter_subset_filter _ (filter_subset ..)))

private noncomputable def seg785 (A : Set ℕ) (L : ℕ) : Finset ℕ := by
  classical
  exact (Icc 1 L).filter fun a => a ∈ A

private theorem mem_seg785 {A : Set ℕ} {L a : ℕ} :
    a ∈ seg785 A L ↔ a ∈ A ∧ 1 ≤ a ∧ a ≤ L := by
  simp [seg785,and_comm,and_left_comm]

private theorem card_seg785 (A : Set ℕ) (L : ℕ) :
    (seg785 A L).card = counting A L := by
  have he : A ∩ Set.Icc 1 L = (↑(seg785 A L) : Set ℕ) := by
    ext a
    simp [mem_seg785]
  rw [counting, he, Set.ncard_coe_finset]

private theorem front_seg785 (A : Set ℕ) (L : ℕ) (x : ℝ) :
    front (seg785 A L) x ≤ counting A ⌊x⌋₊ := by
  rw [← card_seg785]
  unfold front
  apply Nat.cast_le.mpr
  apply card_le_card
  intro a ha
  obtain ⟨hm,hx⟩ := mem_filter.mp ha
  obtain ⟨ha,h1,_⟩ := mem_seg785.mp hm
  exact mem_seg785.mpr ⟨ha,h1,Nat.le_floor hx⟩

private theorem many_seg785 (A : Set ℕ) (hA : A.Infinite) (hA₀ : 0 ∉ A) (K : ℕ) :
    ∃ R : ℕ, ∀ L M : ℕ, R ≤ M → M ≤ L → (K:ℝ) ≤ front (seg785 A L) M := by
  obtain ⟨T,hT,hfin,hcard⟩ := hA.exists_subset_ncard_eq K
  obtain ⟨R,hR⟩ := hfin.bddAbove
  refine ⟨R,?_⟩
  intro L M hRM hML
  rw [← hcard, Set.ncard_eq_toFinset_card _ hfin, front_nat785]
  apply Nat.cast_le.mpr
  apply card_le_card
  intro a ha
  have hm := hfin.mem_toFinset.mp ha
  have haA := hT hm
  have ha0 : a ≠ 0 := by rintro rfl; contradiction
  have haM := (hR hm).trans hRM
  exact mem_filter.mpr ⟨mem_seg785.mpr ⟨haA,by omega,haM.trans hML⟩,haM⟩

/-- A bounded subsequence of excess values would give arbitrarily accurate finite covers. -/
private theorem extract785 {A B : Set ℕ}
    (hA : A.Infinite) (hB : B.Infinite) (hA₀ : 0 ∉ A) (hB₀ : 0 ∉ B)
    (h : IsAdditiveComplement A B)
    (hlim : limsup (fun x : ℕ => ((counting A x * counting B x : ℝ) / (x : ℝ) : EReal)) atTop
          < ((3 / 2 : ℝ) : EReal))
    (hfail : ¬ Tendsto (fun x : ℕ => (counting A x * counting B x : ℝ) - (x : ℝ)) atTop atTop) :
    ∃ c : ℝ, 0 < c ∧ c < 3/2 ∧ ∀ σ : ℝ, 0 < σ → Nonempty (Tile785 c σ) := by
  obtain ⟨b,hb,hb'⟩ := EReal.exists_between_coe_real hlim
  let c := max b 1
  have hc : 0 < c := lt_of_lt_of_le zero_lt_one (le_max_right ..)
  have hc' : c < 3/2 := max_lt (EReal.coe_lt_coe_iff.mp hb') (by norm_num)
  obtain ⟨X,hX⟩ := eventually_atTop.1 (eventually_lt_of_limsup_lt hb)
  have hcap (L : ℕ) (x : ℝ) (hx : ((X+1:ℕ):ℝ) ≤ x) :
      front (seg785 A L) x * front (seg785 B L) x ≤ c*x := by
    let n := ⌊x⌋₊
    have hn : X+1 ≤ n := Nat.le_floor hx
    have hn0 : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hn' : (n:ℝ) ≤ x := Nat.floor_le (by push_cast at hx; linarith)
    have h1 := EReal.coe_lt_coe_iff.mp (hX n (by omega))
    have h2 : (counting A n:ℝ)*counting B n ≤ c*n :=
      ((div_lt_iff₀ hn0).mp h1).le.trans (mul_le_mul_of_nonneg_right (le_max_left ..) hn0.le)
    have hB' : 0 ≤ front (seg785 B L) x := by unfold front; positivity
    exact (mul_le_mul (front_seg785 A L x) (front_seg785 B L x) hB' (by positivity)).trans
      (h2.trans (mul_le_mul_of_nonneg_left hn' hc.le))
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  rw [tendsto_atTop] at hfail
  push Not at hfail
  obtain ⟨w,hw⟩ := hfail
  obtain ⟨C,hC⟩ := exists_nat_gt w
  refine ⟨c,hc,hc',?_⟩
  intro σ hs
  obtain ⟨K,hK,H⟩ := finite_tile785 N C (X+1) c σ hc hc' hs
  obtain ⟨R₁,hR₁⟩ := many_seg785 A hA hA₀ K
  obtain ⟨R₂,hR₂⟩ := many_seg785 B hB hB₀ K
  obtain ⟨a,ha,ha'⟩ := hA.exists_gt (max K (max R₁ R₂))
  obtain ⟨d,hd,hd'⟩ := hB.exists_gt (max K (max R₁ R₂))
  obtain ⟨L,hL,he⟩ := frequently_atTop.mp hw (max a d)
  let P := seg785 A L
  let Q := seg785 B L
  have haP : a ∈ P := mem_seg785.mpr ⟨ha,by omega,by omega⟩
  have hdQ : d ∈ Q := mem_seg785.mpr ⟨hd,by omega,by omega⟩
  have hcov (n : ℕ) (hn : N ≤ n) (hn' : n ≤ L) :
      ∃ a ∈ P, ∃ b ∈ Q, a+b=n := by
    obtain ⟨a,ha,b,hb,e⟩ := hN n hn
    change a+b=n at e
    have ha0 : a ≠ 0 := by rintro rfl; contradiction
    have hb0 : b ≠ 0 := by rintro rfl; contradiction
    exact ⟨a,mem_seg785.mpr ⟨ha,by omega,by omega⟩,
      b,mem_seg785.mpr ⟨hb,by omega,by omega⟩,e⟩
  have hcard : P.card*Q.card ≤ L+C := by
    change (seg785 A L).card * (seg785 B L).card ≤ L+C
    rw [card_seg785, card_seg785]
    have hh : (counting A L:ℝ)*counting B L ≤ (L:ℝ)+C := by linarith
    exact_mod_cast hh
  let p := P.max' ⟨a,haP⟩
  let q := Q.max' ⟨d,hdQ⟩
  have hp : p ∈ P := max'_mem ..
  have hq : q ∈ Q := max'_mem ..
  have hmp : ∀ a ∈ P, a ≤ p := fun x hx => le_max' P x hx
  have hmq : ∀ b ∈ Q, b ≤ q := fun x hx => le_max' Q x hx
  have hap := hmp a haP
  have hdq := hmq d hdQ
  have hpL : p ≤ L := (mem_seg785.mp hp).2.2
  have hqL : q ≤ L := (mem_seg785.mp hq).2.2
  have hkp : K ≤ P.card := by
    have hh := hR₁ L p (by omega) hpL
    rwa [front_all785 P hmp _ le_rfl, Nat.cast_le] at hh
  have hkq : K ≤ Q.card := by
    have hh := hR₂ L q (by omega) hqL
    rwa [front_all785 Q hmq _ le_rfl, Nat.cast_le] at hh
  rcases le_total p q with hle | hle
  · exact H P Q p L hp hmp ⟨q,hq,hle⟩ (by omega) hpL hkp (hR₂ L p (by omega) hpL)
      hcov hcard (hcap L)
  · refine H Q P q L hq hmq ⟨p,hp,hle⟩ (by omega) hqL hkq (hR₁ L q (by omega) hqL)
      ?_ (by rwa [mul_comm]) ?_
    · intro n hn hn'
      obtain ⟨a,ha,b,hb,e⟩ := hcov n hn hn'
      exact ⟨b,hb,a,ha,(add_comm ..).trans e⟩
    · intro x hx
      rw [mul_comm]
      exact hcap L x hx

/- ## Testing the two covers by bounded functions -/
section Integrated785
variable {c σ : ℝ}

private theorem sum_cover785 (T : Tile785 c σ) (r : Bool) (f : ℕ → ℝ)
    {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hf : ∀ x, -u ≤ f x ∧ f x ≤ v) :
    (∑ z ∈ T.A ×ˢ T.B, f (point785 r T.M z)) ≤
      (∑ i ∈ range (T.L+1), f i) + (u+v)*σ*T.M := by
  obtain ⟨G,hG,hi,h₁,h₂⟩ := T.full r
  let μ := point785 r T.M
  let S := T.A ×ˢ T.B
  let I := range (T.L+1)
  let U := G.image μ
  have hU : U ⊆ I := by
    intro i hi
    obtain ⟨⟨a,b⟩,hz,e⟩ := mem_image.mp hi
    obtain ⟨ha,hb⟩ := mem_product.mp (hG hz)
    have ha' := T.shortA a ha
    have hb' := T.shortB b hb
    unfold μ point785 at e
    rw [← e]
    apply mem_range.mpr
    simp only
    split_ifs <;> omega
  have huc : U.card = G.card := card_image_of_injOn hi
  have hS : ((S \ G).card:ℝ) ≤ σ*T.M := by
    rw [card_sdiff_of_subset hG,Nat.cast_sub (card_le_card hG)]
    linarith only [h₁]
  have hI : ((I \ U).card:ℝ) ≤ σ*T.M := by
    rw [card_sdiff_of_subset hU, Nat.cast_sub (card_le_card hU), huc]
    unfold I
    rw [card_range,Nat.cast_add,Nat.cast_one]
    linarith only [h₂]
  have hs : (∑ z ∈ S \ G, f (μ z)) ≤ (σ*T.M)*v := by
    calc
      _ ≤ ∑ _ ∈ S \ G, v := sum_le_sum fun _ _ => (hf _).2
      _ ≤ _ := by rw [sum_const,nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right hS hv
  have hlow : -(σ*T.M)*u ≤ ∑ i ∈ I \ U, f i := by
    calc
      _ ≤ ∑ _ ∈ I \ U, -u := by
        rw [sum_const,nsmul_eq_mul]
        nlinarith only [mul_le_mul_of_nonneg_right hI hu]
      _ ≤ _ := sum_le_sum fun _ _ => (hf _).1
  have he : (∑ i ∈ U, f i) = ∑ z ∈ G, f (μ z) := sum_image hi
  have hpart : (∑ z ∈ S \ G, f (μ z)) + ∑ z ∈ G, f (μ z) = ∑ z ∈ S, f (μ z) :=
    sum_sdiff hG
  have hip : (∑ i ∈ I \ U, f i) + ∑ i ∈ U, f i = ∑ i ∈ I, f i := sum_sdiff hU
  change (∑ z ∈ S, f (μ z)) ≤ (∑ i ∈ I, f i) + (u+v)*σ*T.M
  linarith only [he,hpart,hip,hs,hlow]

private theorem interval_card785 (L : ℕ) (x y : ℝ) (hx : x ≤ y) :
    (((range (L+1)).filter (fun j : ℕ => x ≤ (j:ℝ) ∧ (j:ℝ) ≤ y)).card:ℝ) ≤ y-x+1 := by
  let D := (range (L+1)).filter (fun j : ℕ => x ≤ (j:ℝ) ∧ (j:ℝ) ≤ y)
  by_cases h : D.Nonempty
  · let a := D.min' h
    let b := D.max' h
    have haa := (mem_filter.mp (show a ∈ D from D.min'_mem h)).2.1
    have hbb := (mem_filter.mp (show b ∈ D from D.max'_mem h)).2.2
    have hs : D ⊆ Icc a b := by
      intro j hj
      exact mem_Icc.mpr ⟨min'_le _ _ hj,le_max' _ _ hj⟩
    have hcard := card_le_card hs
    rw [Nat.card_Icc] at hcard
    have hab : a ≤ b := min'_le _ _ (D.max'_mem h)
    have h' : (D.card:ℝ)+a ≤ (b:ℝ)+1 := by
      exact_mod_cast (show D.card + a ≤ b+1 by omega)
    change (D.card:ℝ) ≤ _
    linarith only [haa,hbb,h']
  · change (D.card:ℝ) ≤ _
    rw [not_nonempty_iff_eq_empty.mp h,card_empty,Nat.cast_zero]
    linarith

private theorem interval_upper785 (T : Tile785 c σ) (r : Bool) (x y : ℝ) (hx : x ≤ y) :
    (∑ z ∈ T.A ×ˢ T.B,
      if x ≤ (point785 r T.M z:ℝ) ∧ (point785 r T.M z:ℝ) ≤ y then (1:ℝ) else 0) ≤
      y-x+2*σ*T.M := by
  let f := fun j : ℕ => if x ≤ (j:ℝ) ∧ (j:ℝ) ≤ y then (1:ℝ) else 0
  have h := sum_cover785 T r f (u := 0) (v := 1) le_rfl zero_le_one
    (fun _ => by unfold f; split_ifs <;> norm_num)
  apply h.trans
  unfold f
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  linarith only [interval_card785 T.L x y hx, T.tiny]

private theorem pair_lower (T : Tile785 c σ) (x : ℝ) (hx : 0 ≤ x) (hxL : x ≤ T.L) :
    x ≤ front T.A x * front T.B x + σ * T.M := by
  let f := fun j : ℕ => if (j:ℝ) ≤ x then (-1:ℝ) else 0
  have h := sum_cover785 T false f (u := 1) (v := 0) zero_le_one le_rfl
    (fun _ => by unfold f; split_ifs <;> norm_num)
  let S := (T.A ×ˢ T.B).filter (fun z : ℕ × ℕ => (point785 false T.M z:ℝ) ≤ x)
  let D := (range (T.L+1)).filter (fun j : ℕ => (j:ℝ) ≤ x)
  have hs : S ⊆ T.A.filter (fun a : ℕ => (a:ℝ) ≤ x) ×ˢ
      T.B.filter (fun b : ℕ => (b:ℝ) ≤ x) := by
    rintro ⟨a,b⟩ hz
    obtain ⟨hz,hm⟩ := mem_filter.mp hz
    obtain ⟨ha,hb⟩ := mem_product.mp hz
    simp [point785] at hm
    exact mem_product.mpr ⟨mem_filter.mpr ⟨ha,by linarith [Nat.cast_nonneg (α:=ℝ) b]⟩,
      mem_filter.mpr ⟨hb,by linarith [Nat.cast_nonneg (α:=ℝ) a]⟩⟩
  have hd : range (⌊x⌋₊+1) ⊆ D := by
    intro i hi
    have hi' := Nat.lt_succ_iff.mp (mem_range.mp hi)
    have hh := (Nat.cast_le.mpr hi').trans (Nat.floor_le hx)
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.cast_le.mp (hh.trans hxL))),hh⟩
  have hsc : (S.card:ℝ) ≤ front T.A x*front T.B x := by
    unfold front
    rw [← Nat.cast_mul, ← card_product]
    exact Nat.cast_le.mpr (card_le_card hs)
  have hdc : (⌊x⌋₊:ℝ)+1 ≤ (D.card:ℝ) := by
    have := card_le_card hd
    rw [card_range] at this
    exact_mod_cast this
  unfold f at h
  rw [← sum_filter, ← sum_filter, sum_const, sum_const,nsmul_eq_mul,nsmul_eq_mul] at h
  change (S.card:ℝ)*(-1) ≤ (D.card:ℝ)*(-1) + (1+0)*σ*T.M at h
  linarith only [h, hsc, hdc, Nat.lt_floor_add_one x]

/-- Each band has width 2ηM in one of the two covers. -/
private theorem bands_upper (T : Tile785 c σ) (p t η : ℝ)
    (he : 0 < η) :
    (∑ b ∈ T.B, (band785 T.A (t-b) (p/2) (η*T.M) +
      band785 T.A ((T.M:ℝ)-(t-b)) (p/2) (η*T.M))) ≤ (4*η + 4*σ)*T.M := by
  have hm := T.pos
  have h₁ := interval_upper785 T false (t-p/2-η*T.M) (t-p/2+η*T.M)
    (by nlinarith)
  have h₂ := interval_upper785 T true (t+p/2-η*T.M) (t+p/2+η*T.M)
    (by nlinarith)
  rw [sum_product_right] at h₁ h₂
  have h := add_le_add h₁ h₂
  rw [← sum_add_distrib] at h
  refine le_trans ?_ (h.trans (by linarith))
  apply sum_le_sum
  intro b _
  rw [← sum_add_distrib]
  have f (x : ℝ) : band785 T.A x (p/2) (η*T.M) =
      ∑ a ∈ T.A, if p/2-η*T.M ≤ x-(a:ℝ) ∧ x-(a:ℝ) ≤ p/2+η*T.M then (1:ℝ) else 0 := by
    rw [band785, ← sum_filter, sum_const, nsmul_eq_mul,mul_one]
  rw [f,f,← sum_add_distrib]
  apply sum_le_sum
  intro a ha
  simp only [point785, Bool.false_eq_true, if_false, if_true, Nat.cast_add, Nat.cast_sub (T.shortA a ha)]
  apply le_of_eq
  congr 1
  · apply if_congr _ rfl rfl
    constructor <;> rintro ⟨h,h'⟩ <;> constructor <;> linarith
  · apply if_congr _ rfl rfl
    constructor <;> rintro ⟨h,h'⟩ <;> constructor <;> linarith

/-- Pair the integer samples on opposite sides of a whole number of periods. -/
private theorem wave_interval785 (L : ℕ) (p t : ℝ) (hp : 1 ≤ p)
    (ht : t = p ∨ t = 2*p) (htL : t ≤ L) :
    (∑ i ∈ range (L+1), cut785 p (t-i)) ≤ 20 := by
  let m := ⌊t⌋₊
  have hp0 : 0 < p := by linarith
  have ht0 : 0 ≤ t := by rcases ht with h|h <;> linarith
  have hm : (m:ℝ) ≤ t := Nat.floor_le ht0
  have hm' : t < (m:ℝ)+1 := Nat.lt_floor_add_one t
  have hmL : m ≤ L := Nat.cast_le.mp (hm.trans htL)
  have he : (∑ i ∈ range (L+1), cut785 p (t-i)) =
      ∑ i ∈ range (m+1), wav785 p (t-i) := by
    rw [← sum_subset (s₁ := range (m+1)) (s₂ := range (L+1))
      (range_mono (Nat.succ_le_succ hmL))]
    · apply sum_congr rfl
      intro i hi
      have hi' : (i:ℝ) ≤ m := Nat.cast_le.mpr (Nat.lt_succ_iff.mp (mem_range.mp hi))
      exact if_pos (by linarith)
    · intro i _ hi
      have hi' : (m:ℝ)+1 ≤ i := by
        exact_mod_cast Nat.le_of_not_gt (mt mem_range.mpr hi)
      exact if_neg (by linarith)
  rw [he]
  have hsym (z : ℝ) : wav785 p (t-z) = -wav785 p z := by
    unfold wav785
    rcases ht with h | h
    · rw [h, show 2*Real.pi*(p-z)/p = 2*Real.pi - 2*Real.pi*z/p by field_simp]
      exact Real.sin_two_pi_sub _
    · rw [h, show 2*Real.pi*(2*p-z)/p = 2*Real.pi - 2*Real.pi*z/p + 2*Real.pi by
        field_simp; ring, Real.sin_add_two_pi]
      exact Real.sin_two_pi_sub _
  let f : ℕ → ℝ := fun i => wav785 p (t-i)
  have hsum : (∑ i ∈ range (m+1), (f i + f (m+1-1-i))) ≤
      ∑ _ ∈ range (m+1), (8/p) := by
    apply sum_le_sum
    intro i hi
    have hi' := Nat.lt_succ_iff.mp (mem_range.mp hi)
    unfold f
    rw [hsym (i:ℝ),Nat.add_sub_cancel, Nat.cast_sub hi']
    let a := 2*Real.pi*(t-((m:ℝ)-i))/p
    let b := 2*Real.pi*i/p
    have ha := (le_abs_self _).trans (Real.abs_sin_sub_sin_le a b)
    have hb : |a-b| ≤ 8/p := by
      rw [show a-b = (2*Real.pi*(t-m))/p by unfold a b; ring]
      rw [abs_of_nonneg (by have := Real.pi_pos; have := sub_nonneg.mpr hm; positivity)]
      apply div_le_div_of_nonneg_right _ hp0.le
      nlinarith [Real.pi_pos,Real.pi_le_four]
    change -Real.sin b + Real.sin a ≤ _
    linarith only [ha,hb]
  rw [sum_add_distrib, sum_range_reflect, sum_const,card_range,nsmul_eq_mul,
    Nat.cast_add,Nat.cast_one] at hsum
  have hmp : (m:ℝ)+1 ≤ 3*p := by rcases ht with h|h <;> linarith
  have hl : ((m:ℝ)+1)*(8/p) ≤ 24 := by
    rw [← mul_div_assoc]
    exact (div_le_iff₀ hp0).mpr (by linarith)
  change (∑ i ∈ range (m+1), f i) ≤ 20
  linarith only [hsum,hl]

private theorem wave_upper (T : Tile785 c σ) (p t : ℝ)
    (hp : (T.M:ℝ) ≤ p) (ht : t = p ∨ t = 2*p) (htL : t ≤ T.L) :
    (∑ b ∈ T.B, waveSum T.A T.M p (t-b)) ≤ 100 * σ * T.M := by
  let f := fun i : ℕ => cut785 p (t-i)
  have hf (i : ℕ) : -1 ≤ f i ∧ f i ≤ 1 := by
    unfold f cut785 wav785
    split_ifs
    · exact abs_le.mp (Real.abs_sin_le_one _)
    · norm_num
  have hm : (1:ℝ) ≤ T.M := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr
    (Nat.ne_of_gt (Nat.cast_pos.mp T.pos)))
  have hi := wave_interval785 T.L p t (hm.trans hp) ht htL
  have h (r : Bool) : (∑ z ∈ T.A ×ˢ T.B, f (point785 r T.M z)) ≤ 22*σ*T.M := by
    refine (sum_cover785 T r f zero_le_one zero_le_one hf).trans ?_
    unfold f
    linarith only [hi,T.tiny]
  have h' := add_le_add (h false) (h true)
  rw [← sum_add_distrib, sum_product_right] at h'
  apply le_trans _ (h'.trans (by linarith [T.tiny]))
  apply sum_le_sum
  intro b _
  apply sum_le_sum
  intro a ha
  simp only [f,point785, Bool.false_eq_true, if_false, if_true,
    Nat.cast_add, Nat.cast_sub (T.shortA a ha)]
  rw [show t-b-a = t-((a:ℝ)+b) by ring,
      show t-b-((T.M:ℝ)-a) = t-(((T.M:ℝ)-a)+b) by ring]

end Integrated785

/- ## A period for the symmetric short factor -/
section Period785

private noncomputable def cosSum785 (A : Finset ℕ) (m p : ℝ) : ℝ :=
  ∑ a ∈ A, Real.cos (2*Real.pi*((a:ℝ)-m/2)/p)

private theorem wave_pos785 {p z : ℝ} (hp : 0 < p) (hz : 0 ≤ z) (hz' : z ≤ p/2) :
    0 ≤ wav785 p z := by
  apply Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
  rw [div_le_iff₀ hp]
  nlinarith only [mul_le_mul_of_nonneg_left hz' Real.pi_pos.le]

private theorem wave_lower785 {p z m η : ℝ} (hp : 0 < p) (hp' : p ≤ 2*m) (he : 0 < η)
    (hz : η*m ≤ z) (hz' : z ≤ p/2-η*m) :
    η ≤ wav785 p z := by
  have hm : 0 < m := by linarith
  have hπ := Real.pi_pos
  have hlow (x : ℝ) (hx : η*m ≤ x) (hx' : x ≤ p/4) :
      η ≤ wav785 p x := by
    have hx0 := (mul_pos he hm).trans_le hx
    have hxπ : 2*Real.pi*x/p ≤ Real.pi/2 := by
      rw [div_le_iff₀ hp]
      nlinarith only [mul_le_mul_of_nonneg_left hx' hπ.le]
    have h := Real.mul_le_sin (by positivity) hxπ
    apply le_trans _ h
    rw [show 2/Real.pi * (2*Real.pi*x/p) = 4*x/p by field_simp; ring]
    rw [le_div_iff₀ hp]
    nlinarith only [mul_le_mul_of_nonneg_left hp' he.le, hx,mul_pos he hm]
  rcases le_total z (p/4) with h|h
  · exact hlow _ hz h
  · have hl := hlow (p/2-z) (by linarith) (by linarith)
    unfold wav785 at *
    rwa [show 2*Real.pi*(p/2-z)/p = Real.pi-2*Real.pi*z/p by field_simp,
      Real.sin_pi_sub] at hl

private theorem cut_nonneg785 {p z : ℝ} (hp : 0 < p) (hz : z ≤ p/2) :
    0 ≤ cut785 p z := by
  unfold cut785
  split_ifs with h
  · exact wave_pos785 hp h hz
  · exact le_rfl

private theorem cut_flip785 (p z : ℝ) :
    cut785 p z = cut785 p (-z) + wav785 p z := by
  have hw : wav785 p (-z) = -wav785 p z := by
    unfold wav785
    rw [mul_neg,neg_div,Real.sin_neg]
  unfold cut785
  rw [hw]
  split_ifs with h h' h'
  · have : z = 0 := by linarith
    simp [this,wav785]
  · simp
  · ring
  · linarith

/-- Reflection converts the contribution of omitted sines into a second truncated sum. -/
private theorem wave_flip785 (A : Finset ℕ) (m p q : ℝ) :
    waveSum A m p q = waveSum A m p (m-q) + 2*wav785 p (q-m/2)*cosSum785 A m p := by
  rw [waveSum,waveSum,cosSum785,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro a _
  rw [cut_flip785 p (q-a), cut_flip785 p (q-(m-a)),
      show -(q-(a:ℝ)) = m-q-(m-a) by ring,
      show -(q-(m-a)) = m-q-(a:ℝ) by ring]
  unfold wav785
  rw [show 2*Real.pi*(q-(a:ℝ))/p = 2*Real.pi*(q-m/2)/p - 2*Real.pi*(a-m/2)/p by ring,
      show 2*Real.pi*(q-(m-(a:ℝ)))/p = 2*Real.pi*(q-m/2)/p + 2*Real.pi*(a-m/2)/p by ring,
      Real.sin_sub, Real.sin_add]
  ring

private theorem wave_full785 (A : Finset ℕ) {m p q : ℝ}
    (hA : ∀ a ∈ A, (a:ℝ) ≤ m) (hq : m ≤ q) :
    waveSum A m p q = 2*wav785 p (q-m/2)*cosSum785 A m p := by
  have hz (x : ℝ) (hx : x ≤ 0) : cut785 p x = 0 := by
    rcases hx.eq_or_lt with e | h
    · simp [e, cut785, wav785]
    · exact if_neg (not_le.mpr h)
  rw [wave_flip785]
  have hv : waveSum A m p (m-q) = 0 := by
    apply sum_eq_zero
    intro a ha
    rw [hz _ (by linarith [Nat.cast_nonneg (α:=ℝ) a]), hz _ (by linarith [hA a ha]),add_zero]
  rw [hv, zero_add]

private theorem wave_half785 {A : Finset ℕ} {m p q : ℝ} (hp : 0 < p)
    (hA : ∀ a ∈ A, (a:ℝ) ≤ m) (hq : q ≤ p/2) :
    0 ≤ waveSum A m p q := by
  apply sum_nonneg
  intro a ha
  exact add_nonneg (cut_nonneg785 hp (by linarith [Nat.cast_nonneg (α:=ℝ) a]))
    (cut_nonneg785 hp (by linarith [hA a ha]))

private theorem wave_half_low785 {A : Finset ℕ} {m p q u η : ℝ} (hm : 0 < m)
    (hp : 0 < p) (hp' : p ≤ 2*m) (hA : ∀ a ∈ A, (a:ℝ) ≤ m)
    (hq : q ≤ p/2) (he : 0 < η) (he' : η ≤ u/2) (hu : u*m ≤ q) :
    η * front A (u*m/2) ≤ waveSum A m p q + η * band785 A q (p/2) (η*m) := by
  have hfront : front A (u*m/2) =
      ∑ a ∈ A, if (a:ℝ) ≤ u*m/2 then (1:ℝ) else 0 := by
    rw [front, ← sum_filter, sum_const,nsmul_eq_mul,mul_one]
  have hband : band785 A q (p/2) (η*m) =
      ∑ a ∈ A, if p/2-η*m ≤ q-(a:ℝ) ∧ q-(a:ℝ) ≤ p/2+η*m then (1:ℝ) else 0 := by
    rw [band785, ← sum_filter, sum_const,nsmul_eq_mul,mul_one]
  rw [hfront,hband,waveSum,mul_sum,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro a ha
  have hx : q-(a:ℝ) ≤ p/2 := by linarith [Nat.cast_nonneg (α:=ℝ) a]
  have h₁ := cut_nonneg785 hp hx
  have h₂ := cut_nonneg785 hp (show q-(m-a) ≤ p/2 by linarith [hA a ha])
  split_ifs with hsmall hband hband
  · linarith
  · have hl : η*m ≤ q-(a:ℝ) := by nlinarith
    have hr : q-(a:ℝ) ≤ p/2-η*m :=
      le_of_not_gt (fun heq => hband ⟨heq.le, by nlinarith⟩)
    have hw := wave_lower785 hp hp' he hl hr
    have heq : cut785 p (q-(a:ℝ)) = wav785 p (q-(a:ℝ)) :=
      if_pos (le_trans (mul_pos he hm).le hl)
    linarith
  · linarith
  · linarith

/-- The first zero need not be chosen. Any zero in [m,2m] suffices,
with a separate case when the value at m is already nonnegative. -/
private theorem period_choice785 (A : Finset ℕ) (m : ℝ) (hm : 0 < m)
    (hA : ∀ a ∈ A, (a:ℝ) ≤ m) :
    ∃ p : ℝ, m ≤ p ∧ p ≤ 2*m ∧
      (cosSum785 A m p = 0 ∨ p = m ∧ 0 ≤ cosSum785 A m p) := by
  by_cases h : 0 ≤ cosSum785 A m m
  · exact ⟨m,le_rfl,by linarith,Or.inr ⟨rfl,h⟩⟩
  have hl : 0 ≤ cosSum785 A m (2*m) := by
    apply sum_nonneg
    intro a ha
    have hπ := Real.pi_pos
    apply Real.cos_nonneg_of_mem_Icc
    constructor
    · rw [le_div_iff₀ (by positivity)]
      nlinarith only [mul_nonneg hπ.le (Nat.cast_nonneg (α:=ℝ) a)]
    · rw [div_le_iff₀ (by positivity)]
      nlinarith only [mul_le_mul_of_nonneg_left (hA a ha) hπ.le]
  have hc : ContinuousOn (cosSum785 A m) (Set.Icc m (2*m)) := by
    unfold cosSum785
    apply continuousOn_finsetSum
    intro a _
    apply Real.continuous_cos.comp_continuousOn'
    exact continuousOn_const.div continuousOn_id (fun x hx => (hm.trans_le hx.1).ne')
  obtain ⟨p,⟨hp,hp'⟩,he⟩ := intermediate_value_Icc (show m ≤ 2*m by linarith) hc
    (show 0 ∈ Set.Icc (cosSum785 A m m) (cosSum785 A m (2*m)) from
      ⟨(lt_of_not_ge h).le,hl⟩)
  exact ⟨p,hp,hp',Or.inl he⟩

private theorem wave_small785 {m y u : ℝ} (hm : 0 < m) (hy : 0 ≤ y) (hy' : y ≤ u*m) :
    |wav785 m y| ≤ 8*u := by
  have hπ := Real.pi_pos
  have hu : 0 ≤ u := by
    exact nonneg_of_mul_nonneg_left (hy.trans hy') hm
  apply le_trans Real.abs_sin_le_abs
  rw [abs_of_nonneg (by positivity), div_le_iff₀ hm]
  nlinarith only [mul_le_mul_of_nonneg_left hy' hπ.le,
    mul_le_mul_of_nonneg_right Real.pi_le_four (mul_nonneg hu hm.le)]

private theorem special_wave785 (A : Finset ℕ) (m : ℝ) (hm : 0 < m)
    (hA : ∀ a ∈ A, (a:ℝ) ≤ m) (hcos : 0 ≤ cosSum785 A m m) :
    ∀ y u : ℝ, 0 ≤ y → y ≤ m → 0 < u →
      -(16*u*A.card) - (if u*m ≤ m-y ∧ m-y ≤ m-u*m then 2*(A.card:ℝ) else 0) ≤
        waveSum A m m (2*m-y) := by
  intro y u hy hy' hu
  have hmax : cosSum785 A m m ≤ A.card := by
    apply le_trans (b := ∑ _ ∈ A, (1:ℝ))
    · exact sum_le_sum (fun _ _ => Real.cos_le_one _)
    · simp
  have hsin : wav785 m (2*m-y-m/2) = wav785 m y := by
    unfold wav785
    rw [show 2*Real.pi*(2*m-y-m/2)/m =
      Real.pi-(2*Real.pi*y/m)+2*Real.pi by field_simp; ring]
    rw [Real.sin_add_two_pi, Real.sin_pi_sub]
  rw [wave_full785 A hA (by linarith), hsin]
  split_ifs with h
  · have hl : -1 ≤ wav785 m y := (abs_le.mp (Real.abs_sin_le_one _)).1
    nlinarith only [mul_le_mul_of_nonneg_right hl hcos,hmax,
      mul_nonneg hu.le (Nat.cast_nonneg (α:=ℝ) A.card)]
  · have hl : -8*u ≤ wav785 m y := by
      have ha : |wav785 m y| ≤ 8*u := by
        rcases le_total y (u*m) with hu | hu
        · exact wave_small785 hm hy hu
        have hy'' : m-y ≤ u*m := le_of_not_gt (fun h' => h ⟨h'.le,by linarith⟩)
        have hs := wave_small785 hm (sub_nonneg.mpr hy') hy''
        unfold wav785 at *
        rwa [show 2*Real.pi*(m-y)/m = 2*Real.pi-2*Real.pi*y/m by field_simp,
          Real.sin_two_pi_sub,abs_neg] at hs
      linarith only [(abs_le.mp ha).1]
    nlinarith only [mul_le_mul_of_nonneg_right hl hcos,
      mul_le_mul_of_nonneg_left hmax hu.le]

private theorem choose_period785 (A : Finset ℕ) (m : ℝ) (hm : 0 < m)
    (hA : ∀ a ∈ A, (a:ℝ) ≤ m) : ∃ p : ℝ, GoodPeriod A m p := by
  obtain ⟨p, hp, hp', h⟩ := period_choice785 A m hm hA
  have hp0 := hm.trans_le hp
  have hflip (q : ℝ) (h₁ : p/2 ≤ q) (h₂ : q ≤ m) :
      waveSum A m p (m-q) ≤ waveSum A m p q := by
    rw [wave_flip785 A m p q]
    apply le_add_of_nonneg_right
    rcases h with h|⟨rfl,h⟩
    · simp [h]
    · have hw := wave_pos785 hm (show 0 ≤ q-p/2 by linarith)
        (show q-p/2 ≤ p/2 by linarith)
      exact mul_nonneg (mul_nonneg (by norm_num) hw) h
  have hband (q v r : ℝ) : 0 ≤ band785 A q v r := by unfold band785; positivity
  refine ⟨p,hp,hp',?_,?_,?_⟩
  · intro q hq
    rcases le_total q (p/2) with h|h
    · exact wave_half785 hp0 hA h
    · exact (wave_half785 hp0 hA (show m-q ≤ p/2 by linarith)).trans (hflip q h hq)
  · intro q u η he he' hu hu'
    have hu0 : 0 < u := by linarith
    have hqm : q ≤ m := by nlinarith
    rcases le_total q (p/2) with hq|hq
    · refine (wave_half_low785 hm hp0 hp' hA hq he he' hu).trans ?_
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
        (hband _ _ _)) he.le)
    · have hq' : m-q ≤ p/2 := by linarith
      refine (wave_half_low785 hm hp0 hp' hA hq' he he' (by linarith)).trans ?_
      exact add_le_add (hflip _ hq hqm) (mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_left (hband _ _ _)) he.le)
  · rcases h with h | ⟨hp,h⟩
    · left
      intro q hq
      rw [wave_full785 A hA hq,h,mul_zero]
    · right
      subst p
      exact ⟨rfl,special_wave785 _ _ hm hA h⟩

end Period785

/- ## Excluding mass between consecutive periods -/
section Assembly785

variable {c σ : ℝ}

private theorem front_nonneg785 (A : Finset ℕ) (x : ℝ) : 0 ≤ front A x := by
  unfold front
  positivity

private theorem front_le785 (A : Finset ℕ) (x : ℝ) : front A x ≤ A.card := by
  unfold front
  exact Nat.cast_le.mpr (card_filter_le ..)

private theorem front_mono785 (A : Finset ℕ) {x y : ℝ} (h : x ≤ y) :
    front A x ≤ front A y := by
  unfold front
  apply Nat.cast_le.mpr
  apply card_le_card
  intro a ha
  exact mem_filter.mpr ⟨(mem_filter.mp ha).1, (mem_filter.mp ha).2.trans h⟩

private theorem short_lower785 (T : Tile785 c σ) (hc : c < 3/2)
    {u : ℝ} (hu : 0 < u) (hu' : u ≤ 1) (hσ : σ ≤ u/4) :
    u/8*T.A.card ≤ front T.A (u*T.M/2) := by
  have hm := T.pos
  have h1 : u*T.M/2 ≤ T.M := by nlinarith
  have h2 : (T.M:ℝ) ≤ T.L := by
    exact_mod_cast (show T.M ≤ T.L by have := T.long; omega)
  have h := pair_lower T (u*T.M/2) (by positivity) (h1.trans h2)
  have hc' := T.cap T.M le_rfl
  have ha := front_nonneg785 T.A (u*T.M/2)
  have hq : u/4*T.M ≤ front T.A (u*T.M/2)*front T.B T.M := by
    nlinarith only [h, mul_le_mul_of_nonneg_right hσ hm.le,
      mul_le_mul_of_nonneg_left (front_mono785 T.B h1) ha]
  have hup : T.A.card * front T.B T.M ≤ 2*T.M := by nlinarith
  apply le_of_mul_le_mul_right _ hm
  nlinarith only [mul_le_mul_of_nonneg_left hq (Nat.cast_nonneg (α := ℝ) T.A.card),
    mul_le_mul_of_nonneg_left hup ha]

private noncomputable def inGap785 (m t u : ℝ) (b : ℕ) : Prop :=
  u*m ≤ t-b ∧ t-b ≤ m-u*m

private noncomputable def gapCard785 (B : Finset ℕ) (m t u : ℝ) : ℝ :=
  by classical exact ((B.filter (inGap785 m t u)).card:ℝ)

private noncomputable def lateSum785 (T : Tile785 c σ) (p t : ℝ) : ℝ :=
  ∑ b ∈ T.B, if t-b ≤ (T.M:ℝ) then waveSum T.A T.M p (t-b) else 0

/-- Sum the local sine lower bounds over the gap. -/
private theorem sum_low785 (T : Tile785 c σ) (p t u η : ℝ)
    (hp : GoodPeriod T.A T.M p) (he : 0 < η) (he' : η ≤ u/2) :
    η * front T.A (u*T.M/2) * gapCard785 T.B T.M t u ≤ lateSum785 T p t +
      η * (∑ b ∈ T.B, (band785 T.A (t-b) (p/2) (η*T.M) +
          band785 T.A ((T.M:ℝ)-(t-b)) (p/2) (η*T.M))) := by
  classical
  let F := fun b : ℕ => η * front T.A (u*T.M/2)
  have hr : η * front T.A (u*T.M/2) * gapCard785 T.B T.M t u =
      ∑ b ∈ T.B, if inGap785 T.M t u b then F b else 0 := by
    simp [gapCard785, ← sum_filter, F, mul_comm]
  rw [hr, lateSum785, mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro b _
  by_cases h : inGap785 T.M t u b
  · have hu : 0 < u := by linarith
    have hb : t-b ≤ (T.M:ℝ) := by nlinarith [h.2, T.pos]
    rw [if_pos h, if_pos hb]
    exact hp.low _ _ _ he he' h.1 h.2
  · rw [if_neg h]
    refine add_nonneg ?_ ?_
    · split_ifs with hb
      · exact hp.nonneg _ hb
      · exact le_rfl
    · unfold band785
      positivity

/-- A small truncated sum excludes mass in the interior of the gap,
since sufficiently narrow exceptional bands contain few pairs. -/
private theorem gap_bound785 {u β : ℝ} (hu : 0 < u) (hu' : u ≤ 1) (hβ : 0 < β) :
    ∃ k : ℝ, 0 < k ∧ k ≤ 1 ∧ ∀ {c σ : ℝ} (T : Tile785 c σ) (p t : ℝ),
      c < 3/2 → σ ≤ k → GoodPeriod T.A T.M p → lateSum785 T p t ≤ k*T.M →
      T.A.card * gapCard785 T.B T.M t u ≤ β*T.M := by
  let η := min (u/2) (u*β/128)
  let k := min (u/4) (min η (η*u*β/64))
  have he : 0 < η := by unfold η; positivity
  have hk : 0 < k := by unfold k; positivity
  have hku : k ≤ u/4 := min_le_left ..
  refine ⟨k, hk, by linarith, ?_⟩
  intro c σ T p t hc hs hp hn
  have hm := T.pos
  have hb := bands_upper T p t η he
  have hl := sum_low785 T p t u η hp he (min_le_left ..)
  have hr := short_lower785 T hc hu hu' (hs.trans hku)
  have hG : 0 ≤ gapCard785 T.B T.M t u := by
    unfold gapCard785
    positivity
  have hkη : k ≤ η := (min_le_right _ _).trans (min_le_left ..)
  have hk' : k ≤ η*u*β/64 := (min_le_right _ _).trans (min_le_right ..)
  have heβ : η ≤ u*β/128 := min_le_right ..
  have haux : k + η * (4*η+4*σ) ≤ η*u*β/8 := by
    nlinarith only [hk', mul_le_mul_of_nonneg_left (hs.trans hkη) he.le,
      mul_le_mul_of_nonneg_left heβ he.le, show 0 ≤ η*u*β by positivity]
  apply le_of_mul_le_mul_left _ (show 0 < η*u/8 by positivity)
  nlinarith only [hl, hn, mul_le_mul_of_nonneg_left hb he.le,
    mul_le_mul_of_nonneg_right haux hm.le,
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hr hG) he.le]

private theorem special_late785 (T : Tile785 c σ) (v : ℝ) (hv : 0 < v)
    (hc : c < 3/2)
    (hsp : ∀ y u : ℝ, 0 ≤ y → y ≤ T.M → 0 < u →
      -(16*u*T.A.card) - (if u*T.M ≤ T.M-y ∧ T.M-y ≤ T.M-u*T.M then 2*(T.A.card:ℝ) else 0) ≤
        waveSum T.A T.M T.M (2*T.M-y))
    (hg : T.A.card * gapCard785 T.B T.M T.M v ≤ v*T.M) :
    lateSum785 T T.M (2*T.M) ≤ (∑ b ∈ T.B, waveSum T.A T.M T.M (2*T.M-b)) +
        34*v*T.M := by
  classical
  have hm := T.pos
  let m : ℝ := T.M
  let a : ℝ := T.A.card
  have hm0 : 0 < m := hm
  have ha0 : 0 ≤ a := Nat.cast_nonneg _
  have hcost : (∑ b ∈ T.B, ((if (b:ℝ) ≤ m then 16*v*a else 0) +
      (if inGap785 m m v b then 2*a else 0))) ≤ 34*v*m := by
    rw [sum_add_distrib, ← sum_filter, ← sum_filter]
    simp only [sum_const, nsmul_eq_mul]
    have hc' : a * front T.B m ≤ 2*m := (T.cap m le_rfl).trans
      (mul_le_mul_of_nonneg_right (by linarith) hm0.le)
    change a * gapCard785 T.B m m v ≤ v*m at hg
    change front T.B m * (16*v*a) + gapCard785 T.B m m v * (2*a) ≤ 34*v*m
    nlinarith only [hg, mul_le_mul_of_nonneg_left hc' hv.le]
  apply le_trans _ (add_le_add_right hcost _)
  rw [lateSum785, ← sum_add_distrib]
  apply sum_le_sum
  intro b _
  by_cases hx : 2*m - b ≤ m
  · rw [if_pos hx]
    exact le_add_of_nonneg_right (by split_ifs <;> positivity)
  · rw [if_neg hx, if_pos (show (b:ℝ) ≤ m by linarith)]
    have hh := hsp b v (by positivity) (show (b:ℝ) ≤ m by linarith) hv
    by_cases hb : inGap785 m m v b
    · rw [if_pos hb]
      unfold inGap785 at hb
      rw [if_pos hb] at hh
      linarith only [hh]
    · rw [if_neg hb]
      unfold inGap785 at hb
      rw [if_neg hb] at hh
      linarith only [hh]

private theorem early_bound785 (T : Tile785 c σ) (p t v : ℝ) (hv : 0 < v)
    (hc : c < 3/2) (hp : GoodPeriod T.A T.M p) (ht : t = p ∨ t = 2*p) (htL : t ≤ T.L)
    (hg : t = 2*p → p = T.M → T.A.card * gapCard785 T.B T.M T.M v ≤ v*T.M) :
    lateSum785 T p t ≤ (100*σ+34*v)*T.M := by
  have hu := wave_upper T p t hp.lo ht htL
  have hm := T.pos
  have heq (h : ∀ b : ℕ, (T.M:ℝ) < t-b → waveSum T.A T.M p (t-b) = 0) :
      lateSum785 T p t ≤ (100*σ+34*v)*T.M := by
    have hr : lateSum785 T p t = ∑ b ∈ T.B, waveSum T.A T.M p (t-b) := by
      apply sum_congr rfl
      intro b _
      split_ifs with hq
      · rfl
      · exact (h b (lt_of_not_ge hq)).symm
    rw [hr]
    nlinarith only [hu, mul_pos hv hm]
  rcases hp.early with h | ⟨rfl', h⟩
  · exact heq fun _ hb => h _ hb.le
  rcases ht with ht | ht
  · exact heq fun b hb => False.elim (by linarith [Nat.cast_nonneg (α := ℝ) b])
  · have hh := hg ht rfl'
    subst t
    subst p
    rw [add_mul]
    exact (special_late785 T v hv hc h hh).trans (add_le_add_left hu _)

/-- First treat the gap at p. This controls the contribution from the
first period when estimating the gap at 2p in the exceptional case p = M. -/
private theorem main_gap785 {u : ℝ} (hu : 0 < u) (hu' : u ≤ 1) :
    ∃ ζ : ℝ, 0 < ζ ∧ ∀ {c σ : ℝ} (T : Tile785 c σ) (p t : ℝ),
      c < 3/2 → σ ≤ ζ → GoodPeriod T.A T.M p →
      (t = p ∨ t = 2*p) → t ≤ T.L →
      T.A.card * gapCard785 T.B T.M t u ≤ u*T.M := by
  obtain ⟨k,hk,hk',H⟩ := gap_bound785 hu hu' hu
  let v := k/200
  have hv : 0 < v := by unfold v; positivity
  have hv' : v ≤ 1 := by unfold v; linarith
  obtain ⟨l,hl,_,I⟩ := gap_bound785 hv hv' hv
  refine ⟨min (k/200) (l/200), by positivity, ?_⟩
  intro c σ T p t hc hs hp ht htL
  have hsk : σ ≤ k/200 := hs.trans (min_le_left ..)
  have hsl : σ ≤ l/200 := hs.trans (min_le_right ..)
  have hm := T.pos
  have hp0 : 0 < p := hm.trans_le hp.lo
  have hg (ht' : t = 2*p) (he : p = T.M) :
      T.A.card * gapCard785 T.B T.M T.M v ≤ v*T.M := by
    have hpL : p ≤ T.L := by linarith
    have h := early_bound785 T p p (l/200) (by positivity) hc hp (Or.inl rfl) hpL
      (fun h' _ => False.elim (by linarith))
    have hh := I T p p hc (by linarith) hp (h.trans
      (mul_le_mul_of_nonneg_right (by linarith) hm.le))
    rwa [he] at hh
  have hr := early_bound785 T p t v hv hc hp ht htL hg
  exact H T p t hc (by linarith) hp (hr.trans
    (mul_le_mul_of_nonneg_right (by unfold v; linarith) hm.le))

private theorem cover_cost785 (T : Tile785 c σ) (t u z : ℝ)
    (hu : 0 < u) (hm : (T.M:ℝ) ≤ z) (hz : t - T.M ≤ z)
    (hl : t-u*T.M ≤ front T.A (t-u*T.M) * front T.B (t-u*T.M) + σ*T.M)
    (hg : T.A.card * gapCard785 T.B T.M t u ≤ u*T.M) :
    t-u*T.M ≤ c*(z+u*T.M)+u*T.M+σ*T.M := by
  classical
  have hm0 := T.pos
  have hu0 : 0 < u*T.M := mul_pos hu hm0
  have hq : front T.B (t-u*T.M) ≤ front T.B (z+u*T.M) + gapCard785 T.B T.M t u := by
    unfold front gapCard785
    rw [← Nat.cast_add]
    apply Nat.cast_le.mpr
    apply le_trans _ (card_union_le _ _)
    apply card_le_card
    intro b hb
    obtain ⟨hb,hb'⟩ := mem_filter.mp hb
    by_cases h : (b:ℝ) ≤ z+u*T.M
    · exact mem_union_left _ (mem_filter.mpr ⟨hb,h⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hb, by unfold inGap785; constructor <;> linarith⟩)
  have hc := T.cap (z+u*T.M) (by linarith)
  have hpos : 0 ≤ (T.A.card:ℝ) := Nat.cast_nonneg _
  nlinarith only [hc, hl, hg, mul_le_mul_of_nonneg_left hq hpos,
    mul_le_mul_of_nonneg_right (front_le785 T.A (t-u*T.M)) (front_nonneg785 T.B (t-u*T.M))]

/-- Take t = p when p ≥ 3M/2 and t = 2p otherwise. In either case
t ≥ (3/2) max(M,t-M) and t ≤ L. -/
private theorem finish785 (c : ℝ) (hc0 : 0 < c) (hc : c < 3/2) :
    ∃ σ : ℝ, 0 < σ ∧ ∀ _ : Tile785 c σ, False := by
  let u := (3/2-c)/16
  have hu : 0 < u := by unfold u; linarith
  have hu' : u ≤ 1 := by unfold u; linarith
  obtain ⟨ζ,hζ,H⟩ := main_gap785 hu hu'
  let σ := min u ζ
  have hs : 0 < σ := lt_min hu hζ
  have hsu : σ ≤ u := min_le_left ..
  refine ⟨σ, hs, ?_⟩
  intro T
  have hm := T.pos
  obtain ⟨p,hp⟩ := choose_period785 T.A T.M hm (fun a ha => by exact_mod_cast T.shortA a ha)
  have hchoice : ∃ t : ℝ, (t = p ∨ t = 2*p) ∧ (T.M:ℝ) ≤ t ∧ t ≤ 3*T.M ∧
      3/2 * max (T.M:ℝ) (t-T.M) ≤ t := by
    rcases le_total (3/2*(T.M:ℝ)) p with h | h
    · refine ⟨p, Or.inl rfl, hp.lo, by linarith [hp.hi], ?_⟩
      rw [max_eq_left (by linarith [hp.hi])]
      exact h
    · refine ⟨2*p, Or.inr rfl, by linarith [hp.lo], by linarith, ?_⟩
      rw [max_eq_right (by linarith [hp.lo])]
      linarith
  obtain ⟨t,ht,ht0,ht3,hz⟩ := hchoice
  have htL : t ≤ T.L := ht3.trans (by exact_mod_cast T.long)
  have hg := H T p t hc (min_le_right ..) hp ht htL
  have hl := pair_lower T (t-u*T.M) (by nlinarith) (by nlinarith)
  let z := max (T.M:ℝ) (t-T.M)
  have hmz : (T.M:ℝ) ≤ z := le_max_left ..
  have hd := cover_cost785 T t u z hu hmz (le_max_right ..) hl hg
  have hu16 : c + 16*u = 3/2 := by unfold u; ring
  have hc' : c ≤ 2 := by linarith
  have huM := mul_pos hu hm
  have hzz : (c+16*u)*z ≤ t := by rw [hu16]; exact hz
  nlinarith only [hd, hzz, huM,
    mul_le_mul_of_nonneg_right hsu hm.le,
    mul_le_mul_of_nonneg_right hc' huM.le,
    mul_le_mul_of_nonneg_left hmz hu.le]

end Assembly785

theorem solution : ∀ A B : Set ℕ, A.Infinite → B.Infinite → 0 ∉ A → 0 ∉ B → IsAdditiveComplement A B →
      limsup (fun x : ℕ => ((counting A x * counting B x : ℝ) / (x : ℝ) : EReal)) atTop
          < ((3 / 2 : ℝ) : EReal) →
        Tendsto (fun x : ℕ => (counting A x * counting B x : ℝ) - (x : ℝ)) atTop atTop := by
  intro A B hA hB hA₀ hB₀ h hlim
  by_contra hfail
  obtain ⟨c,hc0,hc,ht⟩ := extract785 hA hB hA₀ hB₀ h hlim hfail
  obtain ⟨σ,hσ,hno⟩ := finish785 c hc0 hc
  exact (ht σ hσ).elim hno

end OpenProblemsAttempt
