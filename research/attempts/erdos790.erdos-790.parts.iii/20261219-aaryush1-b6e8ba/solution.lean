import FormalConjectures.ErdosProblems.«790»
/-!
# Weighted extraction for Erdős 790

Balanced cuts give each integer a short list of pivots. Earlier formal work
(Open Math Agents, caa1982 and ppleskov) motivated the dyadic distance
approach. Here we recursively halve finite sets and greedily assign each
new magnitude class a color compatible with at least half its weight.
-/

open Finset Filter Erdos790
namespace OpenProblemsAttempt

/-- Each value attends at most t cuts. Any two distinct values attend a
common cut lying between them. A sentinel at zero is included as well. -/
private theorem cuts (t : ℕ) (A : Finset ℤ) (ha : A.card ≤ 2 ^ t) :
    ∃ P : ℤ → Finset ℤ, (∀ x ∈ A, (P x).card ≤ t + 1 ∧ 0 ∈ P x) ∧
      ∀ x ∈ A, ∀ y ∈ A, y < x → ∃ p ∈ P x, p ∈ P y ∧ y ≤ p ∧ p ≤ x := by
  induction t generalizing A with
  | zero =>
    rw [pow_zero] at ha
    refine ⟨fun _ ↦ {0}, by simp, ?_⟩
    exact fun x hx y hy h ↦ (h.ne (card_le_one.mp ha y hy x hx)).elim
  | succ t ih =>
    by_cases hs : A.card ≤ 2 ^ t
    · obtain ⟨P, hp, h⟩ := ih A hs
      exact ⟨P, fun x hx ↦ ⟨(hp x hx).1.trans (by omega), (hp x hx).2⟩, h⟩
    let j : Fin A.card := ⟨2 ^ t, not_le.mp hs⟩
    let f := A.orderEmbOfFin rfl
    let p := f j
    let L := A.filter (· < p)
    let R := A.filter (¬ · < p)
    have hl : L.card = 2 ^ t := by
      have eq : L = (Iio j).map f.toEmbedding := by
        change A.filter (· < f j) = _
        conv_lhs => arg 2; rw [← A.map_orderEmbOfFin_univ rfl]
        rw [filter_map]
        congr 1
        ext i
        simp [f]
      rw [eq, card_map, Fin.card_Iio]
    have hr : R.card ≤ 2 ^ t := by
      have he : L.card + R.card = A.card := card_filter_add_card_filter_not _
      rw [pow_succ] at ha
      omega
    obtain ⟨P, hp, hP⟩ := ih L hl.le
    obtain ⟨Q, hq, hQ⟩ := ih R hr
    refine ⟨fun x ↦ insert p (if x < p then P x else Q x), ?_, ?_⟩
    · intro x hx
      dsimp only
      split_ifs with h
      · have hb := hp x (mem_filter.mpr ⟨hx,h⟩)
        exact ⟨(card_insert_le _ _).trans (Nat.succ_le_succ hb.1), mem_insert_of_mem hb.2⟩
      · have hb := hq x (mem_filter.mpr ⟨hx,h⟩)
        exact ⟨(card_insert_le _ _).trans (Nat.succ_le_succ hb.1), mem_insert_of_mem hb.2⟩
    · intro x hx y hy h
      dsimp only
      split_ifs with hx' hy'
      · obtain ⟨u,hu,hv,hb⟩ := hP x (mem_filter.mpr ⟨hx,hx'⟩) y (mem_filter.mpr ⟨hy,by omega⟩) h
        exact ⟨u,mem_insert_of_mem hu,mem_insert_of_mem hv,hb⟩
      · omega
      · exact ⟨p, mem_insert_self .., mem_insert_self .., by omega, by omega⟩
      · obtain ⟨u,hu,hv,hb⟩ := hQ x (mem_filter.mpr ⟨hx,hx'⟩) y (mem_filter.mpr ⟨hy,by omega⟩) h
        exact ⟨u,mem_insert_of_mem hu,mem_insert_of_mem hv,hb⟩

private def idx (x : ℤ) := Nat.log 2 x.natAbs

private lemma scale (L : ℕ) {x : ℤ} (hx : 0 < x) :
    idx (2^L * x) = idx x + L := by
  unfold idx
  simp only [Int.natAbs_mul, Int.natAbs_pow, show Int.natAbs 2 = 2 from rfl]
  induction L with
  | zero => simp
  | succ L ih =>
    rw [pow_succ, mul_right_comm, Nat.log_mul_base (by decide) (by positivity), ih]
    omega

private lemma mono_idx {x y : ℤ} (hx : 0 ≤ x) (hxy : x ≤ y) : idx x ≤ idx y := by
  unfold idx
  apply Nat.log_monotone
  omega

private lemma double_idx {x y : ℤ} (hx : 0 < x) (hxy : 2*x ≤ y) : idx x < idx y := by
  have hh := mono_idx (by positivity) hxy
  have he := scale 1 hx
  rw [pow_one] at he
  omega

private def forbidden (L : ℕ) (P : ℤ → Finset ℤ) (x : ℤ) :=
  ((P x).biUnion fun p ↦ Icc (idx (x-p) - L) (idx (x-p) + 1)).filter (· < idx x)

private lemma few {L : ℕ} {P : ℤ → Finset ℤ} {x : ℤ} (hc : (P x).card ≤ L+1) :
    (forbidden L P x).card ≤ (L+1)*(L+2) := by
  refine (card_filter_le _ _).trans (card_biUnion_le.trans ?_)
  calc
    _ ≤ ∑ _p ∈ P x, (L+2) := sum_le_sum fun p _ ↦ by rw [Nat.card_Icc]; omega
    _ ≤ _ := by rw [sum_const, smul_eq_mul]; exact Nat.mul_le_mul_right _ hc

private lemma hit {L : ℕ} {P : ℤ → Finset ℤ} {x z p : ℤ} (hp : p ∈ P x)
    (hl : idx z < idx x) (h₁ : idx (x-p) ≤ idx z + L)
    (h₂ : idx z ≤ idx (x-p) + 1) : idx z ∈ forbidden L P x :=
  mem_filter.mpr ⟨mem_biUnion.mpr ⟨p,hp,mem_Icc.mpr ⟨by omega,h₂⟩⟩,hl⟩

/-- If x is the sum, y and z the largest two terms, then the class
of z is forbidden by either x or y. -/
private theorem blocked {L : ℕ} {P : ℤ → Finset ℤ} {x y z : ℤ} (hz : 0 < z)
    (hy : z ≤ y) (hd : z ≤ x-y) (hx : x ≤ 2^L*y) (ht : x-y ≤ 2^L*z)
    (h0 : 0 ∈ P x) (hp : ∃ p ∈ P x, p ∈ P y ∧ y ≤ p ∧ p ≤ x) :
    idx z ∈ forbidden L P x ∨ idx z ∈ forbidden L P y := by
  have hxz := double_idx hz (show 2*z ≤ x by omega)
  by_cases hzy : idx z < idx y
  · obtain ⟨p,hp,hp',h₁,h₂⟩ := hp
    have hl : idx (x-y) ≤ idx z + L := (mono_idx (by omega) ht).trans_eq (scale L hz)
    by_cases hh : p-y ≤ x-p
    · left
      apply hit hp hxz ((mono_idx (by omega) (show x-p ≤ x-y by omega)).trans hl)
      have ht' := mono_idx hz.le (show z ≤ 2^1*(x-p) by rw [pow_one]; omega)
      exact ht'.trans_eq (scale 1 (by omega))
    · right
      have he : idx (y-p) = idx (p-y) := by
        unfold idx
        rw [← neg_sub p y, Int.natAbs_neg]
      apply hit hp' hzy
      · rw [he]
        exact (mono_idx (by omega) (show p-y ≤ x-y by omega)).trans hl
      · rw [he]
        have ht' := mono_idx hz.le (show z ≤ 2^1*(p-y) by rw [pow_one]; omega)
        exact ht'.trans_eq (scale 1 (by omega))
  · left
    apply hit h0 hxz
    · rw [sub_zero]
      have hb := (mono_idx (by omega) hx).trans_eq (scale L (by omega))
      omega
    · rw [sub_zero]; omega

section Greedy

variable {K : ℕ} (w : ℤ → ℕ) (c : ℤ → ℕ) (F : ℤ → Finset ℕ)

private def gain (g : ℕ → Fin (2*K)) (x : ℤ) (i : Fin (2*K)) :=
  if i ∉ (F x).image g then w x else 0

private theorem half (hK : 0 < K) (B : Finset ℤ) (hF : ∀ x ∈ B, (F x).card ≤ K)
    (g : ℕ → Fin (2*K)) :
    ∃ i, (∑ x ∈ B, w x) ≤ 2 * ∑ x ∈ B, gain w F g x i := by
  have h0 : (univ : Finset (Fin (2*K))).Nonempty :=
    ⟨⟨0, by omega⟩, mem_univ _⟩
  have hp : ∀ x ∈ B, (2*K) * w x ≤ ∑ i, 2 * gain w F g x i := by
    intro x hx
    have hv := (card_image_le (s := F x) (f := g)).trans (hF x hx)
    have ht : K ≤ (univ.filter fun i ↦ i ∉ (F x).image g).card := by
      have he := card_filter_add_card_filter_not (s := univ) (fun i ↦ i ∈ (F x).image g)
      rw [show (univ.filter fun i ↦ i ∈ (F x).image g) = (F x).image g by ext; simp] at he
      rw [card_univ, Fintype.card_fin] at he
      omega
    rw [← Finset.mul_sum]
    unfold gain
    rw [← sum_filter, sum_const, smul_eq_mul, mul_assoc]
    exact Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _ ht)
  obtain ⟨i,_,hi⟩ := exists_le_of_sum_le (f := fun _ ↦ ∑ x ∈ B, w x)
    (g := fun i ↦ 2 * ∑ x ∈ B, gain w F g x i) h0 (by
      rw [sum_const, smul_eq_mul, card_univ, Fintype.card_fin, Finset.mul_sum]
      simp_rw [Finset.mul_sum]
      rw [sum_comm (s := univ)]
      exact sum_le_sum hp)
  exact ⟨i,hi⟩

private def kept (g : ℕ → Fin (2*K)) (x : ℤ) := gain w F g x (g (c x))

private theorem greedy (hK : 0 < K) (N : ℕ) (A : Finset ℤ)
    (hc : ∀ x ∈ A, c x < N) (hF : ∀ x ∈ A, (F x).card ≤ K)
    (hl : ∀ x ∈ A, ∀ y ∈ F x, y < c x) :
    ∃ g : ℕ → Fin (2*K), (∑ x ∈ A, w x) ≤ 2 * ∑ x ∈ A, kept w c F g x := by
  induction N generalizing A with
  | zero =>
    have he : A = ∅ := eq_empty_iff_forall_notMem.mpr fun x hx ↦ (Nat.not_lt_zero _ (hc x hx))
    exact ⟨fun _ ↦ ⟨0, by omega⟩, by simp [he]⟩
  | succ n ih =>
    let L := A.filter fun x ↦ c x < n
    let U := A.filter fun x ↦ ¬ c x < n
    obtain ⟨g,hg⟩ := ih L (fun _ hx ↦ (mem_filter.mp hx).2)
      (fun x hx ↦ hF x (mem_filter.mp hx).1)
      (fun x hx ↦ hl x (mem_filter.mp hx).1)
    obtain ⟨i,hi⟩ := half w F hK U (fun x hx ↦ hF x (mem_filter.mp hx).1) g
    let g' : ℕ → Fin (2*K) := fun j ↦ if j = n then i else g j
    have he : ∀ x ∈ A, (F x).image g' = (F x).image g := by
      intro x hx
      apply image_congr
      intro j hj
      have hj' := hl x hx j hj
      have hx' := hc x hx
      exact if_neg (by omega)
    have hh : ∑ x ∈ L, kept w c F g' x = ∑ x ∈ L, kept w c F g x := by
      refine sum_congr rfl fun x hx ↦ ?_
      obtain ⟨ha,hb⟩ := mem_filter.mp hx
      unfold kept gain
      rw [he x ha, show g' (c x) = g (c x) from if_neg hb.ne]
    have hu : ∑ x ∈ U, kept w c F g' x = ∑ x ∈ U, gain w F g x i := by
      refine sum_congr rfl fun x hx ↦ ?_
      obtain ⟨ha,hb⟩ := mem_filter.mp hx
      have hx' := hc x ha
      unfold kept gain
      rw [he x ha, show g' (c x) = i from if_pos (by omega)]
    refine ⟨g', ?_⟩
    rw [← sum_filter_add_sum_filter_not A (fun x ↦ c x < n) w,
      ← sum_filter_add_sum_filter_not A (fun x ↦ c x < n) (kept w c F g'),
      hh, hu, mul_add]
    exact add_le_add hg hi

/-- Extract one compatible class of large total weight. -/
private theorem pick (hK : 0 < K) (A : Finset ℤ) (hF : ∀ x ∈ A, (F x).card ≤ K)
    (hl : ∀ x ∈ A, ∀ y ∈ F x, y < c x) :
    ∃ B ⊆ A, (∑ x ∈ A, w x) ≤ 4*K * ∑ x ∈ B, w x ∧
      ∀ x ∈ B, ∀ z ∈ B, c z ∉ F x := by
  obtain ⟨g,hg⟩ := greedy w c F hK (A.sup c + 1) A
    (fun x hx ↦ Nat.lt_succ_of_le (le_sup hx)) hF hl
  let S := A.filter fun x ↦ g (c x) ∉ (F x).image g
  have he : (∑ x ∈ A, w x) ≤ 2 * ∑ x ∈ S, w x := by
    unfold S
    rw [sum_filter]
    exact hg
  let B := fun i ↦ S.filter fun x ↦ g (c x) = i
  have h0 : (univ : Finset (Fin (2*K))).Nonempty :=
    ⟨⟨0, by omega⟩, mem_univ _⟩
  obtain ⟨i,_,hi⟩ := exists_le_of_sum_le (f := fun _ ↦ ∑ x ∈ S, w x)
    (g := fun i ↦ (2*K) * ∑ x ∈ B i, w x) h0 (by
      rw [sum_const, smul_eq_mul, card_univ, Fintype.card_fin, ← Finset.mul_sum]
      exact le_of_eq (congrArg ((2*K) * ·) (sum_fiberwise_of_maps_to
        (s := S) (t := univ) (g := fun x ↦ g (c x)) (fun _ _ ↦ mem_univ _) w).symm))
  refine ⟨B i, (filter_subset _ _).trans (filter_subset _ _), ?_, ?_⟩
  · refine he.trans ?_
    rw [show 4*K = 2*(2*K) by ring, mul_assoc]
    exact Nat.mul_le_mul_left _ hi
  · intro x hx z hz hf
    have hn := (mem_filter.mp (mem_filter.mp hx).1).2
    apply hn
    exact mem_image.mpr ⟨c z, hf, (mem_filter.mp hz).2.trans (mem_filter.mp hx).2.symm⟩

end Greedy


private lemma sum_bound {L : ℕ} {S : Finset ℤ} (hc : S.card ≤ 2^L) (h : S.Nonempty)
    (hp : ∀ x ∈ S, 0 < x) : ∑ x ∈ S, x ≤ 2^L * S.max' h := by
  calc
    _ ≤ ∑ _x ∈ S, S.max' h := sum_le_sum fun x hx ↦ le_max' S x hx
    _ = (S.card : ℤ) * S.max' h := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (hp _ (max'_mem S h)).le

/-- A deterministic, weighted form of the positive case. -/
theorem weighted (A : Finset ℤ) (L : ℕ) (ha : A.card ≤ 2^L) (hpos : ∀ x ∈ A, 0 < x)
    (w : ℤ → ℕ) :
    ∃ B ⊆ A, DistinctSubsetSumFree B ∧
      (∑ x ∈ A, w x) ≤ 4 * ((L+1)*(L+2)) * ∑ x ∈ B, w x := by
  obtain ⟨P,hP,hpair⟩ := cuts L A ha
  obtain ⟨B,hB,hb,hf⟩ := pick w idx (forbidden L P) (K := (L+1)*(L+2)) (by positivity) A
    (fun x hx ↦ few (hP x hx).1) (fun _ _ _ hy ↦ (mem_filter.mp hy).2)
  refine ⟨B,hB,?_,hb⟩
  intro x hx S hS hcard hsum
  have hs : S ⊆ B := hS.trans (erase_subset ..)
  have hs' : S.card ≤ 2^L := (card_le_card (hs.trans hB)).trans ha
  have hsp : ∀ a ∈ S, 0 < a := fun a h ↦ hpos a (hB (hs h))
  have hn : S.Nonempty := card_pos.mp (by omega)
  let y := S.max' hn
  have hy : y ∈ S := max'_mem _ _
  let T := S.erase y
  have ht : T ⊆ S := erase_subset ..
  have ht' : T.Nonempty := card_pos.mp (by
    unfold T
    rw [card_erase_of_mem hy]; omega)
  let z := T.max' ht'
  have hz : z ∈ T := max'_mem _ _
  have hzp := hsp z (ht hz)
  have hzy : z ≤ y := le_max' S z (ht hz)
  have htz : ∑ a ∈ T, a = x-y := sub_eq_of_eq_add (hsum.symm.trans
    (sum_erase_add _ _ hy).symm) |>.symm
  have hzx : z ≤ x-y := by
    rw [← htz]
    exact single_le_sum (f := id) (fun a h ↦ (hsp a (ht h)).le) hz
  have high : x ≤ 2^L*y := hsum ▸ sum_bound hs' hn hsp
  have low : x-y ≤ 2^L*z := htz ▸ sum_bound ((card_le_card ht).trans hs') ht'
    (fun a h ↦ hsp a (ht h))
  have hb' := blocked hzp hzy hzx high low (hP x (hB hx)).2
    (hpair x (hB hx) y (hB (hs hy)) (by omega))
  exact hb'.elim (hf x hx z (hs (ht hz))) (hf y (hs hy) z (hs (ht hz)))


open scoped Pointwise

private lemma reflect {B : Finset ℤ} (h : DistinctSubsetSumFree B) :
    DistinctSubsetSumFree (-B) := by
  intro x hx S hs hn he
  obtain ⟨y, hy, rfl⟩ := mem_neg.mp hx
  apply h y hy (-S) _ (by simpa using hn)
  · rw [sum_neg_index, sum_neg_distrib, he, neg_neg]
  · intro a ha
    obtain ⟨b,hb,rfl⟩ := mem_neg.mp ha
    obtain ⟨hne,hb'⟩ := mem_erase.mp (hs hb)
    obtain ⟨d,hd,rfl⟩ := mem_neg.mp hb'
    rw [neg_neg]
    exact mem_erase.mpr ⟨by omega,hd⟩

private def cost (L : ℕ) := 8 * ((L+1)*(L+2))

private lemma positive_part {L : ℕ} (A : Finset ℤ) (hA : A.card ≤ 2^L)
    (hh : A.card - 1 ≤ 2 * (A.filter (0 < ·)).card) :
    ∃ B ⊆ A, DistinctSubsetSumFree B ∧ A.card - 1 ≤ cost L * B.card := by
  obtain ⟨B,hB,hf,hb⟩ := weighted (A.filter (0 < ·)) L ((card_filter_le _ _).trans hA)
    (fun x hx ↦ (mem_filter.mp hx).2) (fun _ ↦ 1)
  simp only [sum_const, smul_eq_mul, mul_one] at hb
  refine ⟨B,hB.trans (filter_subset _ _),hf,hh.trans ?_⟩
  unfold cost
  rw [show 8 = 2*4 from rfl, mul_assoc, mul_assoc]
  rw [mul_assoc] at hb
  exact Nat.mul_le_mul_left _ hb

private theorem signed_case {L : ℕ} (A : Finset ℤ) (hA : A.card ≤ 2^L) :
    ∃ B ⊆ A, DistinctSubsetSumFree B ∧ A.card - 1 ≤ cost L * B.card := by
  by_cases hh : A.card - 1 ≤ 2 * (A.filter (0 < ·)).card
  · exact positive_part A hA hh
  have h₁ : ((A.erase 0).filter (0 < ·)).card ≤ (A.filter (0 < ·)).card :=
    card_le_card (filter_subset_filter _ (erase_subset ..))
  have h₂ : ((A.erase 0).filter (fun x ↦ ¬ 0 < x)).card ≤ ((-A).filter (0 < ·)).card := by
    rw [← Finset.card_neg]
    apply card_le_card
    intro x hx
    obtain ⟨a,ha,rfl⟩ := mem_neg.mp hx
    obtain ⟨hb,hc⟩ := mem_filter.mp ha
    obtain ⟨hd,he⟩ := mem_erase.mp hb
    exact mem_filter.mpr ⟨mem_neg.mpr ⟨a,he,rfl⟩, by omega⟩
  have he := card_filter_add_card_filter_not (s := A.erase 0) (0 < ·)
  have hlow : A.card - 1 ≤ (A.erase 0).card := by
    by_cases h : 0 ∈ A
    · rw [card_erase_of_mem h]
    · rw [erase_eq_of_notMem h]; omega
  obtain ⟨B,hB,hf,hb⟩ := positive_part (-A) (L := L) (by simpa) (by rw [card_neg]; omega)
  rw [card_neg] at hb
  exact ⟨-B,by simpa using neg_subset_neg hB, reflect hf, by rwa [card_neg]⟩

theorem concrete {L n : ℕ} (h : n ≤ 2^L) :
    n - 1 ≤ 8 * ((L+1)*(L+2)) * l n := by
  classical
  have hp : 0 < cost L := by unfold cost; positivity
  change n-1 ≤ cost L * Nat.findGreatest (Guarantees n) n
  apply (ceilDiv_le_iff_le_mul hp).mp
  apply Nat.le_findGreatest
  · rw [ceilDiv_le_iff_le_mul hp]
    exact (Nat.sub_le n _).trans (Nat.le_mul_of_pos_left n hp)
  · intro A hA
    obtain ⟨B,hB,hf,hb⟩ := signed_case A (L := L) (hA ▸ h)
    rw [hA] at hb
    exact ⟨B,hB,hf,(ceilDiv_le_iff_le_mul hp).mpr hb⟩


private lemma estimate (n : ℕ) (hn : 2 ≤ n) :
    (n : ℝ) ≤ (1024 * Real.log n ^ 2) * (l n : ℝ) := by
  let a := Nat.log 2 n
  have h := concrete (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).le
  have hd : n ≤ 2 * (8 * ((a+1+1)*(a+1+2)) * l n) :=
    (show n ≤ 2*(n-1) by omega).trans (Nat.mul_le_mul_left _ h)
  have hpow : (2 : ℝ)^a ≤ n := by
    exact_mod_cast Nat.pow_log_le_self 2 (show n ≠ 0 by omega)
  have hl := Real.log_le_log (by positivity) hpow
  rw [Real.log_pow] at hl
  have hp : (0 : ℝ) ≤ a := by positivity
  have h2 := Real.log_le_log (by norm_num : (0:ℝ) < 2) (show (2:ℝ) ≤ n by exact_mod_cast hn)
  have hu : (a : ℝ) + 3 ≤ 8 * Real.log n := by nlinarith [Real.log_two_gt_d9]
  have he : (n : ℝ) ≤ 2 * (8 * (((a:ℝ)+1+1)*(a+1+2)) * (l n : ℝ)) := by exact_mod_cast hd
  refine he.trans ?_
  rw [← mul_assoc, ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  calc
    _ ≤ 2*8 * ((8 * Real.log n) * (8 * Real.log n)) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact mul_le_mul (by linarith) (by linarith) (by positivity) (by linarith)
    _ = _ := by ring

theorem near : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      (n : ℝ) ^ (1 - ε) ≤ (l n : ℝ) := by
  intro ε hε
  have hs := (isLittleO_log_rpow_rpow_atTop 2 hε).def
    (show (0:ℝ) < 1/1024 by norm_num)
  filter_upwards [eventually_ge_atTop 2,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually hs] with n hn h
  have hn' : (0:ℝ) < n := by positivity
  have hp : (0:ℝ) < (n : ℝ)^ε := by positivity
  have h' : 1024 * Real.log n ^ 2 ≤ (n:ℝ)^ε := by
    simp only [Real.rpow_two, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (Real.log (n:ℝ))),
      abs_of_pos hp] at h
    linarith
  rw [Real.rpow_sub hn', Real.rpow_one, div_le_iff₀ hp, mul_comm]
  exact (estimate n hn).trans (mul_le_mul_of_nonneg_right h' (by positivity))


theorem solution : ¬ (∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      (l n : ℝ) < (n : ℝ) ^ (1 - c)) := by
  rintro ⟨c,hc,he⟩
  obtain ⟨n,hl,hu⟩ := ((near c hc).and he).exists
  exact hu.not_ge hl

end OpenProblemsAttempt

