import study.TraceCheck

/-! From integer table bounds to rational prices for the heavy-pivot extension argument. -/
namespace FranklFour.High.Tab
open Finset

noncomputable section
open scoped Classical

def weights (r : Table) (S : Finset Cell) (U : Cell) (h : Point → Option Point)
    (s e : Cell) : ℚ :=
  if Eligible S U h s then (price r (enc s) (enc e):ℚ)/10 else 0

variable {r : Table} {S : Finset Cell} {U T Q y : Cell} {h : Point → Option Point}

lemma Matches.sum (hr : Matches r S) (f : ℕ → ℕ) :
    (∑ e ∈ S, f (enc e)) = (r.petals.map f).sum := by
  rw [←List.sum_toFinset f hr.nodup,hr.petals,Finset.sum_image enc_injective.injOn]

lemma total_eq (hr : Matches r S) (hg : good r = true) (hm : Marked S U h) (hf : Fits r U)
    {s : Cell} (hs : Eligible S U h s) :
    (∑ e ∈ S, weights r S U h s e) = 1 := by
  simp only [weights,if_pos hs,←sum_div,←Nat.cast_sum]
  rw [hr.sum (price r (enc s)),good_trace hr hg hm hf hs]
  norm_num

lemma cost_eq (hr : Matches r S) {s : Cell} (hs : Eligible S U h s) (R : Cell) :
    (∑ e ∈ S.filter (fun e ↦ R ⊆ e), weights r S U h s e) =
      (amount r (enc s) (enc R):ℚ)/10 := by
  simp only [weights,if_pos hs,←sum_div,←Nat.cast_sum]
  rw [amount,←hr.sum]
  congr 2
  simp [sum_filter,enc_sub]

lemma each_cost (hr : Matches r S) (hm : Marked S U h) (hl : (T ∩ U).card ≤ 1)
    {R : Cell} (hR : R ⊆ y) :
    (∑ e ∈ S.filter (fun e ↦ R ⊆ e), weights r S U h (y \ R) e) ≤
      (received r (enc y) (enc (T ∩ U)) (dom r (enc (T ∩ U))) (enc R):ℚ)/10 := by
  by_cases hs : Eligible S U h (y \ R)
  · have hv := generic_admit hr hm hl hs
    rw [cost_eq hr hs]
    simp only [received,←enc_sdiff hR,if_pos hv,le_refl]
  simp only [weights,if_neg hs,sum_const_zero]
  positivity

lemma extend_list (f : ℕ → ℕ) {A : Finset ℕ} {l : List ℕ} (hs : ∀ i ∈ A, i ∈ l) :
    (∑ i ∈ A, f i) ≤ (l.map f).sum := by
  induction l generalizing A with
  | nil =>
    have he : A = ∅ := eq_empty_iff_forall_notMem.mpr (fun _ h ↦ by simpa using hs _ h)
    simp [he]
  | cons a l ih =>
    rw [List.map_cons,List.sum_cons]
    by_cases ha : a ∈ A
    · rw [←add_sum_erase _ _ ha]
      apply Nat.add_le_add_left
      apply ih
      intro i hi
      obtain ⟨hne,h⟩ := mem_erase.mp hi
      exact (List.mem_cons.mp (hs i h)).resolve_left hne
    apply le_trans _ (Nat.le_add_left _ _)
    apply ih
    intro i hi
    exact (List.mem_cons.mp (hs i hi)).resolve_left (fun he ↦ ha (he ▸ hi))

lemma sum_codes (f : ℕ → ℕ) (T Q : Cell) :
    (∑ R ∈ T.powerset.filter (fun R ↦ R.Nonempty ∧ Q ⊆ R), f (enc R)) ≤
      ((codes (enc T) (enc Q)).map f).sum := by
  rw [←sum_image enc_injective.injOn]
  apply extend_list
  intro i hi
  obtain ⟨R,hR,rfl⟩ := mem_image.mp hi
  obtain ⟨hs,hn,hq⟩ := mem_filter.mp hR
  apply List.mem_filter.mpr
  exact ⟨sets_mem (mem_powerset.mp hs),Bool.and_eq_true_iff.mpr
    ⟨bne_iff_ne.mpr (mt enc_zero.mp hn.ne_empty),enc_sub.mpr hq⟩⟩

lemma numeric_cost (hr : Matches r S) (hg : good r = true) (hm : Marked S U h) (hf : Fits r U)
    (hy : y ⊆ ground S) (ht : T ⊆ y) (hk : T.card ≤ 3) (hl : (T ∩ U).card ≤ 1) (hq : Q ⊆ T)
    (hp : ∀ x ∈ T ∩ U, h x = none → x ∈ Q) :
    load S (weights r S U h) y T Q ≤
      (limit T.card Q.card (T ∩ U).card (Q ∩ U).card:ℚ)/10 := by
  let f := received r (enc y) (enc (T ∩ U)) (dom r (enc (T ∩ U)))
  have he := (sum_codes f T Q).trans (good_output hr hg hm hf hy ht hk hl hq hp)
  unfold load
  apply (sum_le_sum (fun R hR ↦ each_cost hr hm hl
    ((mem_powerset.mp (mem_filter.mp hR).1).trans ht))).trans
  rw [←sum_div,←Nat.cast_sum]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr he) (by norm_num)

set_option maxHeartbeats 700000 in
lemma integer_cap {k j d a : ℕ} (hk : k ≤ 3) (hj : j ≤ k) (hd : d ≤ 1)
    (ha : a ≤ d) (haj : a ≤ j) (he : j=k → d=a) :
    (limit k j d a:ℚ)/10 ≤ highCap (k+1) (j+1) d a := by
  have hu : j ≤ 3 := by omega
  have hv : a ≤ 1 := by omega
  interval_cases k <;> interval_cases j <;> interval_cases d <;> interval_cases a <;>
    first | omega | norm_num [limit,highCap,subCap]

theorem sound (hr : Matches r S) (hg : good r = true) (hm : Marked S U h) (hf : Fits r U) :
    ∃ W, Prices S U h W := by
  refine ⟨weights r S U h,?_,?_,fun _ hs ↦ total_eq hr hg hm hf hs,?_⟩
  · intro s e _
    unfold weights
    split <;> positivity
  · intro s
    by_cases hs : Eligible S U h s
    · exact (total_eq hr hg hm hf hs).le
    simp [weights,hs]
  intro y T Q hy ht hk hl hq _ hp
  apply (numeric_cost hr hg hm hf hy ht hk hl hq hp).trans
  apply integer_cap hk (card_le_card hq) hl
    (card_le_card (inter_subset_inter hq Subset.rfl)) (card_le_card inter_subset_left)
  intro he
  rw [eq_of_subset_of_card_le hq he.ge]

end

end FranklFour.High.Tab
