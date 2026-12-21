import PayStar

/-!
# Projecting an output block onto the selected star

An input sending a positive amount loses only coordinates in the star
apart from its pivot. Such inputs inject into the codes of the local
price certificate. Every other sender must be present in every code.
-/
namespace FranklFour.High
open Finset UnionClosed FranklGraph FranklTransversal
noncomputable section
open scoped Classical
variable {n : Type*} [DecidableEq n]
    {A G S : Finset (Finset n)} {P s t B T Q : Finset n} {h : n → n} {p : n}
    {W : Finset n → Finset n → ℚ} {U : Finset n} {d : n → Option n}

def project (S : Finset (Finset n)) (B : Finset n) (p : n) :=
  B.erase p ∩ ground S

lemma projected (uc : IsUnionClosed A) (ht : t ∈ A) (mp : p ∈ senders A t B)
    (ms : s ∈ Inputs A p t) (nz : payAt S W p s t ≠ 0) :
    cut t p s ∈ (project S B p).powerset.filter
      (fun R ↦ R.Nonempty ∧ (senders A t B).erase p ⊆ R) := by
  obtain ⟨ne,sub,ss⟩ := cut_sets uc ht mp ms
  exact mem_filter.mpr ⟨mem_powerset.mpr (subset_inter sub (paid_ground nz)),ne,ss⟩

lemma output_projection (uc : IsUnionClosed A) (ht : t ∈ A)
    (mp : p ∈ senders A t B) (pet : Petals G p S) (tab : Prices S U d W) :
    (∑ s ∈ Inputs A p t, payAt S W p s t) ≤
      load S W (t ∩ ground S) (project S B p) ((senders A t B).erase p) := by
  let I := (Inputs A p t).filter fun s ↦ payAt S W p s t ≠ 0
  let F (R : Finset n) := ∑ e ∈ S.filter (fun e ↦ R ⊆ e), W ((t ∩ ground S) \ R) e
  have e : (∑ s ∈ Inputs A p t, payAt S W p s t) = ∑ R ∈ I.image (cut t p), F R := by
    rw [sum_image ((cut_inj A p t).mono (by exact fun _ h ↦ (mem_filter.mp h).1))]
    refine (sum_subset (show I ⊆ Inputs A p t from filter_subset _ _) ?_).symm.trans ?_
    · intro x hx nx
      by_contra nz
      exact nx (mem_filter.mpr ⟨hx,nz⟩)
    refine sum_congr rfl ?_
    intro x hx
    unfold payAt
    rw [trace_cut pet (mem_filter.mp hx).1]
    rfl
  rw [e]
  refine sum_le_sum_of_subset_of_nonneg ?_ ?_
  · intro R hr
    obtain ⟨s,hs,rfl⟩ := mem_image.mp hr
    exact projected uc ht mp (mem_filter.mp hs).1 (mem_filter.mp hs).2
  intro R _ _
  exact sum_nonneg fun _ he ↦ tab.nonneg _ _ (mem_filter.mp he).1

lemma marks_eq (ug : T ⊆ ground S) : T ∩ (ground S \ P) = T \ P := by
  ext x
  simp only [mem_inter,mem_sdiff]
  exact ⟨fun h ↦ ⟨h.1,h.2.2⟩,fun h ↦ ⟨h.1,ug h.1,h.2⟩⟩

lemma erase_marks (hp : p ∈ P) (V : Finset n) : V.erase p \ P = V \ P := by
  ext x
  simp only [mem_sdiff,mem_erase]
  exact ⟨fun h ↦ ⟨h.1.2,h.2⟩,fun h ↦ ⟨⟨fun eq ↦ h.2 (eq.symm ▸ hp),h.1⟩,h.2⟩⟩

lemma projection_cap (hp : p ∈ P) (pb : p ∈ B) (hi : B.card ≤ 4)
    (md : (B \ P).card ≤ 1) (qt : Q ⊆ T) (tb : T ⊆ B.erase p) :
    highCap (T.card+1) (Q.card+1) (T \ P).card (Q \ P).card ≤
      highCap B.card (Q.card+1) (B \ P).card (Q \ P).card := by
  have l := card_le_card qt
  have e := card_le_card tb
  have R := card_erase_add_one pb
  have k := card_le_card (show T ∩ P ⊆ B.erase p ∩ P from
    inter_subset_inter tb Subset.rfl)
  have r := card_sdiff_add_card_inter T P
  have a := card_sdiff_add_card_inter (B.erase p) P
  rw [erase_marks hp] at a
  have b := card_le_card (show Q \ P ⊆ B \ P from
    sdiff_subset_sdiff ((qt.trans tb).trans (erase_subset _ _)) Subset.rfl)
  have c := card_le_card (show Q \ P ⊆ Q from sdiff_subset)
  exact cap_mono (by omega) (by omega) (by omega) hi (by omega) (by omega) (by omega)

lemma sender_card (mp : p ∈ senders A t B) :
    1 ≤ (senders A t B).card ∧ (senders A t B).card ≤ B.card :=
  ⟨card_pos.mpr ⟨_,mp⟩,card_le_card (fun _ m ↦ (sender_block m).2.1)⟩

lemma output_limit (cfg : Setup A G P h) (hp : p ∈ P)
    (ht : t ∈ A) (hb : B ∈ Blocks A t) (mp : p ∈ senders A t B)
    (pet : Petals G p S) (tab : Prices S (ground S \ P) (flag p h) W) :
    (∑ s ∈ Inputs A p t, payAt S W p s t) ≤
      highCap B.card (senders A t B).card (B \ P).card (senders A t B \ P).card := by
  obtain ⟨a,ha⟩ := group_nonempty hb
  obtain ⟨lo,hi⟩ := block_size cfg.gen cfg.uc ht cfg.small ha
  have md := subordinates cfg ht hb
  have pb := (sender_block mp).2.1
  by_cases nz : (∑ s ∈ Inputs A p t, payAt S W p s t) = 0
  · rw [nz]
    have sl := sender_card mp
    have r := card_le_card (show senders A t B \ P ⊆ B \ P from
      sdiff_subset_sdiff (fun _ m ↦ (sender_block m).2.1) Subset.rfl)
    have less := card_le_card (show senders A t B \ P ⊆ (senders A t B).erase p by
      intro q m
      obtain ⟨inZ,out⟩ := mem_sdiff.mp m
      exact mem_erase.mpr ⟨fun eq ↦ out (eq.symm ▸ hp),inZ⟩)
    have := card_erase_add_one mp
    exact cap_nonneg sl.1 sl.2 hi md (by omega) (by omega) (by omega)
  obtain ⟨s,ms,sp⟩ := exists_ne_zero_of_sum_ne_zero nz
  let T := project S B p
  let Q := (senders A t B).erase p
  have sub : T ⊆ B.erase p := inter_subset_left
  have tg : T ⊆ ground S := inter_subset_right
  have qt : Q ⊆ T :=
    let hm := mem_filter.mp (projected cfg.uc ht mp ms sp)
    hm.2.2.trans (mem_powerset.mp hm.1)
  have tb : T ⊆ B := sub.trans (erase_subset _ _)
  have ty : T ⊆ t ∩ ground S := subset_inter
    (fun _ hq ↦ lost_subset (show _ ∈ Lost A t p by rw [(sender_block mp).1]; exact tb hq)) tg
  have tc : T.card ≤ 3 := by
    have := card_erase_add_one pb
    have := card_le_card sub
    omega
  have ml : (T ∩ (ground S \ P)).card ≤ 1 := by
    rw [marks_eq tg]
    exact (card_le_card (sdiff_subset_sdiff tb Subset.rfl)).trans md
  have lim (e) (he : e ∈ S) (ey : e ⊆ t ∩ ground S) : T ⊆ e := by
    intro q hq
    have pt : p ∈ t := lost_subset (show p ∈ Lost A t p by rw [(sender_block mp).1];exact pb)
    have eq := (sender_block mp).1
    have mem := requires cfg.uc (show q ∈ Lost A t p by rw [eq]; exact tb hq)
      (chosen cfg pet he) (insert_subset pt (ey.trans inter_subset_left)) (mem_insert_self _ _)
    exact (mem_insert.mp mem).resolve_left (mem_erase.mp (sub hq)).1
  have imp (u) (hu : u ∈ T ∩ (ground S \ P)) (dom : flag p h u = none) : u ∈ Q := by
    have ut := (mem_inter.mp hu).1
    have eq : h u = p := by
      unfold flag at dom
      split at dom
      · assumption
      contradiction
    exact mem_erase.mpr ⟨(mem_erase.mp (sub ut)).1,subordinate_sender cfg mp (tb ut) eq ht⟩
  have z := tab.bound _ _ _ inter_subset_right ty tc ml qt lim imp
  rw [marks_eq tg,marks_eq (qt.trans tg)] at z
  have bound := z.trans (projection_cap hp pb hi md qt sub)
  unfold Q at bound
  rw [card_erase_add_one mp,erase_marks hp] at bound
  exact (output_projection cfg.uc ht mp pet tab).trans bound

end
end FranklFour.High
