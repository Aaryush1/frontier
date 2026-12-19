import FormalConjectures.ErdosProblems.«766»
/-!
# A quantitative version of the forcing-number inequality in Erdős 766

Deleting one edge can reduce the number witnessed by a fixed vertex injection
by at most one. We prove a gap estimate for every n ≥ k up to and including
the first impossible edge count. This concerns the varying subgraph f₁ only.

Prior formal result for part (ii): lefttosolve2/open-math-agents,
proofs/Erdos766.erdos_766.parts.ii.lean. Independent proof below.
-/
open Filter Erdos766 SimpleGraph
open scoped SimpleGraph

namespace OpenProblemsAttempt

variable {n k l r : ℕ}

private theorem truncate_edges (H : SimpleGraph (Fin k)) (h : l ≤ H.edgeSet.ncard) :
    ∃ J : SimpleGraph (Fin k), J.edgeSet.ncard = l ∧ J ≤ H := by
  obtain ⟨S, hs, hS⟩ := Set.exists_subset_card_eq h
  have hs' : (fromEdgeSet S).edgeSet = S :=
    (edgeSet_eq_iff _ S).mpr ⟨rfl, (show Disjoint H.edgeSet Sym2.diagSet from
      (edgeSet_eq_iff H H.edgeSet).mp rfl |>.2).mono_left hs⟩
  exact ⟨fromEdgeSet S, by rw [hs', hS], edgeSet_subset_edgeSet.mp (by rw [hs']; exact hs)⟩

private theorem full_edges (k : ℕ) : (⊤ : SimpleGraph (Fin k)).edgeSet.ncard = k.choose 2 := by
  rw [← coe_edgeFinset, Set.ncard_coe_finset, card_edgeFinset_top_eq_card_choose_two,
    Fintype.card_fin]

private theorem spec (n k r : ℕ) : ∀ G : SimpleGraph (Fin n),
    G.edgeSet.ncard = forcingNumber n k r →
    ∃ H : SimpleGraph (Fin k), H.edgeSet.ncard = r ∧ H ⊑ G := by
  unfold forcingNumber
  apply Nat.sInf_mem (s := {m : ℕ | ∀ G : SimpleGraph (Fin n), G.edgeSet.ncard = m →
    ∃ H : SimpleGraph (Fin k), H.edgeSet.ncard = r ∧ H ⊑ G})
  refine ⟨n.choose 2 + 1, fun G hG ↦ ?_⟩
  have h : G.edgeSet.ncard ≤ (⊤ : SimpleGraph (Fin n)).edgeSet.ncard :=
    Set.ncard_le_ncard (edgeSet_subset_edgeSet.mpr le_top)
  rw [full_edges] at h
  omega

private theorem pull (f : Fin k ↪ Fin n) (G : SimpleGraph (Fin n)) (e : Sym2 (Fin k)) :
    e ∈ (G.comap f).edgeSet ↔ Sym2.map f e ∈ G.edgeSet := by
  induction e using Sym2.ind with
  | _ a b => rfl


/-- An extra edge can account for at most one of the witness edges. -/
private theorem drop_one {G G' : SimpleGraph (Fin n)} {e : Sym2 (Fin n)}
    (he : G'.edgeSet = insert e G.edgeSet) {H : SimpleGraph (Fin k)}
    (hH : H ⊑ G') (hl : l < H.edgeSet.ncard) :
    ∃ J : SimpleGraph (Fin k), J.edgeSet.ncard = l ∧ J ⊑ G := by
  obtain ⟨f, hf⟩ := isContained_iff_exists_le_comap.mp hH
  let S := {d : Sym2 (Fin k) | Sym2.map f d = e}
  have hS : S.ncard ≤ 1 := by
    apply (Set.ncard_le_one_iff).mpr
    intro a b ha hb
    exact Sym2.map.injective f.injective
      (Eq.trans (show _ = e from ha) (Eq.symm hb))
  have hsub : H.edgeSet ⊆ (G.comap f).edgeSet ∪ S := by
    intro d hd
    have hd' := (pull f G' d).mp (edgeSet_subset_edgeSet.mpr hf hd)
    rw [he, Set.mem_insert_iff] at hd'
    exact hd'.elim (fun h ↦ .inr h) (fun h ↦ .inl ((pull f G d).mpr h))
  have hb := (Set.ncard_le_ncard hsub).trans (Set.ncard_union_le _ _)
  obtain ⟨J, hJ, hle⟩ := truncate_edges (l := l) (G.comap f) (by omega)
  exact ⟨J, hJ, isContained_iff_exists_le_comap.mpr ⟨f, hle⟩⟩

theorem step (hkn : k ≤ n) (hl : l ≤ k.choose 2) :
    forcingNumber n k l < forcingNumber n k (l+1) := by
  have hpos : forcingNumber n k (l+1) ≠ 0 := by
    intro h
    obtain ⟨H, hH, hc⟩ := spec n k (l+1) ⊥ (by simp [h])
    obtain ⟨f, hf⟩ := isContained_iff_exists_le_comap.mp hc
    have hn : H = ⊥ := bot_unique (fun _ _ h ↦ (show False from hf h).elim)
    simp [hn] at hH
  suffices forcingNumber n k l ≤ forcingNumber n k (l+1) - 1 by omega
  apply forcingNumber_le
  intro G hG
  by_cases h : G = ⊤
  · subst G
    obtain ⟨H, hH, _⟩ := truncate_edges (l := l) (⊤ : SimpleGraph (Fin k))
      (by rw [full_edges]; exact hl)
    exact ⟨H, hH, isContained_top_iff.mpr ⟨Fin.castLEEmb hkn⟩⟩
  have hlt : G.edgeSet ⊂ (⊤ : SimpleGraph (Fin n)).edgeSet :=
    ⟨edgeSet_subset_edgeSet.mpr le_top, fun h' ↦ h (top_unique (edgeSet_subset_edgeSet.mp h'))⟩
  obtain ⟨e, he, hn⟩ := Set.exists_of_ssubset hlt
  let G' := fromEdgeSet (insert e G.edgeSet)
  have hG' : G'.edgeSet = insert e G.edgeSet := by
    apply (edgeSet_eq_iff _ _).mpr
    refine ⟨rfl, ((edgeSet_eq_iff ⊤ _).mp rfl).2.mono_left ?_⟩
    exact Set.insert_subset he hlt.1
  obtain ⟨H, hH, hc⟩ := spec n k (l+1) G' (by
    rw [hG', Set.ncard_insert_of_notMem hn]; omega)
  exact drop_one hG' hc (by omega)


/-- The gap is at least the change in requested edges, all the way to
the first impossible edge count. This includes k = 0,1. -/
theorem forcing_gap (hkn : k ≤ n) (hl : l ≤ r) (hr : r ≤ k.choose 2 + 1) :
    forcingNumber n k l + (r - l) ≤ forcingNumber n k r := by
  induction r, hl using Nat.le_induction with
  | base => simp
  | succ r h ih =>
    have hh := ih (by omega)
    have hi := step (l := r) hkn (by omega)
    omega

theorem solution : ∀ k : ℕ, ∀ᶠ n : ℕ in atTop,
    StrictMonoOn (forcingNumber n k) (Set.Ioc k (k ^ 2 / 4)) := by
  intro k
  filter_upwards [eventually_ge_atTop k] with n hkn
  intro l _ r hr h
  have hchoose : k ^ 2 / 4 ≤ k.choose 2 + 1 := by
    rw [Nat.choose_two_right, Nat.mul_sub_left_distrib, mul_one, sq]
    have hs : 2 * k ≤ k * k + 1 := by nlinarith [Nat.zero_le (k-1)]
    omega
  have hg := forcing_gap hkn h.le (hr.2.trans hchoose)
  omega

end OpenProblemsAttempt

