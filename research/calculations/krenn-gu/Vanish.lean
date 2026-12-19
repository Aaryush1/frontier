import Response
/-!  The Krenn–Gu equation system. -/
open MonochromaticQuantumGraph
namespace OpenProblemsAttempt.KG
noncomputable section
variable {I : Type} [DecidableEq I] {S : Finset I} {c : Net I} {p : I}

lemma repeated (hc : Base c S p) (ho : Odd S.card) (l : Tokens) (b : Col)
    (hl : pureVal c S p l b ≠ 0) (hn : 1 < l.card) :
    ∃ (a : Col) (v : Tokens), v.card = l.card ∧ 1 < v.count a ∧ pureVal c S p v a ≠ 0 := by
  obtain ⟨d,hd,_⟩ := col_third b b
  obtain ⟨t,ht,_⟩ := exchange hc ho hd.symm hl
  subst l
  simp only [Multiset.card_cons] at hn
  obtain ⟨a,ha⟩ := Multiset.card_pos_iff_exists_mem.mp (show 0 < t.card by omega)
  exact ⟨a,a ::ₘ t,by simp,by simpa using Multiset.count_pos.mpr ha,
    transfer_any hc ho b a t hl⟩

lemma pure_vanish (hc : Base c S p) (ho : Odd S.card) (l : Tokens)
    (b : Col) (hn : 1 < l.card) : pureVal c S p l b = 0 := by
  by_contra hl
  let P (n : ℕ) := ∃ (v : Tokens) (i : Col),
    v.card = n ∧ 1 < v.card ∧ pureVal c S p v i ≠ 0
  have bound (n) (h : P n) : n ≤ S.card := by
    obtain ⟨v,i,rfl,_,e⟩ := h
    exact pure_size e
  obtain ⟨m,⟨v,i,vm,vn,ve⟩,large⟩ := maximal bound ⟨l.card,l,b,rfl,hn,hl⟩
  obtain ⟨a,w,wv,wn,we⟩ := repeated hc ho v i ve vn
  let Q (n : ℕ) := ∃ (t : Tokens) (j : Col), t.card = m ∧ t.count a = n ∧ 1 < n ∧
    pureVal c S p t j ≠ 0
  have bnd (n) (h : Q n) : n ≤ m := by
    obtain ⟨t,j,tm,rfl,_⟩ := h
    exact (Multiset.count_le_card a t).trans tm.le
  obtain ⟨n,⟨t,j,tm,tc,tn,te⟩,maxCount⟩ :=
    maximal bnd ⟨w.count a,w,a,wv.trans vm,rfl,wn,we⟩
  have too (k : Tokens) (hk : k.card = m) (hk' : n < k.count a) (z : Col) :
      pureVal c S p k z = 0 := by
    by_contra hz
    exact maxCount _ hk' ⟨k,z,hk,rfl,by omega,hz⟩
  have diff (d : Col) (hd : d ≠ a) : pureVal c S p t d = 0 := by
    by_contra hx
    obtain ⟨u,hu,he⟩ := exchange hc ho hd hx
    rw [hu,Multiset.count_cons_of_ne hd.symm] at tc
    apply he
    exact too _ (by simpa [hu] using tm) (by rw [Multiset.count_cons_self,tc];omega) _
  have eq : j = a := by by_contra hj; exact te (diff _ hj)
  subst j
  obtain ⟨d,hd,_⟩ := col_third a a
  obtain ⟨v',hv'⟩ := Multiset.exists_cons_of_mem
    (Multiset.count_pos.mp (show 0 < t.count a by omega))
  rw [hv',Multiset.count_cons_self] at tc
  obtain ⟨u,hu⟩ := Multiset.exists_cons_of_mem
    (Multiset.count_pos.mp (show 0 < v'.count a by omega))
  have hne : pureVal c S p (d ::ₘ a ::ₘ u) d ≠ 0 := by
    apply transfer_any hc ho a d
    rwa [← hu,← hv']
  have hw := transfer_root c S p (solid a) (solid d) (a ::ₘ t) (d ::ₘ u)
  unfold move at hw
  have big (x : Col) (k : Col) : pureVal c S p (x ::ₘ a ::ₘ t) k = 0 := by
    by_contra he
    exact large (m+2) (by omega) ⟨_,k,by simp [tm],by simp,he⟩
  rw [each_zero (s := d ::ₘ u) (by
    intro x r _
    rw [contrast_det hc ho hd.symm,big,big,zero_mul,zero_mul,sub_zero]),
    sub_zero] at hw
  rw [each_at a (pureVal c S p t a * pureVal c S p (d ::ₘ a ::ₘ u) d) (by
    intro x r hr
    rw [contrast_det hc ho hd.symm]
    by_cases hx : x = a
    · subst x
      rw [(Multiset.cons_inj_right a).mp hr,diff d hd,if_pos rfl,
        Multiset.cons_swap a d,zero_mul,sub_zero]
    · have mr := congrArg Multiset.card hr
      simp only [Multiset.card_cons] at mr
      have cr := congrArg (Multiset.count a) hr
      rw [Multiset.count_cons_of_ne (Ne.symm hx),Multiset.count_cons_self,hv',
        Multiset.count_cons_self] at cr
      have hh := too r (by omega) (by omega)
      rw [hh,hh,zero_mul,zero_mul,sub_zero,if_neg hx])] at hw
  rw [Multiset.count_cons_self] at hw
  exact (mul_ne_zero (by norm_cast) (mul_ne_zero te hne)) hw

lemma binary_vanish (hc : Base c S p) (ho : Odd S.card) (l : Tokens)
    (hn : 1 < l.card) (w : Wd I) {a : Col} (avoid : ∀ i ∈ S, w i ≠ a) :
    response c S p l w = 0 := by
  by_cases h : ∃ b, Pure S w b
  · obtain ⟨b,hb⟩ := h
    rw [response_local c S p l (v := solid b) hb]
    exact pure_vanish hc ho _ b hn
  push Not at h
  exact mixed_vanish hc avoid h _

end
end OpenProblemsAttempt.KG

