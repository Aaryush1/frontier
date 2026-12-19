import Network
/-!  The Krenn–Gu equation system. -/
open MonochromaticQuantumGraph
namespace OpenProblemsAttempt.KG
noncomputable section
variable {A I : Type}

lemma each_count [DecidableEq A] (s : Multiset A) (a : A) (k : ℂ) :
    each s (fun b _ => if b = a then k else 0) = ↑(s.count a) * k := by
  induction s using Multiset.induction with
  | empty => simp
  | cons b s ih =>
    rw [each_cons,ih]
    by_cases h : b = a
    · subst b; rw [if_pos rfl,Multiset.count_cons_self]; push_cast; ring
    · rw [if_neg h,Multiset.count_cons_of_ne (Ne.symm h),zero_add]

lemma each_at [DecidableEq A] {s : Multiset A} (a : A) (k : ℂ) {f : A → Multiset A → ℂ}
    (h : ∀ b t, b ::ₘ t = s → f b t = if b = a then k else 0) :
    each s f = ↑(s.count a) * k :=
  (each_eq h).trans (each_count s a k)

def solid (a : Col) : Wd I := fun _ => a

variable [DecidableEq I] {S : Finset I} {w : Wd I} {a b : Col}

lemma form_hit (avoid : ∀ i ∈ S, w i ≠ a) (f : Wd I → ℂ) :
    form S w (solid a) f (delta S a) = f w := by
  unfold form altSum
  rw [Finset.sum_eq_single_of_mem ∅ (Finset.mem_powerset.mpr (Finset.empty_subset _))]
  · have h : sel ∅ w (solid a) = w := by funext i; simp [sel]
    have k : Pure S (sel ∅ (solid a) w) a := by intro i _; simp [sel,solid]
    dsimp only
    rw [h,delta_eq k]
    simp
  · intro T hT ht
    obtain ⟨i,hi⟩ := Finset.nonempty_iff_ne_empty.mpr ht
    have z : ¬ Pure S (sel T (solid a) w) a := by
      intro g
      have h := (Finset.mem_powerset.mp hT) hi
      exact avoid i h (by simpa [sel,hi] using g i h)
    dsimp only
    rw [delta_ne z,mul_zero,mul_zero]

lemma form_miss (hab : a ≠ b) (ha : ¬ Pure S w b) (f : Wd I → ℂ) :
    form S w (solid a) f (delta S b) = 0 := by
  apply Finset.sum_eq_zero
  intro T _
  have z : ¬ Pure S (sel T (solid a) w) b := by
    intro h
    apply ha
    intro i hi
    have e := h i hi
    by_cases hi' : i ∈ T
    · simpa [sel,hi'] using e
    · exact False.elim (hab (by simpa [sel,hi',solid] using e))
  dsimp only
  rw [delta_ne z,mul_zero,mul_zero]

def Base (c : Net I) (S : Finset I) (p : I) : Prop :=
  ∀ (a : Col) (w : Wd I), mom c S {(p,a)} w = delta S a w

abbrev Tokens := Multiset Col

def rows (p : I) (L : Tokens) : Rows I := L.map (Prod.mk p)

def response (c : Net I) (S : Finset I) (p : I) (L : Tokens) :=
  mom c S (rows p L)
def pureVal (c : Net I) (S : Finset I) (p : I) (L : Tokens) (a : Col) :=
  response c S p L (solid a)
def contrast (c : Net I) (S : Finset I) (p : I) (w v : Wd I) (l r : Tokens) :=
  form S w v (response c S p l) (response c S p r)

variable {c : Net I} {p : I}

omit [DecidableEq I] in
lemma response_one (hc : Base c S p) (a : Col) :
    response c S p {a} = delta S a := by
  funext w
  simpa [response,rows] using hc a w

omit [DecidableEq I] in
lemma response_local (c : Net I) (S : Finset I) (p : I) (L : Tokens)
    {w v : Wd I} (h : ∀ i ∈ S, w i = v i) : response c S p L w = response c S p L v :=
  congr_mom _ _ _ h

lemma transfer_root (c : Net I) (S : Finset I) (p : I) (w v : Wd I) (l r : Tokens) :
    move (contrast c S p w v) l r = 0 := by
  have e := ward c S w v (rows p l) (rows p r)
  unfold rows at e
  rw [move_map] at e
  exact e

lemma mixed_vanish (hc : Base c S p) (avoid : ∀ i ∈ S, w i ≠ a)
    (mix : ∀ b, ¬ Pure S w b) (l : Tokens) : response c S p l w = 0 := by
  have e := transfer_root c S p w (solid a) (a ::ₘ l) 0
  rw [move,each_nil,sub_zero] at e
  rw [each_at a (response c S p l w) (by
    intro b t ht
    simp only [contrast,Multiset.cons_zero,response_one hc]
    by_cases hb : b = a
    · subst b
      have he := (Multiset.cons_inj_right a).mp ht
      rw [if_pos rfl,form_hit avoid,he]
    · rw [if_neg hb,form_miss (Ne.symm hb) (mix b)])] at e
  rw [Multiset.count_cons_self] at e
  exact (mul_eq_zero.mp e).resolve_left (by norm_cast)

end
end OpenProblemsAttempt.KG

namespace OpenProblemsAttempt.KG
noncomputable section
variable {I : Type} [DecidableEq I] {S : Finset I} {a b : Col}

lemma col_third (a b : Col) : ∃ h : Col, h ≠ a ∧ h ≠ b := by
  fin_cases a <;> fin_cases b <;> decide

lemma contrast_det {c : Net I} {p : I} (hc : Base c S p)
    (ho : Odd S.card) (hab : a ≠ b) (l r : Tokens) :
    contrast c S p (solid a) (solid b) l r =
      pureVal c S p l a * pureVal c S p r b - pureVal c S p l b * pureVal c S p r a := by
  let F (T : Finset I) := (-1:ℂ)^T.card *
    (response c S p l (sel T (solid a) (solid b)) * response c S p r (sel T (solid b) (solid a)))
  have emp : ∅ ∈ S.powerset := Finset.mem_powerset.mpr (Finset.empty_subset _)
  have ne : S ≠ ∅ := by intro h; simp [h] at ho
  have full : S ∈ S.powerset.erase ∅ :=
    Finset.mem_erase.mpr ⟨ne,Finset.mem_powerset.mpr (Finset.Subset.refl S)⟩
  have hmix (T : Finset I) (ht : T ∈ S.powerset.erase ∅) (hnt : T ≠ S) : F T = 0 := by
    obtain ⟨hne,ht⟩ := Finset.mem_erase.mp ht
    have sub := Finset.mem_powerset.mp ht
    obtain ⟨i,hi⟩ := Finset.nonempty_iff_ne_empty.mpr hne
    have ns : ¬ S ⊆ T := fun h => hnt (Finset.Subset.antisymm sub h)
    obtain ⟨j,hj,hj'⟩ := Finset.not_subset.mp ns
    obtain ⟨d,hda,hdb⟩ := col_third a b
    have avoid : ∀ k ∈ S, sel T (solid a) (solid b) k ≠ d := by
      intro k _
      by_cases h : k ∈ T <;> simp [sel,solid,h,hda.symm,hdb.symm]
    have mix : ∀ x, ¬ Pure S (sel T (solid a) (solid b)) x := by
      intro x he
      exact hab (by simpa [sel,solid,hi,hj'] using (he j hj).trans (he i (sub hi)).symm)
    unfold F
    rw [mixed_vanish hc avoid mix l,zero_mul,mul_zero]
  have f₀ : F ∅ = pureVal c S p l a * pureVal c S p r b := by
    have eq (x y : Col) : sel (∅ : Finset I) (solid x) (solid y) = solid x := by
      funext i; simp [sel]
    simp only [F,eq,pureVal,Finset.card_empty,pow_zero,one_mul]
  have f₁ : F S = - (pureVal c S p l b * pureVal c S p r a) := by
    have eq (x y : Col) (s : Tokens) :
        response c S p s (sel S (solid x) (solid y)) = pureVal c S p s y :=
      response_local c S p s (fun i hi => by simp [sel,hi])
    unfold F
    rw [eq,eq,ho.neg_one_pow,neg_one_mul]
  change (∑ T ∈ S.powerset, F T) = _
  rw [← Finset.sum_erase_add S.powerset F emp,Finset.sum_eq_single_of_mem S full hmix,f₀,f₁]
  ring

end
end OpenProblemsAttempt.KG

namespace OpenProblemsAttempt.KG
noncomputable section

lemma maximal {P : ℕ → Prop} {n : ℕ} (bound : ∀ k, P k → k ≤ n)
    (ex : ∃ k, P k) : ∃ m, P m ∧ ∀ k, m < k → ¬ P k := by
  classical
  obtain ⟨k,hk⟩ := ex
  exact ⟨Nat.findGreatest P n, Nat.findGreatest_spec (bound k hk) hk, fun l hl h =>
    Nat.findGreatest_is_greatest hl (bound l h) h⟩

variable {I : Type} [DecidableEq I] {S : Finset I} {c : Net I} {p : I}
  {l : Tokens} {a b : Col}

omit [DecidableEq I] in
lemma singleton_pure (hc : Base c S p) (ho : Odd S.card) (i j : Col) :
    pureVal c S p {i} j = if i=j then 1 else 0 := by
  unfold pureVal
  rw [response_one hc]
  by_cases h : i = j
  · subst j
    rw [if_pos rfl]
    exact delta_eq fun _ _ => rfl
  · rw [if_neg h]
    apply delta_ne
    intro he
    obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < S.card from ho.pos)
    exact h (he x hx).symm

lemma exchange (hc : Base c S p) (ho : Odd S.card) (hab : a ≠ b)
    (hl : pureVal c S p l a ≠ 0) :
    ∃ t, l = a ::ₘ t ∧ pureVal c S p (b ::ₘ t) b ≠ 0 := by
  by_contra! h
  have e := transfer_root c S p (solid a) (solid b) (b ::ₘ l) 0
  rw [move,each_nil,sub_zero] at e
  rw [each_at b (pureVal c S p l a) (by
    intro i u hu
    rw [contrast_det hc ho hab,Multiset.cons_zero,singleton_pure hc ho,singleton_pure hc ho]
    by_cases hi : i=b
    · subst i
      have he := (Multiset.cons_inj_right b).mp hu
      simp [he,hab.symm]
    by_cases hj : i=a
    · subst i
      have hm : a ∈ l := by
        have z : a ∈ b ::ₘ l := hu ▸ Multiset.mem_cons_self _ _
        simpa [hab] using z
      obtain ⟨t,ht⟩ := Multiset.exists_cons_of_mem hm
      have hh := h t ht
      rw [ht,Multiset.cons_swap b a] at hu
      have he := (Multiset.cons_inj_right a).mp hu
      simp [he,hh,hab]
    simp [hi,hj])] at e
  rw [Multiset.count_cons_self] at e
  exact hl ((mul_eq_zero.mp e).resolve_left (by norm_cast))

lemma transfer_any (hc : Base c S p) (ho : Odd S.card) (a b : Col) (t : Tokens)
    (hl : pureVal c S p (a ::ₘ t) a ≠ 0) : pureVal c S p (b ::ₘ t) b ≠ 0 := by
  by_cases he : a=b
  · exact he ▸ hl
  obtain ⟨u,hu,h⟩ := exchange hc ho he hl
  rwa [(Multiset.cons_inj_right a).mp hu]

omit [DecidableEq I] in
lemma pure_size (h : pureVal c S p l a ≠ 0) : l.card ≤ S.card := by
  by_contra! hne
  apply h
  unfold pureVal response mom
  exact too_many c _ _ (by simpa [textAt,rows] using hne)

end
end OpenProblemsAttempt.KG

