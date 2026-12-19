import Sides
/-!  The Krenn–Gu equation system. -/
open MonochromaticQuantumGraph
namespace OpenProblemsAttempt.KG
/- Unweighted matching obstruction, after Bogdanov's argument. -/
section MixedMatchingProof

set_option maxHeartbeats 1200000

variable {I : Type}

private def mmColor (j : ℕ) : Fin 3 := if j % 2 = 0 then 0 else 1

private def mmMixed (M : Fin 3 → I → I) : Prop :=
  ∃ w : I → Fin 3, (∃ i j, w i ≠ w j) ∧ ∀ i, w (M (w i) i) = w i

private structure mmCycle (M : Fin 3 → I → I) (x : ℕ → I) (n : ℕ) : Prop where
  pos : 0 < n
  even : n % 2 = 0
  back : x n = x 0
  step : ∀ i, x (i+1) = M (mmColor i) (x i)
  inj : ∀ i < n, ∀ j < n, x i = x j → i = j

variable {M : Fin 3 → I → I} {x : ℕ → I} {n : ℕ}

private theorem mmSplit (inv : ∀ k, Function.Involutive (M k))
    (A : Set I) (p q : Fin 3) (hpq : p ≠ q)
    (hin : A.Nonempty) (hout : ∃ u : I, u ∉ A)
    (cp : ∀ i ∈ A, M p i ∈ A) (cq : ∀ i ∈ A, M q i ∈ A) :
    mmMixed M := by
  classical
  obtain ⟨u,hu⟩ := hin
  obtain ⟨v,hv⟩ := hout
  refine ⟨fun i ↦ if i ∈ A then p else q, ⟨u,v,by simp [hu,hv,hpq]⟩,?_⟩
  intro i
  by_cases hi : i ∈ A
  · simp [hi,cp i hi]
  · have hc : M q i ∉ A := by
      intro hm
      apply hi
      rw [← inv q i]
      exact cq _ hm
    simp [hi,hc]

private theorem mmShared [Fintype I] [DecidableEq I] (h : 4 < Fintype.card I)
    (inv : ∀ k, Function.Involutive (M k))
    {p q : Fin 3} (ne : p ≠ q) {u : I} (e : M p u = M q u) : mmMixed M := by
  have ex : ∃ v : I, v ∉ ({u,M p u} : Set I) := by
    by_contra! hc
    have hs : (Finset.univ : Finset I) ⊆ {u,M p u} := by
      intro v _
      simpa using hc v
    have h1 := Finset.card_le_card hs
    rw [Finset.card_univ] at h1
    have h2 := Finset.card_insert_le u ({M p u} : Finset I)
    rw [Finset.card_singleton] at h2
    omega
  refine mmSplit inv {u,M p u} p q ne ⟨u,Or.inl rfl⟩ ex ?_ ?_
  · intro i hi
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hi ⊢
    rcases hi with hi | hi <;> rw [hi] <;> simp [inv p u]
  · rw [e]
    intro i hi
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hi ⊢
    rcases hi with hi | hi <;> rw [hi] <;> simp [inv q u]

private theorem mmWalk [Fintype I] (inv : ∀ k, Function.Involutive (M k))
    (fix : ∀ k i, M k i ≠ i) (u : I) : ∃ x n, mmCycle M x n := by
  classical
  let x : ℕ → I := Nat.rec u (fun j a ↦ M (mmColor j) a)
  have hs : ∀ i, x (i+1) = M (mmColor i) (x i) := fun _ ↦ rfl
  let P : ℕ → Prop := fun n ↦ ∃ j < n, x n = x j
  let _ : DecidablePred P := fun _ ↦ Classical.propDecidable _
  have ex : ∃ n, P n := by
    obtain ⟨i,j,hij,he⟩ := Fintype.exists_ne_map_eq_of_card_lt
      (fun k : Fin (Fintype.card I + 1) ↦ x k.val) (by simp)
    have ne : i.val ≠ j.val := fun he' ↦ hij (Fin.ext he')
    rcases lt_or_gt_of_ne ne with h | h
    · exact ⟨j.val,i.val,h,he.symm⟩
    · exact ⟨i.val,j.val,h,he⟩
  let n := Nat.find ex
  obtain ⟨j,hj,he⟩ := Nat.find_spec ex
  change j < n at hj
  change x n = x j at he
  have inj : ∀ i < n, ∀ j < n, x i = x j → i = j := by
    intro i hi j hj h
    by_contra hn
    rcases lt_or_gt_of_ne hn with hlt | hlt
    · exact Nat.find_min ex hj ⟨i,hlt,h.symm⟩
    · exact Nat.find_min ex hi ⟨j,hlt,h⟩
  have hn : 0 < n := by omega
  have hback : x (n-1) = M (mmColor (n-1)) (x j) := by
    rw [← he,show x n = M (mmColor (n-1)) (x (n-1)) by
      simpa [Nat.sub_add_cancel hn] using hs (n-1),inv _ _]
  have hpar : j%2 = n%2 := by
    by_contra h
    have hj' : j+1 < n := by
      by_contra h'
      have he' : x (j+1) = x j := by rwa [show j+1 = n by omega]
      exact fix (mmColor j) (x j) he'
    have hc : mmColor (n-1) = mmColor j := by
      unfold mmColor
      rw [show (n-1)%2 = j%2 by omega]
    rw [hc,← hs] at hback
    have := inj _ (by omega) _ hj' hback
    omega
  have hj0 : j = 0 := by
    by_contra ne
    have hc : mmColor (n-1) = mmColor (j-1) := by
      unfold mmColor
      rw [show (n-1)%2 = (j-1)%2 by omega]
    rw [hc,show x j = M (mmColor (j-1)) (x (j-1)) by
      simpa [Nat.sub_add_cancel (show 1 ≤ j by omega)] using hs (j-1),inv _ _] at hback
    have := inj _ (by omega) _ (by omega) hback
    omega
  exact ⟨x,n,hn,by omega,by rwa [hj0] at he,hs,inj⟩

private def mmNext (n i : ℕ) := if i+1=n then 0 else i+1

private theorem mmForward (z : mmCycle M x n) (i : ℕ) (hi : i < n) :
    mmNext n i < n ∧ x (mmNext n i) = M (mmColor i) (x i) := by
  unfold mmNext
  split
  · rename_i he
    exact ⟨z.pos,by rw [← z.step,he,z.back]⟩
  · exact ⟨by omega,z.step i⟩

private theorem mmNeighbors (z : mmCycle M x n) (inv : ∀ k, Function.Involutive (M k))
    (i : ℕ) (hi : i < n) (k : Fin 3) (hk : k ≠ 2) :
    ∃ j < n, x j = M k (x i) ∧
      ((k = mmColor i ∧ j = mmNext n i) ∨ (k = mmColor j ∧ i = mmNext n j)) := by
  by_cases hc : k = mmColor i
  · exact ⟨_,(mmForward z i hi).1,hc ▸ (mmForward z i hi).2,Or.inl ⟨hc,rfl⟩⟩
  have prev : ∃ j < n, i = mmNext n j ∧ k = mmColor j := by
    have hn := z.even
    by_cases h : i = 0
    · refine ⟨n-1, by omega, by simp [mmNext,Nat.sub_add_cancel z.pos,h], ?_⟩
      unfold mmColor at *
      split_ifs at * <;> omega
    · refine ⟨i-1, by omega, ?_, ?_⟩
      · unfold mmNext; split <;> omega
      · unfold mmColor at *
        split_ifs at * <;> omega
  obtain ⟨j,hj,he,he'⟩ := prev
  refine ⟨j,hj,?_,Or.inr ⟨he',he⟩⟩
  rw [he,he',(mmForward z j hj).2,inv _ _]

private def mmAll (x : ℕ → I) (n : ℕ) := ∀ u : I, ∃ i < n, x i = u

private theorem mmConnected (z : mmCycle M x n) (inv : ∀ k, Function.Involutive (M k))
    (no : ¬mmMixed M) : mmAll x n := by
  let A : Set I := {u | ∃ i < n, x i = u}
  have stable : ∀ k : Fin 3, k ≠ 2 → ∀ u ∈ A, M k u ∈ A := by
    rintro k hk _ ⟨i,hi,rfl⟩
    obtain ⟨j,hj,he,_⟩ := mmNeighbors z inv i hi k hk
    exact ⟨j,hj,he⟩
  intro u
  by_contra hu
  exact no (mmSplit inv A 0 1 (by decide) ⟨x 0,0,z.pos,rfl⟩ ⟨u,hu⟩
    (stable _ (by decide)) (stable _ (by decide)))

private theorem mmTransfer (z : mmCycle M x n) (inv : ∀ k, Function.Involutive (M k))
    (allx : mmAll x n) (w : ℕ → Fin 3)
    (diff : ∃ i < n, ∃ j < n, w i ≠ w j)
    (along : ∀ i < n, w i = mmColor i ↔ w (mmNext n i) = mmColor i)
    (chords : ∀ i < n, w i = 2 → ∃ j < n, w j = 2 ∧ x j = M 2 (x i)) :
    mmMixed M := by
  have hw := allx
  choose p hp he using hw
  have key : ∀ i < n, p (x i) = i := fun i hi ↦ z.inj _ (hp _) i hi (he _)
  obtain ⟨i,hi,j,hj,hne⟩ := diff
  refine ⟨fun u ↦ w (p u), ⟨x i,x j,by simpa only [key i hi,key j hj]⟩,?_⟩
  intro u
  obtain ⟨a,ha,rfl⟩ := allx u
  dsimp
  rw [key a ha]
  by_cases hc : w a = 2
  · obtain ⟨b,hb,hc',hb'⟩ := chords a ha hc
    rw [hc,← hb',key b hb,hc']
  obtain ⟨b,hb,hb',hr⟩ := mmNeighbors z inv a ha (w a) hc
  rw [← hb',key b hb]
  rcases hr with ⟨hk,hnext⟩ | ⟨hk,hnext⟩
  · exact (congrArg w hnext).trans (((along a ha).mp hk).trans hk.symm)
  · have ht := (along b hb).mpr ((congrArg w hnext.symm).trans hk)
    exact ht.trans hk.symm

private def mmTwo (a b i : ℕ) : Fin 3 :=
  if i = a ∨ i = b then 2 else if a < i ∧ i < b then mmColor b else mmColor a

private def mmFour (a b c d i : ℕ) : Fin 3 :=
  if i = a ∨ i = b ∨ i = c ∨ i = d then 2 else
    if (a < i ∧ i < b) ∨ (c < i ∧ i < d) then mmColor b else mmColor a

private theorem mmAlongTwo {a b : ℕ} (hab : a < b) (hb : b < n)
    (hne : n % 2 = 0) (hpa : a%2 ≠ b%2) :
    ∀ i < n, mmTwo a b i = mmColor i ↔ mmTwo a b (mmNext n i) = mmColor i := by
  intro i hi
  unfold mmNext mmTwo mmColor
  split_ifs <;> omega

private theorem mmAlongFour {a b c d : ℕ} (hab : a < b) (hbc : b < c) (hcd : c < d)
    (hd : d < n) (hne : n % 2 = 0) (hpa : a%2 ≠ b%2) (hpc : c%2 = a%2)
    (hpd : d%2 = b%2) :
    ∀ i < n, mmFour a b c d i = mmColor i ↔
      mmFour a b c d (mmNext n i) = mmColor i := by
  intro i hi
  unfold mmNext mmFour mmColor
  split_ifs <;> omega

private theorem mmOdd (z : mmCycle M x n) (inv : ∀ k, Function.Involutive (M k))
    (allx : mmAll x n) (size : 4 < n) {a b : ℕ}
    (hab : a < b) (hb : b < n) (hpa : a%2 ≠ b%2) (hch : x b = M 2 (x a)) :
    mmMixed M := by
  obtain ⟨j,hj,hja,hjb⟩ : ∃ j < n, j ≠ a ∧ j ≠ b := by
    by_cases h1 : 0 < a
    · exact ⟨0, by omega, by omega, by omega⟩
    by_cases h2 : 1 < b
    · exact ⟨1, by omega, by omega, by omega⟩
    exact ⟨2, by omega, by omega, by omega⟩
  refine mmTransfer z inv allx (mmTwo a b) ⟨a, by omega, j, hj, ?_⟩
    (mmAlongTwo hab hb z.even hpa) ?_
  · rw [mmTwo, if_pos (show a = a ∨ a = b from Or.inl rfl),
      mmTwo, if_neg (show ¬(j = a ∨ j = b) by omega)]
    unfold mmColor
    split_ifs <;> decide
  · intro i _ hw
    have he : i = a ∨ i = b := by
      by_contra hn
      rw [mmTwo,if_neg hn] at hw
      unfold mmColor at hw
      split_ifs at hw <;> omega
    rcases he with he | he <;> subst i
    · exact ⟨b,hb,by simp [mmTwo],hch⟩
    · exact ⟨a,by omega,by simp [mmTwo],by rw [hch, inv _ _]⟩

private theorem mmCross (z : mmCycle M x n) (inv : ∀ k, Function.Involutive (M k))
    (allx : mmAll x n) (size : 4 < n) {a b c d : ℕ}
    (hab : a < b) (hbc : b < c) (hcd : c < d) (hd : d < n)
    (hpa : a%2 ≠ b%2) (hpc : c%2 = a%2) (hpd : d%2 = b%2)
    (hch : x c = M 2 (x a)) (hch' : x d = M 2 (x b)) : mmMixed M := by
  obtain ⟨j,hj,hja,hjb,hjc,hjd⟩ : ∃ j < n, j ≠ a ∧ j ≠ b ∧ j ≠ c ∧ j ≠ d := by
    by_cases h1 : 0 < a
    · exact ⟨0, by omega, by omega, by omega, by omega, by omega⟩
    by_cases h2 : 1 < b
    · exact ⟨1, by omega, by omega, by omega, by omega, by omega⟩
    by_cases h3 : 2 < c
    · exact ⟨2, by omega, by omega, by omega, by omega, by omega⟩
    by_cases h4 : 3 < d
    · exact ⟨3, by omega, by omega, by omega, by omega, by omega⟩
    exact ⟨4, by omega, by omega, by omega, by omega, by omega⟩
  refine mmTransfer z inv allx (mmFour a b c d) ⟨a, by omega, j, hj, ?_⟩
    (mmAlongFour hab hbc hcd hd z.even hpa hpc hpd) ?_
  · rw [mmFour, if_pos (show a = a ∨ a = b ∨ a = c ∨ a = d from Or.inl rfl),
      mmFour, if_neg (show ¬(j = a ∨ j = b ∨ j = c ∨ j = d) by omega)]
    unfold mmColor
    split_ifs <;> decide
  · intro i _ hw
    have he : i = a ∨ i = b ∨ i = c ∨ i = d := by
      by_contra hn
      rw [mmFour,if_neg hn] at hw
      unfold mmColor at hw
      split_ifs at hw <;> omega
    rcases he with he | he | he | he <;> subst i
    · exact ⟨c,by omega,by simp [mmFour],hch⟩
    · exact ⟨d,hd,by simp [mmFour],hch'⟩
    · exact ⟨a,by omega,by simp [mmFour],by rw [hch, inv _ _]⟩
    · exact ⟨b,by omega,by simp [mmFour],by rw [hch', inv _ _]⟩

private theorem mmShortest (z : mmCycle M x n) (inv : ∀ k, Function.Involutive (M k))
    (fix : ∀ k i, M k i ≠ i) (allx : mmAll x n) (size : 4 < n) : mmMixed M := by
  let P := fun d : ℕ ↦ ∃ a b : ℕ, a < b ∧ b < n ∧ d = b-a ∧ x b = M 2 (x a)
  let _ : DecidablePred P := fun _ ↦ Classical.propDecidable _
  have ex : ∃ d, P d := by
    obtain ⟨j,hj,he⟩ := allx (M 2 (x 0))
    have pos : 0 < j := Nat.pos_of_ne_zero (by
      rintro rfl
      exact fix 2 (x 0) he.symm)
    exact ⟨j,0,j,pos,hj,by omega,he⟩
  obtain ⟨a,b,hab,hb,hmin,hch⟩ := Nat.find_spec ex
  have hpar : a%2 ≠ b%2 ∨ a%2 = b%2 := ne_or_eq _ _
  rcases hpar with hp | hp
  · exact mmOdd z inv allx size hab hb hp hch
  have hk : a+1 < b := by omega
  obtain ⟨e,he,hch'⟩ := allx (M 2 (x (a+1)))
  have ne : e ≠ a+1 := by
    rintro rfl
    exact fix 2 (x (a+1)) hch'.symm
  rcases lt_or_gt_of_ne ne with lt | gt
  · have hch'' : x (a+1) = M 2 (x e) := by rw [hch', inv _ _]
    by_cases hp' : e%2 = (a+1)%2
    · have hleft : e < a := by omega
      exact mmCross z inv allx size hleft (Nat.lt_succ_self a) hk hb
        (by omega) hp'.symm hp.symm hch'' hch
    · exact mmOdd z inv allx size lt (by omega) hp' hch''
  · have hlen := Nat.find_min' ex (m := e-(a+1)) ⟨a+1,e,gt,he,rfl,hch'⟩
    have hright : b < e := by omega
    by_cases hp' : (a+1)%2 = e%2
    · exact mmCross z inv allx size (Nat.lt_succ_self a) hk hright he
        (by omega) hp.symm hp'.symm hch hch'
    · exact mmOdd z inv allx size gt he hp' hch'

/-- Bogdanov's unweighted obstruction. Three perfect matchings on more than
four vertices admit a perfect matching using at least two of their colors. -/
theorem mixedMatching {I : Type} [Fintype I] [DecidableEq I]
    (h : 4 < Fintype.card I) (M : Fin 3 → I → I)
    (inv : ∀ k, Function.Involutive (M k)) (fix : ∀ k i, M k i ≠ i) :
    ∃ w : I → Fin 3, (∃ i j, w i ≠ w j) ∧ ∀ i, w (M (w i) i) = w i := by
  change mmMixed M
  by_cases shared : ∃ p q : Fin 3, p ≠ q ∧ ∃ u, M p u = M q u
  · obtain ⟨p,q,ne,u,e⟩ := shared
    exact mmShared h inv ne e
  obtain ⟨u⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card I by omega)
  obtain ⟨x,n,z⟩ := mmWalk inv fix u
  by_contra no
  have allx := mmConnected z inv no
  have sur : Function.Surjective (fun i : Fin n ↦ x i.val) := by
    intro v
    obtain ⟨i,hi,he⟩ := allx v
    exact ⟨⟨i,hi⟩,he⟩
  have sz := Fintype.card_le_of_surjective _ sur
  rw [Fintype.card_fin] at sz
  exact no (mmShortest z inv fix allx (h.trans_le sz))

end MixedMatchingProof
end OpenProblemsAttempt.KG

