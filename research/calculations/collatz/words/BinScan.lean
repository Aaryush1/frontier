import ParseGraphApi

/-!
# Scanning consecutive occurrences of a bounded set of special colors

Starting at a special color, jump to its last occurrence in the current
window and then take one arc to the next special color. No such pair of
moves has to be performed twice for the same color in that window.
-/

namespace CollatzAlphabet
open Finset
open scoped Classical
variable {y : ℕ → Bool} {C n : ℕ}

namespace ParseGraph

lemma stitch {V : Finset Letter} {a b c u v : ℕ} (hab : a ≤ b) (hbc : b ≤ c)
    (p : Parses y V a (b-a) u) (q : Parses y V b (c-b) v) :
    Parses y V a (c-a) (u+v) := by
  rw [show c-a=b-a+(c-b) by omega]
  apply Parses.append p
  rwa [Nat.add_sub_of_le hab]

variable (G : ParseGraph y C n)

private lemma last_copy {a b e : ℕ} (hab : a ≤ b) (hae : a < e) :
    ∃ j : ℕ, a ≤ j ∧ j ≤ b ∧ j < e ∧ G.color j = G.color a ∧
      ∀ i : ℕ, j < i → i ≤ b → i < e → G.color i ≠ G.color a := by
  let X := (Icc a b).filter fun i ↦ i < e ∧ G.color i = G.color a
  have hx : X.Nonempty := ⟨a,mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl,hab⟩,hae,rfl⟩⟩
  obtain ⟨hj,he,hc⟩ := mem_filter.mp (X.max'_mem hx)
  obtain ⟨hj,hb⟩ := mem_Icc.mp hj
  refine ⟨X.max' hx,hj,hb,he,hc,fun i hi hib hie heq ↦ ?_⟩
  exact hi.not_ge (X.le_max' i (mem_filter.mpr
    ⟨mem_Icc.mpr ⟨hj.trans hi.le,hib⟩,hie,heq⟩))

private lemma next_hit {j b : ℕ} (hjb : j < b) (hb : G.color b ∈ G.S) :
    ∃ k : ℕ, j < k ∧ k ≤ b ∧ G.color k ∈ G.S ∧
      ∀ i : ℕ, j < i → i < k → G.color i ∉ G.S := by
  let X := (Ioc j b).filter fun i ↦ G.color i ∈ G.S
  have hx : X.Nonempty := ⟨b,mem_filter.mpr ⟨mem_Ioc.mpr ⟨hjb,le_rfl⟩,hb⟩⟩
  obtain ⟨hk,hc⟩ := mem_filter.mp (X.min'_mem hx)
  obtain ⟨hk,hb⟩ := mem_Ioc.mp hk
  refine ⟨X.min' hx,hk,hb,hc,fun i hi hik hci ↦ ?_⟩
  exact hik.not_ge (X.min'_le i (mem_filter.mpr
    ⟨mem_Ioc.mpr ⟨hi,hik.le.trans hb⟩,hci⟩))

private lemma maybe_jump {a j : ℕ} (haj : a ≤ j) (hjn : j ≤ a+n)
    (ha : G.color a ∈ G.S) (hc : G.color j = G.color a) :
    ∃ u : ℕ, u ≤ 1 ∧ Parses y G.V a (j-a) u := by
  rcases haj.eq_or_lt with h|h
  · subst j
    exact ⟨0,by decide,by rw [Nat.sub_self];exact Parses.nil⟩
  exact ⟨1,le_rfl,G.jump _ _ h hjn ha hc⟩

/-- Scan special colors from a up to b, stopping at b or the first
special occurrence reached outside [a,e). -/
theorem scan {a b e d : ℕ} (A : Finset Letter) (hA : #A ≤ d)
    (hab : a ≤ b) (hae : a < e) (hen : e ≤ a+n)
    (ha : G.color a ∈ G.S) (hb : G.color b ∈ G.S)
    (hall : ∀ i : ℕ, a ≤ i → i ≤ b → i < e → G.color i ∈ G.S → G.color i ∈ A) :
    ∃ j u : ℕ, a ≤ j ∧ j ≤ b ∧ (j = b ∨ e ≤ j) ∧ G.color j ∈ G.S ∧
      u ≤ 2*d ∧ Parses y G.V a (j-a) u := by
  induction d generalizing a A with
  | zero =>
    have := card_pos.mpr (show A.Nonempty from ⟨_,hall a le_rfl hab hae ha⟩)
    omega
  | succ d ih =>
    obtain ⟨j,haj,hjb,hje,hc,hend⟩ := G.last_copy hab hae
    obtain ⟨u,hu,pu⟩ := G.maybe_jump haj (by omega) ha hc
    rcases hjb.eq_or_lt with h|h
    · subst j
      exact ⟨b,u,hab,le_rfl,Or.inl rfl,hb,by omega,pu⟩
    obtain ⟨k,hjk,hkb,hk,hgap⟩ := G.next_hit h hb
    have pk := stitch haj hjk.le pu (G.arc j k hjk (hc.symm ▸ ha) hk hgap)
    have hak : a ≤ k := haj.trans hjk.le
    by_cases he : e ≤ k
    · exact ⟨k,u+1,hak,hkb,Or.inr he,hk,by omega,pk⟩
    have hcard : #(A.erase (G.color a)) ≤ d := by
      rw [card_erase_of_mem (hall a le_rfl hab hae ha)]
      omega
    have hall' : ∀ i : ℕ, k ≤ i → i ≤ b → i < e → G.color i ∈ G.S →
        G.color i ∈ A.erase (G.color a) := by
      intro i hi hib hie hci
      exact mem_erase.mpr ⟨hend i (hjk.trans_le hi) hib hie,
        hall i (hak.trans hi) hib hie hci⟩
    obtain ⟨l,v,hkl,hlb,hle,hl,hv,pv⟩ := ih _ hcard hkb (by omega) (by omega) hk hall'
    exact ⟨l,u+1+v,hak.trans hkl,hlb,hle,hl,by omega,stitch hak hkl pk pv⟩

/-- Concatenate the windows. Each window either reaches b or consumes
at least n input symbols, so R windows suffice on an interval of length Rn. -/
theorem between (hn : 0 < n) {a b R : ℕ}
    (hab : a ≤ b) (hR : b-a ≤ R*n) (ha : G.color a ∈ G.S) (hb : G.color b ∈ G.S) :
    ∃ u : ℕ, u ≤ 4*C*R ∧ Parses y G.V a (b-a) u := by
  induction R generalizing a with
  | zero =>
    rw [zero_mul] at hR
    exact ⟨0,Nat.zero_le _,by rw [show b-a=0 by omega];exact Parses.nil⟩
  | succ R ih =>
    obtain ⟨j,u,haj,hjb,he,hj,hu,pu⟩ := G.scan G.S G.cs hab (by omega : a < a+n)
      le_rfl ha hb (fun _ _ _ _ h ↦ h)
    rw [Nat.succ_mul] at hR
    have hrest : b-j ≤ R*n := by omega
    obtain ⟨v,hv,pv⟩ := ih hjb hrest hj
    exact ⟨u+v,by rw [Nat.mul_succ];omega,stitch haj hjb pu pv⟩

end ParseGraph
end CollatzAlphabet
