import BinScan

/-!
# Bounded tilings for arbitrary prefixes of a marked word

The initial and final fragments cost at most two additional letters.
The dictionary for the intervening special-to-special paths is uniform
in the cut-off and in the number of windows.
-/

namespace CollatzAlphabet
open Finset
open scoped Classical
variable {y : ℕ → Bool} {C n : ℕ}

namespace ParseGraph

private lemma extend {V W : Finset Letter} {a t s : ℕ}
    (h : V ⊆ W) (p : Parses y V a t s) : Parses y W a t s := by
  induction p with
  | nil => exact .nil
  | one hp ht hd hv rep => exact .one hp ht hd (h hv) rep
  | append _ _ ih₁ ih₂ => exact .append ih₁ ih₂

private lemma bare_block {V : Finset Letter} {a t : ℕ} (hv : block y a t ∈ V) :
    ∃ u : ℕ, u ≤ 1 ∧ Parses y V a t u := by
  rcases t.eq_zero_or_pos with h|h
  · subst t
    exact ⟨0,by decide,.nil⟩
  exact ⟨1,le_rfl,.one h h (dvd_refl _) hv (fun i hi ↦ by rw [Nat.mod_eq_of_lt hi])⟩

variable (G : ParseGraph y C n)

/-- Discard at most 4Cn symbols from each end, leaving an interval
whose entire parse uses the original vocabulary. The middle may be empty. -/
theorem middle (hn : 0 < n) {R t : ℕ} (ht : t ≤ R*n) :
    ∃ a b s : ℕ, a ≤ b ∧ b ≤ t ∧ a ≤ 4*C*n ∧ t-b ≤ 4*C*n ∧
      s ≤ 4*C*R ∧ Parses y G.V a (b-a) s := by
  obtain ⟨a,_,hstart,ha⟩ := G.near 0
  rw [zero_add] at hstart
  by_cases hat : a ≤ t
  · let X := (Icc a t).filter fun i ↦ G.color i ∈ G.S
    have hx : X.Nonempty := ⟨a,mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl,hat⟩,ha⟩⟩
    let b := X.max' hx
    obtain ⟨hb,hc⟩ := mem_filter.mp (show b ∈ X from X.max'_mem hx)
    obtain ⟨hab,hbt⟩ := mem_Icc.mp hb
    have hend : t-b ≤ 4*C*n := by
      obtain ⟨j,hj,hj',hcj⟩ := G.near (b+1)
      by_contra! h
      have hmem : j ∈ X := mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,hcj⟩
      have : j ≤ b := X.le_max' j hmem
      omega
    obtain ⟨s,hs,p⟩ := G.between hn hab (by omega : b-a ≤ R*n) ha hc
    exact ⟨a,b,s,hab,hbt,hstart,hend,hs,p⟩
  exact ⟨t,t,0,le_rfl,le_rfl,by omega,by omega,Nat.zero_le _,by rw [Nat.sub_self]; exact .nil⟩

/-- A single graph supports every cut-off up to Rn. The extra letters
record the unparsed ends of each prefix. -/
theorem tile (hn : 0 < n) {R t : ℕ} (ht : t ≤ R*n) :
    ∃ (V : Finset Letter) (s : ℕ), G.V ⊆ V ∧ #V ≤ #G.V+2 ∧
      (∀ v ∈ V, v.1 ≤ (4*C+1)*n) ∧ s ≤ 4*C*R+2 ∧ Parses y V 0 t s := by
  obtain ⟨a,b,s,hab,hbt,hstart,hend,hs,p⟩ := G.middle hn ht
  let V := insert (block y 0 a) (insert (block y b (t-b)) G.V)
  have hsub : G.V ⊆ V := fun _ h ↦ mem_insert_of_mem (mem_insert_of_mem h)
  have hcard : #V ≤ #G.V+2 :=
    (card_insert_le _ _).trans (Nat.add_le_add_right (card_insert_le _ _) 1)
  have hsize (v : Letter) (hv : v ∈ V) : v.1 ≤ (4*C+1)*n := by
    rcases mem_insert.mp hv with rfl|hv
    · change a ≤ _
      rw [Nat.succ_mul]
      omega
    rcases mem_insert.mp hv with rfl|hv
    · change t-b ≤ _
      rw [Nat.succ_mul]
      omega
    exact G.size _ hv
  obtain ⟨u,hu,pu⟩ := bare_block (show block y 0 a ∈ V from mem_insert_self _ _)
  obtain ⟨v,hv,pv⟩ := bare_block
    (show block y b (t-b) ∈ V from mem_insert_of_mem (mem_insert_self _ _))
  refine ⟨V,u+s+v,hsub,hcard,hsize,by omega,?_⟩
  have pu' : Parses y V 0 (a-0) u := by simpa using pu
  simpa using stitch (Nat.zero_le b) hbt (stitch (Nat.zero_le a) hab pu' (extend hsub p)) pv

end ParseGraph

theorem graph_prefix (G : ParseGraph y C n) (hn : 0 < n) {R t : ℕ} (ht : t ≤ R*n) :
    ∃ (V : Finset Letter) (s : ℕ), #V ≤ 6*C+2 ∧ (∀ v ∈ V, v.1 ≤ (4*C+1)*n) ∧
      s ≤ 4*C*R+2 ∧ Parses y V 0 t s := by
  obtain ⟨V,s,_,hcard,hsize,hs,hp⟩ := G.tile hn ht
  exact ⟨V,s,hcard.trans (Nat.add_le_add_right G.cv _),hsize,hs,hp⟩

/-- Given special-color graphs at every scale, the vocabulary and piece
bounds are explicit. The threshold scale is one, independently of R. -/
theorem graph_family (hg : ∀ n : ℕ, 0 < n → Nonempty (ParseGraph y C n))
    (R n t : ℕ) (hn : 0 < n) (ht : t ≤ R*n) :
    ∃ (V : Finset Letter) (s : ℕ), #V ≤ 6*C+2 ∧ (∀ v ∈ V, v.1 ≤ (4*C+1)*n) ∧
      s ≤ 4*C*R+2 ∧ Parses y V 0 t s := by
  obtain ⟨G⟩ := hg n hn
  exact graph_prefix G hn ht

end CollatzAlphabet
