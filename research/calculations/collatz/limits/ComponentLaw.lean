import EntryThreshold

/-!
# Components, predecessor sets and a universal outcome for each cutoff
-/
open Finset Real CollatzConjecture
namespace CollatzVisits.Transfer
open CollatzVisits.Twins
noncomputable section


open Filter Topology
open scoped Classical

/-- The ordinary forward orbits meet. The two elapsed times may differ. -/
def Join (x y : ℕ) : Prop :=
  ∃ i j : ℕ, collatzStep^[i] x = collatzStep^[j] y

lemma Join.refl (x : ℕ) : Join x x := ⟨0,0,rfl⟩

lemma Join.symm {x y : ℕ} (h : Join x y) : Join y x := by
  obtain ⟨i,j,h⟩ := h
  exact ⟨j,i,h.symm⟩

lemma Join.trans {x y z : ℕ} (h : Join x y) (k : Join y z) : Join x z := by
  obtain ⟨i,j,h⟩ := h
  obtain ⟨a,b,k⟩ := k
  exact ⟨a+i,j+b,by rw [Function.iterate_add_apply,Function.iterate_add_apply _ j b,h,←k,
    ←Function.iterate_add_apply,←Function.iterate_add_apply,add_comm a]⟩

def component (x : ℕ) := Nat.find (show ∃ y, Join x y from ⟨x,Join.refl x⟩)

lemma join_component (x : ℕ) : Join x (component x) := Nat.find_spec _

lemma component_iff (x y : ℕ) : component x = component y ↔ Join x y := by
  constructor
  · intro e
    have h := join_component x
    rw [e] at h
    exact h.trans (join_component y).symm
  intro h
  exact le_antisymm (Nat.find_min' _ (h.trans (join_component y)))
    (Nat.find_min' _ (h.symm.trans (join_component x)))

lemma component_stable (M : ℕ) : Stable M component := by
  apply stable_ordinary
  exact fun x _ ↦ (component_iff _ _).mpr ⟨1,0,rfl⟩

def label (M x : ℕ) := (entry collatzStep M x,component x)

lemma label_stable (M : ℕ) : Stable M (label M) :=
  fun x h ↦ Prod.ext (entry_stable M x h) (component_stable M x h)

theorem label_distribution (M : ℕ) :
    Converges (label M) ∧ HasSum (fun v ↦ law (label M) {v}) 1 :=
  ⟨(label_stable M).converges,(label_stable M).converges.total⟩

theorem component_distribution : Converges component ∧ HasSum (fun v ↦ law component {v}) 1 :=
  ⟨(component_stable 0).converges,(component_stable 0).converges.total⟩

def reaches (y x : ℕ) : Prop := ∃ i, collatzStep^[i] x = y

lemma reaches_stable (y : ℕ) : Stable y (reaches y) := by
  apply stable_ordinary
  intro x hx
  apply propext
  constructor
  · rintro ⟨i,h⟩
    cases i with
    | zero => exact False.elim (hx.ne' h)
    | succ i => exact ⟨i,h⟩
  rintro ⟨i,h⟩
  exact ⟨i+1,h⟩

theorem basin_density (y : ℕ) :
    ∃ d ∈ Set.Icc (0:ℝ) 1, Tendsto
      (fun X : ℕ ↦ ((#((Icc 1 X).filter fun x ↦ ∃ n, collatzStep^[n] x = y)):ℝ) / X)
      atTop (𝓝 d) := by
  let E : Set Prop := {p | p}
  have s := (reaches_stable y).converges
  refine ⟨law (reaches y) E,s.mem _,?_⟩
  exact s.limit E

lemma full_path {α : Type*} {M : ℕ} {g : ℕ → α}
    (hg : ∀ x, M < x → g x = g (collatzStep x)) (x i : ℕ)
    (h : ∀ k < i, M < collatzStep^[k] x) : g x = g (collatzStep^[i] x) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact (ih (fun k hk ↦ h k (by omega))).trans (hg _ (h i (by omega)))

theorem label_complete {α : Type*} {M x y : ℕ} {g : ℕ → α}
    (hg : ∀ x, M < x → g x = g (collatzStep x))
    (h : label M x = label M y) : g x = g y := by
  have e : entry collatzStep M x = entry collatzStep M y := congrArg Prod.fst h
  have t : Join x y := (component_iff _ _).mp (congrArg Prod.snd h)
  cases he : entry collatzStep M y with
  | none =>
    obtain ⟨i,j,r⟩ := t
    have hi := full_path hg x i (fun k _ ↦ entry_none.mp (e.trans he) k)
    have hj := full_path hg y j (fun k _ ↦ entry_none.mp he k)
    exact hi.trans ((congrArg g r).trans hj.symm)
  | some z =>
    obtain ⟨_,i,hi,hi'⟩ := entry_some (e.trans he)
    obtain ⟨_,j,hj,hj'⟩ := entry_some he
    exact (full_path hg x i hi').trans
      ((congrArg g (hi.trans hj.symm)).trans (full_path hg y j hj').symm)

end
end CollatzVisits.Transfer

#print axioms CollatzVisits.Transfer.component_distribution
#print axioms CollatzVisits.Transfer.label_complete
#print axioms CollatzVisits.Transfer.basin_density
