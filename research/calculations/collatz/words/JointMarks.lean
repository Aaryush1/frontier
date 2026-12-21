import GraphTiling

/-!
# A common vocabulary for many marked prefix endpoints

A single letter for the initial fragment suffices for every marked
endpoint. All remaining pieces use the graph vocabulary.
-/

namespace CollatzAlphabet.ParseGraph
open Finset
open scoped Classical
variable {y : ℕ → Bool} {C n : ℕ}

private lemma prefix_extend {V W : Finset Letter} {a t s : ℕ}
    (h : V ⊆ W) (p : Parses y V a t s) : Parses y W a t s := by
  induction p with
  | nil => exact .nil
  | one hp ht hd hv rep => exact .one hp ht hd (h hv) rep
  | append _ _ ih₁ ih₂ => exact .append ih₁ ih₂

variable (G : ParseGraph y C n)

lemma common_prefix (hn : 0 < n) (R : ℕ) :
    ∃ V : Finset Letter, #V ≤ 6*C+1 ∧ (∀ v ∈ V, v.1 ≤ (4*C+1)*n) ∧
      ∀ t : ℕ, 4*C*n ≤ t → t ≤ R*n → G.color t ∈ G.S →
        ∃ s ≤ 4*C*R+1, Parses y V 0 t s := by
  obtain ⟨a,_,ha,hc⟩ := G.near 0
  rw [zero_add] at ha
  let V := insert (block y 0 a) G.V
  have hp : ∃ e : ℕ, e ≤ 1 ∧ Parses y V 0 a e := by
    rcases a.eq_zero_or_pos with h|h
    · subst a
      exact ⟨0,by decide,.nil⟩
    exact ⟨1,le_rfl,.one h h (dvd_refl _) (mem_insert_self _ _)
      (fun j hj ↦ by rw [Nat.mod_eq_of_lt hj])⟩
  have hsub : G.V ⊆ V := fun _ hv ↦ mem_insert_of_mem hv
  refine ⟨V,(card_insert_le _ _).trans (Nat.add_le_add_right G.cv _),?_,?_⟩
  · intro v hv
    rcases mem_insert.mp hv with rfl|hv
    · change a ≤ (4*C+1)*n
      rw [Nat.succ_mul]
      omega
    exact G.size v hv
  intro t ht hR ht'
  obtain ⟨e,he,pe⟩ := hp
  obtain ⟨u,hu,pu⟩ := G.between hn (ha.trans ht) ((Nat.sub_le t a).trans hR) hc ht'
  refine ⟨e+u,by omega,?_⟩
  have pu' : Parses y V (0+a) (t-a) u := by simpa using prefix_extend hsub pu
  have p := pe.append pu'
  rwa [Nat.add_sub_of_le (ha.trans ht)] at p

include G in
/-- Leave room in each slot for the next marked position. Arbitrarily
many endpoints share the vocabulary from the first marked prefix. -/
theorem joint_marks (hn : 0 < n) (m D : ℕ) {a R : ℕ}
    (ha : 4*C*n ≤ a) (hb : a+m*(4*C+D)*n ≤ R*n) :
    ∃ (V : Finset Letter) (t : Fin m → ℕ),
      #V ≤ 6*C+1 ∧ (∀ v ∈ V, v.1 ≤ (4*C+1)*n) ∧
      (∀ i, a ≤ t i ∧ t i ≤ a+m*(4*C+D)*n) ∧
      (∀ i j, i < j → t i + D*n ≤ t j) ∧
      (∀ i, ∃ s ≤ 4*C*R+1, Parses y V 0 (t i) s) := by
  let slot := (4*C+D)*n
  have slot_eq : slot = 4*C*n+D*n := Nat.add_mul _ _ _
  choose t ht hu hc using fun i : Fin m ↦ G.near (a+i.val*slot)
  have he (i : Fin m) : t i + D*n ≤ a+(i.val+1)*slot := by
    rw [Nat.succ_mul]
    have := hu i
    omega
  have limits (i : Fin m) : a ≤ t i ∧ t i ≤ a+m*(4*C+D)*n := by
    have h := (he i).trans (Nat.add_le_add_left (Nat.mul_le_mul_right slot i.isLt) a)
    have := ht i
    rw [Nat.mul_assoc m]
    change a ≤ t i ∧ t i ≤ a+m*slot
    omega
  obtain ⟨V,hv,hs,hp⟩ := G.common_prefix hn R
  refine ⟨V,t,hv,hs,limits,?_,fun i ↦
    hp _ (ha.trans (limits i).1) ((limits i).2.trans hb) (hc i)⟩
  intro i j hij
  exact (he i).trans ((Nat.add_le_add_left
    (Nat.mul_le_mul_right slot (show i.val+1 ≤ j.val from hij)) a).trans (ht j))

end CollatzAlphabet.ParseGraph
