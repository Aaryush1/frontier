import MorphicTiles

/-!
# Length estimates for iterated substitutions

In an expanded word, charge the first occurrence of each letter at the
largest allowed length, and every duplicate at the smaller bound for
letters that occur at least twice. Only reachable letters are needed.
-/

namespace CollatzAlphabet.Substitution
open Finset
open scoped Classical
noncomputable section

variable {A : Type} {φ : A → List A} {c b x : A} {e d i : ℕ}

def Reachable (φ : A → List A) (c b : A) : Prop := ∃ j, b ∈ expand φ j [c]

lemma reachable_initial (φ : A → List A) (c : A) : Reachable φ c c :=
  ⟨0,List.mem_singleton_self _⟩

lemma Reachable.expansion (hb : Reachable φ c b) (e : ℕ) :
    ∃ n : ℕ, ∃ P S : List A, expand φ n [c] = P ++ expand φ e [b] ++ S := by
  obtain ⟨j,h⟩ := hb
  obtain ⟨P,S,h⟩ := List.append_of_mem h
  refine ⟨e+j,expand φ e P,expand φ e S,?_⟩
  rw [expand_add,h,show b::S = [b]++S from rfl,expand_append,expand_append,List.append_assoc]

lemma Reachable.after (hb : Reachable φ c b) (h : x ∈ expand φ e [b]) :
    Reachable φ c x := by
  obtain ⟨n,P,S,he⟩ := hb.expansion e
  refine ⟨n,?_⟩
  rw [he]
  exact List.mem_append_left _ (List.mem_append_right _ h)

lemma Reachable.twice (hb : Reachable φ c b) {P M S : List A}
    (h : expand φ e [b] = P ++ [x] ++ M ++ [x] ++ S) : Twice φ c x := by
  obtain ⟨n,U,V,he⟩ := hb.expansion e
  refine ⟨n,U++P,M,S++V,?_⟩
  simp only [he,h,List.append_assoc]

lemma expand_cons (φ : A → List A) (e : ℕ) (x : A) (P : List A) :
    expand φ e (x::P) = expand φ e [x] ++ expand φ e P := expand_append φ e [x] P

lemma length_split (φ : A → List A) (e U V : ℕ) (L : List A)
    (hu : ∀ x ∈ L, (expand φ e [x]).length ≤ U)
    (hv : ∀ x : A, ∀ P M S : List A, L = P ++ [x] ++ M ++ [x] ++ S →
      (expand φ e [x]).length ≤ V) :
    (expand φ e L).length ≤ #L.toFinset * U + L.length * V := by
  induction L with
  | nil => simp [expand_empty]
  | cons x L ih =>
    have hi := ih (fun b hb ↦ hu b (List.mem_cons_of_mem _ hb)) <| by
      intro b P M S h
      exact hv b (x::P) M S (by rw [h]; rfl)
    rw [expand_cons,List.length_append,List.toFinset_cons,List.length_cons,Nat.succ_mul]
    by_cases h : x ∈ L
    · obtain ⟨M,S,he⟩ := List.append_of_mem h
      have hx := hv x [] M S (by simp [he])
      rw [insert_eq_of_mem (List.mem_toFinset.mpr h)]
      omega
    · rw [card_insert_of_notMem (by simpa using h),Nat.succ_mul]
      have hx := hu x List.mem_cons_self
      omega

variable [Fintype A]

def largest (φ : A → List A) (c : A) (n : ℕ) : ℕ :=
  (univ.filter (Reachable φ c)).sup (fun x ↦ (expand φ n [x]).length)

lemma Reachable.le_largest (h : Reachable φ c b) (n : ℕ) :
    (expand φ n [b]).length ≤ largest φ c n :=
  le_sup (f:=fun x ↦ (expand φ n [x]).length) (mem_filter.mpr ⟨mem_univ _,h⟩)

/-- Split an iterate after i levels, with a single bound V for all
letters appearing twice anywhere in the initial orbit. -/
lemma largest_split (φ : A → List A) (c : A) (e i V : ℕ)
    (hv : ∀ x : A, Twice φ c x → (expand φ e [x]).length ≤ V) :
    largest φ c (e+i) ≤ Fintype.card A * largest φ c e + largest φ c i * V := by
  unfold largest
  apply Finset.sup_le_iff.mpr
  intro b hb
  have hr := (mem_filter.mp hb).2
  rw [expand_add]
  refine (length_split φ e (largest φ c e) V (expand φ i [b])
    (fun x h ↦ (hr.after h).le_largest _) (fun x _ _ _ h ↦ hv x (hr.twice h))).trans ?_
  exact Nat.add_le_add (Nat.mul_le_mul_right _ (card_le_univ _))
    (Nat.mul_le_mul_right _ (hr.le_largest _))

end
end CollatzAlphabet.Substitution
