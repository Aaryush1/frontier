import LandingLift

/-!
# Translation bounds in a finite prefix
-/
open Finset Real CollatzConjecture
namespace CollatzVisits.Transfer
open CollatzVisits.Twins
noncomputable section


open Filter Topology
open scoped Classical
variable {M X x y z j k d n R : ℕ}

def band (M X n a : ℕ) := (Icc 1 X).filter fun x ↦ T^[n] x ≤ M ∧ M < a + endpoint M x

lemma card_band (M X n a : ℕ) : #(band M X n a) ≤ (n+1)*2^n*a := by
  let f (x : ℕ) := ((crossing M x, x % 2^n), M - endpoint M x)
  let t := (range (n+1) ×ˢ range (2^n)) ×ˢ range a
  have h : #(band M X n a) ≤ #t := by
    apply card_le_card_of_injOn f
    · intro x hx
      obtain ⟨_,ht,hb⟩ := mem_filter.mp hx
      obtain ⟨hj,he,_⟩ := crossing_min ht
      change ((crossing M x, x % 2^n), M - endpoint M x) ∈ (range (n+1) ×ˢ range (2^n)) ×ˢ range a
      exact mem_product.mpr ⟨mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hj),
        mem_range.mpr (Nat.mod_lt _ (by positivity))⟩,mem_range.mpr (show M - endpoint M x < a by omega)⟩
    intro x hx y hy he
    obtain ⟨hj,hx',_⟩ := crossing_min (mem_filter.mp hx).2.1
    have hy' := (crossing_min (mem_filter.mp hy).2.1).2.1
    simp only [f,Prod.mk.injEq] at he
    have eq : endpoint M x = endpoint M y := by omega
    unfold endpoint at eq
    rw [←he.1.1] at eq
    exact state_inj hj he.1.2 eq
  simpa [t] using h

def move (a : ℕ) := Option.map (a+·)

def shiftedEvent (a : ℕ) (E : Set (Option ℕ)) := move a ⁻¹' E

def accepted (M X : ℕ) (E : Set (Option ℕ)) :=
  (Icc 1 X).filter (fun x ↦ entry collatzStep M x ∈ E)

def available (M X n d : ℕ) (E : Set (Option ℕ)) :=
  (accepted M X (shiftedEvent (3^n*d) E)).filter (fun x ↦
    T^[n] x ≤ M ∧ 3^n*d + endpoint M x ≤ M ∧ 6^n*d+x ≤ X)

lemma card_available (M X n d : ℕ) (E : Set (Option ℕ)) :
    #(available M X n d E) ≤ #(accepted M X E) := by
  apply card_le_card_of_injOn (liftStart M n d)
  · intro x hx
    obtain ⟨hh,ht,hb,hx⟩ := mem_filter.mp hx
    obtain ⟨h1,h2⟩ := mem_filter.mp hh
    have hs := raise_size (crossing_min ht).1 x d
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp h1).1.trans hs.1,hs.2.trans hx⟩,?_⟩
    rw [(lift_result ht hb).2]
    rw [landed ht] at h2
    exact h2
  intro x hx y hy he
  obtain ⟨_,ht,hb,_⟩ := mem_filter.mp hx
  obtain ⟨_,ht',hb',_⟩ := mem_filter.mp hy
  exact lift_inj ht ht' hb hb' he

def surface (n : ℕ) := (n+1)*2^n*3^n+6^n

lemma translate_count (M X n d : ℕ) (E : Set (Option ℕ)) :
    #(accepted M X (shiftedEvent (3^n*d) E)) ≤
      #(accepted M X E) + #(late M n X) + surface n * d := by
  let cut := Ioc (X-6^n*d) X
  have hcut : #cut ≤ 6^n*d := by
    rw [show cut = Ioc (X-6^n*d) X from rfl,Nat.card_Ioc]
    omega
  have h : accepted M X (shiftedEvent (3^n*d) E) ⊆
      (available M X n d E ∪ late M n X) ∪ (band M X n (3^n*d) ∪ cut) := by
    intro x hx
    have hh := (mem_filter.mp hx).1
    obtain ⟨h1,h2⟩ := mem_Icc.mp hh
    by_cases ht : M < T^[n] x
    · exact mem_union.mpr (.inl (mem_union.mpr (.inr (mem_filter.mpr ⟨hh,ht⟩))))
    by_cases he : M < 3^n*d + endpoint M x
    · exact mem_union.mpr (.inr (mem_union.mpr (.inl (mem_filter.mpr ⟨hh,le_of_not_gt ht,he⟩))))
    by_cases hs : X < 6^n*d + x
    · exact mem_union.mpr (.inr (mem_union.mpr (.inr (mem_Ioc.mpr ⟨by omega,h2⟩))))
    exact mem_union.mpr (.inl (mem_union.mpr (.inl
      (mem_filter.mpr ⟨hx,le_of_not_gt ht,le_of_not_gt he,le_of_not_gt hs⟩))))
  have h' := (card_le_card h).trans ((card_union_le _ _).trans
    (Nat.add_le_add (card_union_le _ _) (card_union_le _ _)))
  unfold surface
  rw [add_mul,mul_assoc ((n+1)*2^n)]
  exact h'.trans (Nat.add_le_add (Nat.add_le_add_right (card_available ..) _)
    (Nat.add_le_add (card_band ..) hcut))

variable {α : Type*}
lemma frequency_compl (g : ℕ → α) (E : Set α) (hp : 0 < X) :
    frequency g Eᶜ X = 1 - frequency g E X := by
  have h (x : ℕ) : observes g Eᶜ x + observes g E x = observes g Set.univ x := by
    by_cases hx : g x ∈ E <;> simp [observes,hx]
  rw [eq_sub_iff_add_eq,←frequency_univ g hp]
  simp only [frequency_eq,average,block,←add_div,←sum_add_distrib,h]

lemma translate_error (M n d : ℕ) (E : Set (Option ℕ)) (hx : 0 < X) :
    |frequency (entry collatzStep M) (shiftedEvent (3^n*d) E) X -
        frequency (entry collatzStep M) E X| ≤
      (#(late M n X):ℝ)/X + surface n * (d:ℝ)/X := by
  have h (F : Set (Option ℕ)) :
      frequency (entry collatzStep M) (shiftedEvent (3^n*d) F) X ≤
        frequency (entry collatzStep M) F X + (#(late M n X):ℝ)/X + surface n * (d:ℝ)/X := by
    unfold frequency
    rw [←add_div,←add_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact_mod_cast translate_count M X n d F
  have h' := h Eᶜ
  rw [show shiftedEvent (3^n*d) Eᶜ = (shiftedEvent (3^n*d) E)ᶜ from rfl,
    frequency_compl _ _ hx,frequency_compl _ _ hx] at h'
  exact abs_le.mpr ⟨by linarith,by linarith [h E]⟩


end
end CollatzVisits.Transfer
