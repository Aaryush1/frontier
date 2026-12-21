import Transfer

/-!
# Many distinct endpoints already among the strictly rising starts

Different members of a common endpoint fiber of the critical words differ
by less than an absolute constant. Their residues modulo that constant
distinguish the inputs. An earlier meeting on the same clock is permanent.
-/

open Finset Real CollatzConjecture
open scoped Classical
namespace CollatzVisits.Critical.Edge.Ballot
noncomputable section

variable {M m x y d : ℕ}

lemma close_pair (hx : x ∈ chosen M m) (hy : y ∈ chosen M m)
    (he : T^[m] x = T^[m] y) : x < y+diameter := by
  have hu := lift_error_id m x
  have hv := lift_error_id m y
  rw [(chosen_data hx).2.2.1,he,←hv,(chosen_data hy).2.2.1] at hu
  have hh := (chosen_data hy).2.2.2
  apply Nat.lt_of_mul_lt_mul_left (a:=3^target m)
  rw [mul_add]
  omega

lemma thin_fibers (F : ℕ → ℕ) (S : Finset ℕ) (hs : chosen M m ⊆ S)
    (he : ∀ x ∈ chosen M m, ∀ y ∈ chosen M m, F x = F y → T^[m] x = T^[m] y) :
    (light m).card ≤ (S.image F).card * diameter := by
  rw [← chosen_card M m,←card_range diameter,←card_product]
  apply card_le_card_of_injOn (fun x ↦ (F x,x%diameter))
  · intro x hx
    exact mem_product.mpr ⟨mem_image_of_mem _ (hs hx),
      mem_range.mpr (Nat.mod_lt _ (Nat.succ_pos _))⟩
  intro x hx y hy heq
  obtain ⟨hf,hr⟩ := Prod.mk.inj heq
  have hh := he x hx y hy hf
  exact le_antisymm (mod_order (close_pair hx hy hh) hr)
    (mod_order (close_pair hy hx hh.symm) hr.symm)

def rising (F : ℕ → ℕ) (t x : ℕ) := ∀ i : ℕ, 0 < i → i ≤ t → x < F^[i] x

lemma time_increasing (x : ℕ) : StrictMono (fun i ↦ i + odds i x) := by
  apply strictMono_nat_of_lt_succ
  intro i
  rw [odds_last]
  omega

lemma rising.ordinary_clock (h : rising T m x) : rising collatzStep (m+odds m x) x := by
  intro i hi ht
  rcases eq_or_lt_of_le ht with rfl|hu
  · rw [ordinary]
    exact h _ (by have := odds_le m x; omega) le_rfl
  have aux (j : ℕ) (h1 : i ≤ j+odds j x) (h2 : j+odds j x ≤ i+1) : x < T^[j] x := by
    have hj : 0 < j := by have := odds_le j x; omega
    exact h j hj ((time_increasing x).le_iff_le.mp (show j+odds j x ≤ m+odds m x by omega))
  obtain ⟨j,⟨he,hv⟩|⟨he,_,hv⟩⟩ := ordinary_represent x i
  · rw [hv]
    exact aux j he.le (by omega)
  have := aux j (by omega) he.symm.le
  omega

def active (F : ℕ → ℕ) (M m t : ℕ) :=
  (Ico M (M+2^m)).filter (rising F t)

def ends (F : ℕ → ℕ) (M m t d : ℕ) := (active F M m t).image (F^[d])

lemma permanent {F : ℕ → ℕ} {d t x y : ℕ} (hd : d ≤ t) (he : F^[d] x = F^[d] y) :
    F^[t] x = F^[t] y := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hd
  rw [Nat.add_comm,Function.iterate_add_apply,Function.iterate_add_apply,he]

lemma shortcut_ends (M : ℕ) (hd : d ≤ m) :
    (light m).card ≤ (ends T M m m d).card * diameter := by
  apply thin_fibers (M:=M)
  · intro x hx
    exact mem_filter.mpr ⟨(chosen_data hx).1,(chosen_data hx).2.1.grows⟩
  exact fun _ _ _ _ he ↦ permanent hd he

lemma ordinary_ends (M : ℕ) (hd : d ≤ m+target m) :
    (light m).card ≤ (ends collatzStep M m (m+target m) d).card * diameter := by
  apply thin_fibers (M:=M)
  · intro x hx
    obtain ⟨ha,hb,hc,_⟩ := chosen_data hx
    rw [←hc]
    exact mem_filter.mpr ⟨ha,rising.ordinary_clock hb.grows⟩
  intro x hx y hy he
  have hv := permanent hd he
  have h1 := ordinary m x
  have h2 := ordinary m y
  rw [(chosen_data hx).2.2.1] at h1
  rw [(chosen_data hy).2.2.1] at h2
  exact h1.symm.trans (hv.trans h2)

def lowerPrice := 800*(diameter:ℝ)

lemma lower_bound {k : ℕ} (hm : 2 ≤ m) (hk : (light m).card ≤ k*diameter) :
    R^m ≤ lowerPrice * weight (3/2) m * k := by
  have hh : ((light m).card:ℝ) ≤ k*(diameter:ℝ) := by exact_mod_cast hk
  have hw := weight_pos (3/2) m
  unfold lowerPrice
  linarith [light_bound hm,mul_le_mul_of_nonneg_left hh hw.le]

theorem shortcut_lower (M : ℕ) (hm : 2 ≤ m) (hd : d ≤ m) :
    R^m ≤ lowerPrice * weight (3/2) m * (ends T M m m d).card :=
  lower_bound hm (shortcut_ends M hd)

theorem ordinary_lower (M : ℕ) (hm : 2 ≤ m) (hd : d ≤ m+target m) :
    R^m ≤ lowerPrice * weight (3/2) m *
      (ends collatzStep M m (m+target m) d).card :=
  lower_bound hm (ordinary_ends M hd)

end
end CollatzVisits.Critical.Edge.Ballot

#print axioms CollatzVisits.Critical.Edge.Ballot.chosen_endpoint
#print axioms CollatzVisits.Critical.Edge.Ballot.shortcut_lower
#print axioms CollatzVisits.Critical.Edge.Ballot.ordinary_lower
