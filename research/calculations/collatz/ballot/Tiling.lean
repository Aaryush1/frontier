import Survival

/-!
# Many disjoint input blocks and a common bound on the endpoint multiplicity
-/

open Finset Real CollatzConjecture
open scoped Classical
namespace CollatzVisits.Critical.Edge.Ballot
noncomputable section

def tile (P : ℕ → Prop) (M N : ℕ) := (Ico M (M+N)).filter P

lemma tile_add (P : ℕ → Prop) (M N L : ℕ) :
    (tile P M (N+L)).card = (tile P M N).card + (tile P (M+N) L).card := by
  unfold tile
  rw [←add_assoc,←Ico_union_Ico_eq_Ico (show M ≤ M+N by omega)
    (show M+N ≤ M+N+L by omega),filter_union,card_union_of_disjoint]
  exact Disjoint.mono (filter_subset _ _) (filter_subset _ _)
    (Ico_disjoint_Ico_consecutive _ _ _)

variable {M N m x y d t H : ℕ} {P : ℕ → Prop}

lemma tile_mono {L : ℕ} (P : ℕ → Prop) (M : ℕ) (h : N ≤ L) :
    tile P M N ⊆ tile P M L := by
  intro x hx
  simp only [tile,mem_filter,mem_Ico] at hx ⊢
  exact ⟨by omega,hx.2⟩

lemma tile_lower (h : ∀ M, H ≤ (tile P M (2^m)).card) (M N : ℕ) :
    N/2^m * H ≤ (tile P M N).card := by
  have aux (k : ℕ) : k*H ≤ (tile P M (k*2^m)).card := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.succ_mul,Nat.succ_mul,tile_add]
      exact Nat.add_le_add ih (h _)
  exact (aux _).trans (card_le_card (tile_mono _ _ (Nat.div_mul_le_self _ _)))

lemma tile_upper (h : ∀ M, rate m * (tile P M (2^m)).card ≤ survivalPrice) (M N : ℕ) :
    rate m * (tile P M N).card ≤ ((N/2^m:ℕ)+1:ℝ)*survivalPrice := by
  have aux (k : ℕ) : rate m * (tile P M (k*2^m)).card ≤ k*survivalPrice := by
    induction k with
    | zero => simp [tile]
    | succ k ih =>
      rw [Nat.succ_mul,tile_add,Nat.cast_succ,Nat.cast_add,mul_add,add_mul,one_mul]
      exact add_le_add ih (h _)
  rw [←Nat.cast_succ]
  apply le_trans _ (aux _)
  apply mul_le_mul_of_nonneg_left _ (rate_pos _).le
  apply Nat.cast_le.mpr
  apply card_le_card
  apply tile_mono
  rw [Nat.succ_mul,Nat.mul_comm (N/2^m)]
  have := Nat.mod_add_div N (2^m)
  have := Nat.mod_lt N (show 0 < 2^m by positivity)
  omega

def feasible (m x : ℕ) := ∃ u, x ∈ chosen u m

lemma feasible_lower (m M N : ℕ) : N/2^m * (light m).card ≤ (tile (feasible m) M N).card := by
  apply tile_lower
  intro a
  rw [←chosen_card a m]
  apply card_le_card
  intro x hx
  exact mem_filter.mpr ⟨(chosen_data hx).1,a,hx⟩

lemma feasible_close (hx : feasible m x) (hy : feasible m y)
    (he : T^[m] x = T^[m] y) : x < y+diameter := by
  obtain ⟨_,hx⟩ := hx
  obtain ⟨_,hy⟩ := hy
  have hu := lift_error_id m x
  have hv := lift_error_id m y
  rw [(chosen_data hx).2.2.1,he,←hv,(chosen_data hy).2.2.1] at hu
  have hh := (chosen_data hy).2.2.2
  apply Nat.lt_of_mul_lt_mul_left (a:=3^target m)
  rw [mul_add]
  omega

def survivors (F : ℕ → ℕ) (t x : ℕ) := ∀ i ≤ t, x ≤ 65536*F^[i] x

lemma tile_survivors (F : ℕ → ℕ) (M m t : ℕ) :
    tile (survivors F t) M (2^m) = survives F M m t := by
  ext x
  simp [tile,survivors,survives]

def clock (F : ℕ → ℕ) (m t : ℕ) :=
  (∀ x, feasible m x → F^[t] x = T^[m] x ∧ rising F t x) ∧
  (∀ M, rate m * (tile (survivors F t) M (2^m)).card ≤ survivalPrice)

lemma short_clock (m : ℕ) : clock T m m := by
  refine ⟨?_,fun M ↦ by rw [tile_survivors];exact shortcut_survival M m⟩
  rintro x ⟨_,hx⟩
  exact ⟨rfl,(chosen_data hx).2.1.grows⟩

lemma long_clock (m : ℕ) : clock collatzStep m (m+target m) := by
  refine ⟨?_,fun M ↦ by rw [tile_survivors];exact ordinary_survival M m⟩
  rintro x ⟨_,hx⟩
  obtain ⟨_,hs,hq,_⟩ := chosen_data hx
  rw [←hq]
  exact ⟨ordinary _ _,rising.ordinary_clock hs.grows⟩

def images (F : ℕ → ℕ) (M N t d : ℕ) := (tile (rising F t) M N).image (F^[d])

lemma many_images {F : ℕ → ℕ} (hc : clock F m t) (hd : d ≤ t) (M N : ℕ) :
    N/2^m * (light m).card ≤ (images F M N t d).card * diameter := by
  apply (feasible_lower m M N).trans
  rw [←card_range diameter,←card_product]
  apply card_le_card_of_injOn (fun x ↦ (F^[d] x,x%diameter))
  · intro x hx
    obtain ⟨ha,hb⟩ := mem_filter.mp hx
    have hs : x ∈ tile (rising F t) M N := mem_filter.mpr ⟨ha,(hc.1 x hb).2⟩
    exact mem_product.mpr ⟨mem_image_of_mem _ hs,mem_range.mpr (Nat.mod_lt _ (Nat.succ_pos _))⟩
  intro x hx y hy he
  obtain ⟨hf,hr⟩ := Prod.mk.inj he
  have ha := (mem_filter.mp hx).2
  have hb := (mem_filter.mp hy).2
  have hu : T^[m] x = T^[m] y := by
    rw [←(hc.1 x ha).1,←(hc.1 y hb).1,permanent hd hf]
  exact le_antisymm (mod_order (feasible_close ha hb hu) hr)
    (mod_order (feasible_close hb ha hu.symm) hr.symm)

end
end CollatzVisits.Critical.Edge.Ballot
