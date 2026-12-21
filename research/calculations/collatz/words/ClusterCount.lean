import Mathlib

/-!
# Clusters separated on every multiplicative scale

Suppose every sufficiently late interval [n,Kn] contains marked positions
within bounded distance of each other. The distance bound is independent
of K, though the threshold may depend on K. Then the count of marked
positions below N is little-o of log N.
-/

namespace CollatzAlphabet.Digits
open Finset Filter
open scoped Classical
noncomputable section

def Clustered (P : ℕ → Prop) : Prop :=
  ∃ B : ℕ, ∀ K : ℕ, ∃ n₀ : ℕ, ∀ i ≥ n₀, ∀ j, i ≤ j → j ≤ K*i → P i → P j → j-i ≤ B

def Occurrences (P : ℕ → Prop) (N : ℕ) := (range N).filter P

def Scarce (P : ℕ → Prop) : Prop :=
  ∀ A : ℕ, ∀ᶠ N in atTop, A * #(Occurrences P N) ≤ Nat.log 2 N

lemma ratio_bucket {i j E : ℕ} (hi : 0 < i) (hE : 0 < E)
    (he : Nat.log 2 i / E = Nat.log 2 j / E) : j ≤ 2^E*i := by
  have h₁ := Nat.mod_add_div (Nat.log 2 i) E
  have h₂ := Nat.mod_add_div (Nat.log 2 j) E
  rw [he] at h₁
  have hm := Nat.mod_lt (Nat.log 2 j) hE
  apply (Nat.lt_pow_succ_log_self (by decide : 1 < 2) j).le.trans
  apply le_trans _ (Nat.mul_le_mul_left (2^E) (Nat.pow_log_le_self 2 hi.ne'))
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

lemma log_cover {P : ℕ → Prop} {B E n₀ : ℕ} (hE : 0 < E)
    (h : ∀ i ≥ n₀, ∀ j, i ≤ j → j ≤ 2^E*i → P i → P j → j-i ≤ B) (N : ℕ) :
    #(Occurrences P N) ≤ n₀+1 + (Nat.log 2 N / E+1)*(B+1) := by
  let S := (Occurrences P N).filter fun i => n₀ < i
  let code (i : ℕ) := (Nat.log 2 i / E,i%(B+1))
  have hs : Occurrences P N ⊆ range (n₀+1) ∪ S := by
    intro i hi
    by_cases ha : n₀ < i
    · exact mem_union_right _ (mem_filter.mpr ⟨hi,ha⟩)
    exact mem_union_left _ (mem_range.mpr (by omega))
  have one (i : ℕ) (hi : i ∈ S) (j : ℕ) (hj : j ∈ S) (hc : code i = code j)
      (hij : i ≤ j) : i = j := by
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hi
    have hp : Nat.log 2 i / E = Nat.log 2 j / E := congrArg Prod.fst hc
    have hm : i%(B+1) = j%(B+1) := congrArg Prod.snd hc
    have hgap := h i h₂.le j hij (ratio_bucket (by omega) hE hp)
      (mem_filter.mp h₁).2 (mem_filter.mp (mem_filter.mp hj).1).2
    have hv : i/(B+1) ≤ j/(B+1) := Nat.div_le_div_right hij
    have h₃ := Nat.mod_add_div i (B+1)
    have h₄ := Nat.mod_add_div j (B+1)
    rcases lt_or_eq_of_le hv with ht|he
    · have hh := Nat.mul_le_mul_left (B+1) ht
      rw [Nat.mul_succ] at hh
      omega
    rw [he] at h₃
    omega
  have hinj : Set.InjOn code ↑S := by
    intro i hi j hj hij
    rcases le_total i j with ht|ht
    · exact one i hi j hj hij ht
    exact (one j hj i hi hij.symm ht).symm
  have hsub : S.image code ⊆ (range (Nat.log 2 N/E+1)) ×ˢ (range (B+1)) := by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    have hiN : i < N := mem_range.mp (mem_filter.mp (mem_filter.mp hi).1).1
    exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le
      (Nat.div_le_div_right (Nat.log_mono_right hiN.le))),
      mem_range.mpr (Nat.mod_lt _ (Nat.succ_pos _))⟩
  have he := card_le_card hsub
  rw [card_image_of_injOn hinj,card_product,card_range,card_range] at he
  exact (card_le_card hs).trans ((card_union_le _ _).trans (Nat.add_le_add (card_range _).le he))

theorem Clustered.scarce {P : ℕ → Prop} (h : Clustered P) : Scarce P := by
  obtain ⟨B,hB⟩ := h
  intro A
  let E := 2*A*(B+1)+1
  have hE : 0 < E := by unfold E; omega
  obtain ⟨n₀,hn⟩ := hB (2^E)
  filter_upwards [eventually_ge_atTop (2^(2*A*(n₀+1+(B+1))))] with N hN
  have hlog : 2*A*(n₀+1+(B+1)) ≤ Nat.log 2 N := Nat.le_log_of_pow_le (by decide) hN
  have hdiv : 2*A*(B+1)*(Nat.log 2 N/E) ≤ Nat.log 2 N :=
    (Nat.mul_le_mul_right _ (show 2*A*(B+1) ≤ E by unfold E; omega)).trans
      (Nat.mul_div_le _ _)
  apply (Nat.mul_le_mul_left A (log_cover hE hn N)).trans
  nlinarith only [hlog,hdiv]

end
end CollatzAlphabet.Digits
