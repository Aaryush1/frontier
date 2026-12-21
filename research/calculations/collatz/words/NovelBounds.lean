import CutGrowth
import HammingCuts
import LZParsing
import Superlog

/-!
# Uniform bounds for first-occurrence cuts, copied phrases and mismatches

All finite statements are uniform over the permitted initial values
and require injectivity only through the first N states. Infinite
injectivity is used solely in the final asymptotic corollaries.
-/

namespace CollatzAlphabet.Novel
open Filter Finset
variable {f : ℕ → ℕ} {seq : ℕ → ℕ → Bool}

theorem RichPrefixes.hits (h : RichPrefixes f seq) (A K : ℕ) :
    ∃ H : ℕ, ∀ {N J x : ℕ} {S : Finset ℕ} {L : Language}, H < N → J^2 ≤ N → x ≤ 2^J →
      Set.InjOn (fun i : ℕ => f^[i] x) (Set.Iio N) →
      (∀ w > 0, #(L w) ≤ K*w) → FirstHits (seq x) N S L → A * Nat.log 2 N < #S := by
  obtain ⟨H,hh⟩ := h.cost A K
  exact ⟨H,fun hN hJ hx hi hK hs ↦ hh hN hJ hx hi (hs.bounds hK)⟩

theorem RichPrefixes.cover (h : RichPrefixes f seq) (A : ℕ) :
    ∃ H : ℕ, ∀ {N J x : ℕ} {P : Finset (ℕ × ℕ)}, H < N → J^2 ≤ N → x ≤ 2^J →
      Set.InjOn (fun i : ℕ => f^[i] x) (Set.Iio N) →
      CopyCover (seq x) N P → A * Nat.log 2 N < #P := by
  obtain ⟨H,hh⟩ := h.hits A 0
  refine ⟨H,?_⟩
  intro N J x P hN hJ hx hi hp
  exact (hh hN hJ hx hi (fun _ _ ↦ by simp) hp.first).trans_le card_image_le

theorem RichPrefixes.lz (h : RichPrefixes f seq) (A : ℕ) :
    ∃ H : ℕ, ∀ {N J x k : ℕ}, H < N → J^2 ≤ N → x ≤ 2^J →
      Set.InjOn (fun i : ℕ => f^[i] x) (Set.Iio N) →
      LZParse (seq x) N k → A * Nat.log 2 N < k := by
  obtain ⟨H,hh⟩ := h.cover A
  refine ⟨H,?_⟩
  intro N J x k hN hJ hx hi hp
  obtain ⟨P,hcard,hcover⟩ := hp.cover
  exact (hh hN hJ hx hi hcover).trans_le hcard

theorem RichPrefixes.mismatch (h : RichPrefixes f seq) (A K : ℕ) :
    ∃ H : ℕ, ∀ {N J x : ℕ} {z : ℕ → Bool}, H < N → J^2 ≤ N → x ≤ 2^J →
      Set.InjOn (fun i : ℕ => f^[i] x) (Set.Iio N) →
      (∀ w > 0, prefixCount z w N ≤ K*w) → A * Nat.log 2 N < hamming (seq x) z N := by
  obtain ⟨H,hh⟩ := h.cost A K
  refine ⟨H,?_⟩
  intro N J x z hN hJ hx hi hz
  exact hh hN hJ hx hi (mismatch_bound hz)

variable {x : ℕ}

theorem RichPrefixes.lz_minimum (h : RichPrefixes f seq)
    (hi : Function.Injective (fun i : ℕ ↦ f^[i] x)) :
    Superlogarithmic (lzMin (seq x)) := by
  intro A
  obtain ⟨H,hh⟩ := h.lz A
  filter_upwards [eventually_gt_atTop H,eventually_ge_atTop (x^2)] with N hN hJ
  exact hh hN hJ Nat.lt_two_pow_self.le hi.injOn (lzMin_parse _ _)

theorem RichPrefixes.hamming_distance (h : RichPrefixes f seq)
    (hi : Function.Injective (fun i : ℕ ↦ f^[i] x)) {z : ℕ → Bool} {K : ℕ}
    (hz : ∀ w > 0, factors z w ≤ K*w) :
    Superlogarithmic (hamming (seq x) z) := by
  intro A
  obtain ⟨H,hh⟩ := h.mismatch A K
  filter_upwards [eventually_gt_atTop H,eventually_ge_atTop (x^2)] with N hN hJ
  apply hh hN hJ Nat.lt_two_pow_self.le hi.injOn
  intro w hw
  apply le_trans _ (hz w hw)
  rw [prefixCount,← Rauzy.occurrence_count]
  apply card_le_card
  intro u hu
  obtain ⟨i,_,rfl⟩ := mem_image.mp hu
  exact Rauzy.word_mem _ _ _

end CollatzAlphabet.Novel
