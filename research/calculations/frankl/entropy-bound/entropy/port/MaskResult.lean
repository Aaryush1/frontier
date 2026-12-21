import CoverMask
import YZCertificate4005
import MaskGrowth

/-!
# Growth from the certified labelled posterior bound

An arbitrary low-frequency family with all unions in A forces large A.
-/
namespace FranklMask
open Real Finset

theorem mask4005 : MaskBound (4005 / 10000) :=
  maskBound_of_cover YZCertificate4005.cert4005

theorem posteriorGrowth {α : Type*} [DecidableEq α] (A B : Finset (Finset α))
    (hu : ∀ s ∈ B, ∀ t ∈ B, s ∪ t ∈ A) (hne : B.Nonempty) (p : ℝ)
    (hp : 0 ≤ p) (hpc : p ≤ 4005 / 10000)
    (hf : ∀ v, ((B.filter fun s => v ∈ s).card : ℝ) ≤ p * B.card) :
    7 * log B.card ≤ (4 + 3 * ((1 - 4005 / 10000) / (1-p))) * log A.card :=
  mask4005.union_growth (by norm_num) A B hu hne p hp hpc hf

end FranklMask

#print axioms FranklMask.mask4005
#print axioms FranklMask.posteriorGrowth
