import RampActive
/-!
# Sizes of the time blocks

The smoothing time grows exponentially with M². Even after paying
for enough active turns, the full cost fits below one half of the
bit length whenever the latter is at least 2^(1100 M²).
-/
namespace CollatzVisits.Twins
noncomputable section

def span (M : ℕ) := delayCut (lengthCut M)
def fee (M : ℕ) : ℕ := 2^(8*M+1)
def turns (M : ℕ) := 4*M^2*fee M

lemma span_exact (M : ℕ) : span M = 2^(1024*M^2+22) := by
  unfold span delayCut lengthCut
  rw [show (64:ℕ)=2^6 by decide,← pow_mul,← pow_add]
  congr 1
  ring

lemma length_fits {M J : ℕ} (hm : 0 < M) (hj : 2^(1100*M^2) ≤ J) :
    lengthCut M ≤ J := by
  apply le_trans _ hj
  apply le_trans _ (Nat.lt_two_pow_self (n:=1100*M^2)).le
  unfold lengthCut
  nlinarith

lemma span_long (M : ℕ) : 8*M < span M := by
  rw [span_exact]
  exact lt_of_le_of_lt (by nlinarith : 8*M ≤ 1024*M^2+22) (Nat.lt_two_pow_self)

lemma total_fits {M : ℕ} (hm : 0 < M) :
    2*(turns M*span M) ≤ 2^(1100*M^2) := by
  rw [turns,fee,span_exact,mul_comm 4 _,mul_assoc (M^2)]
  have h : M^2 ≤ 2^(M^2) := (Nat.lt_two_pow_self).le
  apply le_trans (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h)))
  rw [show (4:ℕ)=2^2 by decide,← pow_add,← pow_add,← pow_add,← pow_succ']
  exact Nat.pow_le_pow_right (by decide) (by nlinarith)

lemma fee_ge (M : ℕ) : 2 ≤ fee M := by
  exact Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ 8*M+1 by omega)

end
end CollatzVisits.Twins
