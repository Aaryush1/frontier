import DigitOverlap
import ScaledStates

/-!
# Matching mixed-base expansions at both ends of a high interval

If all states in a segment are at least 2^n, its length is O(n), and the
endpoints have O(n) bits, then short expansions in powers 2^a·3^b must
share a pair of summands up to a bounded change in both exponents after
applying the usual parity clock correction.
-/

namespace CollatzAlphabet.Digits
open CollatzVisits Vocabulary Vocabulary.DigitOverlap Filter Finset

structure Expansion (x r : ℕ) where
  a : Fin r → ℕ
  b : Fin r → ℕ
  value : x = ∑ i, 2^(a i) * 3^(b i)

variable {r s x J R : ℕ}

lemma Expansion.width (p : Expansion x r) (i : Fin r) {m : ℕ} (hx : x ≤ 2^m) :
    p.a i + p.b i ≤ m := by
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < (2:ℕ))).mp
  rw [pow_add]
  apply le_trans (b:=2^(p.a i) * 3^(p.b i))
  · exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _)
  apply le_trans _ hx
  apply le_trans _ p.value.ge
  exact single_le_sum (f:=fun j => 2^(p.a j)*3^(p.b j)) (fun _ _ => Nat.zero_le _)
    (mem_univ i)

lemma expansion_sum {u : ℕ → ℕ} (p : ∀ n, Expansion (u n) r) (d k : ℕ → ℕ) :
    ∑ i, movingPower (fun n => d n+(p n).a i) (fun n => k n+(p n).b i) =
      (↑(fun n => (2:ℚ)^(d n)*3^(k n)*(u n:ℚ)) : BoundaryField) := by
  let f (i : Fin r) := fun n => (2:ℚ)^(d n+(p n).a i)*3^(k n+(p n).b i)
  let ρ : (ℕ → ℚ) →+ BoundaryField := Germ.coeAddHom (hyperfilter ℕ : Filter ℕ)
  change (∑ i, ρ (f i)) = _
  rw [← map_sum]
  change (↑(∑ i, f i) : BoundaryField) = _
  apply Germ.coe_eq.mpr
  filter_upwards with n
  rw [Finset.sum_apply]
  have hx : (u n:ℚ) = ∑ i, (2:ℚ)^((p n).a i)*3^((p n).b i) := by
    exact_mod_cast (p n).value
  rw [hx,mul_sum]
  apply sum_congr rfl
  intro i _
  unfold f
  rw [pow_add,pow_add,mul_mul_mul_comm]

theorem match_family {N X t : ℕ → ℕ} (hN : Tendsto N horizon atTop)
    (hn : ∀ n, 1 ≤ N n) (ht : ∀ n, t n ≤ R*N n) (hx : ∀ n, X n ≤ 2^(J*N n))
    (hy : ∀ n, T^[t n] (X n) ≤ 2^(J*N n))
    (hh : ∀ n i, i ≤ t n → 2^(N n) ≤ T^[i] (X n))
    (p : ∀ n, Expansion (X n) r) (q : ∀ n, Expansion (T^[t n] (X n)) s) :
    ∃ i j D, ∀ᶠ n in horizon, gap (t n+(q n).a j) ((q n).b j) ((p n).a i)
      (odds (t n) (X n)+(p n).b i) ≤ D := by
  let k := ticks X t
  let Z := movingPower 0 k
  let A := (↑(corrected X t) : BoundaryField)
  let B := (↑(corrected X 0) : BoundaryField)
  have hk (n : ℕ) : k n ≤ t n := ticks_le X t n
  have hz : Moderate N Z := by
    have hv := moderate_power N (fun _ => 0) (fun n => (k n:ℤ)) R
      (fun n => by simpa using (hk n).trans (ht n))
    simpa [Z,movingPower] using hv
  have hnz : Z ≠ 0 := by
    intro he
    have he' : ∀ᶠ n in horizon, (2:ℚ)^((0:ℕ → ℕ) n)*3^(k n) = 0 := Germ.coe_eq.mp he
    obtain ⟨n,h⟩ := he'.exists
    exact (show (2:ℚ)^((0:ℕ → ℕ) n)*3^(k n) ≠ 0 by positivity) h
  have hA : A ≠ 0 := corrected_ne fun n =>
    lt_of_lt_of_le (by positivity) (hh n _ le_rfl)
  have hu : ∀ n, T^[(0:ℕ → ℕ) n] (X n) ≤ 2^(J*N n) := hx
  have hc := corrected_close hN ht (fun n => Nat.zero_le _) hy hu (fun n i _ hi => hh n i hi)
  let a := fun (j : Fin s) n => t n+(q n).a j
  let b := fun (j : Fin s) n => 0+(q n).b j
  let c := fun (i : Fin r) n => 0+(p n).a i
  let d := fun (i : Fin r) n => k n+(p n).b i
  have hab (j : Fin s) (n : ℕ) : a j n + b j n ≤ (R+J)*N n := by
    have := (q n).width j (hy n)
    have := ht n
    rw [add_mul]
    unfold a b
    omega
  have hcd (i : Fin r) (n : ℕ) : c i n + d i n ≤ (R+J)*N n := by
    have := (p n).width i (hx n)
    have := (hk n).trans (ht n)
    rw [add_mul]
    unfold c d
    omega
  have ha : ∑ j, movingPower (a j) (b j) = Z*A := by
    unfold a b Z A
    rw [expansion_sum q t (fun _ => 0),movingPower,← Germ.coe_mul]
    apply Germ.coe_eq.mpr
    filter_upwards with n
    simp only [Pi.mul_apply,Pi.zero_apply,pow_zero,mul_one,one_mul,corrected,scaled,k,ticks]
    field_simp
  have hb : ∑ i, movingPower (c i) (d i) = Z*B := by
    unfold c d Z B
    rw [expansion_sum p (fun _ => 0) k,movingPower,← Germ.coe_mul]
    apply Germ.coe_eq.mpr
    filter_upwards with n
    simp [corrected,scaled,oddCount]
  obtain ⟨j,i,D,hm⟩ := matching_sums hN hn a b c d hab hcd
    (corrected_moderate ht hy) hA hz hnz hc ha hb
  exact ⟨i,j,D,by simpa only [a,b,c,d,k,ticks,oddCount,zero_add] using hm⟩

def Matched {x t r s : ℕ} (p : Expansion x r) (q : Expansion (T^[t] x) s) (D : ℕ) :=
  ∃ i j, gap (t+q.a j) (q.b j) (p.a i) (odds t x+p.b i) ≤ D

theorem match_at_size (r s J R : ℕ) :
    ∃ D : ℕ, ∀ {N x t : ℕ}, D ≤ N → t ≤ R*N → x ≤ 2^(J*N) → T^[t] x ≤ 2^(J*N) →
      (∀ i ≤ t, 2^N ≤ T^[i] x) →
      ∀ (p : Expansion x r) (q : Expansion (T^[t] x) s), Matched (t:=t) p q D := by
  by_contra! h
  choose N x t hN ht hx hy hh p q hbad using fun n => h (n+1)
  have hlong : Tendsto N horizon atTop := tendsto_atTop_mono (f:=id)
    (fun n => (Nat.le_succ n).trans (hN n)) Nat.hyperfilter_le_atTop
  obtain ⟨i,j,D,hm⟩ := match_family hlong (fun n => (Nat.le_add_left _ _).trans (hN n))
    ht hx hy hh p q
  obtain ⟨n,hn,he⟩ := (((eventually_ge_atTop D).filter_mono Nat.hyperfilter_le_atTop : ∀ᶠ n in horizon, D ≤ n).and hm).exists
  exact hbad n ⟨i,j,he.trans (by omega)⟩

end CollatzAlphabet.Digits
