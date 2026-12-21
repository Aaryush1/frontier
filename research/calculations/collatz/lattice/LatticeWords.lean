import LogLaw
/-!
# Congruence lifts of an affine walk

Pick a length-k word by choosing its subset of odd positions. Start at zero
and apply the indicated affine maps r ↦ r/2 and r ↦ (3*r+1)/2 over ℚ.
The numerator at denominator 2^k has a unique positive lift modulo 3^q,
where q is the number of odd letters. Both are defined without any reference
to an orbit. This file identifies the lift by an exact reindexing.
-/
open CollatzVisits Finset
namespace CollatzLattice

def words (k : ℕ) : Finset (Finset ℕ) := (range k).powerset

def payload : ℕ → Finset ℕ → ℕ
  | 0, _ => 0
  | k+1, w => if k ∈ w then 3 * payload k w + 2^k else payload k w

/-- Least strictly positive residue of the affine walk modulo 3^q. -/
def residue (k : ℕ) (w : Finset ℕ) : ℕ :=
  ∑ n ∈ Icc 1 (3^w.card), if 2^k * n ≡ payload k w [MOD 3^w.card] then n else 0

def code (k x : ℕ) := (range k).filter fun i ↦ ¬Even (T^[i] x)

lemma code_mem (k x : ℕ) : code k x ∈ words k := mem_powerset.mpr (filter_subset _ _)

lemma code_card (k x : ℕ) : (code k x).card = odds k x := by
  simp only [code,odds,Finset.card_filter,ite_not]

lemma payload_eq {k x : ℕ} (w : Finset ℕ)
    (h : ∀ i < k, i ∈ w ↔ ¬Even (T^[i] x)) :
    2^k * T^[k] x = 3^(odds k x) * x + payload k w := by
  induction k with
  | zero => simp [payload]
  | succ k ih =>
    specialize ih (fun i hi ↦ h i (by omega))
    rw [payload,pow_succ, mul_assoc, Function.iterate_succ_apply',odds_last]
    by_cases he : Even (T^[k] x)
    · rw [if_neg (mt (h _ (by omega)).mp (not_not.mpr he)),if_pos he,add_zero,peel_even he,ih]
    rw [if_pos ((h _ (by omega)).mpr he),if_neg he,peel_odd he,pow_succ,
      mul_add, mul_one, mul_left_comm (2^k) 3, ih]
    ring

lemma affine (k x : ℕ) :
    2^k * T^[k] x = 3^(code k x).card * x + payload k (code k x) := by
  rw [code_card]
  exact payload_eq _ (fun i hi ↦ by simp [code,hi])

lemma small {k x a : ℕ} (h : x ≤ 2^k * a) : T^[k] x ≤ 3^(odds k x) * a := by
  induction k generalizing x a with
  | zero => simpa using h
  | succ k ih =>
    rw [pow_succ',mul_assoc] at h
    rw [Function.iterate_succ_apply,odds_succ]
    by_cases he : Even x
    · rw [if_pos he,add_zero]
      apply ih
      have := peel_even he
      omega
    rw [if_neg he,pow_succ,mul_assoc]
    apply ih
    rw [mul_left_comm _ 3]
    have := peel_odd he
    rw [Nat.even_iff] at he
    omega

lemma mod_inj {a b m : ℕ} (ha : a ∈ Icc 1 m) (hb : b ∈ Icc 1 m)
    (hab : a ≡ b [MOD m]) : a = b := by
  rw [mem_Icc] at ha hb
  exact le_antisymm (hab.le_of_lt_add (by omega)) (hab.symm.le_of_lt_add (by omega))

lemma code_inj (k : ℕ) : Set.InjOn (code k) ↑(Icc 1 (2^k)) := by
  intro x hx y hy eq
  have hx' := affine k x
  rw [eq] at hx'
  apply mod_inj hx hy
  apply Nat.ModEq.cancel_left_of_coprime (Nat.Coprime.pow k (code k y).card (by decide : Nat.Coprime 2 3))
  apply Nat.ModEq.add_right_cancel' (payload k (code k y))
  rw [←hx',←affine]
  simp [Nat.ModEq]

theorem word_image (k : ℕ) : (Icc 1 (2^k)).image (code k) = words k := by
  refine eq_of_subset_of_card_le (image_subset_iff.mpr fun i _ ↦ code_mem _ _) ?_
  rw [card_image_iff.mpr (code_inj _)]
  simp [words,Nat.card_Icc]

lemma origin {k : ℕ} {w : Finset ℕ} (hw : w ∈ words k) :
    ∃ x ∈ Icc 1 (2^k), code k x = w := by
  rw [← word_image] at hw
  exact mem_image.mp hw

lemma residue_code {k x : ℕ} (hx : x ∈ Icc 1 (2^k)) :
    residue k (code k x) = T^[k] x := by
  rw [mem_Icc] at hx
  have ht : T^[k] x ∈ Icc 1 (3^(code k x).card) := by
    rw [mem_Icc,code_card]
    exact ⟨orbit_pos hx.1 k,by simpa using small (k:=k) (x:=x) (a:=1) (by simpa using hx.2)⟩
  have he : 2^k * T^[k] x ≡ payload k (code k x) [MOD 3^(code k x).card] := by
    rw [affine]
    simp [Nat.ModEq,Nat.add_mod]
  unfold residue
  rw [sum_eq_single_of_mem _ ht, if_pos he]
  intro b hb hne
  refine if_neg (fun h ↦ hne (mod_inj hb ht ?_))
  exact Nat.ModEq.cancel_left_of_coprime
    (Nat.Coprime.pow _ _ (by decide : Nat.Coprime 3 2)) (h.trans he.symm)

theorem lift_bounds {k : ℕ} {w : Finset ℕ} (hw : w ∈ words k) :
    1 ≤ residue k w ∧ residue k w ≤ 3^w.card ∧
    payload k w < 2^k * residue k w ∧ 2^k * residue k w ≡ payload k w [MOD 3^w.card] := by
  obtain ⟨x,hx,rfl⟩ := origin hw
  rw [residue_code hx, affine]
  obtain ⟨hx,hx'⟩ := mem_Icc.mp hx
  refine ⟨orbit_pos hx _,?_,Nat.lt_add_of_pos_left (by positivity),?_⟩
  · rw [code_card]
    simpa using small (k:=k) (x:=x) (a:=1) (by simpa using hx')
  simp [Nat.ModEq,Nat.add_mod]

end CollatzLattice
