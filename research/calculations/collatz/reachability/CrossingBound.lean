import Counting
import UnitBarrier

/-! Ballot words, crossing levels and a second moment estimate on endpoint multiplicities. -/

section Ballot

/-
# Ballot paths and a square-root loss for high-gain residues

At least a quarter of the length 4b words with 3b odd letters satisfy
a strict ballot condition at every nonempty prefix. A parity-dependent
bound controls their affine corrections uniformly, leaving at most
four selected words per residue.
-/

open Finset
open scoped Classical
namespace CollatzVisits
noncomputable section

/-- A walk with odd increments +1 and even increments −2 stays strictly
positive after the start. -/
def leads (t n : ℕ) := ∀ j : ℕ, 0 < j → j ≤ t → 2*j < 3*odds j n

def leadCount (t q : ℕ) :=
  (range (2^t)).filter (fun n ↦ leads t n ∧ odds t n=q)

lemma leads_prefix {t n : ℕ} (h : leads (t+1) n) : leads t n :=
  fun j hj ht ↦ h j hj (by omega)

lemma leads_extend (t n : ℕ) :
    leads (t+1) n ↔ leads t n ∧ 2*(t+1) < 3*odds (t+1) n := by
  refine ⟨fun h ↦ ⟨leads_prefix h,h _ (by omega) le_rfl⟩,?_⟩
  rintro ⟨h,h'⟩ j hj ht
  rcases eq_or_lt_of_le ht with rfl|hlt
  · exact h'
  exact h j hj (by omega)

lemma leads_lift (t n : ℕ) : leads t (2^t+n) ↔ leads t n := by
  have he (j : ℕ) (hj : j ≤ t) : odds j (2^t+n) = odds j n := by
    rw [← Nat.add_sub_of_le hj, pow_add]
    exact (lift_block _ _ _).1
  constructor
  · intro h j hj ht
    rw [← he j ht]
    exact h j hj ht
  intro h j hj ht
  rw [he j ht]
  exact h j hj ht

lemma leads_pair (t q n : ℕ) (hq : 2*(t+1)<3*(q+1)) :
    (if leads (t+1) n ∧ odds (t+1) n=q+1 then 1 else 0) +
    (if leads (t+1) (2^t+n) ∧ odds (t+1) (2^t+n)=q+1 then 1 else 0) =
    (if leads t n ∧ odds t n=q then 1 else 0) +
    (if leads t n ∧ odds t n=q+1 then 1 else 0) := by
  obtain ⟨he,hf⟩ := lift_block t 1 n
  simp only [mul_one] at he hf
  have hflip : Even (T^[t] (2^t+n)) ↔ ¬Even (T^[t] n) := by
    rw [hf, Nat.even_iff, Nat.even_iff]
    have hh : Odd (3^(odds t n)) := Odd.pow (by decide)
    rw [Nat.odd_iff] at hh
    omega
  simp only [leads_extend t, leads_lift, odds_last, he, hflip]
  by_cases hp : leads t n
  · by_cases hh : Even (T^[t] n)
    · simp only [hp,hh,not_true,if_true,if_false, true_and,add_zero]
      split_ifs <;> omega
    simp only [hp,hh,not_false_eq_true,if_true,if_false,true_and,add_zero]
    split_ifs <;> omega
  simp [hp]

lemma lead_recurrence (t q : ℕ) (hq : 2*(t+1)<3*(q+1)) :
    (leadCount (t+1) (q+1)).card = (leadCount t q).card + (leadCount t (q+1)).card := by
  have hs (j r : ℕ) : (leadCount j r).card =
      ∑ n ∈ range (2^j), if leads j n ∧ odds j n=r then 1 else 0 := by simp [leadCount]
  rw [hs,hs,hs]
  rw [pow_succ, mul_two, sum_range_add, ← sum_add_distrib, ← sum_add_distrib]
  exact sum_congr rfl (fun n _ ↦ leads_pair t q n hq)

lemma ballot_bound (t q : ℕ) :
    3*q*t.choose q ≤ t*(2*t.choose q + (leadCount t q).card) := by
  induction t generalizing q with
  | zero => cases q <;> simp
  | succ t ih =>
    by_cases hq : 2*(t+1)<3*q
    · cases q with
      | zero => omega
      | succ q =>
        rw [lead_recurrence t q hq, Nat.choose_succ_succ]
        have hc : (q+1)*(t.choose q + t.choose (q+1)) = (t+1)*t.choose q := by
          rw [← Nat.choose_succ_succ,mul_comm,← Nat.add_one_mul_choose_eq]
        have h₁ : 3*t.choose q ≤
            2*(t.choose q + t.choose (q+1)) + ((leadCount t q).card + (leadCount t (q+1)).card) := by
          by_cases ht : t=0
          · subst t
            cases q with
            | zero =>
              have hz (n : ℕ) : leads 0 n := fun j hj hu ↦ by omega
              simp [leadCount,hz]
            | succ q => simp
          apply Nat.le_of_mul_le_mul_left _ (Nat.pos_of_ne_zero ht)
          linarith [ih q,ih (q+1)]
        rw [mul_assoc 3,hc,mul_left_comm 3]
        exact Nat.mul_le_mul_left _ h₁
    have hh := Nat.mul_le_mul_right ((t+1).choose q) (le_of_not_gt hq)
    linarith [Nat.zero_le ((t+1)*(leadCount (t+1) q).card)]

lemma quarter_leads {b : ℕ} (hb : 0 < b) :
    (4*b).choose (3*b) ≤ 4*(leadCount (4*b) (3*b)).card := by
  apply Nat.le_of_mul_le_mul_left _ hb
  linarith [ballot_bound (4*b) (3*b)]

lemma extend_even_error {t n : ℕ} (h : Even (T^[t] n)) :
    liftError (t+1) n = liftError t n := by
  apply Nat.add_right_cancel (m:=3^(odds (t+1) n)*n)
  rw [lift_error_id,odds_last,if_pos h,add_zero,lift_error_id,
    Function.iterate_succ_apply',pow_succ,mul_assoc,peel_even h]

lemma extend_odd_error {t n : ℕ} (h : ¬Even (T^[t] n)) :
    liftError (t+1) n = 3*liftError t n + 2^t := by
  apply Nat.add_right_cancel (m:=3^(odds (t+1) n)*n)
  rw [lift_error_id,odds_last,if_neg h,Function.iterate_succ_apply',pow_succ 2,
    mul_assoc,peel_odd h,pow_succ 3]
  calc
    _ = 3*(2^t*T^[t] n) + 2^t := by ring
    _ = _ := by rw [← lift_error_id]; ring

def margin (q : ℕ) : ℕ := if Even q then 7*8^(q/2) else 20*8^(q/2)

lemma margin_pos (q : ℕ) : 0 < margin q := by
  unfold margin
  split <;> positivity

lemma margin_step {q t : ℕ} (h : 2*t < 3*q) :
    margin (q+1) + 2*2^t ≤ 3*margin q := by
  have hp (r : ℕ) : 2^(3*r) = 8^r := by rw [pow_mul];rfl
  by_cases he : Even q
  · have he' : ¬Even (q+1) := by rw [Nat.even_iff] at he ⊢;omega
    rw [margin,margin,if_neg he',if_pos he]
    rw [Nat.even_iff] at he
    rw [show (q+1)/2=q/2 by omega]
    have hh := Nat.pow_le_pow_right (by decide : 0<2) (by omega : t+1 ≤ 3*(q/2))
    rw [pow_succ',hp] at hh
    omega
  have he' : Even (q+1) := by rw [Nat.even_iff] at he ⊢;omega
  rw [margin,margin,if_pos he',if_neg he]
  rw [Nat.even_iff] at he
  rw [show (q+1)/2=q/2+1 by omega,pow_succ]
  have hh := Nat.pow_le_pow_right (by decide : 0<2) (by omega : t ≤ 3*(q/2)+1)
  rw [pow_succ,hp] at hh
  omega

lemma lead_invariant {n t : ℕ} (hl : leads t n) :
    2*liftError t n + margin (odds t n) ≤ 8*3^(odds t n) := by
  induction t with
  | zero => simp [margin,liftError]
  | succ t ih =>
    have h := ih (leads_prefix hl)
    rw [odds_last]
    by_cases he : Even (T^[t] n)
    · rw [if_pos he,add_zero,extend_even_error he];exact h
    rw [if_neg he,extend_odd_error he,pow_succ]
    by_cases ht : t=0
    · subst t
      norm_num [liftError,margin]
    have hh := margin_step (hl t (by omega) (by omega))
    omega

lemma lead_error {n t : ℕ} (hl : leads t n) :
    liftError t n < 4*3^(odds t n) := by
  have := lead_invariant hl
  have := margin_pos (odds t n)
  omega

lemma leads_mod_four {n t : ℕ} (ht : 2 ≤ t) (hl : leads t n) : n % 4 = 3 := by
  have h₁ := hl 1 (by decide) (by omega)
  have h₂ := hl 2 (by decide) ht
  rw [odds_last,odds_zero,Function.iterate_zero_apply] at h₁
  have he : ¬Even n := by
    intro h
    rw [if_pos h] at h₁
    omega
  have ho : ¬Even (T n) := by
    intro h
    rw [odds_last,odds_last,odds_zero,Function.iterate_zero_apply,Function.iterate_one,
      if_neg he,if_pos h] at h₂
    omega
  have := peel_odd he
  rw [Nat.even_iff] at ho
  omega

lemma lead_in_low {t q n : ℕ} (ht : 4 ≤ t) (hn : n ∈ leadCount t q) :
    n ∈ lowError t q := by
  obtain ⟨hi,hl,hq⟩ := mem_filter.mp hn
  have hb : 4 ≤ budget t := ht.trans (Nat.le_mul_of_pos_right _ (by omega))
  have hh := lead_error hl
  rw [hq] at hh
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨hi,hq⟩,hh.trans_le (Nat.mul_le_mul_right _ hb)⟩

/-- The residue modulo 3^q of the endpoint fixes the affine error modulo
3^q. The forced first two odd steps fix that same error modulo 4.
The joint modulus exceeds the entire range of errors for ballot words. -/
lemma lead_inj {t q : ℕ} (ht : 4 ≤ t) :
    Set.InjOn (fun n ↦ T^[t] n % 3^q) ↑(leadCount t q) := by
  intro n hn m hm he
  obtain ⟨hl,hq⟩ := (mem_filter.mp hn).2
  obtain ⟨hl',hq'⟩ := (mem_filter.mp hm).2
  have h2 : 2 ≤ t := by omega
  have hv : n ≡ m [MOD 4] := by
    rw [Nat.ModEq, leads_mod_four h2 hl, leads_mod_four h2 hl']
  have h4 : liftError t n ≡ liftError t m [MOD 4] := by
    apply (hv.mul_left (3^q)).add_right_cancel
    rw [← hq, lift_error_id t n, hq, ← hq', lift_error_id t m]
    exact Nat.ModEq.of_dvd (show 4 ∣ 2^t from Nat.pow_dvd_pow 2 h2)
      (by simp [Nat.ModEq])
  have hy : T^[t] n ≡ T^[t] m [MOD 3^q] := he
  have h3 := (lift_error_congr hq).trans
    ((hy.mul_left (2^t)).trans (lift_error_congr hq').symm)
  have htot := (Nat.modEq_and_modEq_iff_modEq_mul
    ((by decide : Nat.Coprime 4 3).pow_right q)).mp ⟨h4,h3⟩
  have hn' := lead_error hl
  have hm' := lead_error hl'
  rw [hq] at hn'
  rw [hq'] at hm'
  have hh := htot.eq_of_lt_of_lt hn' hm'
  apply pack_inj t q (lead_in_low ht hn) (lead_in_low ht hm)
  exact Prod.ext he (congrArg (· / 3^q) hh)

lemma lead_packing {t q : ℕ} (ht : 4 ≤ t) :
    (leadCount t q).card ≤ (residues t q).card := by
  rw [← card_image_iff.mpr (lead_inj (q:=q) ht)]
  have hsub : leadCount t q ⊆ lowError t q := fun _ hn ↦ lead_in_low ht hn
  exact card_le_card (image_mono _ hsub)

theorem residues_count_ballot {b : ℕ} (hb : 0 < b) :
    (4^(4*b))^2 ≤ 96*b * (3^(3*b)*(residues (4*b) (3*b)).card)^2 := by
  have hh := (quarter_leads hb).trans (Nat.mul_le_mul_left _
    (lead_packing (by omega : 4 ≤ 4*b)))
  apply (weighted_mode_sq hb).trans
  apply (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.mul_le_mul_right (3^(3*b)) hh) 2)).trans
  exact le_of_eq (by ring)

end
end CollatzVisits

end Ballot

section Bands

/-
# Target residues at a prescribed gain

For threshold 2^h, select the narrow range of multipliers at a first
upward crossing. Only the first 18(h+1) steps are needed to obtain
a positive proportion under the tilted measure.
-/

open Finset
open scoped Classical
namespace CollatzVisits
noncomputable section

def band (h t q : ℕ) : Finset ℕ :=
  if 2^(h+t) < 3^q ∧ 2*3^q ≤ 3*2^(h+t) then leadCount t q else ∅

def depth (h : ℕ) := 18*(h+1)

def hitLevels (h : ℕ) := (range (3^(depth h))).filter fun y ↦
  ∃ t ≤ depth h, ∃ q ≤ depth h, ∃ n ∈ band h t q, y ≡ T^[t] n [MOD 3^q]

lemma mem_band {h t q n : ℕ} :
    n ∈ band h t q ↔
      (2^(h+t) < 3^q ∧ 2*3^q ≤ 3*2^(h+t)) ∧
      (n < 2^t ∧ leads t n ∧ odds t n=q) := by
  unfold band
  split <;> rename_i hs <;> simp [hs,leadCount]

lemma mem_hitLevels {h y : ℕ} :
    y ∈ hitLevels h ↔ y < 3^(depth h) ∧
      ∃ t ≤ depth h, ∃ q ≤ depth h, ∃ n ∈ band h t q, y ≡ T^[t] n [MOD 3^q] := by
  rw [hitLevels,mem_filter,mem_range]

end
end CollatzVisits

end Bands

section Crossing

/-
# Crossing mass for tilted ballot words
The three-quarters tilt gives at least one quarter mass to strict
ballot words. Each such word crosses the requested gain by depth h.
-/
open Finset
open scoped Classical
namespace CollatzVisits
noncomputable section

def binMass (t q : ℕ) := t.choose q * 3^q

lemma total_mass (t : ℕ) : ∑ q ∈ range (t+1), binMass t q = 4^t := by
  have h := add_pow (3:ℕ) 1 t
  simp only [one_pow,mul_one,show (3:ℕ)+1=4 by decide] at h
  rw [h]
  exact sum_congr rfl (fun _ _ ↦ mul_comm _ _)

lemma first_moment (t : ℕ) :
    4 * ∑ q ∈ range (t+1), q * binMass t q = 3*t*4^t := by
  cases t with
  | zero => simp
  | succ t =>
    rw [sum_range_succ',zero_mul,add_zero]
    have he (q : ℕ) : (q+1)*binMass (t+1) (q+1) = 3*(t+1)*binMass t q := by
      rw [binMass, ← mul_assoc, mul_comm (q+1), ← Nat.add_one_mul_choose_eq,
        pow_succ,binMass];ring
    simp_rw [he]
    rw [← mul_sum,total_mass,pow_succ];ring

lemma ballot_mass {t : ℕ} (ht : 0 < t) :
    4^t ≤ 4 * ∑ q ∈ range (t+1), (leadCount t q).card * 3^q := by
  have hh (q : ℕ) : 3*(q * binMass t q) ≤
      2*t*binMass t q + t*((leadCount t q).card*3^q) := by
    have := Nat.mul_le_mul_right (3^q) (ballot_bound t q)
    unfold binMass
    linarith
  have hs := sum_le_sum (s:=range (t+1)) (fun q _ ↦ hh q)
  rw [← mul_sum,sum_add_distrib,← mul_sum,← mul_sum,total_mass] at hs
  apply Nat.le_of_mul_le_mul_left _ ht
  linarith [first_moment t]

def won (h t q : ℕ) := if 2^(h+t)<3^q then (leadCount t q).card * 3^q else 0

lemma won_zero (h t : ℕ) : won h t 0 = 0 := by
  unfold won
  have hh : 1 ≤ (2:ℕ)^(h+t) := Nat.succ_le_of_lt (by positivity)
  rw [pow_zero, if_neg (by omega)]

lemma crossed {h q n : ℕ} (hn : n ∈ leadCount (depth h) q) :
    2^(h+depth h)<3^q := by
  obtain ⟨hl,ho⟩ := (mem_filter.mp hn).2
  have he := hl (depth h) (by unfold depth;omega) le_rfl
  rw [ho] at he
  unfold depth at he ⊢
  calc
    _ ≤ 2^(19*(h+1)) := Nat.pow_le_pow_right (by decide) (by omega)
    _ < 3^(12*(h+1)) := by
      rw [pow_mul,pow_mul]
      exact Nat.pow_lt_pow_left (by decide) (by omega)
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)

lemma won_final (h : ℕ) :
    4^(depth h) ≤ 4 * ∑ q ∈ range (depth h+1), won h (depth h) q := by
  apply (ballot_mass (show 0 < depth h by unfold depth;omega)).trans
  apply Nat.mul_le_mul_left
  apply sum_le_sum
  intro q _
  unfold won
  split
  · exact le_rfl
  next he =>
    have hn : leadCount (depth h) q = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun _ ha ↦ he (crossed ha)
    simp [hn]

lemma won_step (h t q : ℕ) :
    won h (t+1) (q+1) ≤ 3*won h t q + won h t (q+1) +
      (band h (t+1) (q+1)).card*3^(q+1) := by
  by_cases hw : 2^(h+(t+1)) < 3^(q+1)
  · rw [won,if_pos hw]
    by_cases he : 2*3^(q+1) ≤ 3*2^(h+(t+1))
    · rw [band,if_pos ⟨hw,he⟩];omega
    have hg : 2^(h+t) < 3^q := by
      rw [← add_assoc,pow_succ,pow_succ] at he
      omega
    have hg' : 2^(h+t) < 3^(q+1) := hg.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
    by_cases hp : 2*(t+1)<3*(q+1)
    · rw [won,if_pos hg,won,if_pos hg',lead_recurrence t q hp,pow_succ 3]
      exact (le_of_eq (by ring : _ = 3*((leadCount t q).card * 3^q) +
        (leadCount t (q+1)).card * (3^q*3))).trans (Nat.le_add_right _ _)
    have hem : leadCount (t+1) (q+1) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro n hn
      obtain ⟨hl,hq⟩ := (mem_filter.mp hn).2
      apply hp
      rw [← hq]
      exact hl (t+1) (by omega) le_rfl
    rw [hem,card_empty,zero_mul];exact Nat.zero_le _
  rw [won,if_neg hw]
  exact Nat.zero_le _

def active (h d t : ℕ) := ∑ q ∈ range (d+1), won h t q

def crossingMass (h d t : ℕ) :=
  ∑ q ∈ range (d+1), (band h t q).card * 3^q

lemma active_step (h d t : ℕ) :
    active h d (t+1) ≤ 4*active h d t + crossingMass h d (t+1) := by
  have hh := sum_le_sum (s:=range d) (fun q _ ↦ won_step h t q)
  rw [sum_add_distrib,sum_add_distrib,← mul_sum] at hh
  have h₁ : (∑ q ∈ range d, won h t q) ≤ active h d t := by
    rw [active,sum_range_succ]
    exact Nat.le_add_right _ _
  have h₂ : (∑ q ∈ range d, won h t (q+1)) = active h d t := by
    rw [active,sum_range_succ',won_zero,add_zero]
  rw [active,sum_range_succ',won_zero,add_zero]
  rw [crossingMass,sum_range_succ']
  omega

lemma active_unroll (h d t : ℕ) :
    active h d t ≤ ∑ u ∈ range (t+1), crossingMass h d u * 4^(t-u) := by
  induction t with
  | zero =>
    have hz : active h d 0 = 0 := by
      apply sum_eq_zero
      intro q _
      by_cases hq : q=0
      · rw [hq, won_zero]
      have hs : leadCount 0 q = ∅ := by simp [leadCount,Ne.symm hq]
      simp [won,hs]
    rw [hz]
    exact Nat.zero_le _
  | succ t ih =>
    apply (active_step h d t).trans
    rw [sum_range_succ, Nat.sub_self, pow_zero,mul_one]
    apply Nat.add_le_add_right
    apply (Nat.mul_le_mul_left _ ih).trans
    rw [mul_sum]
    apply sum_le_sum
    intro u hu
    have he : t.succ-u=t-u+1 := by have := mem_range.mp hu;omega
    rw [he,pow_succ]
    exact le_of_eq (by ring)

def slot (h q : ℕ) := Nat.log 2 (3^q) - h

def window (h q : ℕ) :=
  if slot h q ≤ depth h then band h (slot h q) q else ∅

lemma slot_eq {h t q n : ℕ} (hn : n ∈ band h t q) : t = slot h q := by
  obtain ⟨ha,hb⟩ := (mem_band.mp hn).1
  have he : 3^q < 2^(h+t+1) := by
    rw [pow_succ]
    have : 0 < 2^(h+t) := by positivity
    omega
  rw [slot,Nat.log_eq_of_pow_le_of_lt_pow ha.le he]
  omega

lemma mem_window {h q n : ℕ} :
    n ∈ window h q ↔ slot h q ≤ depth h ∧ n ∈ band h (slot h q) q := by
  unfold window
  split <;> rename_i hh <;> simp [hh]

lemma collapse (h q : ℕ) :
    ∑ t ∈ range (depth h+1), (band h t q).card * 3^q * 4^(depth h-t) =
      (window h q).card * 3^q * 4^(depth h-slot h q) := by
  have zero (t) (ht : t ≠ slot h q) : band h t q = ∅ :=
    eq_empty_iff_forall_notMem.mpr fun _ hn ↦ ht (slot_eq hn)
  by_cases ht : slot h q ≤ depth h
  · rw [window,if_pos ht,sum_eq_single_of_mem (slot h q) (mem_range.mpr (by omega))]
    intro t _ hn
    rw [zero t hn,card_empty,zero_mul,zero_mul]
  rw [window,if_neg ht,card_empty,zero_mul,zero_mul]
  apply sum_eq_zero
  intro t ha
  have := mem_range.mp ha
  rw [zero t (by omega),card_empty,zero_mul,zero_mul]

lemma window_mass (h : ℕ) : 4^(depth h) ≤
    4 * ∑ q ∈ range (depth h+1), (window h q).card * 3^q * 4^(depth h-slot h q) := by
  apply (won_final h).trans
  apply Nat.mul_le_mul_left
  apply (active_unroll h (depth h) (depth h)).trans
  simp only [crossingMass,sum_mul]
  rw [sum_comm]
  exact le_of_eq (sum_congr rfl (fun q _ ↦ collapse h q))

lemma window_item {h q : ℕ} (hq : q ≤ depth h) :
    4 * ((window h q).card * 3^q * 4^(depth h-slot h q)) * 3^(depth h) ≤
      9 * 4^h * ((window h q).card * 3^(depth h-q)) * 4^(depth h) := by
  rcases eq_empty_or_nonempty (window h q) with he|⟨n,hn⟩
  · simp [he]
  obtain ⟨ht,hn⟩ := mem_window.mp hn
  have hh := (mem_band.mp hn).1.2
  let w := (window h q).card * 3^(depth h-q)
  calc
    _ = (2*3^q)^2 * (w * 4^(depth h-slot h q)) := by
      unfold w
      conv_lhs => rhs; rw [← Nat.add_sub_of_le hq,pow_add]
      ring
    _ ≤ (3*2^(h+slot h q))^2 * (w * 4^(depth h-slot h q)) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hh _)
    _ = 9 * 4^h * w * (4^(slot h q)*4^(depth h-slot h q)) := by
      rw [mul_pow,← pow_mul,mul_comm (h+slot h q),pow_mul]
      norm_num
      rw [pow_add]
      ring
    _ = _ := by rw [← pow_add,Nat.add_sub_of_le ht]

/-- Count endpoint classes with multiplicity over all crossing levels. -/
theorem incidence_lower (h : ℕ) : 3^(depth h) ≤
    9 * 4^h * ∑ q ∈ range (depth h+1), (window h q).card * 3^(depth h-q) := by
  apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < 4^(depth h))
  rw [mul_comm (3^_)]
  apply (Nat.mul_le_mul_right _ (window_mass h)).trans
  rw [mul_sum, sum_mul, mul_sum, sum_mul]
  exact sum_le_sum fun q hq ↦ window_item (Nat.le_of_lt_succ (mem_range.mp hq))

end
end CollatzVisits

end Crossing

section LiftCap

/-
# Bounding the number of ballot paths over one target residue

Given an endpoint modulo 3^r and a word with q≥r odd letters, put
k = floor((q−r)/3). Its first 3k positions include at least 2k odd
letters. Encode the source by its first 3k binary digits and the quotient
of its affine correction by 3^r·2^(3k).
-/

open Finset
open scoped Classical
namespace CollatzVisits
noncomputable section

def fiber (t q r z : ℕ) := (leadCount t q).filter (fun n ↦ T^[t] n ≡ z [MOD 3^r])
def leadBits (k : ℕ) := (range (2^(3*k))).filter (fun n ↦ 2*k ≤ odds (3*k) n)

lemma double_mass (t a b : ℕ) (ha : Odd a) :
    level t a b (fun n ↦ 2^(odds t n)) = 3^t := by
  induction t generalizing a b with
  | zero => simp [level]
  | succ t ih =>
    rw [show 3^(t+1) = 3^t + 2*3^t by ring]
    refine level_split ha _ (fun n ↦ 2^(odds t n)) (fun n ↦ 2*2^(odds t n)) ?_ ?_ ih ?_
    · intro n h;rw [odds_succ,if_pos h,add_zero]
    · intro n h;rw [odds_succ,if_neg h,pow_succ']
    intro u v hu
    rw [← ih u v hu,level,level,mul_sum]

lemma lead_bits_mass (k : ℕ) : (leadBits k).card*4^k ≤ 27^k := by
  calc
    _ = ∑ _n ∈ leadBits k, 2^(2*k) := by rw [sum_const,smul_eq_mul,pow_mul];rfl
    _ ≤ ∑ n ∈ leadBits k, 2^(odds (3*k) n) :=
      sum_le_sum fun _ hn ↦ Nat.pow_le_pow_right (by decide) (mem_filter.mp hn).2
    _ ≤ ∑ n ∈ range (2^(3*k)), 2^(odds (3*k) n) := sum_le_sum_of_subset (filter_subset _ _)
    _ = _ := by simpa [level,pow_mul] using double_mass (3*k) 1 0 (by decide)

lemma lead_bits_mem {t n k : ℕ} (hl : leads t n) (ht : 3*k ≤ t) :
    n % 2^(3*k) ∈ leadBits k := by
  refine mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ (by positivity)),?_⟩
  have h := (lift_block (3*k) (n / 2^(3*k)) (n % 2^(3*k))).1
  rw [add_comm,Nat.mod_add_div] at h
  rw [← h]
  by_cases hk : 3*k=0
  · omega
  have he := hl _ (Nat.pos_of_ne_zero hk) ht
  omega

lemma fiber_inj {t q r z j : ℕ} (hr : r ≤ q) (ht : j ≤ t) :
    Set.InjOn (fun n ↦ (n%2^j,liftError t n/(3^r*2^j))) ↑(fiber t q r z) := by
  intro a ha b hb hab
  obtain ⟨ha,ea⟩ := mem_filter.mp ha
  obtain ⟨hb,eb⟩ := mem_filter.mp hb
  obtain ⟨ha,_,hqa⟩ := mem_filter.mp ha
  obtain ⟨hb,_,hqb⟩ := mem_filter.mp hb
  have ha' := lift_error_id t a
  have hb' := lift_error_id t b
  rw [hqa] at ha'
  rw [hqb] at hb'
  have hc : a ≡ b [MOD 2^j] := congrArg Prod.fst hab
  have hd : liftError t a / (3^r*2^j) = liftError t b / (3^r*2^j) := congrArg Prod.snd hab
  have h2 : liftError t a ≡ liftError t b [MOD 2^j] := by
    apply (hc.mul_left (3^q)).add_right_cancel
    rw [ha',hb']
    exact Nat.ModEq.of_dvd (Nat.pow_dvd_pow 2 ht) (by simp [Nat.ModEq])
  have h3 : liftError t a ≡ liftError t b [MOD 3^r] :=
    ((lift_error_congr hqa).of_dvd (Nat.pow_dvd_pow 3 hr)).trans
      (((ea.trans eb.symm).mul_left (2^t)).trans
        ((lift_error_congr hqb).of_dvd (Nat.pow_dvd_pow 3 hr)).symm)
  have hm : liftError t a % (3^r*2^j) = liftError t b % (3^r*2^j) :=
    (Nat.modEq_and_modEq_iff_modEq_mul (Nat.Coprime.pow r j (by decide : Nat.Coprime 3 2))).mp
      ⟨h3,h2⟩
  have he : liftError t a = liftError t b := by
    rw [← Nat.mod_add_div (liftError t a) (3^r*2^j),hm,hd,Nat.mod_add_div]
  have hh : 3^q*a ≡ 3^q*b [MOD 2^t] := by
    apply Nat.ModEq.add_left_cancel' (liftError t b)
    rw [← he,ha',he,hb']
    simp [Nat.ModEq]
  have he' : a % 2^t = b % 2^t :=
    Nat.ModEq.cancel_left_of_coprime (Nat.Coprime.pow t q (by decide : Nat.Coprime 2 3)) hh
  rw [Nat.mod_eq_of_lt (mem_range.mp ha),Nat.mod_eq_of_lt (mem_range.mp hb)] at he'
  exact he'

theorem fiber_bound {r q : ℕ} (hr : r ≤ q) (t z : ℕ) :
    (fiber t q r z).card * 32^((q-r)/3) ≤ 5*3^(q-r)*27^((q-r)/3) := by
  let k := (q-r)/3
  let j := 3*k
  let B := 4*3^(q-r) / 2^j+1
  have hj : j ≤ q-r := by unfold j k;omega
  have he : 2^j ≤ 3^(q-r) :=
    (Nat.pow_le_pow_left (by decide : 2 ≤ 3) j).trans (Nat.pow_le_pow_right (by decide) hj)
  have hB : B * 2^j ≤ 5*3^(q-r) := by
    unfold B
    rw [Nat.succ_mul]
    have hh := Nat.div_mul_le_self (4*3^(q-r)) (2^j)
    omega
  by_cases hne : (fiber t q r z).Nonempty
  · obtain ⟨n,hn⟩ := hne
    have hq := (mem_filter.mp (mem_filter.mp hn).1).2.2
    have ht : j ≤ t := by have := odds_le t n;omega
    have hu : (fiber t q r z).image (fun n ↦ (n%2^j,liftError t n/(3^r*2^j))) ⊆
        leadBits k ×ˢ range B := by
      intro x hx
      obtain ⟨m,hm,rfl⟩ := mem_image.mp hx
      obtain ⟨hl,hq'⟩ := (mem_filter.mp (mem_filter.mp hm).1).2
      refine mem_product.mpr ⟨lead_bits_mem hl ht,mem_range.mpr (Nat.lt_succ_of_le ?_)⟩
      apply (Nat.le_div_iff_mul_le (by positivity : 0<2^j)).mpr
      apply Nat.le_of_mul_le_mul_right _ (by positivity : 0<3^r)
      rw [mul_assoc, mul_comm (2^j),mul_assoc 4,← pow_add,Nat.sub_add_cancel hr]
      apply (Nat.div_mul_le_self _ _).trans
      rw [← hq']
      exact (lead_error hl).le
    have hp := card_le_card hu
    rw [card_image_iff.mpr (fiber_inj hr ht),card_product,card_range] at hp
    have hi : 32^k = 4^k*2^j := by
      unfold j
      rw [pow_mul,← mul_pow]
      rfl
    change (fiber t q r z).card * 32^k ≤ 5*3^(q-r)*27^k
    calc
      _ ≤ ((leadBits k).card*B)*32^k := Nat.mul_le_mul_right _ hp
      _ = (B*2^j)*((leadBits k).card*4^k) := by rw [hi];ring
      _ ≤ _ := Nat.mul_le_mul hB (lead_bits_mass k)
  rw [not_nonempty_iff_eq_empty.mp hne,card_empty,zero_mul]
  exact Nat.zero_le _

end
end CollatzVisits

end LiftCap

section Rows

/-
# Pairwise incidence between crossing levels

Averaging over residues modulo 3^depth, two different levels have an
intersection bounded by the mass of the lower level times a geometric
factor in their separation. This will control the full second moment.
-/

open Finset
open scoped Classical
namespace CollatzVisits
noncomputable section

def tally (s : Finset ℕ) (q t y : ℕ) :=
  (s.filter (fun n ↦ y ≡ T^[t] n [MOD 3^q])).card

def rows (h q y : ℕ) := tally (window h q) q (slot h q) y

theorem residue_sum {d q : ℕ} (hq : q ≤ d) (z : ℕ) :
    (∑ y ∈ range (3^d), if y ≡ z [MOD 3^q] then 1 else 0 : ℕ) = 3^(d-q) := by
  rw [← Nat.sub_add_cancel hq,pow_add,Nat.add_sub_cancel]
  generalize 3^(d-q) = b
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Nat.succ_mul,sum_range_add,ih]
    have he : (∑ y ∈ range (3^q), if b * 3^q + y ≡ z [MOD 3^q] then 1 else 0 : ℕ) = 1 := by
      rw [sum_eq_single_of_mem (z%3^q) (mem_range.mpr (Nat.mod_lt _ (by positivity)))]
      · simp [Nat.ModEq,Nat.add_mod]
      intro y hy hne
      rw [if_neg]
      simpa only [Nat.ModEq,Nat.add_mod,Nat.mul_mod_left,Nat.mod_eq_of_lt (mem_range.mp hy),
        zero_add] using hne
    rw [he]

lemma tally_ite (s : Finset ℕ) (q t y : ℕ) :
    tally s q t y = ∑ n ∈ s, if y ≡ T^[t] n [MOD 3^q] then 1 else 0 := by
  simp [tally]

lemma tally_sum {d q : ℕ} (hq : q ≤ d) (s : Finset ℕ) (t : ℕ) :
    (∑ y ∈ range (3^d), tally s q t y) = s.card * 3^(d-q) := by
  simp only [tally_ite]
  rw [sum_comm]
  simp only [residue_sum hq, sum_const,smul_eq_mul]

lemma rows_sum {h q : ℕ} (hq : q ≤ depth h) :
    ∑ y ∈ range (3^depth h), rows h q y = (window h q).card * 3^(depth h-q) :=
  tally_sum hq _ _

lemma partial_rows {h q r : ℕ} (hr : r ≤ q) (hq : q ≤ depth h) (z : ℕ) :
    (∑ y ∈ range (3^depth h), if y ≡ z [MOD 3^r] then rows h q y else 0) =
    ((window h q).filter fun n ↦ T^[slot h q] n ≡ z [MOD 3^r]).card * 3^(depth h-q) := by
  rw [← tally_sum hq _ (slot h q)]
  apply sum_congr rfl
  intro y _
  unfold rows tally
  split
  · rename_i he
    congr 1
    ext n
    simp only [mem_filter,and_assoc]
    exact ⟨fun h ↦ ⟨h.1, (h.2.of_dvd (Nat.pow_dvd_pow 3 hr)).symm.trans he,h.2⟩,
      fun h ↦ ⟨h.1,h.2.2⟩⟩
  rename_i he
  symm
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro n hn
  obtain ⟨hn,hy⟩ := mem_filter.mp hn
  exact he ((hy.of_dvd (Nat.pow_dvd_pow 3 hr)).trans (mem_filter.mp hn).2)

lemma overlap_nat {h q r : ℕ} (hr : r ≤ q) (hq : q ≤ depth h) (z : ℕ) :
    (∑ y ∈ range (3^depth h), if y ≡ z [MOD 3^r] then rows h q y else 0) * 32^((q-r)/3) ≤
      3^(depth h-r) * (5*27^((q-r)/3)) := by
  rw [partial_rows hr hq]
  have hs : ((window h q).filter fun n ↦ T^[slot h q] n ≡ z [MOD 3^r]) ⊆
      fiber (slot h q) q r z := by
    intro n hn
    obtain ⟨hn,hz⟩ := mem_filter.mp hn
    obtain ⟨hn,hlead⟩ := (mem_band.mp (mem_window.mp hn).2).2
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr hn,hlead⟩,hz⟩
  have hu := (Nat.mul_le_mul_right _ (card_le_card hs)).trans (fiber_bound hr (slot h q) z)
  rw [mul_right_comm, show depth h-r = q-r+(depth h-q) by omega,pow_add]
  apply (Nat.mul_le_mul_right _ hu).trans
  exact le_of_eq (by ring)

lemma pair_incidence_nat {h q r : ℕ} (hr : r ≤ q) (hq : q ≤ depth h) :
    (∑ y ∈ range (3^depth h), rows h r y * rows h q y) * 32^((q-r)/3) ≤
      (∑ y ∈ range (3^depth h), rows h r y) * (5*27^((q-r)/3)) := by
  rw [rows_sum (hr.trans hq)]
  conv_lhs =>
    lhs
    arg 2
    ext y
    rw [rows, tally_ite, sum_mul]
  rw [sum_comm,sum_mul,mul_assoc]
  conv_rhs => rw [← smul_eq_mul,← sum_const]
  apply sum_le_sum
  intro n _
  simp only [ite_mul,one_mul,zero_mul]
  exact overlap_nat hr hq _

def pair (h r q : ℕ) : ℚ := ∑ y ∈ range (3^depth h), (rows h r y : ℚ) * rows h q y

def total (h r : ℕ) : ℚ := ∑ y ∈ range (3^depth h), (rows h r y : ℚ)

theorem pair_bound {h q r : ℕ} (hr : r ≤ q) (hq : q ≤ depth h) :
    pair h r q ≤ total h r * (5 * (27/32:ℚ)^((q-r)/3)) := by
  rw [div_pow,← mul_div_assoc,← mul_div_assoc,le_div_iff₀ (by positivity)]
  unfold pair total
  exact_mod_cast pair_incidence_nat hr hq

end
end CollatzVisits

end Rows

section Hit

/-
# A constant-factor lower bound on the proportion of attained endpoints

The geometric overlap estimate gives an absolute constant times the first
moment as an upper bound on the second moment. Cauchy–Schwarz then
recovers a positive proportion of all incidences as distinct endpoints.
-/

open Finset
open scoped Classical
namespace CollatzVisits
noncomputable section

def potential (j : ℕ) : ℚ := ((96:ℚ)-5*((j%3:ℕ):ℚ)) * (27/32:ℚ)^(j/3)

def coeff (r q : ℕ) : ℚ := if r ≤ q then 5*(27/32:ℚ)^((q-r)/3) else 0

lemma potential_step (j : ℕ) : potential j - potential (j+1) = 5*(27/32:ℚ)^(j/3) := by
  have hj : j%3=0 ∨ j%3=1 ∨ j%3=2 := by omega
  unfold potential
  rcases hj with hj|hj|hj
  · rw [hj,show (j+1)%3=1 by omega, show (j+1)/3=j/3 by omega]
    push_cast
    ring
  · rw [hj,show (j+1)%3=2 by omega, show (j+1)/3=j/3 by omega]
    push_cast
    ring
  rw [hj,show (j+1)%3=0 by omega,show (j+1)/3=j/3+1 by omega,pow_succ]
  push_cast
  ring

lemma potential_nonneg (j : ℕ) : 0 ≤ potential j := by
  have hh : ((j%3:ℕ):ℚ) ≤ 2 := by exact_mod_cast (show j%3 ≤ 2 by omega)
  exact mul_nonneg (by linarith : (0:ℚ) ≤ 96 - 5*(j%3:ℕ)) (by positivity)

lemma coeff_sum (r N : ℕ) : (∑ q ∈ range N, coeff r q) ≤ 96 := by
  have he (q : ℕ) : coeff r q = potential (q-r) - potential (q+1-r) := by
    unfold coeff
    split
    · rw [show q+1-r=q-r+1 by omega,potential_step]
    rw [show q-r=0 by omega,show q+1-r=0 by omega,sub_self]
  simp_rw [he]
  rw [sum_range_sub' (fun i ↦ potential (i-r))]
  rw [Nat.zero_sub, show potential 0 = 96 by norm_num [potential]]
  exact sub_le_self _ (potential_nonneg _)

lemma coeff_nonneg (r q : ℕ) : 0 ≤ coeff r q := by unfold coeff;split <;> positivity

lemma total_nonneg (h r : ℕ) : 0 ≤ total h r := by unfold total;positivity

theorem pair_compare {h r q : ℕ} (hr : r ≤ depth h) (hq : q ≤ depth h) :
    pair h r q ≤ total h r * coeff r q + total h q * coeff q r := by
  rcases le_total r q with he|he
  · apply le_add_of_le_of_nonneg _ (mul_nonneg (total_nonneg _ _) (coeff_nonneg _ _))
    rw [coeff,if_pos he]
    exact pair_bound he hq
  apply le_add_of_nonneg_of_le (mul_nonneg (total_nonneg _ _) (coeff_nonneg _ _))
  have hp : pair h r q = pair h q r := by unfold pair; apply sum_congr rfl; intros; ring
  rw [hp,coeff,if_pos he]
  exact pair_bound he hr

def rowSum (h y : ℕ) : ℚ := ∑ q ∈ range (depth h+1), (rows h q y : ℚ)

def mass (h : ℕ) : ℚ := ∑ y ∈ range (3^depth h), rowSum h y

lemma mass_eq (h : ℕ) : mass h = ∑ q ∈ range (depth h+1), total h q := by
  unfold mass rowSum total
  exact sum_comm

lemma mass_lower (h : ℕ) : (3:ℚ)^(depth h) ≤ 9*4^h * mass h := by
  rw [mass_eq]
  unfold total
  have hu : (3:ℕ)^(depth h) ≤ 9*4^h * ∑ q ∈ range (depth h+1),
      ∑ y ∈ range (3^depth h), rows h q y := by
    apply (incidence_lower h).trans
    apply Nat.mul_le_mul_left
    apply sum_le_sum
    intro q hq
    exact le_of_eq (rows_sum (Nat.le_of_lt_succ (mem_range.mp hq))).symm
  exact_mod_cast hu

lemma mass_pos (h : ℕ) : 0 < mass h := by
  have hh : 0 < 9*4^h * mass h := lt_of_lt_of_le (by positivity) (mass_lower h)
  exact pos_of_mul_pos_right hh (by positivity)

lemma sum_of_squares (S Q : Finset ℕ) (f : ℕ → ℕ → ℚ) :
    (∑ y ∈ S, (∑ q ∈ Q, f q y)^2) =
    ∑ r ∈ Q, ∑ q ∈ Q, ∑ y ∈ S, f r y * f q y := by
  simp only [sq,sum_mul]
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro r _
  exact sum_comm (s:=S) (t:=Q) (f:=fun y q ↦ f r y * f q y)

lemma product_sum (h : ℕ) :
    (∑ y ∈ range (3^depth h), (rowSum h y)^2) =
    ∑ r ∈ range (depth h+1), ∑ q ∈ range (depth h+1), pair h r q :=
  sum_of_squares _ _ (fun q y ↦ (rows h q y:ℚ))

lemma triangle_sum (h : ℕ) :
    (∑ r ∈ range (depth h+1), ∑ q ∈ range (depth h+1), total h r * coeff r q) ≤
    96 * mass h := by
  rw [mass_eq,mul_comm (96:ℚ),sum_mul]
  simp only [← mul_sum]
  apply sum_le_sum
  intro r _
  exact mul_le_mul_of_nonneg_left (coeff_sum _ _) (total_nonneg _ _)

theorem second_moment (h : ℕ) :
    (∑ y ∈ range (3^depth h), (rowSum h y)^2) ≤ 192 * mass h := by
  rw [product_sum]
  calc
    _ ≤ ∑ r ∈ range (depth h+1), ∑ q ∈ range (depth h+1),
        (total h r * coeff r q + total h q * coeff q r) := by
          apply sum_le_sum
          intro r hr
          apply sum_le_sum
          intro q hq
          exact pair_compare (Nat.le_of_lt_succ (mem_range.mp hr))
            (Nat.le_of_lt_succ (mem_range.mp hq))
    _ ≤ 96 * mass h + 96 * mass h := by
          simp only [sum_add_distrib]
          apply add_le_add (triangle_sum h)
          rw [sum_comm]
          exact triangle_sum h
    _ = _ := by ring

lemma mass_support (h : ℕ) : (∑ y ∈ hitLevels h, rowSum h y) = mass h := by
  apply sum_subset (filter_subset _ _)
  intro y hy hny
  apply sum_eq_zero
  intro q hq
  have he : rows h q y = 0 := by
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro n hn
    obtain ⟨hn,he⟩ := mem_filter.mp hn
    obtain ⟨ht,hb⟩ := mem_window.mp hn
    exact hny (mem_hitLevels.mpr ⟨mem_range.mp hy,_,ht,q,Nat.le_of_lt_succ (mem_range.mp hq),n,hb,he⟩)
  rw [he,Nat.cast_zero]

lemma mass_card (h : ℕ) : mass h ≤ 192 * (hitLevels h).card := by
  apply le_of_mul_le_mul_right _ (mass_pos h)
  calc
    _ = (∑ y ∈ hitLevels h, rowSum h y)^2 := by rw [mass_support,sq]
    _ ≤ ((hitLevels h).card : ℚ) * ∑ y ∈ hitLevels h, (rowSum h y)^2 := sq_sum_le_card_mul_sum_sq
    _ ≤ ((hitLevels h).card : ℚ) * (192 * mass h) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply le_trans _ (second_moment h)
      exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun y _ _ ↦ sq_nonneg _
    _ = _ := by ring

/-- At least one residue in 1728·4^h is attained by a ballot word whose
multiplicative gain exceeds 2^h, at length at most 18(h+1). -/
theorem hit_levels (h : ℕ) :
    3^(depth h) ≤ 1728*4^h*(hitLevels h).card := by
  have hh : (3:ℚ)^(depth h) ≤ 1728*4^h*(hitLevels h).card := by
    apply (mass_lower h).trans
    apply (mul_le_mul_of_nonneg_left (mass_card h) (by positivity : 0 ≤ (9:ℚ)*4^h)).trans
    exact le_of_eq (by ring)
  exact_mod_cast hh

end
end CollatzVisits

end Hit
