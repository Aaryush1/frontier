import Backward
import Counting
import UnitBarrier
import Summability

/-! Fixed-length attainability and comparison with ordinary Collatz targets. -/

section GainLower

/-
# Constructing inverse gains on a prescribed height scale

A low-error word occupies every sufficiently high point in its endpoint
residue class modulo 3^q. Counting disjoint classes in a full shell then
gives a finite lower bound on states with a prescribed height gain.
-/
open Finset
open scoped Classical
namespace CollatzVisits
noncomputable section

lemma residual_size {t q z : ℕ} (hz : z ∈ residues t q) : z < 3^q := by
  obtain ⟨n,_,rfl⟩ := mem_image.mp hz
  exact Nat.mod_lt _ (by positivity)

lemma low_error_output {t q n : ℕ} (hn : n ∈ lowError t q) :
    T^[t] n ≤ (budget t+1) * 3^q := by
  obtain ⟨hn,he⟩ := mem_filter.mp hn
  obtain ⟨hn,hq⟩ := mem_filter.mp hn
  have hl := lift_error_id t n
  rw [hq] at hl
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 2^t)
  rw [← hl]
  calc
    _ ≤ budget t*3^q + 3^q*2^t := Nat.add_le_add he.le (Nat.mul_le_mul_left _ (mem_range.mp hn).le)
    _ ≤ 2^t*(budget t*3^q) + 3^q*2^t := by
      have h : 0 < 2^t := by positivity
      exact Nat.add_le_add_right (Nat.le_mul_of_pos_left _ h) _
    _ = _ := by ring

lemma realize_gain {t q h y : ℕ} (ht : 2^(h+t) < 3^q)
    (hy : (budget t+1) * 3^q ≤ y) (hr : y % 3^q ∈ residues t q) : gained h y := by
  obtain ⟨n,hn,he⟩ := mem_image.mp hr
  have hv : T^[t] n ≤ y := (low_error_output hn).trans hy
  obtain ⟨u,hu⟩ := (Nat.modEq_iff_dvd' hv).mp (show T^[t] n ≡ y [MOD 3^q] from he)
  have hq : odds t n = q := (mem_filter.mp (mem_filter.mp hn).1).2
  obtain ⟨ho,hf⟩ := lift_block t u n
  rw [hq] at ho hf
  have heq : T^[t] (2^t*u+n) = y := by rw [hf];omega
  let x := 2^t*u+n
  refine ⟨x,t,?_,heq⟩
  have hlo := lower t x
  change odds t x = q at ho
  change T^[t] x = y at heq
  rw [ho,heq] at hlo
  by_cases hx : x = 0
  · rw [hx,mul_zero]
    exact lt_of_lt_of_le (by positivity) hy
  apply Nat.lt_of_mul_lt_mul_left (a:=2^t)
  rw [← mul_assoc,mul_comm (2^t),← pow_add]
  exact (Nat.mul_lt_mul_of_pos_right ht (Nat.pos_of_ne_zero hx)).trans_le hlo

def blocks (L q : ℕ) := L / (2*3^q)
def firstBlock (L q : ℕ) := L / 3^q + 1
def encode (L q z j : ℕ) := (firstBlock L q+j)*3^q + z

lemma blocks_lower {L q : ℕ} (hL : 4*3^q ≤ L) :
    L ≤ 4*3^q*blocks L q := by
  have h1 : 1 ≤ blocks L q := (Nat.le_div_iff_mul_le (by positivity)).mpr (by omega)
  have hu : L < (blocks L q+1)*(2*3^q) :=
    (Nat.div_lt_iff_lt_mul (by positivity)).mp (Nat.lt_succ_self _)
  have hh := Nat.mul_le_mul_right (2*3^q) (show blocks L q+1 ≤ 2*blocks L q by omega)
  exact (hu.le.trans hh).trans (le_of_eq (by ring))

lemma encode_bounds {L q z j : ℕ} (_hL : 4*3^q ≤ L) (hz : z < 3^q) (hj : j < blocks L q) :
    L ≤ encode L q z j ∧ encode L q z j < 2*L := by
  have hs : L < (L/3^q+1)*3^q :=
    (Nat.div_lt_iff_lt_mul (by positivity)).mp (Nat.lt_succ_self _)
  have hm := Nat.div_mul_le_self L (3^q)
  have hb := Nat.div_mul_le_self L (2*3^q)
  change blocks L q * (2*3^q) ≤ L at hb
  have hu := Nat.mul_le_mul_right (3^q) (show j+1 ≤ blocks L q from hj)
  rw [Nat.succ_mul] at hu hs
  rw [mul_left_comm] at hb
  rw [encode,firstBlock,add_mul,Nat.succ_mul]
  omega

lemma encode_mod {L q z j : ℕ} (hz : z < 3^q) : encode L q z j % 3^q = z := by
  rw [encode,Nat.add_mod]
  simp [Nat.mod_eq_of_lt hz]

lemma shell_realizations {t q L h : ℕ} (hL : 4*3^q ≤ L)
    (hb : (budget t+1)*3^q ≤ L) (ht : 2^(h+t) < 3^q) :
    (residues t q).card * blocks L q ≤ (gainSet h L).card := by
  let f : ℕ × ℕ → ℕ := fun p ↦ encode L q p.1 p.2 - L
  let S := (residues t q) ×ˢ (range (blocks L q))
  have ha (p : ℕ × ℕ) (hp : p ∈ S) :
      p.1 < 3^q ∧ L ≤ encode L q p.1 p.2 ∧ encode L q p.1 p.2 < 2*L := by
    obtain ⟨hz,hj⟩ := mem_product.mp hp
    exact ⟨residual_size hz,encode_bounds hL (residual_size hz) (mem_range.mp hj)⟩
  have hsub : S.image f ⊆ gainSet h L := by
    intro n hn
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hn
    obtain ⟨hz,h1,h2⟩ := ha p hp
    have hv : L + f p = encode L q p.1 p.2 := by unfold f;omega
    refine mem_filter.mpr ⟨mem_range.mpr (by omega),realize_gain ht (by omega) ?_⟩
    rw [hv,encode_mod hz]
    exact (mem_product.mp hp).1
  have hinj : Set.InjOn f ↑S := by
    intro p hp r hr he
    obtain ⟨hp1,hp2,_⟩ := ha p hp
    obtain ⟨hr1,hr2,_⟩ := ha r hr
    unfold f at he
    have hh : encode L q p.1 p.2 = encode L q r.1 r.2 := by omega
    have hmod := congrArg (· % 3^q) hh
    rw [encode_mod hp1,encode_mod hr1] at hmod
    rw [encode,encode,hmod] at hh
    exact Prod.ext hmod (Nat.add_left_cancel (Nat.mul_right_cancel (by positivity)
      (Nat.add_right_cancel hh)))
  have hu := card_le_card hsub
  rw [card_image_iff.mpr hinj,show S = residues t q ×ˢ range (blocks L q) from rfl,
      card_product,card_range] at hu
  exact hu

lemma gain_volume {t q h L C : ℕ} (hL : 4*3^q ≤ L)
    (hb : (budget t+1)*3^q ≤ L) (ht : 2^(h+t) < 3^q) (hu : 3^q ≤ 2^(h+t+1))
    (hw : 4^t ≤ C*3^q*(residues t q).card) :
    L ≤ 16*C*4^h*(gainSet h L).card := by
  have hp := Nat.mul_le_mul (blocks_lower hL) hw
  have hg := shell_realizations hL hb ht
  have hh : (3^q)^2 ≤ 4^h * 4^t * 4 := by
    apply (Nat.pow_le_pow_left hu 2).trans
    rw [← pow_mul,mul_comm (h+t+1),pow_mul,pow_succ,pow_add]
    norm_num
  apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < 4^t)
  calc
    _ ≤ _ := hp
    _ = 4*C * ((3^q)^2 * ((residues t q).card * blocks L q)) := by ring
    _ ≤ 4*C * ((4^h * 4^t * 4) * (gainSet h L).card) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul hh hg)
    _ = _ := by ring

/-- Select the first length 4b at which three odd steps per four give
more than the desired gain 2^h. -/
lemma select_block (h : ℕ) : ∃ b : ℕ, 0 < b ∧ b ≤ 2*(h+1) ∧
    2^(h+4*b) < 3^(3*b) ∧ 3^(3*b) ≤ 2^(h+4*b+1) := by
  have hh : 2^(h+4*(2*(h+1))) < 3^(3*(2*(h+1))) := by
    rw [← mul_assoc 3 2,pow_mul 3]
    refine lt_of_lt_of_le ?_ (Nat.pow_le_pow_left (by decide : 2^9 ≤ (3:ℕ)^(3*2)) _)
    rw [← pow_mul]
    exact Nat.pow_lt_pow_right (by decide) (by omega)
  have hx : ∃ b : ℕ, 2^(h+4*b) < 3^(3*b) := ⟨_,hh⟩
  let b := Nat.find hx
  have h1 : 2^(h+4*b) < 3^(3*b) := Nat.find_spec hx
  have hb : 0 < b := by
    by_contra! h0
    rw [show b=0 by omega,mul_zero,pow_zero] at h1
    have : 0 < 2^(h+0) := by positivity
    omega
  refine ⟨b,hb,Nat.find_min' hx hh,h1,?_⟩
  have hm : 3^(3*(b-1)) ≤ 2^(h+4*(b-1)) :=
    le_of_not_gt (Nat.find_min hx (show b-1 < b by omega))
  rw [show 3*b=3*(b-1)+3 by omega,show h+4*b+1=h+4*(b-1)+5 by omega,
    pow_add,pow_add 2 (h+4*(b-1))]
  exact Nat.mul_le_mul hm (by decide)

lemma block_large {t q h Q : ℕ} (ht : 0 < t) (hu : t ≤ 8*(h+1))
    (he : 3^q ≤ 2^(h+t+1)) (hQ : 1000 ≤ Q) (hs : 50*h ≤ Q) :
    4*3^q ≤ 2^(Q+h+h+8) ∧ (budget t + 1)*3^q ≤ 2^(Q+h+h+8) := by
  have hg : 2^t * 2^t * 3^q ≤ 2^(Q+h+h+8) := by
    refine (Nat.mul_le_mul_left _ he).trans ?_
    rw [← pow_add,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hk : t+1 ≤ 2^t := Nat.lt_two_pow_self
  constructor
  · apply le_trans _ hg
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega : 2 ≤ 2^t) (by omega : 2 ≤ 2^t))
  apply le_trans _ hg
  apply Nat.mul_le_mul_right
  apply le_trans _ (Nat.mul_le_mul hk hk)
  unfold budget
  nlinarith

lemma gain_lower_generic {Q h C : ℕ} (hQ : 1000 ≤ Q) (ht : 50*h ≤ Q)
    (hw : ∀ b : ℕ, 0 < b → b ≤ 2*(h+1) →
      4^(4*b) ≤ C * 3^(3*b) * (residues (4*b) (3*b)).card) :
    2^(Q+h+h+8) ≤ 16*C*4^h*(gainSet h (2^(Q+h+h+8))).card := by
  obtain ⟨b,hb,hu,hl,hv⟩ := select_block h
  obtain ⟨h1,h2⟩ := block_large (by omega : 0 < 4*b) (by omega : 4*b ≤ 8*(h+1)) hv hQ ht
  exact gain_volume h1 h2 hl hv (hw b hb hu)

theorem gain_lower_poly {Q h : ℕ} (hQ : 1000 ≤ Q) (ht : 50*h ≤ Q) :
    2^(Q+h+h+8) ≤ 16*(1296*(h+1)^3)*4^h*(gainSet h (2^(Q+h+h+8))).card := by
  apply gain_lower_generic hQ ht
  intro b hb hu
  apply (residues_count (by omega : 0<4*b) (weighted_mode b)).trans
  apply Nat.mul_le_mul_right
  rw [mul_right_comm _ (3^(3*b))]
  apply Nat.mul_le_mul_right
  have h1 : 4*b+1 ≤ 9*(h+1) := by omega
  have h2 : budget (4*b) ≤ 8*(h+1)*(9*(h+1)) :=
    Nat.mul_le_mul (by omega) h1
  refine (Nat.mul_le_mul (Nat.mul_le_mul_left _ h1) h2).trans ?_
  exact le_of_eq (by ring)

/-- The exponent two in the upper bound is attained up to a logarithmic
factor in the gain. The shell scale has the same hypothesis as for the
upper estimate. -/
theorem inverse_square_lower {Q h : ℕ} (hQ : 1000 ≤ Q) (ht : 50*h ≤ Q) :
    2^(Q+h+h+8) ≤ 1152*(h+1)*4^h*(gainSet h (2^(Q+h+h+8))).card := by
  rw [show 1152*(h+1) = 16*(72*(h+1)) by ring]
  apply gain_lower_generic hQ ht
  intro b hb hu
  exact (residues_count_sharp hb).trans
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega)))

end
end CollatzVisits

end GainLower

section OrdinaryGain

/-
# Inverse-square gain estimates for the ordinary Collatz map
-/
open Finset CollatzConjecture
open scoped Classical
namespace CollatzVisits
noncomputable section

/-- Indices in a full shell [L,2L) having an ordinary Collatz ancestor
strictly smaller by a factor of 2^h, with no bound on the hitting time. -/
def ordinaryGainSet (h L : ℕ) := (range L).filter fun i ↦
  ∃ m j : ℕ, 2^h*m < L+i ∧ collatzStep^[j] m = L+i

lemma shortcut_subset (h L : ℕ) : gainSet h L ⊆ ordinaryGainSet h L := by
  intro i hi
  obtain ⟨hi,m,j,hm,he⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨hi,m,j+odds j m,hm,by rw [ordinary,he]⟩

lemma ordinary_gain_cover (h L : ℕ) :
    ordinaryGainSet (h+1) (2*L) ⊆ gainSet (h+1) (2*L) ∪ (gainSet h L).image (2*·) := by
  intro i hi
  obtain ⟨hi,m,j,hm,he⟩ := mem_filter.mp hi
  rcases ordinary_decomposition m j with ⟨k,he'|⟨hk,he'⟩⟩
  · exact mem_union_left _ (mem_filter.mpr ⟨hi,m,k,hm,he'.symm.trans he⟩)
  have hv : 2*L+i = 2*T^[k+1] m := by
    rw [Function.iterate_succ_apply', peel_odd hk,← he,he']
  have hl : i < 2*L := mem_range.mp hi
  rw [pow_succ] at hm
  have hh : 2^h*m < T^[k+1] m := by
    rw [mul_comm (2^h),mul_assoc] at hm;omega
  refine mem_union_right _ (mem_image.mpr ⟨i/2,?_,by omega⟩)
  exact mem_filter.mpr ⟨mem_range.mpr (by omega),m,k+1,by omega,by omega⟩

theorem ordinary_upper {Q h : ℕ} (hQ : 1000 ≤ Q) (ht : 50*h ≤ Q) :
    4*4^h*(ordinaryGainSet h (2^(Q+h+h+8))).card ≤ 13 * 2^(Q+h+h+8) := by
  cases h with
  | zero =>
    have hh := card_le_card (show ordinaryGainSet 0 (2^(Q+0+0+8)) ⊆ range (2^(Q+0+0+8)) from
      filter_subset _ _)
    rw [card_range] at hh
    rw [pow_zero]
    omega
  | succ h =>
    let L : ℕ := 2^(Q+1+h+h+8)
    have hl : 2^(Q+h.succ+h.succ+8) = 2*L := by
      unfold L
      rw [← pow_succ',show Q+h.succ+h.succ+8=Q+1+h+h+8+1 by omega]
    have hc := (card_le_card (ordinary_gain_cover h L)).trans
      ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))
    have h1 := inverse_square_upper (h:=h+1) hQ ht
    have h2 := inverse_square_upper (Q:=Q+1) (h:=h) (by omega) (by omega)
    rw [hl] at h1 ⊢
    change 12*4^h*(gainSet h L).card ≤ 13*L at h2
    have hh := Nat.mul_le_mul_left (12*4^(h+1)) hc
    rw [mul_add] at hh
    rw [pow_succ] at hh h1 ⊢
    nlinarith only [hh,h1,h2]

/-- Explicit two-sided estimate on a dyadic shell of targets. Every
ordinary input and every finite hitting time are allowed. -/
theorem ordinary_inverse_square {Q h : ℕ} (hQ : 1000 ≤ Q) (ht : 50*h ≤ Q) :
    2^(Q+h+h+8) ≤ 1152*(h+1)*4^h*(ordinaryGainSet h (2^(Q+h+h+8))).card ∧
    4*4^h*(ordinaryGainSet h (2^(Q+h+h+8))).card ≤ 13 * 2^(Q+h+h+8) :=
  ⟨(inverse_square_lower hQ ht).trans
    (Nat.mul_le_mul_left _ (card_le_card (shortcut_subset _ _))),ordinary_upper hQ ht⟩

end
end CollatzVisits

end OrdinaryGain
