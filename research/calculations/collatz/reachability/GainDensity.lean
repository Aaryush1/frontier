import Lower
import CrossingBound
import Approximants

/-! A two-sided inverse square law for the density of reachable targets. -/

section LevelShell

/-
# Realization of a disjoint set of gain residues on a full dyadic shell

A witness in the finite union of residue classes can be translated to
every sufficiently large target with the same residue. No order on the
different witnessing stopping lengths is assumed.
-/
open Finset
open scoped Classical
namespace CollatzVisits
noncomputable section
lemma level_residue_bound {h z : ℕ} (hz : z ∈ hitLevels h) : z < 3^(depth h) :=
  (mem_hitLevels.mp hz).1

lemma realize_level {h y : ℕ} (hy : 2*3^(depth h) ≤ y)
    (hr : y % 3^(depth h) ∈ hitLevels h) : gained h y := by
  obtain ⟨_,t,_,q,hq,n,hn,he⟩ := mem_hitLevels.mp hr
  obtain ⟨⟨ht,_⟩,hn,_,hqn⟩ := mem_band.mp hn
  have hv : T^[t] n ≤ y := by
    apply le_trans _ hy
    apply le_trans _ (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by decide : 0<3) hq))
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0<2^t)
    apply (upper _ _).trans
    rw [hqn,show 2^t*(2*3^q)=3^q*(2*2^t) by ring]
    exact Nat.mul_le_mul_left _ (by omega)
  have hres : T^[t] n ≡ y [MOD 3^q] :=
    he.symm.trans (show y % 3^(depth h) ≡ y [MOD 3^q] from
      Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 3 hq))
  obtain ⟨u,hu⟩ := (Nat.modEq_iff_dvd' hv).mp hres
  obtain ⟨ho,hf⟩ := lift_block t u n
  rw [hqn] at ho hf
  let x := 2^t*u+n
  have heq : T^[t] x = y := by unfold x;rw [hf];omega
  refine ⟨x,t,?_,heq⟩
  have hlo := lower t x
  change odds t x = q at ho
  rw [ho,heq] at hlo
  by_cases hx : x = 0
  · rw [hx,mul_zero]
    exact lt_of_lt_of_le (by positivity) hy
  apply Nat.lt_of_mul_lt_mul_left (a:=2^t)
  rw [← mul_assoc,mul_comm (2^t),← pow_add]
  exact (Nat.mul_lt_mul_of_pos_right ht (Nat.pos_of_ne_zero hx)).trans_le hlo

lemma generic_classes {h L q : ℕ} (R : Finset ℕ) (hL : 4*3^q ≤ L)
    (hu : ∀ n ∈ R, n < 3^q)
    (hr : ∀ y ≥ L, y % 3^q ∈ R → gained h y) :
    R.card * blocks L q ≤ (gainSet h L).card := by
  let f : ℕ × ℕ → ℕ := fun p ↦ encode L q p.1 p.2 - L
  let S := (R) ×ˢ (range (blocks L q))
  have ha (p : ℕ × ℕ) (hp : p ∈ S) :
      p.1 < 3^q ∧ L ≤ encode L q p.1 p.2 ∧ encode L q p.1 p.2 < 2*L := by
    obtain ⟨hz,hj⟩ := mem_product.mp hp
    exact ⟨(hu _) hz,encode_bounds hL ((hu _) hz) (mem_range.mp hj)⟩
  have hsub : S.image f ⊆ gainSet h L := by
    intro n hn
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hn
    obtain ⟨hz,h1,h2⟩ := ha p hp
    have hv : L + f p = encode L q p.1 p.2 := by unfold f;omega
    refine mem_filter.mpr ⟨mem_range.mpr (by omega),hr _ (by omega) ?_⟩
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
  rw [card_image_iff.mpr hinj,show S = R ×ˢ range (blocks L q) from rfl,
      card_product,card_range] at hu
  exact hu

lemma level_classes {h L : ℕ} (hL : 4*3^(depth h) ≤ L) :
    (hitLevels h).card * blocks L (depth h) ≤ (gainSet h L).card :=
  generic_classes _ hL (fun _ hz ↦ level_residue_bound hz)
    (fun _ hy ↦ realize_level (by omega))

lemma levels_large {Q h : ℕ} (hQ : 1000 ≤ Q) (ht : 50*h ≤ Q) :
    4*3^(depth h) ≤ 2^(Q+h+h+8) := by
  have hp := Nat.pow_le_pow_left (by decide : 3 ≤ (2:ℕ)^2) (depth h)
  rw [← pow_mul] at hp
  apply (Nat.mul_le_mul_left 4 hp).trans
  rw [show (4:ℕ)=2^2 by decide,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by unfold depth;omega)

lemma levels_lower_aux {L h C : ℕ} (hL : 4*3^(depth h) ≤ L)
    (hb : 3^(depth h) ≤ C*4^h*(hitLevels h).card) :
    L ≤ 4*C*4^h*(gainSet h L).card := by
  calc
    _ ≤ 4*3^(depth h)*blocks L (depth h) := blocks_lower hL
    _ ≤ 4*(C*4^h*(hitLevels h).card)*blocks L (depth h) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hb)
    _ = 4*C*4^h*((hitLevels h).card*blocks L (depth h)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (level_classes hL)
end
end CollatzVisits

end LevelShell

section FinalLaw

/-
# The inverse square density law and critical exponent

For any fixed ratio 2^h there is no horizon on the ancestor, even as the
target window tends to infinity. The lower bound crosses at varying word
lengths and removes the h+1 loss from the single-length argument.
-/
open CollatzConjecture Finset Filter
open scoped Classical Topology
namespace CollatzVisits
noncomputable section

theorem strong_shell_lower {Q h : ℕ} (hQ : 1000 ≤ Q) (ht : 50*h ≤ Q) :
    2^(Q+h+h+8) ≤ 6912*4^h*(gainSet h (2^(Q+h+h+8))).card :=
  levels_lower_aux (levels_large hQ ht) (hit_levels h)

theorem strong_ordinary_shell_lower {Q h : ℕ} (hQ : 1000 ≤ Q) (ht : 50*h ≤ Q) :
    2^(Q+h+h+8) ≤ 6912*4^h*(ordinaryGainSet h (2^(Q+h+h+8))).card :=
  (strong_shell_lower hQ ht).trans
    (Nat.mul_le_mul_left _ (card_le_card (shortcut_subset _ _)))

theorem inverse_square_density (h : ℕ) :
    ∃ μ : ℝ, Tendsto (frequency (gained h)) atTop (𝓝 μ) ∧
      1 ≤ (6912:ℝ)*4^h*μ ∧ 12*4^h*μ ≤ 13 := by
  obtain ⟨μ,hμ⟩ := access_density false h
  rw [access_short] at hμ
  have hg := density_shell_bounds hμ h (6912*4^h) (12*4^h) 13
    (fun _ h1 h2 ↦ ⟨strong_shell_lower h1 h2,inverse_square_upper h1 h2⟩)
  push_cast at hg
  exact ⟨μ,hμ,hg⟩

theorem ordinary_inverse_square_density (h : ℕ) :
    ∃ μ : ℝ, Tendsto (frequency (amplified h)) atTop (𝓝 μ) ∧
      1 ≤ (6912:ℝ)*4^h*μ ∧ 4*4^h*μ ≤ 13 := by
  obtain ⟨μ,hμ⟩ := access_density true h
  rw [access_ordinary] at hμ
  have hg := density_shell_bounds hμ h (6912*4^h) (4*4^h) 13
    (fun _ h1 h2 ↦ ⟨strong_ordinary_shell_lower h1 h2,ordinary_upper h1 h2⟩)
  push_cast at hg
  exact ⟨μ,hμ,hg⟩
/-- The tail density at a fixed threshold, after taking the height limit. -/
def gainDensity (b : Bool) (h : ℕ) := (access_density b h).choose

lemma gainDensity_spec (b : Bool) (h : ℕ) :
    Tendsto (frequency (access b h)) atTop (𝓝 (gainDensity b h)) :=
  (access_density b h).choose_spec

lemma gainDensity_bound (b : Bool) (h : ℕ) :
    1 ≤ (6912:ℝ)*4^h*gainDensity b h ∧ 4*4^h*gainDensity b h ≤ 13 := by
  have hg := gainDensity_spec b h
  cases b with
  | false =>
    rw [access_short] at hg
    obtain ⟨μ,hμ,hl,hu⟩ := inverse_square_density h
    rw [tendsto_nhds_unique hg hμ]
    exact ⟨hl,by linarith⟩
  | true =>
    rw [access_ordinary] at hg
    obtain ⟨μ,hμ,hl,hu⟩ := ordinary_inverse_square_density h
    rw [tendsto_nhds_unique hg hμ]
    exact ⟨hl,hu⟩

lemma gainDensity_nonneg (b : Bool) (h : ℕ) : 0 ≤ gainDensity b h := by
  apply ge_of_tendsto (gainDensity_spec b h)
  exact Eventually.of_forall (fun _ ↦ by unfold frequency; positivity)

/-- The weighted tail sum of the limiting distribution has critical
ratio 4. No exchange of limits in height and gain is used. -/
theorem critical_ratio (b : Bool) {r : ℝ} (hr : 0 ≤ r) :
    Summable (fun h : ℕ ↦ r^h * gainDensity b h) ↔ r < 4 := by
  constructor
  · intro hs
    by_contra! h
    have hle : (1:ℝ) ≤ 6912*0 := by
      apply ge_of_tendsto (hs.tendsto_atTop_zero.const_mul 6912)
      apply Eventually.of_forall
      intro k
      have hp := pow_le_pow_left₀ (by norm_num) h k
      rw [← mul_assoc]
      exact (gainDensity_bound b k).1.trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp (by norm_num))
          (gainDensity_nonneg _ _))
    norm_num at hle
  intro h
  have hsum := (summable_geometric_of_lt_one (div_nonneg hr (by norm_num))
    ((div_lt_one (by norm_num : (0:ℝ) < 4)).mpr h)).mul_left (13/4)
  apply Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (pow_nonneg hr _) (gainDensity_nonneg _ _))
    _ hsum
  intro k
  have hu : gainDensity b k ≤ 13/(4*4^k) := by
    rw [le_div_iff₀ (by positivity),mul_comm]
    exact (gainDensity_bound _ _).2
  apply (mul_le_mul_of_nonneg_left hu (pow_nonneg hr _)).trans
  rw [div_pow]
  exact le_of_eq (by ring)
end
end CollatzVisits

end FinalLaw
