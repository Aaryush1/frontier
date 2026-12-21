import Passes

/-!
# Endpoint counts after O(log N log log N) steps

The bound applies both to the shortcut and the ordinary map. In fact it
bounds the number of pairs (endpoint, number of odd letters) for the shortcut.
-/
open Finset Real CollatzConjecture
open scoped Classical
namespace CollatzVisits.Critical.Edge.Synchronous
noncomputable section

def deadline (m : ℕ) := 7 * band (m/48) * m

lemma stage.final (m : ℕ) : stage m (7*band (m/48)) 11 := by
  have hh : m < 48*2^(band (m/48)) := by
    have ht := band_upper (m/48)
    omega
  exact stage.short (by exact_mod_cast hh)

variable {m d : ℕ} {S : Finset ℕ} {α : Type*} [DecidableEq α]

theorem stage.compress {r L M : ℕ} (hs : stage M r L) (hm : m ≤ M)
    (hc : close m S) {f : ℕ → α}
    (hf : ∀ x y, endpoint (r*m) x = endpoint (r*m) y → f x = f y) :
    ((S.image f).card:ℝ) * ((m:ℝ)+8)^(3/2:ℝ) ≤ budget L * R^m := by
  have hu : (S : Set ℕ).SurjOn f (↑(S.image f) : Set α) := by
    rw [coe_image]
    exact Set.surjOn_image _ _
  obtain ⟨A,ha,hi,he⟩ := exists_subset_injOn_image_eq_of_surjOn _ _ hu
  have h1 : A ⊆ S := ha
  have h2 : close m A := fun _ h _ k ↦ hc _ (h1 h) _ (h1 k)
  have h3 : distinguished A (r*m) := by
    intro x hx y hy hxy
    exact hi hx hy (hf _ _ hxy)
  have hh := hs _ hm A h2 h3
  have hr := R_pos
  rw [rate,weight,div_mul_eq_mul_div,div_le_iff₀ (by positivity)] at hh
  rw [←he,card_image_of_injOn hi,mul_comm]
  exact hh

theorem joint (hc : close m S) (hd : deadline m ≤ d) :
    ((S.image (endpoint d)).card:ℝ) * ((m:ℝ)+8)^(3/2:ℝ) ≤ budget 11 * R^m :=
  (stage.final m).compress le_rfl hc (fun _ _ h ↦ append_same h hd)

theorem short_dyadic (hc : close m S) (hd : deadline m ≤ d) :
    ((S.image (T^[d])).card:ℝ) * ((m:ℝ)+8)^(3/2:ℝ) ≤ budget 11 * R^m :=
  (stage.final m).compress le_rfl hc (fun _ _ h ↦ together_short h hd)

theorem ordinary_dyadic (hc : close m S) (hd : 2*deadline m ≤ d) :
    ((S.image (collatzStep^[d])).card:ℝ) * ((m:ℝ)+8)^(3/2:ℝ) ≤ budget 11 * R^m :=
  (stage.final m).compress le_rfl hc (fun _ _ h ↦ together_ordinary h hd)

theorem several_short {X : Finset ℕ} (hc : close m S)
    (hpath : ∀ y ∈ S, ∃ x ∈ X, ∃ i : ℕ, T^[i] x = y) :
    (S.card:ℝ) ≤ budget 11 * R^m / ((m:ℝ)+8)^(3/2:ℝ) + X.card * (deadline m:ℝ) := by
  have hh := Nat.cast_le (α:=ℝ) |>.mpr (union_loss X S hpath (deadline m))
  rw [Nat.cast_add, Nat.cast_mul] at hh
  exact hh.trans (add_le_add_left ((le_div_iff₀ (by positivity)).mpr
    (short_dyadic hc (le_refl (deadline m)))) _)

lemma interval_count {N : ℕ} (M : ℕ) (hN : 0 < N) {f : ℕ → α}
    (hf : ∀ x y, endpoint (deadline (band N)) x = endpoint (deadline (band N)) y → f x = f y) :
    (((Ico M (M+N)).image f).card:ℝ) ≤ budget 11*R*(N:ℝ)^exponent /
      (1+log (N:ℝ))^(3/2:ℝ) := by
  have hr := R_pos
  have ha := budget_pos 11
  have h1 : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hu : (N:ℝ) ≤ 2^(band N) := by exact_mod_cast (band_upper N).le
  have hv := log_le_log (by positivity) hu
  rw [log_pow] at hv
  have hw : 1+log (N:ℝ) ≤ band N+8 := by
    have h2 := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
    nlinarith [mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α:=ℝ) (band N))]
  have hlo : (2:ℝ)^(Nat.log 2 N) ≤ N := by exact_mod_cast Nat.pow_log_le_self 2 hN.ne'
  have bound_pow : R^(Nat.log 2 N) ≤ (N:ℝ)^exponent := by
    rw [←entropy_power,←Real.rpow_mul_natCast (by norm_num),mul_comm,
      Real.rpow_natCast_mul (by norm_num)]
    exact Real.rpow_le_rpow (by positivity) hlo exponent_pos.le
  have ht : close (band N) (Ico M (M+N)) := by
    intro y hy z hz
    simp only [mem_Ico] at hy hz
    have := band_upper N
    omega
  have hh := log_nonneg h1
  rw [le_div_iff₀ (by positivity)]
  apply (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
    (add_nonneg zero_le_one hh) hw (by norm_num : (0:ℝ)≤3/2)) (Nat.cast_nonneg _)).trans
  apply ((stage.final _).compress le_rfl ht hf).trans
  rw [band,pow_succ]
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left bound_pow
    (by positivity : 0 ≤ budget 11*R))

theorem shortcut (M : ℕ) {N : ℕ} (hN : 0 < N) (hd : deadline (band N) ≤ d) :
    (((Ico M (M+N)).image (T^[d])).card:ℝ) ≤ budget 11*R*(N:ℝ)^exponent /
      (1+log (N:ℝ))^(3/2:ℝ) :=
  interval_count M hN (fun _ _ h ↦ together_short h hd)

theorem ordinary_count (M : ℕ) {N : ℕ} (hN : 0 < N) (hd : 2*deadline (band N) ≤ d) :
    (((Ico M (M+N)).image (collatzStep^[d])).card:ℝ) ≤ budget 11*R*(N:ℝ)^exponent /
      (1+log (N:ℝ))^(3/2:ℝ) :=
  interval_count M hN (fun _ _ h ↦ together_ordinary h hd)

end
end CollatzVisits.Critical.Edge.Synchronous

#print axioms CollatzVisits.Critical.Edge.Synchronous.joint
#print axioms CollatzVisits.Critical.Edge.Synchronous.several_short
#print axioms CollatzVisits.Critical.Edge.Synchronous.shortcut
#print axioms CollatzVisits.Critical.Edge.Synchronous.ordinary_count
