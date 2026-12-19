import FormalConjectures.OEIS.«241898»

/-!
The affirmative result is already known from Chae, Ji,
Kim, Kim, Oh and Yoon (arXiv:2504.03467), and a formal proof has been
registered as PALOMAR-2026-12-04-000053.

Start with Lagrange's four squares. If 7 occurs, orient the other
coordinates modulo 3. Reflections preserving the norm avoid ±7 unless
a small collection of linear constraints holds. Explicit four-square
representations handle all exceptions.
-/

namespace OpenProblemsAttempt

def Good (n : ℤ) : Prop :=
  ∃ a b c d : ℤ,
    a ≠ 7 ∧ a ≠ -7 ∧ b ≠ 7 ∧ b ≠ -7 ∧ c ≠ 7 ∧ c ≠ -7 ∧ d ≠ 7 ∧ d ≠ -7 ∧
    a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = n

def Bad (x y : ℤ) : Prop :=
  x + y = -7 ∨ x + y = 14 ∨ x - 2*y = -7 ∨ x - 2*y = 35 ∨
  y - 2*x = -7 ∨ y - 2*x = 35

def Mix (x y : ℤ) : Prop :=
  (x = -35 ∨ x = -14) ∧ (y = 0 ∨ y = 21) ∨
  (x = 28 ∧ y = 21) ∨ (x = 49 ∧ (y = 42 ∨ y = 63))

theorem mixed {x y : ℤ} (hx : x % 3 = 1) (hy : y % 3 = 0) (hn : 0 ≤ y)
    (hx7 : x ≠ 7) (h : Bad (-x) y) (h' : Bad (-x) (-y)) : Mix x y := by
  unfold Bad at *
  unfold Mix
  omega

set_option maxHeartbeats 6000000

theorem units (x y z : ℤ) (hx : x % 3 = 1) (hy : y % 3 = 1) (hz : z % 3 = 1)
    (hx7 : x ≠ 7) (hy7 : y ≠ 7) (hz7 : z ≠ 7)
    (hxy : x ≤ y) (hyz : y ≤ z)
    (p : Bad x y) (q : Bad y z) (r : Bad x z) :
    Good (49 + x^2 + y^2 + z^2) := by
  unfold Bad at p q r
  have hv : x = -119 ∨ x = -77 ∨ x = -35 ∨ x = -29 ∨ x = -17 ∨ x = 28 := by omega
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
  · have hv : y = -77 := by omega
    subst y
    have hv : z = -56 := by omega
    subst z
    exact ⟨0, 3, 71, 135, by decide⟩
  · have hv : y = -56 ∨ y = -35 := by omega
    rcases hv with rfl | rfl
    · have hv : z = 70 := by omega
      subst z
      exact ⟨0, 1, 18, 117, by decide⟩
    · have hv : z = -35 := by omega
      subst z
      exact ⟨0, 2, 18, 90, by decide⟩
  · have hv : y = -35 ∨ y = -14 ∨ y = 28 := by omega
    rcases hv with rfl | rfl | rfl
    · have hv : z = -35 ∨ z = -14 ∨ z = 28 ∨ z = 49 := by omega
      rcases hv with rfl | rfl | rfl | rfl
      · exact ⟨0, 6, 18, 58, by decide⟩
      · exact ⟨1, 1, 22, 47, by decide⟩
      · exact ⟨0, 3, 5, 57, by decide⟩
      · exact ⟨0, 0, 0, 70, by decide⟩
    · have hv : z = 28 := by omega
      subst z
      exact ⟨0, 2, 15, 45, by decide⟩
    · have hv : z = 49 := by omega
      subst z
      exact ⟨0, 3, 15, 65, by decide⟩
  · have hv : y = -23 := by omega
    subst y
    have hv : z = -11 := by omega
    subst z
    exact ⟨0, 8, 24, 30, by decide⟩
  · have hv : y = -5 := by omega
    subst y
    have hv : z = 1 := by omega
    subst z
    exact ⟨0, 2, 6, 18, by decide⟩
  · have hv : y = 49 := by omega
    subst y
    have hv : z = 91 := by omega
    subst z
    exact ⟨0, 9, 45, 97, by decide⟩

theorem two (x y z : ℤ) (hxy : x ≤ y) (p : Bad x y) (q : Mix x z) (r : Mix y z) :
    Good (49 + x^2 + y^2 + z^2) := by
  unfold Bad at p
  unfold Mix at q r
  have hv : x = -35 ∨ x = -14 := by omega
  rcases hv with rfl | rfl
  · have hv : y = -35 ∨ y = -14 ∨ y = 28 := by omega
    rcases hv with rfl | rfl | rfl
    · have hv : z = 0 ∨ z = 21 := by omega
      rcases hv with rfl | rfl
      · exact ⟨0, 1, 17, 47, by decide⟩
      · exact ⟨1, 1, 27, 47, by decide⟩
    · have hv : z = 0 ∨ z = 21 := by omega
      rcases hv with rfl | rfl
      · exact ⟨0, 1, 5, 38, by decide⟩
      · exact ⟨1, 2, 15, 41, by decide⟩
    · have hv : z = 21 := by omega
      subst z
      exact ⟨0, 1, 17, 47, by decide⟩
  · have hv : y = 28 := by omega
    subst y
    have hv : z = 21 := by omega
    subst z
    exact ⟨0, 1, 5, 38, by decide⟩

theorem one (x y z : ℤ) (hyz : y ≤ z) (p : Mix x y) (q : Mix x z) :
    Good (49 + x^2 + y^2 + z^2) := by
  unfold Mix at p q
  have hv : x = -35 ∨ x = -14 ∨ x = 28 ∨ x = 49 := by omega
  rcases hv with rfl | rfl | rfl | rfl
  · have hv : y = 0 ∨ y = 21 := by omega
    rcases hv with rfl | rfl
    · have hv : z = 0 ∨ z = 21 := by omega
      rcases hv with rfl | rfl
      · exact ⟨0, 4, 13, 33, by decide⟩
      · exact ⟨0, 1, 25, 33, by decide⟩
    · have hv : z = 21 := by omega
      subst z
      exact ⟨0, 2, 6, 46, by decide⟩
  · have hv : y = 0 ∨ y = 21 := by omega
    rcases hv with rfl | rfl
    · have hv : z = 0 ∨ z = 21 := by omega
      rcases hv with rfl | rfl
      · exact ⟨0, 1, 10, 12, by decide⟩
      · exact ⟨0, 1, 3, 26, by decide⟩
    · have hv : z = 21 := by omega
      subst z
      exact ⟨1, 1, 6, 33, by decide⟩
  · have hv : y = 21 := by omega
    subst y
    have hv : z = 21 := by omega
    subst z
    exact ⟨0, 1, 25, 33, by decide⟩
  · have hv : y = 42 ∨ y = 63 := by omega
    rcases hv with rfl | rfl
    · have hv : z = 42 ∨ z = 63 := by omega
      rcases hv with rfl | rfl
      · exact ⟨0, 5, 52, 57, by decide⟩
      · exact ⟨1, 1, 9, 90, by decide⟩
    · have hv : z = 63 := by omega
      subst z
      exact ⟨0, 0, 28, 98, by decide⟩



/-- Reflect the first three entries in the plane of coordinate sum zero.
If this fails to remove the forbidden square, two coordinates obey one
of six linear equations. -/
theorem reflect {x y z : ℤ} (h : ¬ Good (49 + x^2 + y^2 + z^2))
    (hz : z ≠ 7) (hz' : z ≠ -7) (hm : (7 + x + y) % 3 = 0) : Bad x y := by
  let t := (7+x+y) / 3
  have ht : 3*t = 7+x+y := by unfold t; omega
  by_contra bad
  unfold Bad at bad
  apply h
  refine ⟨7 - 2*t, x - 2*t, y - 2*t, z, by omega, by omega, by omega, by omega,
    by omega, by omega, hz, hz', ?_⟩
  linear_combination 4*t*ht

/-- Choose one sign for each coordinate. -/
def Oriented (x : ℤ) : Prop := x % 3 = 1 ∨ (x % 3 = 0 ∧ 0 ≤ x)

theorem orient (x : ℤ) :
    ∃ y : ℤ, Oriented y ∧ y^2 = x^2 ∧ (x % 3 = 0 ↔ y % 3 = 0) := by
  unfold Oriented
  by_cases h : x % 3 = 1 ∨ (x % 3 = 0 ∧ 0 ≤ x)
  · exact ⟨x, h, rfl, Iff.rfl⟩
  refine ⟨-x, ?_, by ring, ?_⟩ <;> omega

theorem triple (x : ℤ) : Good (147 + x^2) := by
  by_cases h : x = 7 ∨ x = -7
  · rcases h with rfl|rfl <;> exact ⟨0, 0, 0, 14, by decide⟩
  exact ⟨1, 5, 11, x, by decide, by decide, by decide, by decide, by decide, by decide,
    by omega, by omega, by ring⟩

theorem limit_double {x y : ℤ} (hx : Oriented x) (hy : Oriented y)
    (h : ¬Good (98 + x^2 + y^2)) : x = -14 ∨ x = 0 ∨ x = 21 ∨ x = 49 := by
  have hx7 : x ≠ 7 := by
    rintro rfl
    exact h (by convert triple y using 1; ring)
  have hy7 : y ≠ 7 := by
    rintro rfl
    exact h (by convert triple x using 1; ring)
  unfold Oriented at hy
  have hy7' : y ≠ -7 := by omega
  rcases hx with hx|⟨hx, hx'⟩
  · have p : Bad 7 x := reflect (z := y) (by convert h using 2; ring) hy7 hy7' (by omega)
    unfold Bad at p
    omega
  · have p : Bad (-7) x := reflect (z := y) (by convert h using 2; ring) hy7 hy7' (by omega)
    unfold Bad at p
    omega

theorem double (x y : ℤ) (hx : Oriented x) (hy : Oriented y) : Good (98 + x^2 + y^2) := by
  wlog hle : x ≤ y generalizing x y
  · convert this y x hy hx (by omega) using 1
    ring
  by_contra h
  have p := limit_double hx hy h
  have q := limit_double hy hx (by convert h using 2; ring)
  apply h
  have hv : x = -14 ∨ x = 0 ∨ x = 21 ∨ x = 49 := by omega
  rcases hv with rfl | rfl | rfl | rfl
  · have hv : y = -14 ∨ y = 0 ∨ y = 21 ∨ y = 49 := by omega
    rcases hv with rfl | rfl | rfl | rfl
    · exact ⟨0, 3, 9, 20, by decide⟩
    · exact ⟨0, 1, 2, 17, by decide⟩
    · exact ⟨1, 1, 2, 27, by decide⟩
    · exact ⟨1, 1, 22, 47, by decide⟩
  · have hv : y = 0 ∨ y = 21 ∨ y = 49 := by omega
    rcases hv with rfl | rfl | rfl
    · exact ⟨0, 1, 4, 9, by decide⟩
    · exact ⟨0, 1, 3, 23, by decide⟩
    · exact ⟨0, 1, 17, 47, by decide⟩
  · have hv : y = 21 ∨ y = 49 := by omega
    rcases hv with rfl | rfl
    · exact ⟨0, 0, 14, 28, by decide⟩
    · exact ⟨1, 1, 27, 47, by decide⟩
  · have hv : y = 49 := by omega
    subst y
    exact ⟨0, 0, 0, 70, by decide⟩


theorem mix_constraints {x y z : ℤ} (hx : x % 3 = 1) (hy : y % 3 = 0 ∧ 0 ≤ y)
    (hx7 : x ≠ 7) (hz7 : z ≠ 7) (hz7' : z ≠ -7)
    (h : ¬ Good (49 + x^2 + y^2 + z^2)) : Mix x y := by
  have hy3 := hy.1
  refine mixed hx hy3 hy.2 hx7 ?_ ?_
  · exact reflect (z := z) (by convert h using 2; ring) hz7 hz7' (by omega)
  · exact reflect (z := z) (by convert h using 2; ring) hz7 hz7' (by omega)

theorem oriented_good (x y z : ℤ) (hx : Oriented x) (hy : Oriented y) (hz : Oriented z)
    (hu : x % 3 ≠ 0 ∨ y % 3 ≠ 0 ∨ z % 3 ≠ 0) : Good (49 + x^2 + y^2 + z^2) := by
  by_contra h
  have hx7 : x ≠ 7 := by
    rintro rfl
    exact h (by convert double y z hy hz using 1; ring)
  have hy7 : y ≠ 7 := by
    rintro rfl
    exact h (by convert double x z hx hz using 1; ring)
  have hz7 : z ≠ 7 := by
    rintro rfl
    exact h (by convert double x y hx hy using 1; ring)
  have hx7' : x ≠ -7 := by unfold Oriented at hx; omega
  have hy7' : y ≠ -7 := by unfold Oriented at hy; omega
  have hz7' : z ≠ -7 := by unfold Oriented at hz; omega
  have hxy : ¬ Good (49 + x^2 + y^2 + z^2) := by simpa only [add_comm, add_left_comm, add_assoc] using h
  have hxz : ¬ Good (49 + x^2 + z^2 + y^2) := by simpa only [add_comm, add_left_comm, add_assoc] using h
  have hyx : ¬ Good (49 + y^2 + x^2 + z^2) := by simpa only [add_comm, add_left_comm, add_assoc] using h
  have hyz : ¬ Good (49 + y^2 + z^2 + x^2) := by simpa only [add_comm, add_left_comm, add_assoc] using h
  have hzx : ¬ Good (49 + z^2 + x^2 + y^2) := by simpa only [add_comm, add_left_comm, add_assoc] using h
  have hzy : ¬ Good (49 + z^2 + y^2 + x^2) := by simpa only [add_comm, add_left_comm, add_assoc] using h
  rcases hx with hx|hx <;> rcases hy with hy|hy <;> rcases hz with hz|hz
  · have order : (x ≤ y ∧ y ≤ z) ∨ (x ≤ z ∧ z ≤ y) ∨ (y ≤ x ∧ x ≤ z) ∨
        (y ≤ z ∧ z ≤ x) ∨ (z ≤ x ∧ x ≤ y) ∨ (z ≤ y ∧ y ≤ x) := by omega
    rcases order with ⟨p, q⟩ | ⟨p, q⟩ | ⟨p, q⟩ | ⟨p, q⟩ | ⟨p, q⟩ | ⟨p, q⟩
    · exact hxy (units x y z hx hy hz hx7 hy7 hz7 p q
        (reflect hxy hz7 hz7' (by omega)) (reflect hyz hx7 hx7' (by omega))
        (reflect hxz hy7 hy7' (by omega)))
    · exact hxz (units x z y hx hz hy hx7 hz7 hy7 p q
        (reflect hxz hy7 hy7' (by omega)) (reflect hzy hx7 hx7' (by omega))
        (reflect hxy hz7 hz7' (by omega)))
    · exact hyx (units y x z hy hx hz hy7 hx7 hz7 p q
        (reflect hyx hz7 hz7' (by omega)) (reflect hxz hy7 hy7' (by omega))
        (reflect hyz hx7 hx7' (by omega)))
    · exact hyz (units y z x hy hz hx hy7 hz7 hx7 p q
        (reflect hyz hx7 hx7' (by omega)) (reflect hzx hy7 hy7' (by omega))
        (reflect hyx hz7 hz7' (by omega)))
    · exact hzx (units z x y hz hx hy hz7 hx7 hy7 p q
        (reflect hzx hy7 hy7' (by omega)) (reflect hxy hz7 hz7' (by omega))
        (reflect hzy hx7 hx7' (by omega)))
    · exact hzy (units z y x hz hy hx hz7 hy7 hx7 p q
        (reflect hzy hx7 hx7' (by omega)) (reflect hyx hz7 hz7' (by omega))
        (reflect hzx hy7 hy7' (by omega)))
  · rcases le_total x y with p|p
    · exact hxy (two x y z p (reflect hxy hz7 hz7' (by omega))
        (mix_constraints hx hz hx7 hy7 hy7' hxz) (mix_constraints hy hz hy7 hx7 hx7' hyz))
    · exact hyx (two y x z p (reflect hyx hz7 hz7' (by omega))
        (mix_constraints hy hz hy7 hx7 hx7' hyz) (mix_constraints hx hz hx7 hy7 hy7' hxz))
  · rcases le_total x z with p|p
    · exact hxz (two x z y p (reflect hxz hy7 hy7' (by omega))
        (mix_constraints hx hy hx7 hz7 hz7' hxy) (mix_constraints hz hy hz7 hx7 hx7' hzy))
    · exact hzx (two z x y p (reflect hzx hy7 hy7' (by omega))
        (mix_constraints hz hy hz7 hx7 hx7' hzy) (mix_constraints hx hy hx7 hz7 hz7' hxy))
  · rcases le_total y z with p|p
    · exact hxy (one x y z p
        (mix_constraints hx hy hx7 hz7 hz7' hxy) (mix_constraints hx hz hx7 hy7 hy7' hxz))
    · exact hxz (one x z y p
        (mix_constraints hx hz hx7 hy7 hy7' hxz) (mix_constraints hx hy hx7 hz7 hz7' hxy))
  · rcases le_total y z with p|p
    · exact hyz (two y z x p (reflect hyz hx7 hx7' (by omega))
        (mix_constraints hy hx hy7 hz7 hz7' hyx) (mix_constraints hz hx hz7 hy7 hy7' hzx))
    · exact hzy (two z y x p (reflect hzy hx7 hx7' (by omega))
        (mix_constraints hz hx hz7 hy7 hy7' hzx) (mix_constraints hy hx hy7 hz7 hz7' hyx))
  · rcases le_total x z with p|p
    · exact hyx (one y x z p
        (mix_constraints hy hx hy7 hz7 hz7' hyx) (mix_constraints hy hz hy7 hx7 hx7' hyz))
    · exact hyz (one y z x p
        (mix_constraints hy hz hy7 hx7 hx7' hyz) (mix_constraints hy hx hy7 hz7 hz7' hyx))
  · rcases le_total x y with p|p
    · exact hzx (one z x y p
        (mix_constraints hz hx hz7 hy7 hy7' hzx) (mix_constraints hz hy hz7 hx7 hx7' hzy))
    · exact hzy (one z y x p
        (mix_constraints hz hy hz7 hx7 hx7' hzy) (mix_constraints hz hx hz7 hy7 hy7' hzx))
  · simp [hx.1, hy.1, hz.1] at hu

/-- Remove common powers of three by descending, then reflecting a
suitably signed triple when lifting. This ensures a unit modulo three. -/
theorem primitive (n : ℕ) (hn : 0 < n)
    (ht : ∃ x y z : ℤ, x^2 + y^2 + z^2 = (n : ℤ)) :
    ∃ x y z : ℤ, x^2 + y^2 + z^2 = (n : ℤ) ∧
      (x % 3 ≠ 0 ∨ y % 3 ≠ 0 ∨ z % 3 ≠ 0) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    obtain ⟨x, y, z, he⟩ := ht
    by_cases h : x % 3 ≠ 0 ∨ y % 3 ≠ 0 ∨ z % 3 ≠ 0
    · exact ⟨x, y, z, he, h⟩
    push Not at h
    obtain ⟨a, rfl⟩ : (3:ℤ) ∣ x := by omega
    obtain ⟨b, rfl⟩ : (3:ℤ) ∣ y := by omega
    obtain ⟨c, rfl⟩ : (3:ℤ) ∣ z := by omega
    let m := (a^2 + b^2 + c^2).toNat
    have hm : (m : ℤ) = a^2 + b^2 + c^2 :=
      Int.toNat_of_nonneg (by positivity)
    have hnm : (n : ℤ) = 9 * (m : ℤ) := by rw [← he, hm]; ring
    obtain ⟨A, B, C, hsum, hu⟩ :=
      ih m (by omega) (by omega) ⟨a, b, c, hm.symm⟩
    have hs : ∃ p q r : ℤ, p^2 + q^2 + r^2 = (m : ℤ) ∧ (p+q+r) % 3 ≠ 0 := by
      by_cases hz : (A+B+C) % 3 = 0
      · rcases hu with hu|hu|hu
        · exact ⟨-A, B, C, by simpa only [neg_sq] using hsum, by omega⟩
        · exact ⟨A, -B, C, by simpa only [neg_sq] using hsum, by omega⟩
        · exact ⟨A, B, -C, by simpa only [neg_sq] using hsum, by omega⟩
      · exact ⟨A, B, C, hsum, hz⟩
    obtain ⟨p, q, r, hsq, hnz⟩ := hs
    refine ⟨3*p - 2*(p+q+r), 3*q - 2*(p+q+r), 3*r - 2*(p+q+r), ?_, ?_⟩
    · rw [hnm, ← hsq]
      ring
    · left
      omega

theorem includes_seven (x y z : ℕ) :
    Good (49 + (x:ℤ)^2 + (y:ℤ)^2 + (z:ℤ)^2) := by
  let m := x^2 + y^2 + z^2
  have hm : (m : ℤ) = (x:ℤ)^2 + (y:ℤ)^2 + (z:ℤ)^2 := by
    unfold m
    push_cast
    rfl
  by_cases hp : m = 0
  · rw [← show (49:ℤ) + (m:ℤ) = 49 + (x:ℤ)^2 + (y:ℤ)^2 + (z:ℤ)^2 by rw [hm]; ring, hp]
    exact ⟨1, 4, 4, 4, by decide⟩
  obtain ⟨a, b, c, he, hu⟩ := primitive m (by omega) ⟨x, y, z, hm.symm⟩
  obtain ⟨u, hu', hua, ha⟩ := orient a
  obtain ⟨v, hv', hvb, hb⟩ := orient b
  obtain ⟨w, hw', hwc, hc⟩ := orient c
  have h := oriented_good u v w hu' hv' hw' (by tauto)
  rw [hua, hvb, hwc] at h
  rw [hm] at he
  convert h using 1
  linear_combination -he

theorem solution : ∀ n : ℕ, ∃ a b c d : ℕ,
      a ≠ 7 ∧ b ≠ 7 ∧ c ≠ 7 ∧ d ≠ 7 ∧ a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = n := by
  intro n
  obtain ⟨a, b, c, d, rfl⟩ := Nat.sum_four_squares n
  have h : Good ((a:ℤ)^2 + (b:ℤ)^2 + (c:ℤ)^2 + (d:ℤ)^2) := by
    by_cases ha : a = 7
    · subst a
      convert includes_seven b c d using 1
      norm_num
    by_cases hb : b = 7
    · subst b
      convert includes_seven a c d using 1
      norm_num
      ring
    by_cases hc : c = 7
    · subst c
      convert includes_seven a b d using 1
      norm_num
      ring
    by_cases hd : d = 7
    · subst d
      convert includes_seven a b c using 1
      norm_num
      ring
    exact ⟨a, b, c, d, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, rfl⟩
  obtain ⟨p, q, r, s, hp, hp', hq, hq', hr, hr', hs, hs', he⟩ := h
  refine ⟨p.natAbs, q.natAbs, r.natAbs, s.natAbs, by omega, by omega, by omega, by omega, ?_⟩
  apply Int.ofNat_inj.mp
  push_cast
  simpa only [Int.natCast_natAbs, sq_abs] using he


end OpenProblemsAttempt

