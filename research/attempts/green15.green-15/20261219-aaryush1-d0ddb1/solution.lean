import FormalConjectures.GreensOpenProblems.«15»

/-!
# A Lipschitz graph with no three-term progressions

We use the substitution of Jensen Kohlmeyer and Liam Kruer (2026),
as recorded in AkiRA-COM-FP's proof in Open Math Agents PR 6014.
See also the formalization registered at PALOMAR-2026-12-08-000070.

Here we check a sparse certificate by propagating the *forbidden* states
backwards, instead of listing reachable ones. All ancestors of a forbidden
progression are progressions with at most two candidate second differences
per triple of letters. At the first digit where the three positions split,
the transition table rules out reaching such a state.
-/

open Set
open scoped NNReal Fin.NatCast

namespace OpenProblemsAttempt

abbrev Letter := Fin 6
abbrev Digit := Fin 4

def subst : Letter → Digit → Letter :=
  ![![0, 2, 0, 1],
    ![0, 4, 0, 1],
    ![0, 2, 5, 1],
    ![5, 4, 0, 3],
    ![5, 2, 5, 3],
    ![5, 4, 5, 3]]
def slope : Letter → ℤ := ![-3, -2, -1, 1, 2, 3]

/-- Prefix displacements in the four-letter blocks. -/
def displacement (a : Letter) (r : Digit) : ℤ :=
  ∑ j ∈ Finset.range r.val, slope (subst a (j : Digit))

/-- Backwards invariant. Each entry lists possible values of the second
difference at a three-term progression whose descendant might have
second difference zero and constant letter. There are 158 allowed states. -/
def options : Letter → Letter → Letter → List ℤ := 
  ![![![[0], [-1, 0], [-2, 0], [-3], [-2], []],
      ![[0, 2], [0, 1], [0], [-1], [], []],
      ![[0, 4], [0, 3], [0, 2], [], [-2], []],
      ![[6], [5], [], [3], [], []],
      ![[4], [], [4], [], [2], []],
      ![[], [], [], [], [], []]],
    ![![[-1, 0], [-2, 0], [-3, 0], [-4], [], []],
      ![[0, 1], [0], [-1, 0], [-2], [], [-2]],
      ![[0, 3], [0, 2], [0, 1], [], [], []],
      ![[5], [4], [], [2], [], [2]],
      ![[], [], [], [], [], []],
      ![[], [4], [], [2], [], [2]]],
    ![![[-2, 0], [-3, 0], [-4, 0], [], [-2], []],
      ![[0], [-1, 0], [-2, 0], [], [], []],
      ![[0, 2], [0, 1], [0], [], [-2], [-3]],
      ![[], [], [], [], [], []],
      ![[4], [], [4], [], [2], [1]],
      ![[], [], [6], [], [4], [3]]],
    ![![[-3], [-4], [], [-6], [], []],
      ![[-1], [-2], [], [-4], [], [-4]],
      ![[], [], [], [], [], []],
      ![[3], [2], [], [0], [-1, 0], [-2, 0]],
      ![[], [], [], [0, 2], [0, 1], [0]],
      ![[], [2], [], [0, 4], [0, 3], [0, 2]]],
    ![![[-2], [], [-2], [], [-4], []],
      ![[], [], [], [], [], []],
      ![[-2], [], [-2], [], [-4], [-5]],
      ![[], [], [], [-1, 0], [-2, 0], [-3, 0]],
      ![[2], [], [2], [0, 1], [0], [-1, 0]],
      ![[], [], [4], [0, 3], [0, 2], [0, 1]]],
    ![![[], [], [], [], [], []],
      ![[], [-2], [], [-4], [], [-4]],
      ![[], [], [-3], [], [-5], [-6]],
      ![[], [2], [], [-2, 0], [-3, 0], [-4, 0]],
      ![[], [], [1], [0], [-1, 0], [-2, 0]],
      ![[], [2], [3], [0, 2], [0, 1], [0]]]]

def diff (x y z : ℤ) := x + z - 2 * y

theorem zero_allowed : ∀ a : Letter, (0 : ℤ) ∈ options a a a := by decide

def check (a b c : Letter) (r s t : Digit) : Bool :=
  if diff r.val s.val t.val % 4 = 0 then
    (options (subst a r) (subst b s) (subst c t)).all fun e =>
      let l := e - diff (displacement a r) (displacement b s) (displacement c t)
      decide (l % 3 = 0 → diff r.val s.val t.val = 0 ∧ l / 3 ∈ options a b c ∧
        (a = b → b = c → l = 0 → r = s ∧ s = t))
  else true

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8000 in
theorem closed : ∀ (a b c : Letter) (r s t : Digit), check a b c r s t = true := by
  decide +kernel

theorem ancestor (a b c : Letter) (r s t : Digit) (d e : ℤ)
    (hd : 4 * d + diff r.val s.val t.val = 0)
    (he : 3 * e + diff (displacement a r) (displacement b s) (displacement c t) ∈
      options (subst a r) (subst b s) (subst c t)) :
    d = 0 ∧ e ∈ options a b c ∧ (a = b → b = c → e = 0 → r = s ∧ s = t) := by
  have h := closed a b c r s t
  rw [check, if_pos (by omega), List.all_eq_true] at h
  have k := of_decide_eq_true (h _ he)
  rw [add_sub_cancel_right] at k
  obtain ⟨h₁,h₂,h₃⟩ := k (by omega)
  rw [show 3 * e / 3 = e by omega] at h₂
  exact ⟨by omega, h₂, fun hab hbc he0 => h₃ hab hbc (by omega)⟩

noncomputable def symbol (n : ℕ) : Letter :=
  if n = 0 then 0 else subst (symbol (n / 4)) (n : Digit)
termination_by n
decreasing_by omega

theorem symbol_eq (m r : ℕ) (hr : r < 4) :
    symbol (4 * m + r) = subst (symbol m) (r : Digit) := by
  rw [symbol]
  split
  · have hm : m = 0 := by omega
    have he : r = 0 := by omega
    subst m r
    rw [symbol, if_pos rfl]
    rfl
  · have h1 : (4 * m + r) / 4 = m := by omega
    have h2 : ((4 * m + r : ℕ) : Digit) = (r : Digit) := by
      apply Fin.ext
      simp only [Fin.val_natCast]
      omega
    rw [h1, h2]

noncomputable def height (n : ℕ) : ℤ :=
  ∑ j ∈ Finset.range n, slope (symbol j)

theorem block (m k : ℕ) (hk : k ≤ 4) :
    height (4 * m + k) = height (4 * m) +
      ∑ i ∈ Finset.range k, slope (subst (symbol m) (i : Digit)) := by
  rw [height, height, Finset.sum_range_add]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  rw [symbol_eq m j ((Finset.mem_range.mp hj).trans_le hk)]

theorem scale (m : ℕ) : height (4 * m) = 3 * height m := by
  have h : ∀ a : Letter, (∑ j ∈ Finset.range 4, slope (subst a (j : Digit))) =
      3 * slope a := by decide +kernel
  induction m with
  | zero => simp [height]
  | succ m ih =>
    have hi : height (m+1) = height m + slope (symbol m) := Finset.sum_range_succ _ _
    rw [Nat.mul_succ, block m 4 le_rfl, h, ih, hi, mul_add]

theorem digit_step (m : ℕ) (r : Digit) :
    symbol (4 * m + r.val) = subst (symbol m) r ∧
    height (4 * m + r.val) = 3 * height m + displacement (symbol m) r := by
  constructor
  · rw [symbol_eq m r.val r.isLt]
    congr 1
    exact Fin.ext (Nat.mod_eq_of_lt r.isLt)
  · rw [block m r.val r.isLt.le, scale]
    rfl

theorem unpack (n : ℕ) : ∃ (m : ℕ) (r : Digit), n = 4 * m + r.val :=
  ⟨n / 4, ⟨n % 4, by omega⟩, by simp only; omega⟩

theorem descent (N x y z : ℕ) (hn : x + y + z ≤ N)
    (hi : diff x y z = 0)
    (hv : diff (height x) (height y) (height z) ∈ options (symbol x) (symbol y) (symbol z)) :
    x = y ∧ y = z := by
  induction N generalizing x y z with
  | zero => omega
  | succ N ih =>
    obtain ⟨i,r,rfl⟩ := unpack x
    obtain ⟨j,s,rfl⟩ := unpack y
    obtain ⟨k,t,rfl⟩ := unpack z
    have hidx : 4 * diff i j k + diff r.val s.val t.val = 0 := by
      unfold diff at hi ⊢
      omega
    rw [(digit_step i r).1, (digit_step j s).1, (digit_step k t).1,
      (digit_step i r).2, (digit_step j s).2, (digit_step k t).2] at hv
    have hsep (a b c d e f : ℤ) :
        diff (3*a+d) (3*b+e) (3*c+f) = 3 * diff a b c + diff d e f := by
      unfold diff
      ring
    rw [hsep] at hv
    obtain ⟨hp,hq,hres⟩ := ancestor _ _ _ _ _ _ _ _ hidx hv
    obtain ⟨rfl,rfl⟩ := ih i j k (by omega) hp hq
    obtain ⟨rfl,rfl⟩ := hres rfl rfl (by unfold diff; ring)
    exact ⟨rfl, rfl⟩

def colour (a : Letter) : ℤ := 3 ^ a.val

theorem colour_bounds : ∀ a : Letter, 0 ≤ colour a ∧ colour a ≤ 243 := by decide

theorem separates : ∀ a b c : Letter, diff (colour a) (colour b) (colour c) = 0 →
    a = b ∧ b = c := by decide +kernel

noncomputable def F (n : ℕ) := 1000 * height n + colour (symbol n)

theorem rigid (x y z : ℕ) (hi : diff x y z = 0) (hf : diff (F x) (F y) (F z) = 0) :
    x = y ∧ y = z := by
  have hx := colour_bounds (symbol x)
  have hy := colour_bounds (symbol y)
  have hz := colour_bounds (symbol z)
  unfold F diff at hf
  have hc : diff (colour (symbol x)) (colour (symbol y)) (colour (symbol z)) = 0 := by
    unfold diff
    omega
  obtain ⟨h1,h2⟩ := separates _ _ _ hc
  apply descent (x + y + z) x y z le_rfl hi
  have hh : diff (height x) (height y) (height z) = 0 := by
    unfold diff at hc ⊢
    omega
  rw [hh,h1,h2]
  exact zero_allowed _

theorem slope_bounds : ∀ a : Letter, -3 ≤ slope a ∧ slope a ≤ 3 := by decide

theorem height_bound (m n : ℕ) (h : m ≤ n) :
    -3 * ((n : ℤ) - m) ≤ height n - height m ∧
      height n - height m ≤ 3 * ((n : ℤ) - m) := by
  induction n,h using Nat.le_induction with
  | base => simp
  | succ n _ ih =>
    have hs := slope_bounds (symbol n)
    have he : height (n+1) = height n + slope (symbol n) := Finset.sum_range_succ _ _
    rw [he]
    omega

theorem bound (x y : ℕ) : |F x - F y| ≤ 4000 * |(x : ℤ) - y| := by
  have hx := colour_bounds (symbol x)
  have hy := colour_bounds (symbol y)
  unfold F
  rcases lt_trichotomy x y with h|h|h
  · have hh := height_bound x y h.le
    rw [abs_le, abs_of_neg (show (x : ℤ) - y < 0 by omega)]
    omega
  · simp [h]
  · have hh := height_bound y x h.le
    rw [abs_le, abs_of_pos (show 0 < (x : ℤ) - y by omega)]
    omega

theorem solution : ∃ K : ℝ≥0, ∃ f : ℕ → ℤ, LipschitzWith K f ∧
      IsAPOfLengthFree {((n, f n) : ℤ × ℤ) | (n : ℕ)} 3 := by
  refine ⟨4000, F, LipschitzWith.of_dist_le_mul ?_, ?_⟩
  · intro x y
    rw [Int.dist_eq, Nat.dist_eq]
    have h := (Int.cast_le (R := ℝ)).mpr (bound x y)
    push_cast at h
    simpa using h
  · rintro T hs ⟨a,d,hcard,heq⟩
    obtain ⟨x,hx⟩ := hs (show a ∈ T by
      rw [heq]
      exact ⟨0, by norm_num, by simp⟩)
    obtain ⟨y,hy⟩ := hs (show a + d ∈ T by
      rw [heq]
      exact ⟨1, by norm_num, by simp⟩)
    obtain ⟨z,hz⟩ := hs (show a + 2 • d ∈ T by
      rw [heq]
      exact ⟨2, by norm_num, rfl⟩)
    have h : ((x : ℤ), F x) + ((z : ℤ), F z) = ((y : ℤ), F y) + ((y : ℤ), F y) := by
      rw [hx,hz,hy,two_smul]
      abel
    have hi := congrArg Prod.fst h
    have hf := congrArg Prod.snd h
    simp only [Prod.fst_add, Prod.snd_add] at hi hf
    have hxy := (rigid x y z (by unfold diff; omega) (by unfold diff; omega)).1
    rw [hxy,hy] at hx
    have hd : d = 0 := add_left_cancel (hx.trans (add_zero a).symm)
    subst d
    have ht : T = {a} := by
      ext v
      rw [heq]
      simp [show ∃ n : ℕ, n < 3 from ⟨0, by decide⟩, eq_comm]
    rw [ht] at hcard
    simp at hcard

end OpenProblemsAttempt
