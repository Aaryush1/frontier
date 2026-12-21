import CriticalEntropy

/-! Geometric blocks for a walk above a logarithmic wall and a point estimate without a wall. -/

section GateWalk

/- Centered two-point walks with time-dependent restrictions. -/

open Finset Real
open scoped Classical
namespace CollatzVisits.Critical
noncomputable section
namespace Edge

abbrev Gate := ℕ → ℝ → Prop
abbrev Test := ℝ → ℝ

def balanced (q : ℝ) := 1/3 ≤ q ∧ q ≤ 2/3

lemma p_balanced : balanced p := ⟨by linarith [p_range.1],p_range.2.le⟩

variable {q s : ℝ} {f g : Test} {A B : Gate}

lemma balanced.flip (hq : balanced q) : balanced (1-q) :=
  ⟨by linarith [hq.2],by linarith [hq.1]⟩

lemma balanced.pos (hq : balanced q) : 0 < q := by linarith [hq.1]

lemma balanced.lt (hq : balanced q) : q < 1 := by linarith [hq.2]

def mix (q : ℝ) (g : Test) (s : ℝ) := (1-q)*g (s-q) + q*g (s+(1-q))

def screen (U : ℝ → Prop) (f : Test) (s : ℝ) := if U s then f s else 0

def advance (A : Gate) (m : ℕ) : Gate := fun i ↦ A (m+i)

def always : Gate := fun _ _ ↦ True

def one : Test := fun _ ↦ 1

def walk (q : ℝ) (A : Gate) : ℕ → Test → Test
  | 0, f => f
  | t+1, f => mix q (screen (A 1) (walk q (advance A 1) t f))

def free (q : ℝ) (n : ℕ) := walk q always n

lemma mix_mono (hq : balanced q) (hl : f (s-q) ≤ g (s-q))
    (hr : f (s+(1-q)) ≤ g (s+(1-q))) : mix q f s ≤ mix q g s :=
  add_le_add (mul_le_mul_of_nonneg_left hl hq.flip.pos.le) (mul_le_mul_of_nonneg_left hr hq.pos.le)

lemma mix_nonneg (hq : balanced q) (h : ∀ x, 0 ≤ f x) (s : ℝ) : 0 ≤ mix q f s :=
  add_nonneg (mul_nonneg hq.flip.pos.le (h _)) (mul_nonneg hq.pos.le (h _))

lemma mix_const (q c s : ℝ) : mix q (fun _ ↦ c) s = c := by unfold mix;ring

lemma screen_nonneg (U : ℝ → Prop) (h : ∀ x, 0 ≤ f x) (s : ℝ) :
    0 ≤ screen U f s := by unfold screen;split;exact h _;exact le_rfl

lemma walk_nonneg (hq : balanced q) (A : Gate) (n : ℕ) (h : ∀ x, 0 ≤ f x) (s : ℝ) :
    0 ≤ walk q A n f s := by
  induction n generalizing A s with
  | zero => exact h _
  | succ n ih =>
    rw [walk]
    exact mix_nonneg hq (screen_nonneg _ (ih _)) _

lemma walk_step (q : ℝ) (A : Gate) (n : ℕ) (f : Test) :
    walk q A (n+1) f = walk q A n (mix q (screen (A (n+1)) f)) := by
  induction n generalizing A with
  | zero => rfl
  | succ n ih =>
    rw [walk,ih]
    conv_rhs => rw [walk]
    simp only [advance,show 1+(n+1)=n+1+1 by omega]

lemma walk_split (q : ℝ) (A : Gate) (m n : ℕ) (f : Test) :
    walk q A (m+n) f = walk q A m (walk q (advance A m) n f) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [←Nat.add_assoc,walk_step,ih,walk_step q (advance A m)]
    simp only [advance,Nat.add_assoc]

lemma walk_mono (hq : balanced q) {n : ℕ} (h : ∀ x, (0<n → A n x) → f x ≤ g x) (s : ℝ) :
    walk q A n f s ≤ walk q A n g s := by
  induction n generalizing f g with
  | zero => exact h s (fun hn ↦ absurd hn (by omega))
  | succ n ih =>
    rw [walk_step,walk_step]
    have hh (x : ℝ) : screen (A (n+1)) f x ≤ screen (A (n+1)) g x := by
      unfold screen
      split
      · rename_i hx
        exact h x (fun _ ↦ hx)
      exact le_rfl
    exact ih (fun _ _ ↦ mix_mono hq (hh _) (hh _))

lemma walk_relax (hq : balanced q) {n : ℕ}
    (hab : ∀ i, 0 < i → i ≤ n → ∀ x, A i x → B i x)
    (hf : ∀ x, (0<n → B n x) → 0 ≤ f x) (s : ℝ) :
    walk q A n f s ≤ walk q B n f s := by
  induction n generalizing f with
  | zero => exact le_rfl
  | succ n ih =>
    rw [walk_step,walk_step]
    have hg (x : ℝ) : 0 ≤ screen (B (n+1)) f x := by
      unfold screen;split
      · rename_i hx
        exact hf x (fun _ ↦ hx)
      exact le_rfl
    have hh (x : ℝ) : screen (A (n+1)) f x ≤ screen (B (n+1)) f x := by
      by_cases hx : A (n+1) x
      · rw [screen,if_pos hx,screen,if_pos (hab _ (by omega) le_rfl _ hx)]
      rw [screen,if_neg hx]
      exact hg x
    exact (walk_mono (A:=A) (n:=n) hq (fun _ _ ↦ mix_mono hq (hh _) (hh _)) s).trans
      (ih (fun i hi hn ↦ hab i hi (by omega)) (fun _ _ ↦ mix_nonneg hq hg _) )

lemma walk_add (q : ℝ) (A : Gate) (n : ℕ) (f g : Test) (c : ℝ) (s : ℝ) :
    walk q A n (fun x ↦ f x+c*g x) s = walk q A n f s+c*walk q A n g s := by
  induction n generalizing A s with
  | zero => rfl
  | succ n ih =>
    simp only [walk,mix,screen,ih]
    split <;> split <;> ring

lemma walk_const (q : ℝ) (A : Gate) (n : ℕ) (c s : ℝ) :
    walk q A n (fun _ ↦ c) s = c*walk q A n one s := by
  induction n generalizing A s with
  | zero => simp [walk,one]
  | succ n ih =>
    simp only [walk,mix,screen,ih]
    split <;> split <;> ring

lemma free_next (q : ℝ) (n : ℕ) (f : Test) : free q (n+1) f = mix q (free q n f) := by
  rw [free,walk]
  have hh : ∀ g, screen (always 1) g = g := by intro g;funext s;simp [screen,always]
  rw [hh]
  rfl

lemma free_step (q : ℝ) (n : ℕ) (f : Test) : free q (n+1) f = free q n (mix q f) := by
  rw [free,walk_step]
  have hh : screen (always (n+1)) f = f := by funext s;simp [screen,always]
  rw [hh]
  rfl

lemma free_const (q : ℝ) (n : ℕ) (c s : ℝ) : free q n (fun _ ↦ c) s = c := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => rw [free_next,mix,ih,ih];ring

lemma walk_mass (hq : balanced q) (A : Gate) (n : ℕ) (s : ℝ) : walk q A n one s ≤ 1 :=
  (walk_relax (B:=always) hq (fun _ _ _ _ _ ↦ trivial) (fun _ _ ↦ zero_le_one) s).trans_eq
    (free_const q n 1 s)

end Edge
end
end CollatzVisits.Critical

end GateWalk

section FlatWalk

/- Fixed-barrier survival estimates from a bounded exponential potential. -/

open Finset Real
open scoped Classical
namespace CollatzVisits.Critical
noncomputable section
namespace Edge

def flat (D : ℝ) : Gate := fun _ x ↦ -D ≤ x

variable {q L s D : ℝ}

lemma centered (hq : balanced q) (hL : 0 ≤ L) :
    1+L^2/108 ≤ (1-q)*exp (L*q) + q*exp (-L*(1-q)) := by
  have h1 := mul_le_mul_of_nonneg_left (quadratic_exp (mul_nonneg hL hq.pos.le)) hq.flip.pos.le
  have h2 := mul_le_mul_of_nonneg_left (add_one_le_exp (-L*(1-q))) hq.pos.le
  have h3 : (1:ℝ)/27 ≤ (1-q)*q^2 := by
    have hp : (1/3:ℝ)^2 ≤ q^2 := pow_le_pow_left₀ (by norm_num) hq.1 _
    nlinarith [mul_le_mul_of_nonneg_left hp hq.flip.pos.le,hq.flip.1]
  linarith [mul_le_mul_of_nonneg_left h3 (sq_nonneg L)]

lemma mix_reserve (hq : balanced q) (hL : 0 ≤ L) (D s : ℝ) :
    mix q (reserve D L) s ≤ reserve D L s - (L^2/108)*kernel D L s := by
  have h := mul_le_mul_of_nonneg_left (centered hq hL) (exp_pos (-L*height D s)).le
  unfold mix reserve kernel
  rw [show -L*height D (s-q) = -L*height D s + L*q by unfold height;ring,
      show -L*height D (s+(1-q)) = -L*height D s + -L*(1-q) by unfold height;ring,
      exp_add,exp_add]
  linarith

lemma walk_flat (q D : ℝ) (n : ℕ) (f : Test) :
    walk q (flat D) (n+1) f = mix q (screen (flat D 1) (walk q (flat D) n f)) := rfl

lemma flat_next (hq : balanced q) (hs : -D ≤ s) (n : ℕ) (f g : Test)
    (h : ∀ x, -D ≤ x → walk q (flat D) n f x ≤ g x)
    (hg : ∀ x, -D-1 ≤ x → 0 ≤ g x) :
    walk q (flat D) (n+1) f s ≤ mix q g s := by
  have hh (x : ℝ) (hx : -D-1 ≤ x) : screen (flat D 1) (walk q (flat D) n f) x ≤ g x := by
    unfold screen
    split
    · exact h x (by assumption)
    exact hg x hx
  rw [walk_flat]
  exact mix_mono hq (hh _ (by linarith [hq.lt])) (hh _ (by linarith [hq.lt]))

lemma flat_capital (hq : balanced q) (hs : -D ≤ s) (n : ℕ) :
    walk q (flat D) n (height D) s ≤ height D s := by
  induction n generalizing s with
  | zero => exact le_rfl
  | succ n ih =>
    apply (flat_next hq hs n _ (height D) (fun _ hx ↦ ih hx)
      (fun _ hx ↦ by unfold height;linarith)).trans_eq
    unfold mix height
    ring

lemma flat_weighted (hq : balanced q) (hs : -D ≤ s) {M : ℝ} (hM : 0 ≤ M)
    (hL : 0 ≤ L) (he : M*(L^2/108)=1) (n : ℕ) :
    (n:ℝ)*walk q (flat D) n one s ≤ (M+n)*reserve D L s := by
  induction n generalizing s with
  | zero =>
    rw [Nat.cast_zero,zero_mul,add_zero]
    exact mul_nonneg hM (reserve_ge hL (by linarith))
  | succ n ih =>
    have hh (x : ℝ) (hx : -D-1 ≤ x) :
        (n:ℝ) * screen (flat D 1) (walk q (flat D) n one) x ≤ (M+n)*reserve D L x := by
      unfold screen
      split
      · exact ih (by assumption)
      rw [mul_zero]
      exact mul_nonneg (by positivity) (reserve_ge hL hx)
    have ht : (n:ℝ) * walk q (flat D) (n+1) one s ≤ (M+n)*mix q (reserve D L) s := by
      rw [walk_flat,mix,mix]
      linarith [mul_le_mul_of_nonneg_left (hh (s-q) (by linarith [hq.lt])) hq.flip.pos.le,
        mul_le_mul_of_nonneg_left (hh (s+(1-q)) (by linarith [hq.lt])) hq.pos.le]
    have hk : 1 ≤ (M+n)*(L^2/108) := by
      nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) (sq_nonneg L)]
    have hu := ht.trans (mul_le_mul_of_nonneg_left (mix_reserve hq hL D s) (by positivity))
    have hv := mul_le_mul_of_nonneg_right hk (show 0 ≤ kernel D L s from (exp_pos _).le)
    have hw : reserve D L s + kernel D L s = 1 := by unfold reserve;ring
    rw [Nat.cast_add,Nat.cast_one]
    linarith [walk_mass hq (flat D) (n+1) s]

theorem flat_survival (hq : balanced q) (hs : -D ≤ s) {n N : ℕ} (hN : 0<N) (hn : N^2 ≤ n) :
    (N:ℝ)*walk q (flat D) n one s ≤ 109*height D s := by
  have ht : (N:ℝ)^2 ≤ n := by exact_mod_cast hn
  have hp : (0:ℝ)<n := lt_of_lt_of_le (by positivity) ht
  have hh := flat_weighted (M:=108*(N:ℝ)^2) (L:=(N:ℝ)⁻¹) hq hs (by positivity)
    (by positivity) (by field_simp) n
  have hu : (n:ℝ)*walk q (flat D) n one s ≤ 109*n*((N:ℝ)⁻¹*height D s) := by
    apply hh.trans
    have h0 := reserve_ge (D:=D) (s:=s) (by positivity : 0≤(N:ℝ)⁻¹) (by linarith)
    exact mul_le_mul (by linarith) (reserve_le _ _ _) h0 (by positivity)
  have hv : walk q (flat D) n one s ≤ 109*((N:ℝ)⁻¹*height D s) := by
    apply le_of_mul_le_mul_left _ hp
    linarith
  field_simp at hv
  linarith

end Edge
end
end CollatzVisits.Critical

end FlatWalk

section Receding

/- The survival exponent is unchanged when the wall moves by a fixed amount per geometric block. -/

open Finset Real
open scoped Classical
namespace CollatzVisits.Critical
noncomputable section
namespace Edge

def level (j : ℕ) : ℝ := depth j+1

def wall (i : ℕ) : ℝ := level (Nat.log 4 i)

def wing : Gate := fun i x ↦ -wall i ≤ x

def mass (q : ℝ) (j : ℕ) (s : ℝ) := walk q wing (4^j) one s

def worth (q : ℝ) (j : ℕ) (s : ℝ) := walk q wing (4^j) (height (level (j+1))) s

def wingPrice := 218 * exp 3488

variable {q s : ℝ}

lemma level_step (j : ℕ) : level (j+1) = level j+16 := by
  unfold level depth
  push_cast
  ring

lemma wall_at (j : ℕ) : wall (4^j) = level j := by rw [wall,Nat.log_pow (by decide)]

lemma wall_le {i j : ℕ} (hi : i ≤ 4^j) : wall i ≤ level j := by
  have hh := Nat.log_monotone (b:=4) hi
  rw [Nat.log_pow (by decide)] at hh
  unfold wall level depth
  gcongr

lemma level_ge (j : ℕ) : 17 ≤ level j := by unfold level depth;push_cast;linarith

lemma wing_at (j : ℕ) (x : ℝ) : wing (4^j) x ↔ -level j ≤ x := by rw [wing,wall_at]

lemma wing_relax (hq : balanced q) {j a n : ℕ} (hn : 0<n) (h : a+n ≤ 4^j) (f : Test)
    (hf : ∀ x, -level j ≤ x → 0 ≤ f x) (s : ℝ) :
    walk q (advance wing a) n f s ≤ walk q (flat (level j)) n f s := by
  apply walk_relax hq
  · intro i _ hi x hx
    exact (neg_le_neg (wall_le (show a+i ≤ 4^j by omega))).trans hx
  intro x hx
  exact hf _ (hx hn)

lemma worth_initial (hq : balanced q) (hs : -17 ≤ s) : worth q 0 s ≤ s+34 := by
  have hh : -level 1 ≤ s := by linarith [level_ge 1]
  have hv := wing_relax hq (j:=1) (a:=0) (n:=1) (by decide) (by decide) (height (level 1))
    (fun _ hx ↦ by unfold height;linarith) s
  have hu := hv.trans (flat_capital hq hh _)
  have ha : advance wing 0 = wing := by funext i;rw [advance,zero_add]
  rw [ha] at hu
  norm_num [height,level,depth] at hu
  norm_num [worth,height,level,depth]
  linarith

def gap (j : ℕ) := 4^(j+1)-4^j

lemma gap_big (j : ℕ) : (2^j)^2 ≤ gap j := by
  rw [←pow_mul,Nat.mul_comm,pow_mul]
  unfold gap
  rw [pow_succ]
  norm_num
  omega

lemma gap_eq (j : ℕ) : 4^j + gap j = 4^(j+1) := by
  rw [gap,pow_succ]
  omega

lemma gap_pos (j : ℕ) : 0 < gap j := lt_of_lt_of_le (by positivity) (gap_big j)

lemma mass_step (hq : balanced q) (j : ℕ) (s : ℝ) :
    (2:ℝ)^j*mass q (j+1) s ≤ 109*worth q j s := by
  have hN : (0:ℝ)<2^j := by positivity
  have hh : mass q (j+1) s ≤ walk q wing (4^j)
      (fun x ↦ (109/(2:ℝ)^j)*height (level (j+1)) x) s := by
    unfold mass
    rw [←gap_eq j,walk_split]
    apply walk_mono hq
    intro x hx
    have hx' := (wing_at j x).mp (hx (by positivity))
    have hl : -level (j+1) ≤ x := by rw [level_step];linarith
    apply (wing_relax hq (gap_pos j) (gap_eq j).le one (fun _ _ ↦ zero_le_one) _).trans
    have hb := flat_survival hq hl (by positivity) (gap_big j)
    rw [Nat.cast_pow,Nat.cast_ofNat] at hb
    rw [div_mul_eq_mul_div,le_div_iff₀ hN,mul_comm]
    exact hb
  have hm (f : Test) (c : ℝ) :
      walk q wing (4^j) (fun x ↦ c*f x) s = c*walk q wing (4^j) f s := by
    have hz := walk_const q wing (4^j) 0 s
    simpa only [hz,zero_mul,zero_add] using walk_add q wing (4^j) (fun _ ↦ 0) f c s
  rw [hm] at hh
  unfold worth
  field_simp at hh
  linarith

lemma worth_step (hq : balanced q) (j : ℕ) (s : ℝ) :
    worth q (j+1) s ≤ worth q j s + 16*mass q (j+1) s := by
  have hh : walk q wing (4^(j+1)) (height (level (j+1))) s ≤ worth q j s := by
    rw [←gap_eq j,walk_split]
    apply walk_mono hq
    intro x hx
    have hx' := (wing_at j x).mp (hx (by positivity))
    have hl : -level (j+1) ≤ x := by rw [level_step];linarith
    exact (wing_relax hq (gap_pos j) (gap_eq j).le (height (level (j+1)))
      (fun _ hu ↦ by unfold height;linarith) x).trans (flat_capital hq hl _)
  have he : height (level (j+1+1)) = fun x ↦ height (level (j+1)) x + 16*one x := by
    funext x
    rw [level_step (j+1)]
    unfold height one
    ring
  rw [worth,he,walk_add,mass]
  exact add_le_add hh le_rfl

lemma worth_bound (hq : balanced q) (hs : -17 ≤ s) (j : ℕ) :
    worth q j s ≤ exp (3488-3488/2^j)*(s+34) := by
  induction j with
  | zero => simpa using worth_initial hq hs
  | succ j ih =>
    have h := mass_step hq j s
    have hN : (0:ℝ)<2^j := by positivity
    have hv : worth q (j+1) s ≤ (1744/2^j+1)*worth q j s := by
      apply (worth_step hq j s).trans
      rw [add_mul,one_mul,add_comm _ (worth _ _ _),div_mul_eq_mul_div]
      gcongr
      rw [le_div_iff₀ hN]
      linarith
    apply (hv.trans (mul_le_mul_of_nonneg_left ih (by positivity))).trans
    have hz : 0 ≤ s+34 := by linarith
    apply (mul_le_mul_of_nonneg_right (add_one_le_exp _) (by positivity)).trans_eq
    rw [←mul_assoc,←exp_add,pow_succ]
    congr 2
    field_simp
    ring

theorem wing_survival (hq : balanced q) (hs : -17 ≤ s) (j : ℕ) :
    (2:ℝ)^j*mass q j s ≤ wingPrice*(s+34) := by
  have h1 := exp_le_exp.mpr (by norm_num : (0:ℝ)≤3488)
  rw [exp_zero] at h1
  have h2 : 0 ≤ s+34 := by linarith
  cases j with
  | zero =>
    rw [pow_zero,one_mul,wingPrice]
    apply (walk_mass hq wing (4^0) s).trans
    nlinarith
  | succ j =>
    have hh := (worth_bound hq hs j).trans (mul_le_mul_of_nonneg_right
      (exp_le_exp.mpr (sub_le_self _ (by positivity))) h2)
    rw [pow_succ,wingPrice]
    linarith [mass_step hq j s]

end Edge
end
end CollatzVisits.Critical

end Receding

section FreeEstimate

/- A one-step covariance identity gives a local bound for the unconstrained middle walk. -/

open Finset Real
open scoped Classical
namespace CollatzVisits.Critical
noncomputable section
namespace Edge

variable {q : ℝ}

def diff (q : ℝ) (f : Test) (x : ℝ) := f (x+(1-q)) - f (x-q)

def dot (s : ℝ) (f : Test) (x : ℝ) := (x-s)*f x

def hit (z : ℝ) (x : ℝ) : ℝ := if x=z then 1 else 0

lemma mix_diff (q : ℝ) (f : Test) : diff q (mix q f) = mix q (diff q f) := by
  funext x
  unfold mix diff
  rw [show x+(1-q)-q=x-q+(1-q) by ring_nf]
  ring_nf

lemma mix_dot (q s : ℝ) (f : Test) :
    mix q (dot s f) = (fun x ↦ dot s (mix q f) x + q*(1-q)*diff q f x) := by
  funext x
  unfold mix dot diff
  ring_nf

lemma free_lin (q : ℝ) (n : ℕ) (f g : Test) (c s : ℝ) :
    free q n (fun x ↦ f x+c*g x) s = free q n f s+c*free q n g s :=
  walk_add _ _ _ _ _ _ _

theorem stein (q s : ℝ) (f : Test) (n : ℕ) :
    free q (n+1) (dot s f) s = ((n:ℝ)+1)*q*(1-q)*free q n (diff q f) s := by
  induction n generalizing f with
  | zero =>
    rw [free_step,mix_dot]
    change dot s (mix q f) s + q*(1-q)*diff q f s = ((↑(0:ℕ):ℝ)+1)*q*(1-q)*diff q f s
    simp [dot]
  | succ n ih =>
    rw [free_step,mix_dot,free_lin,ih,mix_diff,←free_step]
    push_cast
    ring_nf

lemma variance (q s : ℝ) (n : ℕ) :
    free q (n+1) (fun x ↦ (x-s)^2) s = ((n:ℝ)+1)*q*(1-q) := by
  let f : Test := fun x ↦ x-s
  have hh : diff q f = fun _ ↦ 1 := by funext x;unfold f diff;ring_nf
  have ht : dot s f = (fun x ↦ (x-s)^2) := by funext x;unfold f dot;ring_nf
  rw [←ht,stein,hh,free_const,mul_one]

lemma free_mul (q : ℝ) (n : ℕ) (f : Test) (c s : ℝ) :
    free q n (fun x ↦ c*f x) s = c*free q n f s := by
  simpa [free_const] using free_lin q n (fun _ ↦ 0) f c s

lemma free_mono (hq : balanced q) {n : ℕ} {f g : Test} (h : ∀ x, f x ≤ g x) (s : ℝ) :
    free q n f s ≤ free q n g s := walk_mono hq (fun _ _ ↦ h _) _

lemma bounded_covariance (hq : balanced q) {n N : ℕ} (hn : N^2 ≤ n) (s : ℝ)
    (f : Test) (hf : ∀ x, f x = 0 ∨ f x = 1) :
    2*N * free q (n+1) (dot s f) s ≤ 2*((n:ℝ)+1) := by
  have hh (x : ℝ) : (2*(N:ℝ))*dot s f x ≤ (x-s)^2 + (N:ℝ)^2 * 1 := by
    unfold dot
    rcases hf x with h|h <;> rw [h] <;> nlinarith [sq_nonneg (x-s-N),sq_nonneg (x-s)]
  have ht := free_mono (n:=n+1) hq hh s
  rw [free_mul,free_lin,variance,free_const] at ht
  have hv : q*(1-q) ≤ 1 := by nlinarith [hq.pos,hq.lt]
  have hm : (N:ℝ)^2 ≤ n := by exact_mod_cast hn
  linarith [mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ (n:ℝ)+1)]

lemma diff_hit (q z x : ℝ) :
    hit z x ≤ diff q (fun u ↦ if z+(1-q) ≤ u then 1 else 0) x := by
  simp only [hit,diff]
  split
  · rename_i h
    subst x
    rw [if_pos le_rfl,if_neg (by linarith : ¬ z+(1-q) ≤ z-q)]
    norm_num
  split <;> split <;> norm_num
  linarith

theorem point_bound (hq : balanced q) {n N : ℕ} (hn : N^2 ≤ n) (hN : 0<N) (s z : ℝ) :
    free q n (hit z) s ≤ 9/N := by
  let f : Test := fun x ↦ if z+(1-q) ≤ x then 1 else 0
  have hf (x : ℝ) : f x = 0 ∨ f x = 1 := by unfold f;split <;> simp
  have hh := bounded_covariance hq hn s f hf
  rw [stein] at hh
  have hv : 1/9 ≤ q*(1-q) := by
    nlinarith [mul_le_mul hq.1 hq.flip.1 (by norm_num : (0:ℝ)≤1/3) hq.pos.le]
  have hu : (N:ℝ)*(q*(1-q)*free q n (diff q f) s) ≤ 1 := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < 2*((n:ℝ)+1))
    linarith
  apply (free_mono hq (diff_hit q z) s).trans
  rw [le_div_iff₀ (by positivity)]
  by_cases h : 0 ≤ free q n (diff q f) s
  · have h1 := mul_le_mul_of_nonneg_right hv (mul_nonneg (Nat.cast_nonneg (α:=ℝ) N) h)
    linarith
  exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge h) (by positivity)).trans (by norm_num)

end Edge
end
end CollatzVisits.Critical

end FreeEstimate
