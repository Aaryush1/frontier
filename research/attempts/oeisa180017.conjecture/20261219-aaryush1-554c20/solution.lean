import FormalConjectures.OEIS.«180017»

/-!
# Many representations by differences of digit sums

Mira Leung proved the infinitude statement (PALOMAR-2026-12-10-000004,
https://github.com/google-deepmind/formal-conjectures/pull/9350).
We use the same broad ingredients of carry-free addition, second moments
and a finite starting interval. Here the exponent of three is chosen
directly from the target. We also count the number of solutions.
-/

open Finset
namespace OpenProblemsAttempt
noncomputable section

def ds (b n : ℕ) : ℕ := (Nat.digits b n).sum

@[simp] lemma ds_zero (b : ℕ) : ds b 0 = 0 := by simp [ds]

lemma ds_shift {b e : ℕ} (hb : 1 < b) (m : ℕ) :
    ds b (b^e*m) = ds b m := by
  rcases eq_or_ne m 0 with h|h
  · simp [h]
  simp [ds,Nat.digits_base_pow_mul hb (Nat.pos_of_ne_zero h)]

lemma ds_sum {b e x : ℕ} (hb : 1 < b) (hx : x < b^e) (m : ℕ) :
    ds b (x + b^e*m) = ds b x + ds b m := by
  rcases eq_or_ne m 0 with h|h
  · simp [h]
  have hl := (Nat.digits_length_le_iff (k:=e) hb x).mpr hx
  have hi := Nat.digits_append_zeroes_append_digits
    (n:=x) (k:=e-(Nat.digits b x).length) hb (Nat.pos_of_ne_zero h)
  rw [Nat.add_sub_of_le hl] at hi
  simp [ds, ← hi]

lemma ds_split {b : ℕ} (hb : 1 < b) (e n : ℕ) :
    ds b n = ds b (n % b^e) + ds b (n / b^e) := by
  have h := ds_sum (e:=e) hb (Nat.mod_lt n (by positivity)) (n/b^e)
  rwa [Nat.mod_add_div] at h

lemma ds_small {b x : ℕ} (hx : x < b) : ds b x = x := by
  rcases eq_or_ne x 0 with h|h
  · simp [h]
  simp [ds,Nat.digits_of_lt _ _ h hx]

lemma ds_append {b j : ℕ} (hb : 1 < b) (hj : j < b) (i : ℕ) :
    ds b (j + b*i) = j + ds b i := by
  simpa only [pow_one, ds_small hj] using
    ds_sum (b:=b) (e:=1) (x:=j) hb (by rwa [pow_one]) i

/-- Twice the sum of digits, centered at its mean on a full block. -/
def err (b e x : ℕ) : ℤ := 2*(ds b x : ℤ) - ((b:ℤ)-1)*e

lemma sum_blocks (b n : ℕ) (f : ℕ → ℤ) :
    (∑ i ∈ range (n*b), f i) =
      ∑ i ∈ range n, ∑ j ∈ range b, f (j + b*i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.succ_mul, sum_range_add, ih, sum_range_succ]
    congr 1
    apply sum_congr rfl
    intro x _
    congr 1
    ring

lemma err_append (b n j i : ℕ) (hb : 1 < b) (hj : j < b) :
    err b (n+1) (j+b*i) = err b n i + (2*(j:ℤ)-((b:ℤ)-1)) := by
  unfold err
  rw [ds_append hb hj]
  push_cast
  ring

lemma moment_step {b C : ℕ} (h : b=2 ∧ C=1 ∨ b=3 ∧ C=3) (n i : ℕ) :
    (∑ j ∈ range b, err b (n+1) (j+b*i)^2) ≤
      (b:ℤ)*err b n i^2 + (b:ℤ)*C := by
  have hb : 1 < b := by omega
  calc
    _ = ∑ j ∈ range b, (err b n i + (2*(j:ℤ)-((b:ℤ)-1)))^2 := by
      exact sum_congr rfl fun j hj => by rw [err_append _ _ _ _ hb (mem_range.mp hj)]
    _ ≤ _ := by
      rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
        simp only [sum_range_succ,sum_range_zero] <;> push_cast <;> linarith

lemma moment {b C : ℕ} (h : b=2 ∧ C=1 ∨ b=3 ∧ C=3) (n : ℕ) :
    (∑ i ∈ range (b^n), err b n i^2) ≤ (C:ℤ)*n*(b:ℤ)^n := by
  induction n with
  | zero => simp [err]
  | succ n ih =>
    rw [pow_succ, sum_blocks]
    calc
      _ ≤ ∑ i ∈ range (b^n), ((b:ℤ)*err b n i^2 + (b:ℤ)*C) :=
        sum_le_sum fun i _ => moment_step h n i
      _ ≤ _ := by
        rw [sum_add_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul]
        push_cast
        rw [pow_succ]
        linarith only [mul_le_mul_of_nonneg_left ih (Nat.cast_nonneg (α:=ℤ) b)]

/-- Map each sample injectively to one of m copies of the standard
digit block. The extra coordinate controls multiplicities. -/
lemma charge {b C : ℕ} (h : b=2 ∧ C=1 ∨ b=3 ∧ C=3)
    (e N m K : ℕ) (f g : ℕ → ℕ)
    (hf : ∀ i < N, f i < b^e) (hg : ∀ i < N, g i < m)
    (hin : ∀ i j, g i = g j → f i = f j → i = j)
    (hs : m * b^e ≤ K*N) :
    (∑ i ∈ range N, err b e (f i)^2) ≤ (C:ℤ)*e*K*N := by
  let F : ℕ → ℕ × ℕ := fun i => (g i,f i)
  let A := range m ×ˢ range (b^e)
  have hi : Set.InjOn F (↑(range N) : Set ℕ) := by
    intro i _ j _ he
    exact hin _ _ (congrArg Prod.fst he) (congrArg Prod.snd he)
  have hsub : (range N).image F ⊆ A := by
    intro p hp
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
    have hlt := mem_range.mp hi
    exact mem_product.mpr ⟨mem_range.mpr (hg _ hlt),mem_range.mpr (hf _ hlt)⟩
  calc
    _ = ∑ p ∈ (range N).image F, err b e p.2^2 := (sum_image hi).symm
    _ ≤ ∑ p ∈ A, err b e p.2^2 :=
      sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)
    _ = (m:ℤ) * ∑ x ∈ range (b^e), err b e x^2 := by
      rw [sum_product]
      simp
    _ ≤ (m:ℤ)*((C:ℤ)*e*(b:ℤ)^e) :=
      mul_le_mul_of_nonneg_left (moment h e) (Nat.cast_nonneg _)
    _ ≤ _ := by
      have h' : (m:ℤ)*(b:ℤ)^e ≤ (K:ℤ)*N := by exact_mod_cast hs
      linarith only [mul_le_mul_of_nonneg_left h' (by positivity : 0 ≤ (C:ℤ)*e)]

lemma low_cost {b C : ℕ} (h : b=2 ∧ C=1 ∨ b=3 ∧ C=3)
    {e N M : ℕ} (hc : (b^e).Coprime M) (hs : b^e ≤ N) :
    (∑ i ∈ range N, err b e ((M*i) % b^e)^2) ≤ (C:ℤ)*e*2*N := by
  have hb : 1 < b := by omega
  refine charge h e N (N / b^e + 1) 2 _ (fun i => i / b^e)
    (fun _ _ => Nat.mod_lt _ (by positivity))
    (fun _ hi => Nat.lt_succ_of_le (Nat.div_le_div_right hi.le)) ?_ ?_
  · intro i j h₁ h₂
    have he : M*i ≡ M*j [MOD b^e] := h₂
    have he' := Nat.ModEq.cancel_left_of_coprime hc he
    change i % b^e = j % b^e at he'
    have hi := Nat.mod_add_div i (b^e)
    rw [h₁,he',Nat.mod_add_div] at hi
    exact hi.symm
  · nlinarith [Nat.div_mul_le_self N (b^e)]

lemma high_cost {b C : ℕ} (h : b=2 ∧ C=1 ∨ b=3 ∧ C=3)
    {e t N M K : ℕ} (hM : 0 < M) (hu : M ≤ b^e) (hl : b^e ≤ 3*M)
    (hs : N ≤ b^t) (hs' : 3*b^t ≤ K*N) :
    (∑ i ∈ range N, err b t (M*i / b^e)^2) ≤ (C:ℤ)*t*K*N := by
  have hb : 1 < b := by omega
  refine charge h t N 3 K _ (fun i => i % 3) ?_ (fun _ _ => Nat.mod_lt _ (by decide))
    ?_ hs'
  · intro i hi
    rw [Nat.div_lt_iff_lt_mul (by positivity)]
    calc
      M * i < M * b^t := Nat.mul_lt_mul_of_pos_left (hi.trans_le hs) hM
      _ ≤ _ := by rw [mul_comm]; gcongr
  · intro i j him hed
    have near : ∀ x y : ℕ, M*x / b^e = M*y / b^e → x < y+3 := by
      intro x y he
      have h₁ := Nat.mod_add_div (M*x) (b^e)
      rw [he] at h₁
      have h₂ : b^e * (M*y / b^e) ≤ M*y := by rw [mul_comm]; exact Nat.div_mul_le_self _ _
      apply (mul_lt_mul_iff_right₀ hM).mp
      rw [Nat.mul_add, Nat.mul_comm M 3]
      have h₃ := Nat.mod_lt (M*x) (show 0 < b^e by positivity)
      rw [add_comm (M*y)]
      exact h₁.symm.trans_lt (Nat.add_lt_add_of_lt_of_le (h₃.trans_le hl) h₂)
    have h₁ := near i j hed
    have h₂ := near j i hed.symm
    omega

lemma a_eq (x : ℕ) : OeisA180017.a x = (ds 3 x:ℤ) - ds 2 x := rfl

def Window (s : ℕ) : Prop :=
  ∀ z : ℤ, -(s:ℤ) ≤ z → z ≤ s → ∃ x : ℕ, x < 2^(16*s) ∧ OeisA180017.a x = z

lemma add_shift {r p q x : ℕ} (hr : r ≤ p) (hq : 2^r ≤ 3^q)
    (hx : x < 2^r) (i : ℕ) :
    OeisA180017.a (x + 2^p * 3^q * i) =
      OeisA180017.a x + ((ds 3 (2^p*i) : ℤ) - ds 2 (3^q*i)) := by
  rw [a_eq,a_eq]
  have h₃ : ds 3 (x+2^p*3^q*i) = ds 3 x + ds 3 (2^p*i) := by
    rw [Nat.mul_comm (2^p), mul_assoc]
    exact ds_sum (by decide) (hx.trans_le hq) _
  have h₂ : ds 2 (x+2^p*3^q*i) = ds 2 x + ds 2 (3^q*i) := by
    rw [mul_assoc]
    exact ds_sum (by decide) (hx.trans_le (Nat.pow_le_pow_right (by decide) hr)) _
  rw [h₃,h₂]
  push_cast
  ring

/-- Divide-and-conquer evaluation on a block of up to 2^k digits. -/
def tree (b k : ℕ) : ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ) (fun x => x)
    (fun j f x =>
      if x < b then x else
      let v := b^(2^j)
      f (x%v) + f (x/v)) k

lemma tree_ok {b : ℕ} (hb : 1 < b) (k x : ℕ) (hx : x < b^(2^k)) :
    ds b x = tree b k x := by
  induction k generalizing x with
  | zero =>
    simp only [pow_zero,pow_one] at hx
    exact ds_small hx
  | succ k ih =>
    change ds b x = if x < b then x else
      tree b k (x % b^(2^k)) + tree b k (x / b^(2^k))
    split_ifs with h
    · exact ds_small h
    rw [ds_split hb (2^k) x, ih _ (Nat.mod_lt x (by positivity)), ih]
    rwa [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, ← mul_two, ← pow_succ]

def Shift (s : ℕ) (d : ℤ) : Prop :=
  ∃ p q : ℕ, 16*s ≤ p ∧ 2^(16*s) ≤ 3^q ∧ p+2*q+1 ≤ 64*s ∧
    (ds 3 (2^p) : ℤ) - ds 2 (3^q) = d

lemma certify (s : ℕ) (d : ℤ) (p q k : ℕ)
    (hc : 16*s ≤ p ∧ 2^(16*s) ≤ 3^q ∧ p+2*q+1 ≤ 64*s ∧
      2^p < 3^(2^k) ∧ 3^q < 2^(2^k) ∧
      (tree 3 k (2^p) : ℤ) - tree 2 k (3^q) = d) : Shift s d := by
  refine ⟨p,q,hc.1,hc.2.1,hc.2.2.1,?_⟩
  rw [tree_ok (by decide : 1<3) k _ hc.2.2.2.1, tree_ok (by decide : 1<2) k _ hc.2.2.2.2.1]
  exact hc.2.2.2.2.2

lemma extend {s : ℕ} (hw : Window s) {d : ℤ} (hs : Shift s d)
    (z : ℤ) (hz₁ : -(s:ℤ) ≤ z-d) (hz₂ : z-d ≤ s) :
    ∃ x : ℕ, x < 2^(16*(4*s)) ∧ OeisA180017.a x = z := by
  obtain ⟨p,q,hp,hq,hpq,hd⟩ := hs
  obtain ⟨x,hx,hz⟩ := hw (z-d) hz₁ hz₂
  refine ⟨x + 2^p*3^q*1,?_,?_⟩
  · have h₁ : 2^p*3^q ≤ 2^(p+2*q) := by
      rw [pow_add (2:ℕ) p, pow_mul]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) q)
    have h₂ := hx.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2)
      (show 16*s ≤ p+2*q by omega))
    apply lt_of_lt_of_le _ (Nat.pow_le_pow_right (by decide : 0 < 2)
      (show p+2*q+1 ≤ 16*(4*s) by omega))
    rw [pow_succ]
    omega
  · rw [add_shift hp hq hx 1,Nat.mul_one,Nat.mul_one,hd,hz]
    ring

lemma quadruple {s : ℕ} (hw : Window s)
    (h₁ : Shift s (-4*(s:ℤ))) (h₂ : Shift s (-2*(s:ℤ)))
    (h₃ : Shift s (2*(s:ℤ))) (h₄ : Shift s (4*(s:ℤ))) : Window (4*s) := by
  intro z hz hz'
  by_cases low : z < -3*(s:ℤ)
  · exact extend hw h₁ z (by omega) (by omega)
  by_cases neg : z < -(s:ℤ)
  · exact extend hw h₂ z (by omega) (by omega)
  by_cases mid : z ≤ (s:ℤ)
  · obtain ⟨x,hx,h⟩ := hw z (by omega) mid
    exact ⟨x,hx.trans_le (Nat.pow_le_pow_right (by decide) (by omega)),h⟩
  by_cases pos : z < 3*(s:ℤ)
  · exact extend hw h₃ z (by omega) (by omega)
  exact extend hw h₄ z (by omega) (by omega)

lemma start : Window 1 := by
  intro z hz hz'
  norm_num at hz hz'
  interval_cases z
  · exact ⟨3,by decide,by decide +kernel⟩
  · exact ⟨0,by decide,by decide +kernel⟩
  · exact ⟨2,by decide,by decide +kernel⟩

set_option maxHeartbeats 3500000 in
lemma example_4 : Window 4 := by
  apply quadruple (s:=1) start
  · exact certify _ _ 19 21 6 (by decide +kernel)
  · exact certify _ _ 16 14 5 (by decide +kernel)
  · exact certify _ _ 16 12 5 (by decide +kernel)
  · exact certify _ _ 17 12 5 (by decide +kernel)

set_option maxHeartbeats 3500000 in
lemma example_16 : Window 16 := by
  apply quadruple (s:=4) example_4
  · exact certify _ _ 64 70 7 (by decide +kernel)
  · exact certify _ _ 64 60 7 (by decide +kernel)
  · exact certify _ _ 64 57 7 (by decide +kernel)
  · exact certify _ _ 77 42 7 (by decide +kernel)

set_option maxHeartbeats 3500000 in
lemma example_64 : Window 64 := by
  apply quadruple (s:=16) example_16
  · exact certify _ _ 257 278 9 (by decide +kernel)
  · exact certify _ _ 256 256 9 (by decide +kernel)
  · exact certify _ _ 256 181 9 (by decide +kernel)
  · exact certify _ _ 275 167 9 (by decide +kernel)

set_option maxHeartbeats 3500000 in
lemma example_256 : Window 256 := by
  apply quadruple (s:=64) example_64
  · exact certify _ _ 1025 1139 11 (by decide +kernel)
  · exact certify _ _ 1024 958 11 (by decide +kernel)
  · exact certify _ _ 1027 648 11 (by decide +kernel)
  · exact certify _ _ 1123 658 11 (by decide +kernel)

set_option maxHeartbeats 3500000 in
lemma example_1024 : Window 1024 := by
  apply quadruple (s:=256) example_256
  · exact certify _ _ 4096 4540 13 (by decide +kernel)
  · exact certify _ _ 4096 3911 13 (by decide +kernel)
  · exact certify _ _ 4096 2623 13 (by decide +kernel)
  · exact certify _ _ 4629 2591 13 (by decide +kernel)

set_option maxHeartbeats 3500000 in
lemma example_4096 : Window 4096 := by
  apply quadruple (s:=1024) example_1024
  · exact certify _ _ 16385 18419 15 (by decide +kernel)
  · exact certify _ _ 16384 15717 15 (by decide +kernel)
  · exact certify _ _ 16384 10589 15 (by decide +kernel)
  · exact certify _ _ 18993 10372 15 (by decide +kernel)


/-- Four centered contributions, from the low and high blocks in the
two bases. These squares give an upper bound independent of correlations. -/
def mass (r d t w q m i : ℕ) : ℤ :=
  err 3 d ((2^r*i) % 3^d)^2 + err 3 t ((2^r*i) / 3^d)^2 +
  err 2 w ((3^q*i) % 2^w)^2 + err 2 m ((3^q*i) / 2^w)^2

lemma mass_nn (r d t w q m i : ℕ) : 0 ≤ mass r d t w q m i := by
  unfold mass
  positivity

structure Setup (s : ℕ) (z : ℤ) (r d t w q m : ℕ) : Prop where
  scale : r = 16*s
  room : 4*r ≤ m
  cap : 64*m ≤ s*s
  tr : 2^r ≤ 3^d
  tr' : 3^d ≤ 3 * 2^r
  box : 2^m ≤ 3^t
  box' : 3^t ≤ 3 * 2^m
  small : 2^r ≤ 3^q
  binary : 3^q ≤ 2^w
  binary' : 2^w ≤ 3 * 3^q
  d_le : d ≤ r
  t_le : 4*t ≤ 3*m
  w_le : w ≤ m
  centre : 2 * (d:ℤ) + 2 * t - w - m = 2*z

lemma mass_bound {s r d t w q m : ℕ} {z : ℤ} (P : Setup s z r d t w q m) :
    (∑ i ∈ range (2^m), mass r d t w q m i) ≤
      32*(m:ℤ)*((2^m : ℕ):ℤ) := by
  have h₃ : 3=2 ∧ 3=1 ∨ 3=3 ∧ 3=3 := by decide
  have h₂ : 2=2 ∧ 1=1 ∨ 2=3 ∧ 1=3 := by decide
  have hc : Nat.Coprime 2 3 := by decide
  have hw : 2^w ≤ 2^m := Nat.pow_le_pow_right (by decide) P.w_le
  have hd : 3^d ≤ 2^m :=
    (Nat.pow_le_pow_left (by decide : 3 ≤ 2^4) d).trans
      (by rw [← pow_mul];exact Nat.pow_le_pow_right (by decide) (by have := P.d_le;have := P.room;omega))
  have hl₃ := low_cost h₃ ((hc.symm.pow_left d).pow_right r) hd
  have hh₃ := high_cost h₃ (by positivity) P.tr P.tr' P.box
    (K:=9) (by have := P.box'; omega)
  have hl₂ := low_cost h₂ ((hc.pow_left w).pow_right q) hw
  have hh₂ := high_cost h₂ (by positivity) P.binary P.binary' (le_refl (2^m))
    (K:=3) (le_refl _)
  simp only [mass, sum_add_distrib]
  refine (add_le_add (add_le_add (add_le_add hl₃ hh₃) hl₂) hh₂).trans ?_
  have ha : 3*(d:ℤ)*2+3*(t:ℤ)*9+w*2+m*3 ≤ 32*(m:ℤ) := by
    have := P.d_le
    have := P.room
    have := P.t_le
    have := P.w_le
    omega
  have h := mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg (α:=ℤ) (2^m))
  push_cast at h ⊢
  linarith only [h]

lemma four_sq (a b c d : ℤ) :
    (a+b-c-d)^2 ≤ 4*(a^2+b^2+c^2+d^2) := by
  linarith only [sq_nonneg (a-b),sq_nonneg (a+c),sq_nonneg (a+d),
    sq_nonneg (b+c),sq_nonneg (b+d),sq_nonneg (c-d)]

lemma deviation {s r d t w q m : ℕ} {z : ℤ} (P : Setup s z r d t w q m) (i : ℕ) :
    (2*((ds 3 (2^r*i):ℤ)-ds 2 (3^q*i)-z))^2 ≤ 4*mass r d t w q m i := by
  have he :
      2*((ds 3 (2^r*i):ℤ)-ds 2 (3^q*i)-z) =
      err 3 d ((2^r*i) % 3^d) + err 3 t ((2^r*i) / 3^d) -
      err 2 w ((3^q*i) % 2^w) - err 2 m ((3^q*i) / 2^w) := by
    rw [ds_split (by decide : 1<3) d (2^r*i), ds_split (by decide : 1<2) w (3^q*i)]
    unfold err
    push_cast
    linarith only [P.centre]
  rw [he]
  exact four_sq _ _ _ _

lemma three_width (n : ℕ) : ∃ d : ℕ, 2^n ≤ 3^d ∧ 3^d ≤ 3 * 2^n := by
  refine ⟨Nat.log 3 (2^n)+1,(Nat.lt_pow_succ_log_self (by decide) _).le,?_⟩
  rw [pow_succ',Nat.mul_comm 3]
  exact Nat.mul_le_mul (Nat.pow_log_le_self _ (by positivity)) (le_refl _)|>.trans
    (Nat.mul_comm _ _).le

lemma width_bounds {r d t m : ℕ}
    (hd : 2^r ≤ 3^d) (hd' : 3^d ≤ 3 * 2^r)
    (ht : 2^m ≤ 3^t) (ht' : 3^t ≤ 3 * 2^m) :
    5*(r+m) ≤ 8*(d+t) ∧ 3*(d+t) ≤ 2*(r+m)+7 := by
  have he : 2^(r+m) ≤ 3^(d+t) := by
    rw [pow_add,pow_add]
    exact Nat.mul_le_mul hd ht
  have he' : 3^(d+t) ≤ 9*2^(r+m) := by
    rw [pow_add,pow_add]
    exact (Nat.mul_le_mul hd' ht').trans (by apply le_of_eq;ring)
  constructor
  · apply (pow_right_strictMono₀ (by decide : 1 < (2:ℕ))).le_iff_le.mp
    calc
      _ = (2^(r+m))^5 := by rw [← pow_mul];congr 1; omega
      _ ≤ (3^(d+t))^5 := Nat.pow_le_pow_left he _
      _ = (3^5)^(d+t) := by rw [← pow_mul,← pow_mul,Nat.mul_comm]
      _ ≤ (2^8)^(d+t) := Nat.pow_le_pow_left (by decide) _
      _ = _ := by rw [pow_mul]
  · apply (pow_right_strictMono₀ (by decide : 1 < (2:ℕ))).le_iff_le.mp
    calc
      _ = (2^3)^(d+t) := pow_mul _ _ _
      _ ≤ (3^2)^(d+t) := Nat.pow_le_pow_left (by decide) _
      _ = (3^(d+t))^2 := by rw [← pow_mul,← pow_mul,Nat.mul_comm]
      _ ≤ (9*2^(r+m))^2 := Nat.pow_le_pow_left he' _
      _ = 2^(2*(r+m))*81 := by rw [mul_pow,← pow_mul,Nat.mul_comm,show (r+m)*2=2*(r+m) by omega]; rfl
      _ ≤ 2^(2*(r+m))*2^7 := Nat.mul_le_mul_left _ (by decide)
      _ = _ := (pow_add _ _ _).symm

/-- Choose q directly so the four block means combine to exactly z. -/
lemma choose_setup {s : ℕ} (hs : 4096 ≤ s) {z : ℤ}
    (hl : -(↑(9*s : ℕ):ℤ) ≤ z) (hu : z ≤ (↑(9*s : ℕ):ℤ)) :
    ∀ m, 4*(16*s) ≤ m → 64*m ≤ s*s → ∃ d t w q, Setup s z (16*s) d t w q m := by
  intro m hroom hcap
  let r := 16*s
  obtain ⟨d,hd,hd'⟩ := three_width r
  obtain ⟨t,ht,ht'⟩ := three_width (m)
  obtain ⟨h₁,h₂⟩ := width_bounds hd hd' ht ht'
  have hr : 65536 ≤ r := by dsimp [r];omega
  have hd₀ : 3*r ≤ 5*d := by
    apply (pow_right_strictMono₀ (by decide : 1 < (2:ℕ))).le_iff_le.mp
    calc
      _ = (2^r)^3 := by rw [← pow_mul,Nat.mul_comm]
      _ ≤ (3^d)^3 := Nat.pow_le_pow_left hd _
      _ = (3^3)^d := by rw [← pow_mul, ← pow_mul,Nat.mul_comm]
      _ ≤ (2^5)^d := Nat.pow_le_pow_left (by decide) _
      _ = _ := (pow_mul _ _ _).symm
  have hd₁ : d ≤ r := by
    have h : 3 * 2^r ≤ 3^r := by
      obtain ⟨l,he⟩ := Nat.exists_eq_add_of_le (show 3 ≤ r by omega)
      rw [he,pow_add,pow_add]
      rw [← Nat.mul_assoc]
      exact Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left (by decide : 2 ≤ 3) l)
    exact (pow_right_strictMono₀ (by decide : 1 < (3:ℕ))).le_iff_le.mp (hd'.trans h)
  have ht₁ : 4*t ≤ 3*m := by
    have h : 3*t ≤ 2*m+4 := by
      apply (pow_right_strictMono₀ (by decide : 1 < (2:ℕ))).le_iff_le.mp
      calc
        _ = (2^3)^t := pow_mul _ _ _
        _ ≤ (3^2)^t := Nat.pow_le_pow_left (by decide) _
        _ = (3^t)^2 := by rw [← pow_mul,← pow_mul,Nat.mul_comm]
        _ ≤ (3*2^m)^2 := Nat.pow_le_pow_left ht' _
        _ = 2^(2*m)*3^2 := by rw [mul_pow,← pow_mul,Nat.mul_comm m,Nat.mul_comm (3^2)]
        _ ≤ 2^(2*m)*2^4 := Nat.mul_le_mul_left _ (by decide)
        _ = _ := (pow_add _ _ _).symm
    omega
  let w := (2*(d:ℤ)+2*t-m-2*z).toNat
  have hr' : r = 16*s := rfl
  have hw : r+2 ≤ w := by dsimp [w]; omega
  have hw' : w ≤ m := by dsimp [w];omega
  let q := Nat.log 3 (2^w)
  have hq := Nat.pow_log_le_self 3 (show (2:ℕ)^w ≠ 0 by positivity)
  have hq' : 2^w ≤ 3*3^q := by
    rw [← pow_succ']
    exact (Nat.lt_pow_succ_log_self (by decide) _).le
  have hqr : 2^r ≤ 3^q := by
    have h := Nat.pow_le_pow_right (by decide : 0 < 2) hw
    rw [pow_add] at h
    omega
  refine ⟨d,t,w,q,hr',hroom,hcap,hd,hd',ht,ht',hqr,hq,hq',hd₁,ht₁,hw',?_⟩
  dsimp [w]
  omega

/-- A second moment small enough for at least half the indices to work. -/
lemma half {s N m : ℕ} (hs : 0 < s) (hcap : 64*m ≤ s*s)
    (f : ℕ → ℤ) (hf : ∀ i, 0 ≤ f i)
    (h : ∑ i ∈ range N, f i ≤ 32*(m:ℤ)*N) :
    N ≤ 2*((range N).filter (fun i => f i ≤ (s:ℤ)^2)).card := by
  let B := (range N).filter (fun i => ¬ f i ≤ (s:ℤ)^2)
  have hc : (B.card:ℤ) * (s:ℤ)^2 ≤ 32*(m:ℤ)*N := by
    calc
      _ = ∑ _i ∈ B, (s:ℤ)^2 := by rw [sum_const,nsmul_eq_mul]
      _ ≤ ∑ i ∈ B, f i := sum_le_sum fun i hi =>
        le_of_not_ge (mem_filter.mp hi).2
      _ ≤ ∑ i ∈ range N, f i := sum_le_sum_of_subset_of_nonneg
        (filter_subset _ _) (fun i _ _ => hf i)
      _ ≤ _ := h
  have hcap' : 64*(m:ℤ) ≤ (s:ℤ)*(s:ℤ) := by exact_mod_cast hcap
  have hb : 2*(B.card:ℤ) ≤ (N:ℤ) := by
    apply le_of_mul_le_mul_right _ (by positivity : (0:ℤ) < (s:ℤ)^2)
    linarith only [hc,mul_le_mul_of_nonneg_right hcap' (Nat.cast_nonneg (α:=ℤ) N)]
  have hb' : 2*B.card ≤ N := by exact_mod_cast hb
  have he : ((range N).filter (fun i => f i ≤ (s:ℤ)^2)).card + B.card = N := by
    rw [show B=(range N).filter (fun i => ¬ f i ≤ (s:ℤ)^2) from rfl,
      card_filter_add_card_filter_not,card_range]
  omega

lemma closer {a s : ℤ} (hs : 0 ≤ s) (ha : (2*a)^2 ≤ 4*s^2) :
    -s ≤ -a ∧ -a ≤ s := by
  constructor
  · by_contra! h
    nlinarith
  · by_contra! h
    nlinarith

/-- Keep track of the full counting function. -/
def hits (N : ℕ) (z : ℤ) : Finset ℕ :=
  (range N).filter fun x => OeisA180017.a x = z

/-- A large number of well-separated shifts admit a correction
inside the previously constructed interval. -/
lemma many {s r d t w q m N : ℕ} {z : ℤ} (P : Setup s z r d t w q m)
    (hs : 0 < s) (hw : Window s) (hN : 2^(r+w+m) ≤ N) :
    2^m ≤ 2*(hits N z).card := by
  let f := mass r d t w q m
  let A := (range (2^m)).filter fun i => f i ≤ (s:ℤ)^2
  have hc : 2^m ≤ 2*A.card := half hs P.cap f (mass_nn _ _ _ _ _ _) (mass_bound P)
  let D := 2^r * 3^q
  have hd : 2^r ≤ D := Nat.le_mul_of_pos_right _ (by positivity)
  have hd' : 0 < D := lt_of_lt_of_le (by positivity) hd
  have he : D * 2^m ≤ N := by
    apply le_trans _ hN
    rw [pow_add,pow_add]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ P.binary)
  have correct (i : ℕ) (hi : i ∈ A) :
      ∃ x, x < D ∧ OeisA180017.a (x + D*i) = z := by
    have hf : f i ≤ (s:ℤ)^2 := (mem_filter.mp hi).2
    have hv := closer (Nat.cast_nonneg (α:=ℤ) s) ((deviation P i).trans
      (mul_le_mul_of_nonneg_left hf (by decide)))
    obtain ⟨x,hx,hz⟩ := hw _ hv.1 hv.2
    rw [← P.scale] at hx
    refine ⟨x,hx.trans_le hd,?_⟩
    dsimp only [D]
    rw [add_shift (le_refl _) P.small hx,hz]
    ring
  choose! x hx hz using correct
  let F := fun i : ℕ => x i + D*i
  have apart (i : ℕ) (hi : i ∈ A) : F i / D = i := by
    dsimp only [F]
    rw [Nat.add_mul_div_left _ _ hd', Nat.div_eq_of_lt (hx i hi),zero_add]
  apply hc.trans
  apply Nat.mul_le_mul_left
  refine card_le_card_of_injOn F ?_ ?_
  · intro i hi
    refine mem_filter.mpr ⟨mem_range.mpr ?_,hz i hi⟩
    have hi' : i < 2^m := mem_range.mp (mem_filter.mp hi).1
    calc
      F i < D + D*i := Nat.add_lt_add_right (hx i hi) _
      _ = D * (i+1) := by ring
      _ ≤ D * 2^m := Nat.mul_le_mul_left _ hi'
      _ ≤ N := he
  · intro i hi j hj h
    exact (apart i hi).symm.trans ((congrArg (· / D) h).trans (apart j hj))

lemma nine {s : ℕ} (hs : 4096 ≤ s) (hw : Window s) : Window (9*s) := by
  intro z hz hz'
  have hcap : 64*(4*(16*s)) ≤ s*s := by
    exact (show 64*(4*(16*s)) = 4096*s by ring).le.trans (Nat.mul_le_mul_right _ hs)
  obtain ⟨d,t,w,q,P⟩ := choose_setup hs hz hz' _ (le_refl _) hcap
  have hN : 2^(16*s+w+4*(16*s)) ≤ 2^(16*(9*s)) :=
    Nat.pow_le_pow_right (by decide) (by have := P.w_le;omega)
  have h := many P (by omega) hw hN
  have hp : 0 < 2^(4*(16*s)) := by positivity
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (hits (2^(16*(9*s))) z).card by omega)
  exact ⟨x,mem_range.mp (mem_filter.mp hx).1,(mem_filter.mp hx).2⟩

lemma scale_window (seed : Window 4096) (k : ℕ) : Window (4096*9^k) := by
  induction k with
  | zero => simpa using seed
  | succ k ih =>
    rw [pow_succ, ← mul_assoc, Nat.mul_comm _ 9]
    exact nine (Nat.le_mul_of_pos_right _ (by positivity)) ih

/-- Select the last available window before a constant multiple of
the square root of the target digit length. -/
lemma pick (seed : Window 4096) (k : ℕ) (hk : 2^28 ≤ k) :
    ∃ s, Window s ∧ 4096 ≤ s ∧ 100*s ≤ k ∧ 128*k ≤ s*s ∧
      12*(k.sqrt+1) ≤ s ∧ s ≤ 108*(k.sqrt+1) := by
  have hk' : 16384 ≤ k.sqrt := Nat.le_sqrt.mpr hk
  let x := 108*(k.sqrt+1)
  let j := Nat.log 9 (x/4096)
  let s := 4096*9^j
  have hs : 4096 ≤ s := Nat.le_mul_of_pos_right _ (by positivity)
  have hu : s ≤ x := by
    have h : 9^j ≤ x/4096 := Nat.pow_log_le_self _ (by dsimp [x];omega)
    rw [show s=9^j*4096 from Nat.mul_comm _ _]
    exact (Nat.le_div_iff_mul_le (by decide : 0 < 4096)).mp h
  have hl : 12*(k.sqrt+1) ≤ s := by
    have h : x/4096 < 9^(j+1) := Nat.lt_pow_succ_log_self (by decide) _
    rw [pow_succ] at h
    dsimp only [s,x] at *
    omega
  have hr : 100*s ≤ k := by
    have h : 16384*k.sqrt ≤ k := (Nat.mul_le_mul_right _ hk').trans (Nat.sqrt_le _)
    dsimp only [x] at hu
    omega
  have hp : 128*k ≤ s*s := by
    have hl' := Nat.mul_le_mul hl hl
    linarith only [hl',Nat.lt_succ_sqrt k,Nat.zero_le k]
  exact ⟨s,scale_window seed j,hs,hr,hp,hl,hu⟩

/-- Quantitative form. For every large k and every integer of magnitude at
most √k, the number of representations below 4^k is at least
3^(k - 2700*(⌊√k⌋+1)) / 4. -/
lemma count_from (seed : Window 4096) (k : ℕ) (hk : 2^28 ≤ k)
    (z : ℤ) (hz : z.natAbs ≤ k.sqrt) :
    3^(k-2700*(k.sqrt+1)) ≤ 4*(hits (4^k) z).card := by
  obtain ⟨s,hw,hs,hk₁,hk₂,hlo,hhi⟩ := pick seed k hk
  let j := k-25*s
  let m := Nat.log 2 (3^j)
  have hj : j ≤ m := Nat.le_log_of_pow_le (by decide)
    (Nat.pow_le_pow_left (by decide : 2 ≤ 3) _)
  have hm : 2^m ≤ 3^j := Nat.pow_log_le_self _ (by positivity)
  have hm' : m ≤ 2*k := by
    apply (pow_right_strictMono₀ (by decide : 1 < (2:ℕ))).le_iff_le.mp
    rw [pow_mul]
    exact hm.trans ((Nat.pow_le_pow_left (by decide : 3 ≤ 2^2) _).trans
      (Nat.pow_le_pow_right (by decide) (Nat.sub_le k _)))
  have hroom : 4*(16*s) ≤ m := by dsimp only [j] at hj;omega
  obtain ⟨d,t,w,q,P⟩ := choose_setup hs (z:=z) (by omega) (by omega)
    m hroom (by omega)
  have ht : t ≤ j+1 := by
    apply (pow_right_strictMono₀ (by decide : 1 < (3:ℕ))).le_iff_le.mp
    rw [pow_succ']
    exact P.box'.trans (Nat.mul_le_mul_left _ hm)
  have hN : 2^(16*s+w+m) ≤ 4^k := by
    rw [show (4:ℕ)=2^2 by decide, ← pow_mul]
    apply Nat.pow_le_pow_right (by decide)
    have := P.centre
    have := P.d_le
    dsimp only [j] at ht
    omega
  have h := many P (by omega) hw hN
  have h' : 3^j < 2^(m+1) := Nat.lt_pow_succ_log_self (by decide) _
  rw [pow_succ] at h'
  have hpow := Nat.pow_le_pow_right (by decide : 0 < 3)
    (show k-2700*(k.sqrt+1) ≤ j by dsimp only [j]; omega)
  omega

lemma finish (seed : Window 4096) (z : ℤ) :
    Set.Infinite {n : ℕ | OeisA180017.a n = z} := by
  intro h
  let n := 16384 + z.natAbs + 4*h.toFinset.card
  have hn : 16384 ≤ n := by dsimp only [n];omega
  have hk : 2^28 ≤ n*n := (show 16384*16384 ≤ n*n from Nat.mul_le_mul hn hn)
  have hz : z.natAbs ≤ (n*n).sqrt := by rw [Nat.sqrt_eq]; dsimp only [n];omega
  have hc := count_from seed _ hk z hz
  rw [Nat.sqrt_eq] at hc
  have hsub : hits (4^(n*n)) z ⊆ h.toFinset :=
    fun _ hx => h.mem_toFinset.mpr (mem_filter.mp hx).2
  have hlt : n < 3^(n*n-2700*(n+1)) := by
    apply lt_of_lt_of_le (Nat.lt_pow_self (by decide : 1 < 3))
    exact Nat.pow_le_pow_right (by decide) (by have := Nat.mul_le_mul_right n hn; omega)
  have hle := card_le_card hsub
  have : 4*h.toFinset.card ≤ n := by dsimp only [n];omega
  omega

theorem count (k : ℕ) (hk : 2^28 ≤ k) (z : ℤ) (hz : z.natAbs ≤ k.sqrt) :
    3^(k-2700*(k.sqrt+1)) ≤ 4*(hits (4^k) z).card :=
  count_from example_4096 k hk z hz

theorem solution (z : ℤ) :
    Set.Infinite {n : ℕ | OeisA180017.a n = z} :=
  finish example_4096 z

end
end OpenProblemsAttempt

