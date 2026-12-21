import RecedingWall

/-! Forward and reverse survival, plus a middle lattice estimate for the tilted parity walk. -/

section ReverseNodes

/- Finite lattice adjoint bound for a suffix tested in the reverse order. -/

open Finset Real
open scoped Classical
namespace CollatzVisits.Critical
noncomputable section
namespace Edge

def back (q : ℝ) (A : Gate) : ℕ → Test → Test
  | 0, f => f
  | k+1, f => screen (A (k+1)) (mix q (back q A k f))

def nodes (a : ℝ) (n : ℕ) (f : Test) : ℝ := ∑ i ∈ range (n+1), f (a+i)

variable {q : ℝ} {f g : Test}

lemma back_nonneg (hq : balanced q) (A : Gate) (k : ℕ) (hf : ∀ x, 0 ≤ f x) (s : ℝ) :
    0 ≤ back q A k f s := by
  induction k generalizing s with
  | zero => exact hf _
  | succ k ih => exact screen_nonneg _ (mix_nonneg hq ih) _

lemma nodes_mono {a : ℝ} {n : ℕ} (h : ∀ x, f x ≤ g x) : nodes a n f ≤ nodes a n g :=
  sum_le_sum fun _ _ ↦ h _

lemma nodes_const (a : ℝ) (n : ℕ) (f : Test) (c : ℝ) :
    nodes a n (fun x ↦ c*f x) = c*nodes a n f := by simp [nodes,mul_sum]

lemma nodes_shift_left (a : ℝ) (n : ℕ) (hf : ∀ x, 0 ≤ f x) :
    nodes a n f ≤ nodes a (n+1) f := by
  unfold nodes
  rw [sum_range_succ _ (n+1)]
  exact le_add_of_nonneg_right (hf _)

lemma nodes_shift_right (a : ℝ) (n : ℕ) (hf : ∀ x, 0 ≤ f x) :
    nodes a n (fun x ↦ f (x+1)) ≤ nodes a (n+1) f := by
  unfold nodes
  rw [sum_range_succ' _ (n+1)]
  simp only [Nat.cast_add,Nat.cast_one,←add_assoc]
  exact le_add_of_nonneg_right (hf _)

lemma nodes_mix (hq : balanced q) (a : ℝ) (n : ℕ)
    (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x) :
    nodes a n (fun x ↦ f x * mix q g x) ≤
      nodes (a-q) (n+1) (fun x ↦ mix (1-q) f x * g x) := by
  let L : Test := fun x ↦ (1-q) * f (x+q) * g x
  let U : Test := fun x ↦ q * f (x-(1-q)) * g x
  have h1 : nodes a n (fun x ↦ f x * mix q g x) =
      nodes (a-q) n L + nodes (a-q) n (fun x ↦ U (x+1)) := by
    rw [nodes,nodes,nodes,←sum_add_distrib]
    apply sum_congr rfl
    intro i _
    unfold L U mix
    rw [show a-q+i+q=a+i by ring,show a-q+i+1-(1-q)=a+i by ring,
      show a-q+i+1=a+i+(1-q) by ring,show a-q+i=a+i-q by ring]
    ring
  have h2 : nodes (a-q) (n+1) (fun x ↦ mix (1-q) f x * g x) =
      nodes (a-q) (n+1) L + nodes (a-q) (n+1) U := by
    rw [nodes,nodes,nodes,←sum_add_distrib]
    apply sum_congr rfl
    intro i _
    unfold L U mix
    rw [show 1-(1-q)=q by ring]
    ring
  rw [h1,h2]
  exact add_le_add (nodes_shift_left _ _ (fun _ ↦ mul_nonneg
    (mul_nonneg hq.flip.pos.le (hf _)) (hg _))) (nodes_shift_right _ _ (fun _ ↦
      mul_nonneg (mul_nonneg hq.pos.le (hf _)) (hg _)))

lemma dual_weighted (hq : balanced q) (A : Gate) (a : ℝ) (n k : ℕ)
    (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x) :
    nodes a n (fun x ↦ f x * back q A k g x) ≤
      nodes (a-k*q) (n+k) (fun x ↦ walk (1-q) A k f x * g x) := by
  induction k generalizing n a f with
  | zero => simp [walk,back]
  | succ k ih =>
    have he (x : ℝ) : f x * back q A (k+1) g x =
        screen (A (k+1)) f x * mix q (back q A k g) x := by
      rw [back]
      unfold screen
      split <;> simp
    simp only [he]
    apply (nodes_mix hq a n (screen_nonneg _ hf) (back_nonneg hq A k hg)).trans
    have hu := ih (a-q) (n+1) (mix_nonneg hq.flip (screen_nonneg (A (k+1)) hf))
    rw [walk_step,Nat.cast_add,Nat.cast_one,show a-(k+1:ℝ)*q=a-q-k*q by ring,
      show n+(k+1)=n+1+k by omega]
    exact hu

theorem dual (hq : balanced q) (A : Gate) (a : ℝ) (n k : ℕ) (hg : ∀ x, 0 ≤ g x) :
    nodes a n (back q A k g) ≤
      nodes (a-k*q) (n+k) (fun x ↦ walk (1-q) A k one x * g x) := by
  simpa only [one,one_mul] using
    dual_weighted (f:=one) hq A a n k (fun _ ↦ zero_le_one) hg

end Edge
end
end CollatzVisits.Critical

end ReverseNodes

section MiddleNodes

/- The tilted middle is dominated by a scalar multiple of the counting measure. -/

open Finset Real
open scoped Classical
namespace CollatzVisits.Critical
noncomputable section
namespace Edge

variable {q : ℝ} {f g : Test}

lemma support_mono (hq : balanced q) (s : ℝ) (n : ℕ)
    (h : ∀ i : ℕ, i ≤ n → f (s-n*q+i) ≤ g (s-n*q+i)) :
    free q n f s ≤ free q n g s := by
  induction n generalizing s with
  | zero => simpa [free,walk] using h 0 le_rfl
  | succ n ih =>
    rw [free_next,free_next]
    apply mix_mono hq
    · apply ih
      intro i hi
      rw [show s-q-n*q+i = s-(↑(n+1):ℝ)*q+i by push_cast;ring]
      exact h _ (by omega)
    · apply ih
      intro i hi
      rw [show s+(1-q)-n*q+i = s-(↑(n+1):ℝ)*q+↑(i+1) by push_cast;ring]
      exact h _ (by omega)

lemma free_sum (q : ℝ) (n m : ℕ) (s : ℝ) (H : ℕ → Test) :
    free q n (fun x ↦ ∑ i ∈ range m, H i x) s =
      ∑ i ∈ range m, free q n (H i) s := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => simp only [free_next,mix,ih,mul_sum,sum_add_distrib]

lemma expansion (hq : balanced q) (hf : ∀ x, 0 ≤ f x) (s : ℝ) (n : ℕ) :
    free q n f s ≤ ∑ i ∈ range (n+1), f (s-n*q+i)*free q n (hit (s-n*q+i)) s := by
  let z : ℕ → ℝ := fun i ↦ s-n*q+i
  let H : ℕ → Test := fun i x ↦ f (z i)*hit (z i) x
  have hh (i : ℕ) (hi : i ≤ n) : f (z i) ≤ ∑ j ∈ range (n+1), H j (z i) := by
    have hn (j : ℕ) (_ : j ∈ range (n+1)) : 0 ≤ H j (z i) :=
      mul_nonneg (hf _) (by unfold hit;split <;> norm_num)
    have hv := single_le_sum hn (mem_range.mpr (Nat.lt_succ_of_le hi))
    have he : H i (z i) = f (z i) := by simp [H,hit]
    rw [he] at hv
    exact hv
  have ht := support_mono (f:=f) (g:=fun x ↦ ∑ j ∈ range (n+1), H j x) hq s n hh
  rw [free_sum] at ht
  simp only [H,free_mul,z] at ht
  exact ht

theorem free_bound (hq : balanced q) {n N : ℕ} (hn : N^2 ≤ n) (hN : 0 < N)
    (hf : ∀ x, 0 ≤ f x) (s : ℝ) :
    free q n f s ≤ 9/N * nodes (s-n*q) n f := by
  apply (expansion hq hf s n).trans
  rw [nodes,mul_sum]
  apply sum_le_sum
  intro i _
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (point_bound hq hn hN _ _) (hf _)

end Edge
end
end CollatzVisits.Critical

end MiddleNodes

section TerminalToll

/- A telescoping majorant keeps the terminal cost uniform over all translations of the lattice. -/

open Finset Real
open scoped Classical
namespace CollatzVisits.Critical
noncomputable section
namespace Edge

def terminal (s : ℝ) := if -17 ≤ s then exp (-theta*s) else 0

def terminalPrice := 119*exp (17*theta)

def remainder (s : ℝ) := terminalPrice * exp (-(max (s+17) 0)/6)

lemma terminal_nonneg (s : ℝ) : 0 ≤ terminal s := by unfold terminal;split <;> positivity

lemma terminalPrice_pos : 0 < terminalPrice := by unfold terminalPrice;positivity

lemma extra : exp (-1/6) ≤ 6/7 := by
  have hh := add_one_le_exp (1/6)
  rw [neg_div,exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _)]
  linarith

lemma remainder_anti (s : ℝ) : 0 ≤ remainder s - remainder (s+1) := by
  have := terminalPrice_pos
  unfold remainder
  apply sub_nonneg.mpr
  gcongr
  linarith

lemma remainder_step {s : ℝ} (hs : -17 ≤ s) :
    (s+34)*exp (-theta*s) ≤ remainder s - remainder (s+1) := by
  have hu : 0 ≤ s+17 := by linarith
  have hf : s+34 ≤ 17*exp ((s+17)/6) := by linarith [add_one_le_exp ((s+17)/6)]
  have hd := (mul_le_mul_of_nonneg_right hf (exp_pos (-theta*s)).le)
  rw [mul_assoc,←exp_add] at hd
  have he : (s+17)/6 + -theta*s ≤ 17*theta + -(s+17)/6 := by
    nlinarith [mul_le_mul_of_nonneg_right theta_lb hu]
  have hk := hd.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr he) (by norm_num))
  rw [exp_add,←mul_assoc] at hk
  unfold remainder terminalPrice
  rw [max_eq_left hu,max_eq_left (by linarith : 0 ≤ s+1+17),
    show -(s+1+17)/6 = -(s+17)/6 + -1/6 by ring,exp_add]
  linarith [mul_le_mul_of_nonneg_left extra (mul_pos (exp_pos (17*theta)) (exp_pos (-(s+17)/6))).le]

lemma reverse_cost (j : ℕ) (s : ℝ) :
    mass (1-p) j s * terminal s ≤
      (wingPrice/2^j)*(remainder s - remainder (s+1)) := by
  have hw : 0 < wingPrice := by unfold wingPrice;positivity
  unfold terminal
  split
  · rename_i hs
    have hh : mass (1-p) j s ≤ wingPrice/2^j * (s+34) := by
      rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity),mul_comm]
      exact wing_survival p_balanced.flip hs j
    apply (mul_le_mul_of_nonneg_right hh (exp_pos _).le).trans
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (remainder_step hs) (by positivity)
  rw [mul_zero]
  exact mul_nonneg (by positivity) (remainder_anti s)

theorem reverse_sum (n j : ℕ) (a : ℝ) :
    nodes a n (fun x ↦ mass (1-p) j x * terminal x) ≤
      wingPrice/2^j * terminalPrice := by
  apply (nodes_mono (reverse_cost j)).trans
  rw [nodes_const]
  have hw : 0 < wingPrice := by unfold wingPrice;positivity
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have he := sum_range_sub' (fun i : ℕ ↦ remainder (a+i)) (n+1)
  simp only [Nat.cast_add,Nat.cast_zero,Nat.cast_one,←add_assoc,add_zero] at he
  rw [nodes,he]
  have ht := terminalPrice_pos
  apply (sub_le_self _ (by unfold remainder;positivity)).trans
  apply (mul_le_of_le_one_right ht.le _)
  rw [exp_le_one_iff]
  linarith [le_max_right (a+17) 0]

end Edge
end
end CollatzVisits.Critical

end TerminalToll

section FencedWords

/- Two logarithmic barriers on shortcut parity words and their tilted expectation. -/

open Finset Real
open scoped Classical
namespace CollatzVisits.Critical
noncomputable section
namespace Edge

def fence (m : ℕ) : Gate := fun i s ↦ wing i s ∧ wing (m-i) s

def safe (m t y : ℕ) := ∀ i ≤ t, fence m i (position i y)

def entry (m t y : ℕ) (f : Test) :=
  if safe m t y then (R^t)⁻¹ * exp (theta*position t y) * f (position t y) else 0

def total (m t : ℕ) (f : Test) := ∑ y ∈ range (2^t), entry m t y f

def bridges (m : ℕ) := (range (2^m)).filter (safe m m)

lemma safe_lift (m t y : ℕ) : safe m t (2^t+y) ↔ safe m t y := by
  have hh (i : ℕ) (hi : i ≤ t) : position i (2^t+y) = position i y := by
    obtain ⟨u,hu⟩ := Nat.pow_dvd_pow 2 hi
    unfold position
    rw [hu,(lift_block i u y).1]
  exact ⟨fun h i hi ↦ (hh i hi) ▸ h i hi,fun h i hi ↦ (hh i hi).symm ▸ h i hi⟩

lemma safe_previous {m t y : ℕ} (h : safe m (t+1) y) : safe m t y :=
  fun i hi ↦ h i (by omega)

lemma entry_next {m t y : ℕ} (hy : safe m t y) (f : Test) :
    entry m (t+1) y f =
      (R^(t+1))⁻¹ * exp (theta*position (t+1) y) *
      screen (fence m (t+1)) f (position (t+1) y) := by
  have he : safe m (t+1) y ↔ fence m (t+1) (position (t+1) y) := by
    refine ⟨fun h ↦ h _ le_rfl,?_⟩
    intro h i hi
    by_cases hn : i = t+1
    · subst i;exact h
    exact hy i (by omega)
  simp only [entry,he,screen]
  split <;> simp

lemma entry_pair (m t y : ℕ) (f : Test) :
    entry m (t+1) y f + entry m (t+1) (2^t+y) f =
      entry m t y (mix p (screen (fence m (t+1)) f)) := by
  by_cases hy : safe m t y
  · rw [entry_next hy,entry_next ((safe_lift _ _ _).2 hy)]
    have hh := move_pair (fun s ↦ (R^(t+1))⁻¹ * exp (theta*s) *
      screen (fence m (t+1)) f s) t y
    rw [hh,entry,if_pos hy,mix,pow_succ]
    rw [show theta*(position t y-p)=theta*position t y+theta*(-p) by ring,
      show theta*(position t y+(1-p))=theta*position t y+theta*(1-p) by ring,
      exp_add,exp_add,R_left,R_right]
    have := R_pos
    field_simp
  have hn : ¬ safe m (t+1) y := fun h ↦ hy (safe_previous h)
  have hm : ¬ safe m (t+1) (2^t+y) := fun h ↦ hy ((safe_lift _ _ _).1 (safe_previous h))
  simp [entry,hy,hn,hm]

lemma total_step (m t : ℕ) (f : Test) :
    total m (t+1) f = total m t (mix p (screen (fence m (t+1)) f)) := by
  rw [total,total,pow_succ,mul_two,sum_range_add,←sum_add_distrib]
  exact sum_congr rfl fun _ _ ↦ entry_pair _ _ _ _

lemma total_walk (m t : ℕ) (f : Test) : total m t f = walk p (fence m) t f 0 := by
  induction t generalizing f with
  | zero =>
    have h0 : safe m 0 0 := by
      intro i hi
      rw [show i=0 by omega]
      simp [fence,wing,wall,level,position]
      constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) (depth 0), Nat.cast_nonneg (α:=ℝ) (depth (Nat.log 4 m))]
    simp [total,entry,h0,position,walk]
  | succ n ih => rw [total_step,ih,walk_step]

lemma entry_end {m y : ℕ} (hy : safe m m y) : entry m m y terminal = (R^m)⁻¹ := by
  have hs : -17 ≤ position m y := by
    have hh := (hy _ le_rfl).2
    norm_num [wing,wall,level,depth] at hh
    exact hh
  rw [entry,if_pos hy,terminal,if_pos hs,mul_assoc,←exp_add,
      show theta*position m y + -theta*position m y = 0 by ring,exp_zero,mul_one]

theorem count_walk (m : ℕ) :
    ((bridges m).card:ℝ) / R^m = walk p (fence m) m terminal 0 := by
  have he : ((bridges m).card:ℝ) / R^m = ∑ _y ∈ bridges m, (R^m)⁻¹ := by
    rw [sum_const,nsmul_eq_mul,div_eq_mul_inv]
  rw [he,bridges,sum_filter,←total_walk,total]
  apply sum_congr rfl
  intro y _
  split
  · rename_i hy
    exact (entry_end hy).symm
  rename_i hy
  rw [entry,if_neg hy]

end Edge
end
end CollatzVisits.Critical

end FencedWords

section ThreeWings

/- The two survival factors and the middle point bound yield three inverse square roots. -/

open Finset Real
open scoped Classical
namespace CollatzVisits.Critical
noncomputable section
namespace Edge

def bridgePrice := 34*9*wingPrice^2*terminalPrice

def secondPrice (j : ℕ) := 9/2^j * (wingPrice/2^j * terminalPrice)

lemma bridgePrice_pos : 0 < bridgePrice := by
  have := terminalPrice_pos
  unfold bridgePrice wingPrice
  positivity

lemma last_segment {m i k : ℕ} (he : i+k=m) {s : ℝ} (hs : fence m i s) :
    walk p (advance (fence m) i) k terminal s ≤ back p wing k terminal s := by
  induction k generalizing i s with
  | zero => exact le_rfl
  | succ k ih =>
    have hw : wing (k+1) s := (show m-i=k+1 by omega) ▸ hs.2
    have ha : advance (advance (fence m) i) 1 = advance (fence m) (i+1) := by
      funext j;rw [advance,advance,advance,Nat.add_assoc]
    have hh (x : ℝ) :
        screen (advance (fence m) i 1) (walk p (advance (fence m) (i+1)) k terminal) x ≤
          back p wing k terminal x := by
      rw [screen]
      split
      · rename_i h
        exact ih (i:=i+1) (by omega) h
      exact back_nonneg p_balanced wing _ terminal_nonneg _
    rw [back,screen,if_pos hw,walk,ha]
    exact mix_mono p_balanced (hh _) (hh _)

lemma middle_segment {j n : ℕ} (hn : 4^j ≤ n) (s : ℝ) :
    free p n (back p wing (4^j) terminal) s ≤ secondPrice j := by
  have ht : (2^j)^2 ≤ n := by rw [←pow_mul,Nat.mul_comm,pow_mul];norm_num;exact hn
  apply (free_bound p_balanced ht (by positivity)
    (back_nonneg p_balanced wing _ terminal_nonneg) s).trans
  rw [Nat.cast_pow,Nat.cast_ofNat,secondPrice]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact (dual p_balanced wing _ _ _ terminal_nonneg).trans (reverse_sum _ _ _)

lemma suffix_bound {m j n : ℕ} (he : 4^j+n+4^j=m) :
    walk p (fence m) m terminal 0 ≤
      walk p (fence m) (4^j+n) (back p wing (4^j) terminal) 0 := by
  have hu := walk_split p (fence m) (4^j+n) (4^j) terminal
  rw [he] at hu
  rw [hu]
  apply walk_mono p_balanced
  exact fun _ hx ↦ last_segment he (hx (by positivity))

lemma walk_price {m j n : ℕ} (he : 4^j+n+4^j=m) (hn : 4^j ≤ n) :
    walk p (fence m) m terminal 0 ≤ secondPrice j * mass p j 0 := by
  have hh : 0 ≤ secondPrice j := by
    have := terminalPrice_pos
    unfold secondPrice wingPrice
    positivity
  apply (suffix_bound he).trans
  rw [walk_split]
  have hu := walk_relax (q:=p) (n:=4^j) (A:=fence m) (B:=wing) (f:=fun _ ↦ secondPrice j)
    p_balanced (fun _ _ _ _ hx ↦ hx.1) (fun _ _ ↦ hh) 0
  rw [walk_const p wing] at hu
  refine le_trans ?_ hu
  apply walk_mono p_balanced
  intro x _
  apply (walk_relax (B:=always) p_balanced (fun _ _ _ _ _ ↦ trivial)
    (fun _ _ ↦ back_nonneg p_balanced wing _ terminal_nonneg _) x).trans
  exact middle_segment hn _

theorem sharp_bridge {m j : ℕ} (hm : 3*4^j ≤ m) :
    ((bridges m).card:ℝ) / R^m ≤ bridgePrice / ((2:ℝ)^j)^3 := by
  let n := m-2*4^j
  have he : 4^j+n+4^j=m := by unfold n;omega
  have hn : 4^j ≤ n := by unfold n;omega
  rw [count_walk]
  apply (walk_price he hn).trans
  have hv := wing_survival p_balanced (by norm_num : (-17:ℝ)≤0) j
  have hp : 0 ≤ secondPrice j := by
    have := terminalPrice_pos
    unfold secondPrice wingPrice
    positivity
  have hs : mass p j 0 ≤ wingPrice*34/2^j := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  apply (mul_le_mul_of_nonneg_left hs hp).trans_eq
  unfold bridgePrice secondPrice
  ring

end Edge
end
end CollatzVisits.Critical

end ThreeWings
