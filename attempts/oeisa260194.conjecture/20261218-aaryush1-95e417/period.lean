import FormalConjectures.OEIS.«260194»

/-! Tail recurrence for A260194. The jump at offset i is taken at index i+2. -/
namespace JumpStudy
open OeisA260194

def jump (n : ℕ) := Nat.gcd (a (n+2)) (a n)

theorem step (n : ℕ) : a (n+3) = a (n+2) + jump n := by
  rw [a, jump]

theorem reduced (n : ℕ) :
    jump (n+2) = Nat.gcd (a (n+4)) (jump n + jump (n+1)) := by
  change Nat.gcd (a (n+4)) (a (n+2)) = _
  have h : a (n+4) = a (n+2) + (jump n + jump (n+1)) := by
    rw [step (n+1), step n, Nat.add_assoc]
  rw [h, Nat.add_comm (a (n+2)), Nat.gcd_add_self_left,
      Nat.add_comm (jump n + jump (n+1)), Nat.gcd_add_self_left, Nat.gcd_comm]

theorem divides (n : ℕ) : jump (n+2) ∣ jump n + jump (n+1) := by
  rw [reduced]; exact Nat.gcd_dvd_right _ _

theorem adjacent (n : ℕ) : Nat.Coprime (jump n) (jump (n+1)) := by
  induction n with
  | zero => decide +kernel
  | succ n ih =>
    apply Nat.Coprime.of_dvd_right (divides n)
    change Nat.gcd (jump (n+1)) (jump n + jump (n+1)) = 1
    rw [Nat.gcd_add_self_right]
    exact ih.symm

theorem two_apart (n : ℕ) : Nat.Coprime (jump n) (jump (n+2)) := by
  apply Nat.Coprime.of_dvd_right (divides n)
  change Nat.gcd (jump n) (jump n + jump (n+1)) = 1
  rw [Nat.add_comm, Nat.gcd_add_self_right]
  exact adjacent n


theorem posA (i : ℕ) : 0 < a i := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    match i with
    | 0 | 1 | 2 => decide
    | n+3 => rw [step]; exact Nat.add_pos_left (ih (n+2) (by omega)) _

theorem posJ (i : ℕ) : 0 < jump i :=
  Nat.gcd_pos_of_pos_left _ (posA _)

theorem end_dvd (i : ℕ) : jump i ∣ a (i+3) := by
  rw [step]
  exact Nat.dvd_add (Nat.gcd_dvd_left _ _) (dvd_refl _)

def Aligned (L : ℕ) : Prop :=
  (∀ i, jump i ∣ L) ∧ (∀ i, jump i + jump (i+1) ∣ L)

-- At a common multiple, the two incoming jumps are forced into three cases.
theorem incoming (n L : ℕ) (h : Aligned L) (he : a (n+5) = L) :
    jump (n+1) = 1 ∧ jump (n+2) ≤ 3 := by
  have e : a (n+4) + jump (n+2) = L := (step (n+2)).symm.trans he
  have hx := (adjacent (n+1)).eq_one_of_dvd
    ((Nat.dvd_add_iff_right (end_dvd (n+1))).mpr (e.symm ▸ h.1 (n+1)))
  have prev : a (n+3) + (1 + jump (n+2)) = L := by
    have hh : a (n+4) = a (n+3) + jump (n+1) := step (n+1)
    omega
  have hw := (Nat.dvd_add_iff_right (end_dvd n)).mpr
    (show jump n ∣ a (n+3) + (1 + jump (n+2)) by rw [prev]; exact h.1 n)
  have hy := divides n
  rw [hx] at hy
  refine ⟨hx, ?_⟩
  by_contra! large
  have low := Nat.le_of_dvd (by omega : 0 < jump n + 1) hy
  have high := Nat.le_of_dvd (by omega : 0 < 1 + jump (n+2)) hw
  have eq : jump n + 1 = jump (n+2) := by
    obtain ⟨k,hk⟩ := hy
    by_cases h1 : k = 1
    · rw [hk,h1,mul_one]
    have : 2 ≤ k := by
      by_contra! h0
      have : k = 0 := by omega
      rw [this,mul_zero] at hk
      omega
    have := Nat.mul_le_mul_left (jump (n+2)) this
    omega
  have dv : jump n ∣ 2 := by
    have t := Nat.dvd_sub hw (dvd_refl (jump n))
    rwa [show 1 + jump (n+2) - jump n = 2 by omega] at t
  have := Nat.le_of_dvd (by decide : 0 < 2) dv
  omega

structure State where
  x : ℕ
  y : ℕ
  c : ℕ
  deriving DecidableEq

noncomputable def walk (s : State) : ℕ → State
  | 0 => s
  | t+1 =>
    let r := walk s t
    let d := Nat.gcd r.c (r.x+r.y)
    ⟨r.y,d,r.c+d⟩

def Fits (i L : ℕ) (s : State) : Prop :=
  jump i = s.x ∧ jump (i+1) = s.y ∧ a (i+4) = s.c + L

theorem follow {L i : ℕ} {s : State} (h : Aligned L) (f : Fits i L s) (t : ℕ) :
    Fits (i+t) L (walk s t) := by
  induction t with
  | zero => exact f
  | succ t ih =>
    obtain ⟨x,y,c⟩ := ih
    have dv := h.2 (i+t)
    rw [x,y] at dv
    have next : jump (i+t+2) = Nat.gcd (walk s t).c ((walk s t).x + (walk s t).y) := by
      rw [reduced,c,x,y]
      obtain ⟨q,e⟩ := dv
      rw [e,Nat.gcd_add_mul_left_left]
    rw [walk]
    refine ⟨y,next,?_⟩
    change a (i+t+5) = (walk s t).c + Nat.gcd (walk s t).c ((walk s t).x + (walk s t).y) + L
    rw [step (i+t+2),next,c]
    omega

theorem reaches {L : ℕ} (h : Aligned L) (lo : 4 ≤ L) : ∃ n, a (n+5) = L := by
  suffices ∀ fuel i : ℕ, a (i+5) ≤ L → L ≤ a (i+5) + fuel → ∃ n, a (n+5) = L by
    exact this L 0 (by change 4 ≤ L; exact lo) (by omega)
  intro fuel
  induction fuel with
  | zero => intro i h1 h2; exact ⟨i,by omega⟩
  | succ fuel ih =>
    intro i h1 h2
    by_cases e : a (i+5) = L
    · exact ⟨i,e⟩
    have dv : jump (i+3) ∣ L - a (i+5) :=
      Nat.dvd_sub (h.1 _) (Nat.gcd_dvd_left _ _)
    have le := Nat.le_of_dvd (show 0 < L - a (i+5) by omega) dv
    have p := posJ (i+3)
    have eq : a (i+1+5) = a (i+5) + jump (i+3) := step (i+3)
    exact ih (i+1) (by omega) (by omega)

theorem reset {L : ℕ} (h : Aligned L) (lo : 4 ≤ L) :
    ∃ j, Fits j L ⟨2,1,57⟩ := by
  obtain ⟨n,e⟩ := reaches h lo
  obtain ⟨hx,hy⟩ := incoming n L h e
  have f : Fits (n+1) L ⟨1,jump (n+2),0⟩ := ⟨hx,rfl,by simpa using e⟩
  have pos := posJ (n+2)
  have hh : ∃ t, walk ⟨1,jump (n+2),0⟩ t = ⟨2,1,57⟩ := by
    generalize jump (n+2) = y at pos hy ⊢
    interval_cases y
    · exact ⟨20, by decide +kernel⟩
    · exact ⟨25, by decide +kernel⟩
    · exact ⟨20, by decide +kernel⟩
  obtain ⟨t,ht⟩ := hh
  exact ⟨n+1+t, ht ▸ follow h f t⟩

theorem copy_tail {L : ℕ} (h : Aligned L) (lo : 4 ≤ L) :
    ∃ j, a (j+4) = 57 + L ∧ ∀ t, jump (j+t) = jump (24+t) := by
  obtain ⟨j,hj⟩ := reset h lo
  have orig : Fits 24 0 ⟨2,1,57⟩ := by unfold Fits; decide +kernel
  have zero : Aligned 0 := ⟨fun _ => dvd_zero _, fun _ => dvd_zero _⟩
  exact ⟨j,hj.2.2,fun t => (follow h hj t).1.trans (follow zero orig t).1.symm⟩


-- Any eventual period already works from D_26 (and hence D_28).
theorem transfer (N P : ℕ) (hp : 0 < P)
    (per : ∀ i ≥ N, jump (i+P) = jump i) :
    ∀ t, jump (24+t+P) = jump (24+t) := by
  let B := (Finset.range (N+P)).sup jump
  have bound (i : ℕ) : jump i ≤ B := by
    induction i using Nat.strong_induction_on with
    | h i ih =>
      by_cases small : i < N+P
      · exact Finset.le_sup (f := jump) (Finset.mem_range.mpr small)
      have e := per (i-P) (by omega)
      rw [Nat.sub_add_cancel (by omega : P ≤ i)] at e
      rw [e]
      exact ih _ (by omega)
  let m := 2*B + a (N+4) + 4
  have al : Aligned m.factorial := by
    constructor
    · intro i; exact Nat.dvd_factorial (posJ _) (by have := bound i; unfold m; omega)
    · intro i
      exact Nat.dvd_factorial (Nat.add_pos_left (posJ _) _)
        (by have := bound i; have := bound (i+1); unfold m; omega)
  have big : 2*B + a (N+4) + 4 ≤ m.factorial := Nat.self_le_factorial m
  obtain ⟨j,c,eq⟩ := copy_tail al (by omega)
  have mono : Monotone (fun i => a (i+4)) := by
    apply monotone_nat_of_le_succ
    intro i
    change a (i+4) ≤ a (i+5)
    rw [step (i+2)]
    exact Nat.le_add_right _ _
  have large : N ≤ j := by
    by_contra! lt
    have le : a (j+4) ≤ a (N+4) := mono lt.le
    omega
  intro t
  rw [Nat.add_assoc, ← eq (t+P), ← eq t, ← Nat.add_assoc, per (j+t) (by omega)]

end JumpStudy
