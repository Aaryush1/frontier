import FormalConjectures.OEIS.«260194»

/-! Forcing larger jumps in A260194. Based on the earlier local period.lean. The jump at offset i is taken at index i+2. -/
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


def Aligned (L : ℕ) : Prop := ∀ i, a (i+2) ≤ L → jump i ∣ L

theorem monoA : Monotone a := by
  apply monotone_nat_of_le_succ
  intro i
  match i with
  | 0 | 1 => decide
  | n+2 => rw [step]; omega

-- At a common multiple, the two incoming jumps are forced into three cases.
theorem incoming (n L : ℕ) (h : Aligned L) (he : a (n+5) = L) :
    jump (n+1) = 1 ∧ jump (n+2) ≤ 3 := by
  have e : a (n+4) + jump (n+2) = L := (step (n+2)).symm.trans he
  have hx := (adjacent (n+1)).eq_one_of_dvd
    ((Nat.dvd_add_iff_right (end_dvd (n+1))).mpr (e.symm ▸ h (n+1) ((monoA (by omega : n+1+2 ≤ n+5)).trans_eq he)))
  have prev : a (n+3) + (1 + jump (n+2)) = L := by
    have hh : a (n+4) = a (n+3) + jump (n+1) := step (n+1)
    omega
  have hw := (Nat.dvd_add_iff_right (end_dvd n)).mpr
    (show jump n ∣ a (n+3) + (1 + jump (n+2)) by rw [prev]; exact h n ((monoA (by omega : n+2 ≤ n+5)).trans_eq he))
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


theorem follow {i : ℕ} {s : State} (f : Fits i 0 s) (t : ℕ) :
    Fits (i+t) 0 (walk s t) := by
  induction t with
  | zero => exact f
  | succ t ih =>
    obtain ⟨x,y,c⟩ := ih
    have next : jump (i+t+2) = Nat.gcd (walk s t).c ((walk s t).x + (walk s t).y) := by
      rw [reduced,c,x,y,Nat.add_zero]
    rw [walk]
    refine ⟨y,next,?_⟩
    change a (i+t+5) = (walk s t).c + Nat.gcd (walk s t).c ((walk s t).x + (walk s t).y) + 0
    rw [step (i+t+2),next,c]
    rfl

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
      Nat.dvd_sub (h (i+3) h1) (Nat.gcd_dvd_left _ _)
    have le := Nat.le_of_dvd (show 0 < L - a (i+5) by omega) dv
    have p := posJ (i+3)
    have eq : a (i+1+5) = a (i+5) + jump (i+3) := step (i+3)
    exact ih (i+1) (by omega) (by omega)

-- Choose an offset divisible by 1..72 with L + 241160064 divisible by 73.
def L : ℕ := 326194526925273280539989733609600
def C : ℕ := 241160064

theorem small_dvd {d : ℕ} (hp : 0 < d) (hd : d ≤ 72) : d ∣ L := by
  have all : ∀ k : Fin 73, 0 < k.val → k.val ∣ L := by decide +kernel
  exact all ⟨d,by omega⟩ hp

theorem reset (h : Aligned L) : ∃ j, Fits j L ⟨2,1,57⟩ := by
  obtain ⟨n,e⟩ := reaches h (by decide)
  obtain ⟨hx,hy⟩ := incoming n L h e
  have f : Fits (n+1) 0 ⟨1,jump (n+2),L⟩ := ⟨hx,rfl,e⟩
  have pos := posJ (n+2)
  have hh : ∃ t, walk ⟨1,jump (n+2),L⟩ t = ⟨2,1,57+L⟩ := by
    generalize jump (n+2) = y at pos hy ⊢
    interval_cases y
    · exact ⟨20, by decide +kernel⟩
    · exact ⟨25, by decide +kernel⟩
    · exact ⟨20, by decide +kernel⟩
  obtain ⟨t,ht⟩ := hh
  have r := follow f t
  rw [ht] at r
  exact ⟨n+1+t,r⟩

-- Only the two actual gcds must divide the translation, not the pair sum.
theorem same_gcd {c s : ℕ} (u : Nat.gcd c s ∣ L) (v : Nat.gcd (c+L) s ∣ L) :
    Nat.gcd (c+L) s = Nat.gcd c s := by
  apply Nat.dvd_antisymm
  · exact Nat.dvd_gcd ((Nat.dvd_add_iff_left v).mpr (Nat.gcd_dvd_left _ _))
      (Nat.gcd_dvd_right _ _)
  · exact Nat.dvd_gcd (Nat.dvd_add (Nat.gcd_dvd_left _ _) u) (Nat.gcd_dvd_right _ _)

def MatchAt (j i : ℕ) : Prop :=
  jump j = jump i ∧ jump (j+1) = jump (i+1) ∧ a (j+4) = a (i+4) + L

theorem replay (h : ∀ i, a (i+2) ≤ C + L → jump i ≤ 72)
    {j : ℕ} (r : Fits j L ⟨2,1,57⟩) (t : ℕ) (le : a (24+t+4) ≤ C) :
    MatchAt (j+t) (24+t) := by
  induction t with
  | zero =>
    have orig : Fits 24 0 ⟨2,1,57⟩ := by unfold Fits; decide +kernel
    exact ⟨r.1.trans orig.1.symm, r.2.1.trans orig.2.1.symm,
      r.2.2.trans (congrArg (· + L) orig.2.2.symm)⟩
  | succ t ih =>
    have prev := (monoA (by omega : 24+t+4 ≤ 24+(t+1)+4)).trans le
    obtain ⟨ex,ey,ec⟩ := ih prev
    have u := small_dvd (posJ (24+t+2)) (h _ (by change a (24+t+4) ≤ C+L; omega))
    have v := small_dvd (posJ (j+t+2)) (h _ (by change a (j+t+4) ≤ C+L; omega))
    rw [reduced] at u
    rw [reduced,ex,ey,ec] at v
    have next : jump (j+t+2) = jump (24+t+2) := by
      rw [reduced,ex,ey,ec,reduced (24+t)]
      exact same_gcd u v
    refine ⟨ey,next,?_⟩
    change a (j+t+5) = a (24+t+5) + L
    rw [step (j+t+2), step (24+t+2), next,ec]
    exact Nat.add_right_comm _ _ _

-- The premise is a concrete finite computation, checked separately.
theorem force (t : ℕ) (hc : a (24+t+4) = C)
    (hs : jump (24+t) + jump (24+t+1) = 73) :
    ∃ i, a (i+2) ≤ C + L ∧ 73 ≤ jump i := by
  by_contra! neg
  have h : ∀ i, a (i+2) ≤ C + L → jump i ≤ 72 := fun i hi => Nat.le_of_lt_succ (neg i hi)
  have al : Aligned L := fun i hi => small_dvd (posJ i) (h i (by omega))
  obtain ⟨j,r⟩ := reset al
  obtain ⟨x,y,c⟩ := replay h r t hc.le
  rw [hc] at c
  have val : jump (j+t+2) = 73 := by
    rw [reduced,x,y,c,hs]
    decide +kernel
  exact (Nat.ne_of_lt (neg (j+t+2) c.le)) val

end JumpStudy
