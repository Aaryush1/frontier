import FormalConjectures.GreensOpenProblems.«53»

/-!
# An eight-colour disproof of Green 53

The block-score and random-step method comes from @bdilouya,
https://github.com/lefttosolve2/open-math-agents/pull/297587, whose
construction uses 258 colours. See also the related work on the integer
Katznelson problem submitted by Ryan Alweiss, hexagon:2612.01885v1.
This formalization gives a partition into eight colours. Choosing the
block dimensions and path length together makes five scores sufficient.
Five upper tails and one lower tail for the sum give six outer colours.
The two remaining colours split the enlarged central region.

Fix a codimension d. Each block consists of a leading bit and a q-bit suffix.
A score counts how often a prescribed sign on a suffix equals its leading bit.
On the six outer classes, flipping all leading bits prevents a same-colour
pair, even with d arbitrary block edits. These edits suffice to meet any
consistent system of d binary linear equations.

For the central classes we choose a finite table of steps that hits every
nonempty fibre of every linear map to d bits. Distinct formal prefix parity
vectors are visible in many blocks (`stepCount`). Consequently long simple
paths of formal prefix vectors cannot remain central for a suitable choice
of signs (`signCount`). Lifting the step graph to the space of formal parity
vectors gives the two colours (`bicolor`), each missing all table steps.
The final construction and parameter choices are in `Fibers.partition`.
-/

namespace OpenProblemsAttempt
noncomputable section
open Classical Finset
open scoped Pointwise

abbrev F := ZMod 2
abbrev V (n : ℕ) := Fin n → F
abbrev Block (q : ℕ) := F × V q
abbrev Space (M q : ℕ) := Fin M → Block q
abbrev Table (M q T : ℕ) := Fin M → Fin T → Block q
abbrev Signs (M q : ℕ) := Fin 5 → Fin M → V q → F

variable {d M q T h R : ℕ}

def step (A : Table M q T) (t : Fin T) : Space M q := fun i => A i t

def shift (A : Table M q T) (s : V T) : Space M q :=
  ∑ t, s t • step A t

def pref (w : Fin h → Fin T) (i : Fin h) : V T :=
  ∑ j ∈ Iio i, Pi.single (w j) (1 : F)

def Separate (A : Table M q T) (w : Fin h → Fin T) (b : Fin M) : Prop :=
  ∀ i j, pref w i ≠ pref w j →
    (shift A (pref w i) b).2 ≠ (shift A (pref w j) b).2

def Diverse (A : Table M q T) (h R : ℕ) : Prop :=
  ∀ w : Fin h → Fin T, 2 * R^2 ≤ #{b | Separate A w b}

def hits (σ : Signs M q) (x : Space M q) (j : Fin 5) : ℕ :=
  #{b | σ j b (x b).2 = (x b).1}

def Middle (d : ℕ) (σ : Signs M q) (x : Space M q) : Prop :=
  ∀ j, 2 * hits σ x j ≤ M + d ∧ M ≤ 2 * hits σ x j + d

def Clear (A : Table M q T) (d h : ℕ) (σ : Signs M q) : Prop :=
  ∀ (x : Space M q) (w : Fin h → Fin T),
    (∀ i, Middle d σ (x + shift A (pref w i))) → ¬ Function.Injective (pref w)

def StepCount : Prop :=
  ∀ {M q T h R b : ℕ}, M = 2 * R^2 + b →
    #{A : Table M q T | ¬ Diverse A h R} * (2^q)^b ≤
      T^h * 2^M * (h^2)^b * Fintype.card (Table M q T)

def SignCount : Prop :=
  ∀ {M q T h R : ℕ} (d : ℕ) (A : Table M q T), 0 < R → Diverse A h R →
    #{σ : Signs M q | ¬ Clear A d h σ} * R^(5*h) ≤
      2^(M*(q+1)) * T^h * (2*d+1)^(5*h) * Fintype.card (Signs M q)

def Bipartite : Prop :=
  ∀ {M q T h R : ℕ} (d : ℕ) (A : Table M q T) (σ : Signs M q),
    0 < R → 0 < T → 2 ≤ h → Diverse A h R → Clear A d h σ →
    ∃ col : Space M q → F,
      ∀ x y, Middle d σ x → Middle d σ y →
        ∀ t : Fin T, x + y = step A t → col x ≠ col y

section

namespace StepBounds

abbrev Row (q T : ℕ) := Fin T → Block q

def observe (A : Row q T) (s : V T) : V q := ∑ t, s t • (A t).2

theorem observe_shift (A : Table M q T) (s : V T) (i : Fin M) :
    (shift A s i).2 = observe (A i) s := by
  simp only [shift, Finset.sum_apply, Prod.snd_sum, Pi.smul_apply, step, Prod.smul_snd, observe]

def bump (t : Fin T) (z : V q) : Row q T := fun i => (0, if i = t then z else 0)

theorem bump_observe (A : Row q T) (s : V T) (t : Fin T) (z : V q) :
    observe (A + bump t z) s = observe A s + s t • z := by
  simp [observe, bump, smul_add, smul_ite, sum_add_distrib]

def collide (s u : V T) (q : ℕ) : Finset (Row q T) :=
  univ.filter fun A => s ≠ u ∧ observe A s = observe A u

/-- The suffix added to one differing step is recoverable from a collision. -/
theorem collisions (s u : V T) (q : ℕ) :
    #(collide s u q) * 2^q ≤ Fintype.card (Row q T) := by
  by_cases he : s = u
  · simp [collide,he]
  obtain ⟨t,ht⟩ := Function.ne_iff.mp he
  let f (p : Row q T × V q) := p.1 + bump t p.2
  have hx (A : Row q T) (hA : A ∈ collide s u q) (z : V q) :
      observe (f (A,z)) s - observe (f (A,z)) u = (s t - u t) • z := by
    unfold f
    dsimp only
    rw [bump_observe,bump_observe,(mem_filter.mp hA).2.2,add_sub_add_left_eq_sub,sub_smul]
  have hi : Set.InjOn f ↑(collide s u q ×ˢ (univ : Finset (V q))) := by
    rintro ⟨A,z⟩ hA ⟨B,w⟩ hB h
    have hz := hx A (mem_product.mp hA).1 z
    rw [h,hx B (mem_product.mp hB).1 w] at hz
    have hw : w = z := (smul_right_inj (sub_ne_zero.mpr ht)).mp hz
    subst w
    have : A = B := add_right_cancel (show A + bump t z = B + bump t z from h)
    exact Prod.ext this rfl
  have hb := card_le_card_of_injOn (t := univ) f (fun _ _ => mem_univ _) hi
  rw [card_product,card_univ,card_univ] at hb
  simpa [V,F,ZMod.card] using hb

theorem union_bound {α β : Type} [DecidableEq β] {I : Finset α} {U : α → Finset β}
    {a b : ℕ} (h : ∀ i ∈ I, #(U i) * a ≤ b) :
    #(I.biUnion U) * a ≤ #I * b := by
  refine (Nat.mul_le_mul_right _ card_biUnion_le).trans ?_
  rw [sum_mul]
  exact (sum_le_sum h).trans (by simp)

def bad (w : Fin h → Fin T) (q : ℕ) : Finset (Row q T) :=
  univ.biUnion fun p : Fin h × Fin h => collide (pref w p.1) (pref w p.2) q

theorem bad_count (w : Fin h → Fin T) (q : ℕ) :
    #(bad w q) * 2^q ≤ h^2 * Fintype.card (Row q T) := by
  unfold bad
  refine (union_bound (a := 2^q) (b := Fintype.card (Row q T))
      (fun _ _ => collisions _ _ _)).trans ?_
  simp [sq]

def across (w : Fin h → Fin T) (q : ℕ) (I : Finset (Fin M)) : Finset (Table M q T) :=
  Fintype.piFinset fun i => if i ∈ I then bad w q else univ

theorem across_count (w : Fin h → Fin T) (q : ℕ) {b : ℕ}
    {I : Finset (Fin M)} (hi : #I = b) :
    #(across w q I) * (2^q)^b ≤ (h^2)^b * Fintype.card (Table M q T) := by
  let L := Fintype.card (Row q T)
  have ht : Fintype.card (Table M q T) = L^M := by rw [Fintype.card_fun,Fintype.card_fin]
  have hc : #(across w q I) = #(bad w q)^b * L^(M-b) := by
    rw [across,Fintype.card_piFinset]
    simp only [apply_ite Finset.card,card_univ,prod_ite,prod_const]
    have he : (univ.filter (fun i => i ∈ I)) = I := by ext; simp
    have he' : (univ.filter (fun i => i ∉ I)) = Iᶜ := by ext; simp
    rw [he,he',card_compl,Fintype.card_fin,hi]
  have hb : b ≤ M := by simpa [hi] using card_le_univ I
  rw [hc,ht,mul_right_comm,← mul_pow]
  exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (bad_count w q) b)).trans
    (by rw [mul_pow, mul_assoc, ← pow_add, Nat.add_sub_of_le hb])

def failures (M q b : ℕ) (w : Fin h → Fin T) : Finset (Table M q T) :=
  (univ.powersetCard b).biUnion (across w q)

theorem failures_count (M q b : ℕ) (w : Fin h → Fin T) :
    #(failures M q b w) * (2^q)^b ≤ 2^M * ((h^2)^b * Fintype.card (Table M q T)) := by
  unfold failures
  refine (union_bound (fun i hi => across_count w q (mem_powersetCard.mp hi).2)).trans ?_
  exact Nat.mul_le_mul_right _ ((card_le_univ _).trans (by simp [Fintype.card_finset]))

theorem failure_witness {b : ℕ} (hm : M = 2 * R^2 + b) (A : Table M q T)
    (ha : ¬ Diverse A h R) : A ∈ univ.biUnion (failures M q b (h := h)) := by
  unfold Diverse at ha
  push Not at ha
  obtain ⟨w,hw⟩ := ha
  have hc := card_filter_add_card_filter_not (s := univ) (fun i => Separate A w i)
  rw [card_univ,Fintype.card_fin] at hc
  obtain ⟨I,hI,hb⟩ := exists_subset_card_eq (s := univ.filter fun i => ¬ Separate A w i)
    (show b ≤ _ by omega)
  refine mem_biUnion.mpr ⟨w,mem_univ _,mem_biUnion.mpr
    ⟨I,mem_powersetCard.mpr ⟨subset_univ _,hb⟩,Fintype.mem_piFinset.mpr ?_⟩⟩
  intro i
  by_cases hi : i ∈ I
  · rw [if_pos hi]
    have hn := (mem_filter.mp (hI hi)).2
    unfold Separate at hn
    push Not at hn
    obtain ⟨x,y,hn,hxy⟩ := hn
    rw [observe_shift,observe_shift] at hxy
    exact mem_biUnion.mpr ⟨(x,y),mem_univ _,mem_filter.mpr ⟨mem_univ _,hn,hxy⟩⟩
  · rw [if_neg hi]
    exact mem_univ _

end StepBounds

open StepBounds in
theorem stepCount : StepCount := by
  intro M q T h R b hm
  have hu : univ.filter (fun A : Table M q T => ¬ Diverse A h R) ⊆
      univ.biUnion (failures M q b (h := h)) :=
    fun A hA => failure_witness hm A (mem_filter.mp hA).2
  refine (Nat.mul_le_mul_right _ (card_le_card hu)).trans ?_
  refine (union_bound (fun w _ => failures_count M q b w)).trans ?_
  simp [mul_assoc]

end

section

namespace ScoreCount

/-- A rational bound on the largest level of an even-dimensional Boolean cube. -/
theorem square_bound (n : ℕ) : (2*n+1) * n.centralBinom^2 ≤ 16^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < (n+1)^2)
    calc
      _ = (2*(n+1)+1) * ((n+1) * (n+1).centralBinom)^2 := by ring
      _ = (4 * (2*n+3) * (2*n+1)) * ((2*n+1) * n.centralBinom^2) := by
            rw [Nat.succ_mul_centralBinom_succ]; ring
      _ ≤ (16 * (n+1)^2) * 16^n := Nat.mul_le_mul (by nlinarith) ih
      _ = _ := by ring

theorem central (R : ℕ) : (R^2).centralBinom * R ≤ 2^(2*R^2) := by
  apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (by positivity)
  rw [mul_pow]
  calc
    _ ≤ (2*R^2+1) * (R^2).centralBinom^2 :=
      by rw [mul_comm]; exact Nat.mul_le_mul_right _ (by omega)
    _ ≤ 16^(R^2) := square_bound _
    _ = _ := by rw [show 16 = 2^4 by rfl, ← pow_mul, ← pow_mul]; congr 1; ring

abbrev Item (h : ℕ) := Fin 5 × Fin h

def toggle (σ : Signs M q) (x : Space M q) (j : Fin 5) (U : Finset (Fin M)) : Signs M q :=
  fun k b y => if j = k ∧ b ∈ U ∧ y = (x b).2 then σ k b y + 1 else σ k b y

theorem undo (σ : Signs M q) (x : Space M q) (j : Fin 5) (U : Finset (Fin M)) :
    toggle (toggle σ x j U) x j U = σ := by
  funext k b y
  unfold toggle
  split_ifs
  · exact (by decide : ∀ a : F, a+1+1 = a) _
  · rfl

def centred (d : ℕ) (σ : Signs M q) (x : Space M q) (j : Fin 5) : Prop :=
  2 * hits σ x j ≤ M + d ∧ M ≤ 2 * hits σ x j + d

def picked (x : Space M q) (j : Fin 5) (σ : Signs M q) (K : Finset (Fin M)) :=
  K.filter fun b => σ j b (x b).2 = (x b).1

theorem toggle_inj (σ : Signs M q) (x : Space M q) (j : Fin 5) (K : Finset (Fin M))
    {U W : Finset (Fin M)} (hU : U ⊆ K) (hW : W ⊆ K)
    (e : picked x j (toggle σ x j U) K = picked x j (toggle σ x j W) K) :
    U = W := by
  ext b
  by_cases hb : b ∈ K
  · have he := Finset.ext_iff.mp e b
    simp only [picked, mem_filter, hb, true_and, toggle, and_true] at he
    have hl : ∀ a t : F, ¬(a + 1 = t ↔ a = t) := by decide
    by_cases hu : b ∈ U <;> by_cases hw : b ∈ W <;> simp [hu,hw] at he ⊢
    · exact hl _ _ he
    · exact hl _ _ he.symm
  · exact iff_of_false (fun hu => hb (hU hu)) (fun hw => hb (hW hw))

theorem toggle_hits (σ : Signs M q) (x : Space M q) (j : Fin 5) {K U : Finset (Fin M)}
    (hu : U ⊆ K) :
    hits (toggle σ x j U) x j =
      #(picked x j (toggle σ x j U) K) + #(picked x j σ (univ \ K)) := by
  let s := univ.filter fun b => toggle σ x j U j b (x b).2 = (x b).1
  have ha : s.filter (· ∈ K) = picked x j (toggle σ x j U) K := by
    ext b; simp [s,picked,and_comm]
  have hb : s.filter (· ∉ K) = picked x j σ (univ \ K) := by
    ext b
    by_cases h : b ∈ K
    · simp [s,picked,h]
    · have h' : b ∉ U := fun hm => h (hu hm)
      simp [s,picked,h,toggle,h']
  rw [← ha,← hb]
  exact (card_filter_add_card_filter_not (s:=s) (· ∈ K)).symm

def options (σ : Signs M q) (x : Space M q) (j : Fin 5) (K : Finset (Fin M)) (d : ℕ) :=
  K.powerset.filter fun U => centred d (toggle σ x j U) x j

theorem few (σ : Signs M q) (x : Space M q) (j : Fin 5) {K : Finset (Fin M)}
    (hk : #K = 2*R^2) (d : ℕ) :
    #(options σ x j K d) ≤ (2*d+1) * (R^2).centralBinom := by
  let a := #(picked x j σ (univ \ K))
  let level (m : ℕ) := K.powersetCard ((M+d)/2 - a - m)
  have hi : #(options σ x j K d) ≤ #((range (2*d+1)).biUnion level) := by
    apply card_le_card_of_injOn (fun U => picked x j (toggle σ x j U) K)
    · intro U hu
      obtain ⟨hu,hm⟩ := mem_filter.mp hu
      unfold centred at hm
      rw [toggle_hits σ x j (mem_powerset.mp hu)] at hm
      let b := #(picked x j (toggle σ x j U) K)
      have hs : 2 * (b + a) ≤ M + d ∧ M ≤ 2 * (b + a) + d := hm
      exact mem_biUnion.mpr ⟨(M+d)/2 - a - b,mem_range.mpr (by omega),
        mem_powersetCard.mpr ⟨filter_subset _ _,show b = _ by omega⟩⟩
    · intro U hu W hw
      exact toggle_inj σ x j K (mem_powerset.mp (mem_filter.mp hu).1)
        (mem_powerset.mp (mem_filter.mp hw).1)
  refine (hi.trans card_biUnion_le).trans ?_
  have hl (m : ℕ) : #(level m) ≤ (R^2).centralBinom := by
    unfold level; rw [card_powersetCard,hk]
    exact Nat.choose_le_centralBinom _ _
  exact (sum_le_sum (s := range (2*d+1)) fun m _ => hl m).trans (by simp)

def eligible (d : ℕ) (p : Fin h → Space M q) (S : Finset (Item h)) : Finset (Signs M q) :=
  univ.filter fun σ => ∀ a ∈ S, centred d σ (p a.2) a.1

def Distinct (p : Fin h → Space M q) (K : Finset (Fin M)) : Prop :=
  ∀ b ∈ K, ∀ i i' : Fin h, (p i b).2 = (p i' b).2 → i = i'

theorem keep {p : Fin h → Space M q} {K : Finset (Fin M)} (hd : Distinct p K)
    {S : Finset (Item h)} {a : Item h} (ha : a ∉ S) {σ : Signs M q}
    (hs : σ ∈ eligible d p (insert a S)) {U : Finset (Fin M)} (hu : U ⊆ K) :
    toggle σ (p a.2) a.1 U ∈ eligible d p S := by
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  intro c hc
  have he : hits (toggle σ (p a.2) a.1 U) (p c.2) c.1 = hits σ (p c.2) c.1 := by
    apply congrArg Finset.card
    apply filter_congr
    intro b _
    have h : ¬(a.1 = c.1 ∧ b ∈ U ∧ (p c.2 b).2 = (p a.2 b).2) := by
      rintro ⟨h₁,h₂,h₃⟩
      have e : a = c := Prod.ext h₁ (hd b (hu h₂) _ _ h₃.symm)
      exact ha (e.symm ▸ hc)
    rw [toggle, if_neg h]
  unfold centred
  rw [he]
  exact (mem_filter.mp hs).2 c (mem_insert_of_mem hc)

theorem step_count {p : Fin h → Space M q} {K : Finset (Fin M)} (hd : Distinct p K)
    (hk : #K = 2*R^2) {S : Finset (Item h)} {a : Item h} (ha : a ∉ S) (d : ℕ) :
    #(eligible d p (insert a S)) * R ≤ #(eligible d p S) * (2*d+1) := by
  let fam (σ : Signs M q) := options σ (p a.2) a.1 K d
  let P := (eligible d p (insert a S)) ×ˢ K.powerset
  let f (z : Signs M q × Finset (Fin M)) : (_ : Signs M q) × Finset (Fin M) :=
    ⟨toggle z.1 (p a.2) a.1 z.2, z.2⟩
  have hi : #P ≤ #((eligible d p S).sigma fam) := by
    apply card_le_card_of_injOn f
    · rintro ⟨σ,U⟩ hz
      obtain ⟨hs,hu⟩ := mem_product.mp hz
      refine mem_sigma.mpr ⟨keep hd ha hs (mem_powerset.mp hu), mem_filter.mpr ⟨hu, ?_⟩⟩
      dsimp [f]; rw [undo]
      exact (mem_filter.mp hs).2 a (mem_insert_self _ _)
    · intro z _ y _ he
      let g (r : (_ : Signs M q) × Finset (Fin M)) :=
        (toggle r.1 (p a.2) a.1 r.2, r.2)
      simpa [g,f,undo] using congrArg g he
  unfold P at hi
  rw [card_product, card_powerset, hk, card_sigma] at hi
  have hb := hi.trans (sum_le_sum (s := eligible d p S)
    (fun σ _ => few σ (p a.2) a.1 hk d))
  rw [sum_const, smul_eq_mul, ← mul_assoc] at hb
  apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < 2^(2*R^2))
  calc
    _ = #(eligible d p (insert a S)) * 2^(2*R^2) * R := by ring
    _ ≤ #(eligible d p S) * (2*d+1) * (R^2).centralBinom * R := Nat.mul_le_mul_right _ hb
    _ ≤ _ := by rw [mul_assoc _ (R^2).centralBinom]; exact Nat.mul_le_mul_left _ (central R)

theorem joint {p : Fin h → Space M q} {K : Finset (Fin M)} (hd : Distinct p K)
    (hk : #K = 2*R^2) (d : ℕ) (S : Finset (Item h)) :
    #(eligible d p S) * R^(#S) ≤ (2*d+1)^(#S) * Fintype.card (Signs M q) := by
  induction S using Finset.induction_on with
  | empty => simp [eligible]
  | @insert a S ha ih =>
    rw [card_insert_of_notMem ha,pow_succ',pow_succ']
    calc
      _ = #(eligible d p (insert a S)) * R * R^(#S) := by ring
      _ ≤ #(eligible d p S) * (2*d+1) * R^(#S) := Nat.mul_le_mul_right _ (step_count hd hk ha d)
      _ = (2*d+1) * (#(eligible d p S) * R^(#S)) := by ring
      _ ≤ (2*d+1) * ((2*d+1)^(#S) * Fintype.card (Signs M q)) := Nat.mul_le_mul_left _ ih
      _ = _ := by ring

def bad (A : Table M q T) (d : ℕ) (z : Space M q × (Fin h → Fin T)) :
    Finset (Signs M q) :=
  univ.filter fun σ => Function.Injective (pref z.2) ∧
    ∀ i, Middle d σ (z.1 + shift A (pref z.2 i))

theorem fixed {A : Table M q T} (ha : Diverse A h R) (d : ℕ)
    (z : Space M q × (Fin h → Fin T)) :
    #(bad A d z) * R^(5*h) ≤ (2*d+1)^(5*h) * Fintype.card (Signs M q) := by
  by_cases he : Function.Injective (pref z.2)
  · obtain ⟨K,hk,hc⟩ := exists_subset_card_eq (ha z.2)
    let p (i : Fin h) := z.1 + shift A (pref z.2 i)
    have hd : Distinct p K := by
      intro b hb i j hij
      apply he
      by_contra h
      exact (mem_filter.mp (hk hb)).2 i j h (add_left_cancel (show
        (z.1 b).2 + (shift A (pref z.2 i) b).2 =
        (z.1 b).2 + (shift A (pref z.2 j) b).2 from hij))
    have hs : bad A d z ⊆ eligible d p univ := by
      intro σ hσ
      exact mem_filter.mpr ⟨mem_univ _, fun a _ => (mem_filter.mp hσ).2.2 a.2 a.1⟩
    have hh := joint hd hc d univ
    rw [show #(univ : Finset (Item h)) = 5*h by simp [Item]] at hh
    exact (Nat.mul_le_mul_right _ (card_le_card hs)).trans hh
  · simp [bad,he]

end ScoreCount

open ScoreCount in
theorem signCount : SignCount := by
  intro M q T h R d A _ ha
  let Z := Space M q × (Fin h → Fin T)
  have hsub : (univ.filter fun σ : Signs M q => ¬ Clear A d h σ) ⊆
      (univ : Finset Z).biUnion (bad A d) := by
    intro σ hs
    have ht := (mem_filter.mp hs).2
    unfold Clear at ht
    push Not at ht
    obtain ⟨x,w,hx,hw⟩ := ht
    exact mem_biUnion.mpr ⟨(x,w),mem_univ _,mem_filter.mpr ⟨mem_univ _,hw,hx⟩⟩
  have hc : #(univ : Finset Z) = 2^(M*(q+1)) * T^h := by
    simp only [Z,Space,Block,V,F,card_univ,Fintype.card_prod,Fintype.card_fun,
      Fintype.card_fin,ZMod.card]
    rw [mul_comm M, pow_mul, pow_succ', mul_comm 2]
  refine (Nat.mul_le_mul_right _ ((card_le_card hsub).trans card_biUnion_le)).trans ?_
  rw [Finset.sum_mul]
  refine (sum_le_sum (s := (univ : Finset Z)) (fun z _ => fixed ha d z)).trans ?_
  rw [sum_const,smul_eq_mul,hc,mul_assoc _ ((2*d+1)^(5*h))]

end

section

namespace LiftSigns

variable {A : Table M q T} {σ : Signs M q}

theorem twice {X : Type} [AddCommMonoid X] [Module F X] (x : X) : x + x = 0 := by
  rw [← two_smul F x, show (2:F) = 0 by decide, zero_smul]

def mark (t : Fin T) : V T := Pi.single t 1

theorem mark_ne (t : Fin T) : mark t ≠ 0 := by
  intro he
  have ht := congrFun he t
  simp [mark] at ht

theorem shift_zero (A : Table M q T) : shift A 0 = 0 := by
  simp [shift]

theorem shift_add (A : Table M q T) (u v : V T) :
    shift A (u + v) = shift A u + shift A v := by
  simp only [shift, Pi.add_apply, add_smul, sum_add_distrib]

theorem shift_mark (A : Table M q T) (t : Fin T) :
    shift A (mark t) = step A t := by
  simp [shift, mark, Pi.single_apply, ite_smul]

theorem pref_zero (w : Fin h → Fin T) (hh : 0 < h) : pref w ⟨0,hh⟩ = 0 := by
  have he : Iio (⟨0,hh⟩ : Fin h) = ∅ := by
    ext i
    simp only [mem_Iio, notMem_empty, iff_false]
    exact Nat.not_lt_zero i.val
  rw [pref,he,sum_empty]

theorem pref_add (w : Fin h → Fin T) (i : ℕ) (hi : i+1 < h) :
    pref w ⟨i+1,hi⟩ = pref w ⟨i,by omega⟩ + mark (w ⟨i,by omega⟩) := by
  let j : Fin h := ⟨i,by omega⟩
  have he : Iio (⟨i+1,hi⟩ : Fin h) = insert j (Iio j) := by
    ext k
    simp only [mem_Iio,mem_insert]
    rw [Fin.lt_def, Fin.lt_def, Fin.ext_iff]
    change k.val < i+1 ↔ k.val = i ∨ k.val < i
    omega
  rw [pref,he,sum_insert (by simp),add_comm]
  rfl

/-- Walk in the space of formal step parities. -/
def liftGraph (d : ℕ) (A : Table M q T) (σ : Signs M q) (x : Space M q) :
    SimpleGraph (V T) where
  Adj p r := Middle d σ (x + shift A p) ∧ Middle d σ (x + shift A r) ∧
    ∃ t, r = p + mark t
  symm := ⟨by
    rintro p r ⟨hp,hr,t,rfl⟩
    exact ⟨hr,hp,t,by rw [add_assoc,twice,add_zero]⟩⟩
  loopless := ⟨by
    rintro p ⟨_,_,t,he⟩
    exact mark_ne t (add_left_cancel (he.symm.trans (add_zero p).symm))⟩

theorem trace_word {x : Space M q} {p r : V T} (ht : 0 < T)
    (P : (liftGraph d A σ x).Walk p r) (h : ℕ) :
    ∃ w : Fin h → Fin T, ∀ i : Fin h, i.val ≤ P.length →
      p + pref w i = P.getVert i.val := by
  have hh : ∀ i : Fin h, ∃ t, P.length ≤ i.val ∨
      P.getVert (i.val + 1) = P.getVert i.val + mark t := by
    intro i
    by_cases hi : i.val < P.length
    · obtain ⟨t,he⟩ := (P.adj_getVert_succ hi).2.2
      exact ⟨t,Or.inr he⟩
    · exact ⟨⟨0,ht⟩,Or.inl (le_of_not_gt hi)⟩
  choose w hw using hh
  refine ⟨w,?_⟩
  rintro ⟨n,hn⟩
  change n ≤ P.length → p + pref w ⟨n,hn⟩ = P.getVert n
  induction n with
  | zero =>
    intro _
    rw [pref_zero,add_zero,P.getVert_zero]
  | succ n ih =>
    intro hlen
    rw [pref_add, ← add_assoc, ih (by omega) (by omega)]
    exact ((hw ⟨n,by omega⟩).resolve_left (Nat.not_le.mpr hlen)).symm

/-- Two reachable formal vectors cannot have the same image unless they coincide. -/
theorem unique_image (hr : 0 < R) (ht : 0 < T) (hd : Diverse A h R)
    (hc : Clear A d h σ) {x : Space M q} {p r : V T}
    (hp : (liftGraph d A σ x).Reachable p r) (he : shift A p = shift A r) :
    p = r := by
  obtain ⟨P,hP⟩ := hp.exists_isPath
  obtain ⟨w,hw⟩ := trace_word ht P h
  have hlen : P.length < h := by
    by_contra! hl
    apply hc (x + shift A p) w
    · intro i
      rw [add_assoc,← shift_add,hw i (by omega)]
      exact (P.adj_getVert_succ (i := i.val) (by omega)).1
    · intro i j hij
      apply Fin.ext
      apply hP.getVert_injOn (show i.val ≤ P.length by omega) (show j.val ≤ P.length by omega)
      rw [← hw i (by omega),← hw j (by omega),hij]
  let i : Fin h := ⟨0,by omega⟩
  let j : Fin h := ⟨P.length,hlen⟩
  have hi : p + pref w i = p := (hw i (Nat.zero_le _)).trans P.getVert_zero
  have hj : p + pref w j = r := (hw j le_rfl).trans P.getVert_length
  have ha : shift A (pref w i) = shift A (pref w j) := by
    apply add_left_cancel (a := shift A p)
    rw [← shift_add,← shift_add,hi,hj,he]
  obtain ⟨b,hb⟩ := card_pos.mp (lt_of_lt_of_le (by positivity) (hd w))
  have hij : pref w i = pref w j := by
    by_contra hn
    exact (mem_filter.mp hb).2 i j hn (by rw [ha])
  exact hi.symm.trans ((congrArg (p + ·) hij).trans hj)

open SimpleGraph

variable {x y : Space M q} {t : Fin T}

theorem move_image (he : x+y = step A t) (p : V T) :
    x + shift A (mark t + p) = y + shift A p := by
  rw [shift_add,shift_mark, ← he,← add_assoc,← add_assoc,twice,zero_add]

theorem move_reachable (hx : Middle d σ x) (hy : Middle d σ y)
    (he : x+y = step A t) {p : V T} (hp : (liftGraph d A σ y).Reachable 0 p) :
    (liftGraph d A σ x).Reachable 0 (mark t+p) := by
  let f : (liftGraph d A σ y) →g (liftGraph d A σ x) :=
    ⟨fun r => mark t + r, by
      rintro u v ⟨hu,hv,i,rfl⟩
      exact ⟨by rw [move_image he]; exact hu, by rw [move_image he]; exact hv,
        i, (add_assoc _ _ _).symm⟩⟩
  have hm : (liftGraph d A σ x).Adj 0 (mark t + 0) := by
    refine ⟨by simpa only [shift_zero,add_zero] using hx, ?_, t, by rw [zero_add,add_zero]⟩
    rw [move_image he,shift_zero,add_zero]
    exact hy
  exact hm.reachable.trans (hp.map f)

/-- The images of the formal vectors reachable from zero. -/
def images (d : ℕ) (A : Table M q T) (σ : Signs M q) (x : Space M q) : Set (Space M q) :=
  {z | ∃ p, (liftGraph d A σ x).Reachable 0 p ∧ x + shift A p = z}

theorem images_le (hx : Middle d σ x) (hy : Middle d σ y) (he : x+y = step A t) :
    images d A σ y ⊆ images d A σ x := by
  rintro _ ⟨p,hp,rfl⟩
  exact ⟨_,move_reachable hx hy he hp,move_image he p⟩

def root (S : Set (Space M q)) : Space M q := if hs : S.Nonempty then hs.choose else 0

theorem root_reachable (d : ℕ) (A : Table M q T) (σ : Signs M q) (x : Space M q) :
    ∃ p, (liftGraph d A σ x).Reachable 0 p ∧ x + shift A p = root (images d A σ x) := by
  have h : (images d A σ x).Nonempty :=
    ⟨_,0,SimpleGraph.Reachable.rfl,rfl⟩
  rw [root,dif_pos h]
  exact h.choose_spec

end LiftSigns

open LiftSigns in
theorem bicolor : Bipartite := by
  intro M q T h R d A σ hr ht _ hd hc
  choose p hp he using root_reachable d A σ
  refine ⟨fun x => ∑ i, p x i, ?_⟩
  intro x y hx hy t ht'
  have hi : images d A σ x = images d A σ y :=
    Set.Subset.antisymm (images_le hy hx ((add_comm y x).trans ht')) (images_le hx hy ht')
  have h₁ := move_reachable hx hy ht' (hp y)
  have h₂ : shift A (p x) = shift A (mark t + p y) := by
    apply add_left_cancel (a := x)
    rw [he,move_image ht',he,hi]
  have heq := unique_image hr ht hd hc ((hp x).symm.trans h₁) h₂
  change (∑ i, p x i) ≠ ∑ i, p y i
  rw [heq]
  simp only [Pi.add_apply,sum_add_distrib,mark,Fintype.sum_pi_single']
  exact fun h => one_ne_zero (add_right_cancel (h.trans (zero_add _).symm))

end

namespace Fibers

abbrev Lin (M q d : ℕ) := Space M q →ₗ[F] V d

def Meet (d : ℕ) (A : Table M q T) : Prop :=
  ∀ (f : Lin M q d) (x : Space M q), ∃ t, f (step A t) = f x

def Flip (d : ℕ) (z : Space M q) : Prop :=
  #{i | z i ≠ (1,0)} ≤ d

abbrev Shade := (Fin 5 ⊕ Unit) ⊕ F

def Omit (d : ℕ) (col : Space M q → Shade) : Prop :=
  ∀ (c : Shade) (f : Lin M q d) (x : Space M q), ∃ z, f z = f x ∧
    ∀ u v, col u = c → col v = c → u+v ≠ z

theorem dim (M q : ℕ) : Module.finrank F (Space M q) = M * (q+1) := by
  unfold Space
  rw [Module.finrank_pi_fintype]
  simp [Block,V, Module.finrank_prod, Nat.add_comm]

theorem correction (f : Lin M q d) (x : Space M q) :
    ∃ z, f z = f x ∧ Flip d z := by
  let u : Space M q := fun _ => (1,0)
  let y := x - u
  let g (i : Fin M) : Space M q := Pi.single i (y i)
  let v : Fin M → V d := f ∘ g
  have hv : f y ∈ Submodule.span F (Set.range v) := by
    apply (Submodule.mem_span_range_iff_exists_fun F).mpr
    refine ⟨fun _ => 1, ?_⟩
    simp only [one_smul,v,Function.comp_apply, ← map_sum]
    rw [show (∑ i, g i) = y from Finset.univ_sum_single y]
  obtain ⟨ι,a,ha,hs,hi⟩ := exists_linearIndependent' F v
  let _ : Fintype ι := Fintype.ofInjective a ha
  rw [← hs] at hv
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp hv
  let w := ∑ j, c j • g (a j)
  have hw : f w = f y := by simp only [w,map_sum,map_smul]; exact hc
  refine ⟨w+u, by rw [map_add,hw]; simp [y], ?_⟩
  have hd : Fintype.card ι ≤ d := by
    simpa [V,Module.finrank_pi] using hi.fintype_card_le_finrank
  refine le_trans (card_le_card (t := Finset.univ.image a) ?_)
    (card_image_le.trans (by simpa using hd))
  intro i hi
  by_contra hn
  have hn' (j : ι) : i ≠ a j := fun h => hn (mem_image.mpr ⟨j,mem_univ _,h.symm⟩)
  have hw' : w i = 0 := by simp [w, Finset.sum_apply, g, Pi.single_eq_of_ne, hn']
  exact (mem_filter.mp hi).2 (by simp [hw',u])

theorem flip_block (x y : Block q) (s : V q → F) :
    let a : ℕ := if s x.2 = x.1 then 1 else 0
    let b : ℕ := if s y.2 = y.1 then 1 else 0
    let e : ℕ := if x + y ≠ (1,0) then 1 else 0
    a+b ≤ 1+e ∧ 1 ≤ a+b+e := by
  by_cases h : x + y = (1,0)
  · have hx : x.1 + y.1 = 1 := congrArg Prod.fst h
    have hy : x.2 + y.2 = 0 := congrArg Prod.snd h
    have he : x.2 = y.2 := by
      funext i
      have hi : x.2 i + y.2 i = 0 := congrFun hy i
      exact (by decide : ∀ a b : F, a+b = 0 → a = b) _ _ hi
    rw [he]
    simp only [h,ne_eq,not_true_eq_false, if_false, Nat.add_zero]
    exact (by decide : ∀ t a b : F, a+b = 1 →
      (if t = a then 1 else 0) + (if t = b then 1 else 0) ≤ (1:ℕ) ∧
      1 ≤ (if t = a then 1 else 0) + (if t = b then 1 else 0)) _ _ _ hx
  · simp only [h,ne_eq,not_false_eq_true,if_true]; split_ifs <;> omega

theorem flip_hits (σ : Signs M q) (x y : Space M q) (hf : Flip d (x+y)) (j : Fin 5) :
    hits σ x j + hits σ y j ≤ M+d ∧ M ≤ hits σ x j + hits σ y j + d := by
  unfold hits
  unfold Flip at hf
  simp only [card_filter,Pi.add_apply] at hf ⊢
  have hl := sum_le_sum (s := Finset.univ) (fun i _ => (flip_block (x i) (y i) (σ j i)).1)
  have hr := sum_le_sum (s := Finset.univ) (fun i _ => (flip_block (x i) (y i) (σ j i)).2)
  simp only [sum_add_distrib,sum_const, card_univ,Fintype.card_fin,smul_eq_mul,mul_one] at hl hr
  omega

/-- Use the five upper tails and a single lower tail for their sum.
Outside these six classes every coordinate is within the wider central interval. -/
theorem classification (d : ℕ) (σ : Signs M q) (mid : Space M q → F) :
    ∃ col : Space M q → Shade, ∀ x,
      match col x with
      | .inl (.inl j) => M + d < 2 * hits σ x j
      | .inl (.inr _) => 2 * (∑ j, hits σ x j) + 5*d < 5*M
      | .inr c => Middle (9*d) σ x ∧ mid x = c := by
  refine Classical.axiomOfChoice (r := fun (x : Space M q) (c : Shade) =>
    match c with
    | .inl (.inl j) => M + d < 2 * hits σ x j
    | .inl (.inr _) => 2 * (∑ j, hits σ x j) + 5*d < 5*M
    | .inr i => Middle (9*d) σ x ∧ mid x = i) ?_
  intro x
  by_cases hp : ∃ j, M + d < 2 * hits σ x j
  · obtain ⟨j,hj⟩ := hp
    exact ⟨.inl (.inl j),hj⟩
  by_cases hn : 2 * (∑ j, hits σ x j) + 5*d < 5*M
  · exact ⟨.inl (.inr ()),hn⟩
  push Not at hp
  refine ⟨.inr (mid x),?_,rfl⟩
  intro j
  have ht := sum_le_sum (s := Finset.univ.erase j) fun i _ => hp i
  rw [← mul_sum,sum_const,card_erase_of_mem (mem_univ j),card_univ,Fintype.card_fin,
    nsmul_eq_mul] at ht
  rw [← sum_erase_add _ _ (mem_univ j)] at hn
  have := hp j
  omega

theorem colour (hb : Bipartite) {A : Table M q T} {σ : Signs M q}
    (hr : 0 < R) (ht : 0 < T) (hh : 2 ≤ h) (ha : Meet d A)
    (hd : Diverse A h R) (hs : Clear A (9*d) h σ) :
    ∃ col : Space M q → Shade, Omit d col := by
  obtain ⟨mid,hm⟩ := hb (9*d) A σ hr ht hh hd hs
  obtain ⟨col,hcol⟩ := classification d σ mid
  refine ⟨col, ?_⟩
  intro c f x
  rcases c with a|c
  · obtain ⟨z,hz,hf⟩ := correction f x
    refine ⟨z,hz,?_⟩
    rintro u v hu hv rfl
    have h₁ := hcol u
    have h₂ := hcol v
    rw [hu] at h₁
    rw [hv] at h₂
    rcases a with j|_
    · have := flip_hits σ u v hf j
      simp only at h₁ h₂
      omega
    · have ht := sum_le_sum (s := Finset.univ) fun j _ => (flip_hits σ u v hf j).2
      rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,sum_add_distrib,
        sum_add_distrib,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin] at ht
      simp only at h₁ h₂
      omega
  · obtain ⟨t,he⟩ := ha f x
    refine ⟨step A t,he,?_⟩
    intro u v hu hv h
    have h₁ := hcol u
    have h₂ := hcol v
    rw [hu] at h₁
    rw [hv] at h₂
    exact hm u v h₁.1 h₂.1 t h (h₁.2.trans h₂.2.symm)

def pad {r d : ℕ} (_hr : r ≤ d) : V r →ₗ[F] V d where
  toFun x i := if h : i.val < r then x ⟨i.val,h⟩ else 0
  map_add' x y := by funext i; simp; split <;> simp
  map_smul' t x := by funext i; simp

theorem pad_inj {r d : ℕ} (hr : r ≤ d) : Function.Injective (pad hr) := by
  intro x y he
  funext i
  have h := congrFun he (Fin.castLE hr i)
  simpa [pad, i.isLt] using h

theorem identify {N : ℕ} (S : AffineSubspace F (V N)) (hd : d < N)
    (hc : N ≤ Module.finrank F S.direction + d) :
    ∃ (x : V N) (f : V N →ₗ[F] V d), ∀ y, f y = f x → y ∈ S := by
  have hs : (S : Set (V N)).Nonempty := by
    apply S.nonempty_iff_ne_bot.mpr
    intro he
    rw [he] at hc
    rw [AffineSubspace.direction_bot] at hc
    simp at hc
    omega
  obtain ⟨x,hx⟩ := hs
  let r := Module.finrank F (V N ⧸ S.direction)
  have hr : r ≤ d := by
    have h := S.direction.finrank_quotient_add_finrank
    change r + _ = _ at h
    rw [Module.finrank_pi, Fintype.card_fin] at h
    omega
  let e : (V N ⧸ S.direction) ≃ₗ[F] V r :=
    LinearEquiv.ofFinrankEq _ _ (by rw [Module.finrank_pi,Fintype.card_fin])
  refine ⟨x, (pad hr).comp (e.toLinearMap.comp S.direction.mkQ), ?_⟩
  intro y hy
  have hz : S.direction.mkQ y = S.direction.mkQ x := e.injective (pad_inj hr hy)
  have h := AffineSubspace.vadd_mem_of_mem_direction
    ((Submodule.Quotient.eq S.direction).mp hz) hx
  simpa using h

theorem impossible {col : Space M q → Shade} (hd : d < M * (q+1))
    (ho : Omit d col) :
    ∃ (n : ℕ) (C : Fin 8 → Set (𝔽₂ n)), (⋃ i, C i) = Set.univ ∧
      Pairwise (Function.onFun Disjoint C) ∧
      ∀ i, ∀ S : AffineSubspace F (𝔽₂ n), (S : Set (𝔽₂ n)) ⊆ C i + C i →
        ¬ n ≤ Module.finrank F S.direction + d := by
  let n := M * (q+1)
  let e : Space M q ≃ₗ[F] V n :=
    LinearEquiv.ofFinrankEq _ _ (by rw [dim,Module.finrank_pi,Fintype.card_fin])
  let a : Fin 8 ≃ Shade := (Fintype.equivFinOfCardEq (by simp [Shade,F,ZMod.card])).symm
  let C (i : Fin 8) := {x : V n | col (e.symm x) = a i}
  refine ⟨n,C,Set.eq_univ_of_forall (fun x => ?_),?_,?_⟩
  · obtain ⟨i,hi⟩ := a.surjective (col (e.symm x))
    exact Set.mem_iUnion.mpr ⟨i,hi.symm⟩
  · intro i j hij
    exact Set.disjoint_left.mpr fun x hx hx' => hij (a.injective (Eq.trans (Eq.symm hx) hx'))
  · intro i S hS hc
    obtain ⟨x,f,hf⟩ := identify S hd hc
    obtain ⟨z,hz,hu⟩ := ho (a i) (f.comp e.toLinearMap) (e.symm x)
    have hm := hf (e z) (by simpa using hz)
    obtain ⟨u,hu',v,hv',he⟩ := hS hm
    apply hu (e.symm u) (e.symm v) hu' hv'
    change u + v = e z at he
    rw [← map_add, he, LinearEquiv.symm_apply_apply]

theorem bernoulli (x y n : ℕ) : x^(n+1) + n*y*x^n ≤ x*(x+y)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      _ = x * (x^(n+1) + n*y*x^n) + (y*x)*x^n := by ring
      _ ≤ x * (x*(x+y)^n) + (y*x)*(x+y)^n :=
        Nat.add_le_add (Nat.mul_le_mul_left _ ih)
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
      _ = _ := by ring

theorem halve {x y u : ℕ} (hu : 0 < u) (h : x+y ≤ u*y) : 2*x^u ≤ (x+y)^u := by
  rcases Nat.eq_zero_or_pos x with h₀|hx
  · simp [h₀, Nat.zero_pow hu]
  refine Nat.le_of_mul_le_mul_left ?_ hx
  calc
    _ = x^(u+1) + x * x^u := by ring
    _ ≤ x^(u+1) + u*y*x^u := Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _
    _ ≤ _ := bernoulli x y u

theorem avoid_many {x y u t k : ℕ} (hu : 0 < u) (h : x+y ≤ u*y) (ht : u*k ≤ t) :
    2^k * x^t ≤ (x+y)^t := by
  obtain ⟨w,rfl⟩ := Nat.exists_eq_add_of_le ht
  rw [pow_add,pow_add,pow_mul,pow_mul,← mul_assoc,← mul_pow]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left (halve hu h) k) (Nat.pow_le_pow_left (by omega) _)

theorem large_fibre (f : Lin M q d) (x : Space M q) :
    Fintype.card (Space M q) ≤ 2^d * #{y : Space M q | f y = f x} := by
  let A := Finset.univ.filter fun y => f y = f x
  have h (z : V d) : #{y | f y = z} ≤ #A := by
    rcases (Finset.univ.filter (fun y => f y = z)).eq_empty_or_nonempty with he|⟨u,hu⟩
    · rw [he]; simp
    have hf := (mem_filter.mp hu).2
    refine card_le_card_of_injOn (fun v => v-u+x) ?_ ?_
    · intro v hv
      exact mem_filter.mpr ⟨mem_univ _,by rw [map_add,map_sub,(mem_filter.mp hv).2,hf,sub_self,zero_add]⟩
    · intro v _ w _ he
      exact ((sub_add_cancel v u).symm.trans (congrArg (·+u) (add_right_cancel he))).trans (sub_add_cancel w u)
  have hb := sum_le_sum (s := Finset.univ) fun z _ => h z
  rw [sum_card_fiberwise_eq_card_filter, sum_const,nsmul_eq_mul] at hb
  simpa [V,F,ZMod.card] using hb

theorem row_count (M q T : ℕ) :
    Fintype.card (Table M q T) = Fintype.card (Space M q)^T := by
  simp only [Space,Table,Fintype.card_fun,Fintype.card_fin,← pow_mul]
  rw [mul_comm]

theorem miss_count (f : Lin M q d) (x : Space M q) :
    #{A : Table M q T | ∀ t, f (step A t) ≠ f x} ≤
      #{y : Space M q | f y ≠ f x}^T := by
  let X := Finset.univ.filter (fun A : Table M q T => ∀ t, f (step A t) ≠ f x)
  let Y := Finset.univ.filter fun y => f y ≠ f x
  let g : X → Fin T → Y := fun A t =>
    ⟨step A.1 t, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp A.2).2 t⟩⟩
  have hi : Function.Injective g := by
    intro A B he
    apply Subtype.ext
    funext i t
    exact congrFun (congrArg Subtype.val (congrFun he t)) i
  have hc := Fintype.card_le_of_injective g hi
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_coe,Fintype.card_coe] at hc
  exact hc

theorem miss_decay (f : Lin M q d) (x : Space M q) {k : ℕ} (ht : 2^d*k ≤ T) :
    2^k * #{A : Table M q T | ∀ t, f (step A t) ≠ f x} ≤ Fintype.card (Table M q T) := by
  let B := Finset.univ.filter fun y => f y ≠ f x
  let G := Finset.univ.filter fun y => f y = f x
  have he : #B + #G = Fintype.card (Space M q) := by
    rw [Nat.add_comm]
    exact (card_filter_add_card_filter_not (fun y => f y = f x)).trans card_univ
  have h := large_fibre f x
  rw [← he] at h
  have hh := avoid_many (by positivity : 0 < 2^d) h ht
  rw [he,← row_count] at hh
  exact (Nat.mul_le_mul_left (2^k) (miss_count f x)).trans hh

theorem meet_count (ht : 2^d * (M*(q+1)*(d+1)+2) ≤ T) :
    4 * #{A : Table M q T | ¬ Meet d A} ≤ Fintype.card (Table M q T) := by
  let N := M*(q+1)
  let k := N*(d+1)+2
  let _ : Fintype (Lin M q d) := Fintype.ofInjective (fun f : Lin M q d => (f : Space M q → V d)) DFunLike.coe_injective
  let Z := Lin M q d × Space M q
  let W (z : Z) := Finset.univ.filter (fun A : Table M q T =>
    ∀ t, z.1 (step A t) ≠ z.1 z.2)
  have hb : Finset.univ.filter (fun A : Table M q T => ¬ Meet d A) ⊆ Finset.univ.biUnion W := by
    intro A ha
    have h := (mem_filter.mp ha).2
    unfold Meet at h
    push Not at h
    obtain ⟨f,x,h⟩ := h
    exact mem_biUnion.mpr ⟨(f,x),mem_univ _,mem_filter.mpr ⟨mem_univ _,h⟩⟩
  have hc : Fintype.card Z * 4 = 2^k := by
    rw [show Fintype.card Z = Fintype.card (Lin M q d) * Fintype.card (Space M q)
      from Fintype.card_prod _ _, Module.card_eq_pow_finrank (K:=F),
      Module.card_eq_pow_finrank (K:=F) (V:=Space M q), Module.finrank_linearMap,
      dim,Module.finrank_pi,Fintype.card_fin]
    rw [show Fintype.card F = 2 from ZMod.card 2, ← pow_add]
    simp [k,N, Nat.mul_add,pow_add]
  have h : 2^k * #(Finset.univ.biUnion W) ≤ Fintype.card Z * Fintype.card (Table M q T) := by
    refine (Nat.mul_le_mul_left _ card_biUnion_le).trans ?_
    rw [Finset.mul_sum]
    refine (sum_le_sum (fun z _ => miss_decay z.1 z.2 (k := k) ht)).trans ?_
    rw [sum_const,nsmul_eq_mul,card_univ]
    simp
  rw [← hc, mul_assoc] at h
  exact (Nat.mul_le_mul_left 4 (card_le_card hb)).trans
    (Nat.le_of_mul_le_mul_left h Fintype.card_pos)

structure Setup (d M q T h R b : ℕ) : Prop where
  dimension : d < M*(q+1)
  blocks : M = 2*R^2 + b
  positive : 0 < R
  steps : 0 < T
  length : 2 ≤ h
  hit : 2^d * (M*(q+1)*(d+1)+2) ≤ T
  miss : 4 * (T^h * 2^M * (h^2)^b) ≤ (2^q)^b
  paths : 2^(M*(q+1)) * T^h * (2*(9*d)+1)^(5*h) < R^(5*h)

theorem square_pow (n : ℕ) (h : 4 ≤ n) : n^2 ≤ 2^n := by
  induction n, h using Nat.le_induction with
  | base => decide
  | succ n hn ih => rw [pow_succ 2 n]; nlinarith

theorem meet_size {k B : ℕ} (hk : 1 ≤ k) (hb : 1 ≤ B)
    (hd : 32768 * (d+1) * 2^d * k ≤ B) :
    2^d * (32*B^8*(640*k+1)*(d+1)+2) ≤ B^9 := by
  have hc : 0 < B^8 * (d+1) := by positivity
  have h₁ : 32*B^8*(640*k+1)*(d+1)+2 ≤ 32768 * (d+1) * k * B^8 := by
    nlinarith only [hc,Nat.mul_le_mul_right (B^8*(d+1)) hk]
  exact (Nat.mul_le_mul_left _ h₁).trans
    ((le_of_eq (by ring)).trans ((Nat.mul_le_mul_right (B^8) hd).trans (le_of_eq (by ring))))

theorem sep_size {B k : ℕ} (he : B = 2^k) (hb : 4194304 ≤ B)
    (hM : M = 32 * B^8) {b : ℕ} (ht : b = 30 * B^8) (hh : h = 64*M) :
    4 * ((B^9)^h * 2^M * (h^2)^b) ≤ (2^(640*k))^b := by
  have hb' : 2 ≤ B := by omega
  have h₁ : h^2 ≤ B^17 := by
    rw [hh,hM,show (64*(32*B^8))^2 = 4194304*B^16 by ring]
    exact (Nat.mul_le_mul_right _ hb).trans (le_of_eq (by ring))
  have h₂ : 2^(640*k) = B^640 := by rw [mul_comm 640 k,pow_mul,← he]
  calc
    _ ≤ B^2 * ((B^9)^h * B^M * (B^17)^b) :=
      Nat.mul_le_mul (by nlinarith)
        (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hb' _))
          (Nat.pow_le_pow_left h₁ _))
    _ ≤ _ := by
      rw [h₂, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add, ← pow_add]
      apply Nat.pow_le_pow_right (by omega)
      rw [hh,hM,ht]
      have : 0 < B^8 := by positivity
      omega

theorem path_size {B k : ℕ} (he : B = 2^k) (hb : 2 ≤ B)
    (hd : (2*(9*d)+1)^10 ≤ B) (hM : 0 < M) (hh : h = 64*M) :
    2^(M*(640*k+1)) * (B^9)^h * (2*(9*d)+1)^(5*h) < (B^4)^(5*h) := by
  have h₁ : 2^(640*k+1) ≤ B^641 := by
    rw [pow_succ,mul_comm 640 k,pow_mul,← he,pow_succ B 640]
    exact Nat.mul_le_mul_left _ hb
  have h₂ : (2*(9*d)+1)^(5*h) ≤ B^(32*M) := by
    rw [show 5*h = 10*(32*M) by rw [hh]; ring, pow_mul]
    exact Nat.pow_le_pow_left hd _
  rw [mul_comm M (640*k+1),pow_mul]
  calc
    _ ≤ (B^641)^M * (B^9)^h * B^(32*M) :=
      Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h₁ _)) h₂
    _ < _ := by
      rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
      exact Nat.pow_lt_pow_right (by omega) (by omega)

theorem setup (d : ℕ) : ∃ M q T h R b : ℕ, Setup d M q T h R b := by
  let k := 4194304 + (2*(9*d)+1)^10 + 32768*(d+1)*2^d
  let B := 2^k
  have hk : 4194304 ≤ k := by unfold k; omega
  have hk' : k ≤ B := Nat.lt_two_pow_self.le
  have hb : 4194304 ≤ B := hk.trans hk'
  have hd : (2*(9*d)+1)^10 ≤ B := le_trans (by unfold k; omega) hk'
  have hg : 32768*(d+1)*2^d * k ≤ B := by
    refine (Nat.mul_le_mul_right k (show 32768*(d+1)*2^d ≤ k by unfold k; omega)).trans ?_
    rw [← sq]
    exact square_pow k (by omega)
  let M := 32 * B^8
  have hM : 0 < M := by unfold M; positivity
  refine ⟨M,640*k,B^9,64*M,B^4,30*B^8,?_,?_,by positivity,by positivity,
    by omega,meet_size (by omega) (by omega) hg,sep_size rfl hb rfl rfl rfl,
    path_size rfl (by omega) hd hM rfl⟩
  · have hdk : d ≤ k := by
      have : d ≤ 2^d := Nat.lt_two_pow_self.le
      refine this.trans ?_
      exact le_trans (Nat.le_mul_of_pos_left _ (by positivity : 0 < 32768*(d+1)))
        (by unfold k; omega)
    exact lt_of_lt_of_le (by omega : d < 640*k+1) (Nat.le_mul_of_pos_left _ hM)
  · exact (by intro z; ring : ∀ z : ℕ, 32*z^8 = 2*(z^4)^2 + 30*z^8) B

theorem choose_table (hc : StepCount) {b : ℕ} (p : Setup d M q T h R b) :
    ∃ A : Table M q T, Meet d A ∧ Diverse A h R := by
  have h₁ := meet_count p.hit
  have h₂ : 4 * #{A : Table M q T | ¬ Diverse A h R} ≤ Fintype.card (Table M q T) := by
    refine Nat.le_of_mul_le_mul_right ?_ (by positivity : 0 < (2^q)^b)
    rw [Nat.mul_assoc, Nat.mul_comm (Fintype.card _)]
    exact (Nat.mul_le_mul_left 4 (hc (T := T) (h := h) p.blocks)).trans
      (by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ p.miss)
  by_contra! hbad
  have hu : Finset.univ ⊆
      Finset.univ.filter (fun A : Table M q T => ¬ Meet d A) ∪
      Finset.univ.filter (fun A : Table M q T => ¬ Diverse A h R) := by
    intro A _
    by_cases hx : Meet d A
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,hbad A hx⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,hx⟩)
  have hh := (card_le_card hu).trans (card_union_le _ _)
  rw [card_univ] at hh
  have hp : 0 < Fintype.card (Table M q T) := Fintype.card_pos
  omega

theorem choose_signs (hc : SignCount) {b : ℕ} (p : Setup d M q T h R b)
    (A : Table M q T) (ha : Diverse A h R) : ∃ σ, Clear A (9*d) h σ := by
  by_contra! hbad
  have hb := hc (9*d) A p.positive ha
  rw [filter_true_of_mem (fun σ _ => hbad σ),card_univ,mul_comm] at hb
  exact (Nat.mul_lt_mul_of_pos_right p.paths Fintype.card_pos).not_ge hb

theorem partition (hc : StepCount) (hs : SignCount) (hb : Bipartite) (d : ℕ) :
    ∃ (n : ℕ) (C : Fin 8 → Set (𝔽₂ n)), (⋃ i, C i) = Set.univ ∧
      Pairwise (Function.onFun Disjoint C) ∧
      ∀ i, ∀ S : AffineSubspace F (𝔽₂ n), (S : Set (𝔽₂ n)) ⊆ C i + C i →
        ¬ n ≤ Module.finrank F S.direction + d := by
  obtain ⟨M,q,T,h,R,b,p⟩ := setup d
  obtain ⟨A,ha,hd⟩ := choose_table hc p
  obtain ⟨σ,hσ⟩ := choose_signs hs p A hd
  obtain ⟨col,ho⟩ := colour hb p.positive p.steps p.length ha hd hσ
  exact impossible p.dimension ho
end Fibers

open Function in
theorem solution : ¬ (∃ (c : ℕ → ℕ), ∀ (n K : ℕ) (A : Fin K → Set (𝔽₂ n)),
      (⋃ i, A i) = Set.univ →
      Pairwise (Disjoint on A) →
      ∃ (i : Fin K) (S : AffineSubspace (ZMod 2) (𝔽₂ n)),
        (S : Set (𝔽₂ n)) ⊆ A i + A i ∧
        n ≤ Module.finrank (ZMod 2) S.direction + c K) := by
  rintro ⟨c,hc⟩
  obtain ⟨n,C,ha,hb,havoid⟩ := Fibers.partition stepCount signCount bicolor (c 8)
  obtain ⟨i,S,hs,hd⟩ := hc n 8 C ha hb
  exact havoid i S hs hd

end
end OpenProblemsAttempt
