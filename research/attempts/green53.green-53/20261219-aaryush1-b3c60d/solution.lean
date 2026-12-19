import FormalConjectures.GreensOpenProblems.«53»
/-!
# Five colours suffice for a counterexample to Green 53

The block-score and random-step method comes from @bdilouya,
https://github.com/lefttosolve2/open-math-agents/pull/297587, whose
construction uses 258 colours. See also the related work on the integer
Katznelson problem submitted by Ryan Alweiss, hexagon:2612.01885v1.
This builds on our eight-colour proof (Frontier attempt d57260).

Three scores suffice here. We sample each block suffix from shared data
bits. Short nonzero combinations of the step labels change many data
coordinates, so enough sampled suffixes distinguish all the distinct formal
prefix parities of any word. Each data bit influences few blocks. The smaller
domain reduces the cost of a union bound over starting points. The lifted
parity graph gives two central classes, each missing all steps.

Three independent leading bits per block allow different forbidden shifts
for the three outer classes. Class j misses the vector flipping all leading
bits except j, even after sparse edits. Just two comparisons and a central
test suffice to assign the three outer classes. See Fibers.outside for the
arithmetic and Fibers.partition for the resulting five-colour partition.
-/

namespace OpenProblemsAttempt
noncomputable section
open Classical Finset
open scoped Pointwise

abbrev F := ZMod 2
abbrev V (n : ℕ) := Fin n → F
abbrev Block (q : ℕ) := V 3 × V q
abbrev Space (M q : ℕ) := Fin M → Block q
abbrev Table (M q T : ℕ) := Fin M → Fin T → Block q
abbrev Signs (M q : ℕ) := Fin 3 → Fin M → V q → F
abbrev Dom (M N : ℕ) := (Fin M → V 3) × V N
abbrev Raw (M N T : ℕ) := Fin T → Dom M N
abbrev Data (M N q : ℕ) := Fin M → Fin q → Fin N

variable {d M N q T h R : ℕ}

def sparse (A : Raw M N T) (h : ℕ) : Prop :=
  ∀ s : V T, s ≠ 0 → #{t | s t ≠ 0} ≤ 2*h →
    N ≤ 4 * #{i | (∑ t, s t • (A t).2 : V N) i ≠ 0}

def sample (r : Data M N q) : Dom M N →ₗ[F] Space M q where
  toFun x b := (x.1 b, fun i => x.2 (r b i))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def given (A : Raw M N T) (r : Data M N q) : Table M q T := fun b t => sample r (A t) b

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

def hits (σ : Signs M q) (x : Space M q) (j : Fin 3) : ℕ :=
  #{b | σ j b (x b).2 = (x b).1 j}

def Middle (d : ℕ) (σ : Signs M q) (x : Space M q) : Prop :=
  ∀ j, 2 * hits σ x j ≤ M + d ∧ M ≤ 2 * hits σ x j + d

def Restricted (r : Data M N q) (d : ℕ) (σ : Signs M q) (x : Space M q) : Prop :=
  x ∈ Set.range (sample r) ∧ Middle d σ x

def Clear (A : Table M q T) (h : ℕ) (P : Space M q → Prop) : Prop :=
  ∀ (x : Space M q) (w : Fin h → Fin T),
    (∀ i, P (x + shift A (pref w i))) → ¬ Function.Injective (pref w)

def SignCount : Prop :=
  ∀ {M N q T h R : ℕ} (d : ℕ) (A : Table M q T) (r : Data M N q),
    0 < R → 0 < h → Diverse A h R →
    #{σ : Signs M q | ¬ Clear A h (Restricted r d σ)} * R^(3*h) ≤
      2^(3*M+N) * T^h * (2*d+1)^(3*h) * Fintype.card (Signs M q)

def Bipartite : Prop :=
  ∀ {M q T h R : ℕ} (A : Table M q T) (P : Space M q → Prop),
    0 < R → 0 < T → 2 ≤ h → Diverse A h R → Clear A h P →
    ∃ col : Space M q → F,
      ∀ x y, P x → P y → ∀ t : Fin T, x + y = step A t → col x ≠ col y

namespace LiftSigns

variable {A : Table M q T} {U : Space M q → Prop}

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
def liftGraph (A : Table M q T) (U : Space M q → Prop) (x : Space M q) :
    SimpleGraph (V T) where
  Adj p r := U (x + shift A p) ∧ U (x + shift A r) ∧
    ∃ t, r = p + mark t
  symm := ⟨by
    rintro p r ⟨hp,hr,t,rfl⟩
    exact ⟨hr,hp,t,by rw [add_assoc,twice,add_zero]⟩⟩
  loopless := ⟨by
    rintro p ⟨_,_,t,he⟩
    exact mark_ne t (add_left_cancel (he.symm.trans (add_zero p).symm))⟩

theorem trace_word {x : Space M q} {p r : V T} (ht : 0 < T)
    (P : (liftGraph A U x).Walk p r) (h : ℕ) :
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
    (hc : Clear A h U) {x : Space M q} {p r : V T}
    (hp : (liftGraph A U x).Reachable p r) (he : shift A p = shift A r) :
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

theorem move_reachable (hx : U x) (hy : U y)
    (he : x+y = step A t) {p : V T} (hp : (liftGraph A U y).Reachable 0 p) :
    (liftGraph A U x).Reachable 0 (mark t+p) := by
  let f : (liftGraph A U y) →g (liftGraph A U x) :=
    ⟨fun r => mark t + r, by
      rintro u v ⟨hu,hv,i,rfl⟩
      exact ⟨by rw [move_image he]; exact hu, by rw [move_image he]; exact hv,
        i, (add_assoc _ _ _).symm⟩⟩
  have hm : (liftGraph A U x).Adj 0 (mark t + 0) := by
    refine ⟨by simpa only [shift_zero,add_zero] using hx, ?_, t, by rw [zero_add,add_zero]⟩
    rw [move_image he,shift_zero,add_zero]
    exact hy
  exact hm.reachable.trans (hp.map f)

/-- The images of the formal vectors reachable from zero. -/
def images (A : Table M q T) (U : Space M q → Prop) (x : Space M q) : Set (Space M q) :=
  {z | ∃ p, (liftGraph A U x).Reachable 0 p ∧ x + shift A p = z}

theorem images_le (hx : U x) (hy : U y) (he : x+y = step A t) :
    images A U y ⊆ images A U x := by
  rintro _ ⟨p,hp,rfl⟩
  exact ⟨_,move_reachable hx hy he hp,move_image he p⟩

def root (S : Set (Space M q)) : Space M q := if hs : S.Nonempty then hs.choose else 0

theorem root_reachable (A : Table M q T) (U : Space M q → Prop) (x : Space M q) :
    ∃ p, (liftGraph A U x).Reachable 0 p ∧ x + shift A p = root (images A U x) := by
  have h : (images A U x).Nonempty :=
    ⟨_,0,SimpleGraph.Reachable.rfl,rfl⟩
  rw [root,dif_pos h]
  exact h.choose_spec

end LiftSigns

open LiftSigns in
theorem bicolor : Bipartite := by
  intro M q T h R A U hr ht _ hd hc
  choose p hp he using root_reachable A U
  refine ⟨fun x => ∑ i, p x i, ?_⟩
  intro x y hx hy t ht'
  have hi : images A U x = images A U y :=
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

abbrev Item (h : ℕ) := Fin 3 × Fin h

def toggle (σ : Signs M q) (x : Space M q) (j : Fin 3) (U : Finset (Fin M)) : Signs M q :=
  fun k b y => if j = k ∧ b ∈ U ∧ y = (x b).2 then σ k b y + 1 else σ k b y

theorem undo (σ : Signs M q) (x : Space M q) (j : Fin 3) (U : Finset (Fin M)) :
    toggle (toggle σ x j U) x j U = σ := by
  funext k b y
  unfold toggle
  split_ifs
  · exact (by decide : ∀ a : F, a+1+1 = a) _
  · rfl

def centred (d : ℕ) (σ : Signs M q) (x : Space M q) (j : Fin 3) : Prop :=
  2 * hits σ x j ≤ M + d ∧ M ≤ 2 * hits σ x j + d

def picked (x : Space M q) (j : Fin 3) (σ : Signs M q) (K : Finset (Fin M)) :=
  K.filter fun b => σ j b (x b).2 = (x b).1 j

theorem toggle_inj (σ : Signs M q) (x : Space M q) (j : Fin 3) (K : Finset (Fin M))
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

theorem toggle_hits (σ : Signs M q) (x : Space M q) (j : Fin 3) {K U : Finset (Fin M)}
    (hu : U ⊆ K) :
    hits (toggle σ x j U) x j =
      #(picked x j (toggle σ x j U) K) + #(picked x j σ (univ \ K)) := by
  let s := univ.filter fun b => toggle σ x j U j b (x b).2 = (x b).1 j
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

def options (σ : Signs M q) (x : Space M q) (j : Fin 3) (K : Finset (Fin M)) (d : ℕ) :=
  K.powerset.filter fun U => centred d (toggle σ x j U) x j

theorem few (σ : Signs M q) (x : Space M q) (j : Fin 3) {K : Finset (Fin M)}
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
    #(bad A d z) * R^(3*h) ≤ (2*d+1)^(3*h) * Fintype.card (Signs M q) := by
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
    rw [show #(univ : Finset (Item h)) = 3*h by simp [Item]] at hh
    exact (Nat.mul_le_mul_right _ (card_le_card hs)).trans hh
  · simp [bad,he]

end ScoreCount

open ScoreCount in
theorem signCount : SignCount := by
  intro M N q T h R d A r _ hh ha
  let Z := Dom M N × (Fin h → Fin T)
  let W (z : Z) := bad A d (sample r z.1, z.2)
  have hsub : (univ.filter fun σ : Signs M q => ¬ Clear A h (Restricted r d σ)) ⊆
      (univ : Finset Z).biUnion W := by
    intro σ hs
    have ht := (mem_filter.mp hs).2
    unfold Clear at ht
    push Not at ht
    obtain ⟨x,w,hx,hw⟩ := ht
    have hx' := (hx ⟨0,hh⟩).1
    rw [LiftSigns.pref_zero, LiftSigns.shift_zero, add_zero] at hx'
    obtain ⟨y,rfl⟩ := hx'
    exact mem_biUnion.mpr ⟨(y,w),mem_univ _,mem_filter.mpr ⟨mem_univ _,hw,fun i => (hx i).2⟩⟩
  have hc : #(univ : Finset Z) = 2^(3*M+N) * T^h := by
    simp only [Z,Dom,V,F,card_univ,Fintype.card_prod,Fintype.card_fun,
      Fintype.card_fin,ZMod.card,pow_add,pow_mul]
  refine (Nat.mul_le_mul_right _ ((card_le_card hsub).trans card_biUnion_le)).trans ?_
  rw [Finset.sum_mul]
  refine (sum_le_sum (s := (univ : Finset Z)) (fun z _ =>
    fixed ha d (sample r z.1,z.2))).trans ?_
  rw [sum_const,smul_eq_mul,hc,mul_assoc _ ((2*d+1)^(3*h))]
theorem pow_add_bound {u k : ℕ} (hu : 0 < u) : (u+1)^(u*k) ≤ 4^k*u^(u*k) := by
  have hu' : (u : ℝ) ≠ 0 := by positivity
  have h : ((u : ℝ)+1)^u ≤ 4*(u : ℝ)^u := by
    calc
      _ = ((1 + (u : ℝ)⁻¹) * u)^u := by rw [add_mul, one_mul, inv_mul_cancel₀ hu']
      _ ≤ 4 * (u : ℝ)^u := by
        rw [mul_pow]
        gcongr
        exact Real.one_add_inv_pow_le_exp.trans (by linarith [Real.exp_one_lt_d9])
  have h' : (u+1)^u ≤ 4*u^u := by exact_mod_cast h
  rw [pow_mul, pow_mul, ← mul_pow]
  exact Nat.pow_le_pow_left h' _

theorem moment_product {ι β : Type} [Fintype ι] [DecidableEq ι] [Fintype β]
    (w : β → ℕ) : (∑ f : ι → β, ∏ i, w (f i)) = (∑ b, w b)^Fintype.card ι := by
  rw [← Fintype.prod_sum (κ := fun _ : ι => β) (fun _ => w)]
  simp

theorem moment_bound {M q N : ℕ} (hm : M ≤ N) (hn : 0 < N) :
    (N+1)^(q*M) ≤ 4^q * N^(q*M) := by
  have hmn := Nat.mul_le_mul_left q hm
  apply Nat.le_of_mul_le_mul_right (c := N^(q*N-q*M)) _ (by positivity)
  calc
    _ ≤ (N+1)^(q*M) * (N+1)^(q*N-q*M) := by gcongr; omega
    _ = (N+1)^(N*q) := by rw [← pow_add, Nat.add_sub_of_le hmn, Nat.mul_comm q N]
    _ ≤ 4^q * N^(N*q) := pow_add_bound hn
    _ = _ := by rw [mul_assoc, ← pow_add, Nat.add_sub_of_le hmn, Nat.mul_comm q N]

/-- Overloaded coordinates are rare, by the product moment for their occurrence counts. -/
theorem occupancy {M q N : ℕ} (hm : M ≤ N) (hn : 0 < N) :
    #{r : Fin M → Fin q → Fin N | ¬ ∀ a : Fin N, #{b | ∃ i, r b i = a} ≤ 4*q} *
      4^q ≤ N * Fintype.card (Fin M → Fin q → Fin N) := by
  let w (a x : Fin N) : ℕ := 1 + if x = a then 1 else 0
  let v (a : Fin N) (y : Fin q → Fin N) := ∏ i, w a (y i)
  let weight (a : Fin N) (r : Fin M → Fin q → Fin N) := ∏ b, v a (r b)
  have hsum (a : Fin N) : (∑ r, weight a r) = (N+1)^(q*M) := by
    have hw : (∑ x, w a x) = N+1 := by simp [w, sum_add_distrib]
    unfold weight
    rw [moment_product (v a)]
    unfold v
    rw [moment_product (w a), hw, Fintype.card_fin, Fintype.card_fin, pow_mul]
  have hlower (a : Fin N) (r : Fin M → Fin q → Fin N) :
      2 ^ #{b | ∃ i, r b i = a} ≤ weight a r := by
    have hw : ∀ x, 1 ≤ w a x := by intro x; exact Nat.le_add_right _ _
    rw [← prod_const, prod_filter]
    apply prod_le_prod'
    intro b _
    split_ifs with h
    · obtain ⟨i, hi⟩ := h
      calc
        2 = w a (r b i) := by simp [w, hi]
        _ ≤ v a (r b) := single_le_prod' (fun j _ => hw (r b j)) (mem_univ i)
    · exact one_le_prod' (fun j _ => hw (r b j))
  let bad : Finset (Fin M → Fin q → Fin N) := {r : Fin M → Fin q → Fin N | ¬ ∀ a : Fin N, #{b | ∃ i, r b i = a} ≤ 4*q}
  apply Nat.le_of_mul_le_mul_right (c := 4^q) _ (by positivity)
  calc
    #bad * 4^q * 4^q = ∑ _r ∈ bad, (2:ℕ)^(4*q) := by
      rw [sum_const, smul_eq_mul, mul_assoc, ← mul_pow, pow_mul]; norm_num
    _ ≤ ∑ r ∈ bad, ∑ a, weight a r := by
      apply sum_le_sum
      intro r hr
      obtain ⟨a, ha⟩ := not_forall.mp (mem_filter.mp hr).2
      exact (Nat.pow_le_pow_right (by decide : 0 < 2) (le_of_not_ge ha)).trans
        ((hlower a r).trans (single_le_sum (f := fun a => weight a r) (by intros; omega)
          (mem_univ a)))
    _ ≤ ∑ r, ∑ a, weight a r := sum_le_sum_of_subset (subset_univ _)
    _ = N * (N+1)^(q*M) := by rw [sum_comm]; simp [hsum]
    _ ≤ N * (4^q * N^(q*M)) := Nat.mul_le_mul_left _ (moment_bound hm hn)
    _ = _ := by simp only [Fintype.card_fun, Fintype.card_fin, pow_mul]; ring

theorem sparse_param {u M : ℕ} (hu : 0 < u) (hm : 0 < M) :
    4 * (u^(2*M) * (u+1)^(u*(u*M)) * 3^(64*u*M)) ≤
      u^(u*(u*M)) * 2^(64*u*M + 3*(16*u*M)) := by
  have h0 : 4 ≤ 4^(u*M) := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < 4) (show 1 ≤ u*M by exact Nat.mul_pos hu hm)
  have h1 : u^(2*M) ≤ 4^(u*M) := by
    calc
      _ ≤ (2^u)^(2*M) := Nat.pow_le_pow_left (le_of_lt (Nat.lt_two_pow_self)) _
      _ = 4^(u*M) := by rw [← pow_mul, show 4 = 2^2 by decide, ← pow_mul]; ring
  have h3 : 3^(64*u*M) ≤ (3^64)^(u*M) := by rw [pow_mul 3 (64*u), pow_mul, pow_mul]
  calc
    _ ≤ 4^(u*M) * (4^(u*M) * (4^(u*M)*u^(u*(u*M))) * (3^64)^(u*M)) := by
      exact Nat.mul_le_mul h0 (Nat.mul_le_mul (Nat.mul_le_mul h1 (pow_add_bound hu)) h3)
    _ = u^(u*(u*M)) * (4*4*4*3^64)^(u*M) := by simp only [mul_pow]; ring
    _ ≤ u^(u*(u*M)) * (2^112)^(u*M) :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _)
    _ = _ := by rw [← pow_mul, show 112*(u*M) = 64*u*M + 3*(16*u*M) by ring]

namespace BinaryWeight

/-- Give a binary vector weight u for every zero digit. -/
theorem moment (n u : ℕ) :
    ∑ s : V n, u ^ #{t | s t = 0} = (u+1)^n := by
  have hsum : ∑ j : F, (if j = 0 then u else 1) = u+1 := by
    have hz : (univ : Finset F) = {0,1} := by decide
    simp [hz]
  calc
    _ = ∑ s : V n, ∏ i, (if s i = 0 then u else 1) := by
      apply sum_congr rfl
      intro s _
      simp [prod_ite]
    _ = ∏ _ : Fin n, ∑ j : F, (if j = 0 then u else 1) :=
      (Fintype.prod_sum (fun (_ : Fin n) (j : F) => if j = 0 then u else 1)).symm
    _ = (u+1)^n := by simp [hsum]

theorem bound {n u a b : ℕ} {U : Finset (V n)}
    (hw : ∀ s ∈ U, a ≤ b * u ^ #{t | s t = 0}) :
    #U * a ≤ b * (u+1)^n := by
  rw [← moment n u, mul_sum]
  have hf : (∑ _s ∈ U, a) = #U * a := by simp
  rw [← hf]
  exact (sum_le_sum hw).trans (sum_le_sum_of_subset (subset_univ _))

def labels (T h : ℕ) : Finset (V T) :=
  univ.filter fun s => s ≠ 0 ∧ #{t | s t ≠ 0} ≤ 2*h

theorem labels_count (T h : ℕ) {u : ℕ} (hu : 0 < u) :
    #(labels T h) * u^T ≤ u^(2*h) * (u+1)^T := by
  apply bound
  intro s hs
  rw [← pow_add]
  apply Nat.pow_le_pow_right hu
  have hs' := (mem_filter.mp hs).2.2
  simp only [Ne] at hs'
  have hx := card_filter_add_card_filter_not (s := univ) (fun i => s i = 0)
  rw [card_univ, Fintype.card_fin] at hx
  omega

def light (N : ℕ) : Finset (V N) :=
  univ.filter fun s => 4 * #{i | s i ≠ 0} < N

theorem light_count {l : ℕ} (hl : N = 4*l) :
    #(light N) * 2^(3*l) ≤ 3^N := by
  have hw : ∀ z ∈ light N, 2^(3*l) ≤ 1 * 2 ^ #{i | z i = 0} := by
    intro z hz
    rw [one_mul]
    apply Nat.pow_le_pow_right (by decide : 0 < 2)
    have hz' := (mem_filter.mp hz).2
    simp only [Ne] at hz'
    have hx := card_filter_add_card_filter_not (s := univ) (fun i => z i = 0)
    rw [card_univ, Fintype.card_fin] at hx
    omega
  simpa using bound hw

def obs (A : Raw M N T) (s : V T) : V N :=
  ∑ t, s t • (A t).2

def bump (t : Fin T) (z : V N) : Raw M N T :=
  fun i => (0, if i = t then z else 0)

theorem bump_obs (A : Raw M N T) (s : V T) (t : Fin T) (z : V N) :
    obs (A + bump t z) s = obs A s + s t • z := by
  simp [obs, bump, smul_add, smul_ite, sum_add_distrib]

def bad (M N : ℕ) (s : V T) : Finset (Raw M N T) :=
  univ.filter fun A => obs A s ∈ light N

/-- Adding an arbitrary data vector to one selected step is reversible
    once the original observation has been recorded. -/
theorem fixed_count {l : ℕ} (hl : N = 4*l) (s : V T) (hs : s ≠ 0) :
    #(bad M N s) * 2^(N + 3*l) ≤ Fintype.card (Raw M N T) * 3^N := by
  obtain ⟨t, ht⟩ := Function.ne_iff.mp hs
  change s t ≠ 0 at ht
  let f (p : Raw M N T × V N) := (p.1 + bump t p.2, obs p.1 s)
  have hi : Set.InjOn f ↑(bad M N s ×ˢ (univ : Finset (V N))) := by
    rintro ⟨A,z⟩ _ ⟨B,w⟩ _ e
    have e₁ : A + bump t z = B + bump t w := congrArg Prod.fst e
    have e₂ : obs A s = obs B s := congrArg Prod.snd e
    have e₃ := congrArg (fun D => obs D s) e₁
    rw [bump_obs, bump_obs, e₂, add_right_inj] at e₃
    have ew : z = w := (smul_right_inj ht).mp e₃
    subst w
    exact Prod.ext (add_right_cancel e₁) rfl
  have hf := card_le_card_of_injOn (t := univ ×ˢ light N) f
    (fun _ hx => mem_product.mpr ⟨mem_univ _, (mem_filter.mp (mem_product.mp hx).1).2⟩) hi
  rw [card_product, card_product, card_univ, card_univ] at hf
  have hv : Fintype.card (V N) = 2^N := by simp [V, F, ZMod.card]
  rw [hv] at hf
  rw [pow_add, ← mul_assoc]
  exact (Nat.mul_le_mul_right _ hf).trans
    (by rw [mul_assoc]; exact Nat.mul_le_mul_left _ (light_count hl))

end BinaryWeight

open BinaryWeight in
theorem sparse_count {M N T h u l : ℕ} (hl : N = 4*l) (hu : 0 < u) :
    #{A : Raw M N T | ¬ sparse A h} * u^T * 2^(N + 3*l) ≤
      u^(2*h) * (u+1)^T * 3^N * Fintype.card (Raw M N T) := by
  have hu' : univ.filter (fun A : Raw M N T => ¬ sparse A h) ⊆
      (labels T h).biUnion (bad M N) := by
    intro A hA
    have hn := (mem_filter.mp hA).2
    unfold sparse at hn
    push Not at hn
    obtain ⟨s, hs, hw, hz⟩ := hn
    exact mem_biUnion.mpr ⟨s, mem_filter.mpr ⟨mem_univ _,hs,hw⟩,
      mem_filter.mpr ⟨mem_univ _, mem_filter.mpr ⟨mem_univ _,hz⟩⟩⟩
  have hb : #((labels T h).biUnion (bad M N)) * 2^(N + 3*l) ≤
      #(labels T h) * (Fintype.card (Raw M N T) * 3^N) := by
    refine (Nat.mul_le_mul_right _ card_biUnion_le).trans ?_
    rw [sum_mul]
    exact (sum_le_sum (fun s hs => fixed_count hl s (mem_filter.mp hs).2.1)).trans (by simp)
  rw [mul_right_comm]
  refine (Nat.mul_le_mul_right _ ((Nat.mul_le_mul_right _ (card_le_card hu')).trans hb)).trans ?_
  rw [mul_right_comm]
  refine (Nat.mul_le_mul_right _ (labels_count _ _ hu)).trans ?_
  rw [mul_comm (Fintype.card (Raw M N T)), mul_assoc _ (3^N)]

namespace SampleBounds

abbrev Row (N q : ℕ) := Fin q → Fin N

def output (A : Raw M N T) (s : V T) : V N := ∑ t, s t • (A t).2

theorem output_sub (A : Raw M N T) (s u : V T) :
    output A (s-u) = output A s - output A u := by
  simp only [output,Pi.sub_apply,sub_smul,sum_sub_distrib]

theorem observe_shift (A : Raw M N T) (r : Data M N q) (s : V T) (i : Fin M) :
    (shift (given A r) s i).2 = fun j => output A s (r i j) := by
  ext j
  simp only [shift, Finset.sum_apply, Prod.snd_sum, Pi.smul_apply, step, Prod.smul_snd,
    given, output]
  rfl

/-- A formal difference uses labels from the original word. -/
theorem pref_support (w : Fin h → Fin T) (i j : Fin h) :
    #{t | (pref w i - pref w j) t ≠ 0} ≤ 2*h := by
  have sub : univ.filter (fun t => (pref w i - pref w j) t ≠ 0) ⊆ univ.image w := by
    intro t ht
    by_contra hn
    have h0 (k : Fin h) : pref w k t = 0 := by
      rw [pref, Finset.sum_apply]
      refine sum_eq_zero fun l _ => ?_
      have hne : t ≠ w l := fun e => hn (mem_image.mpr ⟨l,mem_univ _,e.symm⟩)
      exact Pi.single_eq_of_ne hne _
    exact (mem_filter.mp ht).2 (by rw [Pi.sub_apply,h0,h0,sub_self])
  have hle := (card_le_card sub).trans card_image_le
  rw [card_univ,Fintype.card_fin] at hle
  omega

def collide (A : Raw M N T) (s u : V T) (q : ℕ) : Finset (Row N q) :=
  univ.filter fun r => s ≠ u ∧ (fun j => output A s (r j)) = (fun j => output A u (r j))

/-- A collision requires each of the q samples to land in the zero set. -/
theorem collisions (A : Raw M N T) (ha : sparse A h) (w : Fin h → Fin T)
    (i j : Fin h) (q : ℕ) :
    #(collide A (pref w i) (pref w j) q) * 4^q ≤ 3^q * Fintype.card (Row N q) := by
  by_cases he : pref w i = pref w j
  · simp [collide,he]
  let Z := univ.filter (fun t => output A (pref w i - pref w j) t = 0)
  have hz : #Z * 4 ≤ 3*N := by
    have h1 := ha _ (sub_ne_zero.mpr he) (pref_support w i j)
    have h2 := card_filter_add_card_filter_not (s := univ)
      (fun t => output A (pref w i - pref w j) t = 0)
    rw [card_univ,Fintype.card_fin] at h2
    unfold Z output
    unfold output at h2
    simp only [ne_eq] at h1
    omega
  have sub : collide A (pref w i) (pref w j) q ⊆
      Fintype.piFinset (fun _ : Fin q => Z) := by
    intro r hr
    have heq := (mem_filter.mp hr).2.2
    refine Fintype.mem_piFinset.mpr fun l => mem_filter.mpr ⟨mem_univ _,?_⟩
    rw [output_sub,Pi.sub_apply,sub_eq_zero]
    exact congrFun heq l
  refine (Nat.mul_le_mul_right _ (card_le_card sub)).trans ?_
  rw [Fintype.card_piFinset,prod_const,card_univ,Fintype.card_fin,
    Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,← mul_pow,← mul_pow]
  exact Nat.pow_le_pow_left hz q
theorem union_bound {α β : Type} [DecidableEq β] {I : Finset α} {U : α → Finset β}
    {a b : ℕ} (h : ∀ i ∈ I, #(U i) * a ≤ b) :
    #(I.biUnion U) * a ≤ #I * b := by
  refine (Nat.mul_le_mul_right _ card_biUnion_le).trans ?_
  rw [sum_mul]
  exact (sum_le_sum h).trans (by simp)

def bad (A : Raw M N T) (w : Fin h → Fin T) (q : ℕ) : Finset (Row N q) :=
  univ.biUnion fun p : Fin h × Fin h => collide A (pref w p.1) (pref w p.2) q

theorem bad_count (A : Raw M N T) (ha : sparse A h) (w : Fin h → Fin T) (q : ℕ) :
    #(bad A w q) * 4^q ≤ (h^2 * 3^q) * Fintype.card (Row N q) := by
  unfold bad
  refine (union_bound (a := 4^q) (b := 3^q * Fintype.card (Row N q))
      (fun p _ => collisions A ha w p.1 p.2 q)).trans ?_
  simp [sq,mul_assoc]

def across (A : Raw M N T) (w : Fin h → Fin T) (q : ℕ) (I : Finset (Fin M)) :
    Finset (Data M N q) :=
  Fintype.piFinset fun i => if i ∈ I then bad A w q else univ

theorem across_count (A : Raw M N T) (ha : sparse A h) (w : Fin h → Fin T) (q : ℕ) {b : ℕ}
    {I : Finset (Fin M)} (hi : #I = b) :
    #(across A w q I) * (4^q)^b ≤ (h^2 * 3^q)^b * Fintype.card (Data M N q) := by
  let L := Fintype.card (Row N q)
  have ht : Fintype.card (Data M N q) = L^M := by rw [Fintype.card_fun,Fintype.card_fin]
  have hc : #(across A w q I) = #(bad A w q)^b * L^(M-b) := by
    rw [across,Fintype.card_piFinset]
    simp only [apply_ite Finset.card,card_univ,prod_ite,prod_const]
    have he : (univ.filter (fun i => i ∈ I)) = I := by ext; simp
    have he' : (univ.filter (fun i => i ∉ I)) = Iᶜ := by ext; simp
    rw [he,he',card_compl,Fintype.card_fin,hi]
  have hb : b ≤ M := by simpa [hi] using card_le_univ I
  rw [hc,ht,mul_right_comm,← mul_pow]
  exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (bad_count A ha w q) b)).trans
    (by rw [mul_pow, mul_assoc, ← pow_add, Nat.add_sub_of_le hb])

def failures (A : Raw M N T) (q b : ℕ) (w : Fin h → Fin T) : Finset (Data M N q) :=
  (univ.powersetCard b).biUnion (across A w q)

theorem failures_count (A : Raw M N T) (ha : sparse A h) (q b : ℕ) (w : Fin h → Fin T) :
    #(failures A q b w) * (4^q)^b ≤
      2^M * ((h^2 * 3^q)^b * Fintype.card (Data M N q)) := by
  unfold failures
  refine (union_bound (fun i hi => across_count A ha w q (mem_powersetCard.mp hi).2)).trans ?_
  exact Nat.mul_le_mul_right _ ((card_le_univ _).trans (by simp [Fintype.card_finset]))

theorem failure_witness {b : ℕ} (hm : M = 2 * R^2 + b) (A : Raw M N T) (r : Data M N q)
    (ha : ¬ Diverse (given A r) h R) : r ∈ univ.biUnion (failures A q b (h := h)) := by
  unfold Diverse at ha
  push Not at ha
  obtain ⟨w,hw⟩ := ha
  have hc := card_filter_add_card_filter_not (s := univ) (fun i => Separate (given A r) w i)
  rw [card_univ,Fintype.card_fin] at hc
  obtain ⟨I,hI,hb⟩ := exists_subset_card_eq
    (s := univ.filter fun i => ¬ Separate (given A r) w i) (show b ≤ _ by omega)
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

end SampleBounds

open SampleBounds in
theorem sample_count {M N q T h R b : ℕ} (A : Raw M N T) (ha : sparse A h)
    (hm : M = 2 * R^2 + b) :
    #{r : Data M N q | ¬ Diverse (given A r) h R} * (4^q)^b ≤
      T^h * 2^M * (h^2 * 3^q)^b * Fintype.card (Data M N q) := by
  have hu : univ.filter (fun r : Data M N q => ¬ Diverse (given A r) h R) ⊆
      univ.biUnion (failures A q b (h := h)) :=
    fun r hr => failure_witness hm A r (mem_filter.mp hr).2
  refine (Nat.mul_le_mul_right _ (card_le_card hu)).trans ?_
  refine (union_bound (fun w _ => failures_count A ha q b w)).trans ?_
  simp [mul_assoc]

namespace Fibers

abbrev Lin (M N d : ℕ) := Dom M N →ₗ[F] V d

def Meet (d : ℕ) (A : Raw M N T) : Prop :=
  ∀ (f : Lin M N d) (x : Dom M N), ∃ t, f (A t) = f x

def Flip (d : ℕ) (mask : V 3) (z : Space M q) : Prop :=
  #{i | z i ≠ (mask,0)} ≤ d

abbrev Shade := Fin 3 ⊕ F

def Omit (d : ℕ) (col : Dom M N → Shade) : Prop :=
  ∀ (c : Shade) (f : Lin M N d) (x : Dom M N), ∃ z, f z = f x ∧
    ∀ u v, col u = c → col v = c → u+v ≠ z

theorem dim (M N : ℕ) : Module.finrank F (Dom M N) = 3*M + N := by
  simp [Dom,V, Module.finrank_prod, Module.finrank_pi_fintype, Nat.mul_comm]

/-- Correcting a linear constraint needs at most d edited input coordinates.
    Each coordinate influences at most 4q output blocks. -/
theorem correction (mask : V 3) (f : Lin M N d) (x : Dom M N) (r : Data M N q) (hq : 0 < q)
    (ho : ∀ a : Fin N, #{b | ∃ i, r b i = a} ≤ 4*q) :
    ∃ z, f z = f x ∧ Flip (d*(4*q)) mask (sample r z) := by
  let u : Dom M N := (fun _ => mask, 0)
  let y := x - u
  let g : Fin M ⊕ Fin N → Dom M N :=
    Sum.elim (fun i => (Pi.single i (y.1 i), 0)) (fun i => (0, Pi.single i (y.2 i)))
  have hg : (∑ i, g i) = y := by
    apply Prod.ext <;>
      simp [Fintype.sum_sum_type, g, Prod.fst_sum, Prod.snd_sum, Finset.univ_sum_single]
  let affected (a : Fin M ⊕ Fin N) := univ.filter fun b => sample r (g a) b ≠ 0
  have hsmall (a : Fin M ⊕ Fin N) : #(affected a) ≤ 4*q := by
    cases a with
    | inl i =>
      refine (card_le_card (t := {i}) ?_).trans (by rw [card_singleton]; omega)
      intro b hb
      by_contra hn
      have he : b ≠ i := by simpa using hn
      apply (mem_filter.mp hb).2
      exact Prod.ext (Pi.single_eq_of_ne he _) rfl
    | inr j =>
      refine (card_le_card ?_).trans (ho j)
      intro b hb
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      by_contra hn
      apply (mem_filter.mp hb).2
      exact Prod.ext rfl (funext (fun i => Pi.single_eq_of_ne
        (show r b i ≠ j from fun e => hn ⟨i,e⟩) _))
  let v : Fin M ⊕ Fin N → V d := f ∘ g
  have hv : f y ∈ Submodule.span F (Set.range v) := by
    apply (Submodule.mem_span_range_iff_exists_fun F).mpr
    refine ⟨fun _ => 1, ?_⟩
    simp only [one_smul, v, Function.comp_apply, ← map_sum, hg]
  obtain ⟨ι, a, ha, hs, hi⟩ := exists_linearIndependent' F v
  let _ : Fintype ι := Fintype.ofInjective a ha
  rw [← hs] at hv
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp hv
  let w := ∑ j, c j • g (a j)
  have hw : f w = f y := by simp only [w, map_sum, map_smul]; exact hc
  refine ⟨w+u, by rw [map_add, hw]; simp [y], ?_⟩
  have hd : Fintype.card ι ≤ d := by
    simpa [V, Module.finrank_pi] using hi.fintype_card_le_finrank
  refine le_trans (card_le_card (t := univ.biUnion (fun j => affected (a j))) ?_) ?_
  · intro i hi
    by_contra hn
    have hv' (j : ι) : sample r (g (a j)) i = 0 := by
      by_contra ne
      exact hn (mem_biUnion.mpr ⟨j, mem_univ _, mem_filter.mpr ⟨mem_univ _, ne⟩⟩)
    have hw' : sample r w i = 0 := by
      simp [w, map_sum, map_smul, Finset.sum_apply, hv']
    apply (mem_filter.mp hi).2
    rw [map_add, Pi.add_apply, hw', zero_add]
    rfl
  · refine card_biUnion_le.trans ?_
    exact (sum_le_sum (fun j _ => hsmall (a j))).trans
      (by simpa using Nat.mul_le_mul_right (4*q) hd)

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

theorem impossible {col : Dom M N → Shade} (hd : d < 3*M + N)
    (ho : Omit d col) :
    ∃ (n : ℕ) (C : Fin 5 → Set (𝔽₂ n)), (⋃ i, C i) = Set.univ ∧
      Pairwise (Function.onFun Disjoint C) ∧
      ∀ i, ∀ S : AffineSubspace F (𝔽₂ n), (S : Set (𝔽₂ n)) ⊆ C i + C i →
        ¬ n ≤ Module.finrank F S.direction + d := by
  let n := 3*M + N
  let e : Dom M N ≃ₗ[F] V n :=
    LinearEquiv.ofFinrankEq _ _ (by rw [dim,Module.finrank_pi,Fintype.card_fin])
  let a : Fin 5 ≃ Shade := (Fintype.equivFinOfCardEq (by simp [Shade,F,ZMod.card])).symm
  let C (i : Fin 5) := {x : V n | col (e.symm x) = a i}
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

theorem large_fibre (f : Lin M N d) (x : Dom M N) :
    Fintype.card (Dom M N) ≤ 2^d * #{y : Dom M N | f y = f x} := by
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

theorem row_count (M N T : ℕ) :
    Fintype.card (Raw M N T) = Fintype.card (Dom M N)^T := by
  simp [Raw]

theorem miss_count (f : Lin M N d) (x : Dom M N) :
    #{A : Raw M N T | ∀ t, f (A t) ≠ f x} ≤
      #{y : Dom M N | f y ≠ f x}^T := by
  let X := Finset.univ.filter (fun A : Raw M N T => ∀ t, f (A t) ≠ f x)
  let Y := Finset.univ.filter fun y => f y ≠ f x
  let g : X → Fin T → Y := fun A t =>
    ⟨A.1 t, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp A.2).2 t⟩⟩
  have hi : Function.Injective g := by
    intro A B he
    apply Subtype.ext
    funext t
    exact congrArg Subtype.val (congrFun he t)
  have hc := Fintype.card_le_of_injective g hi
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_coe,Fintype.card_coe] at hc
  exact hc

theorem miss_decay (f : Lin M N d) (x : Dom M N) {k : ℕ} (ht : 2^d*k ≤ T) :
    2^k * #{A : Raw M N T | ∀ t, f (A t) ≠ f x} ≤ Fintype.card (Raw M N T) := by
  let B := Finset.univ.filter fun y => f y ≠ f x
  let G := Finset.univ.filter fun y => f y = f x
  have he : #B + #G = Fintype.card (Dom M N) := by
    rw [Nat.add_comm]
    exact (card_filter_add_card_filter_not (fun y => f y = f x)).trans card_univ
  have h := large_fibre f x
  rw [← he] at h
  have hh := avoid_many (by positivity : 0 < 2^d) h ht
  rw [he,← row_count] at hh
  exact (Nat.mul_le_mul_left (2^k) (miss_count f x)).trans hh

theorem meet_count (ht : 2^d * ((3*M+N)*(d+1)+2) ≤ T) :
    4 * #{A : Raw M N T | ¬ Meet d A} ≤ Fintype.card (Raw M N T) := by
  let D := (3*M+N)
  let k := D*(d+1)+2
  let _ : Fintype (Lin M N d) := Fintype.ofInjective (fun f : Lin M N d => (f : Dom M N → V d)) DFunLike.coe_injective
  let Z := Lin M N d × Dom M N
  let W (z : Z) := Finset.univ.filter (fun A : Raw M N T =>
    ∀ t, z.1 (A t) ≠ z.1 z.2)
  have hb : Finset.univ.filter (fun A : Raw M N T => ¬ Meet d A) ⊆ Finset.univ.biUnion W := by
    intro A ha
    have h := (mem_filter.mp ha).2
    unfold Meet at h
    push Not at h
    obtain ⟨f,x,h⟩ := h
    exact mem_biUnion.mpr ⟨(f,x),mem_univ _,mem_filter.mpr ⟨mem_univ _,h⟩⟩
  have hc : Fintype.card Z * 4 = 2^k := by
    rw [show Fintype.card Z = Fintype.card (Lin M N d) * Fintype.card (Dom M N)
      from Fintype.card_prod _ _, Module.card_eq_pow_finrank (K:=F),
      Module.card_eq_pow_finrank (K:=F) (V:=Dom M N), Module.finrank_linearMap,
      dim,Module.finrank_pi,Fintype.card_fin]
    rw [show Fintype.card F = 2 from ZMod.card 2, ← pow_add]
    simp [k,D, Nat.mul_add,pow_add]
  have h : 2^k * #(Finset.univ.biUnion W) ≤ Fintype.card Z * Fintype.card (Raw M N T) := by
    refine (Nat.mul_le_mul_left _ card_biUnion_le).trans ?_
    rw [Finset.mul_sum]
    refine (sum_le_sum (fun z _ => miss_decay z.1 z.2 (k := k) ht)).trans ?_
    rw [sum_const,nsmul_eq_mul,card_univ]
    simp
  rw [← hc, mul_assoc] at h
  exact (Nat.mul_le_mul_left 4 (card_le_card hb)).trans
    (Nat.le_of_mul_le_mul_left h Fintype.card_pos)
theorem flip_block (x y : Block q) (s : V q → F) (mask : V 3) (j : Fin 3) :
    let a : ℕ := if s x.2 = x.1 j then 1 else 0
    let b : ℕ := if s y.2 = y.1 j then 1 else 0
    let e : ℕ := if x + y ≠ (mask,0) then 1 else 0
    (mask j = 1 → a+b ≤ 1+e ∧ 1 ≤ a+b+e) ∧
    (mask j = 0 → a ≤ b+e ∧ b ≤ a+e) := by
  by_cases h : x + y = (mask,0)
  · have hx : x.1 j + y.1 j = mask j := congrFun (congrArg Prod.fst h) j
    have hy : x.2 + y.2 = 0 := congrArg Prod.snd h
    have he : x.2 = y.2 := by
      funext i
      have hi : x.2 i + y.2 i = 0 := congrFun hy i
      exact (by decide : ∀ a b : F, a+b = 0 → a = b) _ _ hi
    rw [he,← hx]
    simp only [h,ne_eq,not_true_eq_false, if_false, Nat.add_zero]
    exact (by decide : ∀ t a b : F,
      (a+b = 1 → (if t = a then 1 else 0) + (if t = b then 1 else 0) ≤ (1:ℕ) ∧
      1 ≤ (if t = a then 1 else 0) + (if t = b then 1 else 0)) ∧
      (a+b = 0 → (if t = a then 1 else 0) ≤ (if t = b then 1 else 0) ∧
      (if t = b then 1 else 0) ≤ (if t = a then 1 else 0))) _ _ _
  · simp only [h,ne_eq,not_false_eq_true,if_true]; split_ifs <;> omega

theorem flip_hits (σ : Signs M q) (x y : Space M q) {mask : V 3}
    (hf : Flip d mask (x+y)) (j : Fin 3) (hj : mask j = 1) :
    hits σ x j + hits σ y j ≤ M+d ∧ M ≤ hits σ x j + hits σ y j + d := by
  unfold hits
  unfold Flip at hf
  simp only [card_filter,Pi.add_apply] at hf ⊢
  have hl := sum_le_sum (s := Finset.univ) fun i _ =>
    ((flip_block (x i) (y i) (σ j i) mask j).1 hj).1
  have hr := sum_le_sum (s := Finset.univ) fun i _ =>
    ((flip_block (x i) (y i) (σ j i) mask j).1 hj).2
  simp only [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_one] at hl hr
  omega

theorem stay_hits (σ : Signs M q) (x y : Space M q) {mask : V 3}
    (hf : Flip d mask (x+y)) (j : Fin 3) (hj : mask j = 0) :
    hits σ x j ≤ hits σ y j + d ∧ hits σ y j ≤ hits σ x j + d := by
  unfold hits
  unfold Flip at hf
  simp only [card_filter,Pi.add_apply] at hf ⊢
  have hl := sum_le_sum (s := Finset.univ) fun i _ =>
    ((flip_block (x i) (y i) (σ j i) mask j).2 hj).1
  have hr := sum_le_sum (s := Finset.univ) fun i _ =>
    ((flip_block (x i) (y i) (σ j i) mask j).2 hj).2
  simp only [sum_add_distrib] at hl hr
  omega

/-- Classes zero and one use two successive score comparisons. Class two is
the remainder outside the central region. Shift j flips all scores except j. -/
def Outer (d : ℕ) (σ : Signs M q) (x : Space M q) (j : Fin 3) : Prop :=
  (j = 0 → hits σ x 2 + d < hits σ x 1) ∧
  (j = 1 → hits σ x 0 + d < hits σ x 2) ∧
  (j = 2 → hits σ x 1 ≤ hits σ x 2 + d ∧ hits σ x 2 ≤ hits σ x 0 + d ∧
    ¬ Middle (10*d) σ x)

def preserve (j : Fin 3) : V 3 := fun i => if i = j then 0 else 1

theorem outside {σ : Signs M q} {x y : Space M q} {j : Fin 3}
    (hx : Outer d σ x j) (hy : Outer d σ y j)
    (hf : Flip d (preserve j) (x+y)) : False := by
  fin_cases j
  · have ha := hx.1 rfl
    have hb := hy.1 rfl
    have hs := flip_hits σ x y hf 2 (by decide)
    have ht := flip_hits σ x y hf 1 (by decide)
    omega
  · have ha := hx.2.1 rfl
    have hb := hy.2.1 rfl
    have hs := flip_hits σ x y hf 0 (by decide)
    have ht := flip_hits σ x y hf 2 (by decide)
    omega
  · obtain ⟨ha,hb,hc⟩ := hx.2.2 rfl
    obtain ⟨he,hg,_⟩ := hy.2.2 rfl
    have hr := flip_hits σ x y hf 0 (by decide)
    have hs := flip_hits σ x y hf 1 (by decide)
    have ht := stay_hits σ x y hf 2 (by decide)
    apply hc
    intro i
    rcases (by decide : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2) i with rfl|rfl|rfl <;> omega

theorem classification (d : ℕ) (σ : Signs M q) (mid : Space M q → F) :
    ∃ col : Space M q → Shade, ∀ x,
      match col x with
      | .inl j => Outer d σ x j
      | .inr c => Middle (10*d) σ x ∧ mid x = c := by
  refine Classical.axiomOfChoice (r := fun (x : Space M q) (c : Shade) =>
    match c with
    | .inl j => Outer d σ x j
    | .inr i => Middle (10*d) σ x ∧ mid x = i) ?_
  intro x
  by_cases hp : hits σ x 2 + d < hits σ x 1
  · refine ⟨.inl 0,fun _ => hp,?_,?_⟩ <;> intro e <;> contradiction
  by_cases hn : hits σ x 0 + d < hits σ x 2
  · refine ⟨.inl 1,?_,fun _ => hn,?_⟩ <;> intro e <;> contradiction
  by_cases hm : Middle (10*d) σ x
  · exact ⟨.inr (mid x),hm,rfl⟩
  refine ⟨.inl 2,?_,?_,fun _ => ⟨le_of_not_gt hp,le_of_not_gt hn,hm⟩⟩ <;>
    intro e <;> contradiction
theorem colour (hb : Bipartite) {A : Raw M N T} {σ : Signs M q}
    {r : Data M N q} (hr : 0 < R) (ht : 0 < T) (hh : 2 ≤ h)
    (hq : 0 < q) (ho : ∀ a : Fin N, #{b | ∃ i, r b i = a} ≤ 4*q)
    (ha : Meet d A) (hd : Diverse (given A r) h R)
    (hs : Clear (given A r) h (Restricted r (10*(d*(4*q))) σ)) :
    ∃ col : Dom M N → Shade, Omit d col := by
  obtain ⟨mid,hm⟩ := hb (given A r) _ hr ht hh hd hs
  obtain ⟨col,hcol⟩ := classification (d*(4*q)) σ mid
  refine ⟨fun x => col (sample r x), ?_⟩
  intro c f x
  rcases c with a|c
  · obtain ⟨z,hz,hf⟩ := correction (preserve a) f x r hq ho
    refine ⟨z,hz,?_⟩
    rintro u v (hu : col (sample r u) = _) (hv : col (sample r v) = _) rfl
    have h₁ := hcol (sample r u)
    have h₂ := hcol (sample r v)
    rw [hu] at h₁
    rw [hv] at h₂
    rw [map_add] at hf
    exact outside h₁ h₂ hf
  · obtain ⟨t,he⟩ := ha f x
    refine ⟨A t,he,?_⟩
    rintro u v (hu : col (sample r u) = _) (hv : col (sample r v) = _) h
    have h₁ := hcol (sample r u)
    have h₂ := hcol (sample r v)
    rw [hu] at h₁
    rw [hv] at h₂
    exact hm _ _ ⟨⟨u,rfl⟩,h₁.1⟩ ⟨⟨v,rfl⟩,h₂.1⟩ t
      (by rw [←map_add,h]; rfl) (h₁.2.trans h₂.2.symm)
structure Setup (d M N q T h R b u l : ℕ) : Prop where
  size : M ≤ N
  dimension : d < 3*M + N
  blocks : M = 2 * R^2 + b
  positive : 0 < R
  steps : 0 < T
  length : 2 ≤ h
  bits : 0 < q
  data_size : 0 < N
  param : 0 < u
  mult : N = 4*l
  hit : 2^d * ((3*M+N)*(d+1)+2) ≤ T
  code : 4 * (u^(2*h) * (u+1)^T * 3^N) ≤ u^T * 2^(N + 3*l)
  loads : 4 * N ≤ 4^q
  miss : 4 * (T^h * 2^M * (h^2 * 3^q)^b) ≤ (4^q)^b
  paths : 2^(3*M+N) * T^h * (2*(10*(d*(4*q)))+1)^(3*h) < R^(3*h)

theorem meet_size {u : ℕ} (hm : 0 < M) (hu : u = 2^d * (67*(d+1)+2)) :
    2^d * ((3*M+64*u*M)*(d+1)+2) ≤ u*(u*M) := by
  have hp : 0 < u := by rw [hu]; positivity
  have hw := Nat.le_mul_of_pos_left M hp
  calc
    _ ≤ 2^d * (((3*(u*M))+64*u*M)*(d+1)+2*(u*M)) := by
      gcongr
      · omega

    _ = u*(u*M) := by
      conv_rhs => lhs; rw [hu]
      ring

theorem block_bounds {u k B : ℕ} (hu : u ≤ B) (he : B = 2^k) (hb : 4 ≤ B)
    (hm : M = 4*B^8) (ht : T = u*(u*M)) :
    4 * (64*u*M) ≤ 4^(144*k) ∧
    4 * (T^M * 2^M * (M^2 * 3^(144*k))^(2*B^8)) ≤ (4^(144*k))^(2*B^8) := by
  have hm' : M ≤ B^9 := by rw [hm,show B^9 = B*B^8 by ring]; gcongr
  have ht' : T ≤ B^11 := by
    rw [ht,show B^11 = B*(B*B^9) by ring]
    gcongr
  have hx : B^48 * 3^(144*k) ≤ 4^(144*k) := by
    rw [he,show 144*k = 3*(k*48) by ring,← pow_mul,pow_mul (3:ℕ),pow_mul (4:ℕ),←mul_pow]
    exact Nat.pow_le_pow_left (by decide) _
  have hb' : 0 < B := by omega
  have hfour : 16 ≤ B^2 := le_trans (by decide : 16 ≤ (4:ℕ)^2) (Nat.pow_le_pow_left hb _)
  have hlow : 1 ≤ 3^(144*k) := Nat.one_le_pow _ _ (by decide)
  constructor
  · calc
      _ ≤ 4 * (4^3 * B * B^9) := by rw [show (64:ℕ)=4^3 by decide];gcongr
      _ ≤ B * (B^3 * B * B^9) := by gcongr
      _ = B^14 := by ring
      _ ≤ B^48 := Nat.pow_le_pow_right hb' (by decide)
      _ ≤ _ := (Nat.le_mul_of_pos_right _ hlow).trans hx
  · let b := 2*B^8
    have hp : 0 < b := by unfold b; positivity
    have hmb : M = 2*b := by rw [hm];unfold b;ring
    have hstar : 16 * T^2 * M^2 * 3^(144*k) ≤ 4^(144*k) := by
      refine le_trans (Nat.mul_le_mul_right _ ?_) hx
      calc
        _ ≤ B^2 * (B^11)^2 * (B^9)^2 := by gcongr
        _ = B^42 := by ring
        _ ≤ _ := Nat.pow_le_pow_right hb' (by decide)
    calc
      _ ≤ 4^b * (T^M * 2^M * (M^2 * 3^(144*k))^b) := by
        exact Nat.mul_le_mul_right _ (Nat.le_self_pow (by omega) _)
      _ = (16 * T^2 * M^2 * 3^(144*k))^b := by
        rw [hmb,pow_mul T 2 b,pow_mul 2 2 b,←mul_pow,←mul_pow,←mul_pow]
        congr 1
        ring
      _ ≤ _ := Nat.pow_le_pow_left hstar _

def cost (d u : ℕ) := 2^(3+64*u) * (u*(u*4)) * (11520*d+1)^3

theorem path_size {u k B : ℕ} (hk : k ≤ B) (hc : cost d u < B)
    (hm : M = 4*B^8) :
    2^(3*M+64*u*M) * (u*(u*M))^M * (2*(10*(d*(4*(144*k))))+1)^(3*M) <
      (B^4)^(3*M) := by
  have hb : 0 < B := by omega
  have hp : 0 < M := by rw [hm]; positivity
  have hl : 2*(10*(d*(4*(144*k))))+1 ≤ (11520*d+1)*B := by
    have := Nat.mul_le_mul_left (11520*d) hk
    rw [add_mul,one_mul]; nlinarith
  rw [show 3*M+64*u*M=(3+64*u)*M by ring,pow_mul,
    pow_mul _ 3 M,pow_mul _ 3 M,← mul_pow,←mul_pow]
  apply Nat.pow_lt_pow_left _ (by omega)
  calc
    _ ≤ 2^(3+64*u) * (u*(u*M)) * ((11520*d+1)*B)^3 := by gcongr
    _ = cost d u * B^11 := by rw [hm];unfold cost;ring
    _ < B * B^11 := Nat.mul_lt_mul_of_pos_right hc (by positivity)
    _ = _ := by ring

theorem setup (d : ℕ) : ∃ M N q T h R b u l : ℕ, Setup d M N q T h R b u l := by
  let u := 2^d * (67*(d+1)+2)
  have hu : 0 < u := by unfold u; positivity
  have hdu : d ≤ u := le_trans Nat.lt_two_pow_self.le
    (Nat.le_mul_of_pos_right _ (by positivity))
  let k := 4 + u + cost d u
  have hk : 0 < k := by unfold k;omega
  let B := 2^k
  have hk' : k < B := Nat.lt_two_pow_self
  have h₁ : 4 ≤ B := by unfold k at hk';omega
  have h₂ : u ≤ B := by unfold k at hk';omega
  have h₃ : cost d u < B := by unfold k at hk';omega
  have hb : 0 < B := by omega
  let M := 4*B^8
  have hm : 0 < M := by unfold M; positivity
  have hmb : B ≤ M := le_trans (Nat.le_self_pow (by decide : 8 ≠ 0) B)
    (Nat.le_mul_of_pos_left _ (by decide))
  have hsize := block_bounds h₂ rfl h₁ (show M = 4*B^8 from rfl) rfl
  refine ⟨M,64*u*M,144*k,u*(u*M),M,B^4,2*B^8,u,16*u*M,
    Nat.le_mul_of_pos_left _ (by positivity),by omega,?_,by positivity,by positivity,
    by omega, by positivity, by positivity,hu,by ring,meet_size hm rfl,sparse_param hu hm,
    hsize.1,hsize.2,path_size hk'.le h₃ rfl⟩
  unfold M
  ring
theorem both {α : Type} [Fintype α] [Nonempty α] (P Q : α → Prop)
    [DecidablePred (fun i => ¬ P i)] [DecidablePred (fun i => ¬ Q i)]
    (hP : 4 * #{i | ¬ P i} ≤ Fintype.card α)
    (hQ : 4 * #{i | ¬ Q i} ≤ Fintype.card α) : ∃ i, P i ∧ Q i := by
  by_contra! hbad
  have hu : Finset.univ ⊆
      Finset.univ.filter (fun i => ¬ P i) ∪ Finset.univ.filter (fun i => ¬ Q i) := by
    intro i _
    by_cases hx : P i
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,hbad i hx⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,hx⟩)
  have hh := (card_le_card hu).trans (card_union_le _ _)
  rw [card_univ] at hh
  have hp : 0 < Fintype.card α := Fintype.card_pos
  omega

theorem quarter {A B X Y : ℕ} (hy : 0 < Y)
    (h : A * Y ≤ X * B) (hx : 4 * X ≤ Y) : 4 * A ≤ B := by
  refine Nat.le_of_mul_le_mul_right ?_ hy
  rw [Nat.mul_assoc, Nat.mul_comm B]
  exact (Nat.mul_le_mul_left 4 h).trans
    (by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ hx)

variable {b u l : ℕ}

theorem choose_raw (p : Setup d M N q T h R b u l) :
    ∃ A : Raw M N T, Meet d A ∧ sparse A h := by
  apply both _ _ (meet_count p.hit)
  have hu := p.param
  have h₁ := sparse_count (M:=M) (T:=T) (h:=h) p.mult hu
  rw [mul_assoc _ (u^T)] at h₁
  exact quarter (by positivity) h₁ p.code

theorem choose_data (p : Setup d M N q T h R b u l) (A : Raw M N T) (ha : sparse A h) :
    ∃ r : Data M N q, (∀ a : Fin N, #{i | ∃ j, r i j = a} ≤ 4*q) ∧
      Diverse (given A r) h R := by
  let _ : NeZero N := ⟨p.data_size.ne'⟩
  apply both
  · exact quarter (by positivity) (occupancy (q:=q) p.size p.data_size) p.loads
  · exact quarter (by positivity) (sample_count A ha p.blocks) p.miss

theorem choose_signs (hc : SignCount) (p : Setup d M N q T h R b u l)
    (A : Table M q T) (r : Data M N q) (ha : Diverse A h R) :
    ∃ σ, Clear A h (Restricted r (10*(d*(4*q))) σ) := by
  by_contra! hbad
  have hb := hc (10*(d*(4*q))) A r p.positive (lt_of_lt_of_le (by decide) p.length) ha
  rw [filter_true_of_mem (fun σ _ => hbad σ),card_univ,mul_comm] at hb
  exact (Nat.mul_lt_mul_of_pos_right p.paths Fintype.card_pos).not_ge hb

theorem partition (hs : SignCount) (hb : Bipartite) (d : ℕ) :
    ∃ (n : ℕ) (C : Fin 5 → Set (𝔽₂ n)), (⋃ i, C i) = Set.univ ∧
      Pairwise (Function.onFun Disjoint C) ∧
      ∀ i, ∀ S : AffineSubspace F (𝔽₂ n), (S : Set (𝔽₂ n)) ⊆ C i + C i →
        ¬ n ≤ Module.finrank F S.direction + d := by
  obtain ⟨M,N,q,T,h,R,b,u,l,p⟩ := setup d
  obtain ⟨A,ha,hA⟩ := choose_raw p
  obtain ⟨r,hr,hd⟩ := choose_data p A hA
  obtain ⟨σ,hσ⟩ := choose_signs hs p _ r hd
  obtain ⟨col,ho⟩ := colour hb p.positive p.steps p.length p.bits hr ha hd hσ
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
  obtain ⟨n,C,ha,hb,havoid⟩ := Fibers.partition signCount bicolor (c 5)
  obtain ⟨i,S,hs,hd⟩ := hc n 5 C ha hb
  exact havoid i S hs hd

end
end OpenProblemsAttempt
