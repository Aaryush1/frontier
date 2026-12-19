import FormalConjectures.ErdosProblems.«197»

/-! Necessary ranking and reflection conditions for Erdős 197. -/

namespace OpenProblemsAttempt

/-- In the inverse order of a 3-AP-free enumeration, each progression has
its middle point ranked either first or last. -/
private theorem turn197 {A : Set ℕ} (f : ℕ ≃ A)
    (hf : ¬ HasMonotoneAP (Subtype.val ∘ f) 3)
    {x y z : ℕ} (hx : x ∈ A) (hy : y ∈ A) (hz : z ∈ A)
    (hxy : x < y) (hyz : y < z) (heq : x + z = 2 * y) :
    let i := f.symm ⟨x, hx⟩
    let j := f.symm ⟨y, hy⟩
    let k := f.symm ⟨z, hz⟩
    (j < i ∧ j < k) ∨ (i < j ∧ k < j) := by
  intro i j k
  have hij : i ≠ j := fun h ↦ hxy.ne (congrArg Subtype.val (f.symm.injective h))
  have hjk : j ≠ k := fun h ↦ hyz.ne (congrArg Subtype.val (f.symm.injective h))
  have h₁ : ¬(i < j ∧ j < k) := by
    rintro ⟨hij', hjk'⟩
    refine hf ⟨[i, j, k], ⟨x, y - x, .inl ?_⟩, ?_⟩
    · simp [i, j, k, List.range_succ]
      omega
    · simp [hij', hjk', hij'.trans hjk']
  have h₂ : ¬(k < j ∧ j < i) := by
    rintro ⟨hkj, hji⟩
    refine hf ⟨[k, j, i], ⟨x, y - x, .inr ?_⟩, ?_⟩
    · simp [i, j, k, List.range_succ]
      omega
    · simp [hkj, hji, hkj.trans hji]
  omega

/-- Merge both enumerations by assigning the even ranks to the first set
and the odd ranks to the second. -/
theorem ranking197
    (h : ∃ A B : Set ℕ, IsCompl A B ∧
      (∃ f : ℕ ≃ A, ¬ HasMonotoneAP (Subtype.val ∘ f) 3) ∧
      (∃ g : ℕ ≃ B, ¬ HasMonotoneAP (Subtype.val ∘ g) 3)) :
    ∃ (c : ℕ → Bool) (r : ℕ → ℕ), Function.Injective r ∧
      (∀ b : Bool, ∀ N : ℕ, ∃ y > N, c y = b) ∧
      ∀ x y z : ℕ, x < y → y < z → x + z = 2 * y → c x = c y → c y = c z →
        (r y < r x ∧ r y < r z) ∨ (r x < r y ∧ r z < r y) := by
  classical
  obtain ⟨A, B, hc, ⟨f, hf⟩, ⟨g, hg⟩⟩ := h
  have hb : ∀ x, x ∉ A ↔ x ∈ B := by
    intro x
    rw [← hc.compl_eq]
    rfl
  let c (x : ℕ) : Bool := if x ∈ A then true else false
  let r (x : ℕ) : ℕ :=
    if hx : x ∈ A then 2 * f.symm ⟨x, hx⟩ else 2 * g.symm ⟨x, (hb x).mp hx⟩ + 1
  refine ⟨c, r, ?_, ?_, ?_⟩
  · intro x y he
    by_cases hx : x ∈ A <;> by_cases hy : y ∈ A <;> simp only [r, hx, hy, ↓reduceDIte] at he
    · exact congrArg Subtype.val (f.symm.injective (Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) he))
    · omega
    · omega
    · exact congrArg Subtype.val (g.symm.injective
        (Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) (Nat.add_right_cancel he)))
  · intro b N
    cases b
    · have hi : B.Infinite := Set.infinite_coe_iff.mp (Infinite.of_injective g g.injective)
      obtain ⟨y, hy, hyN⟩ := hi.exists_gt N
      exact ⟨y, hyN, if_neg ((hb y).mpr hy)⟩
    · have hi : A.Infinite := Set.infinite_coe_iff.mp (Infinite.of_injective f f.injective)
      obtain ⟨y, hy, hyN⟩ := hi.exists_gt N
      exact ⟨y, hyN, if_pos hy⟩
  · intro x y z hxy hyz heq h₁ h₂
    by_cases hy : y ∈ A
    · have hx : x ∈ A := by simpa [c, hy] using h₁
      have hz : z ∈ A := by simpa [c, hy] using h₂.symm
      have ht := turn197 f hf hx hy hz hxy hyz heq
      simp only [r, hx, hy, hz, ↓reduceDIte]
      dsimp at ht
      omega
    · have hx : x ∉ A := by simpa [c, hy] using h₁
      have hz : z ∉ A := by simpa [c, hy] using h₂.symm
      have ht := turn197 g hg ((hb x).mp hx) ((hb y).mp hy) ((hb z).mp hz) hxy hyz heq
      simp only [r, hx, hy, hz, ↓reduceDIte]
      dsimp at ht
      omega

/-- Each color has arbitrarily large points which come before all greater
points of the same color. Reflection around such a point changes the
color of every earlier point of its color. The earlier points include
an arbitrary prescribed initial interval of that color. -/
theorem reflect197 {c : ℕ → Bool} {r : ℕ → ℕ}
    (hr : Function.Injective r)
    (hu : ∀ b : Bool, ∀ N : ℕ, ∃ y > N, c y = b)
    (ht : ∀ x y z : ℕ, x < y → y < z → x + z = 2 * y → c x = c y → c y = c z →
      (r y < r x ∧ r y < r z) ∨ (r x < r y ∧ r z < r y))
    (b : Bool) (N M : ℕ) :
    ∃ y > N, c y = b ∧ M < y ∧
      (∀ z > y, c z = b → r y < r z) ∧
      (∀ x ≤ M, r x < r y) ∧
      (∀ x < y, c x = b → r x < r y → c (2*y - x) ≠ b) := by
  let R := (Finset.Iic M).sup r
  obtain ⟨K, hK⟩ := ((Set.finite_Iic R).preimage hr.injOn).bddAbove
  let L := max (max K N) M
  let T := {z : ℕ | L < z ∧ c z = b}
  obtain ⟨w, hw, hw'⟩ := hu b L
  have hT : (r '' T).Nonempty := ⟨r w, w, ⟨hw, hw'⟩, rfl⟩
  obtain ⟨y, ⟨hy, hcy⟩, hmin⟩ := Nat.sInf_mem hT
  have hrec : ∀ z > y, c z = b → r y < r z := by
    intro z hz hcz
    refine lt_of_le_of_ne ?_ (hr.ne hz.ne)
    rw [hmin]
    exact Nat.sInf_le (show r z ∈ r '' T from ⟨z, ⟨hy.trans hz, hcz⟩, rfl⟩)
  unfold L at hy
  refine ⟨y, by omega, hcy, by omega, hrec, ?_, ?_⟩
  · intro x hx
    have hxR : r x ≤ R := Finset.le_sup (Finset.mem_Iic.mpr hx)
    refine lt_of_le_of_lt hxR (lt_of_not_ge fun hle ↦ ?_)
    have hyK : y ≤ K := hK (show y ∈ r ⁻¹' Set.Iic R from hle)
    omega
  · intro x hxy hcx hrx hcz
    have hz := hrec (2*y - x) (by omega) hcz
    have hturn := ht x y (2*y - x) hxy (by omega) (by omega)
      (hcx.trans hcy.symm) (hcy.trans hcz.symm)
    omega

/-- Enumerate a color in order of increasing rank. -/
private theorem unrank197 {A : Set ℕ} {r : ℕ → ℕ} (ha : A.Infinite)
    (hr : Function.Injective r)
    (ht : ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, x < y → y < z → x + z = 2 * y →
      (r y < r x ∧ r y < r z) ∨ (r x < r y ∧ r z < r y)) :
    ∃ f : ℕ ≃ A, ¬ HasMonotoneAP (Subtype.val ∘ f) 3 := by
  have : Infinite (r '' A) := (ha.image hr.injOn).to_subtype
  let e := Equiv.Set.image r A hr
  let o := Nat.Subtype.orderIsoOfNat (r '' A)
  let f := o.toEquiv.trans e.symm
  have hval (i : ℕ) : r (f i).val = (o i).val :=
    congrArg Subtype.val (e.apply_symm_apply (o i))
  have hm {i j : ℕ} (h : i < j) : r (f i).val < r (f j).val := by
    rw [hval, hval]
    exact o.strictMono h
  refine ⟨f, ?_⟩
  rintro ⟨l, ⟨a, d, hl⟩, hpair⟩
  have hlen : l.length = 3 := by
    rcases hl with h | h <;> simpa using congrArg List.length h
  obtain ⟨i, j, k, rfl⟩ := List.length_eq_three.mp hlen
  simp at hpair
  have hr₁ := hm hpair.1.1
  have hr₂ := hm hpair.2
  have hx : (f i).val ≠ (f j).val := fun h ↦ hr₁.ne (congrArg r h)
  unfold List.IsAPOfLengthWith at hl
  simp [List.range_succ] at hl
  rcases hl with ⟨hi, hj, hk⟩ | ⟨hi, hj, hk⟩
  · have he := ht _ (f i).property _ (f j).property _ (f k).property
      (by omega) (by omega) (by omega)
    omega
  · have he := ht _ (f k).property _ (f j).property _ (f i).property
      (by omega) (by omega) (by omega)
    omega

/-- The ranking criterion also suffices for the two original permutations. -/
theorem ofRanking197 {c : ℕ → Bool} {r : ℕ → ℕ}
    (hr : Function.Injective r)
    (hu : ∀ b : Bool, ∀ N : ℕ, ∃ y > N, c y = b)
    (ht : ∀ x y z : ℕ, x < y → y < z → x + z = 2 * y → c x = c y → c y = c z →
      (r y < r x ∧ r y < r z) ∨ (r x < r y ∧ r z < r y)) :
    ∃ A B : Set ℕ, IsCompl A B ∧
      (∃ f : ℕ ≃ A, ¬ HasMonotoneAP (Subtype.val ∘ f) 3) ∧
      (∃ g : ℕ ≃ B, ¬ HasMonotoneAP (Subtype.val ∘ g) 3) := by
  let A := fun b : Bool ↦ {x | c x = b}
  have hh (b : Bool) : ∃ f : ℕ ≃ A b, ¬ HasMonotoneAP (Subtype.val ∘ f) 3 := by
    refine unrank197 ?_ hr ?_
    · apply Set.infinite_of_forall_exists_gt
      intro N
      obtain ⟨y, hy, hcy⟩ := hu b N
      exact ⟨y, hcy, hy⟩
    · intro x hx y hy z hz hxy hyz he
      exact ht x y z hxy hyz he (Eq.trans hx (Eq.symm hy)) (Eq.trans hy (Eq.symm hz))
  refine ⟨A true, A false, ?_, hh true, hh false⟩
  have h : A false = (A true)ᶜ := by
    ext i
    simp [A]
  rw [h]
  exact isCompl_compl

/-- Each infinite arithmetic progression contains both colors arbitrarily
far out. Otherwise the earliest point and the earliest point to its right
already lie in a forbidden increasing triple of ranks. -/
theorem bothColors197 {c : ℕ → Bool} {r : ℕ → ℕ}
    (hr : Function.Injective r)
    (ht : ∀ x y z : ℕ, x < y → y < z → x + z = 2 * y → c x = c y → c y = c z →
      (r y < r x ∧ r y < r z) ∨ (r x < r y ∧ r z < r y))
    (a d : ℕ) (hd : 0 < d) (b : Bool) (N : ℕ) : ∃ i > N, c (a + d*i) = b := by
  by_contra! h
  let f := fun i : ℕ ↦ a + d*i
  have hf : StrictMono f := fun _ _ h' ↦ Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left h' hd) a
  have same (i j : ℕ) (hi : N < i) (hj : N < j) : c (f i) = c (f j) := by
    have hi' : c (f i) ≠ b := h i hi
    have hj' : c (f j) ≠ b := h j hj
    have aux : ∀ x y b : Bool, x ≠ b → y ≠ b → x = y := by decide
    exact aux _ _ _ hi' hj'
  have early (k : ℕ) : ∃ i > k, ∀ j > i, r (f i) < r (f j) := by
    let T := (r ∘ f) '' Set.Ioi k
    have hT : T.Nonempty := ⟨r (f (k+1)), k+1, k.lt_succ_self, rfl⟩
    obtain ⟨i, hi, hm⟩ := Nat.sInf_mem hT
    refine ⟨i, hi, ?_⟩
    intro j hj
    refine lt_of_le_of_ne ?_ (hr.ne (hf hj).ne)
    change (r ∘ f) i ≤ r (f j)
    rw [hm]
    exact Nat.sInf_le (show r (f j) ∈ T from ⟨j, lt_trans hi hj, rfl⟩)
  obtain ⟨i, hi, hi'⟩ := early N
  obtain ⟨j, hj, hj'⟩ := early i
  let k := j + (j - i)
  have hk : j < k := by unfold k; omega
  have he : f i + f k = 2 * f j := by
    dsimp [f, k]
    rw [Nat.mul_add, Nat.mul_sub]
    have hm := Nat.mul_le_mul_left d hj.le
    omega
  have hturn := ht _ _ _ (hf hj) (hf hk) he (same _ _ hi (hi.trans hj))
    (same _ _ (hi.trans hj) (hi.trans (hj.trans hk)))
  have hr₁ := hi' _ hj
  have hr₂ := hj' _ hk
  omega

/-- Erdős 197 has an equivalent formulation with no lists or subtype
equivalences. Infinitude of the two fibers follows automatically. -/
theorem iffRanking197 :
    (∃ A B : Set ℕ, IsCompl A B ∧
      (∃ f : ℕ ≃ A, ¬ HasMonotoneAP (Subtype.val ∘ f) 3) ∧
      (∃ g : ℕ ≃ B, ¬ HasMonotoneAP (Subtype.val ∘ g) 3)) ↔
    ∃ (c : ℕ → Bool) (r : ℕ → ℕ), Function.Injective r ∧
      ∀ x y z : ℕ, x < y → y < z → x + z = 2 * y → c x = c y → c y = c z →
        (r y < r x ∧ r y < r z) ∨ (r x < r y ∧ r z < r y) := by
  constructor
  · intro h
    obtain ⟨c, r, hr, -, ht⟩ := ranking197 h
    exact ⟨c, r, hr, ht⟩
  · rintro ⟨c, r, hr, ht⟩
    refine ofRanking197 hr ?_ ht
    intro b N
    simpa using bothColors197 hr ht 0 1 (by decide) b N
/-- The rank on a monochromatic interval turns at every midpoint. -/
def turns197 (r : ℕ → ℕ) (a b : ℕ) : Prop :=
  ∀ x y z : ℕ, a ≤ x → x < y → y < z → z ≤ b → x + z = 2 * y →
    (r y < r x ∧ r y < r z) ∨ (r x < r y ∧ r z < r y)

private theorem step197 {r : ℕ → ℕ} {a b : ℕ}
    (h : turns197 r a b) (x t : ℕ) (ht : 0 < t) (ha : a ≤ x)
    (hb : x + 3*t ≤ b) : r x < r (x+t) ↔ r (x + 2*t) < r (x + 3*t) := by
  have h₁ := h x (x+t) (x+2*t) ha (by omega) (by omega) (by omega) (by omega)
  have h₂ := h (x+t) (x+2*t) (x+3*t) (by omega) (by omega) (by omega) hb (by omega)
  omega

private theorem parity197 {r : ℕ → ℕ} {a b : ℕ}
    (h : turns197 r a b) (x t : ℕ) (ht : 0 < t) (ha : a ≤ x) (k : ℕ)
    (hb : x + 2*(k*t) + t ≤ b) :
    r x < r (x+t) ↔ r (x + 2*(k*t)) < r (x + 2*(k*t) + t) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul k t] at hb ⊢
    have h₁ := ih (by omega)
    have h₂ := step197 h (x + 2*(k*t)) t ht (by omega) (by omega)
    ring_nf at h₁ h₂ ⊢
    omega

/-- For any internal triple on an odd number of lattice steps, the direction
of the first comparison agrees with the direction on one step. -/
theorem rigid197 {r : ℕ → ℕ} {a b : ℕ}
    (h : turns197 r a b) (x t : ℕ) (ht : 0 < t) (ha : a ≤ x) (k : ℕ)
    (hb : x + 2*((2*k+1)*t) ≤ b) :
    r x < r (x + (2*k+1)*t) ↔ r x < r (x+t) := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    have he : (2*(k+1)+1)*t = (2*k+1)*t + 2*t := by ring
    rw [he] at hb ⊢
    let d := (2*k+1)*t
    have hd : 0 < d := by unfold d; positivity
    have h₁ := ih (x + 2*t) (by omega) (by omega)
    have h₂ := step197 h x t ht ha (by omega)
    have h₃ := h x (x + (d + 2*t)) (x + 2*(d + 2*t))
      ha (by omega) (by omega) (by omega) (by omega)
    have h₄ := h (x + 2*t) (x + 2*t + d) (x + 2*t + 2*d)
      (by omega) (by omega) (by omega) (by omega) (by omega)
    have he' : (k+1)*(2*t) = d + t := by unfold d; ring
    have h₅ := parity197 h x (2*t) (by omega) ha (k+1) (by omega)
    rw [he'] at h₅
    unfold d at h₃ h₄ h₅
    ring_nf at h₁ h₂ h₃ h₄ h₅ ⊢
    omega

private theorem right197 {r : ℕ → ℕ} {a b : ℕ}
    (h : turns197 r a b) (x t : ℕ) (ht : 0 < t) (ha : a ≤ x) (k : ℕ)
    (hb : x + 2*((2*k+1)*t) ≤ b) :
    r (x + (2*k+1)*t) < r (x + 2*((2*k+1)*t)) ↔
      r (x + (2*k+1)*t) < r (x + (2*k+1)*t + t) := by
  let d := (2*k+1)*t
  have hd : t ≤ d := by unfold d; nlinarith
  have h₁ := rigid197 h x t ht ha k hb
  have h₂ := h x (x+d) (x+2*d) ha (by omega) (by omega) hb (by omega)
  have he : d = 2*(k*t) + t := by unfold d; ring
  have h₃ := parity197 h x t ht ha k (by omega)
  have h₄ := h (x+2*(k*t)) (x+d) (x+d+t)
    (by omega) (by omega) (by omega) (by omega) (by omega)
  rw [show x + 2*(k*t) + t = x+d by omega] at h₃
  unfold d at h₂ h₃ h₄
  omega

private theorem mismatch197 {r : ℕ → ℕ} {a b : ℕ}
    (h : turns197 r a b) (x k : ℕ) (ha : a ≤ x)
    (hb : x + 2*((2*k+1)*2) ≤ b)
    (hr : r (x+2*((2*k+1)*2)-1) < r x)
    (hp : r (x+(2*k+1)*2) < r (x+(2*k+1)*2+1)) :
    r (x+(2*k+1)*2) < r (x+(2*k+1)*2+2) := by
  have h₁ := right197 h (x+1) 1 (by decide) (by omega) (2*k) (by omega)
  rw [show x + 1 + (2*(2*k)+1)*1 = x+(2*k+1)*2 by omega,
      show x + 1 + 2*((2*(2*k)+1)*1) = x+2*((2*k+1)*2)-1 by omega] at h₁
  have h₂ := h x (x+(2*k+1)*2) (x+2*((2*k+1)*2)) ha (by omega)
    (by omega) hb (by omega)
  have h₃ := right197 h x 2 (by decide) ha k hb
  omega

/-- The last four points cannot all precede the first four in a long interval. -/
theorem noBlock197 {r : ℕ → ℕ} {a b : ℕ}
    (h : turns197 r a b) (x k : ℕ) (ha : a ≤ x)
    (hb : x + 8*k + 7 ≤ b)
    (hr : ∀ i ≤ 3, r (x+8*k+3+i) < r (x+i)) : False := by
  let y := x + (2*k+1)*2
  have h₁ (i : ℕ) (hi : i ≤ 3) (hp : r (y+i) < r (y+i+1)) :
      r (y+i) < r (y+i+2) := by
    have hf := hr i hi
    rw [show x+8*k+3+i = x+i+2*((2*k+1)*2)-1 by omega] at hf
    rw [show y+i = x+i+(2*k+1)*2 by unfold y; omega] at hp ⊢
    exact mismatch197 h (x+i) k (by omega) (by omega) hf hp
  obtain ⟨i,hi,hp⟩ : ∃ i ≤ 1, r (y+i) < r (y+i+1) := by
    have hv := h y (y+1) (y+2) (by omega) (by omega) (by omega) (by omega) (by omega)
    rcases hv with h'|h'
    · exact ⟨1, by omega, h'.2⟩
    · exact ⟨0, by omega, h'.1⟩
  have h₂ := (step197 h (y+i) 1 (by omega) (by omega) (by omega)).mp hp
  have h₃ := h₁ i (by omega) hp
  rw [show y+i+2*1 = y+(i+2) by omega, show y+i+3*1 = y+(i+2)+1 by omega] at h₂
  have h₄ := h₁ (i+2) (by omega) h₂
  have h₅ := h (y+i) (y+(i+2)) (y+(i+2)+2) (by omega)
    (by omega) (by omega) (by omega) (by omega)
  rw [show y+i+2=y+(i+2) by omega] at h₃
  omega

/-- A finite block of anchors of one color rules out a late monochromatic
interval extending almost to twice its starting point. -/
theorem anchor197 {r : ℕ → ℕ} {c : ℕ → Bool}
    (ht : ∀ x y z : ℕ, x < y → y < z → x + z = 2*y → c x = c y → c y = c z →
      (r y < r x ∧ r y < r z) ∨ (r x < r y ∧ r z < r y))
    {col : Bool} {a u v : ℕ}
    (ha : ∀ x, a ≤ x → x ≤ a+10 → c x = col)
    (hr : ∀ x ≤ a+10, ∀ y ≥ u, r x < r y)
    (hu : a+11 ≤ u) (hv : 2*u+4 ≤ v+a)
    (hm : ∀ x, u ≤ x → x ≤ v → c x = col) : False := by
  let k := (u-a-3)/8
  have h₁ : turns197 r u v := by
    intro x y z hx hxy hyz hz he
    exact ht x y z hxy hyz he
      ((hm x hx (by omega)).trans (hm y (by omega) (by omega)).symm)
      ((hm y (by omega) (by omega)).trans (hm z (by omega) hz).symm)
  refine noBlock197 h₁ u k le_rfl (by omega) ?_
  intro i hi
  let x := u-(8*k+3)+i
  have hx := ha x (by omega) (by omega)
  have hy := hm (u+i) (by omega) (by omega)
  have hz := hm (u+8*k+3+i) (by omega) (by omega)
  have hh := ht x (u+i) (u+8*k+3+i) (by omega) (by omega) (by omega)
    (hx.trans hy.symm) (hy.trans hz.symm)
  have hr' := hr x (by omega) (u+i) (by omega)
  omega

/-- In each fixed progression, all sufficiently late intervals [u, 2u − M]
must meet both colors, for any fixed M. Stated here in progression coordinates. -/
theorem inShortInterval197 {r : ℕ → ℕ} {c : ℕ → Bool} (hr : Function.Injective r)
    (ht : ∀ x y z : ℕ, x < y → y < z → x + z = 2*y → c x = c y → c y = c z →
      (r y < r x ∧ r y < r z) ∨ (r x < r y ∧ r z < r y))
    (M : ℕ) (col : Bool) :
    ∃ N : ℕ, ∀ u ≥ N, ∃ y, u ≤ y ∧ y ≤ 2*u-M ∧ c y = col := by
  by_contra! h
  obtain ⟨a, ha, h₁⟩ := h (M+10)
  let R := (Finset.Iic (a+10)).sup r
  obtain ⟨K, hK⟩ := ((Set.finite_Iic R).preimage hr.injOn).bddAbove
  obtain ⟨u, hu, h₂⟩ := h (K+a+11)
  refine anchor197 ht (col := !col) (a := a) (u := u) (v := 2*u-M)
    ?_ ?_ (by omega) (by omega) ?_
  · intro x hx hx'
    have h₃ := h₁ x hx (by omega)
    cases col <;> simp_all only [Bool.not_true, Bool.not_false, Bool.not_eq_true, Bool.not_eq_false]
  · intro x hx y hy
    have hxR : r x ≤ R := Finset.le_sup (Finset.mem_Iic.mpr hx)
    refine lt_of_le_of_lt hxR (lt_of_not_ge fun hle ↦ ?_)
    have hyK : y ≤ K := hK (show y ∈ r ⁻¹' Set.Iic R from hle)
    omega
  · intro y hy hy'
    have h₃ := h₂ y hy hy'
    cases col <;> simp_all only [Bool.not_true, Bool.not_false, Bool.not_eq_true, Bool.not_eq_false]

/-- In every fixed arithmetic progression, both colors eventually occur
in each interval of indices from u to 2u − M, for arbitrary fixed M. -/
theorem eventualTwo197 {r : ℕ → ℕ} {c : ℕ → Bool}
    (hr : Function.Injective r)
    (ht : ∀ x y z : ℕ, x < y → y < z → x + z = 2*y → c x = c y → c y = c z →
      (r y < r x ∧ r y < r z) ∨ (r x < r y ∧ r z < r y))
    (a d : ℕ) (hd : 0 < d) (M : ℕ) (col : Bool) :
    ∃ N : ℕ, ∀ u ≥ N, ∃ y, u ≤ y ∧ y ≤ 2*u-M ∧ c (a+d*y) = col := by
  let f (i : ℕ) := a + d*i
  have hf : StrictMono f := fun _ _ hij ↦ Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left hij hd) a
  refine inShortInterval197 (c := c ∘ f) (hr.comp hf.injective) ?_ M col
  intro x y z hxy hyz heq hx hy
  refine ht _ _ _ (hf hxy) (hf hyz) ?_ hx hy
  unfold f
  nlinarith [congrArg (fun t ↦ d*t) heq]

/-- Necessary condition on a hypothetical partition from Erdős 197. -/
theorem necessary197
    (h : ∃ A B : Set ℕ, IsCompl A B ∧
      (∃ f : ℕ ≃ A, ¬ HasMonotoneAP (Subtype.val ∘ f) 3) ∧
      (∃ g : ℕ ≃ B, ¬ HasMonotoneAP (Subtype.val ∘ g) 3)) :
    ∃ c : ℕ → Bool,
      (∀ a d : ℕ, 0 < d → ∀ (M : ℕ) (col : Bool),
        ∃ N : ℕ, ∀ u ≥ N, ∃ y, u ≤ y ∧ y ≤ 2*u-M ∧ c (a+d*y) = col) ∧
      (∀ col : Bool, ∀ N M : ℕ, ∃ y > N, c y = col ∧ M < y ∧
        ∀ x ≤ M, c x = col → c (2*y-x) ≠ col) := by
  obtain ⟨c, r, hr, hu, ht⟩ := ranking197 h
  refine ⟨c, eventualTwo197 hr ht, ?_⟩
  intro col N M
  obtain ⟨y,hy,hc,hm,-,he,hf⟩ := reflect197 hr hu ht col N M
  exact ⟨y, hy, hc, hm, fun x hx hcx ↦ hf x (by omega) hcx (he x hx)⟩
end OpenProblemsAttempt
