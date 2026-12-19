import FormalConjectures.ErdosProblems.«741»

/-!
# Lower density and monochromatic sumsets

We construct stages with growing bases s = 2t. A stage contains t² special
numbers indexed by (r,v), called hubs. For each possible coloring of the
indices, reserve one digit and a corresponding interval of fillers. At that
digit each majority hub has value 2v and the other hubs have value zero.

The sum of a filler and a majority hub determines r by the lowest digit
and v by the reserved digit, even if there is a carry. This gives an
injection large enough to force lower density at least 1/512 globally.

For any actual partition, use the interval reserved for its induced coloring.
Sums for the opposite color lie in a short initial segment or in two narrow
digit bands. Their density at this endpoint is at most 3/t, including all
contributions from earlier stages. As t grows, the two parts cannot both
have sumsets of positive lower density.
-/

open scoped Pointwise
namespace OpenProblemsAttempt

set_option maxHeartbeats 1000000

private def dg (s w z : ℕ) : ℕ := (z / w) % s

private structure Frame (B t s M n : ℕ) where
  hb : 0 < B
  ht : 2 ≤ t
  hs : s = 2*t
  big : B*s < M
  w : ℕ → ℕ
  period : ∀ i < n, w i * s ∣ M
  ws : ∀ i < n, B*s < w i
  wdiv : ∀ i < n, B*s ∣ w i
  T : ℕ → Set (Fin t × Fin t)
  card : ∀ i < n, t*t ≤ 2*(T i).ncard
  choose : ∀ c : Fin t × Fin t → Bool, ∃ i < n, ∃ b : Bool, ∀ h, c h = b → h ∉ T i
  H : Fin t × Fin t → ℕ
  ineq : ∀ h, B ≤ H h ∧ H h < M
  dvd : ∀ h, B ∣ H h
  root : ∀ h, dg s B (H h) = h.1.val
  active : ∀ i < n, ∀ h ∈ T i, dg s (w i) (H h) = 2*h.2.val
  passive : ∀ i < n, ∀ h, h ∉ T i → dg s (w i) (H h) = 0

private theorem encodeDigits (s B n : ℕ) (hs : 2 ≤ s) (hB : 0 < B)
    (f : ℕ → ℕ) (hf : ∀ i, f i < s) :
    ∃ z : ℕ, z < B * s^n ∧ z % B = 0 ∧ ∀ i < n, (z / (B * s^i)) % s = f i := by
  have hpos : 0 < s := by omega
  have aux : ∃ y : ℕ, y < s^n ∧ ∀ i < n, (y / s^i) % s = f i := by
    induction n generalizing f with
    | zero =>
      exact ⟨0, by simp, by simp⟩
    | succ n ih =>
      obtain ⟨y, hy, he⟩ := ih (fun i => f (i+1)) (fun i => hf (i+1))
      refine ⟨f 0 + s*y, ?_, ?_⟩
      · rw [pow_succ']
        have h := Nat.mul_le_mul_left s (show y + 1 ≤ s^n from hy)
        rw [Nat.mul_succ] at h
        have := hf 0
        omega
      · intro i hi
        cases i with
        | zero =>
          rw [pow_zero, Nat.div_one, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hf 0)]
        | succ i =>
          rw [pow_succ', ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ hpos,
            Nat.div_eq_of_lt (hf 0), zero_add]
          exact he i (by omega)
  obtain ⟨y, hy, he⟩ := aux
  refine ⟨B*y, Nat.mul_lt_mul_of_pos_left hy hB, Nat.mod_eq_zero_of_dvd (dvd_mul_right _ _), ?_⟩
  intro i hi
  rw [Nat.mul_div_mul_left _ _ hB]
  exact he i hi

/-- One of the two color classes occupies at least half the square. -/
private theorem chooseMajority {t : ℕ} (c : Fin t × Fin t → Bool) :
    ∃ T : Set (Fin t × Fin t), t*t ≤ 2*T.ncard ∧
      ∃ b : Bool, ∀ h, c h = b → h ∉ T := by
  classical
  let U : Finset (Fin t × Fin t) := Finset.univ
  let A := U.filter (fun h => c h = true)
  let C := U.filter (fun h => ¬c h = true)
  have ha : A.card + C.card = U.card :=
    Finset.card_filter_add_card_filter_not (s := U) (fun h => c h = true)
  have hu : U.card = t*t := by simp [U, Fintype.card_prod]
  by_cases h : t*t ≤ 2*A.card
  · refine ⟨(A : Set (Fin t × Fin t)), by rw [Set.ncard_coe_finset]; exact h, false, ?_⟩
    intro x hx hxA
    have hc := (Finset.mem_filter.mp hxA).2
    exact Bool.false_ne_true (hx.symm.trans hc)
  · refine ⟨(C : Set (Fin t × Fin t)), by rw [Set.ncard_coe_finset]; omega, true, ?_⟩
    intro x hx hxC
    exact (Finset.mem_filter.mp hxC).2 hx

/-- Reserve one digit for every possible coloring of the square. -/
private theorem frame_exists (B t : ℕ) (hB : 0 < B) (ht : 2 ≤ t) :
    ∃ s M n : ℕ, Nonempty (Frame B t s M n) := by
  classical
  let s := 2*t
  have hs : 2 ≤ s := by omega
  let n := Fintype.card (Fin t × Fin t → Bool)
  let e : (Fin t × Fin t → Bool) ≃ Fin n := Fintype.equivFin _
  let color (i : ℕ) : Fin t × Fin t → Bool :=
    if hi : i < n then e.symm ⟨i,hi⟩ else fun _ => false
  let T (i : ℕ) := (chooseMajority (color i)).choose
  have hT (i : ℕ) : t*t ≤ 2*(T i).ncard ∧
      ∃ b : Bool, ∀ h, color i h = b → h ∉ T i :=
    (chooseMajority (color i)).choose_spec
  let g (h : Fin t × Fin t) (j : ℕ) : ℕ :=
    if j = 0 then h.1.val else if j = 1 then 1 else
      if h ∈ T (j-2) then 2*h.2.val else 0
  have hg (h : Fin t × Fin t) (j : ℕ) : g h j < s := by
    have := h.1.isLt
    have := h.2.isLt
    unfold g
    split_ifs <;> omega
  let H (h : Fin t × Fin t) := (encodeDigits s B (n+3) hs hB (g h) (hg h)).choose
  have hH (h : Fin t × Fin t) : H h < B*s^(n+3) ∧ H h % B = 0 ∧
      ∀ i < n+3, H h / (B*s^i) % s = g h i :=
    (encodeDigits s B (n+3) hs hB (g h) (hg h)).choose_spec
  have hpow (i : ℕ) (hi : 1 < i) : B*s < B*s^i := by
    simpa only [pow_one] using Nat.mul_lt_mul_of_pos_left
      (Nat.pow_lt_pow_right (show 1 < s by omega) hi) hB
  refine ⟨s, B*s^(n+3), n, ⟨⟨hB, ht, rfl, hpow _ (by omega), fun i => B*s^(i+2),
    ?_, ?_, ?_, T, fun i _ => (hT i).1, ?_, H, ?_,
    fun h => Nat.dvd_of_mod_eq_zero (hH h).2.1, ?_, ?_, ?_⟩⟩⟩
  · intro i hi
    rw [mul_assoc, ← pow_succ]
    exact Nat.mul_dvd_mul_left _ (Nat.pow_dvd_pow s (by omega))
  · intro i _
    exact hpow (i+2) (by omega)
  · intro i _
    exact Nat.mul_dvd_mul_left B (dvd_pow_self s (by omega : i+2 ≠ 0))
  · intro c
    have he : color (e c).val = c := by
      unfold color
      rw [dif_pos (e c).isLt]
      exact e.symm_apply_apply c
    refine ⟨(e c).val, (e c).isLt, ?_⟩
    have hu := (hT (e c).val).2
    rwa [he] at hu
  · intro h
    refine ⟨?_, (hH h).1⟩
    by_contra! hlt
    have hsmall : H h < B*s := hlt.trans_le (Nat.le_mul_of_pos_right B (by omega : 0 < s))
    have hd := (hH h).2.2 1 (by omega)
    rw [pow_one, Nat.div_eq_of_lt hsmall, Nat.zero_mod] at hd
    simp [g] at hd
  · intro h
    simpa only [dg, pow_zero, mul_one, g, if_true] using (hH h).2.2 0 (by omega)
  · intro i hi h hm
    simpa [dg, g, hm] using (hH h).2.2 (i+2) (by omega)
  · intro i hi h hm
    simpa [dg, g, hm] using (hH h).2.2 (i+2) (by omega)

/-- Moving forward by whole periods does not change the selected digit. -/
private theorem dg_shift {s w a : ℕ} (hw : 0 < w) (ha : w*s ∣ a) (z : ℕ) :
    dg s w (a+z) = dg s w z := by
  obtain ⟨k, rfl⟩ := ha
  unfold dg
  rw [add_comm, mul_assoc, Nat.add_mul_div_left _ _ hw, Nat.add_mul_mod_self_left]

private theorem dg_zero {s w z : ℕ} (hz : z < w) : dg s w z = 0 := by
  simp [dg, Nat.div_eq_of_lt hz]

private theorem dg_carry {s w a b : ℕ} (hlt : dg s w a + dg s w b + 1 < s) :
    dg s w a + dg s w b ≤ dg s w (a+b) ∧
    dg s w (a+b) ≤ dg s w a + dg s w b + 1 := by
  have h₁ : a/w + b/w ≤ (a+b)/w := Nat.div_add_div_le_add_div
  have h₂ := Nat.add_div_le_div_add_div_add_one a b w
  obtain ⟨k, hk, he⟩ : ∃ k : ℕ, k ≤ 1 ∧ (a+b)/w = a/w + b/w + k :=
    ⟨(a+b)/w - (a/w + b/w), by omega, by omega⟩
  have hk' : k < s := by omega
  unfold dg at *
  rw [he, Nat.add_mod, Nat.mod_eq_of_lt hk', Nat.add_mod (a/w) (b/w),
    Nat.mod_eq_of_lt (by omega : a/w%s + b/w%s < s),
    Nat.mod_eq_of_lt (by omega : a/w%s + b/w%s + k < s)]
  omega

private theorem dg_exact {s w a b : ℕ} (hb : w ∣ b)
    (hlt : dg s w a + dg s w b < s) :
    dg s w (a+b) = dg s w a + dg s w b := by
  unfold dg at *
  rw [Nat.add_div_of_dvd_left hb, Nat.add_mod, Nat.mod_eq_of_lt hlt]

private def band (s w a E : ℕ) : Set ℕ :=
  {z : ℕ | z < E ∧ a ≤ dg s w z ∧ dg s w z < a+2}

private theorem band_finite (s w a E : ℕ) : (band s w a E).Finite :=
  (Set.finite_Iio E).subset fun _ h => h.1

private theorem band_bound (s w a E : ℕ) (hs : 0 < s) (hw : 0 < w)
    (hd : w*s ∣ E) : s * (band s w a E).ncard ≤ 2 * E := by
  obtain ⟨u, rfl⟩ := hd
  let codomain := Set.Iio u ×ˢ Set.Iio w ×ˢ Set.Ico a (a+2)
  have hb : (band s w a (w*s*u)).ncard ≤ codomain.ncard := by
    apply Set.ncard_le_ncard_of_injOn (fun z => (z/(w*s), z%w, dg s w z))
    · intro z hz
      exact ⟨(Nat.div_lt_iff_lt_mul (mul_pos hw hs)).mpr
        (by rw [mul_comm u]; exact hz.1), Nat.mod_lt z hw, hz.2⟩
    · intro x _ y _ he
      simp only [Prod.mk.injEq, dg, ← Nat.div_div_eq_div_mul] at he
      obtain ⟨h1,h2,h3⟩ := he
      have h4 := Nat.mod_add_div (x/w) s
      rw [h1, h3] at h4
      have h5 := Nat.mod_add_div (y/w) s
      have h6 := Nat.mod_add_div x w
      rw [h2, show x/w = y/w by omega] at h6
      have h7 := Nat.mod_add_div y w
      omega
  have hc : codomain.ncard = u*(w*2) := by simp [codomain, Set.ncard_prod]
  rw [hc] at hb
  exact (Nat.mul_le_mul_left s hb).trans_eq (by ring)

/-- At the end E of one interval, sums of two old elements are negligible.
All other sums of the losing color are confined to two narrow digit bands. -/
private theorem sparse_bound {B s t w D E : ℕ} (hb : 0 < B) (hw : 0 < w)
    (hs : s = 2*t) (ht : 2 ≤ t) (he : E = D*s) (hd : B*s ∣ E) (hd' : w*s ∣ E)
    (X : Set ℕ)
    (h1 : ∀ z ∈ X, z < E → dg s B z = 1 ∨ dg s w z = 0)
    (h2 : ∀ z ∈ X, D ≤ z → z < E → dg s B z = 1 ∧ dg s w z = 0) :
    t * ((X+X) ∩ Set.Iio E).ncard ≤ 3*E := by
  let R := band s B 2 E
  let U := band s w 0 E
  have aux (x y : ℕ) (hx : x ∈ X) (hy : y ∈ X) (hx' : D ≤ x) (hlt : x+y < E) :
      x+y ∈ R ∪ U := by
    obtain ⟨hxb, hxw⟩ := h2 x hx hx' (by omega)
    rcases h1 y hy (by omega) with hyb | hyw
    · have h := dg_carry (s := s) (w := B) (a := x) (b := y) (by omega)
      exact Or.inl ⟨hlt, by omega, by omega⟩
    · have h := dg_carry (s := s) (w := w) (a := x) (b := y) (by omega)
      exact Or.inr ⟨hlt, by omega, by omega⟩
  have hsub : (X+X) ∩ Set.Iio E ⊆ Set.Iio (2*D) ∪ (R ∪ U) := by
    rintro _ ⟨⟨x,hx,y,hy,rfl⟩, hlt⟩
    change x+y < E at hlt
    by_cases hx' : D ≤ x
    · exact Or.inr (aux x y hx hy hx' hlt)
    by_cases hy' : D ≤ y
    · exact Or.inr (by change x+y ∈ R ∪ U; rw [add_comm]; exact aux y x hy hx hy' (by omega))
    exact Or.inl (show x+y < 2*D by omega)
  have hf := (Set.finite_Iio (2*D)).union ((band_finite s B 2 E).union (band_finite s w 0 E))
  have hc := ((Set.ncard_le_ncard hsub hf).trans <| Set.ncard_union_le _ _).trans
    (Nat.add_le_add_left (Set.ncard_union_le R U) _)
  rw [Set.ncard_Iio_nat] at hc
  have hR : s*R.ncard ≤ 2*E := band_bound _ _ _ _ (by omega) hb hd
  have hU : s*U.ncard ≤ 2*E := band_bound _ _ _ _ (by omega) hw hd'
  have hmul := Nat.mul_le_mul_left s hc
  rw [hs] at hR hU hmul he
  nlinarith only [hR, hU, hmul, he]

/-- Enumerate positions with root digit one in the first w places of each period. -/
private def lowPlace (B s j r : ℕ) : ℕ := B*(s*j+1)+r

private theorem low_digit {B s j r : ℕ} (hb : 0 < B) (hs : 1 < s) (hr : r < B) :
    dg s B (lowPlace B s j r) = 1 := by
  unfold dg lowPlace
  rw [add_comm, Nat.add_mul_div_left _ _ hb, Nat.div_eq_of_lt hr, zero_add,
    add_comm (s*j), Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hs]

private theorem low_lt {B s j r J : ℕ} (hs : 1 < s) (hj : j < J) (hr : r < B) :
    lowPlace B s j r < B*s*J := by
  have h : s*j+2 ≤ s*J := by
    have h := Nat.mul_le_mul_left s hj
    rw [Nat.mul_succ] at h
    omega
  unfold lowPlace
  nlinarith only [Nat.mul_le_mul_left B h, hr]

private theorem low_inj {B s j r j' r' : ℕ} (hb : 0 < B) (hs : 0 < s)
    (hr : r < B) (hr' : r' < B)
    (he : lowPlace B s j r = lowPlace B s j' r') : j = j' ∧ r = r' := by
  have hm := congrArg (fun z => z % B) he
  change (B*(s*j+1)+r)%B = (B*(s*j'+1)+r')%B at hm
  rw [add_comm _ r, add_comm _ r', Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt hr, Nat.mod_eq_of_lt hr'] at hm
  refine ⟨?_, hm⟩
  subst r'
  unfold lowPlace at he
  exact Nat.eq_of_mul_eq_mul_left hs (Nat.add_right_cancel
    (Nat.eq_of_mul_eq_mul_left hb (Nat.add_right_cancel he)))

private def posn (B s w D : ℕ) (v : ℕ × ℕ × ℕ) : ℕ :=
  D + (w*s*v.1 + lowPlace B s v.2.1 v.2.2)

private def box (K J B : ℕ) := Set.Iio K ×ˢ Set.Iio J ×ˢ Set.Iio B

private theorem posn_ok {B s w D K J : ℕ}
    (hb : 0 < B) (hs : 1 < s) (hw : w = B*s*J) (hD : w*s ∣ D)
    {v : ℕ × ℕ × ℕ} (hv : v ∈ box K J B) :
    D ≤ posn B s w D v ∧ posn B s w D v < D+w*s*K ∧
      dg s B (posn B s w D v) = 1 ∧ dg s w (posn B s w D v) = 0 := by
  rcases v with ⟨k,j,r⟩
  obtain ⟨hk,hj,hr⟩ : k < K ∧ j < J ∧ r < B := hv
  have hl : lowPlace B s j r < w := by rw [hw]; exact low_lt hs hj hr
  have hw' : 0 < w := by omega
  have hbs : B*s ∣ w*s := dvd_mul_of_dvd_left (by rw [hw]; exact dvd_mul_right _ _) _
  have hlt : lowPlace B s j r < w*s :=
    hl.trans_le (Nat.le_mul_of_pos_right _ (by omega))
  change D ≤ D + (w*s*k + lowPlace B s j r) ∧ _
  refine ⟨Nat.le_add_right _ _, ?_, ?_, ?_⟩
  · have h := Nat.mul_le_mul_left (w*s) hk
    rw [Nat.mul_succ] at h
    change D + (w*s*k + lowPlace B s j r) < _
    omega
  · change dg s B (D + (w*s*k + lowPlace B s j r)) = 1
    rw [dg_shift hb (hbs.trans hD), dg_shift hb (dvd_mul_of_dvd_left hbs _)]
    exact low_digit hb hs hr
  · change dg s w (D + (w*s*k + lowPlace B s j r)) = 0
    rw [dg_shift hw' hD, dg_shift hw' (dvd_mul_right _ _)]
    exact dg_zero hl

private theorem posn_inj {B s w D K J : ℕ} (hb : 0 < B) (hs : 1 < s) (hw : w = B*s*J) :
    Set.InjOn (posn B s w D) (box K J B) := by
  rintro ⟨k,j,r⟩ hv ⟨k',j',r'⟩ hv' he
  obtain ⟨_,hj,hr⟩ : k < K ∧ j < J ∧ r < B := hv
  obtain ⟨_,hj',hr'⟩ : k' < K ∧ j' < J ∧ r' < B := hv'
  have hl : lowPlace B s j r < w := by rw [hw]; exact low_lt hs hj hr
  have hl' : lowPlace B s j' r' < w := by rw [hw]; exact low_lt hs hj' hr'
  have hw' : 0 < w := by omega
  have hw0 : w ≤ w*s := Nat.le_mul_of_pos_right _ (by omega)
  change D + (w*s*k + lowPlace B s j r) = D + (w*s*k' + lowPlace B s j' r') at he
  have hk := congrArg (fun z => z % (w*s)) (Nat.add_left_cancel he)
  change (w*s*k + lowPlace B s j r)%(w*s) = (w*s*k' + lowPlace B s j' r')%(w*s) at hk
  rw [add_comm (w*s*k), add_comm (w*s*k'), Nat.add_mul_mod_self_left,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hl.trans_le hw0),
    Nat.mod_eq_of_lt (hl'.trans_le hw0)] at hk
  obtain ⟨rfl, rfl⟩ := low_inj hb (by omega) hr hr' hk
  have hk' : k = k' := Nat.eq_of_mul_eq_mul_left (show 0 < w*s by positivity)
    (Nat.add_right_cancel (Nat.add_left_cancel he))
  rw [hk']

variable {B t s M n : ℕ}

private theorem active_inj (F : Frame B t s M n) {i : ℕ} (hi : i < n)
    {a b : ℕ} {h g : Fin t × Fin t}
    (hh : h ∈ F.T i) (hg : g ∈ F.T i)
    (ha : dg s B a = 1) (hb : dg s B b = 1)
    (ha' : dg s (F.w i) a = 0) (hb' : dg s (F.w i) b = 0)
    (he : a + F.H h = b + F.H g) : h = g := by
  have hs := F.hs
  have h1 := h.1.isLt
  have h2 := h.2.isLt
  have g1 := g.1.isLt
  have g2 := g.2.isLt
  have hr := congrArg (dg s B) he
  rw [dg_exact (F.dvd h) (by rw [ha, F.root]; omega),
    dg_exact (F.dvd g) (by rw [hb, F.root]; omega),
    F.root, F.root, ha, hb] at hr
  have hx := F.active i hi h hh
  have hy := F.active i hi g hg
  have hhi := dg_carry (s := s) (w := F.w i) (a := a) (b := F.H h) (by omega)
  have hgi := dg_carry (s := s) (w := F.w i) (a := b) (b := F.H g) (by omega)
  rw [he] at hhi
  exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

/-- In every long enough prefix of the current block, the active hubs
produce distinct sums with the enumerated positions. -/
private theorem dense_block (F : Frame B t s M n) {i : ℕ} (hi : i < n)
    {D E x : ℕ} (hM : 8*M ≤ D) (hm : M ∣ D) (hx : 2*D ≤ x) (hx' : x ≤ E)
    (S : Set ℕ) (hhub : ∀ h, F.H h ∈ S)
    (hblock : ∀ z, D ≤ z → z < E → dg s B z = 1 → dg s (F.w i) z = 0 → z ∈ S) :
    x ≤ 64 * ((S+S) ∩ Set.Iio x).ncard := by
  let w := F.w i
  let P := w*s
  let K := x/(4*P)
  have hs := F.hs
  have ht := F.ht
  have hb := F.hb
  have hm0 : 0 < M := by have := F.big; omega
  have hw0 : 0 < w := by have := F.ws i hi; unfold w; omega
  have hp : 0 < P := mul_pos hw0 (by omega)
  have hpM : P ≤ M := Nat.le_of_dvd hm0 (F.period i hi)
  have hpD : w*s ∣ D := (F.period i hi).trans hm
  obtain ⟨J,hJ⟩ : B*s ∣ w := F.wdiv i hi
  have hx1 : D + w*s*K + M ≤ x := by
    have h : 4*P*K ≤ x := Nat.mul_div_le _ _
    unfold P at h
    nlinarith only [h,hM,hx]
  have hx2 : x ≤ 8*P*K := by
    have he : x%(4*P)+4*P*K = x := Nat.mod_add_div _ _
    have hl := Nat.mod_lt x (show 0 < 4*P by omega)
    nlinarith only [he, hl, hpM, hM, hx]
  let A := box K J B ×ˢ F.T i
  have bound : A.ncard ≤ ((S+S) ∩ Set.Iio x).ncard := by
    apply Set.ncard_le_ncard_of_injOn (fun v => posn B s w D v.1 + F.H v.2)
    · intro v hv
      obtain ⟨hl,hu,h1,h2⟩ := posn_ok hb (by omega : 1 < s) hJ hpD hv.1
      have h3 := (F.ineq v.2).2
      exact ⟨⟨_,hblock _ hl (by omega) h1 h2, _,hhub v.2,rfl⟩, by
        show posn B s w D v.1 + F.H v.2 < x
        omega⟩
    · rintro ⟨v,h⟩ ⟨hv,hh⟩ ⟨u,g⟩ ⟨hu,hg⟩ he
      obtain ⟨_,_,h1,h2⟩ := posn_ok hb (by omega : 1 < s) hJ hpD hv
      obtain ⟨_,_,h3,h4⟩ := posn_ok hb (by omega : 1 < s) hJ hpD hu
      have heq : h = g := active_inj F hi hh hg h1 h3 h2 h4 he
      subst g
      change posn B s w D v + F.H h = posn B s w D u + F.H h at he
      exact Prod.ext (posn_inj hb (by omega : 1 < s) hJ hv hu (Nat.add_right_cancel he)) rfl
  simp only [A, box, Set.ncard_prod, Set.ncard_Iio_nat] at bound
  have hT := Nat.mul_le_mul_left (K*(J*B)) (F.card i hi)
  change x ≤ 8*(w*s)*K at hx2
  rw [hJ,hs] at hx2
  nlinarith only [bound, hT, hx2]

private def stopAt (M s i : ℕ) := 8*M*s^i

private theorem stop_succ (M s i : ℕ) :
    stopAt M s (i+1) = stopAt M s i * s := by
  simp only [stopAt, pow_succ, mul_assoc]

private theorem stop_mono {s : ℕ} (hs : 1 ≤ s) (M : ℕ) :
    Monotone (stopAt M s) :=
  fun _ _ he => Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hs he)

private theorem stop_lb (F : Frame B t s M n) (i : ℕ) :
    8*M ≤ stopAt M s i := by
  have hs := F.hs
  have ht := F.ht
  simpa [stopAt] using stop_mono (by omega : 1 ≤ s) M (Nat.zero_le i)

private theorem stop_dvd (M s i : ℕ) : M ∣ stopAt M s i :=
  dvd_mul_of_dvd_left (dvd_mul_left _ _) _

private theorem BM (F : Frame B t s M n) : B ≤ M := by
  have hs := F.hs
  have ht := F.ht
  exact (Nat.le_mul_of_pos_right B (by omega : 0 < s)).trans F.big.le

/-- The stage has an initial dense interval, a finite set of hubs, and
fillers whose prescribed digits are local to their own block. -/
private def stage (F : Frame B t s M n) : Set ℕ :=
  {z | B ≤ z ∧ z < stopAt M s n ∧
    (z ≤ B*s ∨ (∃ h, F.H h = z) ∨
      (dg s B z = 1 ∧ ∀ i < n, stopAt M s i ≤ z → z < stopAt M s (i+1) →
        dg s (F.w i) z = 0))}

private theorem hub_mem (F : Frame B t s M n) (h : Fin t × Fin t) :
    F.H h ∈ stage F := by
  have hm := stop_lb F n
  have hh := F.ineq h
  exact ⟨hh.1, by omega, Or.inr (Or.inl ⟨h,rfl⟩)⟩

private theorem block_mem (F : Frame B t s M n) {i : ℕ} (hi : i < n)
    (z : ℕ) (h1 : stopAt M s i ≤ z) (h2 : z < stopAt M s (i+1))
    (hr : dg s B z = 1) (hw : dg s (F.w i) z = 0) : z ∈ stage F := by
  have hs := F.hs
  have ht := F.ht
  have hmono := stop_mono (by omega : 1 ≤ s) M
  have hm := stop_lb F i
  have hb := BM F
  refine ⟨by omega, h2.trans_le (hmono hi), Or.inr (Or.inr ⟨hr, ?_⟩)⟩
  intro j _ hj hj'
  rcases lt_trichotomy i j with h | h | h
  · exact (not_lt_of_ge ((hmono h).trans hj) h2).elim
  · rwa [← h]
  · exact (not_lt_of_ge ((hmono h).trans h1) hj').elim

private theorem initial_mem (F : Frame B t s M n) (z : ℕ)
    (hz : 2*B ≤ z) (hz' : z < stopAt M s 0) : z ∈ stage F + stage F := by
  have hb := F.hb
  have hs := F.hs
  have ht := F.ht
  have hmono := stop_mono (by omega : 1 ≤ s) M
  have hlarge := hz'.trans_le (hmono (Nat.zero_le n))
  let j := (z/B-2)%s
  let k := (z/B-2)/s
  have hq : 2 ≤ z/B := (Nat.le_div_iff_mul_le hb).mpr hz
  have hj : j < s := Nat.mod_lt _ (by omega)
  have hj' : j + s*k = z/B-2 := Nat.mod_add_div _ _
  have hspl : j+1+(s*k+1) = z/B := by omega
  have he : B*(j+1) + lowPlace B s k (z%B) = z := by
    unfold lowPlace
    rw [← add_assoc, ← mul_add, hspl, Nat.div_add_mod]
  have hb1 : B ≤ B*(j+1) := Nat.le_mul_of_pos_right _ (by omega)
  have hb2 : B*(j+1) ≤ B*s := Nat.mul_le_mul_left _ hj
  have hlow : B ≤ lowPlace B s k (z%B) := by
    unfold lowPlace
    exact (Nat.le_mul_of_pos_right B (by omega : 0 < s*k+1)).trans (Nat.le_add_right _ _)
  refine ⟨B*(j+1), ⟨hb1, by omega, Or.inl hb2⟩, lowPlace B s k (z%B), ⟨hlow, by omega, Or.inr (Or.inr ⟨?_,?_⟩)⟩, he⟩
  · exact low_digit hb (by omega) (Nat.mod_lt _ hb)
  · intro i _ hi _
    have := hmono (Nat.zero_le i)
    omega

private theorem initial_count (F : Frame B t s M n) {x : ℕ}
    (h1 : 4*B ≤ x) (h2 : x ≤ stopAt M s 0) :
    x ≤ 2 * ((stage F + stage F) ∩ Set.Iio x).ncard := by
  have hsub : Set.Ico (2*B) x ⊆ (stage F + stage F) ∩ Set.Iio x :=
    fun z hz => ⟨initial_mem F z hz.1 (hz.2.trans_le h2), hz.2⟩
  have h := Set.ncard_le_ncard hsub ((Set.finite_Iio x).subset Set.inter_subset_right)
  rw [Set.ncard_Ico_nat] at h
  omega

private theorem stage_block (F : Frame B t s M n) {i x : ℕ} (hi : i < n)
    (hl : 2*stopAt M s i ≤ x) (hu : x ≤ stopAt M s (i+1)) :
    x ≤ 64 * ((stage F + stage F) ∩ Set.Iio x).ncard :=
  dense_block F hi (stop_lb F i) (stop_dvd _ _ _) hl hu (stage F) (hub_mem F) (block_mem F hi)

private theorem stage_endpoint (F : Frame B t s M n) (i : ℕ) (hi : i ≤ n) :
    stopAt M s i ≤ 64 * ((stage F + stage F) ∩ Set.Iio (stopAt M s i)).ncard := by
  cases i with
  | zero =>
    have := BM F
    have := stop_lb F 0
    have := initial_count F (by omega) (le_refl (stopAt M s 0))
    omega
  | succ i =>
    apply stage_block F hi _ le_rfl
    rw [stop_succ, mul_comm 2]
    have := F.hs
    have := F.ht
    exact Nat.mul_le_mul_left _ (by omega)

private theorem stage_dense (F : Frame B t s M n) (x : ℕ) (hx : 4*B ≤ x)
    (hu : x ≤ stopAt M s n) : x ≤ 128 * ((stage F + stage F) ∩ Set.Iio x).ncard := by
  suffices ∀ i ≤ n, x ≤ stopAt M s i →
      x ≤ 128 * ((stage F + stage F) ∩ Set.Iio x).ncard from this n le_rfl hu
  intro i
  induction i with
  | zero => intro _ h; have := initial_count F hx h; omega
  | succ i ih =>
    intro hi he
    by_cases h : x ≤ stopAt M s i
    · exact ih (by omega) h
    by_cases h' : 2*stopAt M s i ≤ x
    · have := stage_block F hi h' he
      omega
    have hsub : (stage F + stage F) ∩ Set.Iio (stopAt M s i) ⊆
        (stage F + stage F) ∩ Set.Iio x :=
      Set.inter_subset_inter_right _ (Set.Iio_subset_Iio (le_of_not_ge h))
    have hc := Set.ncard_le_ncard hsub ((Set.finite_Iio x).subset Set.inter_subset_right)
    have := stage_endpoint F i (by omega)
    omega

private theorem finiteStage (B t : ℕ) (hB : 0 < B) (ht : 2 ≤ t) :
    ∃ (E : ℕ) (S : Set ℕ), 4*B ≤ E ∧ S ⊆ Set.Ico B E ∧
    (∀ x : ℕ, 4*B ≤ x → x ≤ E → x ≤ 128 * ((S+S) ∩ Set.Iio x).ncard) ∧
    (∀ c : ℕ → Bool, ∃ (x : ℕ) (b : Bool), B ≤ x ∧ x ≤ E ∧
      let X := Set.Iio B ∪ {a ∈ S | c a = b}
      t * ((X+X) ∩ Set.Iio x).ncard ≤ 3*x) := by
  obtain ⟨s, M, n, ⟨F⟩⟩ := frame_exists B t hB ht
  have hbm := BM F
  have hM := stop_lb F n
  have hs := F.hs
  have hmono := stop_mono (by omega : 1 ≤ s) M
  refine ⟨stopAt M s n, stage F, by omega, fun _ h => ⟨h.1,h.2.1⟩, stage_dense F, ?_⟩
  intro c
  obtain ⟨i,hi,b,hcolor⟩ := F.choose (fun h => c (F.H h))
  have hmi := stop_lb F (i+1)
  have hmi' := stop_lb F i
  have hws := F.ws i hi
  have hbig := F.big
  have hbs := Nat.le_mul_of_pos_right B (by omega : 0 < s)
  have hperiod := (F.period i hi).trans (stop_dvd M s (i+1))
  have hperiod' := (dvd_mul_of_dvd_left (F.wdiv i hi) s).trans hperiod
  refine ⟨stopAt M s (i+1), b, by omega, hmono hi, ?_⟩
  apply sparse_bound hB (by omega : 0 < F.w i) hs ht (stop_succ M s i) hperiod' hperiod
  · rintro z (hz | ⟨⟨_,_,hz⟩, hc⟩) _
    · change z < B at hz
      exact Or.inr (dg_zero (hz.trans_le (by omega)))
    rcases hz with hz | ⟨h,rfl⟩ | ⟨hr,_⟩
    · exact Or.inr (dg_zero (hz.trans_lt hws))
    · exact Or.inr (F.passive i hi h (hcolor h hc))
    · exact Or.inl hr
  · rintro z (hz | ⟨⟨_,_,hz⟩,_⟩) hz1 hz2
    · change z < B at hz
      omega
    rcases hz with hz | ⟨h,rfl⟩ | ⟨hr,hw⟩
    · omega
    · have := F.ineq h
      omega
    · exact ⟨hr,hw i hi hz1 hz2⟩

private theorem prefix_sum_bound {Y X : Set ℕ} {x z : ℕ}
    (hxz : x ≤ z) (h : ∀ a ∈ Y, a < x → a ∈ X) :
    ((Y+Y) ∩ Set.Iio x).ncard ≤ ((X+X) ∩ Set.Iio z).ncard := by
  refine Set.ncard_le_ncard ?_ ((Set.finite_Iio z).subset Set.inter_subset_right)
  rintro n ⟨⟨a, ha, b, hb, rfl⟩, hn⟩
  change a + b < x at hn
  exact ⟨⟨a, h a ha (by omega), b, h b hb (by omega), rfl⟩, hn.trans_le hxz⟩

private theorem count_of_density (Y : Set ℕ) (h : 0 < Set.lowerDensity Y) :
    ∃ k : ℕ, ∀ x : ℕ, k ≤ x → 3*x < k*(Y ∩ Set.Iio x).ncard := by
  have hex : ∃ c : ℝ, 0 < c ∧
      Filter.Eventually (fun x : ℕ => c ≤ Set.partialDensity Y Set.univ x) Filter.atTop := by
    by_contra hn
    rw [Set.lowerDensity, Filter.liminf_eq] at h
    exact (not_le_of_gt h) (Real.sSup_le (fun c hc => le_of_not_gt
      (fun hpos => hn ⟨c, hpos, hc⟩)) le_rfl)
  obtain ⟨c, hc, h'⟩ := hex
  obtain ⟨m, hm⟩ := Filter.eventually_atTop.1 h'
  obtain ⟨l, hl⟩ := exists_nat_gt (3 / c)
  let k := m+l+1
  refine ⟨k, ?_⟩
  intro x hx
  have hp : 0 < (x : ℝ) := by exact_mod_cast (show 0 < x by omega)
  have h1 := hm x (by omega)
  simp only [Set.partialDensity, Set.inter_univ, Set.univ_inter, Set.ncard_Iio_nat] at h1
  have h2 : (3 : ℝ) < k*c := (div_lt_iff₀ hc).mp
    (hl.trans_le (by exact_mod_cast (show l ≤ k by omega)))
  have h3 : (3 : ℝ)*x < k*((Y ∩ Set.Iio x).ncard : ℝ) := by
    calc
      _ < (k*c)*x := mul_lt_mul_of_pos_right h2 hp
      _ = k*(c*x) := mul_assoc _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left ((le_div_iff₀ hp).mp h1) (by positivity)
  exact_mod_cast h3

open Set

theorem solution : ¬ (∀ A : Set ℕ, 0 < lowerDensity (A + A) → ∃ A₁ A₂,
    A = A₁ ∪ A₂ ∧ Disjoint A₁ A₂ ∧ 0 < lowerDensity (A₁ + A₁)
    ∧ 0 < lowerDensity (A₂ + A₂)) := by
  classical
  choose E U h using fun b i : ℕ => finiteStage (b+1) (i+2) (by omega) (by omega)
  let p : ℕ → ℕ := Nat.rec (motive := fun _ => ℕ) 0 (fun i b => E b i - 1)
  let B := fun i => p i + 1
  let S := fun i => U (p i) i
  let A : Set ℕ := ⋃ i, S i
  have hB (i : ℕ) : 0 < B i := Nat.succ_pos _
  have hE (i : ℕ) : B (i+1) = E (p i) i := by
    change E (p i) i - 1 + 1 = E (p i) i
    have := (h (p i) i).1
    omega
  have hstep (i : ℕ) : 4 * B i ≤ B (i+1) := by
    rw [hE]
    exact (h (p i) i).1
  have hm : StrictMono B := strictMono_nat_of_lt_succ fun i => by
    have h1 := hstep i
    have h2 := hB i
    omega
  have hS (i : ℕ) : S i ⊆ Set.Ico (B i) (B (i+1)) := by
    rw [hE]
    exact (h (p i) i).2.1
  have hlow (x : ℕ) (hx : 4 ≤ x) : x ≤ 512 * ((A+A) ∩ Set.Iio x).ncard := by
    have hx' : ∃ i, x < 4 * B (i+1) := ⟨x, by have : x+1 ≤ B (x+1) := hm.id_le (x+1); omega⟩
    let i := Nat.find hx'
    have h2 : x < 4 * B (i+1) := Nat.find_spec hx'
    have h1 : 4 * B i ≤ x := by
      by_cases hi : i = 0
      · rw [hi, show B 0 = 1 by rfl]
        omega
      · have hlt : i - 1 < Nat.find hx' := by change i - 1 < i; omega
        have ht : ¬ x < 4 * B (i - 1 + 1) := Nat.find_min hx' hlt
        rw [Nat.sub_add_cancel (by omega : 1 ≤ i)] at ht
        omega
    let y := min x (B (i+1))
    have hy : 4*B i ≤ y := le_min h1 (hstep i)
    have hye : y ≤ E (p i) i := (min_le_right _ _).trans_eq (hE i)
    have hy' : y ≤ 128 * ((S i + S i) ∩ Set.Iio y).ncard :=
      (h (p i) i).2.2.1 y hy hye
    have hc : ((S i + S i) ∩ Set.Iio y).ncard ≤ ((A+A) ∩ Set.Iio x).ncard :=
      prefix_sum_bound (min_le_left _ _) fun _ ha _ => Set.mem_iUnion.mpr ⟨i, ha⟩
    omega
  have hA : 0 < Set.lowerDensity (A+A) := by
    rw [Set.lowerDensity, Filter.liminf_eq]
    refine lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/512) (le_csSup ?_ ?_)
    · refine ⟨1, fun c hc => ?_⟩
      obtain ⟨x,hx⟩ := Filter.Eventually.exists hc
      exact hx.trans (Set.partialDensity_le_one _ _ x)
    · apply Filter.eventually_atTop.2
      refine ⟨4, fun x hx => ?_⟩
      simp only [Set.partialDensity, Set.inter_univ, Set.univ_inter, Set.ncard_Iio_nat]
      have hx' : (x:ℝ) ≤ 512 * (((A+A) ∩ Set.Iio x).ncard : ℝ) := by exact_mod_cast hlow x hx
      have hp : 0 < (x:ℝ) := by exact_mod_cast (show 0 < x by omega)
      apply (le_div_iff₀ hp).2
      linarith
  intro hall
  obtain ⟨R, T, hAT, hRT, hR, hT⟩ := hall A hA
  obtain ⟨k, hk⟩ := count_of_density _ hR
  obtain ⟨l, hl⟩ := count_of_density _ hT
  let i := k+l
  let c := fun a : ℕ => decide (a ∈ R)
  obtain ⟨x, b, hx, hx', hb⟩ := (h (p i) i).2.2.2 c
  let X := Set.Iio (B i) ∪ {a ∈ S i | c a = b}
  change (i+2) * ((X+X) ∩ Set.Iio x).ncard ≤ 3*x at hb
  change B i ≤ x at hx
  rw [← hE] at hx'
  have hi : i ≤ B i := hm.id_le i
  have hall' (Y : Set ℕ) (hY : Y ⊆ A) (hc : ∀ a ∈ Y, c a = b) :
      (i+2) * ((Y+Y) ∩ Set.Iio x).ncard ≤ 3*x := by
    refine le_trans (Nat.mul_le_mul_left _ (prefix_sum_bound le_rfl ?_)) hb
    intro a ha hax
    by_cases ha' : a < B i
    · exact Or.inl ha'
    obtain ⟨j,hj⟩ := Set.mem_iUnion.mp (hY ha)
    have hji := hS j hj
    have hij : j = i := by
      rcases lt_trichotomy j i with h | h | h
      · exact (ha' (hji.2.trans_le (hm.monotone h))).elim
      · exact h
      · exact (not_lt_of_ge ((hx'.trans (hm.monotone h)).trans hji.1) hax).elim
    subst j
    exact Or.inr ⟨hj, hc a ha⟩
  cases b with
  | false =>
      have htc : ∀ a ∈ T, c a = false := fun a ha => decide_eq_false
        (fun h => Set.disjoint_left.mp hRT h ha)
      have hq := hall' T (by rw [hAT]; exact Set.subset_union_right) htc
      exact (not_lt_of_ge (le_trans (Nat.mul_le_mul_right _ (show l ≤ i+2 by omega)) hq))
        (hl x (by omega))
  | true =>
      have hrc : ∀ a ∈ R, c a = true := fun a ha => decide_eq_true ha
      have hq := hall' R (by rw [hAT]; exact Set.subset_union_left) hrc
      exact (not_lt_of_ge (le_trans (Nat.mul_le_mul_right _ (show k ≤ i+2 by omega)) hq))
        (hk x (by omega))

end OpenProblemsAttempt
