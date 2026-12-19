import FormalConjectures.ErdosProblems.«1183»

/-!
# The subexponential and superpolynomial growth of union-closed families

The introductory remarks for the prior proof of this statement in
lefttosolve2/open-math-agents PR 21273 (tbarton16) credit Przemyslaw
Chojecki for shattering and random coloring, and Deep Bhattacharjee,
Priyabrata Mandal and Ushashi Bhattacharya for gluing Hales-Jewett cubes.
We used those mathematical pointers, without referring to proof bodies.

For the lower bound we use ordinary Hales-Jewett on a d-bit alphabet
and a record consisting of the top, the wildcard mask and the
overwritten bits. This single pigeonhole step gives a union-closed
family from all supports in a large fiber.
-/

namespace OpenProblemsAttempt
open Erdos1183 Filter

def Joins1183 {n k : ℕ} (g : Fin k → Finset (Fin n)) : Finset (Finset (Fin n)) :=
  (Finset.univ.erase (∅ : Finset (Fin k))).image (fun S ↦ S.biUnion g)

def Avoid1183 (n k : ℕ) : Prop :=
  ∃ c : Finset (Fin n) → Bool, ∀ g : Fin k → Finset (Fin n),
    2^k - 1 ≤ (Joins1183 g).card → ¬ IsMonochromatic c (Joins1183 g)

def Lower1183 : Prop :=
  ∀ d : ℕ, ∃ H B : ℕ, 0 < H ∧ 0 < B ∧
    ∀ n m : ℕ, H*m ≤ n → m^d ≤ B*F n

def Upper1183 : Prop :=
  ∀ n k : ℕ, n*k + 2 < 2^k → F n ≤ (n+1)^k

abbrev Cells1183 (d m : ℕ) (I : Type) := Fin d × Fin m × I
abbrev Board1183 (d m : ℕ) (I : Type) := Cells1183 d m I → Bool
abbrev Support1183 (d m : ℕ) := Fin d → Fin m
abbrev Key1183 (d m : ℕ) (I : Type) :=
  Board1183 d m I × (I → Bool) × (Fin d → I → Bool)

section
variable {d m n : ℕ} {I : Type}

/-- Replace the chosen block in each group by the corresponding
column of a word over the alphabet of d-bit letters. -/
def put1183 (s : Support1183 d m) (g : Board1183 d m I) (w : I → Fin d → Bool) :
    Board1183 d m I :=
  fun p ↦ if p.2.1 = s p.1 then w p.2.2 p.1 else g p

/-- A face of the cube based at T. Use the bit a(i) on the wildcard
positions of the selected block in group i. -/
def face1183 (T : Board1183 d m I) (M : I → Bool) (s : Support1183 d m) (a : Fin d → Bool) :
    Board1183 d m I :=
  fun p ↦ if p.2.1 = s p.1 ∧ M p.2.2 = true then a p.1 else T p

def cube1183 (f : Board1183 d m I → Bool) (q : Key1183 d m I) (s : Support1183 d m) : Prop :=
  (∃ j, q.2.1 j = true) ∧
  (∀ i j, q.2.1 j = true → q.1 (i,s i,j) = true) ∧
  (∀ a, f (face1183 q.1 q.2.1 s a) = f q.1)

def record1183 (s : Support1183 d m) (g : Board1183 d m I)
    (l : Combinatorics.Line (Fin d → Bool) I) : Key1183 d m I :=
  (put1183 s g (l (fun _ ↦ true)), fun j ↦ (l.idxFun j).isNone,
    fun i j ↦ g (i,s i,j))

theorem recordCube1183 (f : Board1183 d m I → Bool) (s : Support1183 d m)
    (g : Board1183 d m I) (l : Combinatorics.Line (Fin d → Bool) I)
    (h : l.IsMono (fun w ↦ f (put1183 s g w))) : cube1183 f (record1183 s g l) s := by
  obtain ⟨j,hj⟩ := l.proper
  obtain ⟨v,hv⟩ := h
  refine ⟨⟨j,by simp [record1183,hj]⟩,?_,?_⟩
  · intro i x hx
    have he : l.idxFun x = none := by simpa [record1183] using hx
    simp [record1183,put1183,he]
  · intro a
    have he : face1183 (record1183 s g l).1 (record1183 s g l).2.1 s a =
        put1183 s g (l a) := by
      funext ⟨i,b,x⟩
      by_cases hb : b = s i <;> cases e : l.idxFun x <;> simp [record1183,face1183,put1183,e,hb]
    rw [he]
    exact (hv a).trans (hv (fun _ ↦ true)).symm

theorem recordInj1183 (s : Support1183 d m) {g h : Board1183 d m I}
    {l u : Combinatorics.Line (Fin d → Bool) I}
    (he : record1183 s g l = record1183 s h u) : g = h := by
  funext ⟨i,b,j⟩
  by_cases hb : b = s i
  · subst b
    exact congrArg (fun q : Key1183 d m I ↦ q.2.2 i j) he
  · have h' := congrArg (fun q : Key1183 d m I ↦ q.1 (i,b,j)) he
    simpa [record1183,put1183,hb] using h'

/-- The bottom faces at two different supports are distinct. -/
theorem bottomInj1183 {f : Board1183 d m I → Bool} {q : Key1183 d m I}
    {s z : Support1183 d m} (hs : cube1183 f q s)
    (he : face1183 q.1 q.2.1 s (fun _ ↦ false) =
      face1183 q.1 q.2.1 z (fun _ ↦ false)) : s = z := by
  funext i
  by_contra h
  obtain ⟨j,hj⟩ := hs.1
  have h' := congrFun he (i,s i,j)
  simp [face1183,hj,hs.2.1 i j hj,h] at h'

/-- When two cubes share their top and mask, the union of any two
faces belongs to the first cube. -/
theorem joinFace1183 (T : Board1183 d m I) (M : I → Bool) (s z : Support1183 d m)
    (a b : Fin d → Bool) (hs : ∀ i j, M j = true → T (i,s i,j) = true)
    (hz : ∀ i j, M j = true → T (i,z i,j) = true) :
    ∃ c, (fun p ↦ face1183 T M s a p || face1183 T M z b p) = face1183 T M s c := by
  refine ⟨fun i ↦ if s i = z i then a i || b i else true,?_⟩
  funext ⟨i,u,j⟩
  by_cases hm : M j = true
  · by_cases hu : u = s i
    · subst u
      by_cases he : s i = z i <;> simp [face1183,hm,he,hs i j hm]
    · by_cases he : u = z i
      · subst u
        simp [face1183,hm,hu,hz i j hm]
      · simp [face1183,hm,hu,he]
  · simp [face1183,hm]

variable [Fintype I]

def lift1183 (e : Cells1183 d m I ↪ Fin n) (g : Board1183 d m I) : Finset (Fin n) :=
  (Finset.univ.filter fun p ↦ g p = true).map e

theorem liftInj1183 (e : Cells1183 d m I ↪ Fin n) : Function.Injective (lift1183 e) := by
  intro a b h
  funext p
  have h' := congrArg (fun S : Finset (Fin n) ↦ e p ∈ S) h
  simpa [lift1183] using h'

theorem liftJoin1183 (e : Cells1183 d m I ↪ Fin n) (a b : Board1183 d m I) :
    lift1183 e a ⊔ lift1183 e b = lift1183 e (fun p ↦ a p || b p) := by
  classical
  unfold lift1183
  rw [Finset.sup_eq_union,← Finset.map_union]
  congr 1
  ext p
  simp

theorem family1183 (e : Cells1183 d m I ↪ Fin n) (c : Finset (Fin n) → Bool)
    (q : Key1183 d m I) (S : Finset (Support1183 d m × Board1183 d m I))
    (hS : ∀ p ∈ S, cube1183 (c ∘ lift1183 e) q p.1)
    (hinj : ∀ p ∈ S, ∀ u ∈ S, p.1 = u.1 → p = u) :
    ∃ A : Finset (Finset (Fin n)), S.card ≤ A.card ∧ IsMonochromatic c A ∧
      SupClosed (A : Set (Finset (Fin n))) := by
  classical
  let h := fun s a ↦ lift1183 e (face1183 q.1 q.2.1 s a)
  let A := S.biUnion (fun p ↦ Finset.univ.image (h p.1))
  have mem (X : Finset (Fin n)) : X ∈ A ↔ ∃ p ∈ S, ∃ a, h p.1 a = X := by
    simp [A]
  refine ⟨A,?_,⟨c (lift1183 e q.1),?_⟩,?_⟩
  · let z := fun _ : Fin d ↦ false
    refine Finset.card_le_card_of_injOn (fun p ↦ h p.1 z) ?_ ?_
    · exact fun p hp ↦ (mem _).mpr ⟨p,hp,z,rfl⟩
    · intro p hp u hu he
      exact hinj p hp u hu (bottomInj1183 (hS _ hp) (liftInj1183 e he))
  · intro X hX
    obtain ⟨p,hp,a,rfl⟩ := (mem _).mp hX
    exact (hS _ hp).2.2 a
  · intro X hX Y hY
    obtain ⟨p,hp,a,rfl⟩ := (mem _).mp hX
    obtain ⟨u,hu,b,rfl⟩ := (mem _).mp hY
    obtain ⟨v,hv⟩ := joinFace1183 q.1 q.2.1 p.1 u.1 a b (hS _ hp).2.1 (hS _ hu).2.1
    refine (mem _).mpr ⟨p,hp,v,?_⟩
    unfold h
    rw [liftJoin1183,hv]

end

/-- For each fixed d the Hales-Jewett dimension enters only the two
constants H and B. Selecting d blocks gives m^d choices. The top
pattern, wildcard mask and the overwritten bits suffice to recover
the original configuration when the chosen blocks are given. -/
theorem lower1183 : Lower1183 := by
  classical
  intro d
  obtain ⟨I,hI,hj⟩ := Combinatorics.Line.exists_mono_in_high_dimension (Fin d → Bool) Bool
  let H := d * Fintype.card I + 1
  let B := Fintype.card ((I → Bool) × (Fin d → I → Bool))
  refine ⟨H,B,by unfold H; omega,Fintype.card_pos,?_⟩
  intro n m hm
  have hsize : Fintype.card (Cells1183 d m I) ≤ Fintype.card (Fin n) := by
    simp only [Cells1183, Fintype.card_prod,Fintype.card_fin]
    exact le_trans (by unfold H; nlinarith : d*(m*Fintype.card I) ≤ H*m) hm
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hsize
  by_contra! h
  suffices F n+1 ≤ F n by omega
  apply le_csSup
  · refine ⟨Fintype.card (Finset (Fin n)),?_⟩
    intro k hk
    obtain ⟨A,hA,_⟩ := hk (fun _ ↦ true)
    exact hA.trans (Finset.card_le_univ A)
  intro c
  let f := c ∘ lift1183 e
  let P := Support1183 d m × Board1183 d m I
  choose l hl using fun p : P ↦ hj (fun w ↦ f (put1183 p.1 p.2 w))
  let code : P → Key1183 d m I := fun p ↦ record1183 p.1 p.2 (l p)
  have hp : Fintype.card (Key1183 d m I) * F n < Fintype.card P := by
    rw [show Fintype.card (Key1183 d m I) = Fintype.card (Board1183 d m I)*B from
        Fintype.card_prod _ _,
      show Fintype.card P = Fintype.card (Support1183 d m)*Fintype.card (Board1183 d m I)
        from Fintype.card_prod _ _]
    have he : Fintype.card (Support1183 d m) = m^d := by simp [Support1183]
    rw [mul_assoc,he,mul_comm (m^d)]
    exact Nat.mul_lt_mul_of_pos_left h Fintype.card_pos
  obtain ⟨q,hq⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card code hp
  let S := Finset.univ.filter (fun p ↦ code p = q)
  have key (p) (hp : p ∈ S) : code p = q := (Finset.mem_filter.mp hp).2
  have good (p) (hp : p ∈ S) : cube1183 f q p.1 := by
    rw [← key p hp]
    exact recordCube1183 f _ _ _ (hl p)
  have one (p) (hp : p ∈ S) (u) (hu : u ∈ S) (he : p.1 = u.1) : p = u := by
    have hpu := (key p hp).trans (key u hu).symm
    unfold code at hpu
    rw [he] at hpu
    exact Prod.ext he (recordInj1183 _ hpu)
  obtain ⟨A,hA,hc,hcl⟩ := family1183 e c q S good one
  exact ⟨A,le_trans hq hA,hc,hcl⟩

/-- The family contains every union indexed by a nonempty set of generators. -/
theorem joinIncl1183 {n k : ℕ} {A : Finset (Finset (Fin n))}
    (hA : SupClosed (A : Set (Finset (Fin n)))) (g : Fin k → Finset (Fin n))
    (hg : ∀ i, g i ∈ A) : Joins1183 g ⊆ A := by
  intro X hX
  obtain ⟨S,hS,rfl⟩ := Finset.mem_image.mp hX
  have he := (Finset.mem_erase.mp hS).1
  clear hS hX
  induction S using Finset.induction_on with
  | empty => exact (he rfl).elim
  | @insert i S hi ih =>
    rw [Finset.biUnion_insert]
    by_cases e : S = ∅
    · simpa [e] using hg i
    exact hA (hg i) (ih e)

/-- Distinct generator traces force all 2^k-1 nonempty unions. -/
theorem noShatter1183 {n k : ℕ} {A : Finset (Finset (Fin n))}
    (hA : SupClosed (A : Set (Finset (Fin n))))
    (avoid : ∀ g : Fin k → Finset (Fin n), 2^k - 1 ≤ (Joins1183 g).card → ¬ Joins1183 g ⊆ A)
    (S : Finset (Fin n)) (hS : S ∈ A.shatterer) : S.card < k := by
  by_contra! h
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin k) ≤ Fintype.card S from by simpa using h)
  choose g hg htrace using fun i ↦
    (Finset.mem_shatterer.mp hS).exists_inter_eq_singleton (e i).property
  refine avoid g ?_ (joinIncl1183 hA g hg)
  have test (i j : Fin k) : (e i).val ∈ g j ↔ i = j := by
    have h' := congrArg (fun T : Finset (Fin n) ↦ (e i).val ∈ T) (htrace j)
    simpa [(e i).property, Subtype.val_inj] using h'
  have see (i : Fin k) (T : Finset (Fin k)) : (e i).val ∈ T.biUnion g ↔ i ∈ T := by
    simp [Finset.mem_biUnion,test]
  have inj : Function.Injective (fun T : Finset (Fin k) ↦ T.biUnion g) := by
    intro T U he
    dsimp only at he
    ext i
    rw [← see i T,← see i U,he]
  unfold Joins1183
  rw [Finset.card_image_of_injective _ inj,Finset.card_erase_of_mem (Finset.mem_univ _)]
  simp

/-- Record a small set in a k-tuple with unused positions represented by none. -/
theorem littleFamily1183 {n k : ℕ} (A : Finset (Finset (Fin n)))
    (small : ∀ S ∈ A, S.card < k) : A.card ≤ (n+1)^k := by
  classical
  let decode := fun v : Fin k → Option (Fin n) ↦
    Finset.univ.filter (fun x : Fin n ↦ ∃ i, v i = some x)
  have hs : A ⊆ Finset.univ.image decode := by
    intro S hS
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
      (show Fintype.card S ≤ Fintype.card (Fin k) from by simpa using (small S hS).le)
    let v := Function.extend e (fun x ↦ some x.val) (fun _ ↦ none)
    refine Finset.mem_image.mpr ⟨v,Finset.mem_univ _,?_⟩
    ext x
    simp only [decode,Finset.mem_filter,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨i,hi⟩
      by_cases h : ∃ a, e a = i
      · obtain ⟨a,rfl⟩ := h
        rw [show v (e a) = some a.val from e.injective.extend_apply _ _ _] at hi
        exact (Option.some.inj hi) ▸ a.property
      · rw [show v i = none from Function.extend_apply' _ _ _ h] at hi
        cases hi
    · intro hx
      exact ⟨e ⟨x,hx⟩,e.injective.extend_apply _ _ _⟩
  exact (Finset.card_le_card hs).trans (Finset.card_image_le.trans (by simp))

theorem upper1183 (n k : ℕ) (h : Avoid1183 n k) : F n ≤ (n+1)^k := by
  obtain ⟨c,hc⟩ := h
  apply csSup_le'
  intro m hm
  obtain ⟨A,hA,⟨v,hv⟩,hcl⟩ := hm c
  refine hA.trans ((Finset.card_le_card_shatterer _).trans
    (littleFamily1183 _ (noShatter1183 hcl ?_)))
  intro g hg hsub
  exact hc _ hg ⟨v,fun x hx ↦ hv x (hsub hx)⟩

open scoped Classical in
/-- A coloring constant on A is determined by its values off A and a single bit. -/
theorem flat1183 {n : ℕ} (A : Finset (Finset (Fin n))) :
    (Finset.univ.filter fun c ↦ IsMonochromatic c A).card ≤ 2 * 2^(2^n - A.card) := by
  classical
  let R := {S : Finset (Fin n) // S ∉ A}
  let f := fun c : Finset (Fin n) → Bool ↦
    (if h : IsMonochromatic c A then h.choose else false, fun S : R ↦ c S.val)
  have size : Fintype.card R = 2^n - A.card := by
    unfold R
    rw [Fintype.card_subtype_compl]
    simp
  have h : (Finset.univ.filter fun c ↦ IsMonochromatic c A).card ≤
      (Finset.univ : Finset (Bool × (R → Bool))).card := by
    refine Finset.card_le_card_of_injOn f (fun _ _ ↦ Finset.mem_univ _) ?_
    intro c hc d hd he
    have h₁ := (Finset.mem_filter.mp hc).2
    have h₂ := (Finset.mem_filter.mp hd).2
    funext S
    by_cases hS : S ∈ A
    · have hb : h₁.choose = h₂.choose := by simpa [f,h₁,h₂] using congrArg Prod.fst he
      exact (h₁.choose_spec S hS).trans (hb.trans (h₂.choose_spec S hS).symm)
    exact congrFun (congrArg Prod.snd he) ⟨S,hS⟩
  simpa [size] using h

theorem avoid1183 (n k : ℕ) (hk : n*k+2 < 2^k) : Avoid1183 n k := by
  classical
  by_cases hsize : 2^k-1 ≤ 2^n
  · let bad := fun g : Fin k → Finset (Fin n) ↦
      Finset.univ.filter fun c ↦ 2^k-1 ≤ (Joins1183 g).card ∧ IsMonochromatic c (Joins1183 g)
    have hb (g) : (bad g).card ≤ 2 * 2^(2^n - (2^k-1)) := by
      by_cases h : 2^k-1 ≤ (Joins1183 g).card
      · have he : bad g = Finset.univ.filter (fun c ↦ IsMonochromatic c (Joins1183 g)) := by
          simp only [bad,h,true_and]
        rw [he]
        refine (flat1183 _).trans ?_
        gcongr; omega
      · simp only [bad,h,false_and]; simp
    have hsmall : (Finset.univ.biUnion bad).card <
        (Finset.univ : Finset (Finset (Fin n) → Bool)).card := by
      refine lt_of_le_of_lt (Finset.card_biUnion_le.trans
        (Finset.sum_le_sum (fun g _ ↦ hb g))) ?_
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fun,Fintype.card_finset,
        Fintype.card_fin,Fintype.card_bool,smul_eq_mul]
      rw [← pow_mul,← mul_assoc,← pow_succ,← pow_add]
      exact Nat.pow_lt_pow_right (by decide) (by omega)
    unfold Avoid1183
    by_contra! hc
    apply (not_le.mpr hsmall)
    apply Finset.card_le_card
    intro c _
    obtain ⟨g,hg,hm⟩ := hc c
    exact Finset.mem_biUnion.mpr ⟨g,Finset.mem_univ _,Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,hg,hm⟩⟩
  · refine ⟨fun _ ↦ false,fun g hg ↦ ?_⟩
    exact (hsize (hg.trans (by simpa using Finset.card_le_univ (Joins1183 g)))).elim

theorem lowerRate1183 (hl : Lower1183) (c : ℝ) :
    ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ c < (F n : ℝ) := by
  obtain ⟨d,hd⟩ := exists_nat_gt c
  obtain ⟨H,B,hH,hB,h⟩ := hl (d+1)
  filter_upwards [eventually_ge_atTop (H*(B*(2*H)^d+1)),eventually_ge_atTop H] with n hn hn'
  let m := n/H
  have hm : B*(2*H)^d < m := by
    apply (Nat.le_div_iff_mul_le hH).mpr
    rwa [mul_comm]
  have hpos : 0 < m := by omega
  have hb := h n m (Nat.mul_div_le _ _)
  have hu : n ≤ 2*H*m := by
    have h₁ : n < (m+1)*H := (Nat.div_lt_iff_lt_mul hH).mp (lt_add_one m)
    nlinarith [Nat.mul_le_mul_left H hpos]
  have h₀ : n^d < F n := by
    apply Nat.lt_of_mul_lt_mul_left (a := B)
    calc
      B*n^d ≤ B*(2*H*m)^d := by gcongr
      _ = B*(2*H)^d*m^d := by rw [mul_pow,mul_assoc]
      _ < m*m^d := Nat.mul_lt_mul_of_pos_right hm (by positivity)
      _ = m^(d+1) := by rw [pow_succ,mul_comm]
      _ ≤ B*F n := hb
  have hn₁ : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  refine (Real.rpow_le_rpow_of_exponent_le hn₁ hd.le).trans_lt ?_
  rw [Real.rpow_natCast]
  exact_mod_cast h₀

theorem grows1183 {r : ℝ} (hr : 1 < r) (d : ℕ) :
    ∀ᶠ k : ℕ in atTop, (k:ℝ)^d < r^k := by
  have h := (isLittleO_pow_const_const_pow_of_one_lt (R := ℝ) d hr).bound
    (show (0:ℝ)<1/2 by norm_num)
  filter_upwards [h] with k hk
  have hp : 0 < r := by linarith
  rw [Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (by positivity)] at hk
  linarith [pow_pos hp k]

theorem rates1183 (hl : Lower1183) (hu : Upper1183) :
    (∀ c : ℝ, ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ c < (F n : ℝ)) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, (F n : ℝ) < (1 + ε) ^ n := by
  refine ⟨lowerRate1183 hl,?_⟩
  intro ε hε
  have hε₁ : 1 < 1+ε := by linarith
  obtain ⟨D,hD⟩ := eventually_atTop.1
    ((grows1183 (show (1:ℝ)<2 by norm_num) 5).and (grows1183 hε₁ 4))
  filter_upwards [eventually_ge_atTop ((D+3)*(D+3))] with n hn
  let k := Nat.sqrt n
  have hlo : k*k ≤ n := Nat.sqrt_le n
  have hhi : n < (k+1)*(k+1) := Nat.lt_succ_sqrt n
  have hk : D+3 ≤ k := by
    by_contra! h
    exact hhi.not_ge ((Nat.mul_self_le_mul_self h).trans hn)
  obtain ⟨h₁,h₂⟩ := hD k (by omega)
  have h₂' : (k+1)*(k+1)+1 ≤ k^4 := by
    nlinarith [show 3 ≤ k by omega,show 9 ≤ k^2 by nlinarith [show 3 ≤ k by omega],
      Nat.mul_self_le_mul_self (show 3*k ≤ k^2 by nlinarith [show 3 ≤ k by omega])]
  have small : n*k+2 < 2^k := by
    have he : k^5 < 2^k := by exact_mod_cast h₁
    refine lt_of_le_of_lt ?_ he
    rw [show k^5=k^4*k by ring]
    nlinarith [Nat.mul_le_mul_right k h₂',show 3 ≤ k by omega]
  calc
    (F n : ℝ) ≤ ((n:ℝ)+1)^k := by exact_mod_cast hu n k small
    _ < ((1+ε)^k)^k := by
      apply pow_lt_pow_left₀ _ (by positivity) (by omega)
      exact lt_of_le_of_lt (by exact_mod_cast (show n+1 ≤ k^4 by omega)) h₂
    _ ≤ (1+ε)^n := by
      rw [← pow_mul]
      exact pow_le_pow_right₀ hε₁.le hlo

theorem solution :
    (∀ c : ℝ, ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ c < (F n : ℝ)) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, (F n : ℝ) < (1 + ε) ^ n :=
  rates1183 lower1183 (fun n k hk ↦ upper1183 n k (avoid1183 n k hk))

end OpenProblemsAttempt
