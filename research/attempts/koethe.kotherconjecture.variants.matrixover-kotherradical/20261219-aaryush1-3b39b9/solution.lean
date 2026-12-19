import FormalConjectures.Wikipedia.Koethe


/-!
# A point-module disproof of Köthe's conjecture

We follow the point-module argument of Greenfeld, King and Vendramin
(arXiv:2609.15080) and the two-dimensional companion construction of
Adamczewski, Böhmler and Marczinzik (arXiv:2609.07996). The original
machine-generated construction came from GPT-6 Astra in the experiment
reported by Tom Adamczewski at github.com/tadamcz/koethe. Another
formalization appears in Open Math Agents PR 6677.

This implementation builds successive affine cones over the spaces
of choices. Appending a free letter raises the height of the vertex
by two. Each scalar equation costs at most one. We pass from points
of the resulting cones to actual letters by tracking their linear and
quadratic relations. A balanced periodic prescription makes this possible
for every polynomial in the three weighted shifts.
-/



namespace KShift
noncomputable section
universe u v

abbrev Letter (k : Type u) [Field k] := {x : Fin 3 → k // x ≠ 0}

def bias {α : Type u} (f : ℕ → Option α) (i : ℕ) : ℤ :=
  if (f i).isSome then -1 else 1

def bal {α : Type u} (f : ℕ → Option α) (b m : ℕ) : ℤ :=
  ∑ j ∈ Finset.range m, bias f (b+j)

structure Mask (α : Type u) where
  data : ℕ → Option α
  P : ℕ
  b : ℕ
  pos : 0 < P
  le : b ≤ P
  per : ∀ i, data (i+P) = data i
  fixed : ∀ i, i < b → (data i).isSome
  plus : 0 < bal data 0 P
  good : ∀ m, 0 < m → 0 < bal data b m

def Fits {α : Type u} (M : Mask α) (v : ℕ → α) : Prop :=
  ∀ i x, M.data i = some x → v i = x

def Refines {α : Type u} (M N : Mask α) : Prop :=
  M.P ∣ N.P ∧ M.b ≤ N.b ∧ ∀ i x, M.data i = some x → N.data i = some x

abbrev Carrier (k : Type u) [Field k] := ℕ → RatFunc k

abbrev Op (k : Type u) [Field k] := Module.End (RatFunc k) (Carrier k)

def shift {k : Type u} [Field k] (v : ℕ → Letter k) (j : Fin 3) : Op k where
  toFun x i := algebraMap k (RatFunc k) ((v i).val j) * x (i+1)
  map_add' := by intro x y; ext i; simp [mul_add]
  map_smul' := by intro c x; ext i; simp [mul_left_comm]

end
end KShift


namespace KShift
noncomputable section
universe u
abbrev Pattern := ℕ → Fin 3
abbrev Form (k : Type u) := List (k × Pattern)

def Depends {R : Type u} (m : ℕ) (C : Pattern → R) : Prop :=
  ∀ a b, (∀ i < m, a i = b i) → C a = C b

def Valid {k R : Type u} [Field k] [CommRing R] [Algebra k R]
    (C : Pattern → R) (ε : R →ₐ[k] k) (m d : ℕ) : Prop :=
  Depends m C ∧ Algebra.adjoin k (Set.range C) = ⊤ ∧
    (∀ a, ε (C a) = 0) ∧ (d : ℕ∞) ≤ (RingHom.ker ε).height

def extendD {R : Type u} [CommRing R] (C : Pattern → R) (m : ℕ)
    (a : Pattern) : MvPolynomial (Fin 3) R :=
  MvPolynomial.C (C a) * MvPolynomial.X (a m)

def cone {k R : Type u} [Field k] [CommRing R] [Algebra k R]
    (C : Pattern → R) (m : ℕ) : Subalgebra k (MvPolynomial (Fin 3) R) :=
  Algebra.adjoin k (Set.range (extendD C m))

def ray {k R : Type u} [Field k] [CommRing R] [Algebra k R]
    (C : Pattern → R) (m : ℕ) (a : Pattern) : cone (k:=k) C m :=
  ⟨extendD C m a, Algebra.subset_adjoin (Set.mem_range_self _)⟩

end
end KShift


namespace KShift
noncomputable section
universe u

def monomial {k : Type u} [Field k] (v : ℕ → Letter k) (t m : ℕ) (a : Pattern) : k :=
  ∏ i ∈ Finset.range m, (v (t+i)).val (a i)

end
end KShift

namespace KShift
noncomputable section
universe u
variable {k R : Type u} [Field k] [CommRing R] [Algebra k R]

def value (C : Pattern → R) (l : Form k) : R :=
  (l.map fun a => algebraMap k R a.1 * C a.2).sum

end
end KShift


namespace KShift
noncomputable section
universe u
variable {k R T S : Type u} [Field k] [CommRing R] [CommRing T] [CommRing S]
  [Algebra k R] [Algebra k T] [Algebra k S]

def Respects (C : Pattern → R) (d : Pattern → k) : Prop :=
  (∀ L : Form k, value C L = 0 → value d L = 0) ∧
    ∀ a b s t, C a * C b = C s * C t → d a * d b = d s * d t

lemma value_map (φ : R →ₐ[k] T) (C : Pattern → R) (l : Form k) :
    value (φ ∘ C) l = φ (value C l) := by
  unfold value
  simp [map_list_sum, Function.comp_def]

lemma respects_map (φ : R →ₐ[k] T) {C : Pattern → R} {d : Pattern → k}
    (hd : Respects (φ ∘ C) d) : Respects C d := by
  constructor
  · intro l hl
    apply hd.1
    rw [value_map,hl,map_zero]
  intro a b s t h
  apply hd.2
  simp only [Function.comp_apply, ← map_mul,h]

lemma respects_eval (φ : R →ₐ[k] k) (C : Pattern → R) : Respects C (φ ∘ C) := by
  constructor
  · intro l hl
    rw [value_map,hl,map_zero]
  intro a b s t h
  simp only [Function.comp_apply, ← map_mul,h]

lemma respects_scale {C : Pattern → R} {d : Pattern → k} (h : Respects C d)
    {a b : Pattern} {x y : k} (e : algebraMap k R x * C a = algebraMap k R y * C b) :
    x * d a = y * d b := by
  have he := h.1 [(x,a),(-y,b)] (by simp [value,e])
  simpa [value,←sub_eq_add_neg, sub_eq_zero] using he

def slice (m : ℕ) (i : Fin 3) (a : Pattern) : Pattern := Function.update a m i

lemma slice_fst {m : ℕ} (i : Fin 3) (a : Pattern) : slice m i a m = i := by
  simp [slice]

lemma slice_same (m : ℕ) (a : Pattern) : slice m (a m) a = a := by
  simp [slice]

omit [CommRing R] in
lemma Depends.slice_eq {C : Pattern → R} {m : ℕ} (hc : Depends m C)
    (i : Fin 3) (a : Pattern) : C (slice m i a) = C a :=
  hc _ _ fun _ hj => Function.update_of_ne hj.ne _ _

lemma restrict_relation {m : ℕ} {C : Pattern → R} {D : Pattern → T} {d : Pattern → k}
    (hc : Depends m C) (hd : Respects D d)
    (φ : R →ₐ[k] S) (ψ : T →ₐ[k] S) (hi : Function.Injective ψ) (X : Fin 3 → S)
    (ht : ∀ a, ψ (D a) = φ (C a) * X (a m)) (j : Fin 3) :
    Respects C (d ∘ slice m j) := by
  have hs (a : Pattern) : ψ (D (slice m j a)) = φ (C a) * X j := by
    rw [ht,hc.slice_eq,slice_fst]
  constructor
  · intro l hl
    let e := fun a : k × Pattern => (a.1,slice m j a.2)
    have hm : value D (l.map e) = 0 := by
      apply hi
      rw [map_zero]
      calc
        _ = φ (value C l) * X j := by
          simp [value,e,map_list_sum,hs,Function.comp_def,← mul_assoc,List.sum_map_mul_right]
        _ = 0 := by rw [hl,map_zero,zero_mul]
    simpa [value,e,Function.comp_def] using hd.1 _ hm
  intro a b s t h
  apply hd.2
  apply hi
  simp only [map_mul,hs]
  calc
    _ = φ (C a * C b) * X j ^ 2 := by rw [map_mul]; ring
    _ = _ := by rw [h,map_mul]; ring

def Lifts (C : Pattern → R) (D : Pattern → T) (m : ℕ) (u : Option (Letter k)) : Prop :=
  ∀ d, Respects D d → (∃ a, d a ≠ 0) →
    ∃ c : Pattern → k, Respects C c ∧ (∃ a, c a ≠ 0) ∧
      ∃ (v : Letter k) (z : k), z ≠ 0 ∧ (∀ v', u = some v' → v = v') ∧
        ∀ a, z * d a = c a * v.val (a m)

lemma ray_lifts {m : ℕ} {C : Pattern → R} (hc : Depends m C) :
    Lifts C (ray (k:=k) C m) m (none : Option (Letter k)) := by
  intro d hd hne
  obtain ⟨a₀,h0⟩ := hne
  let c := d ∘ slice m (a₀ m)
  let V := fun i => d (slice m i a₀)
  have hv : V ≠ 0 := by
    intro h
    exact h0 (by simpa [V,slice_same] using congrFun h (a₀ m))
  refine ⟨c, ?_, ⟨a₀,by simpa [c,slice_same]⟩,⟨V,hv⟩,d a₀,h0,by simp,?_⟩
  · let φ := IsScalarTower.toAlgHom k R (MvPolynomial (Fin 3) R)
    exact restrict_relation hc hd φ (cone C m).val Subtype.val_injective
      MvPolynomial.X (fun _ => rfl) _
  intro a
  change d a₀ * d a = d (slice m (a₀ m) a) * d (slice m (a m) a₀)
  apply hd.2
  apply Subtype.ext
  change extendD C m a₀ * extendD C m a =
    extendD C m (slice m (a₀ m) a) * extendD C m (slice m (a m) a₀)
  simp only [extendD,hc.slice_eq,slice_fst]
  ring

def fixedD (C : Pattern → R) (m : ℕ) (v : Letter k) (a : Pattern) : R :=
  C a * algebraMap k R (v.val (a m))

lemma fixed_lifts {m : ℕ} {C : Pattern → R} (hc : Depends m C) (v : Letter k) :
    Lifts C (fixedD C m v) m (some v) := by
  intro d hd hne
  obtain ⟨a₀,h0⟩ := hne
  have hn : v.val (a₀ m) ≠ 0 := by
    intro he
    have h := hd.1 [(1,a₀)] (by simp [value,fixedD,he])
    exact h0 (by simpa [value] using h)
  refine ⟨d ∘ slice m (a₀ m), ?_, ⟨a₀,by simpa [slice_same]⟩,
    v,v.val (a₀ m),hn,by simp,?_⟩
  · exact restrict_relation hc hd (AlgHom.id k R) (AlgHom.id k R) Function.injective_id
      (fun i => algebraMap k R (v.val i)) (fun _ => rfl) _
  intro a
  rw [Function.comp_apply,mul_comm (d (slice m (a₀ m) a))]
  apply respects_scale hd
  simp only [fixedD,hc.slice_eq,slice_fst]
  ring

end
end KShift

namespace KShift
noncomputable section
universe u

private theorem strict_quotient {R : Type u} [CommRing R] {I A B : Ideal R}
    (hIA : I ≤ A) (h : A < B) :
    A.map (Ideal.Quotient.mk I) < B.map (Ideal.Quotient.mk I) := by
  refine lt_of_le_of_ne (Ideal.map_mono h.le) fun he => h.ne ?_
  have hh := congrArg (Ideal.comap (Ideal.Quotient.mk I)) he
  rwa [Ideal.comap_map_quotientMk, Ideal.comap_map_quotientMk,
    sup_of_le_right hIA, sup_of_le_right (hIA.trans h.le)] at hh

/-- Find the bottom prime of a chain of length d beneath M in the quotient by I.
Passing from I to that prime preserves the entire chain. -/
private theorem prime_component {R : Type u} [CommRing R] (I M : Ideal R)
    (d : ℕ) (hm : M.IsPrime) (hIM : I ≤ M)
    (hh : (d : ℕ∞) ≤ (M.map (Ideal.Quotient.mk I)).height) :
    ∃ P : Ideal R, P.IsPrime ∧ I ≤ P ∧ P ≤ M ∧
      (d : ℕ∞) ≤ (M.map (Ideal.Quotient.mk P)).height := by
  induction d generalizing M with
  | zero => exact ⟨M, hm, hIM, le_rfl, by simp⟩
  | succ d ih =>
    have hqm := Ideal.isPrime_map_quotientMk_of_isPrime hIM
    rw [Nat.cast_succ] at hh
    have hn := not_le.mpr ((ENat.add_one_le_iff (ENat.natCast_ne_top d)).mp hh)
    rw [Ideal.height_le_iff] at hn
    push Not at hn
    obtain ⟨Q, hQ, hlt, hq⟩ := hn
    let N := Q.comap (Ideal.Quotient.mk I)
    have hIN : I ≤ N := by
      intro x hx
      change Ideal.Quotient.mk I x ∈ Q
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx]
      exact Q.zero_mem
    have he : N.map (Ideal.Quotient.mk I) = Q :=
      Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective Q
    have hNM : N < M := by
      have hle := Ideal.comap_mono (f := Ideal.Quotient.mk I) hlt.le
      rw [Ideal.comap_map_quotientMk, sup_of_le_right hIM] at hle
      refine lt_of_le_of_ne hle fun h => hlt.ne ?_
      exact he.symm.trans (congrArg (Ideal.map (Ideal.Quotient.mk I)) h)
    have hn' : N.IsPrime := Ideal.comap_isPrime _ _
    obtain ⟨P, hP, hIP, hPN, hhP⟩ := ih N hn' hIN (by rwa [he])
    have hPM := hPN.trans hNM.le
    refine ⟨P, hP, hIP, hPM, ?_⟩
    have hN := Ideal.isPrime_map_quotientMk_of_isPrime hPN
    have hM := Ideal.isPrime_map_quotientMk_of_isPrime hPM
    rw [Nat.cast_succ]
    exact (add_le_add_left hhP 1).trans
      (Ideal.height_add_one_le_of_lt_of_isPrime (strict_quotient hPN hNM))

variable {k R : Type u} [Field k] [CommRing R] [Algebra k R] [Algebra.FiniteType k R]

/-- A principal equation through the augmentation costs at most one dimension.
Choose a prime component through that same augmentation. -/
theorem cut (ε : R →ₐ[k] k) (x : R) (d : ℕ) (hx : ε x = 0)
    (he : (d : ℕ∞) + 1 ≤ (RingHom.ker ε).height) :
    ∃ (T : Type u) (_ : CommRing T) (_ : IsDomain T) (_ : Algebra k T)
      (_ : Algebra.FiniteType k T) (φ : R →ₐ[k] T) (δ : T →ₐ[k] k),
      Function.Surjective φ ∧ φ x = 0 ∧ (∀ z, δ (φ z) = ε z) ∧
      (d : ℕ∞) ≤ (RingHom.ker δ).height := by
  have : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing k R
  have hprime := RingHom.ker_isPrime ε
  let I := Ideal.span ({x} : Set R)
  have hi : I ≤ RingHom.ker ε :=
    (Ideal.span_singleton_le_iff_mem _).mpr (RingHom.mem_ker.mpr hx)
  have hr : I.spanFinrank ≤ 1 := by
    simpa only [Set.ncard_singleton] using
      (Submodule.spanFinrank_span_le_ncard_of_finite (R := R) (Set.finite_singleton x))
  have hh : (d : ℕ∞) ≤ ((RingHom.ker ε).map (Ideal.Quotient.mk I)).height := by
    apply (ENat.add_le_add_iff_right (by simp : (1 : ℕ∞) ≠ ⊤)).mp
    refine he.trans ((Ideal.height_le_height_add_spanFinrank_of_le hi).trans ?_)
    exact add_le_add_right (by exact_mod_cast hr) _
  obtain ⟨P, hp, hIP, hPM, hhP⟩ := prime_component I _ d hprime hi hh
  let δ : (R ⧸ P) →ₐ[k] k :=
    Ideal.Quotient.liftₐ P ε (fun _ h => RingHom.mem_ker.mp (hPM h))
  have hker : (RingHom.ker δ).comap (Ideal.Quotient.mk P) = RingHom.ker ε := by
    ext z
    rfl
  refine ⟨R ⧸ P, inferInstance, inferInstance, inferInstance, inferInstance,
    Ideal.Quotient.mkₐ k P, δ, Ideal.Quotient.mk_surjective, ?_, fun _ => rfl, ?_⟩
  · exact Ideal.Quotient.eq_zero_iff_mem.mpr (hIP (Ideal.subset_span (Set.mem_singleton x)))
  · rw [← Ideal.map_comap_of_surjective (Ideal.Quotient.mk P) Ideal.Quotient.mk_surjective
      (RingHom.ker δ), hker]
    exact hhP

/-- Maximal residue fields of finite type algebras over k embed in k. -/
theorem «specialize» [IsDomain R] [IsAlgClosed k] (x : R) (hx : x ≠ 0) :
    ∃ φ : R →ₐ[k] k, φ x ≠ 0 := by
  have : IsJacobsonRing R := isJacobsonRing_of_finiteType (A := k)
  have hrad : (⊥ : Ideal R).jacobson = ⊥ := by
    rw [← Ideal.radical_eq_jacobson]
    exact Ideal.isPrime_bot.radical
  obtain ⟨M, ⟨_, hm⟩, hxM⟩ := Ideal.eq_jacobson_iff_notMem.mp hrad x (by simpa using hx)
  let _ : Field (R ⧸ M) := Ideal.Quotient.field M
  have : Module.Finite k (R ⧸ M) := finite_of_finite_type_of_isJacobsonRing k (R ⧸ M)
  have : Algebra.IsAlgebraic k (R ⧸ M) := Algebra.IsAlgebraic.of_finite _ _
  let ψ : (R ⧸ M) →ₐ[k] k := IsAlgClosed.lift
  refine ⟨ψ.comp (Ideal.Quotient.mkₐ k M), fun h => hxM ?_⟩
  exact Ideal.Quotient.eq_zero_iff_mem.mp (ψ.injective (h.trans (map_zero ψ).symm))

end
end KShift

namespace KShift
noncomputable section
universe u

/-- A chain of primes lifts along a surjection. If the kernel has height at least
two, two further strict steps fit below the lifted chain. -/
private theorem lift_height_two {k A R : Type u} [Field k] [CommRing A] [CommRing R]
    [Algebra k A] [Algebra k R] (θ : A →ₐ[k] R) (hs : Function.Surjective θ)
    (hb : 2 ≤ (RingHom.ker θ).height) (M : Ideal R) (hM : M.IsPrime)
    (d : ℕ) (hh : (d : ℕ∞) ≤ M.height) :
    ((d + 2 : ℕ) : ℕ∞) ≤ (M.comap θ).height := by
  induction d generalizing M with
  | zero =>
    have hle : RingHom.ker θ ≤ M.comap θ := by
      rw [RingHom.ker_eq_comap_bot]
      exact Ideal.comap_mono bot_le
    simpa using hb.trans (Ideal.height_mono hle)
  | succ d ih =>
    rw [Nat.cast_succ] at hh
    have hn := not_le.mpr ((ENat.add_one_le_iff (ENat.natCast_ne_top d)).mp hh)
    rw [Ideal.height_le_iff] at hn
    push Not at hn
    obtain ⟨P, hp, hlt, hP⟩ := hn
    have hlt' : P.comap θ < M.comap θ :=
      lt_of_le_of_ne (Ideal.comap_mono hlt.le)
        (fun e => hlt.ne (Ideal.comap_injective_of_surjective θ hs e))
    rw [Nat.succ_add, Nat.cast_succ]
    exact (add_le_add_left (ih P hp hP) 1).trans
      (Ideal.height_add_one_le_of_lt_of_isPrime hlt')

variable {k R : Type u} [Field k] [CommRing R] [IsDomain R] [Algebra k R]

/-- Evaluate the three new coordinates at (1,X,0), then at (1,0,0).
The two kernels separate the second and third coordinates. -/
theorem grow {C : Pattern → R} {ε : R →ₐ[k] k} {m d : ℕ}
    (hv : Valid C ε m d) (hn : ∃ a, C a ≠ 0) :
    ∃ δ : cone (k := k) C m →ₐ[k] k, ((d + 2 : ℕ) : ℕ∞) ≤ (RingHom.ker δ).height ∧
      ∀ a, δ (ray C m a) = 0 := by
  let V : Fin 3 → Polynomial R := fun i =>
    if i = 0 then 1 else if i = 1 then Polynomial.X else 0
  let j := IsScalarTower.toAlgHom k R (Polynomial R)
  let ψ := (MvPolynomial.aevalTower j V).comp (cone (k := k) C m).val
  let θ := ((Polynomial.aeval (0 : R)).restrictScalars k).comp ψ
  have hu (a : Pattern) (i : Fin 3) : C (Function.update a m i) = C a :=
    hv.1 _ _ (fun b hb => Function.update_of_ne hb.ne _ _)
  have hψ (a : Pattern) :
      ψ (ray C m a) = Polynomial.C (C a) * V (a m) := by
    change (MvPolynomial.aevalTower j V) (extendD C m a) = _
    rw [extendD, map_mul, MvPolynomial.aevalTower_C, MvPolynomial.aevalTower_X]
    rfl
  have hθ (a : Pattern) : θ (ray C m a) = if a m = 0 then C a else 0 := by
    change Polynomial.aeval (0 : R) (ψ (ray C m a)) = _
    rw [hψ, map_mul, Polynomial.aeval_C]
    by_cases h0 : a m = 0
    · simp [V, h0]
    by_cases h1 : a m = 1 <;> simp [V, h0, h1]
  have hsurj : Function.Surjective θ := by
    rw [← AlgHom.range_eq_top]
    apply top_unique
    rw [← hv.2.1]
    apply Algebra.adjoin_le
    rintro _ ⟨a, rfl⟩
    refine ⟨ray C m (Function.update a m 0), ?_⟩
    change θ (ray C m (Function.update a m 0)) = C a
    rw [hθ, Function.update_self, if_pos rfl, hu]
  obtain ⟨a, ha⟩ := hn
  have hfirst : (⊥ : Ideal (cone (k := k) C m)) < RingHom.ker ψ := by
    apply lt_of_le_not_ge bot_le
    intro he
    have hmem : ray (k := k) C m (Function.update a m 2) ∈ RingHom.ker ψ := by
      rw [RingHom.mem_ker, hψ, Function.update_self]
      simp [V]
    have hz := congrArg Subtype.val (Ideal.mem_bot.mp (he hmem))
    change extendD C m (Function.update a m 2) = 0 at hz
    rw [extendD, hu, Function.update_self] at hz
    exact mul_ne_zero (MvPolynomial.C_ne_zero.mpr ha) (MvPolynomial.X_ne_zero 2) hz
  have hsecond : RingHom.ker ψ < RingHom.ker θ := by
    apply lt_of_le_not_ge
    · intro y hy
      rw [RingHom.mem_ker] at hy ⊢
      rw [show θ y = Polynomial.aeval (0 : R) (ψ y) from rfl, hy, map_zero]
    · intro he
      have hmem : ray (k := k) C m (Function.update a m 1) ∈ RingHom.ker θ := by
        rw [RingHom.mem_ker, hθ, Function.update_self]
        simp
      have hz := RingHom.mem_ker.mp (he hmem)
      rw [hψ, hu, Function.update_self] at hz
      have hv1 : V 1 = Polynomial.X := by simp [V]
      exact mul_ne_zero (Polynomial.C_ne_zero.mpr ha) (hv1.symm ▸ Polynomial.X_ne_zero) hz
  have hpψ := RingHom.ker_isPrime ψ
  have hpθ := RingHom.ker_isPrime θ
  have hb : 2 ≤ (RingHom.ker θ).height := by
    have h0 := Ideal.height_add_one_le_of_lt_of_isPrime hfirst
    have h1 := Ideal.height_add_one_le_of_lt_of_isPrime hsecond
    rw [Ideal.height_bot, zero_add] at h0
    exact le_trans (by simpa only [one_add_one_eq_two] using add_le_add_left h0 1) h1
  refine ⟨ε.comp θ, ?_, ?_⟩
  · exact lift_height_two θ hsurj hb (RingHom.ker ε) (RingHom.ker_isPrime ε) d hv.2.2.2
  · intro b
    rw [AlgHom.comp_apply, hθ]
    split
    · exact hv.2.2.1 _
    · exact map_zero _

end
end KShift


namespace KShift
noncomputable section
universe u
variable {k R T : Type u} [Field k] [CommRing R] [CommRing T]
    [Algebra k R] [Algebra k T]

omit [CommRing R] in
lemma Depends.finite {C : Pattern → R} {m : ℕ} (hc : Depends m C) :
    (Set.range C).Finite := by
  let ext := fun a : Fin m → Fin 3 => fun i : ℕ => if h : i < m then a ⟨i,h⟩ else 0
  apply (Set.finite_range (fun a => C (ext a))).subset
  rintro _ ⟨a,rfl⟩
  refine ⟨fun i => a i.val, ?_⟩
  apply hc
  intro i hi
  simp [ext,hi]

lemma Valid.exists_ne [Nontrivial R] {C : Pattern → R} {ε : R →ₐ[k] k} {m d : ℕ}
    (hv : Valid C ε m d) (hd : 0 < d) : ∃ a, C a ≠ 0 := by
  by_contra! h
  have hle : (⊤ : Subalgebra k R) ≤ ⊥ := by
    rw [←hv.2.1]
    apply Algebra.adjoin_le
    rintro _ ⟨a,rfl⟩
    rw [h]
    exact zero_mem _
  have ez : RingHom.ker ε = ⊥ := by
    apply le_bot_iff.mp
    intro x hx
    obtain ⟨c,rfl⟩ := (Algebra.mem_bot (R:=k)).mp (hle (show x ∈ (⊤ : Subalgebra k R) from trivial))
    rw [RingHom.mem_ker,ε.commutes] at hx
    change c = 0 at hx
    rw [hx,map_zero]
    exact zero_mem _
  have hh := hv.2.2.2
  rw [ez,Ideal.height_bot] at hh
  exact (not_le.mpr (by exact_mod_cast hd : (0:ℕ∞) < d)) hh

lemma Valid.comp {C : Pattern → R} {ε : R →ₐ[k] k} {m d e : ℕ}
    (hv : Valid C ε m d) (φ : R →ₐ[k] T) (δ : T →ₐ[k] k)
    (hs : Function.Surjective φ) (hc : ∀ x, δ (φ x) = ε x)
    (he : (e:ℕ∞) ≤ (RingHom.ker δ).height) : Valid (φ ∘ C) δ m e := by
  refine ⟨fun a b h => congrArg φ (hv.1 a b h), ?_, ?_, he⟩
  · rw [Set.range_comp,←AlgHom.map_adjoin,hv.2.1]
    apply top_unique
    intro y _
    obtain ⟨x,rfl⟩ := hs y
    exact ⟨x,trivial,rfl⟩
  intro a
  rw [Function.comp_apply,hc,hv.2.2.1]

lemma fixed_valid {C : Pattern → R} {ε : R →ₐ[k] k} {m d : ℕ}
    (hv : Valid C ε m d) (v : Letter k) : Valid (fixedD C m v) ε (m+1) d := by
  refine ⟨?_,?_,fun a => ?_,hv.2.2.2⟩
  · intro a b h
    rw [fixedD,fixedD,hv.1 a b (fun i hi => h i (by omega)), h m (by omega)]
  · apply top_unique
    rw [←hv.2.1]
    apply Algebra.adjoin_le
    rintro _ ⟨a,rfl⟩
    obtain ⟨i,hi⟩ := Function.ne_iff.mp v.property
    change v.val i ≠ 0 at hi
    let A := Algebra.adjoin k (Set.range (fixedD C m v))
    have hm : fixedD C m v (slice m i a) ∈ A :=
      Algebra.subset_adjoin (Set.mem_range_self _)
    have hmul := A.mul_mem hm (A.algebraMap_mem (v.val i)⁻¹)
    rw [fixedD,hv.1.slice_eq,slice_fst,mul_assoc,←map_mul,mul_inv_cancel₀ hi,
      map_one,mul_one] at hmul
    exact hmul
  rw [fixedD,map_mul,hv.2.2.1,zero_mul]

lemma extend_dep {m : ℕ} {C : Pattern → R} (hc : Depends m C) :
    Depends (m+1) (extendD C m) := by
  intro a b h
  rw [extendD,extendD,hc a b (fun i hi => h i (by omega)), h m (by omega)]

lemma cone_finite {m : ℕ} {C : Pattern → R} (hc : Depends m C) :
    Algebra.FiniteType k (cone (k:=k) C m) :=
  Algebra.FiniteType.adjoin_of_finite (extend_dep hc).finite

lemma ray_gen (m : ℕ) (C : Pattern → R) :
    Algebra.adjoin k (Set.range (ray (k:=k) C m)) = ⊤ := by
  let A := cone (k:=k) C m
  apply Subalgebra.map_injective (show Function.Injective A.val from Subtype.val_injective)
  rw [AlgHom.map_adjoin,←Set.range_comp]
  change A = Subalgebra.map A.val ⊤
  ext x
  exact ⟨fun hx => ⟨⟨x,hx⟩,trivial,rfl⟩,by rintro ⟨z,_,rfl⟩; exact z.property⟩

lemma free_valid [IsDomain R] {m d : ℕ} {C : Pattern → R} {ε : R →ₐ[k] k}
    (hv : Valid C ε m d) (hd : 0 < d) :
    ∃ δ : cone (k:=k) C m →ₐ[k] k, Valid (ray C m) δ (m+1) (d+2) := by
  obtain ⟨δ,hh,hz⟩ := grow hv (hv.exists_ne hd)
  exact ⟨δ,fun a b h => Subtype.ext (extend_dep hv.1 a b h),ray_gen _ _, hz,hh⟩

end
end KShift


namespace KShift
noncomputable section
universe u
variable {k R T : Type u} [Field k] [CommRing R] [CommRing T] [Algebra k R] [Algebra k T]

def realized (C : Pattern → R) (M : Mask (Letter k)) (t : ℕ) (E : ℕ → Form k) (m c : ℕ) : Prop :=
  ∀ f : Pattern → k, Respects C f → (∃ a, f a ≠ 0) →
    ∃ (v : ℕ → Letter k) (r : k), Fits M v ∧ r ≠ 0 ∧
      (∀ a, f a = r * monomial v t m a) ∧
      ∀ j ≤ c, M.b < t+j → value (monomial v t j) (E j) = 0

def Stage (M : Mask (Letter k)) (t : ℕ) (E : ℕ → Form k) (m c d : ℕ) : Prop :=
  ∃ (R : Type u) (_ : CommRing R) (_ : IsDomain R) (_ : Algebra k R)
    (_ : Algebra.FiniteType k R) (C : Pattern → R) (ε : R →ₐ[k] k),
    Valid C ε m d ∧ realized C M t E m c

variable {M : Mask (Letter k)} {t : ℕ} {E : ℕ → Form k} {m c d : ℕ}

lemma letters_nonempty : Nonempty (Letter k) :=
  ⟨⟨fun _ => 1,fun h => one_ne_zero (congrFun h 0)⟩⟩

lemma stage_init (M : Mask (Letter k)) (t : ℕ) (E : ℕ → Form k) (ht : t ≤ M.b) :
    Stage M t E 0 0 1 := by
  let C := fun _ : Pattern => (Polynomial.X : Polynomial k)
  let ε : Polynomial k →ₐ[k] k := Polynomial.aeval (0:k)
  refine ⟨Polynomial k,inferInstance,inferInstance,inferInstance,inferInstance,C,ε,
    ⟨fun _ _ _ => rfl,?_,fun _ => Polynomial.aeval_X _,?_⟩,?_⟩
  · rw [show Set.range C = {Polynomial.X} by ext p; simp [C]]
    exact Polynomial.adjoin_X
  · rw [ENat.natCast_one]
    have hne : (⊥ : Ideal (Polynomial k)) < RingHom.ker ε := by
      apply bot_lt_iff_ne_bot.mpr
      intro he
      have h : Polynomial.X ∈ RingHom.ker ε := Polynomial.aeval_X _
      rw [he,Ideal.mem_bot] at h
      exact Polynomial.X_ne_zero h
    have : (RingHom.ker ε).IsPrime := RingHom.ker_isPrime ε
    have h := Ideal.height_add_one_le_of_lt_of_isPrime hne
    rw [Ideal.height_bot,zero_add] at h
    exact h
  intro f hf hn
  obtain ⟨a₀,ha⟩ := hn
  let v := fun i => (M.data i).getD (Classical.choice letters_nonempty)
  refine ⟨v,f a₀,?_,ha,?_,?_⟩
  · intro i x hx
    simp [v,hx]
  · intro a
    have h : (1:k)*f a = 1*f a₀ := respects_scale hf rfl
    simpa [monomial] using h
  · intro j hj h
    omega

lemma mono_update (v : ℕ → Letter k) (x : Letter k) {j : ℕ} (hj : j ≤ m) :
    monomial (Function.update v (t+m) x) t j = monomial v t j := by
  funext a
  apply Finset.prod_congr rfl
  intro i hi
  have h := Finset.mem_range.mp hi
  rw [Function.update_of_ne (by omega : t+i ≠ t+m)]

lemma realized.step {C : Pattern → R} {D : Pattern → T} (h : realized C M t E m m)
    (hl : Lifts C D m (M.data (t+m))) : realized D M t E (m+1) m := by
  intro f hf hne
  obtain ⟨g,hg,hng,x,z,hz,hs,he⟩ := hl f hf hne
  obtain ⟨v,r,hv,hr,hf',heq⟩ := h g hg hng
  refine ⟨Function.update v (t+m) x, z⁻¹*r,?_,mul_ne_zero (inv_ne_zero hz) hr,?_,?_⟩
  · intro i y hi
    by_cases hix : i = t+m
    · subst i
      rw [Function.update_self]
      exact hs _ hi
    rw [Function.update_of_ne hix]
    exact hv _ _ hi
  · intro a
    have hu : monomial (Function.update v (t+m) x) t (m+1) a =
        monomial v t m a * x.val (a m) := by
      rw [monomial,Finset.prod_range_succ,Function.update_self]
      rw [← mono_update (t:=t) v x (le_refl m)]
      rfl
    rw [hu]
    have h0 := he a
    rw [hf'] at h0
    apply mul_left_cancel₀ hz
    rw [h0]
    field_simp
  · intro j hj
    rw [mono_update v x hj]
    exact heq _ hj

lemma Stage.next_fixed (h : Stage M t E m m d) {v : Letter k}
    (he : M.data (t+m) = some v) : Stage M t E (m+1) m d := by
  obtain ⟨R,_,_,_,_,C,ε,hv,hr⟩ := h
  exact ⟨R,inferInstance,inferInstance,inferInstance,inferInstance,fixedD C m v,ε,
    fixed_valid hv v,hr.step (by rw [he]; exact fixed_lifts hv.1 v)⟩

lemma Stage.next_free (h : Stage M t E m m d) (hd : 0 < d)
    (he : M.data (t+m) = none) : Stage M t E (m+1) m (d+2) := by
  obtain ⟨R,_,_,_,_,C,ε,hv,hr⟩ := h
  obtain ⟨δ,hδ⟩ := free_valid hv hd
  refine ⟨cone (k:=k) C m,inferInstance,inferInstance,inferInstance,cone_finite hv.1,
    ray C m,δ,hδ,hr.step ?_⟩
  rw [he]
  exact ray_lifts hv.1

lemma Stage.hold (h : Stage M t E (m+1) m d) (hb : t+m < M.b) :
    Stage M t E (m+1) (m+1) d := by
  obtain ⟨R,_,_,_,_,C,ε,hv,hr⟩ := h
  refine ⟨R,inferInstance,inferInstance,inferInstance,inferInstance,C,ε,hv,?_⟩
  intro f hf hn
  obtain ⟨v,r,hv,hr,he,_⟩ := hr f hf hn
  exact ⟨v,r,hv,hr,he,fun j hj h => by omega⟩

lemma value_scale (C : Pattern → k) (r : k) (l : Form k) :
    value (fun a => r*C a) l = r * value C l := by
  induction l with
  | nil => simp [value]
  | cons a l ih =>
    simp only [value,List.map_cons,List.sum_cons] at ih ⊢
    rw [ih]
    ring

lemma Stage.impose (h : Stage M t E (m+1) m (d+1)) : Stage M t E (m+1) (m+1) d := by
  obtain ⟨R,_,_,_,_,C,ε,hv,hr⟩ := h
  have hx : ε (value C (E (m+1))) = 0 := by
    rw [←value_map]
    simp [value,hv.2.2.1]
  obtain ⟨T,_,_,_,_,φ,δ,hs,hz,hδ,hheight⟩ :=
    cut ε _ d hx (by simpa using hv.2.2.2)
  refine ⟨T,inferInstance,inferInstance,inferInstance,inferInstance,φ ∘ C,δ,
    hv.comp φ δ hs hδ hheight,?_⟩
  intro f hf hn
  obtain ⟨v,r,hv',hr',he,heq⟩ := hr _ (respects_map φ hf) hn
  refine ⟨v,r,hv',hr',he,?_⟩
  intro j hj h
  by_cases hj' : j ≤ m
  · exact heq _ hj' h
  have hf' := hf.1 (E (m+1)) (by rw [value_map,hz])
  rw [show f = fun a => r * monomial v t (m+1) a from funext he,
    value_scale] at hf'
  rw [show j = m+1 by omega]
  exact (mul_eq_zero.mp hf').resolve_left hr'

end
end KShift


namespace KShift
noncomputable section
universe u
variable {k : Type u} [Field k]

def budget (M : Mask (Letter k)) (i : ℕ) :=
  (bal M.data M.b (i-M.b)).toNat+1

lemma bal_nonneg (M : Mask (Letter k)) (n : ℕ) : 0 ≤ bal M.data M.b n := by
  cases n with
  | zero => simp [bal]
  | succ n => exact (M.good _ (Nat.succ_pos _)).le

lemma budget_pre (M : Mask (Letter k)) (i : ℕ) (hi : i ≤ M.b) :
    budget M i = 1 := by
  simp [budget,Nat.sub_eq_zero_of_le hi,bal]

lemma budget_step (M : Mask (Letter k)) (i : ℕ) (hi : M.b ≤ i) :
    (budget M (i+1):ℤ) = (budget M i:ℤ) + bias M.data i := by
  unfold budget
  simp only [Nat.cast_add,Nat.cast_one, Int.toNat_of_nonneg (bal_nonneg M _)]
  rw [show i+1-M.b = i-M.b+1 by omega,bal,Finset.sum_range_succ,
    Nat.add_sub_of_le hi,bal]
  omega

theorem stages (M : Mask (Letter k)) (t : ℕ) (ht : t ≤ M.b) (E : ℕ → Form k) (m : ℕ) :
    Stage M t E m m (budget M (t+m)) := by
  induction m with
  | zero =>
    rw [Nat.add_zero,budget_pre M t ht]
    exact stage_init M t E ht
  | succ m ih =>
    rw [← Nat.add_assoc]
    by_cases hi : t+m < M.b
    · obtain ⟨x,hx⟩ := Option.isSome_iff_exists.mp (M.fixed _ hi)
      have he : budget M (t+m+1) = budget M (t+m) := by
        rw [budget_pre M _ hi,budget_pre M _ hi.le]
      rw [he]
      exact (ih.next_fixed hx).hold hi
    have he := budget_step M (t+m) (not_lt.mp hi)
    unfold bias at he
    cases hx : M.data (t+m) with
    | none =>
      simp [hx] at he
      apply Stage.impose
      rw [show budget M (t+m+1)+1 = budget M (t+m)+2 by omega]
      exact ih.next_free (Nat.succ_pos _) hx
    | some x =>
      simp [hx] at he
      apply Stage.impose
      rw [show budget M (t+m+1)+1 = budget M (t+m) by omega]
      exact ih.next_fixed hx

theorem solve_forms [IsAlgClosed k] (M : Mask (Letter k)) (t : ℕ) (ht : t ≤ M.b)
    (E : ℕ → Form k) (L : ℕ) :
    ∃ v, Fits M v ∧ ∀ j ≤ L, M.b < t+j → value (monomial v t j) (E j) = 0 := by
  obtain ⟨R,_,_,_,_,C,ε,hv,hr⟩ := stages M t ht E L
  obtain ⟨a,ha⟩ := hv.exists_ne (Nat.succ_pos _)
  obtain ⟨φ,hφ⟩ := «specialize» (k:=k) (C a) ha
  obtain ⟨v,_,h,_,_,he⟩ := hr _ (respects_eval φ C) ⟨a,hφ⟩
  exact ⟨v,h,he⟩

end
end KShift

namespace KShift
noncomputable section
universe u

abbrev Word := List (Fin 3)
abbrev Poly (k : Type u) := List (k × Word)

def Positive {k : Type u} (p : Poly k) : Prop :=
  ∀ a ∈ p, a.2 ≠ []

def mulPoly {k : Type u} [Field k] (p q : Poly k) : Poly k :=
  p.flatMap fun a => q.map fun b => (a.1 * b.1, a.2 ++ b.2)

def evalP {k : Type u} [Field k] (v : ℕ → Letter k) (p : Poly k) : Op k :=
  (p.map fun a => (algebraMap k (RatFunc k) a.1) • (a.2.map (shift v)).prod).sum

end
end KShift

namespace KShift
noncomputable section
universe u

def emptyMask (α : Type u) : Mask α where
  data _ := none
  P := 1
  b := 0
  pos := by decide
  le := by decide
  per _ := rfl
  fixed _ hi := by omega
  plus := by simp [bal, bias]
  good m hm := by simpa [bal, bias] using hm

variable {α : Type u}

private lemma bal_add (f : ℕ → Option α) (b m n : ℕ) :
    bal f b (m+n) = bal f b m + bal f (b+m) n := by
  simp only [bal, Finset.sum_range_add, Nat.add_assoc]

private lemma bal_bounds (f : ℕ → Option α) (b m : ℕ) :
    -(m:ℤ) ≤ bal f b m ∧ bal f b m ≤ m := by
  induction m with
  | zero => simp [bal]
  | succ m ih =>
    have hs : bal f b (m+1) = bal f b m + bias f (b+m) := by
      simp only [bal, Finset.sum_range_succ]
    rw [hs]
    unfold bias
    split <;> omega

private lemma bal_agree {f g : ℕ → Option α} {b m : ℕ}
    (h : ∀ i, b ≤ i → i < b+m → f i = g i) :
    bal f b m = bal g b m := by
  apply Finset.sum_congr rfl
  intro i hi
  have := Finset.mem_range.mp hi
  unfold bias
  rw [h (b+i) (by omega) (by omega)]

private lemma bal_period {f : ℕ → Option α} {P : ℕ}
    (hp : ∀ i, f (i+P) = f i) (b m : ℕ) :
    bal f (P+b) m = bal f b m := by
  apply Finset.sum_congr rfl
  intro i _
  unfold bias
  rw [show P+b+i = b+i+P by omega, hp]

private lemma periodic_multiple {f : ℕ → Option α} {P : ℕ}
    (hp : ∀ i, f (i+P) = f i) (k i : ℕ) : f (i+k*P) = f i := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.succ_mul, ← Nat.add_assoc, hp, ih]

private lemma bal_multiple (M : Mask α) (k : ℕ) :
    (k:ℤ) ≤ bal M.data 0 (k*M.P) := by
  induction k with
  | zero => simp [bal]
  | succ k ih =>
    rw [Nat.succ_mul, Nat.add_comm (k*M.P) M.P, bal_add, Nat.zero_add]
    have hper : bal M.data M.P (k*M.P) = bal M.data 0 (k*M.P) := by
      simpa using bal_period M.per 0 (k*M.P)
    have := M.plus
    omega

/- A forced initial block followed by a strictly positive walk has its
   unique minimum at the end of the block. Positive total balance preserves
   this minimum on concatenating periods. -/
private lemma propagate_balance {f : ℕ → Option α} {P b : ℕ}
    (hp : 0 < P) (hper : ∀ i, f (i+P) = f i)
    (hfixed : ∀ i, i < b → (f i).isSome) (hpos : 0 < bal f 0 P)
    (hgood : ∀ m, 0 < m → b+m ≤ P → 0 < bal f b m) :
    ∀ m, 0 < m → 0 < bal f b m := by
  have hb : bal f 0 b = -(b:ℤ) := by
    calc
      _ = ∑ _ ∈ Finset.range b, (-1:ℤ) := by
        apply Finset.sum_congr rfl
        intro i hi
        simp [bias, hfixed i (Finset.mem_range.mp hi)]
      _ = _ := by simp
  have hmin (n : ℕ) (hne : n ≠ b) : bal f 0 b < bal f 0 n := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases hlt : n < b
      · have := (bal_bounds f 0 n).1
        omega
      by_cases hle : n ≤ P
      · have hg := hgood (n-b) (by omega) (by omega)
        have hh := bal_add f 0 b (n-b)
        rw [Nat.add_sub_of_le (by omega : b ≤ n), Nat.zero_add] at hh
        omega
      · have hm : bal f 0 b ≤ bal f 0 (n-P) := by
          rcases eq_or_ne (n-P) b with h | h
          · rw [h]
          · exact (ih (n-P) (by omega) h).le
        have hh := bal_add f 0 P (n-P)
        rw [Nat.add_sub_of_le (by omega : P ≤ n), Nat.zero_add] at hh
        have he : bal f P (n-P) = bal f 0 (n-P) := by
          simpa using bal_period hper 0 (n-P)
        omega
  intro m hm
  have hh := hmin (b+m) (by omega)
  rw [bal_add, Nat.zero_add] at hh
  omega

/-- Prescribe an arbitrarily long prefix by repeating it at a sufficiently
    long period. Choosing the prefix length divisible by the old period
    makes the old balance condition apply immediately after the new block. -/
theorem prescribe {α : Type u} (M : Mask α) (m : ℕ) (v : ℕ → α) (h : Fits M v) :
    ∃ N : Mask α, Refines M N ∧ m ≤ N.b ∧ ∀ i < m, N.data i = some (v i) := by
  let L := (m+1)*M.P
  let Q := (2*L+1)*M.P
  have hP := M.pos
  have hm : m ≤ L := by
    have := Nat.mul_le_mul_left (m+1) hP
    unfold L
    omega
  have hQ : 0 < Q := Nat.mul_pos (by omega) hP
  have hle : L+M.b ≤ Q := by
    have := Nat.mul_le_mul_left (2*L) hP
    have hb := M.le
    unfold Q
    rw [Nat.succ_mul]
    omega
  have hLper : ∀ i, M.data (i+L) = M.data i := periodic_multiple M.per (m+1)
  have hQper : ∀ i, M.data (i+Q) = M.data i := periodic_multiple M.per (2*L+1)
  have hmod (i : ℕ) : M.data (i%Q) = M.data i := by
    have hh := periodic_multiple hQper (i/Q) (i%Q)
    rw [Nat.mul_comm (i/Q) Q, Nat.mod_add_div] at hh
    exact hh.symm
  let d (i : ℕ) := if i%Q < L then some (v (i%Q)) else M.data i
  have dper (i : ℕ) : d (i+Q) = d i := by
    simp only [d, Nat.add_mod_right, hQper]
  have dhead (i : ℕ) (hi : i < L) : d i = some (v i) := by
    simp [d, Nat.mod_eq_of_lt (by omega : i < Q), hi]
  have dtail (i : ℕ) (hi : L ≤ i) (hu : i < Q) : d i = M.data i := by
    simp [d, Nat.mod_eq_of_lt hu, Nat.not_lt.mpr hi]
  have dfixed (i : ℕ) (hi : i < L+M.b) : (d i).isSome := by
    by_cases hl : i < L
    · rw [dhead i hl]
      rfl
    · have h₁ := hLper (i-L)
      rw [Nat.sub_add_cancel (by omega : L ≤ i)] at h₁
      rw [dtail i (by omega) (by omega), h₁]
      exact M.fixed _ (by omega)
  -- At most 2L units of balance are lost, out of at least 2L+1.
  have dpos : 0 < bal d 0 Q := by
    have high : ((2*L+1 : ℕ):ℤ) ≤ bal M.data 0 Q := bal_multiple M (2*L+1)
    have same : bal d L (Q-L) = bal M.data L (Q-L) :=
      bal_agree fun i h₁ h₂ => dtail i h₁ (by omega)
    have h₁ := bal_add d 0 L (Q-L)
    have h₂ := bal_add M.data 0 L (Q-L)
    rw [Nat.add_sub_of_le (by omega : L ≤ Q), Nat.zero_add] at h₁ h₂
    have h₃ := (bal_bounds d 0 L).1
    have h₄ := (bal_bounds M.data 0 L).2
    omega
  have dgood : ∀ k, 0 < k → 0 < bal d (L+M.b) k := by
    apply propagate_balance hQ dper dfixed dpos
    intro k hk hk'
    have same : bal d (L+M.b) k = bal M.data (L+M.b) k :=
      bal_agree fun i h₁ h₂ => dtail i (by omega) (by omega)
    rw [same, bal_period hLper]
    exact M.good k hk
  let N : Mask α := ⟨d, Q, L+M.b, hQ, hle, dper, dfixed, dpos, dgood⟩
  refine ⟨N, ⟨dvd_mul_left _ _, Nat.le_add_left _ _, ?_⟩,
    hm.trans (Nat.le_add_right _ _), fun i hi => dhead i (hi.trans_le hm)⟩
  intro i x hx
  change d i = some x
  unfold d
  split
  · rw [h _ _ ((hmod i).trans hx)]
  · exact hx

end
end KShift

namespace KShift
noncomputable section
universe u

theorem refine_trans {α : Type u} {M N L : Mask α}
    (h : Refines M N) (g : Refines N L) : Refines M L :=
  ⟨h.1.trans g.1, h.2.1.trans g.2.1, fun i x hi => g.2.2 i x (h.2.2 i x hi)⟩

theorem fixed_block {α : Type u} {M : Mask α} {i j : ℕ} {x : α}
    (h : M.data i = some x) : M.data (i + j*M.P) = some x :=
  (periodic_multiple M.per j i).trans h

/-- Compatible prescriptions fix at most one value at each coordinate.
    A coordinate that stays free forever may be filled arbitrarily. -/
private lemma limit_word {α : Type u} [Nonempty α] (C : ℕ → Mask α)
    (hC : ∀ j, Refines (C j) (C (j+1))) :
    ∃ v : ℕ → α, ∀ j, Fits (C j) v := by
  have hmono (j k : ℕ) (hjk : j ≤ k) : Refines (C j) (C k) := by
    induction k, hjk using Nat.le_induction with
    | base => exact ⟨dvd_rfl, le_rfl, fun _ _ h => h⟩
    | succ k _ ih => exact refine_trans ih (hC k)
  have hex (i : ℕ) : ∃ x : α, ∀ j y, (C j).data i = some y → x = y := by
    by_cases hm : ∃ k x, (C k).data i = some x
    · obtain ⟨k, x, hk⟩ := hm
      refine ⟨x, fun j y hj => ?_⟩
      rcases le_total k j with h | h
      · exact Option.some.inj (((hmono k j h).2.2 i x hk).symm.trans hj)
      · exact Option.some.inj (hk.symm.trans ((hmono j k h).2.2 i y hj))
    · exact ⟨Classical.choice inferInstance, fun j y hj => (hm ⟨j, y, hj⟩).elim⟩
  choose v hv using hex
  exact ⟨v, fun j i x hi => hv i j x hi⟩

/-- Meet countably many conditions by refining once for each condition. -/
theorem universal {α β : Type u} [Nonempty α] [Countable β]
    (Good : β → (ℕ → α) → Prop)
    (h : ∀ y : β, ∀ M : Mask α, ∃ N : Mask α, Refines M N ∧ ∀ v, Fits N v → Good y v) :
    ∃ v, ∀ y, Good y v := by
  cases isEmpty_or_nonempty β with
  | inl hb => exact ⟨fun _ => Classical.choice inferInstance, fun y => isEmptyElim y⟩
  | inr hb =>
    obtain ⟨s, hs⟩ := exists_surjective_nat β
    choose extend hext using h
    let C : ℕ → Mask α := Nat.rec (motive := fun _ => Mask α) (emptyMask α)
      (fun j M => extend (s j) M)
    have hstep (j : ℕ) : Refines (C j) (C (j+1)) := (hext (s j) (C j)).1
    obtain ⟨v, hv⟩ := limit_word C hstep
    refine ⟨v, fun y => ?_⟩
    obtain ⟨j, rfl⟩ := hs y
    exact (hext (s j) (C j)).2 v (hv (j+1))

end
end KShift

namespace KShift
noncomputable section
universe u

private def symbolValue {k : Type u} [Field k] (a : Letter k) : RatFunc k :=
  algebraMap k (RatFunc k) (a.val 0) + RatFunc.X *
    (algebraMap k (RatFunc k) (a.val 1) + RatFunc.X * algebraMap k (RatFunc k) (a.val 2))

/-- Each nonzero letter gives a nonzero polynomial in the indeterminate. -/
private theorem symbol_ne {k : Type u} [Field k] (a : Letter k) : symbolValue a ≠ 0 := by
  open Polynomial in
  let p : Polynomial k := C (a.val 0) + X * (C (a.val 1) + X * C (a.val 2))
  intro he
  have hp : p = 0 := by
    apply RatFunc.algebraMap_injective k
    rw [← RatFunc.aeval_X_left_eq_algebraMap, map_zero]
    simpa only [symbolValue, p, map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C] using he
  have h₀ : a.val 0 = 0 := by
    simpa [p] using congrArg Polynomial.constantCoeff hp
  have hq : Polynomial.C (a.val 1) + Polynomial.X * Polynomial.C (a.val 2) = 0 := by
    simpa [p, h₀, Polynomial.X_ne_zero] using hp
  have h₁ : a.val 1 = 0 := by
    simpa using congrArg Polynomial.constantCoeff hq
  have h₂ : a.val 2 = 0 := by simpa [h₁, Polynomial.X_ne_zero] using hq
  apply a.property
  funext i
  fin_cases i
  · exact h₀
  · exact h₁
  · exact h₂

/-- The recurrence for a fixed vector is solvable on all sequences. -/
private theorem fixed_vector {k : Type u} [Field k] (v : ℕ → Letter k) :
    ∃ w : Carrier k, w ≠ 0 ∧
      shift v 0 w + (RatFunc.X : RatFunc k) •
        (shift v 1 w + (RatFunc.X : RatFunc k) • shift v 2 w) = w := by
  let w : Carrier k := Nat.rec (motive := fun _ => RatFunc k) 1
    (fun i z => (symbolValue (v i))⁻¹ * z)
  refine ⟨w, fun he => one_ne_zero (α := RatFunc k) (congrFun he 0), ?_⟩
  funext i
  have hw : w (i+1) = (symbolValue (v i))⁻¹ * w i := rfl
  simp only [shift, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  calc
    _ = symbolValue (v i) * w (i+1) := by unfold symbolValue; ring
    _ = w i := by rw [hw, ← mul_assoc, mul_inv_cancel₀ (symbol_ne _), one_mul]

open Koethe

/-- The square of the companion matrix has entries in the ideal, while the
first row of each power acts nontrivially on (w, t • w). -/
private theorem companion_obstruction {R K V : Type*} [Ring R] [Field K]
    [AddCommGroup V] [Module K V] (φ : R →+* Module.End K V)
    (I : TwoSidedIdeal R) (hmat : IsNil (TwoSidedIdeal.matrix (Fin 2) I))
    {b c : R} (hb : b ∈ I) (hc : c ∈ I) (t : K) (w : V) (hw : w ≠ 0)
    (he : t • (φ b w + φ c (t • w)) = w) : False := by
  let H : Matrix (Fin 2) (Fin 2) R := !![b, c; 1, 0]
  have h00 : H 0 0 = b := rfl
  have h01 : H 0 1 = c := rfl
  have h10 : H 1 0 = 1 := rfl
  have h11 : H 1 1 = 0 := rfl
  have hmem : H ^ 2 ∈ TwoSidedIdeal.matrix (Fin 2) I := by
    rw [TwoSidedIdeal.mem_matrix]
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [pow_two, Matrix.mul_apply, Fin.sum_univ_two, H]
    · exact I.add_mem (I.mul_mem_left _ _ hb) hc
    · exact I.mul_mem_left _ _ hc
    · exact hb
    · exact hc
  have step (x y : R) :
      t • (φ (x*b+y) w + φ (x*c) (t • w)) = φ x w + φ y (t • w) := by
    rw [map_add, LinearMap.add_apply, map_mul, map_mul,
      Module.End.mul_apply, Module.End.mul_apply, add_right_comm,
      ← map_add, smul_add, ← map_smul, he, ← map_smul]
  have hr (m : ℕ) :
      t^m • (φ ((H^m) 0 0) w + φ ((H^m) 0 1) (t • w)) = w := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ t, mul_smul, pow_succ H]
      simp only [Matrix.mul_apply, Fin.sum_univ_two, h00, h01, h10, h11,
        mul_one, mul_zero, add_zero, step]
      exact ih
  obtain ⟨m, hm⟩ := hmat _ hmem
  rw [← pow_mul] at hm
  exact hw (by simpa [hm] using (hr (2*m)).symm)

theorem blocks {k : Type u} [Field k] (v : ℕ → Letter k) (R : Subring (Op k))
    (I : TwoSidedIdeal R) (hI : IsNil I)
    (hw : ∀ j : Fin 3, ∃ x : R, x ∈ I ∧ x.val = shift v j) :
    ¬ (type_of% @Koethe.KotherConjecture.variants.two_by_two_matrix.{u}) := by
  intro hmat
  obtain ⟨a₀, ha₀, e₀⟩ := hw 0
  obtain ⟨a₁, ha₁, e₁⟩ := hw 1
  obtain ⟨a₂, ha₂, e₂⟩ := hw 2
  obtain ⟨w, hw₀, hfix⟩ := fixed_vector v
  let t := (RatFunc.X : RatFunc k)
  let φ : R →+* Op k := R.subtype
  have hu := (hI a₀ ha₀).isUnit_one_sub
  let g : R := ↑hu.unit⁻¹
  have hg : g * (1 - a₀) = 1 := hu.val_inv_mul
  have he : t • (φ a₁ w + φ a₂ (t • w)) = φ (1 - a₀) w := by
    rw [map_smul, map_sub, LinearMap.sub_apply, map_one, Module.End.one_apply]
    apply eq_sub_of_add_eq
    rw [add_comm]
    change a₀.val w + t • (a₁.val w + t • a₂.val w) = w
    rw [e₀, e₁, e₂]
    exact hfix
  refine companion_obstruction φ I (hmat hI)
    (I.mul_mem_left g _ ha₁) (I.mul_mem_left g _ ha₂) t w hw₀ ?_
  rw [map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply,
    ← map_add, ← map_smul, he, ← Module.End.mul_apply, ← map_mul,
    hg, map_one, Module.End.one_apply]

end
end KShift

namespace KShift
noncomputable section
universe u

private theorem weighted_append {k : Type u} [Field k] (v : ℕ → Letter k) (p q : Poly k) :
    evalP v (p ++ q) = evalP v p + evalP v q := by simp [evalP]

private theorem weighted_cons {k : Type u} [Field k] (v : ℕ → Letter k)
    (a : k × Word) (p : Poly k) :
    evalP v (a :: p) = evalP v [a] + evalP v p := by simp [evalP]

private theorem weighted_row {k : Type u} [Field k] (v : ℕ → Letter k)
    (a : k × Word) (q : Poly k) :
    evalP v (q.map fun b => (a.1 * b.1, a.2 ++ b.2)) = evalP v [a] * evalP v q := by
  induction q with
  | nil => simp [evalP]
  | cons b q ih =>
    rw [List.map_cons, weighted_cons, weighted_cons v b, mul_add, ih]
    congr 1
    simp [evalP, List.prod_append, mul_smul]
    exact smul_comm _ _ _

theorem evalP_mul {k : Type u} [Field k] (v : ℕ → Letter k) (p q : Poly k) :
    evalP v (mulPoly p q) = evalP v p * evalP v q := by
  induction p with
  | nil => simp [mulPoly, evalP]
  | cons a p ih =>
    change evalP v ((q.map fun b => (a.1 * b.1, a.2 ++ b.2)) ++ mulPoly p q) = _
    rw [weighted_append, weighted_row, ih, weighted_cons v a p, add_mul]

private theorem weighted_neg {k : Type u} [Field k] (v : ℕ → Letter k) (p : Poly k) :
    evalP v (mulPoly [(-1, [])] p) = -evalP v p := by
  rw [evalP_mul]
  simp [evalP]

private theorem positive_mul {k : Type u} [Field k] {p q : Poly k}
    (h : Positive p ∨ Positive q) : Positive (mulPoly p q) := by
  intro a ha
  obtain ⟨b, hb, hmap⟩ := List.mem_flatMap.mp ha
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hmap
  rcases h with h | h
  · simp [h b hb]
  · simp [h c hc]

private def evalRing {k : Type u} [Field k] (v : ℕ → Letter k) : Subring (Op k) where
  carrier := Set.range (evalP v)
  zero_mem' := ⟨[], by simp [evalP]⟩
  one_mem' := ⟨[(1, [])], by simp [evalP]⟩
  add_mem' := by
    rintro _ _ ⟨p, rfl⟩ ⟨q, rfl⟩
    exact ⟨p ++ q, weighted_append v p q⟩
  neg_mem' := by
    rintro _ ⟨p, rfl⟩
    exact ⟨_, weighted_neg v p⟩
  mul_mem' := by
    rintro _ _ ⟨p, rfl⟩ ⟨q, rfl⟩
    exact ⟨_, evalP_mul v p q⟩

private def evalIdeal {k : Type u} [Field k] (v : ℕ → Letter k) :
    TwoSidedIdeal (evalRing v) :=
  .mk' {x | ∃ p : Poly k, Positive p ∧ evalP v p = x.val}
    ⟨[], by simp [Positive], by simp [evalP]⟩
    (by
      rintro x y ⟨p, hp, ep⟩ ⟨q, hq, eq⟩
      refine ⟨p ++ q, ?_, (weighted_append v p q).trans (congrArg₂ (· + ·) ep eq)⟩
      intro a ha
      exact (List.mem_append.mp ha).elim (hp a) (hq a))
    (by
      rintro x ⟨p, hp, ep⟩
      exact ⟨mulPoly [(-1, [])] p, positive_mul (.inr hp),
        (weighted_neg v p).trans (congrArg Neg.neg ep)⟩)
    (by
      rintro x y ⟨q, hq, eq⟩
      obtain ⟨p, ep⟩ := x.property
      exact ⟨mulPoly p q, positive_mul (.inr hq),
        (evalP_mul v p q).trans (congrArg₂ (· * ·) ep eq)⟩)
    (by
      rintro x y ⟨p, hp, ep⟩
      obtain ⟨q, eq⟩ := y.property
      exact ⟨mulPoly p q, positive_mul (.inl hp),
        (evalP_mul v p q).trans (congrArg₂ (· * ·) ep eq)⟩)

private theorem evalIdeal_mem {k : Type u} [Field k] (v : ℕ → Letter k) (x : evalRing v) :
    x ∈ evalIdeal v ↔ ∃ p : Poly k, Positive p ∧ evalP v p = x.val :=
  TwoSidedIdeal.mem_mk' _ _ _ _ _ _ x

/-- Positive-degree words generate a two-sided ideal inside the unital ring of
all evaluated expressions. It contains the three shifts as linear words. -/
theorem to_matrix {k : Type u} [Field k] (v : ℕ → Letter k)
    (h : ∀ p : Poly k, Positive p → IsNilpotent (evalP v p)) :
    ¬ (type_of% @Koethe.KotherConjecture.variants.two_by_two_matrix.{u}) := by
  refine blocks v (evalRing v) (evalIdeal v) ?_ ?_
  · intro x hx
    obtain ⟨p, hp, ep⟩ := (evalIdeal_mem v x).mp hx
    obtain ⟨m, hm⟩ := h p hp
    rw [ep] at hm
    exact ⟨m, Subtype.ext hm⟩
  · intro j
    have he : evalP v [(1, [j])] = shift v j := by simp [evalP]
    refine ⟨⟨shift v j, ⟨_, he⟩⟩, (evalIdeal_mem v _).mpr ?_, rfl⟩
    exact ⟨[(1, [j])], by simp [Positive], he⟩

end
end KShift

namespace KShift
noncomputable section
universe u

/-- Propagate the vanishing of D consecutive rows backwards through a full period. -/
theorem kills {k : Type u} [Field k] (A : Op k) (P D N : ℕ) (hP : 0 < P)
    (hband : ∀ i (w : Carrier k), (∀ j, i < j → j ≤ i + D → w j = 0) → A w i = 0)
    (hzero : ∀ i (w : Carrier k), i % P < D → (A^N) w i = 0) : IsNilpotent A := by
  have hbase (s d i : ℕ) (w : Carrier k) (hl : s*P ≤ i) (hu : i < s*P + D) :
      (A^(N+d)) w i = 0 := by
    rw [pow_add, Module.End.mul_apply]
    apply hzero
    calc
      i % P = (i - s*P + s*P) % P := by rw [Nat.sub_add_cancel hl]
      _ = (i - s*P) % P := by simp
      _ ≤ i - s*P := Nat.mod_le _ _
      _ < D := by omega
  have spread (s d i : ℕ) (w : Carrier k) (hl : s*P ≤ i+d) (hu : i < s*P + D) :
      (A^(N+d)) w i = 0 := by
    induction d generalizing i with
    | zero => exact hbase s 0 i w hl hu
    | succ d ih =>
      by_cases hi : s*P ≤ i
      · exact hbase s (d+1) i w hi hu
      rw [Nat.add_succ, pow_succ', Module.End.mul_apply]
      exact hband _ _ fun j hj hj' => ih j (by omega) (by omega)
  refine ⟨N + P, ?_⟩
  apply LinearMap.ext
  intro w
  funext i
  have hdiv := Nat.mod_add_div i P
  have hmod := Nat.mod_lt i hP
  apply spread (i/P + 1) P i w <;>
    rw [Nat.add_mul, one_mul, Nat.mul_comm (i/P) P] <;> omega

end
end KShift

namespace KShift
noncomputable section
universe u
variable {k : Type u} [Field k]

private def paddedWord (l : Word) : Pattern := fun i => l[i]?.getD 0

private theorem word_action (v : ℕ → Letter k) (l : Word) (w : Carrier k) (t : ℕ) :
    (l.map (shift v)).prod w t =
      algebraMap k (RatFunc k) (monomial v t l.length (paddedWord l)) * w (t+l.length) := by
  induction l generalizing t with
  | nil => simp [monomial]
  | cons a l ih =>
    have hm : monomial v t (l.length+1) (paddedWord (a::l)) =
        (v t).val a * monomial v (t+1) l.length (paddedWord l) := by
      unfold monomial
      rw [Finset.prod_range_succ', mul_comm]
      simp [paddedWord, add_comm, add_left_comm]
    rw [List.map_cons, List.prod_cons, Module.End.mul_apply, List.length_cons, hm]
    change algebraMap k (RatFunc k) ((v t).val a) *
      ((l.map (shift v)).prod w (t+1)) = _
    rw [ih, map_mul, mul_assoc, show t+1+l.length = t+(l.length+1) by omega]

private def degreeForm (p : Poly k) (m : ℕ) : Form k :=
  (p.filter fun a => a.2.length == m).map fun a => (a.1, paddedWord a.2)

private theorem single_action (v : ℕ → Letter k) (a : k × Word) (w : Carrier k) (t : ℕ) :
    evalP v [a] w t = algebraMap k (RatFunc k)
      (a.1 * monomial v t a.2.length (paddedWord a.2)) * w (t+a.2.length) := by
  simp [evalP, word_action, mul_assoc]

private theorem grouped_action (v : ℕ → Letter k) (p : Poly k) (w : Carrier k)
    (t : ℕ) (S : Finset ℕ) (hS : ∀ a ∈ p, a.2.length ∈ S) :
    evalP v p w t = ∑ m ∈ S,
      algebraMap k (RatFunc k) (value (monomial v t m) (degreeForm p m)) * w (t+m) := by
  induction p with
  | nil => simp [evalP, degreeForm, value]
  | cons a p ih =>
    have ha := hS a List.mem_cons_self
    have hp : ∀ b ∈ p, b.2.length ∈ S := fun b hb => hS b (List.mem_cons_of_mem _ hb)
    have hterm (m : ℕ) :
        algebraMap k (RatFunc k) (value (monomial v t m) (degreeForm (a::p) m)) * w (t+m) =
          (if a.2.length = m then evalP v [a] w t else 0) +
          algebraMap k (RatFunc k) (value (monomial v t m) (degreeForm p m)) * w (t+m) := by
      by_cases h : a.2.length = m
      · subst m
        simp [degreeForm, value, single_action, add_mul]
      · simp [degreeForm, h]
    simp_rw [hterm]
    rw [Finset.sum_add_distrib, weighted_cons, LinearMap.add_apply, Pi.add_apply, ih hp]
    simp [ha]

omit [Field k] in
private theorem word_bound (p : Poly k) : ∃ D : ℕ, ∀ a ∈ p, a.2.length ≤ D := by
  induction p with
  | nil => exact ⟨0, by simp⟩
  | cons a p ih =>
    obtain ⟨D, hD⟩ := ih
    refine ⟨max a.2.length D, ?_⟩
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · exact le_max_left _ _
    · exact (hD b hb).trans (le_max_right _ _)

private theorem positive_power (p : Poly k) (hp : Positive p)
    (D : ℕ) (hD : ∀ a ∈ p, a.2.length ≤ D) (N : ℕ) :
    ∃ q : Poly k, (∀ v : ℕ → Letter k, evalP v q = evalP v p ^ N) ∧
      ∀ a ∈ q, a.2.length ∈ Finset.Icc N (D*N) := by
  induction N with
  | zero =>
    exact ⟨[(1, [])], fun v => by simp [evalP], by simp⟩
  | succ N ih =>
    obtain ⟨q, hq, hlen⟩ := ih
    refine ⟨mulPoly q p, fun v => by rw [evalP_mul, hq, pow_succ], ?_⟩
    intro a ha
    obtain ⟨b, hb, hmap⟩ := List.mem_flatMap.mp ha
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hmap
    obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp (hlen b hb)
    have h₁ := List.length_pos_iff.mpr (hp c hc)
    have h₂ := hD c hc
    simp only [Finset.mem_Icc, List.length_append, Nat.mul_succ]
    omega

/-- Grouping the words of the Nth power by degree gives one multilinear
form per possible displacement from the starting row. -/
theorem expand (p : Poly k) (hp : Positive p) :
    ∃ D : ℕ, (∀ (v : ℕ → Letter k) (i : ℕ) (w : Carrier k),
      (∀ j, i < j → j ≤ i + D → w j = 0) → evalP v p w i = 0) ∧
      ∀ N : ℕ, ∃ E : ℕ → Form k, ∀ (v : ℕ → Letter k) (t : ℕ),
      (∀ m, N ≤ m → m ≤ D*N → value (monomial v t m) (E m) = 0) →
      ∀ w : Carrier k, (evalP v p ^ N) w t = 0 := by
  obtain ⟨D, hD⟩ := word_bound p
  refine ⟨D, ?_, ?_⟩
  · intro v i w hw
    have hdeg : ∀ a ∈ p, a.2.length ∈ Finset.Icc 1 D :=
      fun a ha => Finset.mem_Icc.mpr ⟨List.length_pos_iff.mpr (hp a ha), hD a ha⟩
    rw [grouped_action v p w i _ hdeg]
    refine Finset.sum_eq_zero fun m hm => ?_
    obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp hm
    rw [hw (i+m) (by omega) (by omega), mul_zero]
  · intro N
    obtain ⟨q, hq, hlen⟩ := positive_power p hp D hD N
    refine ⟨degreeForm q, ?_⟩
    intro v t hv w
    rw [← hq v, grouped_action v q w t _ hlen]
    refine Finset.sum_eq_zero fun m hm => ?_
    obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp hm
    rw [hv m hl hu, map_zero, zero_mul]

end
end KShift


namespace KShift
noncomputable section
universe u
variable {k : Type u} [Field k]

def Expansion (p : Poly k) (D : ℕ) : Prop :=
  ∀ N : ℕ, ∃ E : ℕ → Form k, ∀ (v : ℕ → Letter k) (t : ℕ),
    (∀ m, N ≤ m → m ≤ D*N → value (monomial v t m) (E m) = 0) →
    ∀ w : Carrier k, (evalP v p ^ N) w t = 0

lemma fit_of_refines {α : Type u} {M N : Mask α} {v : ℕ → α}
    (h : Refines M N) (hv : Fits N v) : Fits M v :=
  fun i x hi => hv _ _ (h.2.2 i x hi)

lemma force_row [IsAlgClosed k] (p : Poly k) (D : ℕ) (he : Expansion p D)
    (M : Mask (Letter k)) (t : ℕ) (ht : t ≤ M.b) :
    ∃ N : Mask (Letter k), Refines M N ∧ t+1 ≤ N.b ∧
      ∃ a : ℕ, ∀ v, Fits N v → ∀ j (w : Carrier k), (evalP v p ^ a) w (t+j*N.P) = 0 := by
  let a := M.b+1
  obtain ⟨E,hE⟩ := he a
  obtain ⟨u,hu,hu'⟩ := solve_forms M t ht E (D*a)
  obtain ⟨N,hN,hb,hs⟩ := prescribe M (t+D*a+1) u hu
  refine ⟨N,hN,by omega,a,?_⟩
  intro v hv j
  apply hE
  intro m hml hmu
  have hmono : monomial v (t+j*N.P) m = monomial u t m := by
    funext σ
    apply Finset.prod_congr rfl
    intro i hi
    have hi' := Finset.mem_range.mp hi
    have hfix := fixed_block (j:=j) (hs (t+i) (by omega))
    rw [show t+j*N.P+i = t+i+j*N.P by omega,hv _ _ hfix]
  rw [hmono]
  exact hu' m hmu (by unfold a at hml; omega)

lemma force_band [IsAlgClosed k] (p : Poly k) (D : ℕ) (he : Expansion p D)
    (M : Mask (Letter k)) (d : ℕ) :
    ∃ N : Mask (Letter k), Refines M N ∧ d ≤ N.b ∧
      ∃ a : ℕ, ∀ v, Fits N v → ∀ t < d, ∀ j (w : Carrier k),
        (evalP v p ^ a) w (t+j*N.P) = 0 := by
  induction d with
  | zero =>
    exact ⟨M,⟨dvd_refl _,le_refl _, fun _ _ h => h⟩,Nat.zero_le _,0,
      fun _ _ _ ht => (Nat.not_lt_zero _ ht).elim⟩
  | succ d ih =>
    obtain ⟨L,hL,hl,a,ha⟩ := ih
    obtain ⟨N,hN,hb,b,hd⟩ := force_row p D he L d hl
    refine ⟨N,refine_trans hL hN,hb,a+b,?_⟩
    intro v hv t ht j w
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ ht) with rfl|ht
    · rw [Nat.add_comm a b,pow_add,Module.End.mul_apply]
      exact hd v hv j _
    rw [pow_add,Module.End.mul_apply]
    obtain ⟨q,hq⟩ := hN.1
    rw [hq, Nat.mul_comm L.P q,←Nat.mul_assoc j q]
    exact ha v (fit_of_refines hN hv) t ht (j*q) _

lemma force_nil [IsAlgClosed k] (p : Poly k) (hp : Positive p) (M : Mask (Letter k)) :
    ∃ N : Mask (Letter k), Refines M N ∧ ∀ v, Fits N v → IsNilpotent (evalP v p) := by
  obtain ⟨D,hband,he⟩ := expand p hp
  obtain ⟨N,hN,_,a,ha⟩ := force_band p D he M D
  refine ⟨N,hN,fun v hv => kills _ _ _ a N.pos (hband v) ?_⟩
  intro i w hi
  have hz := ha v hv (i%N.P) hi (i/N.P) w
  rwa [Nat.mul_comm (i/N.P),Nat.mod_add_div] at hz

theorem nil_shifts (k : Type u) [Field k] [IsAlgClosed k] [Countable k] :
    ∃ v : ℕ → Letter k, ∀ p : Poly k, Positive p → IsNilpotent (evalP v p) := by
  let _ : Nonempty (Letter k) := letters_nonempty
  obtain ⟨v,hv⟩ := universal (fun p : {p : Poly k // Positive p} =>
    fun v => IsNilpotent (evalP v p.val)) (fun p M => force_nil p.val p.property M)
  exact ⟨v,fun p hp => hv ⟨p,hp⟩⟩

end
end KShift


namespace KShift
open Koethe
universe u v

/-- A countable algebraically closed field in any universe supplies the weights. -/
theorem two : ¬ (type_of% @Koethe.KotherConjecture.variants.two_by_two_matrix.{u}) := by
  let F := ULift.{u} (ZMod 2)
  let k := AlgebraicClosure F
  let _ : Countable k := by
    apply Set.countable_univ_iff.mp
    apply (Algebraic.countable F k).mono
    exact fun x _ => Algebra.IsAlgebraic.isAlgebraic x
  obtain ⟨v,h⟩ := nil_shifts k
  exact to_matrix v h

theorem arbitrary_matrix :
    ¬ (type_of% @Koethe.KotherConjecture.variants.general_matrix.{u,v}) := by
  intro h
  apply two.{u}
  intro R _ I hI
  classical
  apply isNil_matrix_of_equiv (Equiv.ulift.{v} (α:=Fin 2))
  convert h hI (ULift.{v} (Fin 2))

end KShift


namespace OpenProblemsAttempt
open Koethe
open scoped Classical


theorem solution.{u_1,u_2} : ¬ (∀ {R : Type u_1} [Ring R] (n : Type u_2) [Fintype n],
    TwoSidedIdeal.matrix n (KotheRadical R) = KotheRadical (Matrix n n R)) :=
  fun h => KShift.arbitrary_matrix.{u_1,u_2}
    (KotherConjecture.variants.general_matrix_of_matrixOver_KotherRadical h)

end OpenProblemsAttempt
