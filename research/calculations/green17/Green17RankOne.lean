import FormalConjectures.GreensOpenProblems.«17»

/-!
# A rank-one recurrence criterion for Green 17(ii)

This file proves a conditional result. The unresolved premise is
RankRecurrence, a finite 3-term progression problem for matrices over
the field of three elements. Transfer.bound and transfer are unconditional
implications, with no postulates about that premise.

The sampling approach is inspired by the balanced-direction reduction in
https://github.com/lefttosolve2/open-math-agents/pull/166616. Here random
quadratic evaluations give a uniform bit on every nonzero rank-one direction,
with an explicit sampling constant.
-/
namespace OpenProblemsAttempt
noncomputable section
open Classical Finset Green17

abbrev vec (m : ℕ) := Fin m → ZMod 3
abbrev G (m : ℕ) := Fin m → Fin m → ZMod 3
def rankOne {m : ℕ} (u : vec m) : G m := fun i j => u i * u j

namespace Probe
variable {m : ℕ}

/-- Averaging a quadratic evaluation with an additional zero produces
a balanced bit on every nonzero rank-one direction. -/
def bit (q : Fin 4) (x : ZMod 3) := if q = 0 then 0 else x*x

def dot (w u : vec m) := ∑ i, w i * u i

def eval (w : vec m × Fin 4) : G m →+ ZMod 3 where
  toFun X := if w.2 = 0 then 0 else ∑ i, ∑ j, w.1 i * (w.1 j * X i j)
  map_zero' := by simp
  map_add' X Y := by
    by_cases h : w.2 = 0 <;> simp [h,mul_add,sum_add_distrib]

theorem eval_rankOne (w : vec m × Fin 4) (u : vec m) :
    eval w (rankOne u) = bit w.2 (dot w.1 u) := by
  change (if w.2 = 0 then 0 else ∑ i, ∑ j,
    w.1 i * (w.1 j * rankOne u i j)) = _
  by_cases h : w.2 = 0
  · simp [h,bit]
  simp only [h,if_false,bit,dot,rankOne,Finset.sum_mul,Finset.mul_sum]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  ring

theorem table (x b : ZMod 3) :
    (∑ a : Fin 3, ∑ q : Fin 4, if bit q (x+(a.val : ZMod 3)) = b then 1 else 0) ≤ (6 : ℕ) := by
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  revert x b
  decide

theorem count (u : vec m) (hu : u ≠ 0) (b : ZMod 3) :
    #{w : vec m × Fin 4 | eval w (rankOne u) = b} * 2 ≤ Fintype.card (vec m × Fin 4) := by
  obtain ⟨i,hi⟩ : ∃ i, u i ≠ 0 := by
    by_contra! h
    exact hu (funext h)
  let v (a : Fin 3) : vec m := Pi.single i ((a.val : ZMod 3) / u i)
  have hv (a : Fin 3) (w : vec m) : dot (w + v a) u = dot w u + (a.val : ZMod 3) := by
    simp [dot, v, add_mul, sum_add_distrib, Pi.single_apply, ite_mul, hi]
  let F (w : vec m) := ∑ q : Fin 4, if eval (w,q) (rankOne u) = b then (1:ℕ) else 0
  have sh (a : Fin 3) : (∑ w, F (w + v a)) = ∑ w, F w :=
    Equiv.sum_comp (Equiv.addRight (v a)) F
  have hb (w : vec m) : (∑ a : Fin 3, F (w + v a)) ≤ 6 := by
    simp only [F,eval_rankOne,hv]
    exact table _ _
  have h := Finset.sum_le_sum (s := univ) (fun w _ => hb w)
  rw [Finset.sum_comm] at h
  simp only [sh, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at h
  rw [card_filter,Fintype.sum_prod_type,Fintype.card_prod,Fintype.card_fin]
  change (∑ w, F w) * 2 ≤ _
  omega

end Probe

theorem probes (m : ℕ) :
    ∃ (Ω : Type) (_ : Fintype Ω) (_ : Nonempty Ω) (L : Ω → G m →+ ZMod 3),
      ∀ u : vec m, u ≠ 0 →
        (∀ w, L w (rankOne u) = 0 ∨ L w (rankOne u) = 1) ∧
        (∀ b : ZMod 3, #{w : Ω | L w (rankOne u) = b} * 2 ≤ Fintype.card Ω) := by
  refine ⟨vec m × Fin 4, inferInstance, inferInstance, Probe.eval, ?_⟩
  intro u hu
  refine ⟨?_, Probe.count u hu⟩
  intro w
  rw [Probe.eval_rankOne]
  exact (by decide : ∀ (q : Fin 4) (x : ZMod 3), Probe.bit q x = 0 ∨ Probe.bit q x = 1) _ _

/-- Coordinatewise independent probes retain the one-dimensional fibre bound. -/
theorem probe_product {Ω : Type} [Fintype Ω] {n : ℕ} (f : Ω → ZMod 3)
    (hf : ∀ b, #{w : Ω | f w = b} * 2 ≤ Fintype.card Ω) (d : vec n) :
    #{w : Fin n → Ω | (fun i => f (w i)) = d} * 2^n ≤ (Fintype.card Ω)^n := by
  let S (i : Fin n) := univ.filter fun w => f w = d i
  have he : (univ.filter fun w : Fin n → Ω => (fun i => f (w i)) = d) =
      Fintype.piFinset S := by
    ext w
    simp [Fintype.mem_piFinset,S,funext_iff]
  rw [he,Fintype.card_piFinset]
  have h := Finset.prod_le_prod (s := univ) (f := fun i => #(S i) * 2)
    (g := fun _ => Fintype.card Ω) (fun _ _ => Nat.zero_le _) (fun i _ => hf (d i))
  simpa only [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin] using h

/-- A finite recurrence statement for rank-one directions, at reciprocal density. -/
def RankRecurrence : Prop :=
  ∀ k : ℕ, 0 < k → ∃ m : ℕ, ∀ B : Finset (G m), Fintype.card (G m) ≤ k * #B →
    ∃ (X : G m) (u : vec m), u ≠ 0 ∧ X ∈ B ∧ X + rankOne u ∈ B ∧
      X + 2 • rankOne u ∈ B

namespace Transfer
variable {m n k : ℕ} {Ω : Type} [Fintype Ω]

def allowed (A : Finset (vec n)) : Finset (vec n × vec n) :=
  (univ ×ˢ {0}) ∪ univ.filter fun p => IsRestrictedAP A p.1 p.2

theorem allowed_size (A : Finset (vec n)) :
    #(allowed A) ≤ 3^n + numRestrictedAPs A := by
  unfold allowed
  refine (card_union_le _ _).trans ?_
  rw [card_product,card_singleton,mul_one,card_univ,show Fintype.card (vec n) = 3^n by
    simp [vec,ZMod.card]]
  unfold numRestrictedAPs
  simp only [Nat.card_eq_fintype_card,Fintype.card_subtype]
  exact le_rfl

abbrev Seed (Ω : Type) (n : ℕ) := (Fin n → Ω) × vec n

def mapProbe (L : Ω → G m →+ ZMod 3) (w : Fin n → Ω) : G m →+ vec n where
  toFun X i := L (w i) X
  map_zero' := by ext; simp
  map_add' X Y := by ext; simp

def start (L : Ω → G m →+ ZMod 3) (X : G m) (s : Seed Ω n) : vec n :=
  s.2 + mapProbe L s.1 X

def pair (L : Ω → G m →+ ZMod 3) (X : G m) (u : vec m) (s : Seed Ω n) :
    vec n × vec n := (start L X s, mapProbe L s.1 (rankOne u))

theorem bad_count (L : Ω → G m →+ ZMod 3) (X : G m) (u : vec m)
    (hf : ∀ b, #{w : Ω | L w (rankOne u) = b} * 2 ≤ Fintype.card Ω)
    (D : Finset (vec n × vec n)) :
    #{s : Seed Ω n | pair L X u s ∈ D} * 2^n ≤ #D * (Fintype.card Ω)^n := by
  have h (p : vec n × vec n) :
      #{s : Seed Ω n | pair L X u s = p} * 2^n ≤ (Fintype.card Ω)^n := by
    refine le_trans (Nat.mul_le_mul_right _ ?_)
      (probe_product (fun w => L w (rankOne u)) hf p.2)
    apply card_le_card_of_injOn Prod.fst
    · intro s hs
      exact mem_filter.mpr ⟨mem_univ _,congrArg Prod.snd (mem_filter.mp hs).2⟩
    · intro s hs t ht he
      have hst := congrArg Prod.fst ((mem_filter.mp hs).2.trans (mem_filter.mp ht).2.symm)
      change s.2 + mapProbe L s.1 X = t.2 + mapProbe L t.1 X at hst
      rw [he] at hst
      exact Prod.ext he (add_right_cancel hst)
  have hb := sum_le_sum (s := D) fun p _ => h p
  rw [← sum_mul, sum_card_fiberwise_eq_card_filter, sum_const, smul_eq_mul] at hb
  exact hb

def fibre (L : Ω → G m →+ ZMod 3) (A : Finset (vec n)) (X : G m) :
    Finset (Seed Ω n) := univ.filter fun s => start L X s ∈ A

theorem fibre_size (L : Ω → G m →+ ZMod 3) (A : Finset (vec n)) (X : G m) :
    #(fibre L A X) = (Fintype.card Ω)^n * #A := by
  rw [fibre,card_filter,Fintype.sum_prod_type]
  have hh (w : Fin n → Ω) : (∑ t : vec n, if start L X (w,t) ∈ A then 1 else 0) = #A := by
    change (∑ t : vec n, if t + mapProbe L w X ∈ A then 1 else 0) = #A
    have hg := Equiv.sum_comp (Equiv.addRight (mapProbe L w X))
      (fun y => if y ∈ A then (1:ℕ) else 0)
    exact hg.trans (by simp)
  simp_rw [hh]
  rw [sum_const,smul_eq_mul,card_univ,Fintype.card_fun,Fintype.card_fin]

def kept (L : Ω → G m →+ ZMod 3) (A : Finset (vec n)) (s : Seed Ω n) :
    Finset (G m) :=
  univ.filter fun X => start L X s ∈ A ∧
    ∀ u : vec m, u ≠ 0 → pair L X u s ∉ allowed A

omit [Fintype Ω] in
theorem kept_small (L : Ω → G m →+ ZMod 3) (A : Finset (vec n)) (s : Seed Ω n)
    (hbin : ∀ u : vec m, u ≠ 0 → ∀ w, L w (rankOne u) = 0 ∨ L w (rankOne u) = 1)
    (hrec : ∀ B : Finset (G m), Fintype.card (G m) ≤ k * #B →
      ∃ (X : G m) (u : vec m), u ≠ 0 ∧ X ∈ B ∧ X + rankOne u ∈ B ∧
        X + 2 • rankOne u ∈ B) :
    k * #(kept L A s) ≤ Fintype.card (G m) := by
  by_contra! h
  obtain ⟨X,u,hu,hx,hy,hz⟩ := hrec _ h.le
  apply (mem_filter.mp hx).2.2 u hu
  by_cases hd : mapProbe L s.1 (rankOne u) = 0
  · exact mem_union_left _ (mem_product.mpr ⟨mem_univ _,mem_singleton.mpr hd⟩)
  refine mem_union_right _ (mem_filter.mpr ⟨mem_univ _,hd,fun i => hbin u hu (s.1 i),
    (mem_filter.mp hx).2.1,?_,?_⟩)
  · simpa only [pair,start,map_add,add_assoc] using (mem_filter.mp hy).2.1
  · simpa only [pair,start,map_add,map_nsmul,add_assoc] using (mem_filter.mp hz).2.1

theorem deleted (L : Ω → G m →+ ZMod 3) (A : Finset (vec n)) (X : G m)
    (hbal : ∀ u : vec m, u ≠ 0 → ∀ b, #{w : Ω | L w (rankOne u) = b} * 2 ≤ Fintype.card Ω) :
    #(fibre L A X) * 2^n ≤ #{s | X ∈ kept L A s} * 2^n +
      3^m * ((3^n + numRestrictedAPs A) * (Fintype.card Ω)^n) := by
  let D := Finset.univ.erase (0 : vec m)
  let bad (u : vec m) := univ.filter fun s => pair L X u s ∈ allowed A
  have hs : fibre L A X ⊆ (univ.filter fun s => X ∈ kept L A s) ∪ D.biUnion bad := by
    intro s hs
    by_cases hx : X ∈ kept L A s
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,hx⟩)
    have hh : ¬ ∀ u : vec m, u ≠ 0 → pair L X u s ∉ allowed A :=
      fun h => hx (mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hs).2,h⟩)
    push Not at hh
    obtain ⟨u,hu,hp⟩ := hh
    exact mem_union_right _ (mem_biUnion.mpr
      ⟨u,mem_erase.mpr ⟨hu,mem_univ _⟩,mem_filter.mpr ⟨mem_univ _,hp⟩⟩)
  have ha := Nat.mul_le_mul_right (2^n) ((card_le_card hs).trans (card_union_le _ _))
  rw [add_mul] at ha
  refine ha.trans (Nat.add_le_add_left ?_ _)
  refine le_trans (Nat.mul_le_mul_right _ card_biUnion_le) ?_
  rw [sum_mul]
  refine le_trans (sum_le_sum fun u hu => bad_count L X u (hbal u (mem_erase.mp hu).1)
    (allowed A)) ?_
  rw [sum_const,smul_eq_mul]
  have hd : #D ≤ 3^m := by simpa [vec,ZMod.card] using card_le_univ D
  exact Nat.mul_le_mul hd (Nat.mul_le_mul_right _ (allowed_size A))

theorem bound (A : Finset (vec n))
    (hrec : ∀ B : Finset (G m), Fintype.card (G m) ≤ k * #B →
      ∃ (X : G m) (u : vec m), u ≠ 0 ∧ X ∈ B ∧ X + rankOne u ∈ B ∧
        X + 2 • rankOne u ∈ B) :
    k * 2^n * #A ≤ 6^n + k * 3^m * (3^n + numRestrictedAPs A) := by
  obtain ⟨Ω,_,_,L,hL⟩ := probes m
  let S := ∑ s : Seed Ω n, #(kept L A s)
  let C := Fintype.card (G m)
  let W := (Fintype.card Ω)^n
  have hm : k * S ≤ (W*3^n) * C := by
    have hh := sum_le_sum (s := univ) fun s _ =>
      kept_small L A s (fun u hu => (hL u hu).1) hrec
    rw [← Finset.mul_sum,sum_const,smul_eq_mul,card_univ] at hh
    simpa only [S,C,W,G,Seed,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,vec,ZMod.card] using hh
  have hd := sum_le_sum (s := univ) fun X _ => deleted L A X (fun u hu => (hL u hu).2)
  simp_rw [fibre_size] at hd
  rw [sum_const,smul_eq_mul,card_univ,sum_add_distrib,sum_const,smul_eq_mul,card_univ,
    ← sum_mul] at hd
  have hs : (∑ X : G m, #{s | X ∈ kept L A s}) = S := by
    simp only [card_filter]
    rw [sum_comm]
    unfold S
    simp
  rw [hs] at hd
  have hp : 0 < C * W := Nat.mul_pos Fintype.card_pos (by unfold W; positivity)
  apply Nat.le_of_mul_le_mul_left _ hp
  calc
    _ = k * (C * (W * #A * 2^n)) := by ring
    _ ≤ k * (S * 2^n + C * (3^m * ((3^n + numRestrictedAPs A) * W))) :=
      Nat.mul_le_mul_left _ hd
    _ = k * S * 2^n + C * W * (k * 3^m * (3^n + numRestrictedAPs A)) := by ring
    _ ≤ W * 3^n * C * 2^n + C * W * (k * 3^m * (3^n + numRestrictedAPs A)) :=
      Nat.add_le_add (Nat.mul_le_mul_right _ hm) le_rfl
    _ = _ := by rw [show 6 = (3:ℕ)*2 by rfl,mul_pow]; ring

end Transfer

open Filter in
theorem transfer (hr : RankRecurrence) :
    ∀ α : ℝ, 0 < α → ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ A : Finset (𝔽₃ n),
      α * 3 ^ n ≤ (A.card : ℝ) → c * 6 ^ n ≤ (numRestrictedAPs A : ℝ) := by
  intro α hα
  obtain ⟨k,hk⟩ := exists_nat_gt (3 / α)
  have hka := (div_lt_iff₀ hα).mp hk
  have hp : 0 < k := by exact_mod_cast (lt_trans (by positivity) hk : 0 < (k:ℝ))
  obtain ⟨m,hm⟩ := hr k hp
  let C := k*3^m
  have hC : 0 < C := by unfold C; positivity
  refine ⟨1 / (C : ℝ),by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop C] with n hn
  intro A ha
  have hl : 3 * 3^n ≤ k * #A := by
    have h := mul_le_mul_of_nonneg_left ha (show 0 ≤ (k:ℝ) by positivity)
    rw [← mul_assoc] at h
    exact_mod_cast le_trans (mul_le_mul_of_nonneg_right hka.le (by positivity)) h
  have h₁ : 3 * 6^n ≤ k * 2^n * #A := by
    rw [show (6:ℕ) = 3*2 by rfl,mul_pow]
    exact (by linarith [Nat.mul_le_mul_right (2^n) hl])
  have h₂ : C * 3^n ≤ 6^n := by
    rw [show (6:ℕ) = 2*3 by rfl,mul_pow]
    exact Nat.mul_le_mul_right _ (hn.trans Nat.lt_two_pow_self.le)
  have h₃ : 3 * 6^n ≤ 6^n + C * (3^n + numRestrictedAPs A) :=
    h₁.trans (Transfer.bound A hm)
  rw [mul_add] at h₃
  have ht : 6^n ≤ C * numRestrictedAPs A := by omega
  rw [div_mul_eq_mul_div,one_mul]
  apply (div_le_iff₀ (by positivity : 0 < (C:ℝ))).mpr
  rw [mul_comm]
  exact_mod_cast ht
#print axioms transfer

end
end OpenProblemsAttempt
