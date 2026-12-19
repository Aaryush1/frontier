import Alternating
/-!  The Krenn–Gu equation system. -/
open MonochromaticQuantumGraph
namespace OpenProblemsAttempt.KG
noncomputable section
variable {A B I : Type} [DecidableEq I]

def sel (T : Finset I) (a b : I → A) (i : I) := if i ∈ T then b i else a i

def altSum (S : Finset I) (a b : I → A) (f : (I → A) → (I → A) → ℂ) :=
  ∑ T ∈ S.powerset, (-1 : ℂ) ^ T.card * f (sel T a b) (sel T b a)

lemma alt_eval (S : Finset I) (a b : I → A) (k : I → A → B) (f : Binary B) :
    alt (S.val.map fun i => (k i (a i),k i (b i))) f =
      altSum S a b (fun u v => f (S.val.map fun i => k i (u i))
        (S.val.map fun i => k i (v i))) := by
  induction S using Finset.induction_on generalizing f with
  | empty => simp [altSum]
  | @insert i S hi ih =>
    rw [Finset.insert_val_of_notMem hi,Multiset.map_cons,alt_cons,ih]
    unfold altSum
    rw [Finset.sum_powerset_insert hi,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro T hT
    have sub := Finset.mem_powerset.mp hT
    have h : i ∉ T := fun hi' => hi (sub hi')
    have eq (u v : I → A) :
        S.val.map (fun j => k j (sel (insert i T) u v j)) =
        S.val.map (fun j => k j (sel T u v j)) := by
      apply Multiset.map_congr rfl
      intro j hj
      have ne : j ≠ i := by rintro rfl; exact hi hj
      simp [sel,ne]
    simp only [Multiset.map_cons,eq,
      Finset.card_insert_of_notMem h,pow_succ]
    simp only [sel,Finset.mem_insert,true_or,h,if_true,if_false]
    ring

/-- Any simultaneous reindexing of the rows preserves the transfer equation. -/
lemma move_map (f : Binary B) (k : A → B) (l r : Multiset A) :
    move f (l.map k) (r.map k) = move (fun x y => f (x.map k) (y.map k)) l r := by
  simp only [move,each_map,Multiset.map_cons]

def form (S : Finset I) (a b : I → A) (f g : (I → A) → ℂ) :=
  altSum S a b (fun u v => f u * g v)

lemma form_swap (S : Finset I) (a b : I → A) (f g : (I → A) → ℂ)
    (hf : ∀ u v, (∀ i ∈ S, u i = v i) → f u = f v)
    (hg : ∀ u v, (∀ i ∈ S, u i = v i) → g u = g v) :
    form S a b f g = (-1 : ℂ)^S.card * form S a b g f := by
  unfold form altSum
  rw [Finset.mul_sum]
  refine Finset.sum_bij' (fun T _ => S \ T) (fun T _ => S \ T)
    (fun _ _ => Finset.mem_powerset.mpr Finset.sdiff_subset)
    (fun _ _ => Finset.mem_powerset.mpr Finset.sdiff_subset)
    (fun _ h => Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp h))
    (fun _ h => Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp h)) ?_
  intro T h
  have sub := Finset.mem_powerset.mp h
  have eq (u v : I → A) : ∀ i ∈ S, sel T u v i = sel (S \ T) v u i := by
    intro i hi
    by_cases h : i ∈ T <;> simp [sel,hi,h]
  dsimp only
  rw [hf _ _ (eq a b),hg _ _ (eq b a),← mul_assoc ((-1:ℂ)^S.card),← pow_add]
  have e : S.card + (S \ T).card = T.card + 2*(S \ T).card := by
    rw [Finset.card_sdiff_of_subset sub]
    have := Finset.card_le_card sub
    omega
  rw [e,pow_add,pow_mul,show (-1:ℂ)^2=1 by norm_num,one_pow]
  ring

lemma form_zero (S : Finset I) (a b : I → A) (f : (I → A) → ℂ) :
    form S a b f (fun _ => 0) = 0 := by simp [form,altSum]

lemma form_sub (S : Finset I) (a b : I → A) (f g h : (I → A) → ℂ) :
    form S a b f (fun u => g u - h u) = form S a b f g - form S a b f h := by
  simp only [form,altSum,mul_sub,Finset.sum_sub_distrib]

lemma form_scale (S : Finset I) (a b : I → A) (f g : (I → A) → ℂ) (c : ℂ) :
    form S a b f (fun u => c * g u) = c * form S a b f g := by
  unfold form altSum
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intros
  ring

lemma form_each (S : Finset I) (a b : I → A) (f : (I → A) → ℂ)
    (s : Multiset B) (g : B → Multiset B → (I → A) → ℂ) :
    form S a b f (fun u => each s (fun x r => g x r u)) =
      each s (fun x r => form S a b f (g x r)) := by
  induction s using Multiset.induction generalizing g with
  | empty => exact form_zero _ _ _ _
  | cons x s ih =>
    simp only [each_cons]
    rw [← ih]
    simp only [form,altSum,mul_add,Finset.sum_add_distrib]

end
end OpenProblemsAttempt.KG

namespace OpenProblemsAttempt.KG
noncomputable section
abbrev Col := Fin 3
abbrev Wd (I : Type) := I → Col
abbrev Lab (I : Type) := I × Col
abbrev Net (I : Type) := Cov (Lab I)
abbrev Nd (I : Type) := Lab I ⊕ Lab I
abbrev Rows (I : Type) := Multiset (Lab I)

variable {I : Type}
def textAt (S : Finset I) (w : Wd I) : Rows I := S.val.map fun i => (i,w i)

def Pure (S : Finset I) (w : Wd I) (a : Col) := ∀ i ∈ S, w i = a

def delta (S : Finset I) (a : Col) (w : Wd I) : ℂ := by
  classical
  exact if Pure S w a then 1 else 0

lemma delta_eq {S : Finset I} {a : Col} {w : Wd I} (h : Pure S w a) : delta S a w = 1 := by
  classical
  exact if_pos h

lemma delta_ne {S : Finset I} {a : Col} {w : Wd I} (h : ¬ Pure S w a) : delta S a w = 0 := by
  classical
  exact if_neg h

lemma textAt_congr (S : Finset I) {w v : Wd I} (h : ∀ i ∈ S, w i = v i) :
    textAt S w = textAt S v :=
  Multiset.map_congr rfl fun i hi => congrArg (Prod.mk i) (h i hi)

lemma textAt_ins [DecidableEq I] (S : Finset I) {i : I} (hi : i ∉ S) (w : Wd I) :
    textAt (insert i S) w = (i,w i) ::ₘ textAt S w := by
  simp [textAt,Finset.insert_val_of_notMem hi]

variable (c : Net I)

def extCov : Cov (Nd I) where
  w x y := match x,y with
    | .inl u,.inl v => c.w u v
    | .inl u,.inr v => c.w u v
    | .inr u,.inl v => c.w u v
    | .inr _,.inr _ => 0
  symm := by rintro (x|x) (y|y) <;> first | exact c.symm x y | rfl

def valMom (L t : Rows I) := (extCov c).wick (t.map Sum.inl + L.map Sum.inr)
def mom (S : Finset I) (L : Rows I) (w : Wd I) := valMom c L (textAt S w)

lemma congr_mom (S : Finset I) (L : Rows I) {w v : Wd I} (h : ∀ i ∈ S, w i = v i) :
    mom c S L w = mom c S L v := congrArg (valMom c L) (textAt_congr S h)

lemma empty_rows (S : Finset I) (w : Wd I) : mom c S 0 w = c.wick (textAt S w) := by
  unfold mom valMom
  rw [Multiset.map_zero,add_zero]
  exact c.wick_map (extCov c) Sum.inl (fun _ _ => rfl) _

lemma expand_row (a : Lab I) (L t : Rows I) :
    valMom c (a ::ₘ L) t = each t fun b r => c.w a b * valMom c L r := by
  unfold valMom
  rw [Multiset.map_cons,Multiset.add_cons,Cov.wick_cons,each_append,each_map,each_map]
  have z : each L (fun y r => (extCov c).w (.inr a) (.inr y) *
      (extCov c).wick (t.map Sum.inl + r.map Sum.inr)) = 0 := by
    apply each_zero
    intros
    exact zero_mul _
  rw [z,add_zero]
  rfl

lemma too_many (L t : Rows I) (h : t.card < L.card) : valMom c L t = 0 := by
  induction L using Multiset.induction generalizing t with
  | empty => simp at h
  | cons a L ih =>
    rw [expand_row]
    apply each_zero
    intro b r hr
    subst t
    simp at h
    rw [ih r h,mul_zero]

lemma expand_site (a : Lab I) (L t : Rows I) :
    valMom c L (a ::ₘ t) =
      valMom c (a ::ₘ L) t + each L (fun b r => c.w a b * valMom c r t) := by
  rw [expand_row]
  unfold valMom
  rw [Multiset.map_cons,Multiset.cons_add,Cov.wick_cons,each_append,each_map,each_map]
  rfl

lemma one_row (a : Lab I) (t : Rows I) :
    valMom c {a} t = c.wick (a ::ₘ t) := by
  rw [← Multiset.cons_zero,expand_row,Cov.wick_cons]
  apply each_eq
  intro b r _
  have e : valMom c 0 r = c.wick r := by
    unfold valMom
    rw [Multiset.map_zero,add_zero]
    exact c.wick_map (extCov c) Sum.inl (fun _ _ => rfl) _
  rw [e]

variable [DecidableEq I]

def K (S : Finset I) (a b : Wd I) (l r : Rows I) :=
  form S a b (mom c S l) (mom c S r)

lemma ward (S : Finset I) (a b : Wd I) (l r : Rows I) :
    move (K c S a b) l r = 0 := by
  let k (i : I) (x : Col) : Nd I := .inl (i,x)
  let p := S.val.map fun i => (k i (a i),k i (b i))
  have h := (extCov c).ward p (l.map Sum.inr) (r.map Sum.inr)
  rw [move_map] at h
  convert h using 2
  funext x y
  unfold Cov.pair p
  rw [alt_eval]
  simp only [K,form,mom,valMom,textAt,Cov.product,k,Multiset.map_map,Function.comp_def]

lemma K_swap (S : Finset I) (a b : Wd I) (l r : Rows I) :
    K c S a b l r = (-1:ℂ)^S.card * K c S a b r l :=
  form_swap _ _ _ _ _ (fun _ _ h => congr_mom c _ _ h) (fun _ _ h => congr_mom c _ _ h)

end
end OpenProblemsAttempt.KG

