import FormalConjectures.Paper.MonochromaticQuantumGraph
/-! A discrete transfer identity for the Krenn–Gu equation system. -/
open MonochromaticQuantumGraph
/-
This self-contained proof follows the two-replica strategy of rrajasek95,
Krenn–Gu conjecture, Formal Conjectures PR 6627. See the mathematical outline
at github.com/rrajasek95/krenn-conjecture, commit 56f495ae.
The unweighted obstruction is due to Bogdanov and appears in
Chandran–Gajjala–Illickan, arXiv:2407.00303.

Here one discrete transfer rule replaces the polynomial rotation argument.
We count labelled matching responses, take an extremal list to eliminate
higher responses, and propagate a finite recurrence to get the endpoint
identity. The last step connects this to the exact ordered list used by
the pinned catalog. The same general result covers the special cases.
-/

/- A discrete transfer proof after rrajasek95, Krenn–Gu (Formal Conjectures
PR 6627, 56f495ae). Every auxiliary entry represents a labelled occurrence.
The transfer identity is proved by changing a single replica index. -/
namespace OpenProblemsAttempt.KG
noncomputable section
variable {A B : Type}

/-- Sum over choices of a single occurrence, remembering the remainder. -/
def each (s : Multiset A) : (A → Multiset A → ℂ) → ℂ :=
  s.recOn (C := fun _ => (A → Multiset A → ℂ) → ℂ)
    (fun _ => 0) (fun a t g f => f a t + g fun b u => f b (a ::ₘ u))
    (by
      intro a b t g
      apply heq_of_eq
      ext1 f
      dsimp
      rw [add_left_comm]
      congr 2
      apply congrArg g
      funext x r
      rw [Multiset.cons_swap])

@[simp] lemma each_nil (f : A → Multiset A → ℂ) : each 0 f = 0 := rfl

lemma each_cons (s : Multiset A) (a : A) (f : A → Multiset A → ℂ) :
    each (a ::ₘ s) f = f a s + each s (fun b t => f b (a ::ₘ t)) := by
  simp only [each,Multiset.recOn_cons]

lemma each_eq {s : Multiset A} {f g : A → Multiset A → ℂ}
    (hf : ∀ a r, a ::ₘ r = s → f a r = g a r) : each s f = each s g := by
  induction s using Multiset.induction generalizing f g with
  | empty => rfl
  | cons x s ih =>
    rw [each_cons,each_cons,hf x s rfl]
    exact congrArg (_ + ·) (ih fun y t h =>
      hf y (x ::ₘ t) (by rw [Multiset.cons_swap,h]))

lemma each_zero {s : Multiset A} {f : A → Multiset A → ℂ}
    (hf : ∀ a r, a ::ₘ r = s → f a r = 0) : each s f = 0 := by
  induction s using Multiset.induction generalizing f with
  | empty => rfl
  | cons x s ih =>
    rw [each_cons,hf x s rfl,zero_add]
    exact ih fun y t h => hf y (x ::ₘ t) (by rw [Multiset.cons_swap,h])

lemma each_plus (s : Multiset A) (f g : A → Multiset A → ℂ) :
    each s (fun a r => f a r + g a r) = each s f + each s g := by
  induction s using Multiset.induction generalizing f g with
  | empty => simp
  | cons x s ih => rw [each_cons,each_cons,each_cons,ih]; ring

lemma each_left (c : ℂ) (s : Multiset A) (f : A → Multiset A → ℂ) :
    each s (fun a r => c * f a r) = c * each s f := by
  induction s using Multiset.induction generalizing f with
  | empty => simp
  | cons x s ih => rw [each_cons,each_cons,ih,mul_add]

lemma each_right (c : ℂ) (s : Multiset A) (f : A → Multiset A → ℂ) :
    each s (fun a r => f a r * c) = each s f * c := by
  induction s using Multiset.induction generalizing f with
  | empty => simp
  | cons x s ih => rw [each_cons,each_cons,ih,add_mul]

lemma each_append (s t : Multiset A) (f : A → Multiset A → ℂ) :
    each (s+t) f = each s (fun a r => f a (r+t)) + each t (fun a r => f a (s+r)) := by
  induction s using Multiset.induction generalizing f with
  | empty => simp
  | cons x s ih =>
    simp only [Multiset.cons_add,each_cons,ih,add_assoc]

lemma each_map (s : Multiset A) (k : A → B) (f : B → Multiset B → ℂ) :
    each (s.map k) f = each s (fun a r => f (k a) (r.map k)) := by
  induction s using Multiset.induction generalizing f with
  | empty => simp
  | cons x s ih => simp only [Multiset.map_cons,each_cons,ih]

lemma each_swap (s : Multiset A) (f : A → A → Multiset A → ℂ) :
    each s (fun a r => each r (fun b u => f a b u)) =
    each s (fun b r => each r (fun a u => f a b u)) := by
  induction s using Multiset.induction generalizing f with
  | empty => rfl
  | cons x s ih =>
    simp only [each_cons,each_plus]
    rw [ih (fun a b t => f a b (x ::ₘ t))]
    ring

lemma each_comm (s : Multiset A) (t : Multiset B) (f : A → Multiset A → B → Multiset B → ℂ) :
    each s (fun a r => each t (fun b u => f a r b u)) =
    each t (fun b u => each s (fun a r => f a r b u)) := by
  induction s using Multiset.induction generalizing f with
  | empty => exact (each_zero (fun _ _ _ => rfl)).symm
  | cons x s ih =>
    simp only [each_cons,each_plus]
    rw [ih]

end
end OpenProblemsAttempt.KG

namespace OpenProblemsAttempt.KG
noncomputable section
variable {A : Type}

/-- A symmetric table of covariances. Diagonal entries are allowed. -/
structure Cov (A : Type) where
  w : A → A → ℂ
  symm : ∀ a b, w a b = w b a

namespace Cov
variable (c : Cov A)

/-- One step of expansion, before fixing the number of steps. -/
def Good (F : Multiset A → ℂ) : Prop :=
  ∀ a b s, each (b ::ₘ s) (fun x t => c.w a x * F t) =
    each (a ::ₘ s) (fun y t => c.w b y * F t)

def step (F : {f // c.Good f}) (s : Multiset A) : ℂ :=
  s.recOn (C := fun _ => ℂ) 1
    (fun a t _ => each t (fun x r => c.w a x * F.val r))
    (fun a b r _ => heq_of_eq (F.property a b r))

lemma step_cons (F : {f // c.Good f}) (a : A) (s : Multiset A) :
    c.step F (a ::ₘ s) = each s (fun x r => c.w a x * F.val r) := by
  simp only [step, Multiset.recOn_cons]

lemma good_step (F : {f // c.Good f}) : c.Good (c.step F) := by
  intro a b s
  simp only [each_cons,step_cons]
  rw [c.symm a b]
  congr 1
  simp_rw [← each_left]
  rw [each_swap]
  apply each_eq
  intro y u hy
  apply each_eq
  intro x t hx
  ring

lemma good_zero : c.Good (fun _ => 0) := by
  intro a b s
  exact (each_zero (fun _ _ _ => mul_zero _)).trans
    (each_zero (fun _ _ _ => mul_zero _)).symm

def stage : ℕ → {f // c.Good f} :=
  Nat.rec ⟨fun _ => 0,c.good_zero⟩ (fun _ F => ⟨c.step F,c.good_step F⟩)

lemma stage_cons (n : ℕ) (a : A) (s : Multiset A) :
    (c.stage (n+1)).val (a ::ₘ s) = each s (fun x r => c.w a x * (c.stage n).val r) :=
  c.step_cons _ _ _

lemma stable (s : Multiset A) (n m : ℕ) (hn : s.card < n) (hm : s.card < m) :
    (c.stage n).val s = (c.stage m).val s := by
  induction n generalizing s m with
  | zero => omega
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m =>
      induction s using Multiset.induction with
      | empty => rfl
      | cons a s _ =>
        rw [stage_cons,stage_cons]
        apply each_eq
        intro x t ht
        subst s
        simp only [Multiset.card_cons] at hn hm
        rw [ih t m (by omega) (by omega)]

def wick (s : Multiset A) := (c.stage (s.card+1)).val s

@[simp] lemma wick_zero : c.wick 0 = 1 := rfl

lemma wick_cons (a : A) (s : Multiset A) :
    c.wick (a ::ₘ s) = each s (fun b t => c.w a b * c.wick t) := by
  unfold wick
  rw [stage_cons]
  apply each_eq
  intro b t ht
  subst s
  rw [c.stable t (a ::ₘ b ::ₘ t).card (t.card+1) (by simp) (by omega)]
end Cov
end
end OpenProblemsAttempt.KG

namespace OpenProblemsAttempt.KG
noncomputable section
variable {A : Type}
namespace Cov
variable (c : Cov A)

lemma wick_ind {P : Multiset A → Prop} (nil : P 0)
    (step : ∀ (a : A) (s : Multiset A), (∀ x t, x ::ₘ t = s → P t) → P (a ::ₘ s))
    (s : Multiset A) : P s := by
  induction s using Multiset.strongInductionOn with
  | _ s ih =>
    induction s using Multiset.induction with
    | empty => exact nil
    | cons a s _ =>
      apply step
      intro x t ht
      subst s
      exact ih _ ((Multiset.lt_cons_self t x).trans (Multiset.lt_cons_self _ a))

lemma rotate (J : A → A) (sg : A → ℂ)
    (hJ : ∀ a b, sg a * c.w (J a) b + sg b * c.w a (J b) = 0)
    (s : Multiset A) : each s (fun x t => sg x * c.wick (J x ::ₘ t)) = 0 := by
  induction s using wick_ind with
  | nil => rfl
  | step a s ih =>
    have hr : each s (fun b u => each u (fun x t =>
        c.w a x * (sg b * c.wick (J b ::ₘ t)))) = 0 := by
      rw [each_swap]
      apply each_zero
      intro x t ht
      rw [each_left,ih x t ht,mul_zero]
    have ex (b : A) (u : Multiset A) :
        sg b * c.wick (J b ::ₘ a ::ₘ u) =
        sg b * (c.w a (J b) * c.wick u) +
        each u (fun x t => c.w a x * (sg b * c.wick (J b ::ₘ t))) := by
      rw [Multiset.cons_swap,wick_cons,each_cons,mul_add]
      congr 1
      rw [← each_left]
      apply each_eq
      intro x t _
      ring
    rw [each_cons,wick_cons]
    simp_rw [ex]
    rw [each_plus, hr,add_zero,← each_left,← each_plus]
    apply each_zero
    intro b u _
    rw [← mul_assoc,← mul_assoc,← add_mul,hJ,zero_mul]

def double : Cov (Bool × A) where
  w x y := if x.1 = y.1 then c.w x.2 y.2 else 0
  symm := by intro x y; rw [c.symm x.2 y.2]; simp [eq_comm]

def J (x : Bool × A) := (!x.1,x.2)
def sign (x : Bool × A) : ℂ := if x.1 then -1 else 1

lemma change_copy (s : Multiset (Bool × A)) :
    each s (fun x t => sign x * c.double.wick (J x ::ₘ t)) = 0 := by
  apply rotate
  rintro ⟨_|_,a⟩ ⟨_|_,b⟩ <;> simp [J,sign,double]

def copy (i : Bool) (s : Multiset A) := s.map (Prod.mk i)

lemma wick_map {B : Type} (d : Cov B) (f : A → B)
    (hf : ∀ a b, d.w (f a) (f b) = c.w a b) (s : Multiset A) :
    d.wick (s.map f) = c.wick s := by
  induction s using wick_ind with
  | nil => simp
  | step a s ih =>
    rw [Multiset.map_cons,wick_cons,each_map,wick_cons]
    apply each_eq
    intro b t ht
    rw [hf,ih b t ht]

lemma split (s t : Multiset A) :
    c.double.wick (copy false s + copy true t) = c.wick s * c.wick t := by
  induction s using wick_ind with
  | nil =>
    simp only [copy,Multiset.map_zero,zero_add,wick_zero,one_mul]
    exact c.wick_map c.double (Prod.mk true) (by intros; simp [double]) t
  | step a s ih =>
    unfold copy at *
    rw [Multiset.map_cons,Multiset.cons_add,wick_cons,each_append,each_map,each_map,
      wick_cons,← each_right]
    have z : each t (fun b r => c.double.w (false,a) (true,b) *
        c.double.wick (s.map (Prod.mk false) + r.map (Prod.mk true))) = 0 := by
      apply each_zero
      intros
      simp [double]
    rw [z,add_zero]
    apply each_eq
    intro b u hu
    rw [ih b u hu]
    simp [double,mul_assoc]
end Cov
end
end OpenProblemsAttempt.KG

namespace OpenProblemsAttempt.KG
noncomputable section
variable {A B : Type}

lemma each_minus (s : Multiset A) (f g : A → Multiset A → ℂ) :
    each s (fun a r => f a r - g a r) = each s f - each s g := by
  induction s using Multiset.induction generalizing f g with
  | empty => simp
  | cons x s ih => rw [each_cons,each_cons,each_cons,ih]; ring

abbrev Binary (A : Type) := Multiset A → Multiset A → ℂ

/-- Transfer one node between the two arguments. -/
def move (f : Binary A) (s t : Multiset A) :=
  each s (fun a r => f r (a ::ₘ t)) - each t (fun b r => f (b ::ₘ s) r)

lemma move_add (f : Binary A) (l r s t : Multiset A) :
    move f (s+l) (t+r) =
    move (fun x y => f (x+l) (y+r)) s t +
    move (fun x y => f (s+x) (t+y)) l r := by
  simp only [move,each_append,Multiset.cons_add,Multiset.add_cons]
  ring

/-- Alternating product of local two-dimensional determinants. -/
def alt (p : Multiset (A × A)) : Binary A → ℂ :=
  p.recOn (C := fun _ => Binary A → ℂ)
    (fun f => f 0 0)
    (fun a _ g f => g fun s t => f (a.1 ::ₘ s) (a.2 ::ₘ t) - f (a.2 ::ₘ s) (a.1 ::ₘ t))
    (by
      rintro ⟨a,b⟩ ⟨x,y⟩ p g
      apply heq_of_eq
      funext f
      apply congrArg g
      funext s t
      dsimp
      simp only [Multiset.cons_swap]
      ring)

@[simp] lemma alt_nil (f : Binary A) : alt 0 f = f 0 0 := rfl

lemma alt_cons (a b : A) (p : Multiset (A × A)) (f : Binary A) :
    alt ((a,b) ::ₘ p) f =
    alt p (fun s t => f (a ::ₘ s) (b ::ₘ t) - f (b ::ₘ s) (a ::ₘ t)) := by
  simp only [alt,Multiset.recOn_cons]

lemma alt_zero (p : Multiset (A × A)) : alt p (fun _ _ => 0) = 0 := by
  induction p using Multiset.induction with
  | empty => rfl
  | cons a p ih =>
    obtain ⟨a,b⟩ := a
    rw [alt_cons]
    simpa using ih

lemma alt_move (p : Multiset (A × A)) (f : Binary A) :
    alt p (move f) = 0 := by
  induction p using Multiset.induction generalizing f with
  | empty => simp [move]
  | cons a p ih =>
    obtain ⟨a,b⟩ := a
    rw [alt_cons,← ih (fun x y => f (a ::ₘ x) (b ::ₘ y) - f (b ::ₘ x) (a ::ₘ y))]
    apply congrArg (alt p)
    funext s t
    simp only [move,each_cons,each_minus]
    simp only [Multiset.cons_swap]
    ring

lemma alt_outer (p : Multiset (A × A)) (f : Multiset A → Multiset A → Binary B)
    (l r : Multiset B) :
    alt p (fun s t => move (f s t) l r) = move (fun x y => alt p (fun s t => f s t x y)) l r := by
  induction p using Multiset.induction generalizing f with
  | empty => rfl
  | cons a p ih =>
    obtain ⟨a,b⟩ := a
    simp only [alt_cons]
    rw [← ih (fun s t x y => f (a ::ₘ s) (b ::ₘ t) x y - f (b ::ₘ s) (a ::ₘ t) x y)]
    apply congrArg (alt p)
    funext s t
    simp only [move,each_minus]
    ring

lemma alt_plus (p : Multiset (A × A)) (f g : Binary A) :
    alt p (fun s t => f s t + g s t) = alt p f + alt p g := by
  induction p using Multiset.induction generalizing f g with
  | empty => rfl
  | cons a p ih =>
    obtain ⟨a,b⟩ := a
    simp only [alt_cons]
    rw [← ih]
    apply congrArg (alt p)
    funext s t
    ring

namespace Cov
variable (c : Cov A)

def product (s t : Multiset A) := c.wick s * c.wick t

lemma transfer (s t : Multiset A) : move c.product s t = 0 := by
  have e := c.change_copy (copy false s + copy true t)
  rw [each_append] at e
  have h (a : A) (x y : Multiset A) :
      (false,a) ::ₘ (copy false x + copy true y) = copy false (a ::ₘ x) + copy true y := by
    simp [copy]
  have g (a : A) (x y : Multiset A) :
      (true,a) ::ₘ (copy false x + copy true y) = copy false x + copy true (a ::ₘ y) := by
    simp [copy]
  have e₁ := @each_map A (Bool × A) s (Prod.mk false)
  have e₂ := @each_map A (Bool × A) t (Prod.mk true)
  unfold copy at e
  rw [e₁,e₂] at e
  simp only [sign,J,Bool.not_false,Bool.not_true,if_false,if_true,Bool.false_eq_true,
    one_mul] at e
  simp only [copy] at h g
  simp only [h,g] at e
  unfold move product
  rw [each_left] at e
  have fac := c.split
  unfold copy at fac
  simp_rw [fac] at e
  simpa only [neg_one_mul,sub_eq_add_neg] using e

def pair (p : Multiset (A × A)) (l r : Multiset A) :=
  alt p (fun s t => c.product (s+l) (t+r))

lemma ward (p : Multiset (A × A)) (l r : Multiset A) :
    move (c.pair p) l r = 0 := by
  have h : alt p (fun s t => move c.product (s+l) (t+r)) = 0 := by
    simp_rw [c.transfer]
    exact alt_zero p
  simp_rw [move_add] at h
  rw [alt_plus,alt_move,zero_add,alt_outer] at h
  exact h
end Cov
end
end OpenProblemsAttempt.KG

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

namespace OpenProblemsAttempt.KG
noncomputable section
variable {A I : Type}

lemma each_count [DecidableEq A] (s : Multiset A) (a : A) (k : ℂ) :
    each s (fun b _ => if b = a then k else 0) = ↑(s.count a) * k := by
  induction s using Multiset.induction with
  | empty => simp
  | cons b s ih =>
    rw [each_cons,ih]
    by_cases h : b = a
    · subst b; rw [if_pos rfl,Multiset.count_cons_self]; push_cast; ring
    · rw [if_neg h,Multiset.count_cons_of_ne (Ne.symm h),zero_add]

lemma each_at [DecidableEq A] {s : Multiset A} (a : A) (k : ℂ) {f : A → Multiset A → ℂ}
    (h : ∀ b t, b ::ₘ t = s → f b t = if b = a then k else 0) :
    each s f = ↑(s.count a) * k :=
  (each_eq h).trans (each_count s a k)

def solid (a : Col) : Wd I := fun _ => a

variable [DecidableEq I] {S : Finset I} {w : Wd I} {a b : Col}

lemma form_hit (avoid : ∀ i ∈ S, w i ≠ a) (f : Wd I → ℂ) :
    form S w (solid a) f (delta S a) = f w := by
  unfold form altSum
  rw [Finset.sum_eq_single_of_mem ∅ (Finset.mem_powerset.mpr (Finset.empty_subset _))]
  · have h : sel ∅ w (solid a) = w := by funext i; simp [sel]
    have k : Pure S (sel ∅ (solid a) w) a := by intro i _; simp [sel,solid]
    dsimp only
    rw [h,delta_eq k]
    simp
  · intro T hT ht
    obtain ⟨i,hi⟩ := Finset.nonempty_iff_ne_empty.mpr ht
    have z : ¬ Pure S (sel T (solid a) w) a := by
      intro g
      have h := (Finset.mem_powerset.mp hT) hi
      exact avoid i h (by simpa [sel,hi] using g i h)
    dsimp only
    rw [delta_ne z,mul_zero,mul_zero]

lemma form_miss (hab : a ≠ b) (ha : ¬ Pure S w b) (f : Wd I → ℂ) :
    form S w (solid a) f (delta S b) = 0 := by
  apply Finset.sum_eq_zero
  intro T _
  have z : ¬ Pure S (sel T (solid a) w) b := by
    intro h
    apply ha
    intro i hi
    have e := h i hi
    by_cases hi' : i ∈ T
    · simpa [sel,hi'] using e
    · exact False.elim (hab (by simpa [sel,hi',solid] using e))
  dsimp only
  rw [delta_ne z,mul_zero,mul_zero]

def Base (c : Net I) (S : Finset I) (p : I) : Prop :=
  ∀ (a : Col) (w : Wd I), mom c S {(p,a)} w = delta S a w

abbrev Tokens := Multiset Col

def rows (p : I) (L : Tokens) : Rows I := L.map (Prod.mk p)

def response (c : Net I) (S : Finset I) (p : I) (L : Tokens) :=
  mom c S (rows p L)
def pureVal (c : Net I) (S : Finset I) (p : I) (L : Tokens) (a : Col) :=
  response c S p L (solid a)
def contrast (c : Net I) (S : Finset I) (p : I) (w v : Wd I) (l r : Tokens) :=
  form S w v (response c S p l) (response c S p r)

variable {c : Net I} {p : I}

omit [DecidableEq I] in
lemma response_one (hc : Base c S p) (a : Col) :
    response c S p {a} = delta S a := by
  funext w
  simpa [response,rows] using hc a w

omit [DecidableEq I] in
lemma response_local (c : Net I) (S : Finset I) (p : I) (L : Tokens)
    {w v : Wd I} (h : ∀ i ∈ S, w i = v i) : response c S p L w = response c S p L v :=
  congr_mom _ _ _ h

lemma transfer_root (c : Net I) (S : Finset I) (p : I) (w v : Wd I) (l r : Tokens) :
    move (contrast c S p w v) l r = 0 := by
  have e := ward c S w v (rows p l) (rows p r)
  unfold rows at e
  rw [move_map] at e
  exact e

lemma mixed_vanish (hc : Base c S p) (avoid : ∀ i ∈ S, w i ≠ a)
    (mix : ∀ b, ¬ Pure S w b) (l : Tokens) : response c S p l w = 0 := by
  have e := transfer_root c S p w (solid a) (a ::ₘ l) 0
  rw [move,each_nil,sub_zero] at e
  rw [each_at a (response c S p l w) (by
    intro b t ht
    simp only [contrast,Multiset.cons_zero,response_one hc]
    by_cases hb : b = a
    · subst b
      have he := (Multiset.cons_inj_right a).mp ht
      rw [if_pos rfl,form_hit avoid,he]
    · rw [if_neg hb,form_miss (Ne.symm hb) (mix b)])] at e
  rw [Multiset.count_cons_self] at e
  exact (mul_eq_zero.mp e).resolve_left (by norm_cast)

end
end OpenProblemsAttempt.KG

namespace OpenProblemsAttempt.KG
noncomputable section
variable {I : Type} [DecidableEq I] {S : Finset I} {a b : Col}

lemma col_third (a b : Col) : ∃ h : Col, h ≠ a ∧ h ≠ b := by
  fin_cases a <;> fin_cases b <;> decide

lemma contrast_det {c : Net I} {p : I} (hc : Base c S p)
    (ho : Odd S.card) (hab : a ≠ b) (l r : Tokens) :
    contrast c S p (solid a) (solid b) l r =
      pureVal c S p l a * pureVal c S p r b - pureVal c S p l b * pureVal c S p r a := by
  let F (T : Finset I) := (-1:ℂ)^T.card *
    (response c S p l (sel T (solid a) (solid b)) * response c S p r (sel T (solid b) (solid a)))
  have emp : ∅ ∈ S.powerset := Finset.mem_powerset.mpr (Finset.empty_subset _)
  have ne : S ≠ ∅ := by intro h; simp [h] at ho
  have full : S ∈ S.powerset.erase ∅ :=
    Finset.mem_erase.mpr ⟨ne,Finset.mem_powerset.mpr (Finset.Subset.refl S)⟩
  have hmix (T : Finset I) (ht : T ∈ S.powerset.erase ∅) (hnt : T ≠ S) : F T = 0 := by
    obtain ⟨hne,ht⟩ := Finset.mem_erase.mp ht
    have sub := Finset.mem_powerset.mp ht
    obtain ⟨i,hi⟩ := Finset.nonempty_iff_ne_empty.mpr hne
    have ns : ¬ S ⊆ T := fun h => hnt (Finset.Subset.antisymm sub h)
    obtain ⟨j,hj,hj'⟩ := Finset.not_subset.mp ns
    obtain ⟨d,hda,hdb⟩ := col_third a b
    have avoid : ∀ k ∈ S, sel T (solid a) (solid b) k ≠ d := by
      intro k _
      by_cases h : k ∈ T <;> simp [sel,solid,h,hda.symm,hdb.symm]
    have mix : ∀ x, ¬ Pure S (sel T (solid a) (solid b)) x := by
      intro x he
      exact hab (by simpa [sel,solid,hi,hj'] using (he j hj).trans (he i (sub hi)).symm)
    unfold F
    rw [mixed_vanish hc avoid mix l,zero_mul,mul_zero]
  have f₀ : F ∅ = pureVal c S p l a * pureVal c S p r b := by
    have eq (x y : Col) : sel (∅ : Finset I) (solid x) (solid y) = solid x := by
      funext i; simp [sel]
    simp only [F,eq,pureVal,Finset.card_empty,pow_zero,one_mul]
  have f₁ : F S = - (pureVal c S p l b * pureVal c S p r a) := by
    have eq (x y : Col) (s : Tokens) :
        response c S p s (sel S (solid x) (solid y)) = pureVal c S p s y :=
      response_local c S p s (fun i hi => by simp [sel,hi])
    unfold F
    rw [eq,eq,ho.neg_one_pow,neg_one_mul]
  change (∑ T ∈ S.powerset, F T) = _
  rw [← Finset.sum_erase_add S.powerset F emp,Finset.sum_eq_single_of_mem S full hmix,f₀,f₁]
  ring

end
end OpenProblemsAttempt.KG

namespace OpenProblemsAttempt.KG
noncomputable section

lemma maximal {P : ℕ → Prop} {n : ℕ} (bound : ∀ k, P k → k ≤ n)
    (ex : ∃ k, P k) : ∃ m, P m ∧ ∀ k, m < k → ¬ P k := by
  classical
  obtain ⟨k,hk⟩ := ex
  exact ⟨Nat.findGreatest P n, Nat.findGreatest_spec (bound k hk) hk, fun l hl h =>
    Nat.findGreatest_is_greatest hl (bound l h) h⟩

variable {I : Type} [DecidableEq I] {S : Finset I} {c : Net I} {p : I}
  {l : Tokens} {a b : Col}

omit [DecidableEq I] in
lemma singleton_pure (hc : Base c S p) (ho : Odd S.card) (i j : Col) :
    pureVal c S p {i} j = if i=j then 1 else 0 := by
  unfold pureVal
  rw [response_one hc]
  by_cases h : i = j
  · subst j
    rw [if_pos rfl]
    exact delta_eq fun _ _ => rfl
  · rw [if_neg h]
    apply delta_ne
    intro he
    obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < S.card from ho.pos)
    exact h (he x hx).symm

lemma exchange (hc : Base c S p) (ho : Odd S.card) (hab : a ≠ b)
    (hl : pureVal c S p l a ≠ 0) :
    ∃ t, l = a ::ₘ t ∧ pureVal c S p (b ::ₘ t) b ≠ 0 := by
  by_contra! h
  have e := transfer_root c S p (solid a) (solid b) (b ::ₘ l) 0
  rw [move,each_nil,sub_zero] at e
  rw [each_at b (pureVal c S p l a) (by
    intro i u hu
    rw [contrast_det hc ho hab,Multiset.cons_zero,singleton_pure hc ho,singleton_pure hc ho]
    by_cases hi : i=b
    · subst i
      have he := (Multiset.cons_inj_right b).mp hu
      simp [he,hab.symm]
    by_cases hj : i=a
    · subst i
      have hm : a ∈ l := by
        have z : a ∈ b ::ₘ l := hu ▸ Multiset.mem_cons_self _ _
        simpa [hab] using z
      obtain ⟨t,ht⟩ := Multiset.exists_cons_of_mem hm
      have hh := h t ht
      rw [ht,Multiset.cons_swap b a] at hu
      have he := (Multiset.cons_inj_right a).mp hu
      simp [he,hh,hab]
    simp [hi,hj])] at e
  rw [Multiset.count_cons_self] at e
  exact hl ((mul_eq_zero.mp e).resolve_left (by norm_cast))

lemma transfer_any (hc : Base c S p) (ho : Odd S.card) (a b : Col) (t : Tokens)
    (hl : pureVal c S p (a ::ₘ t) a ≠ 0) : pureVal c S p (b ::ₘ t) b ≠ 0 := by
  by_cases he : a=b
  · exact he ▸ hl
  obtain ⟨u,hu,h⟩ := exchange hc ho he hl
  rwa [(Multiset.cons_inj_right a).mp hu]

omit [DecidableEq I] in
lemma pure_size (h : pureVal c S p l a ≠ 0) : l.card ≤ S.card := by
  by_contra! hne
  apply h
  unfold pureVal response mom
  exact too_many c _ _ (by simpa [textAt,rows] using hne)

end
end OpenProblemsAttempt.KG

namespace OpenProblemsAttempt.KG
noncomputable section
variable {I : Type} [DecidableEq I] {S : Finset I} {c : Net I} {p : I}

lemma repeated (hc : Base c S p) (ho : Odd S.card) (l : Tokens) (b : Col)
    (hl : pureVal c S p l b ≠ 0) (hn : 1 < l.card) :
    ∃ (a : Col) (v : Tokens), v.card = l.card ∧ 1 < v.count a ∧ pureVal c S p v a ≠ 0 := by
  obtain ⟨d,hd,_⟩ := col_third b b
  obtain ⟨t,ht,_⟩ := exchange hc ho hd.symm hl
  subst l
  simp only [Multiset.card_cons] at hn
  obtain ⟨a,ha⟩ := Multiset.card_pos_iff_exists_mem.mp (show 0 < t.card by omega)
  exact ⟨a,a ::ₘ t,by simp,by simpa using Multiset.count_pos.mpr ha,
    transfer_any hc ho b a t hl⟩

lemma pure_vanish (hc : Base c S p) (ho : Odd S.card) (l : Tokens)
    (b : Col) (hn : 1 < l.card) : pureVal c S p l b = 0 := by
  by_contra hl
  let P (n : ℕ) := ∃ (v : Tokens) (i : Col),
    v.card = n ∧ 1 < v.card ∧ pureVal c S p v i ≠ 0
  have bound (n) (h : P n) : n ≤ S.card := by
    obtain ⟨v,i,rfl,_,e⟩ := h
    exact pure_size e
  obtain ⟨m,⟨v,i,vm,vn,ve⟩,large⟩ := maximal bound ⟨l.card,l,b,rfl,hn,hl⟩
  obtain ⟨a,w,wv,wn,we⟩ := repeated hc ho v i ve vn
  let Q (n : ℕ) := ∃ (t : Tokens) (j : Col), t.card = m ∧ t.count a = n ∧ 1 < n ∧
    pureVal c S p t j ≠ 0
  have bnd (n) (h : Q n) : n ≤ m := by
    obtain ⟨t,j,tm,rfl,_⟩ := h
    exact (Multiset.count_le_card a t).trans tm.le
  obtain ⟨n,⟨t,j,tm,tc,tn,te⟩,maxCount⟩ :=
    maximal bnd ⟨w.count a,w,a,wv.trans vm,rfl,wn,we⟩
  have too (k : Tokens) (hk : k.card = m) (hk' : n < k.count a) (z : Col) :
      pureVal c S p k z = 0 := by
    by_contra hz
    exact maxCount _ hk' ⟨k,z,hk,rfl,by omega,hz⟩
  have diff (d : Col) (hd : d ≠ a) : pureVal c S p t d = 0 := by
    by_contra hx
    obtain ⟨u,hu,he⟩ := exchange hc ho hd hx
    rw [hu,Multiset.count_cons_of_ne hd.symm] at tc
    apply he
    exact too _ (by simpa [hu] using tm) (by rw [Multiset.count_cons_self,tc];omega) _
  have eq : j = a := by by_contra hj; exact te (diff _ hj)
  subst j
  obtain ⟨d,hd,_⟩ := col_third a a
  obtain ⟨v',hv'⟩ := Multiset.exists_cons_of_mem
    (Multiset.count_pos.mp (show 0 < t.count a by omega))
  rw [hv',Multiset.count_cons_self] at tc
  obtain ⟨u,hu⟩ := Multiset.exists_cons_of_mem
    (Multiset.count_pos.mp (show 0 < v'.count a by omega))
  have hne : pureVal c S p (d ::ₘ a ::ₘ u) d ≠ 0 := by
    apply transfer_any hc ho a d
    rwa [← hu,← hv']
  have hw := transfer_root c S p (solid a) (solid d) (a ::ₘ t) (d ::ₘ u)
  unfold move at hw
  have big (x : Col) (k : Col) : pureVal c S p (x ::ₘ a ::ₘ t) k = 0 := by
    by_contra he
    exact large (m+2) (by omega) ⟨_,k,by simp [tm],by simp,he⟩
  rw [each_zero (s := d ::ₘ u) (by
    intro x r _
    rw [contrast_det hc ho hd.symm,big,big,zero_mul,zero_mul,sub_zero]),
    sub_zero] at hw
  rw [each_at a (pureVal c S p t a * pureVal c S p (d ::ₘ a ::ₘ u) d) (by
    intro x r hr
    rw [contrast_det hc ho hd.symm]
    by_cases hx : x = a
    · subst x
      rw [(Multiset.cons_inj_right a).mp hr,diff d hd,if_pos rfl,
        Multiset.cons_swap a d,zero_mul,sub_zero]
    · have mr := congrArg Multiset.card hr
      simp only [Multiset.card_cons] at mr
      have cr := congrArg (Multiset.count a) hr
      rw [Multiset.count_cons_of_ne (Ne.symm hx),Multiset.count_cons_self,hv',
        Multiset.count_cons_self] at cr
      have hh := too r (by omega) (by omega)
      rw [hh,hh,zero_mul,zero_mul,sub_zero,if_neg hx])] at hw
  rw [Multiset.count_cons_self] at hw
  exact (mul_ne_zero (by norm_cast) (mul_ne_zero te hne)) hw

lemma binary_vanish (hc : Base c S p) (ho : Odd S.card) (l : Tokens)
    (hn : 1 < l.card) (w : Wd I) {a : Col} (avoid : ∀ i ∈ S, w i ≠ a) :
    response c S p l w = 0 := by
  by_cases h : ∃ b, Pure S w b
  · obtain ⟨b,hb⟩ := h
    rw [response_local c S p l (v := solid b) hb]
    exact pure_vanish hc ho _ b hn
  push Not at h
  exact mixed_vanish hc avoid h _

end
end OpenProblemsAttempt.KG

namespace OpenProblemsAttempt.KG
noncomputable section
variable {A I : Type}

lemma Cov.wick_odd (c : Cov A) (s : Multiset A) (h : Odd s.card) : c.wick s = 0 := by
  induction s using Cov.wick_ind with
  | nil => simp at h
  | step a s ih =>
    rw [c.wick_cons]
    apply each_zero
    intro b t ht
    have e := ih b t ht
    subst s
    simp only [Multiset.card_cons] at h
    rw [e (by rw [Nat.odd_iff] at h ⊢; omega),mul_zero]

def token (l : Tokens) (a : Col) : ℂ := if l={a} then 1 else 0

variable [DecidableEq I] {S : Finset I} {c : Net I} {p q : I} {a b : Col}

lemma binary_rule (hc : Base c S p) (ho : Odd S.card) (l : Tokens)
    (hq : q ∈ S) (w : Wd I) (hw : w q = a)
    (pal : ∀ i ∈ S, w i = a ∨ w i = b) :
    response c S p l w = token l a * delta S a w := by
  by_cases h : l.card = 1
  · obtain ⟨i,rfl⟩ := Multiset.card_eq_one.mp h
    rw [response_one hc]
    by_cases e : i=a
    · subst i; simp [token]
    have nm : ¬ Pure S w i := fun he => e ((he q hq).symm.trans hw)
    rw [delta_ne nm]
    simp [token,e]
  have z : token l a = 0 := by
    unfold token
    rw [if_neg (by rintro rfl; simp at h)]
  rw [z,zero_mul]
  by_cases he : l = 0
  · subst l
    unfold response rows
    rw [Multiset.map_zero,empty_rows]
    apply Cov.wick_odd
    simpa [textAt] using ho
  obtain ⟨d,hd,hd'⟩ := col_third a b
  have hpos := Multiset.card_pos.mpr he
  exact binary_vanish hc ho l (by omega) w (a := d) (fun i hi =>
    (pal i hi).elim (fun e h => hd (h.symm.trans e)) fun e h => hd' (h.symm.trans e))

lemma drop_vertex (hq : q ∉ S) (hc : Base c (insert q S) p)
    (ho : Odd (insert q S).card) (l : Tokens)
    (w : Wd I) (pal : ∀ i ∈ S, w i = a ∨ w i = b) :
    mom c S ((q,a) ::ₘ rows p l) w =
      token l a * delta S a w - each l (fun i t => c.w (q,a) (p,i) * response c S p t w) := by
  let u := Function.update w q a
  have hq' : u q = a := by simp [u]
  have same (i) (hi : i ∈ S) : u i = w i :=
    Function.update_of_ne (by rintro rfl; contradiction) _ _
  have both : ∀ i ∈ insert q S, u i = a ∨ u i = b := by
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | h
    · exact Or.inl hq'
    rw [same _ h]
    exact pal i h
  have h := binary_rule hc ho l (Finset.mem_insert_self q S) u hq' both
  have e : Pure (insert q S) u a ↔ Pure S w a := by
    constructor
    · exact fun g i hi => (same i hi).symm.trans (g i (Finset.mem_insert_of_mem hi))
    intro g i hi
    rcases Finset.mem_insert.mp hi with rfl|h
    · exact hq'
    exact (same _ h).trans (g _ h)
  have de : delta (insert q S) a u = delta S a w := by
    by_cases he : Pure S w a
    · rw [delta_eq he,delta_eq (e.mpr he)]
    rw [delta_ne he,delta_ne (mt e.mp he)]
  apply eq_sub_iff_add_eq.mpr
  unfold response mom at h
  rw [textAt_ins S hq,hq',textAt_congr S same,expand_site,de] at h
  unfold rows at h
  rw [each_map] at h
  exact h

end
end OpenProblemsAttempt.KG

namespace OpenProblemsAttempt.KG
noncomputable section
variable {I : Type} [DecidableEq I] {S : Finset I} {a b : Col}
  {c : Net I} {p q : I}

lemma form_repl (f : Wd I → ℂ) {g g' : Wd I → ℂ}
    (e : ∀ w : Wd I, (∀ i ∈ S, w i = a ∨ w i = b) → g w = g' w) :
    form S (solid b) (solid a) f g = form S (solid b) (solid a) f g' := by
  unfold form altSum
  apply Finset.sum_congr rfl
  intro T _
  dsimp only
  rw [e _ (by
    intro i _
    by_cases h : i ∈ T <;> simp [sel,h,solid])]

lemma drop_form (hq : q ∉ S) (hc : Base c (insert q S) p)
    (ho : Odd (insert q S).card) (hba : b ≠ a) (L : Rows I) (l : Tokens) :
    K c S (solid b) (solid a) L ((q,a) ::ₘ rows p l) =
      token l a * mom c S L (solid b) -
      each l (fun i t => c.w (q,a) (p,i) * K c S (solid b) (solid a) L (rows p t)) := by
  unfold K
  rw [form_repl _ (fun w hw => drop_vertex hq hc ho l w hw),form_sub,form_scale,
    form_hit (S := S) (w := solid b) (a := a) (fun _ _ => hba),form_each]
  congr 1
  apply each_eq
  intro i t _
  exact form_scale _ _ _ _ _ _

lemma drop_one (hq : q ∉ S) (hc : Base c (insert q S) p)
    (ho : Odd (insert q S).card) (hba : b ≠ a) (i : Col) (L : Rows I) :
    K c S (solid b) (solid a) L ((p,i) ::ₘ {(q,a)}) =
      (if i=a then mom c S L (solid b) else 0) -
        c.w (q,a) (p,i) * K c S (solid b) (solid a) 0 L := by
  have he : Even S.card := by rw [Finset.card_insert_of_notMem hq,Nat.odd_iff] at ho; rw [Nat.even_iff]; omega
  have h := drop_form hq hc ho hba L {i}
  rw [← Multiset.cons_zero i,each_cons,each_nil,add_zero] at h
  rw [K_swap c S (solid b) (solid a) L (rows p 0),he.neg_one_pow,one_mul] at h
  change K _ _ _ _ L ((p,i) ::ₘ (q,a) ::ₘ 0) = _
  rw [Multiset.cons_swap]
  simpa [token,rows,← Multiset.cons_zero,each_cons,ite_mul] using h

lemma omission (hq : q ∉ S) (hc : Base c (insert q S) p)
    (ho : Odd (insert q S).card) (b : Col) (l : Tokens) (hl : l ≠ 0) :
    response c S p l (solid b) = 0 := by
  obtain ⟨a,hab,_⟩ := col_third b b
  have he : Even S.card := by rw [Finset.card_insert_of_notMem hq,Nat.odd_iff] at ho; rw [Nat.even_iff]; omega
  let L := a ::ₘ l
  have key := ward c S (solid b) (solid a) (rows p L) {(q,a)}
  rw [move,sub_eq_zero,← Multiset.cons_zero (q,a),each_cons,each_nil,add_zero] at key
  rw [K_swap c S _ _ ((q,a) ::ₘ rows p L) 0,he.neg_one_pow,one_mul,
    drop_form hq hc ho hab.symm] at key
  have no : token L a = 0 := by
    simp [token,L,← Multiset.cons_zero,hl]
  rw [no,zero_mul] at key
  unfold rows at key
  rw [each_map] at key
  have ex (i : Col) (t : Tokens) := drop_one hq hc ho hab.symm i (rows p t)
  unfold rows at ex
  simp_rw [Multiset.cons_zero,ex] at key
  rw [each_minus] at key
  have id : each L (fun i t => if i=a then response c S p t (solid b) else 0) =
      ↑(L.count a) * response c S p l (solid b) := by
    apply each_at
    intro i t ht
    by_cases e : i=a
    · subst i; rw [(Multiset.cons_inj_right a).mp ht]
    rw [if_neg e,if_neg e]
  unfold response rows at id
  rw [id] at key
  have e := sub_left_inj.mp key
  have nz : (L.count a : ℂ) ≠ 0 := by unfold L; rw [Multiset.count_cons_self]; norm_cast
  exact (mul_eq_zero.mp e).resolve_left nz
end
end OpenProblemsAttempt.KG

namespace OpenProblemsAttempt.KG
noncomputable section
open Finset
variable {I : Type} [DecidableEq I]

lemma each_fin (S : Finset I) (f : I → Multiset I → ℂ) :
    each S.val f = ∑ i ∈ S, f i (S.erase i).val := by
  induction S using Finset.induction_on generalizing f with
  | empty => simp
  | @insert i S hi ih =>
    rw [Finset.insert_val_of_notMem hi,each_cons,ih,Finset.sum_insert hi,Finset.erase_insert hi]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    have h : j ≠ i := by rintro rfl; contradiction
    have ni : i ∉ S.erase j := by simp [hi]
    rw [Finset.erase_insert_of_ne h.symm,Finset.insert_val_of_notMem ni]

variable [Fintype I] {c : Net I}

def Mono (w : Wd I) := ∀ i j, w i = w j

def Exact (c : Net I) : Prop := ∀ w : Wd I,
  (Mono w → c.wick (textAt univ w) = 1) ∧ (¬ Mono w → c.wick (textAt univ w) = 0)

lemma exact_base (hc : Exact c) (p : I) : Base c (univ.erase p) p := by
  intro a w
  let u := Function.update w p a
  have up : u p = a := by simp [u]
  have rest (i : I) (hi : i ∈ univ.erase p) : u i = w i :=
    Function.update_of_ne (mem_erase.mp hi).1 _ _
  have eq : Mono u ↔ Pure (univ.erase p) w a := by
    constructor
    · intro h i hi
      exact (rest i hi).symm.trans ((h i p).trans up)
    intro h
    have all (i) : u i = a := by
      by_cases e : i=p
      · exact e ▸ up
      have hi : i ∈ univ.erase p := by simp [e]
      exact (rest i hi).trans (h _ hi)
    exact fun i j => (all i).trans (all j).symm
  have e : textAt univ u = (p,a) ::ₘ textAt (univ.erase p) w := by
    have h := textAt_ins (univ.erase p) (notMem_erase _ _) u
    rwa [insert_erase (mem_univ p),up,textAt_congr _ rest] at h
  rw [mom,one_row,← e]
  by_cases h : Mono u
  · rw [(hc u).1 h,delta_eq (eq.mp h)]
  rw [(hc u).2 h,delta_ne (mt eq.mpr h)]

lemma odd_erase (he : Even (Fintype.card I)) (p : I) : Odd (univ.erase p).card := by
  rw [Nat.odd_iff,card_erase_of_mem (mem_univ p),card_univ]
  rw [Nat.even_iff] at he
  have h : 0 < Fintype.card I := Fintype.card_pos_iff.mpr ⟨p⟩
  omega

lemma base2 (hc : Exact c) {p q : I} (hne : q ≠ p) :
    Base c (insert q ((univ.erase p).erase q)) p := by
  rw [insert_erase (by simp [hne])]
  exact exact_base hc p

lemma odd2 (he : Even (Fintype.card I)) {p q : I} (hne : q ≠ p) :
    Odd (insert q ((univ.erase p).erase q)).card := by
  rw [insert_erase (by simp [hne])]
  exact odd_erase he p

omit [Fintype I] in
lemma row_sum (c : Net I) (p : I) (a h : Col) (S : Finset I) (L : Rows I) :
    mom c S ((p,a) ::ₘ L) (solid h) =
    ∑ r ∈ S, c.w (p,a) (r,h) * mom c (S.erase r) L (solid h) := by
  unfold mom textAt
  rw [expand_row,each_map,each_fin]
  rfl
end
end OpenProblemsAttempt.KG

namespace OpenProblemsAttempt.KG
noncomputable section
open Finset
variable {I : Type} [DecidableEq I] [Fintype I]

def edgeM (c : Net I) (a h : Col) : Matrix I I ℂ :=
  Matrix.of (fun p r => if r=p then 0 else c.w (p,a) (r,h))

def minorM (c : Net I) (h : Col) : Matrix I I ℂ :=
  Matrix.of (fun r q => if r=q then 0 else c.wick (textAt ((univ.erase q).erase r) (solid h)))

variable {c : Net I} {p q : I}

lemma diagonal_entry (hc : Exact c) (he : Even (Fintype.card I)) (p : I) (a h : Col) :
    (edgeM c a h * minorM c h) p p = if a=h then 1 else 0 := by
  have h₀ := singleton_pure (exact_base hc p) (odd_erase he p) a h
  simp only [pureVal,response,rows,Multiset.map_singleton] at h₀
  rw [← Multiset.cons_zero (p,a),row_sum] at h₀
  rw [← h₀,Matrix.mul_apply,← sum_erase_add _ _ (mem_univ p)]
  simp only [edgeM,minorM,Matrix.of_apply,if_true,zero_mul,add_zero]
  apply sum_congr rfl
  intro r hr
  have hrp := (mem_erase.mp hr).1
  rw [if_neg hrp,if_neg hrp,empty_rows]

lemma fill_vertex {r : I} (hr : r ∈ (univ.erase p).erase q)
    (hne : q ≠ p) (h : Col) :
    mom c (((univ.erase p).erase q).erase r) {(p,h)} (solid h) =
      c.wick (textAt ((univ.erase q).erase r) (solid h)) := by
  obtain ⟨hrq,hp⟩ := mem_erase.mp hr
  have hrp := (mem_erase.mp hp).1
  let S := ((univ.erase p).erase q).erase r
  have eq : (univ.erase q).erase r = insert p S := by
    ext i
    by_cases e : i=p
    · simp [e,hne.symm,hrp.symm]
    simp [S,e]
  have np : p ∉ S := by simp [S]
  rw [mom,one_row,eq,textAt_ins S np]
  rfl

lemma off_entry (hc : Exact c) (he : Even (Fintype.card I)) (hne : q ≠ p) (a h : Col) :
    (edgeM c a h * minorM c h) p q = 0 := by
  have hz := omission (notMem_erase q (univ.erase p)) (base2 hc hne) (odd2 he hne) h
    (a ::ₘ h ::ₘ 0) (by simp)
  simp only [response,rows,Multiset.map_cons,Multiset.map_zero] at hz
  rw [row_sum] at hz
  rw [Matrix.mul_apply,← sum_erase_add _ _ (mem_univ p),
    ← sum_erase_add _ _ (show q ∈ univ.erase p by simp [hne])]
  have z : edgeM c a h p p = 0 := if_pos rfl
  have z' : minorM c h q q = 0 := if_pos rfl
  rw [z,zero_mul,z',mul_zero,add_zero,add_zero,← hz]
  apply sum_congr rfl
  intro r hr
  obtain ⟨hrq,hp⟩ := mem_erase.mp hr
  have hrp := (mem_erase.mp hp).1
  simp only [edgeM,minorM,Matrix.of_apply,if_neg hrp,if_neg hrq]
  rw [Multiset.cons_zero,fill_vertex hr hne]

lemma edge_minor (hc : Exact c) (he : Even (Fintype.card I)) (a h : Col) :
    edgeM c a h * minorM c h = if a=h then 1 else 0 := by
  ext p q
  by_cases e : q=p
  · subst q
    rw [diagonal_entry hc he]
    split <;> simp
  rw [off_entry hc he e]
  split <;> simp [Ne.symm e]

def Diagonal (c : Net I) : Prop :=
  ∀ ⦃p q : I⦄ ⦃a b : Col⦄, p ≠ q → a ≠ b → c.w (p,a) (q,b) = 0

lemma diagonal (hc : Exact c) (he : Even (Fintype.card I)) : Diagonal c := by
  intro p q a h hn hne
  have id := edge_minor hc he h h
  rw [if_pos rfl] at id
  have id' := mul_eq_one_comm.mp id
  have nil := edge_minor hc he a h
  rw [if_neg hne] at nil
  have e : edgeM c a h = 0 := by
    calc
      _ = edgeM c a h * (minorM c h * edgeM c h h) := by rw [id',mul_one]
      _ = 0 := by rw [← mul_assoc,nil,zero_mul]
  have v := congrArg (fun M : Matrix I I ℂ => M p q) e
  simpa [edgeM,hn.symm] using v
end
end OpenProblemsAttempt.KG

namespace OpenProblemsAttempt.KG
noncomputable section

abbrev Chain := Multiset Bool
abbrev Kernel := Binary Bool

lemma move_flip {A : Type} (f : Binary A) (l r : Multiset A) :
    move (flip f) l r = -move f r l := by simp [move,flip,neg_sub]

lemma propagate_one (f : Kernel) (l r : Chain) (hm : move f l (true ::ₘ r) = 0)
    (prev : ∀ x y : Chain, x.card + y.card = l.card + r.card + 1 →
        x.count true ≤ l.count true → f x y = 0) : f (true ::ₘ l) r = 0 := by
  unfold move at hm
  rw [each_zero (s := l) (by
    intro i t e
    apply prev
    · subst l; simp only [Multiset.card_cons]; omega
    · subst l; cases i <;> simp),zero_sub,neg_eq_zero] at hm
  rw [each_at true (f (true ::ₘ l) r) (by
    intro i t e
    cases i with
    | true => rw [(Multiset.cons_inj_right true).mp e,if_pos rfl]
    | false =>
      rw [if_neg (by decide)]
      have h := congrArg Multiset.card e
      simp only [Multiset.card_cons] at h
      apply prev
      · simp only [Multiset.card_cons]; omega
      · simp)] at hm
  rw [Multiset.count_cons_self] at hm
  exact (mul_eq_zero.mp hm).resolve_left (by norm_cast)

def clean (C A : Kernel) (l r : Chain) :=
  C l r = 0 ∧ C r l = 0 ∧ A l r = 0 ∧ A r l = 0

/-- A finite homogeneous transfer system is determined by the values
where the left list consists entirely of false entries. -/
lemma sweep (C A : Kernel) (d : ℂ) (hd : d ≠ 0)
    (hC : ∀ l r, d * move C l r = A r l - A l r)
    (hA : ∀ l r, move A l r = d * (C l r + C r l))
    (n : ℕ) (hb : ∀ l r : Chain, l.card + r.card = n →
      true ∉ l → clean C A l r) (l r : Chain) (hn : l.card + r.card = n) :
    clean C A l r := by
  suffices z : ∀ k : ℕ, ∀ x y : Chain, x.card + y.card = n → x.count true = k →
      clean C A x y from z _ l r hn rfl
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro x y he hx
    by_cases ht : true ∈ x
    · obtain ⟨u,rfl⟩ := Multiset.exists_cons_of_mem ht
      rw [Multiset.count_cons_self] at hx
      rw [Multiset.card_cons] at he
      have pr (v w : Chain) (h : v.card + w.card = u.card + y.card + 1)
          (hc : v.count true ≤ u.count true) : clean C A v w :=
        ih _ (by omega : v.count true < k) _ _ (by omega) rfl
      have cs := pr u (true ::ₘ y) (by simp only [Multiset.card_cons]; omega) le_rfl
      have g : move C u (true ::ₘ y) = 0 := by
        apply (mul_eq_zero.mp _).resolve_left hd
        rw [hC,cs.2.2.2,cs.2.2.1,sub_zero]
      have g' : move C (true ::ₘ y) u = 0 := by
        apply (mul_eq_zero.mp _).resolve_left hd
        rw [hC,cs.2.2.2,cs.2.2.1,sub_zero]
      exact ⟨propagate_one C u y g (fun _ _ e z => (pr _ _ e z).1),
        propagate_one (flip C) u y (by rw [move_flip,g',neg_zero])
          (fun _ _ e z => (pr _ _ e z).2.1),
        propagate_one A u y (by rw [hA,cs.1,cs.2.1,add_zero,mul_zero])
          (fun _ _ e z => (pr _ _ e z).2.2.1),
        propagate_one (flip A) u y (by rw [move_flip,hA,cs.1,cs.2.1,add_zero,mul_zero,neg_zero])
          (fun _ _ e z => (pr _ _ e z).2.2.2)⟩
    exact hb _ _ he ht

end
end OpenProblemsAttempt.KG

namespace OpenProblemsAttempt.KG
noncomputable section

lemma homogeneous (C A : Kernel) (d : ℂ) (hd : d ≠ 0)
    (hC : ∀ l r, d * move C l r = A r l - A l r)
    (hA : ∀ l r, move A l r = d * (C l r + C r l))
    (bc : ∀ l r : Chain, true ∉ l →
      C (true ::ₘ false ::ₘ l) r = -(d * (l.card+1)) * C l r)
    (ba : ∀ l r : Chain, true ∉ l →
      A (true ::ₘ false ::ₘ l) r = -(d * (l.card+1)) * A l r)
    (rc : ∀ l r : Chain, true ∉ l → C r l = 0)
    (ra : ∀ l r : Chain, true ∉ l → l ≠ 0 → A r l = 0)
    (yc : ∀ r, C {true} r = 0)
    (N : ℕ) (fin : ∀ l r : Chain, N < l.card + r.card → C l r = 0 ∧ A l r = 0) :
    ∀ l r, C l r = 0 ∧ A l r = 0 := by
  by_contra! fail
  let bad (n : ℕ) := ∃ l r : Chain, l.card + r.card = n ∧ ¬(C l r = 0 ∧ A l r = 0)
  have lim (n) (h : bad n) : n ≤ N := by
    obtain ⟨l,r,rfl,h⟩ := h
    exact le_of_not_gt (mt (fin l r) h)
  have ex : ∃ n, bad n := by
    obtain ⟨l,r,h⟩ := fail
    exact ⟨_,l,r,rfl,by tauto⟩
  obtain ⟨n,⟨x,y,hxy,hn⟩,hi⟩ := maximal lim ex
  have fr (l r : Chain) (eq : l.card + r.card = n) (ht : true ∉ l) :
      C l r = 0 ∧ A l r = 0 := by
    have big : n < (true ::ₘ false ::ₘ l).card + r.card := by simp only [Multiset.card_cons];omega
    have z : C (true ::ₘ false ::ₘ l) r = 0 ∧ A (true ::ₘ false ::ₘ l) r = 0 := by
      by_contra h
      exact hi _ big ⟨_,_,rfl,h⟩
    rw [bc _ _ ht,ba _ _ ht] at z
    have nz : -(d * ((l.card : ℂ)+1)) ≠ 0 :=
      neg_ne_zero.mpr (mul_ne_zero hd (by exact_mod_cast Nat.succ_ne_zero l.card))
    exact ⟨(mul_eq_zero.mp z.1).resolve_left nz,(mul_eq_zero.mp z.2).resolve_left nz⟩
  have base (l r : Chain) (eq : l.card + r.card = n) (ht : true ∉ l) : clean C A l r := by
    obtain ⟨hc,ha⟩ := fr l r eq ht
    refine ⟨hc,rc _ _ ht,ha,?_⟩
    by_cases e : l=0
    · subst l
      have z : move C 0 r = 0 := by
        rw [move,each_nil,each_zero (s := r) (by
          intro i t h
          cases i with
          | false =>
            subst r
            exact (fr (false ::ₘ 0) t (by simpa [add_comm] using eq) (by simp)).1
          | true => rw [Multiset.cons_zero,yc]),sub_zero]
      have t := hC 0 r
      rwa [z,ha,sub_zero,mul_zero,eq_comm] at t
    exact ra l r ht e
  have e := sweep C A d hd hC hA n base x y hxy
  exact hn ⟨e.1,e.2.2.1⟩
end
end OpenProblemsAttempt.KG

namespace OpenProblemsAttempt.KG
noncomputable section
variable {A : Type}

def cross (K : Binary A) (u v : A) (l r : Multiset A) :=
  K (u ::ₘ l) (v ::ₘ r)

def total (K : Binary A) (u v : A) (e : ℂ) (l r : Multiset A) :=
  K l (u ::ₘ v ::ₘ r) + e * K l r

def unit0 (l r : Multiset A) : ℂ := by classical exact if l=0 ∧ r=0 then 1 else 0

def residual (K : Binary A) (u v : A) (d e : ℂ) (l r : Multiset A) :=
  d * total K u v e l r - unit0 l r

lemma move_residual (K : Binary A) (u v : A) (d e : ℂ) (l r : Multiset A) :
    move (residual K u v d e) l r = d * move (total K u v e) l r := by
  unfold move residual
  simp only [unit0,Multiset.cons_ne_zero,false_and,and_false,
    if_false,sub_zero,each_left,mul_sub]

variable (K : Binary A) (sym : ∀ l r, K l r = K r l) (hK : ∀ l r, move K l r = 0)

include sym hK in
lemma transfer_C (u v : A) (d e : ℂ) (l r : Multiset A) :
    d * move (cross K u v) l r = residual K u v d e r l - residual K u v d e l r := by
  have z := move_add K l r (u ::ₘ 0) (v ::ₘ 0)
  rw [hK] at z
  simp only [Multiset.cons_add,zero_add] at z
  have t : 0 = (K l (u ::ₘ v ::ₘ r) - K (v ::ₘ u ::ₘ l) r) + move (cross K u v) l r := by
    simpa only [move,each_cons,each_nil,add_zero,Multiset.cons_add,zero_add,cross] using z
  have h0 : unit0 r l = unit0 l r := by unfold unit0; split_ifs <;> tauto
  rw [Multiset.cons_swap v u l,sym (u ::ₘ v ::ₘ l) r] at t
  rw [show move (cross K u v) l r = K r (u ::ₘ v ::ₘ l) - K l (u ::ₘ v ::ₘ r) by
    linear_combination -t]
  unfold residual total
  rw [h0,sym r l]
  ring

include sym hK in
lemma transfer_A (u v : A) (d e : ℂ) (l r : Multiset A) :
    move (residual K u v d e) l r = d * (cross K u v l r + cross K u v r l) := by
  let g : Binary A := fun x y => K x (u ::ₘ v ::ₘ y)
  have z := move_add K l r 0 (u ::ₘ v ::ₘ 0)
  rw [hK] at z
  have t : 0 = -(K (u ::ₘ l) (v ::ₘ r) + K (v ::ₘ l) (u ::ₘ r)) + move g l r := by
    simpa only [move,each_cons,each_nil,add_zero,Multiset.cons_add,zero_add,zero_sub,g] using z
  have h : move (total K u v e) l r = move g l r + e * move K l r := by
    simp only [move,total,g,each_plus,each_left]
    ring
  rw [move_residual,h,hK,mul_zero,add_zero]
  unfold cross
  rw [sym (u ::ₘ r) (v ::ₘ l)]
  congr 1
  linear_combination -t
end
end OpenProblemsAttempt.KG

namespace OpenProblemsAttempt.KG
noncomputable section
variable {A : Type}

def pull (f : Bool → A) (F : Binary A) : Kernel := fun l r => F (l.map f) (r.map f)

/-- The endpoint conclusion from the four boundary tests. -/
lemma endpoint_reduce (K : Binary A) (sym : ∀ l r, K l r = K r l)
    (transfer : ∀ l r, move K l r = 0) (f : Bool → A) (u v : A) (d e : ℂ) (hd : d ≠ 0)
    (N : ℕ) (bound : ∀ l r : Multiset A, N < l.card + r.card → K l r = 0)
    (bc : ∀ l r : Chain, true ∉ l →
      pull f (cross K u v) (true ::ₘ false ::ₘ l) r =
        -(d * (l.card+1)) * pull f (cross K u v) l r)
    (bt : ∀ l r : Chain, true ∉ l →
      pull f (total K u v e) (true ::ₘ false ::ₘ l) r =
        unit0 l r - d * (l.card+1) * pull f (total K u v e) l r)
    (rc : ∀ l r : Chain, true ∉ l → pull f (cross K u v) r l = 0)
    (rt : ∀ l r : Chain, true ∉ l → l ≠ 0 → pull f (total K u v e) r l = 0)
    (yc : ∀ r, pull f (cross K u v) {true} r = 0) :
    d * total K u v e 0 0 = 1 := by
  let C := pull f (cross K u v)
  let F := pull f (total K u v e)
  let Z := pull f (residual K u v d e)
  have ze (l r : Chain) : Z l r = d * F l r - unit0 l r := by
    simp [Z,F,pull,residual,unit0]
  have hC (l r) : d * move C l r = Z r l - Z l r := by
    have h := transfer_C K sym transfer u v d e (l.map f) (r.map f)
    rw [move_map] at h
    exact h
  have hA (l r) : move Z l r = d * (C l r + C r l) := by
    have h := transfer_A K sym transfer u v d e (l.map f) (r.map f)
    rw [move_map] at h
    exact h
  have hz (l r : Chain) (ht : true ∉ l) :
      Z (true ::ₘ false ::ₘ l) r = -(d * (l.card+1)) * Z l r := by
    rw [ze,ze]
    change d * pull f (total K u v e) _ _ - _ = _
    rw [bt l r ht]
    have a : unit0 (true ::ₘ false ::ₘ l) r = 0 := by simp [unit0]
    rw [a,sub_zero]
    by_cases h : l=0
    · subst l; simp; ring
    · simp only [unit0,h,false_and,if_false]
      ring
  have rev (l r : Chain) (ht : true ∉ l) (ne : l ≠ 0) : Z r l = 0 := by
    rw [ze]
    change d * pull f (total K u v e) r l - _ = _
    rw [rt l r ht ne]
    simp [unit0,ne]
  have lim (l r : Chain) (hn : N < l.card + r.card) : C l r = 0 ∧ Z l r = 0 := by
    have z : unit0 l r = 0 := by
      unfold unit0
      rw [if_neg (by rintro ⟨rfl,rfl⟩;simp at hn)]
    rw [ze,z]
    unfold C F pull cross total
    rw [bound (u ::ₘ l.map f) _ (by simp only [Multiset.card_cons,Multiset.card_map];omega),
      bound (l.map f) (u ::ₘ v ::ₘ r.map f) (by simp only [Multiset.card_cons,Multiset.card_map];omega),
      bound (l.map f) (r.map f) (by simpa using hn)]
    simp
  have q := (homogeneous C Z d hd hC hA bc hz rc rev yc N lim 0 0).2
  rw [ze,sub_eq_zero] at q
  simpa [F,pull,unit0] using q
end
end OpenProblemsAttempt.KG

namespace OpenProblemsAttempt.KG
noncomputable section
variable {I : Type} [DecidableEq I] {S : Finset I} {c : Net I} {p q : I}
    {a b : Col}

structure Side (c : Net I) (S : Finset I) (p q : I) : Prop where
  pn : p ∉ S
  qn : q ∉ S
  pq : p ≠ q
  off : Diagonal c
  ev : Even S.card
  left : Base c (insert q S) p
  right : Base c (insert p S) q

lemma Side.rev (h : Side c S p q) : Side c S q p :=
  ⟨h.qn,h.pn,h.pq.symm,h.off,h.ev,h.right,h.left⟩

lemma Side.odd (h : Side c S p q) : Odd (insert q S).card := by
  rw [Finset.card_insert_of_notMem h.qn]
  exact h.ev.add_one

lemma eqK (ev : Even S.card) (c : Net I) (u v : Wd I) (l r : Rows I) :
    K c S u v l r = K c S u v r l := by
  rw [K_swap,ev.neg_one_pow,one_mul]

lemma K_colors (ev : Even S.card) (c : Net I) (u v : Wd I) :
    K c S u v = K c S v u := by
  funext l r
  rw [eqK ev c v u]
  unfold K form altSum
  apply Finset.sum_congr rfl
  intro t _
  dsimp only
  rw [mul_comm (mom c S l _)]

lemma Side.eval (hs : Side c S p q) (hba : b ≠ a) (L : Rows I) (l : Tokens) :
    K c S (solid b) (solid a) L ((q,a) ::ₘ rows p l) =
      token l a * mom c S L (solid b) -
      ↑(l.count a) * (c.w (q,a) (p,a) * K c S (solid b) (solid a) L (rows p (l.erase a))) := by
  rw [drop_form hs.qn hs.left hs.odd hba]
  congr 1
  apply each_at
  intro i t ht
  subst l
  by_cases h : i = a
  · subst i; rw [if_pos rfl,Multiset.erase_cons_head]
  rw [if_neg h,hs.off hs.pq.symm (Ne.symm h),zero_mul]

def spots (p q : I) (a : Col) (i : Bool) : Lab I := (if i then q else p,a)
def strip (p q : I) (a : Col) (l : Chain) := l.map (spots p q a)

omit [DecidableEq I] in
lemma strip_eq (p q : I) (a : Col) (l : Chain) (h : true ∉ l) :
    strip p q a l = rows p (Multiset.replicate l.card a) := by
  unfold strip rows
  induction l using Multiset.induction with
  | empty => simp
  | cons i l ih =>
    cases i with
    | false =>
      rw [Multiset.map_cons,ih (by simpa using h),Multiset.card_cons,
        Multiset.replicate_succ,Multiset.map_cons]
      rfl
    | true => simp at h

lemma kill_wrong (hs : Side c S p q) (hab : a ≠ b) (r : Chain) (hr : r ≠ 0)
    (L : Rows I) :
    mom c S (strip p q a r + L) (solid b) = 0 := by
  obtain ⟨i,hi⟩ := Multiset.exists_mem_of_ne_zero hr
  obtain ⟨t,ht⟩ := Multiset.exists_cons_of_mem hi
  subst r
  unfold strip mom
  rw [Multiset.map_cons,Multiset.cons_add,expand_row,textAt,each_map]
  apply each_zero
  intro j u h
  have hj : j ∈ S := by
    show j ∈ S.val
    rw [← h]; simp
  have hp : p ≠ j := by rintro rfl; exact hs.pn hj
  have hq : q ≠ j := by rintro rfl; exact hs.qn hj
  have z : c.w (spots p q a i) (j,solid b j) = 0 := by
    cases i
    · exact hs.off hp hab
    · exact hs.off hq hab
  rw [z,zero_mul]

lemma boundK (c : Net I) (S : Finset I) (x y : Wd I) (l r : Rows I)
    (h : 2*S.card < l.card + r.card) : K c S x y l r = 0 := by
  unfold K form altSum
  apply Finset.sum_eq_zero
  intro t _
  dsimp only
  unfold mom
  by_cases a : S.card < l.card
  · rw [too_many c l _ (by simpa [textAt] using a),zero_mul,mul_zero]
  · have b : S.card < r.card := by omega
    rw [too_many c r _ (by simpa [textAt] using b),mul_zero,mul_zero]
end
end OpenProblemsAttempt.KG

namespace OpenProblemsAttempt.KG
noncomputable section
variable {I : Type} [DecidableEq I] {S : Finset I} {c : Net I} {p q : I}
    {a b : Col}
def J (c : Net I) (S : Finset I) (a b : Col) := K c S (solid b) (solid a)

lemma symJ (hs : Even S.card) (c : Net I) (a b : Col) (L R : Rows I) :
    J c S a b L R = J c S a b R L := eqK hs _ _ _ _ _

lemma Jrev (hs : Even S.card) (c : Net I) (a b : Col) :
    J c S a b = J c S b a := K_colors hs _ _ _

lemma rep_empty (l : Chain) (a : Col) : Multiset.replicate l.card a = 0 ↔ l=0 := by
  constructor
  · intro e
    simpa using congrArg Multiset.card e
  · intro e; simp [e]

lemma Side.none (hs : Side c S p q) (h : a ≠ b) (L : Rows I)
    (l : Chain) (hl : true ∉ l) :
    J c S a b L ((q,b) ::ₘ strip p q a l) = 0 := by
  rw [Jrev hs.ev,strip_eq _ _ _ _ hl,J,hs.eval h]
  have z : b ∉ Multiset.replicate l.card a := by simp [Multiset.mem_replicate,h.symm]
  have nt : token (Multiset.replicate l.card a) b = 0 := by
    exact if_neg (by intro e; rw [e] at z; simp at z)
  rw [nt,Multiset.count_eq_zero_of_notMem z,zero_mul,Nat.cast_zero,zero_mul,sub_zero]

lemma Side.both (hs : Side c S p q) (h : a ≠ b) (L : Rows I)
    (l : Chain) (hl : true ∉ l) :
    total (J c S a b) (p,b) (q,b) (c.w (q,b) (p,b)) L (strip p q a l) =
      if l=0 then mom c S L (solid a) else 0 := by
  have z : b ∉ Multiset.replicate l.card a := by simp [Multiset.mem_replicate,h.symm]
  rw [total,Jrev hs.ev,strip_eq p q a l hl,Multiset.cons_swap (p,b) (q,b)]
  have e := hs.eval h L (b ::ₘ Multiset.replicate l.card a)
  have tok : token (b ::ₘ Multiset.replicate l.card a) b = if l=0 then 1 else 0 := by
    simp [token,← Multiset.cons_zero,rep_empty]
  rw [tok,Multiset.count_cons_self,Multiset.count_eq_zero_of_notMem z,
    Multiset.erase_cons_head] at e
  simp only [rows,Multiset.map_cons] at e
  unfold J rows
  rw [e]
  simp [ite_mul]

lemma Side.left_step (hs : Side c S p q) (h : a ≠ b) (L : Rows I)
    (l : Chain) (hl : true ∉ l) :
    J c S a b ((q,a) ::ₘ (p,a) ::ₘ strip p q a l) L =
      (if l=0 then mom c S L (solid b) else 0) -
        c.w (q,a) (p,a) * (l.card+1) * J c S a b (strip p q a l) L := by
  rw [symJ hs.ev,symJ hs.ev c a b (strip _ _ _ l) L,strip_eq p q a l hl]
  have e := hs.eval h.symm L (a ::ₘ Multiset.replicate l.card a)
  have tok : token (a ::ₘ Multiset.replicate l.card a) a = if l=0 then 1 else 0 := by
    simp [token,← Multiset.cons_zero,rep_empty]
  rw [tok,Multiset.count_cons_self,Multiset.count_replicate_self,Multiset.erase_cons_head] at e
  simp only [rows,Multiset.map_cons] at e
  unfold J rows
  rw [e,ite_mul,one_mul,zero_mul]
  push_cast
  ring

lemma Side.cross_step (hs : Side c S p q) (h : a ≠ b) (L : Rows I)
    (l : Chain) (hl : true ∉ l) :
    J c S a b ((p,b) ::ₘ (q,a) ::ₘ (p,a) ::ₘ strip p q a l) L =
      -(c.w (q,a) (p,a) * (l.card+1)) * J c S a b ((p,b) ::ₘ strip p q a l) L := by
  rw [symJ hs.ev,symJ hs.ev c a b ((p,b) ::ₘ strip _ _ _ l) L,strip_eq p q a l hl,
    Multiset.cons_swap (p,b) (q,a),Multiset.cons_swap (p,b) (p,a)]
  have e := hs.eval h.symm L (a ::ₘ b ::ₘ Multiset.replicate l.card a)
  have z : token (a ::ₘ b ::ₘ Multiset.replicate l.card a) a = 0 := by
    simp [token,← Multiset.cons_zero]
  rw [z,Multiset.count_cons_self,Multiset.count_cons_of_ne h,Multiset.count_replicate_self,
    Multiset.erase_cons_head] at e
  simp only [rows,Multiset.map_cons] at e
  unfold J rows
  rw [e]
  push_cast
  ring
end
end OpenProblemsAttempt.KG

namespace OpenProblemsAttempt.KG
noncomputable section
variable {I : Type} [DecidableEq I] {S : Finset I} {c : Net I} {p q : I}
    {a b : Col}

lemma Side.pure_pair (hs : Side c S p q) (b : Col) :
    mom c S ((p,b) ::ₘ (q,b) ::ₘ 0) (solid b) +
      c.w (q,b) (p,b) * mom c S 0 (solid b) = 1 := by
  have h := drop_vertex hs.qn hs.left hs.odd (b ::ₘ 0) (solid b) (a := b) (b := b)
    (fun _ _ => Or.inl rfl)
  have e : delta S b (solid b) = 1 := delta_eq fun _ _ => rfl
  have t : token (b ::ₘ 0) b = 1 := if_pos (Multiset.cons_zero _)
  rw [t,e,one_mul,each_cons,each_nil,add_zero] at h
  rw [Multiset.cons_swap]
  simpa only [rows,response,Multiset.map_cons,Multiset.map_zero] using (eq_sub_iff_add_eq.mp h)

lemma Side.z_pure (hs : Side c S p q) (h : a ≠ b) (r : Chain) :
    mom c S ((p,b) ::ₘ (q,b) ::ₘ strip p q a r) (solid b) +
      c.w (q,b) (p,b) * mom c S (strip p q a r) (solid b) =
        if r=0 then 1 else 0 := by
  by_cases hr : r = 0
  · subst r; simpa [strip] using hs.pure_pair b
  have h₁ := kill_wrong hs h r hr ((p,b) ::ₘ (q,b) ::ₘ 0)
  have h₂ := kill_wrong hs h r hr 0
  rw [Multiset.add_cons,Multiset.add_cons,add_zero] at h₁
  rw [add_zero] at h₂
  rw [h₁,h₂,mul_zero,add_zero,if_neg hr]

lemma Side.total_step (hs : Side c S p q) (h : a ≠ b) (l r : Chain)
    (hl : true ∉ l) :
    total (J c S a b) (p,b) (q,b) (c.w (q,b) (p,b))
      ((q,a) ::ₘ (p,a) ::ₘ strip p q a l) (strip p q a r) =
    unit0 l r - c.w (q,a) (p,a) * (l.card+1) *
      total (J c S a b) (p,b) (q,b) (c.w (q,b) (p,b)) (strip p q a l) (strip p q a r) := by
  unfold total
  rw [hs.left_step h _ l hl,hs.left_step h _ l hl]
  by_cases e : l=0
  · rw [if_pos e,if_pos e]
    have z : unit0 l r = if r=0 then 1 else 0 := by simp [unit0,e]
    rw [z,← hs.z_pure h r]
    ring
  · rw [if_neg e,if_neg e,show unit0 l r = 0 by simp [unit0,e]]
    ring

lemma Side.endpoint (hs : Side c S p q) (a : Col) (hd : c.w (q,a) (p,a) ≠ 0) :
    c.w (q,a) (p,a) * c.wick (textAt S (solid a)) = 1 := by
  obtain ⟨b,hba,_⟩ := col_third a a
  have h := hba.symm
  have e := endpoint_reduce (J c S a b) (symJ hs.ev c a b) (ward c S (solid b) (solid a))
    (spots p q a) (p,b) (q,b) _ (c.w (q,b) (p,b)) hd (2*S.card) (boundK _ _ _ _)
    (by
      intro l r hl
      simpa only [pull,cross,Multiset.map_cons,strip,spots,Bool.false_eq_true,if_false,if_true]
        using hs.cross_step h ((q,b) ::ₘ strip p q a r) l hl)
    (by
      intro l r hl
      simpa only [pull,Multiset.map_cons,strip,spots,Bool.false_eq_true,if_false,if_true]
        using hs.total_step h l r hl)
    (by
      intro l r hl
      exact hs.none h _ l hl)
    (by
      intro l r hl hz
      exact (hs.both h (strip p q a r) l hl).trans (if_neg hz))
    (by
      intro r
      have z := hs.rev.none h ((q,b) ::ₘ strip p q a r) (false ::ₘ 0) (by simp)
      rw [symJ hs.ev] at z
      simpa [pull,cross,strip,spots] using z)
  have z := hs.both h 0 0 (by simp)
  rw [strip,Multiset.map_zero,if_pos rfl,empty_rows] at z
  rwa [z] at e
end
end OpenProblemsAttempt.KG

namespace OpenProblemsAttempt.KG
/- Unweighted matching obstruction, after Bogdanov's argument. -/
section MixedMatchingProof

set_option maxHeartbeats 1200000

variable {I : Type}

private def mmColor (j : ℕ) : Fin 3 := if j % 2 = 0 then 0 else 1

private def mmMixed (M : Fin 3 → I → I) : Prop :=
  ∃ w : I → Fin 3, (∃ i j, w i ≠ w j) ∧ ∀ i, w (M (w i) i) = w i

private structure mmCycle (M : Fin 3 → I → I) (x : ℕ → I) (n : ℕ) : Prop where
  pos : 0 < n
  even : n % 2 = 0
  back : x n = x 0
  step : ∀ i, x (i+1) = M (mmColor i) (x i)
  inj : ∀ i < n, ∀ j < n, x i = x j → i = j

variable {M : Fin 3 → I → I} {x : ℕ → I} {n : ℕ}

private theorem mmSplit (inv : ∀ k, Function.Involutive (M k))
    (A : Set I) (p q : Fin 3) (hpq : p ≠ q)
    (hin : A.Nonempty) (hout : ∃ u : I, u ∉ A)
    (cp : ∀ i ∈ A, M p i ∈ A) (cq : ∀ i ∈ A, M q i ∈ A) :
    mmMixed M := by
  classical
  obtain ⟨u,hu⟩ := hin
  obtain ⟨v,hv⟩ := hout
  refine ⟨fun i ↦ if i ∈ A then p else q, ⟨u,v,by simp [hu,hv,hpq]⟩,?_⟩
  intro i
  by_cases hi : i ∈ A
  · simp [hi,cp i hi]
  · have hc : M q i ∉ A := by
      intro hm
      apply hi
      rw [← inv q i]
      exact cq _ hm
    simp [hi,hc]

private theorem mmShared [Fintype I] [DecidableEq I] (h : 4 < Fintype.card I)
    (inv : ∀ k, Function.Involutive (M k))
    {p q : Fin 3} (ne : p ≠ q) {u : I} (e : M p u = M q u) : mmMixed M := by
  have ex : ∃ v : I, v ∉ ({u,M p u} : Set I) := by
    by_contra! hc
    have hs : (Finset.univ : Finset I) ⊆ {u,M p u} := by
      intro v _
      simpa using hc v
    have h1 := Finset.card_le_card hs
    rw [Finset.card_univ] at h1
    have h2 := Finset.card_insert_le u ({M p u} : Finset I)
    rw [Finset.card_singleton] at h2
    omega
  refine mmSplit inv {u,M p u} p q ne ⟨u,Or.inl rfl⟩ ex ?_ ?_
  · intro i hi
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hi ⊢
    rcases hi with hi | hi <;> rw [hi] <;> simp [inv p u]
  · rw [e]
    intro i hi
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hi ⊢
    rcases hi with hi | hi <;> rw [hi] <;> simp [inv q u]

private theorem mmWalk [Fintype I] (inv : ∀ k, Function.Involutive (M k))
    (fix : ∀ k i, M k i ≠ i) (u : I) : ∃ x n, mmCycle M x n := by
  classical
  let x : ℕ → I := Nat.rec u (fun j a ↦ M (mmColor j) a)
  have hs : ∀ i, x (i+1) = M (mmColor i) (x i) := fun _ ↦ rfl
  let P : ℕ → Prop := fun n ↦ ∃ j < n, x n = x j
  let _ : DecidablePred P := fun _ ↦ Classical.propDecidable _
  have ex : ∃ n, P n := by
    obtain ⟨i,j,hij,he⟩ := Fintype.exists_ne_map_eq_of_card_lt
      (fun k : Fin (Fintype.card I + 1) ↦ x k.val) (by simp)
    have ne : i.val ≠ j.val := fun he' ↦ hij (Fin.ext he')
    rcases lt_or_gt_of_ne ne with h | h
    · exact ⟨j.val,i.val,h,he.symm⟩
    · exact ⟨i.val,j.val,h,he⟩
  let n := Nat.find ex
  obtain ⟨j,hj,he⟩ := Nat.find_spec ex
  change j < n at hj
  change x n = x j at he
  have inj : ∀ i < n, ∀ j < n, x i = x j → i = j := by
    intro i hi j hj h
    by_contra hn
    rcases lt_or_gt_of_ne hn with hlt | hlt
    · exact Nat.find_min ex hj ⟨i,hlt,h.symm⟩
    · exact Nat.find_min ex hi ⟨j,hlt,h⟩
  have hn : 0 < n := by omega
  have hback : x (n-1) = M (mmColor (n-1)) (x j) := by
    rw [← he,show x n = M (mmColor (n-1)) (x (n-1)) by
      simpa [Nat.sub_add_cancel hn] using hs (n-1),inv _ _]
  have hpar : j%2 = n%2 := by
    by_contra h
    have hj' : j+1 < n := by
      by_contra h'
      have he' : x (j+1) = x j := by rwa [show j+1 = n by omega]
      exact fix (mmColor j) (x j) he'
    have hc : mmColor (n-1) = mmColor j := by
      unfold mmColor
      rw [show (n-1)%2 = j%2 by omega]
    rw [hc,← hs] at hback
    have := inj _ (by omega) _ hj' hback
    omega
  have hj0 : j = 0 := by
    by_contra ne
    have hc : mmColor (n-1) = mmColor (j-1) := by
      unfold mmColor
      rw [show (n-1)%2 = (j-1)%2 by omega]
    rw [hc,show x j = M (mmColor (j-1)) (x (j-1)) by
      simpa [Nat.sub_add_cancel (show 1 ≤ j by omega)] using hs (j-1),inv _ _] at hback
    have := inj _ (by omega) _ (by omega) hback
    omega
  exact ⟨x,n,hn,by omega,by rwa [hj0] at he,hs,inj⟩

private def mmNext (n i : ℕ) := if i+1=n then 0 else i+1

private theorem mmForward (z : mmCycle M x n) (i : ℕ) (hi : i < n) :
    mmNext n i < n ∧ x (mmNext n i) = M (mmColor i) (x i) := by
  unfold mmNext
  split
  · rename_i he
    exact ⟨z.pos,by rw [← z.step,he,z.back]⟩
  · exact ⟨by omega,z.step i⟩

private theorem mmNeighbors (z : mmCycle M x n) (inv : ∀ k, Function.Involutive (M k))
    (i : ℕ) (hi : i < n) (k : Fin 3) (hk : k ≠ 2) :
    ∃ j < n, x j = M k (x i) ∧
      ((k = mmColor i ∧ j = mmNext n i) ∨ (k = mmColor j ∧ i = mmNext n j)) := by
  by_cases hc : k = mmColor i
  · exact ⟨_,(mmForward z i hi).1,hc ▸ (mmForward z i hi).2,Or.inl ⟨hc,rfl⟩⟩
  have prev : ∃ j < n, i = mmNext n j ∧ k = mmColor j := by
    have hn := z.even
    by_cases h : i = 0
    · refine ⟨n-1, by omega, by simp [mmNext,Nat.sub_add_cancel z.pos,h], ?_⟩
      unfold mmColor at *
      split_ifs at * <;> omega
    · refine ⟨i-1, by omega, ?_, ?_⟩
      · unfold mmNext; split <;> omega
      · unfold mmColor at *
        split_ifs at * <;> omega
  obtain ⟨j,hj,he,he'⟩ := prev
  refine ⟨j,hj,?_,Or.inr ⟨he',he⟩⟩
  rw [he,he',(mmForward z j hj).2,inv _ _]

private def mmAll (x : ℕ → I) (n : ℕ) := ∀ u : I, ∃ i < n, x i = u

private theorem mmConnected (z : mmCycle M x n) (inv : ∀ k, Function.Involutive (M k))
    (no : ¬mmMixed M) : mmAll x n := by
  let A : Set I := {u | ∃ i < n, x i = u}
  have stable : ∀ k : Fin 3, k ≠ 2 → ∀ u ∈ A, M k u ∈ A := by
    rintro k hk _ ⟨i,hi,rfl⟩
    obtain ⟨j,hj,he,_⟩ := mmNeighbors z inv i hi k hk
    exact ⟨j,hj,he⟩
  intro u
  by_contra hu
  exact no (mmSplit inv A 0 1 (by decide) ⟨x 0,0,z.pos,rfl⟩ ⟨u,hu⟩
    (stable _ (by decide)) (stable _ (by decide)))

private theorem mmTransfer (z : mmCycle M x n) (inv : ∀ k, Function.Involutive (M k))
    (allx : mmAll x n) (w : ℕ → Fin 3)
    (diff : ∃ i < n, ∃ j < n, w i ≠ w j)
    (along : ∀ i < n, w i = mmColor i ↔ w (mmNext n i) = mmColor i)
    (chords : ∀ i < n, w i = 2 → ∃ j < n, w j = 2 ∧ x j = M 2 (x i)) :
    mmMixed M := by
  have hw := allx
  choose p hp he using hw
  have key : ∀ i < n, p (x i) = i := fun i hi ↦ z.inj _ (hp _) i hi (he _)
  obtain ⟨i,hi,j,hj,hne⟩ := diff
  refine ⟨fun u ↦ w (p u), ⟨x i,x j,by simpa only [key i hi,key j hj]⟩,?_⟩
  intro u
  obtain ⟨a,ha,rfl⟩ := allx u
  dsimp
  rw [key a ha]
  by_cases hc : w a = 2
  · obtain ⟨b,hb,hc',hb'⟩ := chords a ha hc
    rw [hc,← hb',key b hb,hc']
  obtain ⟨b,hb,hb',hr⟩ := mmNeighbors z inv a ha (w a) hc
  rw [← hb',key b hb]
  rcases hr with ⟨hk,hnext⟩ | ⟨hk,hnext⟩
  · exact (congrArg w hnext).trans (((along a ha).mp hk).trans hk.symm)
  · have ht := (along b hb).mpr ((congrArg w hnext.symm).trans hk)
    exact ht.trans hk.symm

private def mmTwo (a b i : ℕ) : Fin 3 :=
  if i = a ∨ i = b then 2 else if a < i ∧ i < b then mmColor b else mmColor a

private def mmFour (a b c d i : ℕ) : Fin 3 :=
  if i = a ∨ i = b ∨ i = c ∨ i = d then 2 else
    if (a < i ∧ i < b) ∨ (c < i ∧ i < d) then mmColor b else mmColor a

private theorem mmAlongTwo {a b : ℕ} (hab : a < b) (hb : b < n)
    (hne : n % 2 = 0) (hpa : a%2 ≠ b%2) :
    ∀ i < n, mmTwo a b i = mmColor i ↔ mmTwo a b (mmNext n i) = mmColor i := by
  intro i hi
  unfold mmNext mmTwo mmColor
  split_ifs <;> omega

private theorem mmAlongFour {a b c d : ℕ} (hab : a < b) (hbc : b < c) (hcd : c < d)
    (hd : d < n) (hne : n % 2 = 0) (hpa : a%2 ≠ b%2) (hpc : c%2 = a%2)
    (hpd : d%2 = b%2) :
    ∀ i < n, mmFour a b c d i = mmColor i ↔
      mmFour a b c d (mmNext n i) = mmColor i := by
  intro i hi
  unfold mmNext mmFour mmColor
  split_ifs <;> omega

private theorem mmOdd (z : mmCycle M x n) (inv : ∀ k, Function.Involutive (M k))
    (allx : mmAll x n) (size : 4 < n) {a b : ℕ}
    (hab : a < b) (hb : b < n) (hpa : a%2 ≠ b%2) (hch : x b = M 2 (x a)) :
    mmMixed M := by
  obtain ⟨j,hj,hja,hjb⟩ : ∃ j < n, j ≠ a ∧ j ≠ b := by
    by_cases h1 : 0 < a
    · exact ⟨0, by omega, by omega, by omega⟩
    by_cases h2 : 1 < b
    · exact ⟨1, by omega, by omega, by omega⟩
    exact ⟨2, by omega, by omega, by omega⟩
  refine mmTransfer z inv allx (mmTwo a b) ⟨a, by omega, j, hj, ?_⟩
    (mmAlongTwo hab hb z.even hpa) ?_
  · rw [mmTwo, if_pos (show a = a ∨ a = b from Or.inl rfl),
      mmTwo, if_neg (show ¬(j = a ∨ j = b) by omega)]
    unfold mmColor
    split_ifs <;> decide
  · intro i _ hw
    have he : i = a ∨ i = b := by
      by_contra hn
      rw [mmTwo,if_neg hn] at hw
      unfold mmColor at hw
      split_ifs at hw <;> omega
    rcases he with he | he <;> subst i
    · exact ⟨b,hb,by simp [mmTwo],hch⟩
    · exact ⟨a,by omega,by simp [mmTwo],by rw [hch, inv _ _]⟩

private theorem mmCross (z : mmCycle M x n) (inv : ∀ k, Function.Involutive (M k))
    (allx : mmAll x n) (size : 4 < n) {a b c d : ℕ}
    (hab : a < b) (hbc : b < c) (hcd : c < d) (hd : d < n)
    (hpa : a%2 ≠ b%2) (hpc : c%2 = a%2) (hpd : d%2 = b%2)
    (hch : x c = M 2 (x a)) (hch' : x d = M 2 (x b)) : mmMixed M := by
  obtain ⟨j,hj,hja,hjb,hjc,hjd⟩ : ∃ j < n, j ≠ a ∧ j ≠ b ∧ j ≠ c ∧ j ≠ d := by
    by_cases h1 : 0 < a
    · exact ⟨0, by omega, by omega, by omega, by omega, by omega⟩
    by_cases h2 : 1 < b
    · exact ⟨1, by omega, by omega, by omega, by omega, by omega⟩
    by_cases h3 : 2 < c
    · exact ⟨2, by omega, by omega, by omega, by omega, by omega⟩
    by_cases h4 : 3 < d
    · exact ⟨3, by omega, by omega, by omega, by omega, by omega⟩
    exact ⟨4, by omega, by omega, by omega, by omega, by omega⟩
  refine mmTransfer z inv allx (mmFour a b c d) ⟨a, by omega, j, hj, ?_⟩
    (mmAlongFour hab hbc hcd hd z.even hpa hpc hpd) ?_
  · rw [mmFour, if_pos (show a = a ∨ a = b ∨ a = c ∨ a = d from Or.inl rfl),
      mmFour, if_neg (show ¬(j = a ∨ j = b ∨ j = c ∨ j = d) by omega)]
    unfold mmColor
    split_ifs <;> decide
  · intro i _ hw
    have he : i = a ∨ i = b ∨ i = c ∨ i = d := by
      by_contra hn
      rw [mmFour,if_neg hn] at hw
      unfold mmColor at hw
      split_ifs at hw <;> omega
    rcases he with he | he | he | he <;> subst i
    · exact ⟨c,by omega,by simp [mmFour],hch⟩
    · exact ⟨d,hd,by simp [mmFour],hch'⟩
    · exact ⟨a,by omega,by simp [mmFour],by rw [hch, inv _ _]⟩
    · exact ⟨b,by omega,by simp [mmFour],by rw [hch', inv _ _]⟩

private theorem mmShortest (z : mmCycle M x n) (inv : ∀ k, Function.Involutive (M k))
    (fix : ∀ k i, M k i ≠ i) (allx : mmAll x n) (size : 4 < n) : mmMixed M := by
  let P := fun d : ℕ ↦ ∃ a b : ℕ, a < b ∧ b < n ∧ d = b-a ∧ x b = M 2 (x a)
  let _ : DecidablePred P := fun _ ↦ Classical.propDecidable _
  have ex : ∃ d, P d := by
    obtain ⟨j,hj,he⟩ := allx (M 2 (x 0))
    have pos : 0 < j := Nat.pos_of_ne_zero (by
      rintro rfl
      exact fix 2 (x 0) he.symm)
    exact ⟨j,0,j,pos,hj,by omega,he⟩
  obtain ⟨a,b,hab,hb,hmin,hch⟩ := Nat.find_spec ex
  have hpar : a%2 ≠ b%2 ∨ a%2 = b%2 := ne_or_eq _ _
  rcases hpar with hp | hp
  · exact mmOdd z inv allx size hab hb hp hch
  have hk : a+1 < b := by omega
  obtain ⟨e,he,hch'⟩ := allx (M 2 (x (a+1)))
  have ne : e ≠ a+1 := by
    rintro rfl
    exact fix 2 (x (a+1)) hch'.symm
  rcases lt_or_gt_of_ne ne with lt | gt
  · have hch'' : x (a+1) = M 2 (x e) := by rw [hch', inv _ _]
    by_cases hp' : e%2 = (a+1)%2
    · have hleft : e < a := by omega
      exact mmCross z inv allx size hleft (Nat.lt_succ_self a) hk hb
        (by omega) hp'.symm hp.symm hch'' hch
    · exact mmOdd z inv allx size lt (by omega) hp' hch''
  · have hlen := Nat.find_min' ex (m := e-(a+1)) ⟨a+1,e,gt,he,rfl,hch'⟩
    have hright : b < e := by omega
    by_cases hp' : (a+1)%2 = e%2
    · exact mmCross z inv allx size (Nat.lt_succ_self a) hk hright he
        (by omega) hp.symm hp'.symm hch hch'
    · exact mmOdd z inv allx size gt he hp' hch'

/-- Bogdanov's unweighted obstruction. Three perfect matchings on more than
four vertices admit a perfect matching using at least two of their colors. -/
theorem mixedMatching {I : Type} [Fintype I] [DecidableEq I]
    (h : 4 < Fintype.card I) (M : Fin 3 → I → I)
    (inv : ∀ k, Function.Involutive (M k)) (fix : ∀ k i, M k i ≠ i) :
    ∃ w : I → Fin 3, (∃ i j, w i ≠ w j) ∧ ∀ i, w (M (w i) i) = w i := by
  change mmMixed M
  by_cases shared : ∃ p q : Fin 3, p ≠ q ∧ ∃ u, M p u = M q u
  · obtain ⟨p,q,ne,u,e⟩ := shared
    exact mmShared h inv ne e
  obtain ⟨u⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card I by omega)
  obtain ⟨x,n,z⟩ := mmWalk inv fix u
  by_contra no
  have allx := mmConnected z inv no
  have sur : Function.Surjective (fun i : Fin n ↦ x i.val) := by
    intro v
    obtain ⟨i,hi,he⟩ := allx v
    exact ⟨⟨i,hi⟩,he⟩
  have sz := Fintype.card_le_of_surjective _ sur
  rw [Fintype.card_fin] at sz
  exact no (mmShortest z inv fix allx (h.trans_le sz))

end MixedMatchingProof
end OpenProblemsAttempt.KG

namespace OpenProblemsAttempt.KG
noncomputable section
open Finset
variable {I : Type} [Fintype I] [DecidableEq I] {c : Net I}

lemma side_full (hc : Exact c) (he : Even (Fintype.card I)) {p q : I} (hne : q ≠ p) :
    Side c ((univ.erase p).erase q) p q := by
  have ev := odd2 he hne
  rw [card_insert_of_notMem (notMem_erase _ _),Nat.odd_iff] at ev
  refine ⟨by simp,by simp,hne.symm,diagonal hc he,by rw [Nat.even_iff];omega,
    base2 hc hne,?_⟩
  have eq : (univ.erase p).erase q = (univ.erase q).erase p := by
    ext x; simp only [mem_erase,mem_univ]; tauto
  rw [eq]
  exact base2 hc hne.symm

def link (c : Net I) (a : Col) (p q : I) := q ≠ p ∧ c.w (p,a) (q,a) ≠ 0

lemma unique_partner (hc : Exact c) (he : Even (Fintype.card I)) (a : Col) (p : I) :
    ∃! q, link c a p q := by
  classical
  have h := singleton_pure (exact_base hc p) (odd_erase he p) a a
  simp only [pureVal,response,rows,Multiset.map_singleton] at h
  rw [← Multiset.cons_zero (p,a),row_sum,if_true] at h
  let s := (univ.erase p).filter (fun q => c.w (p,a) (q,a) ≠ 0)
  have e : (s.card : ℂ) = 1 := by
    rw [← h]
    unfold s
    rw [← Finset.sum_boole]
    apply Finset.sum_congr rfl
    intro q hq
    rw [empty_rows]
    by_cases hz : c.w (p,a) (q,a) = 0
    · rw [if_neg (not_not.mpr hz),hz,zero_mul]
    have side := side_full hc he (mem_erase.mp hq).1
    rw [if_pos hz, c.symm (p,a) (q,a)]
    exact (side.endpoint a (by rw [c.symm]; exact hz)).symm
  obtain ⟨q,hq⟩ := Finset.card_eq_one.mp (show s.card=1 by exact_mod_cast e)
  have eq (x : I) : link c a p x ↔ x=q := by
    rw [← Finset.mem_singleton,← hq]
    simp [s,link]
  exact ⟨q,(eq q).mpr rfl, fun x hx => (eq x).mp hx⟩

def Paired (c : Net I) (M : Col → I → I) : Prop :=
  ∀ a p q, link c a p q ↔ q = M a p

lemma matching (hc : Exact c) (he : Even (Fintype.card I)) : ∃ M, Paired c M := by
  choose M hm using fun a p => (unique_partner hc he a p).exists
  exact ⟨M, fun a p q => ⟨fun hx => (unique_partner hc he a p).unique hx (hm a p), fun e => e.symm ▸ hm a p⟩⟩

variable {M : Col → I → I}

omit [Fintype I] [DecidableEq I] in
lemma Paired.hit (h : Paired c M) (a : Col) (p : I) : link c a p (M a p) :=
  (h a p _).mpr rfl

omit [Fintype I] [DecidableEq I] in
lemma Paired.inv (h : Paired c M) (a : Col) : Function.Involutive (M a) := by
  intro p
  have e := h.hit a p
  apply Eq.symm
  rw [← h]
  exact ⟨e.1.symm,by rw [c.symm]; exact e.2⟩

omit [Fintype I] [DecidableEq I] in
lemma chosen_nonzero (h : Paired c M) (off : Diagonal c) (w : Wd I) (p q : I) (hne : q ≠ p)
    (hx : c.w (p,w p) (q,w q) ≠ 0) : q = M (w p) p := by
  have e : w p = w q := by by_contra he; exact hx (off hne.symm he)
  exact (h _ _ _).mp ⟨hne,by rw [← e] at hx; exact hx⟩

omit [Fintype I] in
lemma wick_sum_at (S : Finset I) {p : I} (hp : p ∈ S) (w : Wd I) :
    c.wick (textAt S w) =
      ∑ q ∈ S.erase p, c.w (p,w p) (q,w q) *
        c.wick (textAt ((S.erase p).erase q) w) := by
  have e := textAt_ins (S.erase p) (notMem_erase _ _) w
  rw [insert_erase hp] at e
  rw [e,Cov.wick_cons,textAt,each_map,each_fin]
  rfl
end
end OpenProblemsAttempt.KG

namespace OpenProblemsAttempt.KG
noncomputable section
open Finset
variable {I : Type} [DecidableEq I] [Fintype I] {c : Net I} {M : Col → I → I}

omit [Fintype I] in
lemma mixed_weight (h : Paired c M) (off : Diagonal c)
    (w : Wd I) (hw : ∀ i, w (M (w i) i) = w i) (S : Finset I)
    (stable : ∀ p ∈ S, M (w p) p ∈ S) : c.wick (textAt S w) ≠ 0 := by
  let f (x : I) := M (w x) x
  have inv (x : I) : f (f x) = x := by
    unfold f
    rw [hw]
    exact h.inv _ _
  have inj : Function.Injective f := Function.Involutive.injective inv
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases hs : S = ∅
    · subst S; simp [textAt]
    obtain ⟨p,hp⟩ := Finset.nonempty_iff_ne_empty.mpr hs
    have hq := h.hit (w p) p
    have hm : f p ∈ S.erase p := mem_erase.mpr ⟨hq.1,stable p hp⟩
    rw [wick_sum_at S hp w,Finset.sum_eq_single_of_mem (f p) hm]
    · apply mul_ne_zero
      · have e : w (f p) = w p := hw p
        rw [e]
        exact hq.2
      · apply ih
        · exact (Finset.erase_subset _ _).trans_ssubset (Finset.erase_ssubset hp)
        intro x hx
        obtain ⟨hxp,hxS⟩ := mem_erase.mp hx
        obtain ⟨hxp',hxS⟩ := mem_erase.mp hxS
        have ne : f x ≠ p := fun e => hxp ((inv x).symm.trans (congrArg f e))
        exact mem_erase.mpr ⟨fun e => hxp' (inj e),mem_erase.mpr ⟨ne,stable _ hxS⟩⟩
    · intro q hq ne
      rw [show c.w (p,w p) (q,w q) = 0 from
        Classical.byContradiction fun hx => ne (chosen_nonzero h off w p q (mem_erase.mp hq).1 hx),zero_mul]

theorem no_net (gt : 4 < Fintype.card I) (he : Even (Fintype.card I))
    (hc : Exact c) : False := by
  obtain ⟨M,h⟩ := matching hc he
  obtain ⟨w,⟨p,q,ne⟩,hw⟩ := mixedMatching gt M h.inv (fun k i => (h.hit k i).1)
  have z := (hc w).2 (fun eq => ne (eq p q))
  exact mixed_weight h (diagonal hc he) w hw univ (fun _ _ => mem_univ _) z
end
end OpenProblemsAttempt.KG

namespace OpenProblemsAttempt.KG
noncomputable section
variable {A : Type}

lemma each_plain (s : Multiset A) (g : A → ℂ) :
    each s (fun a _ => g a) = (s.map g).sum := by
  induction s using Multiset.induction with
  | empty => simp
  | cons a s ih => rw [each_cons,ih,Multiset.map_cons,Multiset.sum_cons]

lemma each_as_sum [DecidableEq A] (l : List A) (f : A → Multiset A → ℂ) :
    each (l : Multiset A) f = (l.map (fun x => f x (l.erase x))).sum := by
  let g (x : A) := f x ((l : Multiset A).erase x)
  have e : each (l : Multiset A) f = each (l : Multiset A) (fun a _ => g a) := by
    apply each_eq
    intro a t ht
    unfold g
    rw [← ht,Multiset.erase_cons_head]
  rw [e,each_plain]
  simp only [Multiset.map_coe,Multiset.sum_coe,g,Multiset.coe_erase]

lemma verts (n : ℕ) : vertices n = List.finRange n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [vertices,List.finRange_succ,ih]

lemma multiverts (n : ℕ) : (vertices n : Multiset (Fin n)) = Finset.univ.val := by
  have h : (⟨(List.finRange n : Multiset (Fin n)),List.nodup_finRange n⟩ : Finset (Fin n)) =
      Finset.univ := by
    ext i
    exact iff_of_true (List.mem_finRange i) (Finset.mem_univ i)
  rw [verts]
  exact congrArg Finset.val h

variable {N : ℕ}
lemma mono_rule (w : Wd (Fin N)) : allEqual w ↔ Mono w := by
  unfold allEqual allEqualList
  rw [verts]
  let R (i j : Fin N) := w i = w j
  let _ : Trans R R R := ⟨fun h k => Eq.trans h k⟩
  let _ : Std.Symm R := ⟨fun _ _ h => Eq.symm h⟩
  change List.IsChain R (List.finRange N) ↔ _
  constructor
  · intro h i j
    exact List.Pairwise.forall_of_forall (R := R) (fun _ _ => rfl)
      h.pairwise (List.mem_finRange i) (List.mem_finRange j)
  intro h
  exact (List.pairwise_lt_finRange N).imp (fun {i j} _ => h i j) |>.isChain

/-- Turn the ordered labels of the catalog into a symmetric edge table. -/
def fromWeights (W : WeightsN N 3 ℂ) : Net (Fin N) where
  w x y := if x.1 < y.1 then W (mkEdge x.1 y.1 x.2 y.2)
           else if y.1 < x.1 then W (mkEdge y.1 x.1 y.2 x.2) else 0
  symm := by
    intro x y
    split_ifs <;> first | rfl | omega

lemma pm_wick (W : WeightsN N 3 ℂ) (w : Wd (Fin N)) (n : ℕ) (l : List (Fin N))
    (len : l.length = n) (ord : l.Pairwise (· < ·)) :
    pmSumListAux W w n l = (fromWeights W).wick
      ((l : Multiset (Fin N)).map fun p => (p,w p)) := by
  induction n using Nat.strong_induction_on generalizing l with
  | h n ih =>
    cases l with
    | nil => subst n; simp [pmSumListAux]
    | cons p l =>
      cases l with
      | nil =>
        subst n
        simp only [List.length_cons,List.length_nil,pmSumListAux]
        exact ((fromWeights W).wick_odd _ (by simp)).symm
      | cons q r =>
        let s := q :: r
        have e (i : Fin N) (hi : i ∈ s) :
            W (mkEdge p i (w p) (w i)) * pmSumListAux W w r.length (s.erase i) =
              (fromWeights W).w (p,w p) (i,w i) *
                (fromWeights W).wick
                  (((s.erase i : List (Fin N)) : Multiset (Fin N)).map fun v => (v,w v)) := by
          have hl := List.pairwise_cons.mp ord
          have hpi := hl.1 i hi
          have er := List.Pairwise.erase i hl.2
          have en : (s.erase i).length = r.length := by rw [List.length_erase_of_mem hi]; simp [s]
          rw [ih r.length (by simp at len; omega) _ en er]
          simp [fromWeights,hpi]
        subst n
        rw [List.length_cons,List.length_cons,pmSumListAux,
          show (↑(p :: q :: r) : Multiset (Fin N)) = p ::ₘ (↑(q :: r) : Multiset (Fin N)) by rfl,
          Multiset.map_cons,Cov.wick_cons,each_map,each_as_sum]
        exact congrArg List.sum (List.map_congr_left e)
        simp

lemma exact_weights (W : WeightsN N 3 ℂ) (h : EqSystemN N 3 W) : Exact (fromWeights W) := by
  intro w
  have t := h w
  unfold pmSumN pmSumList at t
  rw [pm_wick W w _ _ rfl (by rw [verts];exact List.pairwise_lt_finRange _),
    multiverts] at t
  change (fromWeights W).wick (textAt _ w) = _ at t
  constructor
  · exact fun hw => t.trans (if_pos ((mono_rule _).mpr hw))
  · exact fun hw => t.trans (if_neg (mt (mono_rule _).mp hw))

theorem forbid (N D : ℕ) (hN : N ≥ 6) (he : Even N) (hD : 3 ≤ D) :
    ¬ ∃ W : WeightsN N D ℂ, EqSystemN N D W := by
  rintro ⟨W,hW⟩
  have core := exact_weights _ (hW.map (RingHom.id ℂ) (Fin.castLE_injective hD))
  exact no_net (by rw [Fintype.card_fin];omega) (by rwa [Fintype.card_fin]) core

theorem forbidR (N D : ℕ) (hN : N ≥ 6) (he : Even N) (hD : 3 ≤ D) :
    ¬ ∃ W : WeightsN N D ℝ, EqSystemN N D W := by
  rintro ⟨W,hW⟩
  exact forbid N D hN he hD ⟨_,hW.map Complex.ofRealHom Function.injective_id⟩

end
end OpenProblemsAttempt.KG


namespace OpenProblemsAttempt
theorem solution :
    ¬ ∃ W : WeightsN 10 3 ℝ, EqSystemN 10 3 W :=
  KG.forbidR 10 3 (by decide) ⟨5,by decide⟩ (by decide)
end OpenProblemsAttempt
