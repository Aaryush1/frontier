import FormalConjectures.Paper.MonochromaticQuantumGraph
/-!  The Krenn–Gu equation system. -/
open MonochromaticQuantumGraph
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

