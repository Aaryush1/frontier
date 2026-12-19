import Core
/-!  The Krenn–Gu equation system. -/
open MonochromaticQuantumGraph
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

