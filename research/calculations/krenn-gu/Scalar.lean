import Vanish
/-!  The Krenn–Gu equation system. -/
open MonochromaticQuantumGraph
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

