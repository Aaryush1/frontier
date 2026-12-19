import Sides
/-!  The Krenn–Gu equation system. -/
open MonochromaticQuantumGraph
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

