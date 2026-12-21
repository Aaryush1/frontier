import Trim

/-!
# Exact cancellation of all transfers from minimal residuals
-/
open Finset UnionClosed FranklGraph FranklLinear FranklResidual FranklWeights FranklOverlap
open scoped Classical
namespace FranklTwin
noncomputable section

variable {n : Type*} [DecidableEq n] {A G H : Finset (Finset n)}
variable {K U Y s t u v w x y z : Finset n} {a b c d i j : n}

def incoming (G H : Finset (Finset n)) (u s : Finset n) :=
  H.filter fun z ↦ Clean G z s ∧ Parent s z u

def outgoing (G H : Finset (Finset n)) (u s : Finset n) :=
  H.filter fun z ↦ Clean G u s ∧ Parent s u z

def net (G H : Finset (Finset n)) (u s : Finset n) : ℤ :=
  (#(incoming G H u s):ℤ) - #(outgoing G H u s)

def value (A G : Finset (Finset n)) (u : Finset n) : ℤ :=
  ∑ s ∈ A, net G G u s

lemma net_zero (G : Finset (Finset n)) (s : Finset n) :
    ∑ u ∈ G, net G G u s = 0 := by
  simp only [net,sum_sub_distrib,←Nat.cast_sum,sub_eq_zero]
  congr 1
  exact swap_card G G (fun u z ↦ Clean G z s ∧ Parent s z u)

lemma total_zero (A G : Finset (Finset n)) : ∑ u ∈ G, value A G u = 0 := by
  unfold value
  rw [sum_comm]
  exact sum_eq_zero fun _ _ ↦ net_zero _ _

lemma net_empty (G : Finset (Finset n)) (s : Finset n) : net G G ∅ s = 0 := by
  simp [net,incoming,outgoing,Parent]

lemma ordinary_pos (rank : RankThree G) (gen : Generates A G) (uc : IsUnionClosed A)
    (rare : Rare A) (hu : u ∈ G) {W : Weights n} {r : ℕ} (p : Plan G u W r) :
    0 < value A G u := by
  have q := p.loss gen rank uc rare hu
  have hc (s : Finset n) : #(outgoing G G u s) = credit G u s := by
    by_cases h : Clean G u s <;> simp [credit,outgoing,h]
  have hd : (∑ s ∈ A, debt G u s) ≤ ∑ s ∈ A, #(incoming G G u s) := by
    apply sum_le_sum
    intro s _
    rw [debt]
    split
    · omega
    next h =>
      obtain ⟨x,hx,hp⟩ := clean_below h
      exact card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,hp⟩⟩
  simp only [value,net,hc,sum_sub_distrib,←Nat.cast_sum]
  omega

def rest (G : Finset (Finset n)) (u v : Finset n) := (G.erase u).erase v

lemma rest_iff : z ∈ rest G u v ↔ z ∈ G ∧ z ≠ u ∧ z ≠ v := by
  simp [rest];tauto

lemma swap_rest (G : Finset (Finset n)) (u v : Finset n) : rest G u v = rest G v u := by
  ext
  rw [rest_iff,rest_iff];tauto

def transfer (G : Finset (Finset n)) (u v s : Finset n) : ℤ :=
  if Clean G u s ∧ Parent s u v then 1 else 0

lemma add_generator (hz : z ∉ H) :
    net G (insert z H) u s = net G H u s + transfer G z u s - transfer G u z s := by
  simp only [net,transfer,incoming,outgoing,filter_insert]
  have h (p : Finset n → Prop) [DecidablePred p] : z ∉ H.filter p :=
    fun e ↦ hz (mem_filter.mp e).1
  split_ifs <;> (try rw [card_insert_of_notMem (h _)]) <;>
    try rw [card_insert_of_notMem (h _)]
  all_goals omega

lemma external (hu : u ∈ G) (hv : v ∈ G) (ne : u ≠ v) (s : Finset n) :
    net G G u s + net G G v s =
      net G (rest G u v) u s + net G (rest G u v) v s := by
  have h : G = insert u (insert v (rest G u v)) := by
    unfold rest
    rw [insert_erase (mem_erase.mpr ⟨ne.symm,hv⟩),insert_erase hu]
  have h1 : u ∉ insert v (rest G u v) := by simp [ne,rest_iff]
  have h2 : v ∉ rest G u v := by simp [rest_iff]
  have f (w : Finset n) : net G G w s =
      net G (rest G u v) w s + transfer G v w s - transfer G w v s +
        transfer G u w s - transfer G w u s := by
    rw [←add_generator h2,←add_generator h1,←h]
  rw [f u,f v]
  ring

end
end FranklTwin

#print axioms FranklTwin.total_zero
#print axioms FranklTwin.external
