import RepeatedTiles
import OrdinaryReading

/-!
# Decoding tiles on the ordinary clock

A tile can begin at a shortcut input or at a forced even step. These
two initial states give at most two shortcut tiles for each original tile.
-/

namespace CollatzAlphabet
open Finset CollatzVisits
open CollatzPieces (tick tick_succ)
open scoped Classical

variable {x a b t r : ℕ} {V : Finset (List Bool)} {s : Bool} {u : List Bool}

def readTile : Bool → List Bool → List Bool
  | _, [] => []
  | true, _::u => readTile false u
  | false, b::u => b :: readTile (!b) u

lemma readTile_length (s : Bool) (u : List Bool) : (readTile s u).length ≤ u.length := by
  induction u generalizing s with
  | nil => simp [readTile]
  | cons b u ih =>
    cases s with
    | false => exact Nat.succ_le_succ (ih (!b))
    | true => exact (ih false).trans (Nat.le_succ _)

lemma Reads.cons {y : ℕ → Bool} {b : Bool} (h : y a = b) (hu : Reads y (a+1) u) :
    Reads y a (b::u) := by
  rintro ⟨i,hi⟩
  cases i with
  | zero => exact h
  | succ i =>
    have he := hu ⟨i,Nat.lt_of_succ_lt_succ hi⟩
    rw [add_assoc,add_comm 1] at he
    exact he

lemma Reads.decode (h : Reads (ordinaryBits x) a u) (hs : tick x t = a+s.toNat) :
    Reads (bits x) t (readTile s u) ∧
      ∃ s' : Bool, tick x (t + (readTile s u).length) = a+u.length+s'.toNat := by
  induction u generalizing t a s with
  | nil =>
    rw [readTile]
    exact ⟨fun i ↦ Fin.elim0 i, s, hs⟩
  | cons b u ih =>
    have hu : Reads (ordinaryBits x) (a+1) u := Reads.right (u:=[b]) h
    cases s with
    | true =>
      have hr := ih (t:=t) (s:=false) hu (by simpa using hs)
      rw [readTile,List.length_cons,show a+(u.length+1) = a+1+u.length by omega]
      exact hr
    | false =>
      have ht : tick x t = a := by simpa using hs
      have he : bits x t = b := by
        rw [←ordinary_tick,ht]
        exact h ⟨0,by simp⟩
      have hstep : tick x (t+1) = a+1+(!b).toNat := by
        rw [tick_succ,ht,←he,bits]
        by_cases hh : Even (T^[t] x) <;> simp [hh]
      obtain ⟨hu',e,he'⟩ := ih hu hstep
      rw [readTile,List.length_cons,List.length_cons]
      refine ⟨Reads.cons he hu',e,?_⟩
      rw [show t+((readTile (!b) u).length+1) = t+1+(readTile (!b) u).length by omega,
        he',show a+(u.length+1) = a+1+u.length by omega]

def readTiles (V : Finset (List Bool)) : Finset (List Bool) :=
  V.image (readTile false) ∪ V.image (readTile true)

lemma readTile_mem (hu : u ∈ V) (s : Bool) : readTile s u ∈ readTiles V := by
  cases s
  · exact mem_union_left _ (mem_image_of_mem _ hu)
  exact mem_union_right _ (mem_image_of_mem _ hu)

lemma Tiled.decode (h : Tiled (ordinaryBits x) V a b r) (hs : tick x t = a+s.toNat) :
    ∃ j : ℕ, ∃ s' : Bool, Tiled (bits x) (readTiles V) t j r ∧
      tick x (t+j) = a+b+s'.toNat := by
  induction h generalizing s t with
  | nil => exact ⟨0,s,.nil,hs⟩
  | @cons a b r u hu h _ ih =>
    obtain ⟨he,s',hs'⟩ := h.decode hs
    obtain ⟨j,s'',hj,ht⟩ := ih hs'
    refine ⟨(readTile s u).length+j,s'',.cons (readTile_mem hu s) he hj,?_⟩
    rwa [←add_assoc,←add_assoc a u.length b]

end CollatzAlphabet
