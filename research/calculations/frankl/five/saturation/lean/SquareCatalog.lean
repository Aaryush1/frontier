import SquareChoices

/-! # Coverage of all sorted short flags and private flags -/

namespace FranklSquare
open FranklFive.M
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

inductive Listed : Tile → Prop
  | tile0 : Listed ⟨⟨3,0,0⟩,7,0,17969⟩
  | tile1 : Listed ⟨⟨4,0,0⟩,0,0,439725⟩
  | tile2 : Listed ⟨⟨4,0,0⟩,1,0,372078⟩
  | tile3 : Listed ⟨⟨4,0,0⟩,3,0,338349⟩
  | tile4 : Listed ⟨⟨4,0,0⟩,7,0,307596⟩
  | tile5 : Listed ⟨⟨4,0,0⟩,15,0,304425⟩
  | tile6 : Listed ⟨⟨4,1,1⟩,14,0,270912⟩
  | tile7 : Listed ⟨⟨5,0,0⟩,0,0,9741609⟩
  | tile8 : Listed ⟨⟨5,0,0⟩,1,0,8659212⟩
  | tile9 : Listed ⟨⟨5,0,0⟩,3,0,8659274⟩
  | tile10 : Listed ⟨⟨5,0,0⟩,7,0,9741609⟩
  | tile11 : Listed ⟨⟨5,0,0⟩,15,0,10790185⟩
  | tile12 : Listed ⟨⟨5,0,0⟩,31,0,8659208⟩
  | tile13 : Listed ⟨⟨5,1,1⟩,0,0,9741888⟩
  | tile14 : Listed ⟨⟨5,1,1⟩,4,0,8661568⟩
  | tile15 : Listed ⟨⟨5,1,1⟩,12,0,4499008⟩
  | tile16 : Listed ⟨⟨5,1,1⟩,28,0,8659328⟩
  | tile17 : Listed ⟨⟨5,1,1⟩,2,0,9741888⟩
  | tile18 : Listed ⟨⟨5,1,1⟩,6,0,8661568⟩
  | tile19 : Listed ⟨⟨5,1,1⟩,14,0,10756736⟩
  | tile20 : Listed ⟨⟨5,1,1⟩,30,0,6494752⟩
  | tile21 : Listed ⟨⟨5,2,1⟩,28,0,5431296⟩
  | tile22 : Listed ⟨⟨5,2,2⟩,28,0,1521664⟩
  | tile23 : Listed ⟨⟨4,1,1⟩,14,1,405504⟩
  | tile24 : Listed ⟨⟨5,1,1⟩,0,1,12988416⟩
  | tile25 : Listed ⟨⟨5,1,1⟩,4,1,16220320⟩
  | tile26 : Listed ⟨⟨5,1,1⟩,12,1,574464⟩
  | tile27 : Listed ⟨⟨5,1,1⟩,28,1,11906048⟩
  | tile28 : Listed ⟨⟨5,1,1⟩,2,1,12988416⟩
  | tile29 : Listed ⟨⟨5,1,1⟩,6,1,15139008⟩
  | tile30 : Listed ⟨⟨5,1,1⟩,14,1,7779328⟩
  | tile31 : Listed ⟨⟨5,1,1⟩,30,1,11906048⟩
  | tile32 : Listed ⟨⟨5,2,1⟩,28,1,7581696⟩
  | tile33 : Listed ⟨⟨5,2,1⟩,28,2,7581696⟩
  | tile34 : Listed ⟨⟨5,2,2⟩,28,1,407552⟩
  | tile35 : Listed ⟨⟨5,2,2⟩,28,2,471040⟩

theorem cover300 : ∀ (b : Fin 8) (a : Fin 1), flags ⟨3,0,0⟩ b.val = true →
      (b.val = 7 ∧ a.val = 0) := by decide +kernel

theorem cover400 : ∀ (b : Fin 16) (a : Fin 1), flags ⟨4,0,0⟩ b.val = true →
      (b.val = 0 ∧ a.val = 0) ∨
      (b.val = 1 ∧ a.val = 0) ∨
      (b.val = 3 ∧ a.val = 0) ∨
      (b.val = 7 ∧ a.val = 0) ∨
      (b.val = 15 ∧ a.val = 0) := by decide +kernel

theorem cover500 : ∀ (b : Fin 32) (a : Fin 1), flags ⟨5,0,0⟩ b.val = true →
      (b.val = 0 ∧ a.val = 0) ∨
      (b.val = 1 ∧ a.val = 0) ∨
      (b.val = 3 ∧ a.val = 0) ∨
      (b.val = 7 ∧ a.val = 0) ∨
      (b.val = 15 ∧ a.val = 0) ∨
      (b.val = 31 ∧ a.val = 0) := by decide +kernel

theorem cover411 : ∀ (b : Fin 16) (a : Fin 2), flags ⟨4,1,1⟩ b.val = true →
      (b.val = 14 ∧ a.val = 0) ∨
      (b.val = 14 ∧ a.val = 1) := by decide +kernel

theorem cover511 : ∀ (b : Fin 32) (a : Fin 2), flags ⟨5,1,1⟩ b.val = true →
      (b.val = 0 ∧ a.val = 0) ∨
      (b.val = 4 ∧ a.val = 0) ∨
      (b.val = 12 ∧ a.val = 0) ∨
      (b.val = 28 ∧ a.val = 0) ∨
      (b.val = 2 ∧ a.val = 0) ∨
      (b.val = 6 ∧ a.val = 0) ∨
      (b.val = 14 ∧ a.val = 0) ∨
      (b.val = 30 ∧ a.val = 0) ∨
      (b.val = 0 ∧ a.val = 1) ∨
      (b.val = 4 ∧ a.val = 1) ∨
      (b.val = 12 ∧ a.val = 1) ∨
      (b.val = 28 ∧ a.val = 1) ∨
      (b.val = 2 ∧ a.val = 1) ∨
      (b.val = 6 ∧ a.val = 1) ∨
      (b.val = 14 ∧ a.val = 1) ∨
      (b.val = 30 ∧ a.val = 1) := by decide +kernel

theorem cover521 : ∀ (b : Fin 32) (a : Fin 3), flags ⟨5,2,1⟩ b.val = true →
      (b.val = 28 ∧ a.val = 0) ∨
      (b.val = 28 ∧ a.val = 1) ∨
      (b.val = 28 ∧ a.val = 2) := by decide +kernel

theorem cover522 : ∀ (b : Fin 32) (a : Fin 3), flags ⟨5,2,2⟩ b.val = true →
      (b.val = 28 ∧ a.val = 0) ∨
      (b.val = 28 ∧ a.val = 1) ∨
      (b.val = 28 ∧ a.val = 2) := by decide +kernel

theorem covers (s : Shape) (b a : ℕ) (tested : s.tested)
    (hb : b < bit s.d) (ha : a ≤ s.k) (hf : flags s b = true) :
    ∃ u, Listed ⟨s,b,a,u⟩ := by
  rcases tested with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have h := cover300 ⟨b,hb⟩ ⟨a,Nat.lt_succ_of_le ha⟩ hf
    change (b = 7 ∧ a = 0) at h
    rcases h with ⟨rfl,rfl⟩
    · exact ⟨_,Listed.tile0⟩
  · have h := cover400 ⟨b,hb⟩ ⟨a,Nat.lt_succ_of_le ha⟩ hf
    change (b = 0 ∧ a = 0) ∨
      (b = 1 ∧ a = 0) ∨
      (b = 3 ∧ a = 0) ∨
      (b = 7 ∧ a = 0) ∨
      (b = 15 ∧ a = 0) at h
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨_,Listed.tile1⟩
    · exact ⟨_,Listed.tile2⟩
    · exact ⟨_,Listed.tile3⟩
    · exact ⟨_,Listed.tile4⟩
    · exact ⟨_,Listed.tile5⟩
  · have h := cover500 ⟨b,hb⟩ ⟨a,Nat.lt_succ_of_le ha⟩ hf
    change (b = 0 ∧ a = 0) ∨
      (b = 1 ∧ a = 0) ∨
      (b = 3 ∧ a = 0) ∨
      (b = 7 ∧ a = 0) ∨
      (b = 15 ∧ a = 0) ∨
      (b = 31 ∧ a = 0) at h
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨_,Listed.tile7⟩
    · exact ⟨_,Listed.tile8⟩
    · exact ⟨_,Listed.tile9⟩
    · exact ⟨_,Listed.tile10⟩
    · exact ⟨_,Listed.tile11⟩
    · exact ⟨_,Listed.tile12⟩
  · have h := cover411 ⟨b,hb⟩ ⟨a,Nat.lt_succ_of_le ha⟩ hf
    change (b = 14 ∧ a = 0) ∨
      (b = 14 ∧ a = 1) at h
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨_,Listed.tile6⟩
    · exact ⟨_,Listed.tile23⟩
  · have h := cover511 ⟨b,hb⟩ ⟨a,Nat.lt_succ_of_le ha⟩ hf
    change (b = 0 ∧ a = 0) ∨
      (b = 4 ∧ a = 0) ∨
      (b = 12 ∧ a = 0) ∨
      (b = 28 ∧ a = 0) ∨
      (b = 2 ∧ a = 0) ∨
      (b = 6 ∧ a = 0) ∨
      (b = 14 ∧ a = 0) ∨
      (b = 30 ∧ a = 0) ∨
      (b = 0 ∧ a = 1) ∨
      (b = 4 ∧ a = 1) ∨
      (b = 12 ∧ a = 1) ∨
      (b = 28 ∧ a = 1) ∨
      (b = 2 ∧ a = 1) ∨
      (b = 6 ∧ a = 1) ∨
      (b = 14 ∧ a = 1) ∨
      (b = 30 ∧ a = 1) at h
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨_,Listed.tile13⟩
    · exact ⟨_,Listed.tile14⟩
    · exact ⟨_,Listed.tile15⟩
    · exact ⟨_,Listed.tile16⟩
    · exact ⟨_,Listed.tile17⟩
    · exact ⟨_,Listed.tile18⟩
    · exact ⟨_,Listed.tile19⟩
    · exact ⟨_,Listed.tile20⟩
    · exact ⟨_,Listed.tile24⟩
    · exact ⟨_,Listed.tile25⟩
    · exact ⟨_,Listed.tile26⟩
    · exact ⟨_,Listed.tile27⟩
    · exact ⟨_,Listed.tile28⟩
    · exact ⟨_,Listed.tile29⟩
    · exact ⟨_,Listed.tile30⟩
    · exact ⟨_,Listed.tile31⟩
  · have h := cover521 ⟨b,hb⟩ ⟨a,Nat.lt_succ_of_le ha⟩ hf
    change (b = 28 ∧ a = 0) ∨
      (b = 28 ∧ a = 1) ∨
      (b = 28 ∧ a = 2) at h
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨_,Listed.tile21⟩
    · exact ⟨_,Listed.tile32⟩
    · exact ⟨_,Listed.tile33⟩
  · have h := cover522 ⟨b,hb⟩ ⟨a,Nat.lt_succ_of_le ha⟩ hf
    change (b = 28 ∧ a = 0) ∨
      (b = 28 ∧ a = 1) ∨
      (b = 28 ∧ a = 2) at h
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨_,Listed.tile22⟩
    · exact ⟨_,Listed.tile34⟩
    · exact ⟨_,Listed.tile35⟩

end FranklSquare
#print axioms FranklSquare.covers
