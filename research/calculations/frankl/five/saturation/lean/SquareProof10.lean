import SquarePanel

/-! # Rooted certificates checked by kernel reduction -/
namespace FranklSquare.RootNum
set_option maxRecDepth 16000
set_option maxHeartbeats 16000000
set_option exponentiation.threshold 1000000

def plan22 (key : ℕ) : ℕ :=
  (if key < 2172 then (if key < 1404 then (if key = 764 then 0x1f else 0) else (if key = 1404 then 0x1f else 0)) else (if key < 2812 then (if key = 2172 then 0x17000036000e540033d00095f else 0) else (if key < 3452 then (if key = 2812 then 0x1f else 0) else (if key = 3452 then 0x1f else 0))))
theorem check22 : Tile.verify ⟨⟨5,2,2⟩,28,0,1521664⟩ plan22 = true := by decide +kernel
#print axioms check22

def plan23 (_key : ℕ) : ℕ :=
  0
theorem check23 : Tile.verify ⟨⟨4,1,1⟩,14,1,405504⟩ plan23 = true := by decide +kernel
#print axioms check23

def plan24 (key : ℕ) : ℕ :=
  (if key < 2812 then (if key = 1788 then 0x1f else 0) else (if key < 3324 then (if key = 2812 then 0x1f else 0) else (if key = 3324 then 0x1f else 0)))
theorem check24 : Tile.verify ⟨⟨5,1,1⟩,0,1,12988416⟩ plan24 = true := by decide +kernel
#print axioms check24

def plan25 (key : ℕ) : ℕ :=
  (if key < 2300 then (if key = 1276 then 0x1f else 0) else (if key < 3324 then (if key = 2300 then 0x1f else 0) else (if key = 3324 then 0x1f else 0)))
theorem check25 : Tile.verify ⟨⟨5,1,1⟩,4,1,16220320⟩ plan25 = true := by decide +kernel
#print axioms check25

def plan26 (key : ℕ) : ℕ :=
  (if key < 1532 then (if key < 1020 then (if key = 764 then 0x4100000df else 0) else (if key < 1276 then (if key = 1020 then 0x20 else 0) else (if key = 1276 then 0x4100000df else 0))) else (if key < 2812 then (if key < 1788 then (if key = 1532 then 0x20 else 0) else (if key = 1788 then 0x4100000df else 0)) else (if key < 3324 then (if key = 2812 then 0x20 else 0) else (if key = 3324 then 0x20 else 0))))
theorem check26 : Tile.verify ⟨⟨5,1,1⟩,12,1,574464⟩ plan26 = true := by decide +kernel
#print axioms check26

def plan27 (key : ℕ) : ℕ :=
  (if key < 2300 then (if key < 1276 then (if key = 764 then 0x20 else 0) else (if key < 1788 then (if key = 1276 then 0x20 else 0) else (if key = 1788 then 0x20 else 0))) else (if key < 3324 then (if key < 2812 then (if key = 2300 then 0x20 else 0) else (if key = 2812 then 0x20 else 0)) else (if key < 3836 then (if key = 3324 then 0x20 else 0) else (if key = 3836 then 0x20 else 0))))
theorem check27 : Tile.verify ⟨⟨5,1,1⟩,28,1,11906048⟩ plan27 = true := by decide +kernel
#print axioms check27

def plan28 (key : ℕ) : ℕ :=
  (if key < 2812 then (if key = 1788 then 0x1f else 0) else (if key < 3324 then (if key = 2812 then 0x1f else 0) else (if key = 3324 then 0x1f else 0)))
theorem check28 : Tile.verify ⟨⟨5,1,1⟩,2,1,12988416⟩ plan28 = true := by decide +kernel
#print axioms check28

def plan29 (key : ℕ) : ℕ :=
  (if key < 2300 then (if key < 1532 then (if key = 1276 then 0x1f else 0) else (if key = 1532 then 0x20 else 0)) else (if key < 2556 then (if key = 2300 then 0x1f else 0) else (if key < 3324 then (if key = 2556 then 0x20 else 0) else (if key = 3324 then 0x1f else 0))))
theorem check29 : Tile.verify ⟨⟨5,1,1⟩,6,1,15139008⟩ plan29 = true := by decide +kernel
#print axioms check29

def plan30 (key : ℕ) : ℕ :=
  (if key < 1532 then (if key < 1020 then (if key = 764 then 0x1f else 0) else (if key < 1276 then (if key = 1020 then 0x20 else 0) else (if key = 1276 then 0x1f else 0))) else (if key < 2812 then (if key < 1788 then (if key = 1532 then 0x20 else 0) else (if key = 1788 then 0x100000df else 0)) else (if key < 3324 then (if key = 2812 then 0x20 else 0) else (if key = 3324 then 0x20 else 0))))
theorem check30 : Tile.verify ⟨⟨5,1,1⟩,14,1,7779328⟩ plan30 = true := by decide +kernel
#print axioms check30

def plan31 (key : ℕ) : ℕ :=
  (if key < 2300 then (if key < 1276 then (if key < 1020 then (if key = 764 then 0x1f else 0) else (if key = 1020 then 0x20 else 0)) else (if key < 1532 then (if key = 1276 then 0x1f else 0) else (if key < 1788 then (if key = 1532 then 0x20 else 0) else (if key = 1788 then 0x100000df else 0)))) else (if key < 2812 then (if key < 2556 then (if key = 2300 then 0x1f else 0) else (if key = 2556 then 0x20 else 0)) else (if key < 3324 then (if key = 2812 then 0x100000df else 0) else (if key < 3836 then (if key = 3324 then 0x100000df else 0) else (if key = 3836 then 0x20 else 0)))))
theorem check31 : Tile.verify ⟨⟨5,1,1⟩,30,1,11906048⟩ plan31 = true := by decide +kernel
#print axioms check31

def plan32 (key : ℕ) : ℕ :=
  (if key = 3324 then 0x1f else 0)
theorem check32 : Tile.verify ⟨⟨5,2,1⟩,28,1,7581696⟩ plan32 = true := by decide +kernel
#print axioms check32

def plan33 (key : ℕ) : ℕ :=
  (if key = 3452 then 0x1f else 0)
theorem check33 : Tile.verify ⟨⟨5,2,1⟩,28,2,7581696⟩ plan33 = true := by decide +kernel
#print axioms check33

def plan34 (key : ℕ) : ℕ :=
  (if key < 2812 then (if key = 764 then 0x1f else 0) else (if key = 2812 then 0x1f else 0))
theorem check34 : Tile.verify ⟨⟨5,2,2⟩,28,1,407552⟩ plan34 = true := by decide +kernel
#print axioms check34

def plan35 (key : ℕ) : ℕ :=
  (if key < 3452 then (if key = 1404 then 0x1f else 0) else (if key = 3452 then 0x1f else 0))
theorem check35 : Tile.verify ⟨⟨5,2,2⟩,28,2,471040⟩ plan35 = true := by decide +kernel
#print axioms check35
end FranklSquare.RootNum
