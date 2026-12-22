import SquarePanel

/-! # Rooted certificates checked by kernel reduction -/
namespace FranklSquare.RootNum
set_option maxRecDepth 16000
set_option maxHeartbeats 16000000
set_option exponentiation.threshold 1000000

def plan19 (key : ℕ) : ℕ :=
  (if key < 1660 then (if key < 1020 then (if key < 636 then (if key = 508 then 0x6e0800006d80047f else 0) else (if key < 764 then (if key = 636 then 0xfe8000af00072ff500001e000e7000333f380002bc0021b8010df else 0) else (if key = 764 then 0x20 else 0))) else (if key < 1276 then (if key < 1148 then (if key = 1020 then 0x100000df else 0) else (if key = 1148 then 0xfe8000af000737f900001e000e7000335f380002bc0021d8010df else 0)) else (if key < 1532 then (if key = 1276 then 0x20 else 0) else (if key = 1532 then 0x100000df else 0)))) else (if key < 2556 then (if key < 1788 then (if key = 1660 then 0x410400003740023780081f else 0) else (if key < 2172 then (if key = 1788 then 0x20 else 0) else (if key = 2172 then 0x5c0005df00005bf380002dc0021d800a9f else 0))) else (if key < 3196 then (if key < 2684 then (if key = 2556 then 0x100000df else 0) else (if key = 2684 then 0x100000df else 0)) else (if key < 3708 then (if key = 3196 then 0x100000df else 0) else (if key = 3708 then 0x20 else 0)))))
theorem check19 : Tile.verify ⟨⟨5,1,1⟩,14,0,10756736⟩ plan19 = true := by decide +kernel
#print axioms check19

def plan20 (key : ℕ) : ℕ :=
  (if key < 2172 then (if key < 1148 then (if key < 636 then (if key = 508 then 0x6e0800006d80047f else 0) else (if key < 1020 then (if key = 636 then 0x1fd00015e000e5ffc0004bf800097ff00012e000ff0005138010ff else 0) else (if key = 1020 then 0x100000df else 0))) else (if key < 1660 then (if key < 1532 then (if key = 1148 then 0x1fd00015e000e6ffc0004df80009bff000136000ff0005158010ff else 0) else (if key = 1532 then 0x100000df else 0)) else (if key < 1788 then (if key = 1660 then 0x10410400003740023780081f else 0) else (if key = 1788 then 0x20 else 0)))) else (if key < 2812 then (if key < 2556 then (if key = 2172 then 0x5fa0002dc001cddee0002eee0002eef70001760010f00054980119f else 0) else (if key < 2684 then (if key = 2556 then 0x100000df else 0) else (if key = 2684 then 0x10410400003740023b80081f else 0))) else (if key < 3324 then (if key < 3196 then (if key = 2812 then 0x20 else 0) else (if key = 3196 then 0x10410400003740023d80081f else 0)) else (if key < 3708 then (if key = 3324 then 0x20 else 0) else (if key = 3708 then 0x100000df else 0)))))
theorem check20 : Tile.verify ⟨⟨5,1,1⟩,30,0,6494752⟩ plan20 = true := by decide +kernel
#print axioms check20

def plan21 (key : ℕ) : ℕ :=
  (if key < 2172 then (if key < 1148 then (if key = 1020 then 0x1f else 0) else (if key = 1148 then 0x680005780039f else 0)) else (if key < 3196 then (if key = 2172 then 0x680005b80039f else 0) else (if key = 3196 then 0x640005d00039f else 0)))
theorem check21 : Tile.verify ⟨⟨5,2,1⟩,28,0,5431296⟩ plan21 = true := by decide +kernel
#print axioms check21
end FranklSquare.RootNum
