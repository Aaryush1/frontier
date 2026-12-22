import SquarePanel

/-! # Rooted certificates checked by kernel reduction -/
namespace FranklSquare.RootNum
set_option maxRecDepth 16000
set_option maxHeartbeats 16000000
set_option exponentiation.threshold 1000000

def plan13 (key : ℕ) : ℕ :=
  (if key < 1660 then (if key < 1020 then (if key < 636 then (if key = 508 then 0x1f else 0) else (if key = 636 then 0x3fa0002bc001cbff800097a8000a700001e00005c004ae00101f else 0)) else (if key < 1148 then (if key = 1020 then 0x1f else 0) else (if key < 1532 then (if key = 1148 then 0x3fa0002bc001cdff80009bc8000ab00001e00006c004ae00101f else 0) else (if key = 1532 then 0x1f else 0)))) else (if key < 2684 then (if key < 2172 then (if key = 1660 then 0x1f else 0) else (if key < 2556 then (if key = 2172 then 0x17e8000b70007377b8000bbc8000b300002e00006c004ae00105f else 0) else (if key = 2556 then 0x1f else 0))) else (if key < 3196 then (if key = 2684 then 0x1f else 0) else (if key < 3708 then (if key = 3196 then 0x1f else 0) else (if key = 3708 then 0x1f else 0)))))
theorem check13 : Tile.verify ⟨⟨5,1,1⟩,0,0,9741888⟩ plan13 = true := by decide +kernel
#print axioms check13

def plan14 (key : ℕ) : ℕ :=
  (if key < 1660 then (if key < 764 then (if key < 604 then (if key < 572 then (if key = 508 then 0x1f else 0) else (if key = 572 then 0x20 else 0)) else (if key < 636 then (if key = 604 then 0x20 else 0) else (if key = 636 then 0x2082000019e0011de080000078003b78000063800aff else 0))) else (if key < 1148 then (if key < 1020 then (if key = 764 then 0x20 else 0) else (if key = 1020 then 0x100000df else 0)) else (if key < 1532 then (if key = 1148 then 0x360002bff80002bc001cd8006ff else 0) else (if key = 1532 then 0x1f else 0)))) else (if key < 2684 then (if key < 2172 then (if key < 1788 then (if key = 1660 then 0x100000df else 0) else (if key = 1788 then 0x20 else 0)) else (if key < 2556 then (if key = 2172 then 0x6c0005bdf80002dc001cd80071f else 0) else (if key = 2556 then 0x1f else 0))) else (if key < 3196 then (if key < 2812 then (if key = 2684 then 0x100000df else 0) else (if key = 2812 then 0x20 else 0)) else (if key < 3708 then (if key = 3196 then 0x1f else 0) else (if key = 3708 then 0x100000df else 0)))))
theorem check14 : Tile.verify ⟨⟨5,1,1⟩,4,0,8661568⟩ plan14 = true := by decide +kernel
#print axioms check14

def plan15 (key : ℕ) : ℕ :=
  (if key < 1276 then (if key < 764 then (if key < 572 then (if key = 508 then 0x1f else 0) else (if key < 636 then (if key = 572 then 0x20 else 0) else (if key = 636 then 0x820800006b80046f82000018f04000035c00237800bbf else 0))) else (if key < 1084 then (if key < 1020 then (if key = 764 then 0x20 else 0) else (if key = 1020 then 0x100000df else 0)) else (if key < 1148 then (if key = 1084 then 0x20 else 0) else (if key = 1148 then 0x820800006d80046f82000019704000036c00237800bbf else 0)))) else (if key < 2172 then (if key < 1660 then (if key < 1532 then (if key = 1276 then 0x20 else 0) else (if key = 1532 then 0x100000df else 0)) else (if key < 1788 then (if key = 1660 then 0x4100000df else 0) else (if key = 1788 then 0x20 else 0))) else (if key < 3196 then (if key < 2684 then (if key = 2172 then 0xd8000bf else 0) else (if key = 2684 then 0x20 else 0)) else (if key < 3708 then (if key = 3196 then 0x20 else 0) else (if key = 3708 then 0x20 else 0)))))
theorem check15 : Tile.verify ⟨⟨5,1,1⟩,12,0,4499008⟩ plan15 = true := by decide +kernel
#print axioms check15
end FranklSquare.RootNum
