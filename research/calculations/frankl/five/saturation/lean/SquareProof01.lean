import SquarePanel

/-! # Rooted certificates checked by kernel reduction -/
namespace FranklSquare.RootNum
set_option maxRecDepth 16000
set_option maxHeartbeats 16000000
set_option exponentiation.threshold 1000000

def plan6 (key : ℕ) : ℕ :=
  (if key < 573 then (if key < 447 then (if key = 446 then 0xf else 0) else (if key < 572 then (if key = 447 then 0xf else 0) else (if key = 572 then 0x340004380036f else 0))) else (if key < 1085 then (if key < 1084 then (if key = 573 then 0xf else 0) else (if key = 1084 then 0x340004580036f else 0)) else (if key < 1596 then (if key = 1085 then 0xf else 0) else (if key = 1596 then 0xf else 0))))
theorem check6 : Tile.verify ⟨⟨4,1,1⟩,14,0,270912⟩ plan6 = true := by decide +kernel
#print axioms check6

def plan7 (key : ℕ) : ℕ :=
  (if key < 1788 then (if key < 1020 then (if key < 636 then (if key < 380 then (if key = 252 then 0xff00012ffe00025c001fdff800097f00002e000dec0051efd80008d00001e00194f400007800013000cabe00025f400007800013f00012a00005c0064cf800015f00012e001b6fc00009f800097f00002e000dec0068e803f1f else 0) else (if key < 508 then (if key = 380 then 0xff00012ffe00025c001fdff800097f00002e000dec0051f7d80008e00001e00194f800007800013000cade00025f800007800013f00012c00005c0064d7800016f00012e001b6fc00009f800097f00002e000dec0068f003f1f else 0) else (if key = 508 then 0x1bbdc0005d80043f else 0))) else (if key < 764 then (if key = 636 then 0xff00012ffe00025c001feff800097f00002e000df40051f7e80008e00001e001957800007800015000cade00025f800007800015f00012c00005c0064e7800016f00012e001b77c0000af800097f00002e000df40068f003f1f else 0) else (if key < 892 then (if key = 764 then 0x1dbdc0005e80043f else 0) else (if key = 892 then 0x1ebdc0005f00043f else 0)))) else (if key < 1404 then (if key < 1148 then (if key = 1020 then 0x1f else 0) else (if key < 1276 then (if key = 1148 then 0xff000137fe00026c001feff80009bf000036000df40051f7e80008e00001e001967800007800019000cb5e00026f800007800019f00013400006c0064e780001af000136001b77c0000cf80009bf000036000df40068f003f1f else 0) else (if key = 1276 then 0x1ddec0005e80043f else 0))) else (if key < 1532 then (if key = 1404 then 0x1edec0005f00043f else 0) else (if key < 1660 then (if key = 1532 then 0x1f else 0) else (if key = 1660 then 0x1eef40005f00043f else 0))))) else (if key < 2684 then (if key < 2300 then (if key < 1916 then (if key = 1788 then 0x1f else 0) else (if key < 2172 then (if key = 1916 then 0x1f else 0) else (if key = 2172 then 0x2f70001777b8000bb00087b7b8000bbb80001b00073a002a7af500016c00005c0033cd80000b800019000cf57000177600002e000066e0002e80000d800cdcb80001ab8000bb000e3b700003370001777000036000e74006bf00407f else 0))) else (if key < 2428 then (if key = 2300 then 0x1ddec0005e80043f else 0) else (if key < 2556 then (if key = 2428 then 0x1edec0005f00043f else 0) else (if key = 2556 then 0x1f else 0)))) else (if key < 3196 then (if key < 2812 then (if key = 2684 then 0x1eef40005f00043f else 0) else (if key < 2940 then (if key = 2812 then 0x1f else 0) else (if key = 2940 then 0x1f else 0))) else (if key < 3452 then (if key < 3324 then (if key = 3196 then 0x1eef40005f00043f else 0) else (if key = 3324 then 0x1f else 0)) else (if key < 3708 then (if key = 3452 then 0x1f else 0) else (if key = 3708 then 0x1f else 0))))))
theorem check7 : Tile.verify ⟨⟨5,0,0⟩,0,0,9741609⟩ plan7 = true := by decide +kernel
#print axioms check7
end FranklSquare.RootNum
