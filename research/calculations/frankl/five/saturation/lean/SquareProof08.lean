import SquarePanel

/-! # Rooted certificates checked by kernel reduction -/
namespace FranklSquare.RootNum
set_option maxRecDepth 16000
set_option maxHeartbeats 16000000
set_option exponentiation.threshold 1000000

def plan16 (key : ℕ) : ℕ :=
  (if key < 2140 then (if key < 1132 then (if key < 636 then (if key < 604 then (if key = 572 then 0x20 else 0) else (if key < 628 then (if key = 604 then 0x20 else 0) else (if key = 628 then 0x20 else 0))) else (if key < 1020 then (if key < 764 then (if key = 636 then 0x82000019f0740005780045782000019f04000033c0023bc1000001500074f00000cf82000019e0011dc0091e0020bf else 0) else (if key = 764 then 0x20 else 0)) else (if key < 1084 then (if key = 1020 then 0x20 else 0) else (if key = 1084 then 0x20 else 0)))) else (if key < 1532 then (if key < 1148 then (if key < 1140 then (if key = 1132 then 0x20 else 0) else (if key = 1140 then 0x20 else 0)) else (if key < 1276 then (if key = 1148 then 0x82000019f0740005780045b82000019f04000033c0023dc1000001900075700000cf82000019e0011ec0091e0020bf else 0) else (if key = 1276 then 0x20 else 0))) else (if key < 1660 then (if key < 1652 then (if key = 1532 then 0x20 else 0) else (if key = 1652 then 0x20 else 0)) else (if key < 1788 then (if key = 1660 then 0x208208200001ba0011f000407800bbf else 0) else (if key = 1788 then 0x20 else 0))))) else (if key < 2684 then (if key < 2172 then (if key < 2156 then (if key = 2140 then 0x20 else 0) else (if key < 2164 then (if key = 2156 then 0x20 else 0) else (if key = 2164 then 0x20 else 0))) else (if key < 2556 then (if key < 2300 then (if key = 2172 then 0x8200001af0740005b80045b8200001af04000035c0023dc1000001900076700000d78200001ae0011ec0091e0020bf else 0) else (if key = 2300 then 0x20 else 0)) else (if key < 2676 then (if key = 2556 then 0x20 else 0) else (if key = 2676 then 0x20 else 0)))) else (if key < 3324 then (if key < 3188 then (if key < 2812 then (if key = 2684 then 0x208208200001ba0011f00040b800bbf else 0) else (if key = 2812 then 0x20 else 0)) else (if key < 3196 then (if key = 3188 then 0x20 else 0) else (if key = 3196 then 0x208208200001ba0011f00040d800bbf else 0))) else (if key < 3701 then (if key < 3700 then (if key = 3324 then 0x20 else 0) else (if key = 3700 then 0x20 else 0)) else (if key < 3708 then (if key = 3701 then 0x20 else 0) else (if key = 3708 then 0x100000df else 0))))))
theorem check16 : Tile.verify ⟨⟨5,1,1⟩,28,0,8659328⟩ plan16 = true := by decide +kernel
#print axioms check16

def plan17 (key : ℕ) : ℕ :=
  (if key < 1660 then (if key < 1020 then (if key < 636 then (if key = 508 then 0x4100000df else 0) else (if key = 636 then 0x7800097ff00012fe00005c001be000a3f else 0)) else (if key < 1148 then (if key = 1020 then 0x100000df else 0) else (if key < 1532 then (if key = 1148 then 0x780009bff000137e00006c001be000a3f else 0) else (if key = 1532 then 0x100000df else 0)))) else (if key < 2684 then (if key < 2172 then (if key = 1660 then 0x1f else 0) else (if key < 2556 then (if key = 2172 then 0x5c0005ddee0002eee00006c001ce000a9f else 0) else (if key = 2556 then 0x100000df else 0))) else (if key < 3196 then (if key = 2684 then 0x1f else 0) else (if key < 3708 then (if key = 3196 then 0x1f else 0) else (if key = 3708 then 0x1f else 0)))))
theorem check17 : Tile.verify ⟨⟨5,1,1⟩,2,0,9741888⟩ plan17 = true := by decide +kernel
#print axioms check17

def plan18 (key : ℕ) : ℕ :=
  (if key < 1788 then (if key < 1020 then (if key < 636 then (if key = 508 then 0x4100000df else 0) else (if key < 764 then (if key = 636 then 0x4000033e0e8000af0008af07000057f00000780039782000001e00005600001ae0028f0006e3801b5f else 0) else (if key = 764 then 0x20 else 0))) else (if key < 1532 then (if key < 1148 then (if key = 1020 then 0x100000df else 0) else (if key = 1148 then 0x360002bff80002bc001cd8006ff else 0)) else (if key < 1660 then (if key = 1532 then 0x100000df else 0) else (if key = 1660 then 0x100000df else 0)))) else (if key < 2684 then (if key < 2172 then (if key = 1788 then 0x20 else 0) else (if key < 2556 then (if key = 2172 then 0x6c0005bdf80002dc001cd80071f else 0) else (if key = 2556 then 0x100000df else 0))) else (if key < 3196 then (if key < 2812 then (if key = 2684 then 0x100000df else 0) else (if key = 2812 then 0x20 else 0)) else (if key < 3708 then (if key = 3196 then 0x1f else 0) else (if key = 3708 then 0x20 else 0)))))
theorem check18 : Tile.verify ⟨⟨5,1,1⟩,6,0,8661568⟩ plan18 = true := by decide +kernel
#print axioms check18
end FranklSquare.RootNum
