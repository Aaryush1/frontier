import FiveRootMachine

/-! # Rooted certificates for shape 411 -/
namespace FranklFive.M.RootCert
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 1000000

def plan411 (key : ℕ) : ℕ :=
  (if key < 350 then (if key < 223 then (if key < 95 then (if key = 94 then 0xf else 0) else (if key < 222 then (if key = 95 then 0x1c0003580000f else 0) else (if key = 222 then 0xf else 0))) else (if key < 286 then (if key < 270 then (if key = 223 then 0xf else 0) else (if key = 270 then 0x7 else 0)) else (if key < 287 then (if key = 286 then 0xf74000438003cf else 0) else (if key = 287 then 0xf else 0)))) else (if key < 542 then (if key < 351 then (if key = 350 then 0xf else 0) else (if key < 534 then (if key = 351 then 0xf else 0) else (if key = 534 then 0xb else 0))) else (if key < 606 then (if key < 543 then (if key = 542 then 0x2e74000458003ef else 0) else (if key = 543 then 0xf else 0)) else (if key < 607 then (if key = 606 then 0xf else 0) else (if key = 607 then 0xf else 0)))))
theorem check411 : Shape.verify ⟨4,1,1⟩ plan411 = true := by decide +kernel
#print axioms check411
end FranklFive.M.RootCert
