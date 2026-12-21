import FiveRootMachine

/-! # Rooted certificates for shape 400 -/
namespace FranklFive.M.RootCert
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 1000000

def plan400 (key : ℕ) : ℕ :=
  (if key < 286 then (if key < 158 then (if key < 95 then (if key = 94 then 0x1600023780006be00002c001a680096f else 0) else (if key = 95 then 0xf else 0)) else (if key < 159 then (if key = 158 then 0x1600023b80006be00002c001a700096f else 0) else (if key = 159 then 0xf else 0))) else (if key < 542 then (if key < 287 then (if key = 286 then 0x1a00023b80006de000034001a700096f else 0) else (if key = 287 then 0xf else 0)) else (if key < 543 then (if key = 542 then 0x680008eb00011b6000034001b70009af else 0) else (if key = 543 then 0xf else 0))))
theorem check400 : Shape.verify ⟨4,0,0⟩ plan400 = true := by decide +kernel
#print axioms check400
end FranklFive.M.RootCert
