import FiveRootMachine

/-! # Rooted certificates for shape 300 -/
namespace FranklFive.M.RootCert
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 1000000

def plan300 (key : ℕ) : ℕ :=
  (if key < 142 then (if key = 78 then 0x7 else 0) else (if key < 270 then (if key = 142 then 0x7 else 0) else (if key = 270 then 0x7 else 0)))
theorem check300 : Shape.verify ⟨3,0,0⟩ plan300 = true := by decide +kernel
#print axioms check300
end FranklFive.M.RootCert
