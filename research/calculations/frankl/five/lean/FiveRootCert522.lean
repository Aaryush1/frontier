import FiveRootMachine

/-! # Rooted certificates for shape 522 -/
namespace FranklFive.M.RootCert
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 1000000

def plan522 (key : ℕ) : ℕ :=
  (if key < 670 then (if key < 350 then (if key < 190 then (if key = 126 then 0x1f else 0) else (if key < 254 then (if key = 190 then 0x1f else 0) else (if key = 254 then 0x1f else 0))) else (if key < 382 then (if key < 351 then (if key = 350 then 0xf else 0) else (if key = 351 then 0xf else 0)) else (if key < 510 then (if key = 382 then 0xf80000678003bf else 0) else (if key = 510 then 0x100000df else 0)))) else (if key < 1022 then (if key < 702 then (if key < 671 then (if key = 670 then 0xf else 0) else (if key = 671 then 0xf else 0)) else (if key < 766 then (if key = 702 then 0xf80000678003bf else 0) else (if key = 766 then 0x100000df else 0))) else (if key < 1406 then (if key < 1086 then (if key = 1022 then 0x20 else 0) else (if key = 1086 then 0x1f else 0)) else (if key < 1726 then (if key = 1406 then 0x1f else 0) else (if key = 1726 then 0x1f else 0)))))
theorem check522 : Shape.verify ⟨5,2,2⟩ plan522 = true := by decide +kernel
#print axioms check522
end FranklFive.M.RootCert
