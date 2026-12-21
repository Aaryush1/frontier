import FiveRootMachine

/-! # Rooted certificates for shape 521 -/
namespace FranklFive.M.RootCert
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 1000000

def plan521 (key : ℕ) : ℕ :=
  (if key < 1022 then (if key < 574 then (if key < 254 then (if key < 190 then (if key = 126 then 0x1f else 0) else (if key = 190 then 0x1f else 0)) else (if key < 510 then (if key = 254 then 0x4100000df else 0) else (if key = 510 then 0x100000df else 0))) else (if key < 702 then (if key < 638 then (if key = 574 then 0x680005780039f else 0) else (if key = 638 then 0x1f else 0)) else (if key < 766 then (if key = 702 then 0x1f else 0) else (if key = 766 then 0x1f else 0)))) else (if key < 1278 then (if key < 1150 then (if key < 1086 then (if key = 1022 then 0x20 else 0) else (if key = 1086 then 0x680005b80039f else 0)) else (if key < 1214 then (if key = 1150 then 0x1f else 0) else (if key = 1214 then 0x1f else 0))) else (if key < 1598 then (if key < 1534 then (if key = 1278 then 0x1f else 0) else (if key = 1534 then 0x20 else 0)) else (if key < 1662 then (if key = 1598 then 0x1f else 0) else (if key < 1726 then (if key = 1662 then 0x1f else 0) else (if key = 1726 then 0x1f else 0))))))
theorem check521 : Shape.verify ⟨5,2,1⟩ plan521 = true := by decide +kernel
#print axioms check521
end FranklFive.M.RootCert
