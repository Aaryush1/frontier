import FiveRootMachine

/-! # Rooted certificates for shape 511 -/
namespace FranklFive.M.RootCert
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 1000000

def plan511 (key : ℕ) : ℕ :=
  (if key < 830 then (if key < 510 then (if key < 314 then (if key < 254 then (if key = 126 then 0x2f700017700000df else 0) else (if key = 254 then 0x20b8000bbbdc0005d80043f else 0)) else (if key < 318 then (if key = 314 then 0x1d else 0) else (if key < 382 then (if key = 318 then 0x1fd00015e000e5fc0004bd400053d400007800017e80000d00002a00199c007de00197f else 0) else (if key = 382 then 0x4100000df else 0)))) else (if key < 574 then (if key < 570 then (if key = 510 then 0x100000df else 0) else (if key = 570 then 0x1d else 0)) else (if key < 638 then (if key = 574 then 0x1fd00015e000e6fc0004de400055e40000780001be80000d0000320019ac007de00197f else 0) else (if key < 766 then (if key = 638 then 0x4100000df else 0) else (if key = 766 then 0x100000df else 0))))) else (if key < 1278 then (if key < 1082 then (if key < 894 then (if key = 830 then 0x780009f else 0) else (if key = 894 then 0x1f else 0)) else (if key < 1086 then (if key = 1082 then 0x1d else 0) else (if key < 1150 then (if key = 1086 then 0x5fa0002dc001cddc0005de400059e40000b80001be8000150000320019cc007de00199f else 0) else (if key = 1150 then 0x4100000df else 0)))) else (if key < 1598 then (if key < 1342 then (if key = 1278 then 0x100000df else 0) else (if key < 1406 then (if key = 1342 then 0xb8000bf else 0) else (if key = 1406 then 0x1f else 0))) else (if key < 1662 then (if key = 1598 then 0xd8000bf else 0) else (if key < 1854 then (if key = 1662 then 0x1f else 0) else (if key = 1854 then 0x1f else 0))))))
theorem check511 : Shape.verify ⟨5,1,1⟩ plan511 = true := by decide +kernel
#print axioms check511
end FranklFive.M.RootCert
