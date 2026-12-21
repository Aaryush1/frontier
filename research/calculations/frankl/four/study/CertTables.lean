import study.CheckPrice

/-! Exact checks for integer prices in tenths. -/
namespace FranklFour.High.Tab

def c00A : Table :=
  ⟨[3, 12], (fun e ↦
    if e == 3 then 0x5a05a5050a else
    if e == 12 then 0xa50050505a0 else
    0), 0, 0⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem pass00A : good c00A = true := by decide +kernel

def c01A : Table :=
  ⟨[3, 28], (fun e ↦
    if e == 3 then 0x5a50a55055a0a550a55055a0974 else
    if e == 28 then 0x505005505500055005505500136 else
    0), 0, 0⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem pass01A : good c01A = true := by decide +kernel

def c06A : Table :=
  ⟨[3, 13, 14], (fun e ↦
    if e == 3 then 0xa640a6406a4 else
    if e == 13 then 0xa004200410000 else
    if e == 14 then 0x400050406 else
    0), 0, 0⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem pass06A : good c06A = true := by decide +kernel

def c11A : Table :=
  ⟨[25, 38, 7], (fun e ↦
    if e == 25 then 0x606060044244400153464005556060a040404002626660044364600555404 else
    if e == 38 then 0x404040066866600957646005554a400060606000404040006040300050606 else
    if e == 7 then 0xa8080400a6070610a5050a0 else
    0), 0, 7⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem pass11A : good c11A = true := by decide +kernel

def c11B : Table :=
  ⟨[25, 38, 7], (fun e ↦
    if e == 25 then 0x6040000444400004444000044460a000606000044440000444400004444 else
    if e == 38 then 0x40600006666000066660000666400000404020004020200040200000602 else
    if e == 7 then 0x8006264080062640a006064 else
    0), 4, 3⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem pass11B : good c11B = true := by decide +kernel

def c11C : Table :=
  ⟨[25, 38, 7], (fun e ↦
    if e == 25 then 0x600040044004400440044004400460a060006004400440044004400440044 else
    if e == 38 then 0x4000600660066006600660066006400040004020400020204000200060002 else
    if e == 7 then 0x8620064086200640a600064 else
    0), 2, 1⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem pass11C : good c11C = true := by decide +kernel

def c11D : Table :=
  ⟨[25, 38, 7], (fun e ↦
    if e == 25 then 0x404060004060400060404000404040a060606000404040004040400040404 else
    if e == 38 then 0x6060400060406000406060006060600040404020002060004020400060400 else
    if e == 7 then 0x80604000a0204020a000206 else
    0), 1, 0⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem pass11D : good c11D = true := by decide +kernel

def c13A : Table :=
  ⟨[19, 13, 14], (fun e ↦
    if e == 19 then 0x664044404440000244446444464 else
    if e == 13 then 0x8004000600066000a806060606044 else
    if e == 14 then 0x20406060606000000060604060602 else
    0), 0, 4⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem pass13A : good c13A = true := by decide +kernel

def c13B : Table :=
  ⟨[19, 13, 14], (fun e ↦
    if e == 19 then 0x464000004640000444400004444 else
    if e == 13 then 0x20044000000460008606000006066 else
    if e == 14 then 0x80602000006000002060600000600 else
    0), 4, 0⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem pass13B : good c13B = true := by decide +kernel

def c14A : Table :=
  ⟨[7, 11, 13, 14], (fun e ↦
    if e == 7 then 0x4a00824 else
    if e == 11 then 0x8060000a042 else
    if e == 13 then 0xa000060044 else
    if e == 14 then 0xa020406040200 else
    0), 0, 0⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem pass14A : good c14A = true := by decide +kernel

end FranklFour.High.Tab
