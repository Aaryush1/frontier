import study.CertTables
import study.CellMask

/-! The mask tables have exactly the advertised concrete petals. -/
namespace FranklFour.High.Tab

set_option maxRecDepth 4000

theorem foot00A : c00A.petals.toFinset = (({{0,1}, {2,3}} : Finset Cell).image enc) ∧
    c00A.petals.Nodup ∧ c00A.need = enc ∅ ∧
    c00A.ban = enc ∅ := by decide +kernel

theorem foot01A : c01A.petals.toFinset = (({{0,1}, {2,3,4}} : Finset Cell).image enc) ∧
    c01A.petals.Nodup ∧ c01A.need = enc ∅ ∧
    c01A.ban = enc ∅ := by decide +kernel

theorem foot06A : c06A.petals.toFinset = (({{0,1}, {0,2,3}, {1,2,3}} : Finset Cell).image enc) ∧
    c06A.petals.Nodup ∧ c06A.need = enc ∅ ∧
    c06A.ban = enc ∅ := by decide +kernel

theorem foot11A : c11A.petals.toFinset = (({{0,3,4}, {1,2,5}, {0,1,2}} : Finset Cell).image enc) ∧
    c11A.petals.Nodup ∧ c11A.need = enc ∅ ∧
    c11A.ban = enc {0,1,2} := by decide +kernel

theorem foot11B : c11B.petals.toFinset = (({{0,3,4}, {1,2,5}, {0,1,2}} : Finset Cell).image enc) ∧
    c11B.petals.Nodup ∧ c11B.need = enc {2} ∧
    c11B.ban = enc {0,1} := by decide +kernel

theorem foot11C : c11C.petals.toFinset = (({{0,3,4}, {1,2,5}, {0,1,2}} : Finset Cell).image enc) ∧
    c11C.petals.Nodup ∧ c11C.need = enc {1} ∧
    c11C.ban = enc {0} := by decide +kernel

theorem foot11D : c11D.petals.toFinset = (({{0,3,4}, {1,2,5}, {0,1,2}} : Finset Cell).image enc) ∧
    c11D.petals.Nodup ∧ c11D.need = enc {0} ∧
    c11D.ban = enc ∅ := by decide +kernel

theorem foot13A : c13A.petals.toFinset = (({{0,1,4}, {0,2,3}, {1,2,3}} : Finset Cell).image enc) ∧
    c13A.petals.Nodup ∧ c13A.need = enc ∅ ∧
    c13A.ban = enc {2} := by decide +kernel

theorem foot13B : c13B.petals.toFinset = (({{0,1,4}, {0,2,3}, {1,2,3}} : Finset Cell).image enc) ∧
    c13B.petals.Nodup ∧ c13B.need = enc {2} ∧
    c13B.ban = enc ∅ := by decide +kernel

theorem foot14A : c14A.petals.toFinset = (({{0,1,2}, {0,1,3}, {0,2,3}, {1,2,3}} : Finset Cell).image enc) ∧
    c14A.petals.Nodup ∧ c14A.need = enc ∅ ∧
    c14A.ban = enc ∅ := by decide +kernel

end FranklFour.High.Tab
