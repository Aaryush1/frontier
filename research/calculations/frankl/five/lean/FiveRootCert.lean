import FiveLabels
import FiveRootCert300
import FiveRootCert400
import FiveRootCert500
import FiveRootCert411
import FiveRootCert511
import FiveRootCert521
import FiveRootCert522

/-! # Rooted checks across all shapes -/
namespace FranklFive.M.RootCert

theorem checked {s : Shape} (tested : s.tested) : ∃ plan, s.verify plan = true := by
  rcases tested with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨_,check300⟩
  · exact ⟨_,check400⟩
  · exact ⟨_,check500⟩
  · exact ⟨_,check411⟩
  · exact ⟨_,check511⟩
  · exact ⟨_,check521⟩
  · exact ⟨_,check522⟩
end FranklFive.M.RootCert
#print axioms FranklFive.M.RootCert.checked
