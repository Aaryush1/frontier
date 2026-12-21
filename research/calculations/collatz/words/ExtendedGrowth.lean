import ParityGrowth
import CyclicPrefix
import LocalPrefix

/-!
# Sliding observations and hypothetical long primitive cycles

The window estimates apply with an offset of at most a fixed multiple
of the block length. On a long primitive cycle they apply uniformly
in the point of origin by rotating to its least element.
-/
namespace CollatzAlphabet
open CollatzVisits CollatzConjecture CollatzPieces

theorem shortcut_windows : WindowGrowth T bits := shortcut_prefix.shortcut_windows
theorem ordinary_windows : WindowGrowth collatzStep ordinaryBits := ordinary_prefix.ordinary_windows

theorem shortcut_cycles : CyclicGrowth Primitive bits := shortcut_prefix.cycles
theorem ordinary_cycles : CyclicGrowth RawPrimitive ordinaryBits := ordinary_prefix.ordinary_cycles

end CollatzAlphabet
