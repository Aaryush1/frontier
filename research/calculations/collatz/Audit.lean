import BenfordLaw
import UnitBarrier

/-! Check the axiom dependencies of the principal statements. -/
open CollatzVisits

#print axioms CollatzVisits.ordinary
#print axioms CollatzVisits.visits_bound
#print axioms CollatzVisits.OnPath.tail
#print axioms CollatzVisits.summability_subunit
#print axioms CollatzVisits.Dynamics.finite_distortion
#print axioms CollatzVisits.Dynamics.ratio_limit
#print axioms CollatzVisits.Dynamics.weyl_finite
#print axioms CollatzVisits.Dynamics.uniform_benford
#print axioms CollatzVisits.benford_ordinary
#print axioms CollatzVisits.benford_shortcut
#print axioms CollatzVisits.merge_barrier
#print axioms CollatzVisits.no_ordinary_merge
#print axioms CollatzVisits.hard_progression
#print axioms CollatzVisits.unit_merge_barrier
#print axioms CollatzVisits.no_unit_ordinary_merge
#print axioms CollatzVisits.hard_unit_progression
