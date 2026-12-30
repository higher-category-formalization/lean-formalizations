module

import LeanFormalizations.Topology.OpenCoverSimplyConnected
import LeanFormalizations.Topology.TwoSphereSimplyConnected

/-!
# Checks for the two-sphere

The final statement is about the actual unit sphere in `EuclideanSpace ℝ (Fin 3)`, and each
hypothesis of the gluing theorem is supplied by the two pole complements.
-/

open Metric

example : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
  TwoSphere.simplyConnectedSpace_sphere

#print axioms SimplyConnectedSpace.of_isOpen_union
#print axioms TwoSphere.isSimplyConnected_compl_singleton
#print axioms TwoSphere.isPathConnected_compl_pair
#print axioms TwoSphere.simplyConnectedSpace_sphere
