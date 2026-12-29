import LeanFormalizations

open CategoryTheory CategoryTheory.Limits HomotopicalAlgebra
open LeanFormalizations LeanFormalizations.PresheafCylinder
open LeanFormalizations.Quasicategories
open LeanFormalizations.Quasicategories.RightAnodyneInterval
open SSet MorphismProperty

namespace LeanFormalizations.Regression.PresheafNaiveFibrationDeformation

noncomputable section

local instance : ModelCategory SSet.{0} := KanQuillen.model

private theorem mono_cof {K L : SSet.{0}} {i : K ⟶ L} (hi : Mono i) : Cofibration i :=
  (cofibration_iff _).2 hi

/-- For the walking-isomorphism cylinder, the actual terminal endpoint
prisms belong to the horn-generated Kan–Quillen anodyne class. -/
private theorem prism_anodyne {K L : SSet.{0}} (i : K ⟶ L) (hi : Mono i) :
    anodyneExtensions (endpointPrismInclusion (endpoint true) i) := by
  rw [← KanQuillen.model_spec.2.2.1]
  let : Mono i := hi
  have := preserves.{0}.2
  let : Mono (cylinder.map i) := inferInstance
  have projection_weak (T : SSet.{0}) : WeakEquivalence (projection.app T) :=
    (weakEquivalence_iff _).2 (projection_trivial T).2
  let : WeakEquivalence (projection.app K) := projection_weak K
  let : WeakEquivalence (projection.app L) := projection_weak L
  exact endpointUnion_trivialCofibration mono_cof
    (p := projection.app K) (q := projection.app L) (cartesian true i).flip
    (by simp [endpoint, projection]) (by simp [endpoint, projection])

example {X Y : SSet.{0}} {p : X ⟶ Y} (hp : anodyneExtensions.rlp p) :
    (monomorphisms _).rlp p ↔ IsDualStrongDeformationRetract
      (endpoint false) (endpoint true) projection p :=
  monomorphisms_rlp_iff_isDualStrongDeformationRetract (endpoint false) (endpoint true)
    projection hp (by simp [endpoint, projection]) (by simp [endpoint, projection])
    (boundary_projection X).1 prism_anodyne

end

end LeanFormalizations.Regression.PresheafNaiveFibrationDeformation
