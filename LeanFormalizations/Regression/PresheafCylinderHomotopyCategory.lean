import LeanFormalizations

open CategoryTheory CategoryTheory.CartesianMonoidalCategory Opposite
open LeanFormalizations.PresheafCylinder
open LeanFormalizations.Quasicategories.RightAnodyneInterval
open SSet
open scoped Simplicial

namespace LeanFormalizations.Regression.PresheafCylinderHomotopyCategory

/-- The distinct vertices of the walking isomorphism have equal classes in
the cylinder homotopy category. -/
example :
    vertex.{0} false ≠ vertex.{0} true ∧
      (cylinderHomotopyFunctor (endpoint false) (endpoint true)).map (vertex.{0} false) =
        (cylinderHomotopyFunctor (endpoint false) (endpoint true)).map (vertex.{0} true) := by
  constructor
  · intro h
    have hVertex : coherentIso.x₀.{0} = coherentIso.x₁.{0} := by
      simpa [vertex] using congrArg (fun f : (Δ[0] : SSet.{0}) ⟶ coherentIso =>
        f.app (op ⦋0⦌) (stdSimplex.objEquiv.symm (𝟙 ⦋0⦌))) h
    have hObj := congrArg (fun z : coherentIso.{0} _⦋0⦌ => z.obj 0) hVertex
    exact (by decide : WalkingIso.zero ≠ WalkingIso.one) hObj
  · apply (cylinderHomotopyFunctor_map_eq_iff (endpoint false) (endpoint true) _ _).2
    exact .rel _ _ ⟨fst _ _, by simp [vertex, endpoint], by simp [vertex, endpoint]⟩

/-- The two Hom bijectivity tests act on the actual homotopy classes in the
same simplicial interval instance. -/
example {X Y : SSet.{0}} (f : X ⟶ Y) :
    let Q := cylinderHomotopyFunctor (endpoint false) (endpoint true)
    (∀ K : SSet.{0}, Function.Bijective (fun g : Q.obj K ⟶ Q.obj X => g ≫ Q.map f)) ↔
      ∀ W : SSet.{0}, Function.Bijective (fun g : Q.obj Y ⟶ Q.obj W => Q.map f ≫ g) :=
  (isCylinderHomotopyEquivalence_iff_postcomp_bijective (endpoint false) (endpoint true) f).symm.trans
    (isCylinderHomotopyEquivalence_iff_precomp_bijective (endpoint false) (endpoint true) f)

end LeanFormalizations.Regression.PresheafCylinderHomotopyCategory
