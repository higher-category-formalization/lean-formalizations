import LeanFormalizations

open CategoryTheory Limits MonoidalCategory
open LeanFormalizations.PresheafCylinder
open LeanFormalizations.Quasicategories.RightAnodyneInterval
open SSet
open scoped Simplicial

namespace LeanFormalizations.Regression.PresheafProductCylinder

universe u v

/-- The classifier construction supplies DH1 and the pullback square for
either actual endpoint on an arbitrary presheaf site. -/
example (A : Type u) [Category.{v} A] {X Y : Aᵒᵖ ⥤ Type (max u v)}
    (f : X ⟶ Y) [Mono f] (b : Bool) :
    let F := tensorLeft (Presheaf.classifier A).Ω
    let e := ProductCylinder.endpoint
      (Functor.isTerminalConst _ Types.isTerminalPUnit) (ClassifierCylinder.endpoint A b)
    PreservesColimitsOfSize.{max u v, max u v} F ∧
      IsPullback f (e.app X) (e.app Y) (F.map f) :=
  ⟨(ClassifierCylinder.isExact A).preservesColimits,
    (ClassifierCylinder.isExact A).endpoint_pullback b f⟩

/-- The generic product construction specializes to the existing actual
walking-isomorphism cylinder and its two vertex inclusions. -/
example : IsExactCylinder.{0} cylinder.{0} endpoint projection := by
  let : Mono (coprod.desc (vertex.{0} false) (vertex.{0} true)) := mono_ends
  have hEndpoints : (fun b => ProductCylinder.endpoint
        stdSimplex.isTerminalObj₀.{0} (vertex b)) = endpoint := by
    funext b
    ext X
    simp [ProductCylinder.endpoint, endpoint, vertex]
  have h : IsExactCylinder.{0} cylinder (fun b => ProductCylinder.endpoint
        stdSimplex.isTerminalObj₀.{0} (vertex b)) projection :=
    ProductCylinder.isExact stdSimplex.isTerminalObj₀.{0} vertex
  exact hEndpoints ▸ h

end LeanFormalizations.Regression.PresheafProductCylinder
