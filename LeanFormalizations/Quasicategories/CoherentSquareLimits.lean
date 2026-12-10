module

public import LeanFormalizations.Quasicategories.CoherentSquareShapes
public import LeanFormalizations.Quasicategories.LimitCones

/-!
# Universal properties of coherent squares

The same coherent square determines a cone over its cospan and a cocone
under its span. The pullback and pushout conditions are the universal
properties of those two extensions. See Cnossen, *Stable Homotopy Theory and
Higher Algebra*, Convention 1.7.15 and Definition 1.7.16.
-/

@[expose] public section

open CategoryTheory
open scoped Simplicial

universe u

namespace LeanFormalizations.Quasicategories

/-- A coherent square valued in a simplicial set. -/
abbrev CoherentSquare (X : SSet.{u}) :=
  simplicialJoin (Δ[0] : SSet.{u}) Λ[2, 2] ⟶ X

/-- Restriction along the right join inclusion records the cospan of the square. -/
noncomputable def squareConeEquiv (X : SSet.{u}) :
    CoherentSquare X ≃ Σ p : (Λ[2, 2] : SSet.{u}) ⟶ X, (leftJoinExtensions p) _⦋0⦌ :=
  (Equiv.sigmaFiberEquiv
    (fun s : CoherentSquare X => simplicialJoinInr Δ[0] Λ[2, 2] ≫ s)).symm.trans
    (Equiv.sigmaCongrRight fun p => (leftJoinExtensionsSimplexEquiv p ⦋0⦌).symm)

/-- Precomposition with the inverse shape map records the span and cocone of the square. -/
noncomputable def squareCoconeEquiv (X : SSet.{u}) :
    CoherentSquare X ≃ Σ p : (Λ[2, 0] : SSet.{u}) ⟶ X, (joinExtensions p) _⦋0⦌ := by
  let precompose : CoherentSquare X ≃ (simplicialJoin (Λ[2, 0] : SSet.{u}) Δ[0] ⟶ X) :=
    { toFun := fun s => fiberCofiberSquareShapeIso.inv ≫ s
      invFun := fun s => fiberCofiberSquareShapeIso.hom ≫ s
      left_inv := fun _ => by simp
      right_inv := fun _ => by simp }
  exact precompose.trans
    ((Equiv.sigmaFiberEquiv
      (fun s : simplicialJoin (Λ[2, 0] : SSet.{u}) Δ[0] ⟶ X =>
        simplicialJoinInl Λ[2, 0] Δ[0] ≫ s)).symm.trans
      (Equiv.sigmaCongrRight fun p => (joinExtensionsSimplexEquiv p ⦋0⦌).symm))

variable {X : SSet.{u}}

/-- A coherent square is a pullback if its cone on the cospan is limiting. -/
def IsPullbackSquare (s : CoherentSquare X) : Prop :=
  IsLimitCone (squareConeEquiv X s).1 (squareConeEquiv X s).2

/-- A coherent square is a pushout if its cocone under the span is colimiting. -/
def IsPushoutSquare (s : CoherentSquare X) : Prop :=
  IsColimitCocone (squareCoconeEquiv X s).1 (squareCoconeEquiv X s).2

/-- The square associated to a supplied cone is a pullback exactly when the cone is limiting. -/
theorem isPullbackSquare_iff_isLimitCone (p : (Λ[2, 2] : SSet.{u}) ⟶ X)
    (c : (leftJoinExtensions p) _⦋0⦌) :
    IsPullbackSquare ((squareConeEquiv X).symm ⟨p, c⟩) ↔ IsLimitCone p c := by
  let limiting : (Σ q : (Λ[2, 2] : SSet.{u}) ⟶ X, (leftJoinExtensions q) _⦋0⦌) → Prop :=
    fun cone => IsLimitCone cone.1 cone.2
  exact Iff.of_eq (congrArg limiting
    ((squareConeEquiv X).apply_symm_apply ⟨p, c⟩))

/-- The square associated to a supplied cocone is a pushout exactly when the cocone is colimiting. -/
theorem isPushoutSquare_iff_isColimitCocone (p : (Λ[2, 0] : SSet.{u}) ⟶ X)
    (c : (joinExtensions p) _⦋0⦌) :
    IsPushoutSquare ((squareCoconeEquiv X).symm ⟨p, c⟩) ↔ IsColimitCocone p c := by
  let colimiting : (Σ q : (Λ[2, 0] : SSet.{u}) ⟶ X, (joinExtensions q) _⦋0⦌) → Prop :=
    fun cocone => IsColimitCocone cocone.1 cocone.2
  exact Iff.of_eq (congrArg colimiting
    ((squareCoconeEquiv X).apply_symm_apply ⟨p, c⟩))

end LeanFormalizations.Quasicategories
