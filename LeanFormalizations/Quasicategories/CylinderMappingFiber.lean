module

public import LeanFormalizations.Quasicategories.RightMappingSpaces
public import Mathlib.CategoryTheory.Monoidal.Closed.FunctorToTypes

/-!
# The fixed-endpoint fiber of the arrow simplicial set

The middle mapping simplicial set is the strict fiber of the two endpoint
evaluations on the internal hom out of the standard edge. Its universal
property is expressed by actual maps out of the simplicial cylinder with
constant restrictions to its endpoints. See Lurie, *Higher Topos Theory*,
Notation 1.2.7.2 and §1.2.2.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed
open scoped Simplicial

universe u

namespace LeanFormalizations.Quasicategories

noncomputable section

open CartesianMonoidalCategory

/-- Include a simplicial set at a specified vertex of the cylinder's left factor. -/
@[expose]
def leftCylinderEndpoint (i : Fin 2) (T : SSet.{u}) : T ⟶ (Δ[1] : SSet.{u}) ⊗ T :=
  CartesianMonoidalCategory.lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) (𝟙 T)

private theorem leftCylinderEndpoint_natural (i : Fin 2) {T U : SSet.{u}} (f : T ⟶ U) :
    leftCylinderEndpoint i T ≫ (Δ[1] : SSet.{u}) ◁ f = f ≫ leftCylinderEndpoint i U := by
  apply CartesianMonoidalCategory.hom_ext <;>
    simp [leftCylinderEndpoint]

/-- The first cylinder endpoint agrees with the standard endpoint after swapping factors. -/
theorem ι₀_braiding_eq_leftCylinderEndpoint (T : SSet.{u}) :
    SSet.ι₀ ≫ (β_ T (Δ[1] : SSet.{u})).hom = leftCylinderEndpoint 0 T := by
  apply CartesianMonoidalCategory.hom_ext <;>
    simp [leftCylinderEndpoint, Category.assoc]

/-- The second cylinder endpoint agrees with the standard endpoint after swapping factors. -/
theorem ι₁_braiding_eq_leftCylinderEndpoint (T : SSet.{u}) :
    SSet.ι₁ ≫ (β_ T (Δ[1] : SSet.{u})).hom = leftCylinderEndpoint 1 T := by
  apply CartesianMonoidalCategory.hom_ext <;>
    simp [leftCylinderEndpoint, Category.assoc]

/-- The endpoint evaluation of the actual internal hom out of the standard edge. -/
@[expose]
def arrowEndpoint (X : SSet.{u}) (i : Fin 2) : (ihom (Δ[1] : SSet.{u})).obj X ⟶ X :=
  leftCylinderEndpoint i _ ≫ (ihom.ev (Δ[1] : SSet.{u})).app X

/-- Endpoint evaluation commutes with postcomposition of the path. -/
@[reassoc]
theorem arrowEndpoint_postcomp {X Y : SSet.{u}} (i : Fin 2) (f : X ⟶ Y) :
    (ihom (Δ[1] : SSet.{u})).map f ≫ arrowEndpoint Y i = arrowEndpoint X i ≫ f := by
  rw [arrowEndpoint, ← Category.assoc, ← leftCylinderEndpoint_natural, Category.assoc]
  change leftCylinderEndpoint i _ ≫ (ihom Δ[1] ⋙ tensorLeft Δ[1]).map f ≫
    (ihom.ev Δ[1]).app Y = _
  rw [(ihom.ev Δ[1]).naturality f, ← Category.assoc]
  rfl

/-- Evaluating the curry of a map out of the cylinder restricts it to the actual endpoint. -/
theorem curry_arrowEndpoint {T X : SSet.{u}} (i : Fin 2) (f : (Δ[1] : SSet.{u}) ⊗ T ⟶ X) :
    MonoidalClosed.curry f ≫ arrowEndpoint X i = leftCylinderEndpoint i T ≫ f := by
  rw [arrowEndpoint, ← Category.assoc, ← leftCylinderEndpoint_natural, Category.assoc,
    whiskerLeft_curry_ihom_ev_app]

/-- The simultaneous evaluations at vertices zero and one of the actual arrow simplicial set. -/
@[expose]
def arrowEndpoints (X : SSet.{u}) : (ihom (Δ[1] : SSet.{u})).obj X ⟶ X ⊗ X :=
  CartesianMonoidalCategory.lift (arrowEndpoint X 0) (arrowEndpoint X 1)

/-- The strict fiber of the simultaneous endpoint evaluations over the specified vertices. -/
@[expose]
def cylinderMappingFiber {X : SSet.{u}} (x y : X _⦋0⦌) : SSet.{u} :=
  pullback (arrowEndpoints X) (SSet.const (Y := X ⊗ X) (x, y) : (Δ[0] : SSet.{u}) ⟶ X ⊗ X)

private theorem curry_arrowEndpoints_iff {T X : SSet.{u}} (x y : X _⦋0⦌)
    (f : (Δ[1] : SSet.{u}) ⊗ T ⟶ X) :
    MonoidalClosed.curry f ≫ arrowEndpoints X = SSet.const (Y := X ⊗ X) (x, y) ↔
      leftCylinderEndpoint 0 T ≫ f = SSet.const x ∧
      leftCylinderEndpoint 1 T ≫ f = SSet.const y := by
  have h₀ : MonoidalClosed.curry f ≫ arrowEndpoints X ≫ CartesianMonoidalCategory.fst X X =
      leftCylinderEndpoint 0 T ≫ f := by
    rw [arrowEndpoints, CartesianMonoidalCategory.lift_fst, curry_arrowEndpoint]
  have h₁ : MonoidalClosed.curry f ≫ arrowEndpoints X ≫ CartesianMonoidalCategory.snd X X =
      leftCylinderEndpoint 1 T ≫ f := by
    rw [arrowEndpoints, CartesianMonoidalCategory.lift_snd, curry_arrowEndpoint]
  constructor
  · intro h
    constructor
    · rw [← h₀, ← Category.assoc, h]
      rfl
    · rw [← h₁, ← Category.assoc, h]
      rfl
  · rintro ⟨hx, hy⟩
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, h₀, hx]
      rfl
    · rw [Category.assoc, h₁, hy]
      rfl

/-- Maps into the strict fiber correspond to actual maps out of the cylinder that restrict
to the two specified constant maps. -/
def cylinderMappingFiberHomEquiv {T X : SSet.{u}} (x y : X _⦋0⦌) :
    (T ⟶ cylinderMappingFiber x y) ≃
      { f : (Δ[1] : SSet.{u}) ⊗ T ⟶ X //
        leftCylinderEndpoint 0 T ≫ f = SSet.const x ∧
        leftCylinderEndpoint 1 T ≫ f = SSet.const y } := by
  refine (homFiberAtVertexEquiv (arrowEndpoints X) (x, y)).trans ?_
  refine
    { toFun := fun g ↦ ⟨MonoidalClosed.uncurry g.val, ?_⟩
      invFun := fun f ↦ ⟨MonoidalClosed.curry f.val, (curry_arrowEndpoints_iff x y f.val).2 f.property⟩
      left_inv := fun g ↦ Subtype.ext (curry_uncurry g.val)
      right_inv := fun f ↦ Subtype.ext (uncurry_curry f.val) }
  apply (curry_arrowEndpoints_iff x y _).1
  rw [curry_uncurry]
  exact g.property


/-- The actual fixed-endpoint cylinder is the uncurrying of the first pullback projection. -/
theorem cylinderMappingFiberHomEquiv_uncurry {T X : SSet.{u}} (x y : X _⦋0⦌)
    (a : T ⟶ cylinderMappingFiber x y) :
    (cylinderMappingFiberHomEquiv x y a).val = MonoidalClosed.uncurry
      (a ≫ pullback.fst (arrowEndpoints X)
        (SSet.const (Y := X ⊗ X) (x, y) : (Δ[0] : SSet.{u}) ⟶ X ⊗ X)) := by
  unfold cylinderMappingFiberHomEquiv
  rfl

/-- Precomposition of test simplicial sets is actual precomposition on the cylinder. -/
theorem cylinderMappingFiberHomEquiv_naturality {S T X : SSet.{u}} (x y : X _⦋0⦌)
    (k : S ⟶ T) (f : T ⟶ cylinderMappingFiber x y) :
    (cylinderMappingFiberHomEquiv x y (k ≫ f)).val =
      ((Δ[1] : SSet.{u}) ◁ k) ≫ (cylinderMappingFiberHomEquiv x y f).val := by
  let π : cylinderMappingFiber x y ⟶ (ihom (Δ[1] : SSet.{u})).obj X :=
    pullback.fst (arrowEndpoints X) (SSet.const (Y := X ⊗ X) (x, y) : Δ[0] ⟶ X ⊗ X)
  change MonoidalClosed.uncurry ((k ≫ f) ≫ π) =
    ((Δ[1] : SSet.{u}) ◁ k) ≫ MonoidalClosed.uncurry (f ≫ π)
  rw [Category.assoc, uncurry_natural_left]

end

end LeanFormalizations.Quasicategories
