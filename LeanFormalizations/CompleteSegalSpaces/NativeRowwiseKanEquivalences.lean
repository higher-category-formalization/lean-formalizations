module

public import LeanFormalizations.CompleteSegalSpaces.Basic
public import LeanFormalizations.Quasicategories.KanReplacement
import LeanFormalizations.Quasicategories.RightAnodyneCylinderEndpoint

/-!
# Native rowwise Kan equivalences of bisimplicial sets

This relative class is defined by the existing ordinary Kan homotopy
functor on each row.

The two endpoints of the actual vertical simplicial cylinder agree under
every ordinary functor inverting this class. This includes the canonical
rowwise localization functor.
-/

@[expose] public section

open CategoryTheory MorphismProperty MonoidalCategory CartesianMonoidalCategory Opposite
open scoped Simplicial

universe u v w

namespace LeanFormalizations.CompleteSegalSpaces

open LeanFormalizations.Quasicategories

/-- Pointwise inversion by the native ordinary Kan homotopy functor. -/
def rowKanEquivalences : MorphismProperty BisimplicialSet.{u} :=
  ((MorphismProperty.isomorphisms KanHomotopyCategory.{u}).inverseImage
    toKanHomotopyCategory).functorCategory SimplexCategoryᵒᵖ

theorem rowKanEquivalences_iff {X Y : BisimplicialSet.{u}} (f : X ⟶ Y) :
    rowKanEquivalences f ↔ ∀ d, IsIso (toKanHomotopyCategory.map (f.app d)) :=
  Iff.rfl

theorem rowKanEquivalences_of_anodyne {X Y : BisimplicialSet.{u}} (f : X ⟶ Y)
    (h : ∀ d, SSet.anodyneExtensions (f.app d)) : rowKanEquivalences f :=
  (rowKanEquivalences_iff f).2 fun d ↦
    isIso_toKanHomotopyCategory_map_of_anodyneExtensions (h d)

/-- Take the actual Cartesian product with a vertical constant interval. -/
abbrev verticalIntervalCylinder (X : BisimplicialSet.{u}) : BisimplicialSet.{u} :=
  X ⊗ (Functor.const SimplexCategoryᵒᵖ).obj (Δ[1] : SSet.{u})

def verticalIntervalEndpoint (X : BisimplicialSet.{u}) (b : Fin 2) :
    X ⟶ verticalIntervalCylinder X :=
  lift (𝟙 X)
    { app := fun _ ↦ SSet.const (SSet.stdSimplex.obj₀Equiv.symm b)
      naturality := by
        intro d e f
        change X.map f ≫ SSet.const _ = SSet.const _ ≫ 𝟙 _
        rw [SSet.comp_const, Category.comp_id] }

def verticalIntervalProjection (X : BisimplicialSet.{u}) :
    verticalIntervalCylinder X ⟶ X :=
  fst X ((Functor.const SimplexCategoryᵒᵖ).obj (Δ[1] : SSet.{u}))

@[reassoc (attr := simp)]
theorem verticalIntervalEndpoint_projection (X : BisimplicialSet.{u}) (b : Fin 2) :
    verticalIntervalEndpoint X b ≫ verticalIntervalProjection X = 𝟙 X :=
  lift_fst _ _

theorem verticalIntervalEndpoint_one_rowKanEquivalence (X : BisimplicialSet.{u}) :
    rowKanEquivalences (verticalIntervalEndpoint X 1) :=
  rowKanEquivalences_of_anodyne _ (fun d ↦ by
    change SSet.anodyneExtensions (SSet.ι₁ (X := X.obj d))
    exact rightAnodyneExtensions_le_anodyneExtensions _
      (rightAnodyneExtensions_terminalCylinderEndpoint (X.obj d)))

/-- Cancel the cylinder projection after inverting its terminal endpoint inclusion. -/
theorem map_verticalIntervalEndpoints_eq {C : Type v} [Category.{w} C]
    (F : BisimplicialSet.{u} ⥤ C) (hF : rowKanEquivalences.IsInvertedBy F)
    (X : BisimplicialSet.{u}) :
    F.map (verticalIntervalEndpoint X 0) = F.map (verticalIntervalEndpoint X 1) := by
  let i := verticalIntervalEndpoint X 1
  let p := verticalIntervalProjection X
  let _ : IsIso (F.map i) := hF i (verticalIntervalEndpoint_one_rowKanEquivalence X)
  have hp : IsIso (F.map i ≫ F.map p) := by
    rw [← F.map_comp, show i ≫ p = 𝟙 X from verticalIntervalEndpoint_projection X 1]
    exact F.map_isIso (𝟙 X)
  let _ : IsIso (F.map p) := IsIso.of_isIso_comp_left (F.map i) _
  rw [← cancel_mono (F.map p), ← F.map_comp, ← F.map_comp]
  exact congrArg F.map
    ((verticalIntervalEndpoint_projection X 0).trans
     (verticalIntervalEndpoint_projection X 1).symm)

end LeanFormalizations.CompleteSegalSpaces
