module

public import LeanFormalizations.Quasicategories.LeftFibrationTransportNaturalTransformation
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import Mathlib.CategoryTheory.Comma.Over.Basic

/-!
# Transport from the slice of left fibrations

For a fixed simplicial set, left fibrations form a full subcategory of
the simplicial slice. Transport on objects and the induced natural
transformations on maps give a functor from this full subcategory to
the functor category of homotopy-category transport diagrams.

[HTT transport construction](https://github.com/mjdonovan/HTT/blob/38bec533b6c3f80180a4d33425dd329e21602a67/chap2sec1-leftfib.tex#L109-L134)
-/

public section

open CategoryTheory MorphismProperty
open scoped Simplicial

universe u

namespace LeanFormalizations.Quasicategories.KanHomotopyCategory

open SSet

/-- The object property of left fibrations over a fixed simplicial set. -/
@[expose]
def leftFibrationOverProperty (Y : SSet.{u}) : ObjectProperty (Over Y) :=
  fun p ↦ leftFibrations p.hom

/-- Left fibrations over a fixed base form a full subcategory of the slice. -/
abbrev LeftFibrationsOver (Y : SSet.{u}) := (leftFibrationOverProperty Y).FullSubcategory

/-- Transport is functorial on the full subcategory of left fibrations in the slice. -/
@[expose]
noncomputable def leftFibrationsOverTransport (Y : SSet.{u}) :
    LeftFibrationsOver Y ⥤ (Y.HomotopyCategory ⥤ KanHomotopyCategory.{u}) where
  obj p := leftFibrationTransportFunctor p.obj.hom p.property
  map {p q} f := leftFibrationTransportNatTrans p.obj.hom p.property
    q.obj.hom q.property f.hom.left (Over.w f.hom)
  map_id p := leftFibrationTransportNatTrans_id p.obj.hom p.property
  map_comp {p q r} f g := (leftFibrationTransportNatTrans_comp p.obj.hom p.property
    q.obj.hom q.property r.obj.hom r.property f.hom.left g.hom.left (Over.w f.hom) (Over.w g.hom)).symm

/-- The slice transport construction sends an object to its transport functor. -/
@[simp]
theorem leftFibrationsOverTransport_obj {Y : SSet.{u}} (p : LeftFibrationsOver Y) :
    (leftFibrationsOverTransport Y).obj p = leftFibrationTransportFunctor p.obj.hom p.property :=
  rfl

/-- At a vertex, the image of a slice map is the class of the strict fiber map. -/
@[simp]
theorem leftFibrationsOverTransport_map_app_mk {Y : SSet.{u}}
    {p q : LeftFibrationsOver Y} (f : p ⟶ q) (x : Y _⦋0⦌) :
    ((leftFibrationsOverTransport Y).map f).app (SSet.HomotopyCategory.mk x) =
      vertexFiberClass p.obj.hom p.property q.obj.hom q.property f.hom.left (Over.w f.hom) x :=
  leftFibrationTransportNatTrans_app_mk p.obj.hom p.property
    q.obj.hom q.property f.hom.left (Over.w f.hom) x

end LeanFormalizations.Quasicategories.KanHomotopyCategory
