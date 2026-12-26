module

public import LeanFormalizations.Topology.RelativeCubeBoundaryPair
public import LeanFormalizations.Topology.RelativeSingularHomotopy
public import Mathlib.Algebra.Category.Grp.Abelian

/-!
# The relative singular homology class of a based cube

A chosen orientation of the full boundary pair gives a class in the relative singular
homology of the target pair. Homotopy invariance makes this independent of the representative.
-/

@[expose] public section

open CategoryTheory Limits

universe w v u

namespace RelHomotopySet

open TopPair (toSSetPair)

variable {n : ℕ} {X : BasedTopPair.{w}}

section Coefficients

variable {C : Type u} [Category.{v} C] [Abelian C] [HasCoproducts.{w} C] (R : C)

/-- Send a based relative cube class to the image of an orientation morphism. -/
noncomputable def homologyClassMap
    (orientation : R ⟶ (toSSetPair.obj (Cube.boundaryPair.{w} (n + 1))).homology R (n + 1)) :
    RelHomotopySet (Fin n) X → (R ⟶ (toSSetPair.obj X.pair).homology R (n + 1)) :=
  Quotient.lift
    (fun p => orientation ≫
      SSetPair.homologyMap (toSSetPair.map (RelGenLoop.toCubeBoundaryPairHom p)) R (n + 1))
    (fun p q h => by
      change RelGenLoop.Homotopic p q at h
      obtain ⟨H⟩ := h
      rw [H.toCubeBoundaryPairHomotopy.congr_singularHomologyMap R (n + 1)])

@[simp]
theorem homologyClassMap_mk
    (orientation : R ⟶ (toSSetPair.obj (Cube.boundaryPair.{w} (n + 1))).homology R (n + 1))
    (p : RelGenLoop (Fin n) X) :
    homologyClassMap R orientation (mk p) =
      orientation ≫ SSetPair.homologyMap (toSSetPair.map (RelGenLoop.toCubeBoundaryPairHom p)) R (n + 1) :=
  rfl

end Coefficients

private def integralOrientationMap {H : AddCommGrpCat.{w}} (z : H) :
    AddCommGrpCat.of (ULift.{w} ℤ) ⟶ H :=
  AddCommGrpCat.ofHom
    { toFun := fun k => k.down • z
      map_zero' := zero_zsmul _
      map_add' := fun a b => add_zsmul _ a.down b.down }

/-- The class of a relative cube evaluated on a supplied integral orientation class. -/
@[no_expose]
noncomputable def integralHomologyClass
    (z : (toSSetPair.obj (Cube.boundaryPair.{w} (n + 1))).homology
      (C := AddCommGrpCat.{w}) (AddCommGrpCat.of (ULift.{w} ℤ)) (n + 1)) :
    RelHomotopySet (Fin n) X →
      (toSSetPair.obj X.pair).homology (C := AddCommGrpCat.{w})
        (AddCommGrpCat.of (ULift.{w} ℤ)) (n + 1) :=
  fun p => homologyClassMap (AddCommGrpCat.of (ULift.{w} ℤ)) (integralOrientationMap z) p (ULift.up 1)

@[simp]
theorem integralHomologyClass_mk
    (z : (toSSetPair.obj (Cube.boundaryPair.{w} (n + 1))).homology
      (C := AddCommGrpCat.{w}) (AddCommGrpCat.of (ULift.{w} ℤ)) (n + 1)) (p : RelGenLoop (Fin n) X) :
    integralHomologyClass z (mk p) =
      SSetPair.homologyMap (C := AddCommGrpCat.{w}) (toSSetPair.map (RelGenLoop.toCubeBoundaryPairHom p))
        (AddCommGrpCat.of (ULift.{w} ℤ)) (n + 1) z := by
  let R := AddCommGrpCat.of (ULift.{w} ℤ)
  let f := SSetPair.homologyMap (toSSetPair.map (RelGenLoop.toCubeBoundaryPairHom p)) R (n + 1)
  calc
    _ = f (integralOrientationMap z (ULift.up 1)) :=
      ConcreteCategory.congr_hom (homologyClassMap_mk R (integralOrientationMap z) p) (ULift.up 1)
    _ = f z := congrArg (fun x => f x) (one_zsmul z)

end RelHomotopySet
