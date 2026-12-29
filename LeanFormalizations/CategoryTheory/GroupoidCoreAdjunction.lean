module

public import Mathlib.CategoryTheory.Adjunction.Basic
public import Mathlib.CategoryTheory.Core
public import Mathlib.CategoryTheory.Groupoid.Grpd.Basic

/-!
# The ordinary category core as a right adjoint

The inclusion of groupoids into categories has Mathlib's ordinary core as a right
adjoint. A functor from a groupoid factors through the core by preserving inverses.
-/

@[expose] public section

open CategoryTheory

universe v u

namespace LeanFormalizations

/-- The ordinary core of a category, bundled as a groupoid. -/
def groupoidCore : Cat.{v, u} ⥤ Grpd.{v, u} where
  obj C := Grpd.of (Core C)
  map F := F.toFunctor.core
  map_id C := Functor.ext_of_iso (Functor.coreId C) (fun _ ↦ rfl)
  map_comp F G := Functor.ext_of_iso (F.toFunctor.coreComp G.toFunctor) (fun _ ↦ rfl)

/-- Functors from a groupoid into a category factor uniquely through the core of
the category. The inverse correspondence composes with the ordinary inclusion. -/
def groupoidCoreHomEquiv (G : Grpd.{v, u}) (C : Cat.{v, u}) :
    (Grpd.forgetToCat.obj G ⟶ C) ≃ (G ⟶ groupoidCore.obj C) where
  toFun F := Core.functorToCore F.toFunctor
  invFun F := (F ⋙ Core.inclusion C).toCatHom
  left_inv F := by
    ext1
    rfl
  right_inv F := by
    change Core.functorToCore (F ⋙ Core.inclusion C) = F
    exact (Core.functorToCore_comp_left (Core.inclusion C) F).trans
      (congrArg (F ⋙ ·) (Core.functorToCore_inclusion (C := (C : Type u))))

/-- The ordinary core is right adjoint to the inclusion of groupoids. -/
def groupoidCoreAdjunction : Grpd.forgetToCat.{v, u} ⊣ groupoidCore.{v, u} :=
  Adjunction.mkOfHomEquiv
    { homEquiv := groupoidCoreHomEquiv
      homEquiv_naturality_left_symm := fun _ _ ↦ rfl
      homEquiv_naturality_right := fun F H ↦ Core.functorToCore_comp_right F.toFunctor H.toFunctor }

@[simp]
theorem groupoidCoreAdjunction_homEquiv_apply {G : Grpd.{v, u}} {C : Cat.{v, u}}
    (F : Grpd.forgetToCat.obj G ⟶ C) :
    groupoidCoreAdjunction.homEquiv G C F = Core.functorToCore F.toFunctor := by
  rw [groupoidCoreAdjunction, Adjunction.mkOfHomEquiv_homEquiv]
  rfl

@[simp]
theorem groupoidCoreAdjunction_homEquiv_symm_apply {G : Grpd.{v, u}} {C : Cat.{v, u}}
    (F : G ⟶ groupoidCore.obj C) :
    (groupoidCoreAdjunction.homEquiv G C).symm F = (F ⋙ Core.inclusion C).toCatHom := by
  rw [groupoidCoreAdjunction, Adjunction.mkOfHomEquiv_homEquiv]
  rfl

/-- The counit is the actual inclusion of the ordinary core. -/
@[simp]
theorem groupoidCoreAdjunction_counit_app (C : Cat.{v, u}) :
    groupoidCoreAdjunction.counit.app C = (Core.inclusion C).toCatHom := rfl

/-- At a groupoid the unit factors its identity functor through its core. -/
@[simp]
theorem groupoidCoreAdjunction_unit_app (G : Grpd.{v, u}) :
    groupoidCoreAdjunction.unit.app G = Core.functorToCore (𝟭 G) := rfl

end LeanFormalizations
