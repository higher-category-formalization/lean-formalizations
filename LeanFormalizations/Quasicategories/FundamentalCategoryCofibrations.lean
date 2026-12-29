module

public import Mathlib.AlgebraicTopology.SimplicialSet.HomotopyCat

import Mathlib.CategoryTheory.Types.Monomorphisms

/-!
# Cofibrations and the fundamental category

The fundamental category sends a simplicial monomorphism to a functor
injective on objects. This is the cofibration step in Cisinski,
*Higher Categories and Homotopical Algebra*, Proposition 3.3.14.
-/

public section

open CategoryTheory Opposite
open scoped Simplicial

universe u

namespace SSet

/-- The map on objects of the fundamental category is injective exactly
when the degree-zero component of the simplicial map is injective. -/
theorem injective_hoFunctor_map_obj_iff {X Y : SSet.{u}} (f : X ⟶ Y) :
    Function.Injective (hoFunctor.map f).toFunctor.obj ↔
      Function.Injective (f.app (op ⦋0⦌)) := by
  change Function.Injective (mapHomotopyCategory f).obj ↔ _
  constructor
  · intro h x y hxy
    apply HomotopyCategory.objEquiv.symm.injective
    apply h
    simpa only [HomotopyCategory.objEquiv_symm_apply, mapHomotopyCategory_obj_mk] using
      congrArg HomotopyCategory.mk hxy
  · intro h a b hab
    obtain ⟨x, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective a
    obtain ⟨y, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective b
    apply congrArg HomotopyCategory.mk
    apply h
    apply HomotopyCategory.objEquiv.symm.injective
    simpa only [HomotopyCategory.objEquiv_symm_apply, mapHomotopyCategory_obj_mk] using hab

/-- The fundamental category sends simplicial monomorphisms to functors
injective on objects. -/
theorem injective_hoFunctor_map_obj_of_mono {X Y : SSet.{u}} (f : X ⟶ Y) [Mono f] :
    Function.Injective (hoFunctor.map f).toFunctor.obj :=
  (injective_hoFunctor_map_obj_iff f).mpr (injective_of_mono (f.app (op ⦋0⦌)))

end SSet
