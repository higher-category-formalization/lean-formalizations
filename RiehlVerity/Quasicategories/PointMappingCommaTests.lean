module

import RiehlVerity.Quasicategories.PointMappingComma
import LeanFormalizations.Quasicategories.CylinderMappingComponents
import Mathlib.AlgebraicTopology.Quasicategory.Nerve

/-!
# D.6.i on the walking arrow

The two slice fibers have vertices from 0 to 1 and none from 1 to 0.
Use the inverses for existence and the forward maps for the obstruction.
-/

open CategoryTheory Limits SSet
open scoped Simplicial

namespace LeanFormalizations.Quasicategories.PointMappingCommaTests

private abbrev I := nerve (Fin 2)
private abbrev x : I _⦋0⦌ := nerveEquiv.symm 0
private abbrev y : I _⦋0⦌ := nerveEquiv.symm 1
local notation "s" => (SSet.const x : Δ[0] ⟶ I)
local notation "t" => (SSet.const y : Δ[0] ⟶ I)

private theorem forward :
    Nonempty ((pullback (leftJoinExtensionsProjection t) s) _⦋0⦌) ∧
    Nonempty ((pullback (joinExtensionsProjection s) t) _⦋0⦌) := by
  obtain ⟨_, _, _, _, _, ⟨r, _⟩, ⟨l, _⟩, _⟩ := PointMapping.comparison x y
  obtain ⟨e, _⟩ := PointMapping.presentation x y
  let v := (cylinderMappingFiberVertexEquiv x y).symm
    (nerve.edgeMk (homOfLE (show (0 : Fin 2) ≤ 1 by decide)))
  exact ⟨⟨(e.hom ≫ r).app _ v⟩, ⟨(e.hom ≫ l).app _ v⟩⟩

private theorem backward :
    IsEmpty ((pullback (leftJoinExtensionsProjection s) t) _⦋0⦌) ∧
    IsEmpty ((pullback (joinExtensionsProjection t) s) _⦋0⦌) := by
  obtain ⟨_, _, _, r, l, _⟩ := PointMapping.comparison y x
  obtain ⟨e, _⟩ := PointMapping.presentation y x
  have h (v : (cylinderMappingFiber y x) _⦋0⦌) : False :=
    (by decide : ¬ (1 : Fin 2) ≤ 0)
      (leOfHom (nerve.homEquiv (cylinderMappingFiberVertexEquiv y x v)))
  exact ⟨⟨fun v ↦ h ((r ≫ e.inv).app _ v)⟩, ⟨fun v ↦ h ((l ≫ e.inv).app _ v)⟩⟩

end LeanFormalizations.Quasicategories.PointMappingCommaTests
