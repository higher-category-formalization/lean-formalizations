module

import LeanFormalizations.Quasicategories.JoinExtensionsAdjunction
import LeanFormalizations.Quasicategories.OrdinaryNerveSlice

open CategoryTheory Opposite
open scoped Simplicial

namespace LeanFormalizations.Quasicategories

universe u v

noncomputable example (T : SSet.{u}) :
    simplicialJoinUnderLeft T ⊣ joinExtensionsArrow T ⋙ Arrow.leftFunc :=
  simplicialJoinUnderLeftAdjunction T

noncomputable example (T : SSet.{u}) :
    simplicialJoinUnderRight T ⊣ leftJoinExtensionsArrow T ⋙ Arrow.leftFunc :=
  simplicialJoinUnderRightAdjunction T

noncomputable example {C : Type u} [Category.{v} C] (X : C) :
    leftJoinExtensions (ordinaryNervePoint X) ≅ nerve (Over X) :=
  ordinaryNerveSliceIso X

private def intervalArrow : (0 : Fin 2) ⟶ 1 :=
  homOfLE (by decide)

private def sliceEdge : ComposableArrows (Over (1 : Fin 2)) 1 :=
  ComposableArrows.mk₁
    (Over.homMk (U := Over.mk intervalArrow) (V := Over.mk (𝟙 (1 : Fin 2)))
      intervalArrow (by simp))

-- This slice edge joins the nonidentity interval arrow to the identity of 1.
-- Its inverse image in the point slice still projects to the arrow 0 → 1.
example :
    let d := op ⦋1⦌
    let a := (ordinaryNerveSliceIso (1 : Fin 2)).inv.app d sliceEdge
    (leftJoinExtensionsProjection (ordinaryNervePoint (1 : Fin 2))).app d a =
      ComposableArrows.mk₁ intervalArrow := by
  dsimp only
  let d := op ⦋1⦌
  let e := ordinaryNerveSliceIso (1 : Fin 2)
  let a := e.inv.app d sliceEdge
  have h : e.hom.app d a = sliceEdge := by
    exact ConcreteCategory.congr_hom (CC := fun T : Type ↦ T) (e.inv_hom_id_app d) sliceEdge
  change (leftJoinExtensionsProjection _).app d a = _
  rw [← ordinaryNerveSliceIso_hom_app_forget, h]
  change (nerveMap (Over.forget (1 : Fin 2))).app d sliceEdge = _
  unfold sliceEdge
  rw [nerveMap_app_mk₁]
  rfl

end LeanFormalizations.Quasicategories
