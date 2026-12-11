module

public import LeanFormalizations.Quasicategories.PresheafSlicePullback
public import Mathlib.AlgebraicTopology.SimplicialSet.Basic

import Mathlib.CategoryTheory.Adjunction.Unique
import Mathlib.CategoryTheory.Category.ULift

/-!
# The simplicial dependent product

Pullback along any simplicial map has a right adjoint. We apply the
presheaf slice construction on a universe-lifted simplex category and
identify the transported pullback by uniqueness of right adjoints.
-/

open CategoryTheory

public section

universe u

namespace LeanFormalizations.Quasicategories

/-- Actual slice pullback along a simplicial map has a right adjoint in every universe. -/
theorem simplicialSlicePullback_isLeftAdjoint {X Y : SSet.{u}} (p : X ⟶ Y) :
    (Over.pullback p).IsLeftAdjoint := by
  let site := ULiftHomULiftCategory.equiv.{u, u, 0, 0} SimplexCategory
  let e : SSet.{u} ≌ (ULiftHom.{u} (ULift.{u} SimplexCategory))ᵒᵖ ⥤ Type u := site.op.congrLeft
  let eX := Over.postEquiv (X := X) e
  let eY := Over.postEquiv (X := Y) e
  let q := e.functor.map p
  let pushforwardComparison : Over.map p ⋙ eY.functor ≅ eX.functor ⋙ Over.map q :=
    NatIso.ofComponents (fun A ↦ Over.isoMk (Iso.refl _) (by
      change 𝟙 _ ≫ (e.functor.map A.hom ≫ e.functor.map p) = e.functor.map (A.hom ≫ p)
      simp)) (by
      intro A B i
      apply Over.OverMorphism.ext
      change e.functor.map i.left ≫ 𝟙 _ = 𝟙 _ ≫ e.functor.map i.left
      simp)
  let pushforwardIso : Over.map p ≅ eX.functor ⋙ Over.map q ⋙ eY.inverse :=
    (Over.map p).rightUnitor.symm ≪≫ Functor.isoWhiskerLeft _ eY.unitIso ≪≫
      Functor.isoWhiskerRight pushforwardComparison eY.inverse
  let transported := eX.toAdjunction.comp ((Over.mapPullbackAdj q).comp eY.symm.toAdjunction)
  let pullbackIso := (Over.mapPullbackAdj p).rightAdjointUniq
    (transported.ofNatIsoLeft pushforwardIso.symm)
  let : (Over.pullback q).IsLeftAdjoint := presheafSlicePullback_isLeftAdjoint q
  exact Functor.isLeftAdjoint_of_iso pullbackIso.symm

end LeanFormalizations.Quasicategories
