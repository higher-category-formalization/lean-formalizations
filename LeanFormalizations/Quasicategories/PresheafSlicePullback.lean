module

public import Mathlib.CategoryTheory.Comma.Over.Pullback
public import Mathlib.CategoryTheory.Comma.Presheaf.Basic
public import Mathlib.CategoryTheory.Functor.KanExtension.Adjunction
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
public import Mathlib.CategoryTheory.Limits.Types.Limits

/-!
# Pullback in presheaf slices

Under the equivalence of a presheaf slice with presheaves on its category of
representables, pullback is restriction along postcomposition. Right Kan
extension therefore supplies its right adjoint, as used in
[HTT §4.1.2](https://github.com/mjdonovan/HTT/blob/38bec533b6c3f80180a4d33425dd329e21602a67/chap4sec1-cofinal.tex#L374-L394).
-/

open CategoryTheory Limits

public section

universe u

namespace LeanFormalizations.Quasicategories

/-- Through the presheaf slice equivalences, pullback agrees with restriction
along postcomposition on the categories of representables. -/
noncomputable def presheafSlicePullbackIso {C : Type u} [SmallCategory C]
    {X Y : Cᵒᵖ ⥤ Type u} (p : X ⟶ Y) :
    Over.pullback p ⋙ (overEquivPresheafCostructuredArrow X).functor ≅
      (overEquivPresheafCostructuredArrow Y).functor ⋙
        (Functor.whiskeringLeft _ _ _).obj (CostructuredArrow.map (S := yoneda) p).op := by
  let fromRepresentables (A : Cᵒᵖ ⥤ Type u) := CostructuredArrow.toOver yoneda A
  let sliceEquiv (A : Cᵒᵖ ⥤ Type u) := (overEquivPresheafCostructuredArrow A).functor
  let postcompose := CostructuredArrow.map (S := yoneda) p
  let evaluate (A : Cᵒᵖ ⥤ Type u) :
      (fromRepresentables A).op ⋙ coyoneda ≅
        (evaluation _ (Type u)) ⋙ (Functor.whiskeringLeft _ _ _).obj (sliceEquiv A) :=
    CostructuredArrow.toOverCompCoyoneda A ≪≫
      Functor.isoWhiskerRight curriedYonedaLemma ((Functor.whiskeringLeft _ _ _).obj (sliceEquiv A))
  let postcomposeOver : fromRepresentables X ⋙ Over.map p ≅ postcompose ⋙ fromRepresentables Y :=
    NatIso.ofComponents (fun A ↦ Over.isoMk (Iso.refl _) (by simp; rfl)) (by
      intro A B f
      apply Over.OverMorphism.ext
      change yoneda.map f.left ≫ 𝟙 _ = 𝟙 _ ≫ yoneda.map f.left
      simp)
  let comparison :=
    Functor.isoWhiskerRight (evaluate X).symm ((Functor.whiskeringLeft _ _ _).obj (Over.pullback p)) ≪≫
      Functor.isoWhiskerLeft (fromRepresentables X).op (Over.mapPullbackAdj p).compCoyonedaIso.symm ≪≫
      Functor.isoWhiskerRight (NatIso.op postcomposeOver.symm) coyoneda ≪≫
      Functor.isoWhiskerLeft postcompose.op (evaluate Y)
  exact (flipFunctor _ _ _).mapIso comparison

/-- Pullback between slices of presheaves on a small category has a right adjoint. -/
theorem presheafSlicePullback_isLeftAdjoint {C : Type u} [SmallCategory C]
    {X Y : Cᵒᵖ ⥤ Type u} (p : X ⟶ Y) : (Over.pullback p).IsLeftAdjoint := by
  let eX := overEquivPresheafCostructuredArrow X
  let eY := overEquivPresheafCostructuredArrow Y
  let postcompose := CostructuredArrow.map (S := yoneda) p
  let adj := eY.toAdjunction.comp ((postcompose.op.ranAdjunction (Type u)).comp eX.symm.toAdjunction)
  let comparison : Over.pullback p ≅ eY.functor ⋙
      (Functor.whiskeringLeft _ _ _).obj postcompose.op ⋙ eX.inverse :=
    (Over.pullback p).rightUnitor.symm ≪≫ Functor.isoWhiskerLeft _ eX.unitIso ≪≫
      Functor.isoWhiskerRight (presheafSlicePullbackIso p) eX.inverse
  exact (adj.ofNatIsoLeft comparison.symm).isLeftAdjoint

end LeanFormalizations.Quasicategories
