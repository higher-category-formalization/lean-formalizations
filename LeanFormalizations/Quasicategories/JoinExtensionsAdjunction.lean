module

public import LeanFormalizations.Quasicategories.JoinExtensions
public import LeanFormalizations.Quasicategories.SimplicialJoinUnderColimits

import Mathlib.CategoryTheory.Limits.Presheaf
import Mathlib.CategoryTheory.WithTerminal.Cone

/-!
# Universal properties of simplicial slices

Small-colimit preservation identifies the two join functors under a fixed
simplicial set as left Kan extensions of their restrictions to standard simplices.
The resulting right adjoints are the existing degreewise join extensions. The
adjunctions give the universal properties of HTT Proposition 1.2.9.2, including
restriction to the free factor as the projection to the ambient simplicial set.
-/

public section

open CategoryTheory Limits Opposite
open scoped Simplicial CategoryTheory.Prod

universe u

namespace LeanFormalizations.Quasicategories

noncomputable section

private def unliftRestrictedYoneda {K : SSet.{u}} (A : SimplexCategory ⥤ Under K) :
    Presheaf.restrictedULiftYoneda.{u} A ≅ yoneda ⋙ (Functor.whiskeringLeft _ _ _).obj A.op :=
  NatIso.ofComponents (fun p ↦ NatIso.ofComponents
    (fun d ↦ (Equiv.ulift : ULift.{u} (A.obj d.unop ⟶ p) ≃ (A.obj d.unop ⟶ p)).toIso)
    (by intros; rfl)) (by intros; rfl)

private def adjunctionFromColimitPreservation {K : SSet.{u}} (L : SSet.{u} ⥤ Under K)
    [PreservesColimitsOfSize.{0, u} L] :
    L ⊣ yoneda ⋙ (Functor.whiskeringLeft _ _ _).obj (SSet.stdSimplex ⋙ L).op := by
  let hKan : L.IsLeftKanExtension (𝟙 (uliftYoneda.{u} ⋙ L)) :=
    Presheaf.isLeftKanExtension_of_preservesColimits L (Iso.refl _)
  let adj := @Presheaf.uliftYonedaAdjunction SimplexCategory _ (Under K) _
    (uliftYoneda.{u} ⋙ L) inferInstance L (𝟙 _) hKan
  exact adj.ofNatIsoRight (unliftRestrictedYoneda (uliftYoneda.{u} ⋙ L))

set_option backward.isDefEq.respectTransparency false in
private theorem adjunctionFromColimitPreservation_app {K U : SSet.{u}} (L : SSet.{u} ⥤ Under K)
    [PreservesColimitsOfSize.{0, u} L] {p : Under K} (f : L.obj U ⟶ p)
    (d : SimplexCategoryᵒᵖ) (x : U.obj d) :
    ((adjunctionFromColimitPreservation L).homEquiv U p f).app d x =
      L.map (SSet.yonedaEquiv.symm x) ≫ f := by
  rw [adjunctionFromColimitPreservation, Adjunction.homEquiv_ofNatIsoRight_apply]
  simp [unliftRestrictedYoneda, SSet.yonedaEquiv]
  rfl

private def underMkIso {K : SSet.{u}} (p : Under K) : p ≅ Under.mk p.hom :=
  Under.isoMk (Iso.refl _) (by simp)

private def joinExtensionsIso (K : SSet.{u}) :
    yoneda ⋙ (Functor.whiskeringLeft _ _ _).obj (SSet.stdSimplex ⋙ simplicialJoinUnderLeft K).op ≅
      joinExtensionsArrow K ⋙ Arrow.leftFunc := by
  refine NatIso.ofComponents (fun p ↦ Functor.isoWhiskerLeft _ (yoneda.mapIso (underMkIso p))) ?_
  intro p q f
  apply NatTrans.ext
  funext d
  apply ConcreteCategory.hom_ext
  intro x
  apply Under.UnderMorphism.ext
  change (x.right ≫ f.right) ≫ (𝟙 q.right) = (x.right ≫ (𝟙 p.right)) ≫ f.right
  simp

private def leftJoinExtensionsIso (K : SSet.{u}) :
    yoneda ⋙ (Functor.whiskeringLeft _ _ _).obj (SSet.stdSimplex ⋙ simplicialJoinUnderRight K).op ≅
      leftJoinExtensionsArrow K ⋙ Arrow.leftFunc := by
  refine NatIso.ofComponents (fun p ↦ Functor.isoWhiskerLeft _ (yoneda.mapIso (underMkIso p))) ?_
  intro p q f
  apply NatTrans.ext
  funext d
  apply ConcreteCategory.hom_ext
  intro x
  apply Under.UnderMorphism.ext
  change (x.right ≫ f.right) ≫ (𝟙 q.right) = (x.right ≫ (𝟙 p.right)) ≫ f.right
  simp

/-- Joining with a fixed left factor is left adjoint to the simplicial undercategory. -/
def simplicialJoinUnderLeftAdjunction (K : SSet.{u}) :
    simplicialJoinUnderLeft K ⊣ joinExtensionsArrow K ⋙ Arrow.leftFunc := by
  letI : PreservesColimitsOfSize.{0, u} (simplicialJoinUnderLeft K) :=
    ⟨fun {J} _ ↦ simplicialJoinUnderLeft_preservesColimitsOfShape K J⟩
  exact (adjunctionFromColimitPreservation (simplicialJoinUnderLeft K)).ofNatIsoRight
    (joinExtensionsIso K)

/-- Joining with a fixed right factor is left adjoint to the simplicial overcategory. -/
def simplicialJoinUnderRightAdjunction (K : SSet.{u}) :
    simplicialJoinUnderRight K ⊣ leftJoinExtensionsArrow K ⋙ Arrow.leftFunc := by
  letI : PreservesColimitsOfSize.{0, u} (simplicialJoinUnderRight K) :=
    ⟨fun {J} _ ↦ simplicialJoinUnderRight_preservesColimitsOfShape K J⟩
  exact (adjunctionFromColimitPreservation (simplicialJoinUnderRight K)).ofNatIsoRight
    (leftJoinExtensionsIso K)

/-- On a simplex of the free shape, the adjoint map joins its representing map
with the fixed left factor. -/
theorem simplicialJoinUnderLeft_homEquiv_app_right {K U : SSet.{u}} {p : Under K}
    (f : (simplicialJoinUnderLeft K).obj U ⟶ p)
    (d : SimplexCategoryᵒᵖ) (x : U.obj d) :
    (((simplicialJoinUnderLeftAdjunction K).homEquiv U p f).app d x).right =
      simplicialJoinBifunctor.map (𝟙 K ×ₘ SSet.yonedaEquiv.symm x) ≫ f.right := by
  let L := simplicialJoinUnderLeft K
  let : PreservesColimitsOfSize.{0, u} L :=
    ⟨fun {J} _ ↦ simplicialJoinUnderLeft_preservesColimitsOfShape K J⟩
  have h := adjunctionFromColimitPreservation_app L f d x
  rw [simplicialJoinUnderLeftAdjunction, Adjunction.homEquiv_ofNatIsoRight_apply]
  change (((adjunctionFromColimitPreservation L).homEquiv U p f).app d x ≫ (underMkIso p).hom).right = _
  rw [h]
  change (simplicialJoinBifunctor.map (𝟙 K ×ₘ SSet.yonedaEquiv.symm x) ≫ f.right) ≫ 𝟙 _ = _
  rw [Category.comp_id]

/-- The undercategory projection is the restriction of an adjoint map to the free right factor. -/
theorem simplicialJoinUnderLeft_homEquiv_projection {K U : SSet.{u}} {p : Under K}
    (f : (simplicialJoinUnderLeft K).obj U ⟶ p) :
    (simplicialJoinUnderLeftAdjunction K).homEquiv U p f ≫ joinExtensionsProjection p.hom =
      simplicialJoinInr K U ≫ f.right := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro x
  change SSet.yonedaEquiv
    (simplicialJoinInr K (SSet.stdSimplex.obj d.unop) ≫
      (((simplicialJoinUnderLeftAdjunction K).homEquiv U p f).app d x).right) =
    (simplicialJoinInr K U ≫ f.right).app d x
  rw [simplicialJoinUnderLeft_homEquiv_app_right]
  let r : simplicialJoin K U ⟶ p.right := f.right
  change SSet.yonedaEquiv (simplicialJoinInr K (SSet.stdSimplex.obj d.unop) ≫
    (simplicialJoinBifunctor.map (𝟙 K ×ₘ SSet.yonedaEquiv.symm x) ≫ r)) =
    (simplicialJoinInr K U ≫ r).app d x
  rw [← Category.assoc, simplicialJoinInr_naturality, Category.assoc,
    SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]

/-- On a simplex of the free shape, the adjoint map joins its representing map
with the fixed right factor. -/
theorem simplicialJoinUnderRight_homEquiv_app_right {K U : SSet.{u}} {p : Under K}
    (f : (simplicialJoinUnderRight K).obj U ⟶ p)
    (d : SimplexCategoryᵒᵖ) (x : U.obj d) :
    (((simplicialJoinUnderRightAdjunction K).homEquiv U p f).app d x).right =
      simplicialJoinBifunctor.map (SSet.yonedaEquiv.symm x ×ₘ 𝟙 K) ≫ f.right := by
  let L := simplicialJoinUnderRight K
  let : PreservesColimitsOfSize.{0, u} L :=
    ⟨fun {J} _ ↦ simplicialJoinUnderRight_preservesColimitsOfShape K J⟩
  have h := adjunctionFromColimitPreservation_app L f d x
  rw [simplicialJoinUnderRightAdjunction, Adjunction.homEquiv_ofNatIsoRight_apply]
  change (((adjunctionFromColimitPreservation L).homEquiv U p f).app d x ≫ (underMkIso p).hom).right = _
  rw [h]
  change (simplicialJoinBifunctor.map (SSet.yonedaEquiv.symm x ×ₘ 𝟙 K) ≫ f.right) ≫ 𝟙 _ = _
  rw [Category.comp_id]

/-- The overcategory projection is the restriction of an adjoint map to the free left factor. -/
theorem simplicialJoinUnderRight_homEquiv_projection {K U : SSet.{u}} {p : Under K}
    (f : (simplicialJoinUnderRight K).obj U ⟶ p) :
    (simplicialJoinUnderRightAdjunction K).homEquiv U p f ≫ leftJoinExtensionsProjection p.hom =
      simplicialJoinInl U K ≫ f.right := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro x
  change SSet.yonedaEquiv
    (simplicialJoinInl (SSet.stdSimplex.obj d.unop) K ≫
      (((simplicialJoinUnderRightAdjunction K).homEquiv U p f).app d x).right) =
    (simplicialJoinInl U K ≫ f.right).app d x
  rw [simplicialJoinUnderRight_homEquiv_app_right]
  let r : simplicialJoin U K ⟶ p.right := f.right
  change SSet.yonedaEquiv (simplicialJoinInl (SSet.stdSimplex.obj d.unop) K ≫
    (simplicialJoinBifunctor.map (SSet.yonedaEquiv.symm x ×ₘ 𝟙 K) ≫ r)) =
    (simplicialJoinInl U K ≫ r).app d x
  rw [← Category.assoc, simplicialJoinInl_naturality, Category.assoc,
    SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]

example :
    let U : SSet.{u} := Δ[0] ⨿ Δ[0]
    let K : SSet.{u} := Δ[0]
    let p := (simplicialJoinUnderLeft K).obj U
    (simplicialJoinUnderLeftAdjunction K).homEquiv U p (𝟙 p) ≫ joinExtensionsProjection p.hom =
      simplicialJoinInr K U := by
  dsimp only
  rw [simplicialJoinUnderLeft_homEquiv_projection]
  exact Category.comp_id _

example :
    let U : SSet.{u} := Δ[0] ⨿ Δ[0]
    let K : SSet.{u} := Δ[0]
    let p := (simplicialJoinUnderRight K).obj U
    (simplicialJoinUnderRightAdjunction K).homEquiv U p (𝟙 p) ≫ leftJoinExtensionsProjection p.hom =
      simplicialJoinInl U K := by
  dsimp only
  rw [simplicialJoinUnderRight_homEquiv_projection]
  exact Category.comp_id _

end

end LeanFormalizations.Quasicategories
