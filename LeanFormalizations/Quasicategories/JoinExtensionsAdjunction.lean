module

public import LeanFormalizations.Quasicategories.JoinExtensions
public import LeanFormalizations.Quasicategories.SimplicialJoinUnderColimits

import Mathlib.CategoryTheory.Functor.KanExtension.Dense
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

private abbrev simplexCocone {K : SSet.{u}} (L : SSet.{u} ⥤ Under K) (U : SSet.{u}) :=
  L.mapCocone ((Functor.LeftExtension.mk (𝟭 SSet.{u}) SSet.stdSimplex.{u}.rightUnitor.inv).coconeAt U)

private def adjointOnSimplices {K U : SSet.{u}} (L : SSet.{u} ⥤ Under K) {p : Under K}
    (f : L.obj U ⟶ p) :
    U ⟶ (yoneda ⋙ (Functor.whiskeringLeft _ _ _).obj (SSet.stdSimplex ⋙ L).op).obj p where
  app d := TypeCat.ofHom fun x ↦ L.map (SSet.yonedaEquiv.symm x) ≫ f
  naturality d d' a := by
    apply ConcreteCategory.hom_ext
    intro x
    change L.map (SSet.yonedaEquiv.symm (U.map a x)) ≫ f =
      L.map (SSet.stdSimplex.map a.unop) ≫ L.map (SSet.yonedaEquiv.symm x) ≫ f
    rw [← L.map_comp_assoc, SSet.yonedaEquiv_symm_naturality_left]
    rfl

private def simplexHomEquiv {K : SSet.{u}} (L : SSet.{u} ⥤ Under K)
    [PreservesColimitsOfSize.{0, u} L] (U : SSet.{u}) (p : Under K) :
    (L.obj U ⟶ p) ≃
      (U ⟶ (yoneda ⋙ (Functor.whiskeringLeft _ _ _).obj (SSet.stdSimplex ⋙ L).op).obj p) := by
  -- Both pinned Mathlib versions supply the same dense standard-simplex cocone.
  let colim : IsColimit (simplexCocone L U) := isColimitOfPreserves L (denseAtUliftYoneda U)
  let cone (g : U ⟶ (yoneda ⋙ (Functor.whiskeringLeft _ _ _).obj (SSet.stdSimplex ⋙ L).op).obj p) :
      Cocone ((CostructuredArrow.proj SSet.stdSimplex U ⋙ SSet.stdSimplex) ⋙ L) :=
    { pt := p
      ι :=
        { app := fun j ↦ g.app (op j.left) (SSet.yonedaEquiv j.hom)
          naturality := fun j k a ↦ by
            have h := ConcreteCategory.congr_hom (g.naturality a.left.op) (SSet.yonedaEquiv k.hom)
            change g.app (op j.left) (U.map a.left.op (SSet.yonedaEquiv k.hom)) =
              L.map (SSet.stdSimplex.map a.left) ≫ g.app (op k.left) (SSet.yonedaEquiv k.hom) at h
            rw [SSet.yonedaEquiv_naturality, CostructuredArrow.w a] at h
            exact h.symm } }
  refine ⟨adjointOnSimplices L, fun g ↦ colim.desc (cone g), ?_, ?_⟩
  · intro f
    apply colim.hom_ext
    intro j
    rw [colim.fac]
    change L.map (SSet.yonedaEquiv.symm (SSet.yonedaEquiv j.hom)) ≫ f = _
    rw [Equiv.symm_apply_apply]
    change _ = L.map (𝟙 _ ≫ j.hom) ≫ f
    rw [Category.id_comp]
  · intro g
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    intro x
    have h := colim.fac (cone g) (CostructuredArrow.mk (SSet.yonedaEquiv.symm x))
    change L.map (𝟙 _ ≫ SSet.yonedaEquiv.symm x) ≫ colim.desc (cone g) =
      g.app d (SSet.yonedaEquiv (SSet.yonedaEquiv.symm x)) at h
    change L.map (SSet.yonedaEquiv.symm x) ≫ colim.desc (cone g) = g.app d x
    simpa only [Category.id_comp, Equiv.apply_symm_apply] using h

private def adjunctionFromColimitPreservation {K : SSet.{u}} (L : SSet.{u} ⥤ Under K)
    [PreservesColimitsOfSize.{0, u} L] :
    L ⊣ yoneda ⋙ (Functor.whiskeringLeft _ _ _).obj (SSet.stdSimplex ⋙ L).op :=
  Adjunction.mkOfHomEquiv
    { homEquiv := simplexHomEquiv L
      homEquiv_naturality_left_symm := fun {U V p} f g ↦ by
        apply (simplexHomEquiv L U p).injective
        rw [Equiv.apply_symm_apply]
        apply SSet.hom_ext
        intro d
        apply ConcreteCategory.hom_ext
        intro x
        change g.app d (f.app d x) = L.map (SSet.yonedaEquiv.symm x) ≫
          L.map f ≫ (simplexHomEquiv L V p).symm g
        have h : SSet.yonedaEquiv.symm (f.app d x) = SSet.yonedaEquiv.symm x ≫ f := by
          apply SSet.yonedaEquiv.injective
          simp only [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
        rw [← L.map_comp_assoc, ← h]
        exact ConcreteCategory.congr_hom (NatTrans.congr_app
          ((simplexHomEquiv L V p).apply_symm_apply g) d) (f.app d x) |>.symm
      homEquiv_naturality_right := fun f g ↦ by
        apply SSet.hom_ext
        intro d
        apply ConcreteCategory.hom_ext
        intro x
        exact (Category.assoc (L.map (SSet.yonedaEquiv.symm x)) f g).symm }

private theorem adjunctionFromColimitPreservation_app {K U : SSet.{u}} (L : SSet.{u} ⥤ Under K)
    [PreservesColimitsOfSize.{0, u} L] {p : Under K} (f : L.obj U ⟶ p)
    (d : SimplexCategoryᵒᵖ) (x : U.obj d) :
    ((adjunctionFromColimitPreservation L).homEquiv U p f).app d x =
      L.map (SSet.yonedaEquiv.symm x) ≫ f := by
  rw [adjunctionFromColimitPreservation, Adjunction.mkOfHomEquiv_homEquiv]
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
