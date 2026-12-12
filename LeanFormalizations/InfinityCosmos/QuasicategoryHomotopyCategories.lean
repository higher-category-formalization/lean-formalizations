module

public import LeanFormalizations.InfinityCosmos.QuasicategoryRepresentableEquivalences
public import LeanFormalizations.Quasicategories.HomotopyGroupoidCriterion
import Mathlib.AlgebraicTopology.SimplicialSet.HoFunctorMonoidal

/-!
# Coherent inverses on ordinary homotopy categories

[Riehl–Verity, Remark 1.1.24](https://raw.githubusercontent.com/emilyriehl/emilyriehl.github.io/6465dc10f67e79a6025fd2508d0a6a3b32c830a2/files/elements.pdf#page=25)
passes from a coherent inverse to an equivalence of homotopy categories.
We use the comparison from the homotopy category of an exponential to
the functor category. The Kan criterion of HTT Proposition 1.2.5.1 then
transfers along categorical equivalences between quasicategories.
-/

public section

open CategoryTheory MonoidalClosed
open scoped Simplicial

universe u

namespace SSet

noncomputable section

/-- Applying the product-preserving homotopy category functor to evaluation
gives the comparison from the homotopy category of the exponential. -/
def homotopyCategoryFunctionSpaceComparison (I Y : SSet.{u}) :
    ((ihom I).obj Y).HomotopyCategory ⥤ I.HomotopyCategory ⥤ Y.HomotopyCategory :=
  (Truncated.HomotopyCategory.BinaryProduct.curriedInverse ((truncation 2).obj I)
    ((truncation 2).obj ((ihom I).obj Y)) ⋙
      (Functor.whiskeringRight _ _ _).obj (mapHomotopyCategory ((ihom.ev I).app Y))).flip

/-- Evaluating the induced diagram of functors at a vertex of the interval
gives the functor induced by simplicial evaluation at that same vertex. -/
theorem homotopyCategoryFunctionSpaceComparison_eval {X Y : SSet.{u}}
    (a : X ⟶ (ihom coherentIso.{u}).obj Y) (i : coherentIso.{u} _⦋0⦌) :
    (mapHomotopyCategory a ⋙ homotopyCategoryFunctionSpaceComparison coherentIso Y).flip.obj
      (HomotopyCategory.mk i) = mapHomotopyCategory (a ≫ coherentIsoEvaluation Y i) := by
  -- A nerve vertex written as the constant zero-simplex gives definitional endpoint formulas.
  obtain ⟨j, rfl⟩ := (nerveEquiv (C := WalkingIso.{u})).symm.surjective i
  refine Truncated.HomotopyCategory.functor_ext (V := (truncation 2).obj X) (fun x ↦ ?_) ?_
  · rfl
  intro x y e
  erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  rfl

private def coherentIntervalIso :
    HomotopyCategory.mk coherentIso.x₀.{u} ≅ HomotopyCategory.mk coherentIso.x₁ where
  hom := HomotopyCategory.homMk coherentIso.hom
  inv := HomotopyCategory.homMk coherentIso.invStructHom.inv
  hom_inv_id := (HomotopyCategory.homMk_comp_homMk
    coherentIso.invStructHom.homInvId).trans (HomotopyCategory.homMk_id _)
  inv_hom_id := (HomotopyCategory.homMk_comp_homMk
    coherentIso.invStructHom.invHomId).trans (HomotopyCategory.homMk_id _)

/-- A coherent isomorphism family induces a natural isomorphism on homotopy categories. -/
def hoFunctorMapIsoOfCoherentHomotopy {X Y : SSet.{u}} {f g : X ⟶ Y}
    (a : X ⟶ (ihom coherentIso.{u}).obj Y)
    (h₀ : a ≫ coherentIsoEvaluation Y coherentIso.x₀ = f)
    (h₁ : a ≫ coherentIsoEvaluation Y coherentIso.x₁ = g) :
    mapHomotopyCategory f ≅ mapHomotopyCategory g :=
  eqToIso ((homotopyCategoryFunctionSpaceComparison_eval a coherentIso.x₀).trans
      (congrArg mapHomotopyCategory h₀)).symm ≪≫
    (mapHomotopyCategory a ⋙ homotopyCategoryFunctionSpaceComparison coherentIso Y).flip.mapIso
      coherentIntervalIso ≪≫
    eqToIso ((homotopyCategoryFunctionSpaceComparison_eval a coherentIso.x₁).trans
      (congrArg mapHomotopyCategory h₁))

/-- With chosen coherent inverse data, the forward and inverse functors are
the functors induced by the given simplicial maps. -/
@[expose]
def homotopyCategoryEquivalenceOfCoherentInverse {A B : SSet.{u}} (f : A ⟶ B) (g : B ⟶ A)
    (α : A ⟶ (ihom coherentIso.{u}).obj A) (β : B ⟶ (ihom coherentIso.{u}).obj B)
    (hα₀ : α ≫ coherentIsoEvaluation A coherentIso.x₀ = 𝟙 A)
    (hα₁ : α ≫ coherentIsoEvaluation A coherentIso.x₁ = f ≫ g)
    (hβ₀ : β ≫ coherentIsoEvaluation B coherentIso.x₀ = g ≫ f)
    (hβ₁ : β ≫ coherentIsoEvaluation B coherentIso.x₁ = 𝟙 B) :
    A.HomotopyCategory ≌ B.HomotopyCategory :=
  CategoryTheory.Equivalence.mk (mapHomotopyCategory f) (mapHomotopyCategory g)
    (eqToIso (congrArg Cat.Hom.toFunctor (hoFunctor.map_id A)).symm ≪≫
      hoFunctorMapIsoOfCoherentHomotopy α hα₀ hα₁ ≪≫
      eqToIso (congrArg Cat.Hom.toFunctor (hoFunctor.map_comp f g)))
    (eqToIso (congrArg Cat.Hom.toFunctor (hoFunctor.map_comp g f)).symm ≪≫
      hoFunctorMapIsoOfCoherentHomotopy β hβ₀ hβ₁ ≪≫
      eqToIso (congrArg Cat.Hom.toFunctor (hoFunctor.map_id B)))

/-- Riehl–Verity, Remark 1.1.24. An equivalence of quasicategories induces
an equivalence of their ordinary homotopy categories. -/
theorem isEquivalence_hoFunctor_map_of_categoricalEquivalences
    {A B : SSet.{u}} [A.Quasicategory] [B.Quasicategory]
    {f : A ⟶ B} (hf : categoricalEquivalences f) :
    (mapHomotopyCategory f).IsEquivalence := by
  obtain ⟨g, α, β, hα₀, hα₁, hβ₀, hβ₁⟩ :=
    (categoricalEquivalences_iff_hasCoherentHomotopyInverse f).mp hf
  exact (homotopyCategoryEquivalenceOfCoherentInverse f g α β hα₀ hα₁ hβ₀ hβ₁).isEquivalence_functor

open LeanFormalizations.Quasicategories

/-- Equivalent quasicategories are Kan simultaneously, by the groupoid
criterion of HTT Proposition 1.2.5.1. -/
theorem kanComplex_iff_of_categoricalEquivalences
    {A B : SSet.{u}} [A.Quasicategory] [B.Quasicategory]
    {f : A ⟶ B} (hf : categoricalEquivalences f) :
    A.KanComplex ↔ B.KanComplex := by
  let F := mapHomotopyCategory f
  let : F.IsEquivalence := isEquivalence_hoFunctor_map_of_categoricalEquivalences hf
  rw [kanComplex_iff_quasicategory_and_isGroupoid, kanComplex_iff_quasicategory_and_isGroupoid]
  constructor
  · rintro ⟨_, h⟩
    exact ⟨inferInstance, isGroupoid_of_reflects_iso F.asEquivalence.inverse⟩
  · rintro ⟨_, h⟩
    exact ⟨inferInstance, isGroupoid_of_reflects_iso F⟩

end

end SSet
